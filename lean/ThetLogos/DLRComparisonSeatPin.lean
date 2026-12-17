import ThetLogos.DobrushinUniquenessSeatPin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# ThetLogos.DLRComparisonSeatPin

**Deriving** the Dobrushin comparison inequality for **exact
finite-volume Gibbs measures** — the step left as frontier in
`DobrushinUniquenessSeatPin`, where the comparison was derived
only for the conditional-mean (mean-field) map and otherwise
hypothesised. Finite lattice only, throughout.

**The specification.** Finite site type `ι`, spins `Bool`
(`isingSpin = ±1`), couplings `J : ι → ι → ℝ`, field `h`. The
single-site conditional (DLR / heat-bath) specification at `i`
given the rest configuration `r` is the exact Bernoulli law

  `P(σ i = true | σ|_{≠i} = r) = (1 + tanh (fieldᵢ r)) / 2`,

`fieldᵢ r = ∑_{j ≠ i} J i j · spin (r j) + h i` — note the sum
excludes `i`, so the specification is proper for every `J`
(the interdependence entry at `i` itself is `0`).

**What is proved here.**

* *Conditional comparison, exact, no error term:* flipping the
  boundary spin at `k ≠ i` moves the conditional law at `i` in
  total variation by at most `|J i k|`; in general
  `|pᵢ(r) - pᵢ'(r')| ≤ ∑_{j ≠ i} |J i j| · 1[r j ≠ r' j]
  + (1/2)|h i - h' i|`. This is the Dobrushin interdependence
  matrix `C i j = |J i j|` (`j ≠ i`), `C i i = 0`, read off the
  exact conditional, not postulated.
* *Exact Gibbs measure:* for symmetric `J` with zero diagonal,
  the explicit finite Gibbs law
  `μ(σ) ∝ exp ((1/2)∑_{a,j} J a j s a s j + ∑_a h a s a)`
  is positive, normalised, satisfies every single-site
  resampling (DLR) equation, and its conditional marginal given
  the rest is exactly `pᵢ` above:
  `μ(join true r) = (μ(join true r) + μ(join false r)) · pᵢ r`.
  Magnetizations of any DLR law obey
  `m i = E_μ[tanh (fieldᵢ ·)]`.
* *Coupled heat bath:* two DLR laws `μ` (field `h`) and `ν`
  (field `h'`) are coupled by resampling one uniformly random
  site at a time with the maximal coupling of the two exact
  conditionals. The coupling's marginals stay `μ, ν`; its
  disagreement probabilities `d k` obey, for the Cesàro averages
  `π_T` of the coupled chain, the **Dobrushin comparison
  inequality up to `2n/T`**:
  `d k (π_T) ≤ ∑ j, C k j · d j (π_T) + (1/2)|h k - h' k| + 2n/T`,
  and single-site marginal total variation obeys
  `δ k ≤ d k (π_T)`. Letting `T → ∞` through the predecessor
  seat's forced/spatial bounds gives, for every pair of DLR
  laws under the row-sum condition `∑_{j≠i} |J i j| ≤ α < 1`:
  **uniqueness** `μ = ν` when `h = h'`;
  **field response** `|m i - m' i| ≤ B / (1 - α)` when
  `|h - h'| ≤ B`; **spatial clustering**
  `|m i₀ - m' i₀| ≤ 2 α ^ R` when the fields agree within
  distance `R` of `i₀` and `J` is local. All bounds are
  volume-independent except through the shared `α`.
* *Kills:* strong coupling is killed exactly where it should
  be. The two-site `J = 2` off-diagonal specification has row
  sum `2`, inhabits no Dobrushin seat with `α < 1`
  (`dobrushinStrongJ_not_seat`, predecessor), and its
  conditional-mean specification has three fixed points
  (`dobrushinStrongJ_not_unique`, predecessor): the comparison
  route to uniqueness is unavailable, not merely unused. The
  boundary `α = 1` is sharp (swap matrix, predecessor). No
  claim is made that the finite two-site Gibbs law itself is
  non-unique — for fixed `(J, h)` it is explicit; what strong
  coupling kills is the *uniform contraction* and the
  mean-field/DLR-profile uniqueness that the seat buys.

**Frontier / not claimed:** infinite-volume Gibbs measures or
DLR in infinite volume; thermodynamic/continuum limits;
uniformity of `α` for a concrete model family (a coupling
condition, as before); a phase transition at strong coupling
in infinite volume; continuum mass gap; Yang–Mills; Clay.
Finite lattice, exact finite Gibbs/DLR, row sum hypothesised —
that is the whole face.

**Grade: NO CLAIM · dials 1/4, move 0.**
-/

namespace ThetLogos

section Setup

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {J : ι → ι → ℝ} {h h' : ι → ℝ}

/-! ## Split coordinates at a site -/

/-- Configuration assembled from the spin at `i` and the rest. -/
def dlrJoin (i : ι) (p : Bool × ({j // j ≠ i} → Bool)) : ι → Bool :=
  (Equiv.funSplitAt i Bool).symm p

theorem dlrJoin_self (i : ι) (b : Bool) (r : {j // j ≠ i} → Bool) :
    dlrJoin i (b, r) i = b := by
  simp [dlrJoin, Equiv.funSplitAt, Equiv.piSplitAt]

theorem dlrJoin_ne (i : ι) (b : Bool) (r : {j // j ≠ i} → Bool)
    {j : ι} (hj : j ≠ i) :
    dlrJoin i (b, r) j = r ⟨j, hj⟩ := by
  simp [dlrJoin, Equiv.funSplitAt, Equiv.piSplitAt, hj]

theorem dlrJoin_eta (i : ι) (σ : ι → Bool) :
    dlrJoin i (σ i, fun j => σ j) = σ := by
  funext j
  by_cases hj : j = i
  · subst hj; rw [dlrJoin_self]
  · rw [dlrJoin_ne _ _ _ hj]

/-- Summing over configurations splits at `i`. -/
theorem dlr_sum_split (i : ι) (F : (ι → Bool) → ℝ) :
    ∑ σ, F σ = ∑ b, ∑ r, F (dlrJoin i (b, r)) := by
  have h1 : ∑ p : Bool × ({j // j ≠ i} → Bool), F (dlrJoin i p)
      = ∑ σ, F σ :=
    (Equiv.funSplitAt i Bool).symm.sum_comp F
  rw [← h1, Fintype.sum_prod_type]

/-! ## The exact single-site conditional specification -/

/-- Local field at `i` from the rest configuration `r`:
the sum excludes `i` itself. -/
def dlrField (J : ι → ι → ℝ) (h : ι → ℝ) (i : ι)
    (r : {j // j ≠ i} → Bool) : ℝ :=
  (∑ j : {j // j ≠ i}, J i (j : ι) * isingSpin (r j)) + h i

/-- The field from a full configuration: with `J i i = 0` it
agrees with the rest-field. -/
theorem dlrField_eq_of_diag (hdiag : J i i = 0) (σ : ι → Bool) :
    dlrField J h i (fun j => σ j)
      = (∑ j, J i j * isingSpin (σ j)) + h i := by
  have hadd := Fintype.sum_subtype_add_sum_subtype
    (fun j : ι => j ≠ i) (fun j => J i j * isingSpin (σ j))
  have hsecond : (∑ j : {j // ¬ j ≠ i}, J i (j : ι)
        * isingSpin (σ (j : ι)))
      = J i i * isingSpin (σ i) := by
    apply Fintype.sum_eq_single (⟨i, by simp⟩ : {j // ¬ j ≠ i})
    intro b hb
    exact (hb (Subtype.ext (by simpa using b.2))).elim
  unfold dlrField
  congr 1
  calc (∑ j : {j // j ≠ i}, J i (j : ι) * isingSpin (σ (j : ι)))
      = (∑ j : {j // j ≠ i}, J i (j : ι) * isingSpin (σ (j : ι)))
        + (∑ j : {j // ¬ j ≠ i}, J i (j : ι) * isingSpin (σ (j : ι)))
        - (∑ j : {j // ¬ j ≠ i}, J i (j : ι)
            * isingSpin (σ (j : ι))) := by ring
    _ = (∑ j, J i j * isingSpin (σ j))
        - (∑ j : {j // ¬ j ≠ i}, J i (j : ι)
            * isingSpin (σ (j : ι))) := by rw [hadd]
    _ = ∑ j, J i j * isingSpin (σ j) := by
        rw [hsecond, hdiag]; simp

/-- **Exact conditional probability** that site `i` is `true`
given the rest `r`, for couplings `J` and field `h`:
`(1 + tanh (field)) / 2`. -/
noncomputable def dlrCondProb (J : ι → ι → ℝ) (h : ι → ℝ) (i : ι)
    (r : {j // j ≠ i} → Bool) : ℝ :=
  (1 + Real.tanh (dlrField J h i r)) / 2

theorem dlrCondProb_mem (i : ι) (r : {j // j ≠ i} → Bool) :
    0 < dlrCondProb J h i r ∧ dlrCondProb J h i r < 1 := by
  unfold dlrCondProb
  have ht := abs_lt.mp (Real.abs_tanh_lt_one (dlrField J h i r))
  constructor <;> linarith [ht.1, ht.2]

/-- Conditional probability of the bit `b` at `i`. -/
noncomputable def dlrCondBit (J : ι → ι → ℝ) (h : ι → ℝ) (i : ι)
    (r : {j // j ≠ i} → Bool) (b : Bool) : ℝ :=
  if b then dlrCondProb J h i r else 1 - dlrCondProb J h i r

theorem dlrCondBit_nonneg (i : ι) (r : {j // j ≠ i} → Bool)
    (b : Bool) : 0 ≤ dlrCondBit J h i r b := by
  unfold dlrCondBit
  have hp := dlrCondProb_mem (J := J) (h := h) i r
  cases b <;> simp [hp.1.le, hp.2.le]

theorem dlrCondBit_sum (i : ι) (r : {j // j ≠ i} → Bool) :
    ∑ b, dlrCondBit J h i r b = 1 := by
  rw [Fintype.sum_bool]
  simp [dlrCondBit]

/-- `condBit · spin = (tanh (field) + spin) / 2` pointwise in
the bit: the identity behind the magnetization equation. -/
theorem dlrCondBit_mul_spin (i : ι) (r : {j // j ≠ i} → Bool)
    (b : Bool) :
    dlrCondBit J h i r b * isingSpin b
      = (Real.tanh (dlrField J h i r) + isingSpin b) / 2 := by
  cases b <;> simp [dlrCondBit, dlrCondProb, isingSpin] <;> ring

/-! ## Conditional comparison: the interdependence matrix, derived -/

/-- Field difference bound in rest coordinates. -/
theorem dlrField_sub_abs_le (i : ι)
    (r r' : {j // j ≠ i} → Bool) :
    |dlrField J h i r - dlrField J h' i r'|
      ≤ (∑ j : {j // j ≠ i}, |J i (j : ι)| * |isingSpin (r j) - isingSpin (r' j)|)
        + |h i - h' i| := by
  unfold dlrField
  calc |(∑ j : {j // j ≠ i}, J i (j : ι) * isingSpin (r j)) + h i
        - ((∑ j : {j // j ≠ i}, J i (j : ι) * isingSpin (r' j)) + h' i)|
      = |(∑ j : {j // j ≠ i}, J i (j : ι) * (isingSpin (r j) - isingSpin (r' j)))
          + (h i - h' i)| := by
        congr 1
        have hsum : (∑ j : {j // j ≠ i}, J i (j : ι) * (isingSpin (r j)
              - isingSpin (r' j)))
            = (∑ j : {j // j ≠ i}, J i (j : ι) * isingSpin (r j))
              - (∑ j : {j // j ≠ i}, J i (j : ι) * isingSpin (r' j)) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          ring
        linarith [hsum]
    _ ≤ |∑ j : {j // j ≠ i}, J i (j : ι) * (isingSpin (r j) - isingSpin (r' j))|
          + |h i - h' i| := abs_add_le _ _
    _ ≤ (∑ j : {j // j ≠ i}, |J i (j : ι)| * |isingSpin (r j) - isingSpin (r' j)|)
          + |h i - h' i| := by
        apply add_le_add _ le_rfl
        calc |∑ j : {j // j ≠ i}, J i (j : ι) * (isingSpin (r j) - isingSpin (r' j))|
            ≤ ∑ j : {j // j ≠ i}, |J i (j : ι) * (isingSpin (r j) - isingSpin (r' j))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : {j // j ≠ i}, |J i (j : ι)| * |isingSpin (r j) - isingSpin (r' j)| := by
              apply Finset.sum_congr rfl
              intro j _
              rw [abs_mul]

/-- Spin difference is twice the disagreement indicator. -/
theorem isingSpin_sub_abs (a b : Bool) :
    |isingSpin a - isingSpin b| = if a = b then 0 else 2 := by
  cases a <;> cases b <;> norm_num [isingSpin]

/-- **Conditional comparison (exact).** The total variation
between the exact single-site conditionals at `i` under rests
`r, r'` and fields `h, h'` is at most
`∑_{j ≠ i} |J i (j : ι)| · 1[r j ≠ r' j] + (1/2)|h i - h' i|`.
The Dobrushin interdependence matrix `C i j = |J i (j : ι)|` for
`j ≠ i`, `C i i = 0`, is read off this bound. -/
theorem dlrCondProb_sub_abs_le (i : ι)
    (r r' : {j // j ≠ i} → Bool) :
    |dlrCondProb J h i r - dlrCondProb J h' i r'|
      ≤ (∑ j : {j // j ≠ i}, |J i (j : ι)| * (if r j = r' j then 0 else 1))
        + (1 / 2) * |h i - h' i| := by
  have h1 : |dlrCondProb J h i r - dlrCondProb J h' i r'|
      = (1 / 2) * |Real.tanh (dlrField J h i r)
          - Real.tanh (dlrField J h' i r')| := by
    unfold dlrCondProb
    rw [show (1 + Real.tanh (dlrField J h i r)) / 2
          - (1 + Real.tanh (dlrField J h' i r')) / 2
        = (Real.tanh (dlrField J h i r)
          - Real.tanh (dlrField J h' i r')) / 2 by ring,
      abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    ring
  rw [h1]
  calc (1 / 2) * |Real.tanh (dlrField J h i r)
          - Real.tanh (dlrField J h' i r')|
      ≤ (1 / 2) * |dlrField J h i r - dlrField J h' i r'| :=
        mul_le_mul_of_nonneg_left
          (dobrushin_abs_tanh_sub_le _ _) (by norm_num)
    _ ≤ (1 / 2) * ((∑ j : {j // j ≠ i}, |J i (j : ι)|
            * |isingSpin (r j) - isingSpin (r' j)|)
          + |h i - h' i|) :=
        mul_le_mul_of_nonneg_left
          (dlrField_sub_abs_le i r r') (by norm_num)
    _ = (∑ j : {j // j ≠ i}, |J i (j : ι)| * (if r j = r' j then 0 else 1))
          + (1 / 2) * |h i - h' i| := by
        rw [mul_add]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [isingSpin_sub_abs]
        by_cases hj : r j = r' j <;> simp [hj] <;> ring

/-- **Single-flip influence (exact).** Rests differing only at
`k` give conditional TV at `i` at most `|J i (k : ι)|`. -/
theorem dlrCondProb_flip_le (i : ι) (k : {j // j ≠ i})
    (r r' : {j // j ≠ i} → Bool)
    (hagree : ∀ j, j ≠ k → r j = r' j) :
    |dlrCondProb J h i r - dlrCondProb J h i r'| ≤ |J i (k : ι)| := by
  have hle := dlrCondProb_sub_abs_le (J := J) (h := h) (h' := h)
    i r r'
  rw [sub_self, abs_zero, mul_zero, add_zero] at hle
  refine le_trans hle ?_
  have hsingle : (∑ j : {j // j ≠ i}, |J i (j : ι)| * (if r j = r' j then 0 else 1))
      = |J i (k : ι)| * (if r k = r' k then 0 else 1) :=
    Finset.sum_eq_single k
      (fun j _ hjk => by rw [hagree j hjk]; simp)
      (fun hmem => absurd (Finset.mem_univ k) hmem)
  rw [hsingle]
  by_cases hk : r k = r' k <;> simp [hk, abs_nonneg]

/-- Properness: the conditional at `i` depends only on the
rest — by construction the field sum ranges over `j ≠ i`. -/
theorem dlrCondProb_proper (i : ι) (σ : ι → Bool) (b : Bool) :
    dlrCondProb J h i (fun j => dlrJoin i (b, fun j => σ j) (j : ι))
      = dlrCondProb J h i (fun j => σ j) := by
  have hfield : dlrField J h i
        (fun j => dlrJoin i (b, fun j => σ j) (j : ι))
      = dlrField J h i (fun j => σ j) := by
    unfold dlrField
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    show J i (j : ι) * isingSpin (dlrJoin i (b, fun j => σ (j : ι)) (j : ι))
        = J i (j : ι) * isingSpin (σ (j : ι))
    have hj := dlrJoin_ne i b (fun j => σ (j : ι)) j.2
    exact congrArg (fun t => J i (j : ι) * isingSpin t) hj
  unfold dlrCondProb
  rw [hfield]

end Setup

/-! ## Distributions, resampling, and the DLR equation -/

section DLR

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {J : ι → ι → ℝ} {h h' : ι → ℝ}

/-- Rest of a joined configuration is the rest used to join. -/
theorem dlrRest_join (i : ι) (b : Bool) (r : {j // j ≠ i} → Bool) :
    (fun j : {j // j ≠ i} => dlrJoin i (b, r) (j : ι)) = r := by
  funext j
  have hj := dlrJoin_ne i b r (j := (j : ι)) j.2
  simpa using hj

/-- Mass of the rest configuration `r` under `μ`. -/
def dlrRestMass (μ : (ι → Bool) → ℝ) (i : ι)
    (r : {j // j ≠ i} → Bool) : ℝ :=
  ∑ b, μ (dlrJoin i (b, r))

/-- Single-site heat-bath resampling at `i`: keep the rest,
redraw site `i` from the exact conditional specification. -/
noncomputable def dlrResample (J : ι → ι → ℝ) (h : ι → ℝ) (i : ι)
    (μ : (ι → Bool) → ℝ) (σ : ι → Bool) : ℝ :=
  dlrRestMass μ i (fun j => σ (j : ι))
    * dlrCondBit J h i (fun j => σ (j : ι)) (σ i)

theorem dlrResample_join (i : ι) (μ : (ι → Bool) → ℝ)
    (b : Bool) (r : {j // j ≠ i} → Bool) :
    dlrResample J h i μ (dlrJoin i (b, r))
      = dlrRestMass μ i r * dlrCondBit J h i r b := by
  unfold dlrResample
  rw [dlrRest_join, dlrJoin_self]

/-- A probability distribution on configurations. -/
structure DLRDist (μ : (ι → Bool) → ℝ) : Prop where
  nonneg : ∀ σ, 0 ≤ μ σ
  sum_one : ∑ σ, μ σ = 1

theorem dlrResample_nonneg (hμ : DLRDist μ) (i : ι) :
    ∀ σ, 0 ≤ dlrResample J h i μ σ := by
  intro σ
  unfold dlrResample dlrRestMass
  apply mul_nonneg
  · apply Finset.sum_nonneg
    intro b _
    exact hμ.nonneg _
  · exact dlrCondBit_nonneg _ _ _

theorem dlrResample_sum_one (hμ : DLRDist μ) (i : ι) :
    ∑ σ, dlrResample J h i μ σ = 1 := by
  rw [dlr_sum_split i]
  rw [Finset.sum_comm]
  have h1 : ∀ r : {j // j ≠ i} → Bool,
      (∑ b, dlrResample J h i μ (dlrJoin i (b, r)))
        = dlrRestMass μ i r := by
    intro r
    rw [Finset.sum_congr rfl (g := fun b =>
      dlrRestMass μ i r * dlrCondBit J h i r b)
      (fun b _ => dlrResample_join i μ b r)]
    rw [← Finset.mul_sum, dlrCondBit_sum, mul_one]
  rw [Finset.sum_congr rfl (fun r _ => h1 r)]
  have htot : (∑ r, dlrRestMass μ i r) = ∑ σ, μ σ := by
    unfold dlrRestMass
    rw [Finset.sum_comm]
    exact (dlr_sum_split i μ).symm
  rw [htot]
  exact hμ.sum_one

/-- Expectation of the spin at `i` after resampling is the
expectation of `tanh (fieldᵢ)` before resampling: the
magnetization (DLR) equation in expectation form. -/
theorem dlrResample_expect_spin (hμ : DLRDist μ) (i : ι) :
    ∑ σ, dlrResample J h i μ σ * isingSpin (σ i)
      = ∑ σ, μ σ * Real.tanh (dlrField J h i (fun j => σ (j : ι))) := by
  have key : ∀ r : {j // j ≠ i} → Bool,
      (∑ b, dlrResample J h i μ (dlrJoin i (b, r)) * isingSpin b)
        = dlrRestMass μ i r * Real.tanh (dlrField J h i r) := by
    intro r
    rw [Finset.sum_congr rfl (g := fun b =>
      (dlrRestMass μ i r * dlrCondBit J h i r b) * isingSpin b)
      (fun b _ => by rw [dlrResample_join])]
    have hsum : (∑ b, (Real.tanh (dlrField J h i r)
          + isingSpin b) / 2) = Real.tanh (dlrField J h i r) := by
      rw [Fintype.sum_bool]
      simp [isingSpin]
      ring
    calc (∑ b, (dlrRestMass μ i r * dlrCondBit J h i r b)
          * isingSpin b)
        = ∑ b, dlrRestMass μ i r
            * ((Real.tanh (dlrField J h i r) + isingSpin b) / 2) := by
          apply Finset.sum_congr rfl
          intro b _
          rw [mul_assoc, dlrCondBit_mul_spin]
      _ = dlrRestMass μ i r
            * (∑ b, (Real.tanh (dlrField J h i r)
                + isingSpin b) / 2) := by
          rw [Finset.mul_sum]
      _ = dlrRestMass μ i r * Real.tanh (dlrField J h i r) := by
          rw [hsum]
  -- Assemble both sides over the split at `i`.
  have lhs : ∑ σ, dlrResample J h i μ σ * isingSpin (σ i)
      = ∑ r, dlrRestMass μ i r * Real.tanh (dlrField J h i r) := by
    rw [dlr_sum_split i, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_congr rfl (g := fun b =>
      dlrResample J h i μ (dlrJoin i (b, r)) * isingSpin b)
      (fun b _ => by rw [dlrJoin_self])]
    exact key r
  have rhs : ∑ σ, μ σ * Real.tanh (dlrField J h i (fun j => σ (j : ι)))
      = ∑ r, dlrRestMass μ i r * Real.tanh (dlrField J h i r) := by
    rw [dlr_sum_split i, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    calc (∑ b, μ (dlrJoin i (b, r))
          * Real.tanh (dlrField J h i
              (fun j => dlrJoin i (b, r) (j : ι))))
        = ∑ b, μ (dlrJoin i (b, r))
            * Real.tanh (dlrField J h i r) :=
          Finset.sum_congr rfl (fun b _ => by rw [dlrRest_join])
      _ = dlrRestMass μ i r * Real.tanh (dlrField J h i r) := by
          unfold dlrRestMass
          rw [Finset.sum_mul]
  rw [lhs, rhs]

/-- **DLR law:** a distribution invariant under resampling at
every site, for the exact conditional specification. -/
structure IsDLR (J : ι → ι → ℝ) (h : ι → ℝ)
    (μ : (ι → Bool) → ℝ) : Prop where
  dist : DLRDist μ
  resample_eq : ∀ i, dlrResample J h i μ = μ

/-- Magnetization profile of a distribution. -/
def dlrMagnet (μ : (ι → Bool) → ℝ) (i : ι) : ℝ :=
  ∑ σ, μ σ * isingSpin (σ i)

theorem dlrMagnet_abs_le (hμ : DLRDist μ) (i : ι) :
    |dlrMagnet μ i| ≤ 1 := by
  unfold dlrMagnet
  calc |∑ σ, μ σ * isingSpin (σ i)|
      ≤ ∑ σ, |μ σ * isingSpin (σ i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ, μ σ := by
        apply Finset.sum_congr rfl
        intro σ _
        rw [abs_mul, isingSpin_abs, mul_one, abs_of_nonneg (hμ.nonneg σ)]
    _ = 1 := hμ.sum_one

/-- **Magnetization DLR equation:** for a DLR law,
`m i = E_μ[tanh (fieldᵢ ·)]`, with the exact field. -/
theorem dlrMagnet_eq_expect_tanh (hμ : IsDLR J h μ) (i : ι) :
    dlrMagnet μ i
      = ∑ σ, μ σ * Real.tanh (dlrField J h i (fun j => σ (j : ι))) := by
  have hexp := dlrResample_expect_spin (J := J) (h := h) hμ.dist i
  rw [hμ.resample_eq i] at hexp
  exact hexp

/-- One-site marginal probability of `true` at `i`. -/
def dlrPlusProb (μ : (ι → Bool) → ℝ) (i : ι) : ℝ :=
  ∑ σ, if σ i then μ σ else 0

theorem dlrMagnet_eq_two_mul_plus_sub_one (hμ : DLRDist μ)
    (i : ι) :
    dlrMagnet μ i = 2 * dlrPlusProb μ i - 1 := by
  unfold dlrMagnet dlrPlusProb
  have hterm : ∀ σ : ι → Bool,
      μ σ * isingSpin (σ i)
        = 2 * (if σ i then μ σ else 0) - μ σ := by
    intro σ
    cases hσ : σ i <;> simp [hσ, isingSpin] <;> ring
  rw [Finset.sum_congr rfl (fun σ _ => hterm σ),
    Finset.sum_sub_distrib, Finset.mul_sum, hμ.sum_one]

end DLR

/-! ## The exact finite Gibbs measure satisfies DLR -/

section Gibbs

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {J : ι → ι → ℝ} {h : ι → ℝ}

/-- Gibbs exponent: `(1/2)∑_{a,j} J a j s a s j + ∑_a h a s a`. -/
noncomputable def dlrExponent (J : ι → ι → ℝ) (h : ι → ℝ) (σ : ι → Bool) : ℝ :=
  (1 / 2) * (∑ a, ∑ j, J a j * isingSpin (σ a) * isingSpin (σ j))
    + ∑ a, h a * isingSpin (σ a)

theorem isingSpin_update (σ : ι → Bool) (i : ι) (b : Bool) (a : ι) :
    isingSpin (Function.update σ i b a)
      = if a = i then isingSpin b else isingSpin (σ a) := by
  by_cases ha : a = i
  · subst ha
    simp [Function.update_self]
  · simp only [Function.update_of_ne ha, if_neg ha]

/-- **Exponent difference under a single-site update.** For
symmetric `J` with zero diagonal, changing site `i` to `b`
changes the exponent by `(s b - s σᵢ) · (field at i)`. -/
theorem dlrExponent_update_sub
    (hsymm : ∀ a j, J a j = J j a) (hdiag : ∀ a, J a a = 0)
    (σ : ι → Bool) (i : ι) (b : Bool) :
    dlrExponent J h (Function.update σ i b) - dlrExponent J h σ
      = (isingSpin b - isingSpin (σ i))
        * ((∑ j, J i j * isingSpin (σ j)) + h i) := by
  set δ : ℝ := isingSpin b - isingSpin (σ i) with hδ
  set d : ι → ℝ := fun a => if a = i then δ else 0 with hd
  have hs' : ∀ a, isingSpin (Function.update σ i b a)
      = isingSpin (σ a) + d a := by
    intro a
    by_cases ha : a = i
    · subst ha
      have e1 : isingSpin (Function.update σ a b a) = isingSpin b := by
        rw [Function.update_self]
      have e2 : d a = δ := by simp [hd]
      rw [e1, e2, hδ]
      ring
    · have e1 : isingSpin (Function.update σ i b a)
          = isingSpin (σ a) := by
        rw [Function.update_of_ne ha]
      have e2 : d a = 0 := by simp [hd, ha]
      rw [e1, e2, add_zero]
  -- The three pieces of the quadratic difference.
  have hsum_ite : ∀ (f : ι → ℝ),
      (∑ j, if j = i then f j else 0) = f i := by
    intro f
    rw [Finset.sum_ite_eq' Finset.univ i f]
    simp
  have hpiece1 : (∑ a, ∑ j, J a j * isingSpin (σ a) * d j)
      = δ * ∑ j, J i j * isingSpin (σ j) := by
    have h1 : ∀ a : ι, (∑ j, J a j * isingSpin (σ a) * d j) = J a i * isingSpin (σ a) * δ := by
      intro a
      have hterm : ∀ j : ι, J a j * isingSpin (σ a) * d j
          = if j = i then J a i * isingSpin (σ a) * δ else 0 := by
        intro j
        by_cases hj : j = i
        · subst hj
          simp [hd]
        · simp [hd, hj]
      rw [Finset.sum_congr rfl (fun j _ => hterm j), hsum_ite]
    rw [Finset.sum_congr rfl (fun a _ => h1 a)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [hsymm a i]
    ring
  have hpiece2 : (∑ a, ∑ j, J a j * d a * isingSpin (σ j))
      = δ * ∑ j, J i j * isingSpin (σ j) := by
    have h1 : ∀ a : ι, (∑ j, J a j * d a * isingSpin (σ j))
        = d a * (∑ j, J a j * isingSpin (σ j)) := by
      intro a
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [Finset.sum_congr rfl (fun a _ => h1 a)]
    have hterm : ∀ a : ι, d a * (∑ j, J a j * isingSpin (σ j))
        = if a = i then δ * (∑ j, J i j * isingSpin (σ j)) else 0 := by
      intro a
      by_cases ha : a = i
      · subst ha
        simp [hd]
      · simp [hd, ha]
    rw [Finset.sum_congr rfl (fun a _ => hterm a), hsum_ite]
  have hpiece3 : (∑ a, ∑ j, J a j * d a * d j) = 0 := by
    have h1 : ∀ a : ι, (∑ j, J a j * d a * d j) = J a i * d a * δ := by
      intro a
      have hterm : ∀ j : ι, J a j * d a * d j
          = if j = i then J a i * d a * δ else 0 := by
        intro j
        by_cases hj : j = i
        · subst hj
          simp [hd]
        · simp [hd, hj]
      rw [Finset.sum_congr rfl (fun j _ => hterm j), hsum_ite]
    rw [Finset.sum_congr rfl (fun a _ => h1 a)]
    have hterm : ∀ a : ι, J a i * d a * δ
        = if a = i then J i i * δ * δ else 0 := by
      intro a
      by_cases ha : a = i
      · subst ha
        simp [hd]
      · simp [hd, ha]
    rw [Finset.sum_congr rfl (fun a _ => hterm a), hsum_ite,
      hdiag i]
    norm_num
  have hQ : (∑ a, ∑ j, J a j * (isingSpin (σ a) + d a) * (isingSpin (σ j) + d j))
        - (∑ a, ∑ j, J a j * isingSpin (σ a) * isingSpin (σ j))
      = 2 * δ * ∑ j, J i j * isingSpin (σ j) := by
    have hexp : ∀ a : ι, ∀ j : ι,
        J a j * (isingSpin (σ a) + d a) * (isingSpin (σ j) + d j)
            - J a j * isingSpin (σ a) * isingSpin (σ j)
          = J a j * isingSpin (σ a) * d j
            + J a j * d a * isingSpin (σ j)
            + J a j * d a * d j := by
      intro a j
      ring
    have h2 : ∀ a : ι,
        (∑ j, (J a j * (isingSpin (σ a) + d a) * (isingSpin (σ j) + d j)
            - J a j * isingSpin (σ a) * isingSpin (σ j)))
          = (∑ j, J a j * isingSpin (σ a) * d j)
            + (∑ j, J a j * d a * isingSpin (σ j))
            + (∑ j, J a j * d a * d j) := by
      intro a
      rw [Finset.sum_congr rfl (fun j _ => hexp a j),
        Finset.sum_add_distrib, Finset.sum_add_distrib]
    calc (∑ a, ∑ j, J a j * (isingSpin (σ a) + d a)
            * (isingSpin (σ j) + d j))
          - (∑ a, ∑ j, J a j * isingSpin (σ a) * isingSpin (σ j))
        = ∑ a, ∑ j, (J a j * (isingSpin (σ a) + d a)
            * (isingSpin (σ j) + d j)
            - J a j * isingSpin (σ a) * isingSpin (σ j)) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro a _
          rw [← Finset.sum_sub_distrib]
      _ = ∑ a, ((∑ j, J a j * isingSpin (σ a) * d j)
            + (∑ j, J a j * d a * isingSpin (σ j))
            + (∑ j, J a j * d a * d j)) :=
          Finset.sum_congr rfl (fun a _ => h2 a)
      _ = (∑ a, ∑ j, J a j * isingSpin (σ a) * d j)
            + (∑ a, ∑ j, J a j * d a * isingSpin (σ j))
            + (∑ a, ∑ j, J a j * d a * d j) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = 2 * δ * ∑ j, J i j * isingSpin (σ j) := by
          rw [hpiece1, hpiece2, hpiece3]
          ring
  have hL : (∑ a, h a * (isingSpin (σ a) + d a)) - (∑ a, h a * isingSpin (σ a))
      = δ * h i := by
    have hexp : ∀ a : ι, h a * (isingSpin (σ a) + d a) - h a * isingSpin (σ a)
        = if a = i then δ * h i else 0 := by
      intro a
      by_cases ha : a = i
      · subst ha
        simp [hd]
        ring
      · simp [hd, ha]
    rw [← Finset.sum_sub_distrib,
      Finset.sum_congr rfl (fun a _ => hexp a), hsum_ite]
  unfold dlrExponent
  have hspin : ∀ a : ι, ∀ j : ι,
      J a j * isingSpin (Function.update σ i b a)
          * isingSpin (Function.update σ i b j)
        = J a j * (isingSpin (σ a) + d a) * (isingSpin (σ j) + d j) := by
    intro a j
    rw [hs' a, hs' j]
  rw [Finset.sum_congr rfl (fun a _ =>
    Finset.sum_congr rfl (fun j _ => hspin a j))]
  have hspinL : ∀ a : ι,
      h a * isingSpin (Function.update σ i b a) = h a * (isingSpin (σ a) + d a) := by
    intro a
    rw [hs' a]
  rw [Finset.sum_congr rfl (fun a _ => hspinL a)]
  have hsplit : (1 / 2) * (∑ a, ∑ j, J a j * (isingSpin (σ a) + d a) * (isingSpin (σ j) + d j))
        + (∑ a, h a * (isingSpin (σ a) + d a))
      - ((1 / 2) * (∑ a, ∑ j, J a j * isingSpin (σ a) * isingSpin (σ j))
        + (∑ a, h a * isingSpin (σ a)))
      = (1 / 2) * ((∑ a, ∑ j, J a j * (isingSpin (σ a) + d a) * (isingSpin (σ j) + d j))
          - (∑ a, ∑ j, J a j * isingSpin (σ a) * isingSpin (σ j)))
        + ((∑ a, h a * (isingSpin (σ a) + d a)) - (∑ a, h a * isingSpin (σ a))) := by ring
  rw [hsplit, hQ, hL]
  ring

/-- Joined configurationisingSpin (σ a)re single-site updates of each
other, so the exponent difference applies to them. -/
theorem dlrJoin_eq_update (i : ι) (b : Bool)
    (r : {j // j ≠ i} → Bool) :
    dlrJoin i (b, r)
      = Function.update (dlrJoin i (false, r)) i b := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [dlrJoin_self, Function.update_self]
  · rw [dlrJoin_ne _ _ _ hj,
      Function.update_of_ne hj b (dlrJoin i (false, r)),
      dlrJoin_ne _ _ _ hj]

theorem dlrExponent_join_sub
    (hsymm : ∀ a j, J a j = J j a) (hdiag : ∀ a, J a a = 0)
    (i : ι) (r : {j // j ≠ i} → Bool) (b : Bool) :
    dlrExponent J h (dlrJoin i (b, r))
        - dlrExponent J h (dlrJoin i (false, r))
      = (isingSpin b + 1) * dlrField J h i r := by
  rw [dlrJoin_eq_update, dlrExponent_update_sub hsymm hdiag]
  have hself : dlrJoin i (false, r) i = false := dlrJoin_self i false r
  have hfield : (∑ j, J i j * isingSpin (dlrJoin i (false, r) j)) + h i
      = dlrField J h i r := by
    rw [← dlrField_eq_of_diag (hdiag i) (dlrJoin i (false, r)),
      dlrRest_join]
  rw [hself, hfield,
    show isingSpin (false : Bool) = (-1 : ℝ) by rfl]
  ring

noncomputable def dlrGibbsWeight (J : ι → ι → ℝ) (h : ι → ℝ)
    (σ : ι → Bool) : ℝ :=
  Real.exp (dlrExponent J h σ)

noncomputable def dlrPartition (J : ι → ι → ℝ) (h : ι → ℝ) : ℝ :=
  ∑ σ, dlrGibbsWeight J h σ

/-- **Exact finite Gibbs law.** -/
noncomputable def dlrGibbs (J : ι → ι → ℝ) (h : ι → ℝ)
    (σ : ι → Bool) : ℝ :=
  dlrGibbsWeight J h σ / dlrPartition J h

theorem dlrPartition_pos : 0 < dlrPartition J h := by
  unfold dlrPartition dlrGibbsWeight
  apply Finset.sum_pos (fun σ _ => Real.exp_pos _)
  exact ⟨fun _ => false, Finset.mem_univ _⟩

theorem dlrGibbs_pos (σ : ι → Bool) : 0 < dlrGibbs J h σ := by
  unfold dlrGibbs dlrGibbsWeight
  exact div_pos (Real.exp_pos _) dlrPartition_pos

theorem dlrGibbs_dist : DLRDist (dlrGibbs J h) where
  nonneg σ := (dlrGibbs_pos σ).le
  sum_one := by
    unfold dlrGibbs
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt dlrPartition_pos)

/-- The conditional probability in exponential form:
`p = e^{2f} / (1 + e^{2f})`. -/
theorem dlrCondProb_exp (i : ι) (r : {j // j ≠ i} → Bool) :
    dlrCondProb J h i r
      = Real.exp (2 * dlrField J h i r)
        / (1 + Real.exp (2 * dlrField J h i r)) := by
  set f := dlrField J h i r with hf
  have hE : (0 : ℝ) < Real.exp f := Real.exp_pos f
  have h2 : Real.exp (2 * f) = Real.exp f * Real.exp f := by
    rw [show (2 : ℝ) * f = f + f by ring, Real.exp_add]
  unfold dlrCondProb
  rw [Real.tanh_eq, Real.exp_neg, h2]
  field_simp
  ring

theorem dlrGibbs_resample_join
    (hsymm : ∀ a j, J a j = J j a) (hdiag : ∀ a, J a a = 0)
    (i : ι) (b : Bool) (r : {j // j ≠ i} → Bool) :
    dlrResample J h i (dlrGibbs J h) (dlrJoin i (b, r))
      = dlrGibbs J h (dlrJoin i (b, r)) := by
  rw [dlrResample_join]
  have hZ : dlrPartition J h ≠ 0 := ne_of_gt dlrPartition_pos
  have hw : ∀ b : Bool, dlrGibbsWeight J h (dlrJoin i (b, r))
      = dlrGibbsWeight J h (dlrJoin i (false, r))
        * Real.exp ((isingSpin b + 1) * dlrField J h i r) := by
    intro b
    have hd := dlrExponent_join_sub (h := h) hsymm hdiag i r b
    unfold dlrGibbsWeight
    rw [← Real.exp_add]
    congr 1
    linarith [hd]
  set W := dlrGibbsWeight J h (dlrJoin i (false, r)) with hW
  set e := Real.exp (2 * dlrField J h i r) with he
  have hepos : (0 : ℝ) < e := Real.exp_pos _
  have hrest : dlrRestMass (dlrGibbs J h) i r
      = W * (1 + e) / dlrPartition J h := by
    unfold dlrRestMass dlrGibbs
    rw [Fintype.sum_bool, hw true, hw false,
      show isingSpin (true : Bool) = (1 : ℝ) by rfl,
      show isingSpin (false : Bool) = (-1 : ℝ) by rfl,
      show (1 + 1 : ℝ) * dlrField J h i r
        = 2 * dlrField J h i r by ring,
      show (-1 + 1 : ℝ) * dlrField J h i r = 0 by ring,
      Real.exp_zero, mul_one]
    field_simp
    ring
  have hgibbs : dlrGibbs J h (dlrJoin i (b, r))
      = W * Real.exp ((isingSpin b + 1) * dlrField J h i r)
        / dlrPartition J h := by
    unfold dlrGibbs
    rw [hw b]
  rw [hrest, hgibbs]
  cases b with
  | false =>
      rw [show isingSpin (false : Bool) = (-1 : ℝ) by rfl,
        show (-1 + 1 : ℝ) * dlrField J h i r = 0 by ring,
        Real.exp_zero, mul_one]
      have hcb : dlrCondBit J h i r false
          = 1 - e / (1 + e) := by
        have hred : dlrCondBit J h i r false
            = 1 - dlrCondProb J h i r := by simp [dlrCondBit]
        rw [hred, dlrCondProb_exp, ← he]
      rw [hcb]
      field_simp
      ring
  | true =>
      rw [show isingSpin (true : Bool) = (1 : ℝ) by rfl,
        show (1 + 1 : ℝ) * dlrField J h i r
        = 2 * dlrField J h i r by ring]
      have hcb : dlrCondBit J h i r true = e / (1 + e) := by
        have hred : dlrCondBit J h i r true
            = dlrCondProb J h i r := by simp [dlrCondBit]
        rw [hred, dlrCondProb_exp, ← he]
      rw [hcb]
      field_simp
      ring

/-- **The exact Gibbs law is a DLR law** for its own
specification (symmetric `J`, zero diagonal). -/
theorem dlrGibbs_isDLR
    (hsymm : ∀ a j, J a j = J j a) (hdiag : ∀ a, J a a = 0) :
    IsDLR J h (dlrGibbs J h) where
  dist := dlrGibbs_dist
  resample_eq := by
    intro i
    funext σ
    conv_lhs => rw [← dlrJoin_eta i σ]
    conv_rhs => rw [← dlrJoin_eta i σ]
    exact dlrGibbs_resample_join hsymm hdiag i (σ i) _

/-- **Conditional marginal of the exact Gibbs law:** the
probability of `true` at `i`, given the rest `r`, in
unnormalised DLR form. -/
theorem dlrGibbs_cond_marginal
    (hsymm : ∀ a j, J a j = J j a) (hdiag : ∀ a, J a a = 0)
    (i : ι) (r : {j // j ≠ i} → Bool) :
    dlrGibbs J h (dlrJoin i (true, r))
      = (dlrGibbs J h (dlrJoin i (true, r))
          + dlrGibbs J h (dlrJoin i (false, r)))
        * dlrCondProb J h i r := by
  have hDLR := dlrGibbs_isDLR (h := h) hsymm hdiag
  have h1 : dlrResample J h i (dlrGibbs J h) (dlrJoin i (true, r))
      = dlrGibbs J h (dlrJoin i (true, r)) := by
    rw [hDLR.resample_eq i]
  rw [dlrResample_join] at h1
  have hrest : dlrRestMass (dlrGibbs J h) i r
      = dlrGibbs J h (dlrJoin i (true, r))
        + dlrGibbs J h (dlrJoin i (false, r)) := by
    unfold dlrRestMass
    rw [Fintype.sum_bool]
  rw [hrest] at h1
  simpa [dlrCondBit] using h1.symm

/-- Conditional marginal, normalised ratio form:
`μ(true | rest r) = pᵢ r` exactly. -/
theorem dlrGibbs_cond_ratio
    (hsymm : ∀ a j, J a j = J j a) (hdiag : ∀ a, J a a = 0)
    (i : ι) (r : {j // j ≠ i} → Bool) :
    dlrGibbs J h (dlrJoin i (true, r))
        / (dlrGibbs J h (dlrJoin i (true, r))
          + dlrGibbs J h (dlrJoin i (false, r)))
      = dlrCondProb J h i r := by
  have hm := dlrGibbs_cond_marginal (h := h) hsymm hdiag i r
  have hS : (dlrGibbs J h (dlrJoin i (true, r))
      + dlrGibbs J h (dlrJoin i (false, r))) ≠ 0 :=
    ne_of_gt (add_pos
      (dlrGibbs_pos (J := J) (h := h) (dlrJoin i (true, r)))
      (dlrGibbs_pos (J := J) (h := h) (dlrJoin i (false, r))))
  rw [div_eq_iff hS]
  conv_lhs => rw [hm]
  exact mul_comm _ _

end Gibbs

/-! ## Coupled heat bath: maximal coupling of the conditionals -/

section Coupling

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {J : ι → ι → ℝ} {h h' : ι → ℝ}

/-- Maximal coupling of two Bernoulli laws with parameters
`p, q`: the disagreement probability is exactly `|p - q|`. -/
def dlrCoupleMat (p q : ℝ) : Bool → Bool → ℝ
  | true, true => min p q
  | true, false => p - min p q
  | false, true => q - min p q
  | false, false => 1 - max p q

theorem dlrCoupleMat_nonneg {p q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (bx bb : Bool) :
    0 ≤ dlrCoupleMat p q bx bb := by
  cases bx <;> cases bb <;>
    simp only [dlrCoupleMat] <;>
    linarith [min_le_left p q, min_le_right p q,
      le_min hp hq, max_le hp1 hq1]

theorem dlrCoupleMat_row {p q : ℝ} (bx : Bool) :
    ∑ bb, dlrCoupleMat p q bx bb = if bx then p else 1 - p := by
  cases bx
  · rw [Fintype.sum_bool]
    simp only [dlrCoupleMat]
    split
    · simp_all
    · have h := min_add_max p q
      linarith
  · rw [Fintype.sum_bool]
    simp only [dlrCoupleMat]
    split
    · ring
    · simp_all

theorem dlrCoupleMat_col {p q : ℝ} (bb : Bool) :
    ∑ bx, dlrCoupleMat p q bx bb = if bb then q else 1 - q := by
  cases bb
  · rw [Fintype.sum_bool]
    simp only [dlrCoupleMat]
    split
    · simp_all
    · have h := min_add_max p q
      linarith
  · rw [Fintype.sum_bool]
    simp only [dlrCoupleMat]
    split
    · ring
    · simp_all

theorem dlrCoupleMat_disagree {p q : ℝ} :
    dlrCoupleMat p q true false + dlrCoupleMat p q false true
      = |p - q| := by
  simp only [dlrCoupleMat]
  by_cases hle : p ≤ q
  · rw [min_eq_left hle, abs_of_nonpos (by linarith : p - q ≤ 0)]
    ring
  · have hle' : q ≤ p := le_of_not_ge hle
    rw [min_eq_right hle', abs_of_nonneg (by linarith : (0:ℝ) ≤ p - q)]
    ring

/-- A probability distribution on pairs of configurations. -/
structure PairDist (π : (ι → Bool) → (ι → Bool) → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ π x y
  sum_one : ∑ x, ∑ y, π x y = 1

/-- Mass of the pair of rests `(rx, ry)` under `π`. -/
def dlrPairMass (π : (ι → Bool) → (ι → Bool) → ℝ) (i : ι)
    (rx ry : {j // j ≠ i} → Bool) : ℝ :=
  ∑ a, ∑ b, π (dlrJoin i (a, rx)) (dlrJoin i (b, ry))

theorem dlrPairMass_nonneg (π : (ι → Bool) → (ι → Bool) → ℝ)
    (hπ : PairDist π) (i : ι)
    (rx ry : {j // j ≠ i} → Bool) :
    0 ≤ dlrPairMass π i rx ry := by
  unfold dlrPairMass
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  exact hπ.nonneg _ _

/-- Left marginal of a pair distribution. -/
def dlrMargL (π : (ι → Bool) → (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ∑ y, π x y

/-- Right marginal of a pair distribution. -/
def dlrMargR (π : (ι → Bool) → (ι → Bool) → ℝ) (y : ι → Bool) : ℝ :=
  ∑ x, π x y

theorem dlrMargL_dist (π : (ι → Bool) → (ι → Bool) → ℝ)
    (hπ : PairDist π) : DLRDist (dlrMargL π) where
  nonneg x := Finset.sum_nonneg (fun y _ => hπ.nonneg x y)
  sum_one := hπ.sum_one

theorem dlrMargR_dist (π : (ι → Bool) → (ι → Bool) → ℝ)
    (hπ : PairDist π) : DLRDist (dlrMargR π) where
  nonneg y := Finset.sum_nonneg (fun x _ => hπ.nonneg x y)
  sum_one := by
    unfold dlrMargR
    rw [Finset.sum_comm]
    exact hπ.sum_one

theorem dlrPairMass_sum_ry (π : (ι → Bool) → (ι → Bool) → ℝ)
    (i : ι) (rx : {j // j ≠ i} → Bool) :
    ∑ ry, dlrPairMass π i rx ry
      = dlrRestMass (dlrMargL π) i rx := by
  unfold dlrPairMass dlrRestMass dlrMargL
  calc (∑ ry, ∑ a, ∑ b, π (dlrJoin i (a, rx)) (dlrJoin i (b, ry)))
      = ∑ a, ∑ ry, ∑ b, π (dlrJoin i (a, rx)) (dlrJoin i (b, ry)) := by
        rw [Finset.sum_comm]
    _ = ∑ a, ∑ b, ∑ ry, π (dlrJoin i (a, rx)) (dlrJoin i (b, ry)) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
    _ = ∑ a, ∑ y, π (dlrJoin i (a, rx)) y := by
        apply Finset.sum_congr rfl
        intro a _
        exact (dlr_sum_split i _).symm

theorem dlrPairMass_sum_rx (π : (ι → Bool) → (ι → Bool) → ℝ)
    (i : ι) (ry : {j // j ≠ i} → Bool) :
    ∑ rx, dlrPairMass π i rx ry
      = dlrRestMass (dlrMargR π) i ry := by
  unfold dlrPairMass dlrRestMass dlrMargR
  calc (∑ rx, ∑ a, ∑ b, π (dlrJoin i (a, rx)) (dlrJoin i (b, ry)))
      = ∑ a, ∑ rx, ∑ b, π (dlrJoin i (a, rx)) (dlrJoin i (b, ry)) :=
        Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ rx, π (dlrJoin i (a, rx)) (dlrJoin i (b, ry)) := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
    _ = ∑ b, ∑ a, ∑ rx, π (dlrJoin i (a, rx)) (dlrJoin i (b, ry)) :=
        Finset.sum_comm
    _ = ∑ b, ∑ x, π x (dlrJoin i (b, ry)) := by
        apply Finset.sum_congr rfl
        intro b _
        exact (dlr_sum_split i (fun x => π x (dlrJoin i (b, ry)))).symm

theorem dlrPairMass_total (π : (ι → Bool) → (ι → Bool) → ℝ)
    (hπ : PairDist π) (i : ι) :
    ∑ rx, ∑ ry, dlrPairMass π i rx ry = 1 := by
  rw [Finset.sum_congr rfl (fun rx _ => dlrPairMass_sum_ry π i rx)]
  have h1 : (∑ rx, dlrRestMass (dlrMargL π) i rx)
      = ∑ σ, dlrMargL π σ := by
    unfold dlrRestMass
    rw [Finset.sum_comm]
    exact (dlr_sum_split i _).symm
  rw [h1]
  exact (dlrMargL_dist π hπ).sum_one

/-- Coupled resampling at `i`: keep both rests, redraw both
bits at `i` from the maximal coupling of the two exact
conditionals (for fields `h` and `h'`). -/
noncomputable def dlrCoupleResample (J : ι → ι → ℝ) (h h' : ι → ℝ)
    (i : ι) (π : (ι → Bool) → (ι → Bool) → ℝ)
    (x y : ι → Bool) : ℝ :=
  dlrPairMass π i (fun j => x (j : ι)) (fun j => y (j : ι))
    * dlrCoupleMat (dlrCondProb J h i (fun j => x (j : ι)))
        (dlrCondProb J h' i (fun j => y (j : ι))) (x i) (y i)

theorem dlrCoupleResample_join (i : ι)
    (π : (ι → Bool) → (ι → Bool) → ℝ)
    (bx bb : Bool) (rx ry : {j // j ≠ i} → Bool) :
    dlrCoupleResample J h h' i π (dlrJoin i (bx, rx))
        (dlrJoin i (bb, ry))
      = dlrPairMass π i rx ry
        * dlrCoupleMat (dlrCondProb J h i rx)
            (dlrCondProb J h' i ry) bx bb := by
  unfold dlrCoupleResample
  rw [dlrRest_join, dlrRest_join, dlrJoin_self, dlrJoin_self]

theorem dlrCoupleResample_margL_join
    (π : (ι → Bool) → (ι → Bool) → ℝ) (hπ : PairDist π) (i : ι)
    (bx : Bool) (rx : {j // j ≠ i} → Bool) :
    ∑ y, dlrCoupleResample J h h' i π (dlrJoin i (bx, rx)) y
      = dlrResample J h i (dlrMargL π) (dlrJoin i (bx, rx)) := by
  rw [dlr_sum_split i]
  calc (∑ bb, ∑ ry, dlrCoupleResample J h h' i π
        (dlrJoin i (bx, rx)) (dlrJoin i (bb, ry)))
      = ∑ bb, ∑ ry, dlrPairMass π i rx ry
          * dlrCoupleMat (dlrCondProb J h i rx)
              (dlrCondProb J h' i ry) bx bb :=
        Finset.sum_congr rfl (fun bb _ => Finset.sum_congr rfl
          (fun ry _ => dlrCoupleResample_join i π bx bb rx ry))
    _ = ∑ ry, dlrPairMass π i rx ry
          * (∑ bb, dlrCoupleMat (dlrCondProb J h i rx)
              (dlrCondProb J h' i ry) bx bb) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro ry _
        rw [← Finset.mul_sum]
    _ = ∑ ry, dlrPairMass π i rx ry
          * dlrCondBit J h i rx bx := by
        apply Finset.sum_congr rfl
        intro ry _
        rw [dlrCoupleMat_row]
        cases bx <;> simp [dlrCondBit, dlrCondProb]
    _ = dlrCondBit J h i rx bx
          * ∑ ry, dlrPairMass π i rx ry := by
        rw [← Finset.sum_mul]
        ring
    _ = dlrResample J h i (dlrMargL π) (dlrJoin i (bx, rx)) := by
        rw [dlrPairMass_sum_ry, dlrResample_join]
        ring

theorem dlrCoupleResample_margL
    (π : (ι → Bool) → (ι → Bool) → ℝ) (hπ : PairDist π) (i : ι)
    (x : ι → Bool) :
    ∑ y, dlrCoupleResample J h h' i π x y
      = dlrResample J h i (dlrMargL π) x := by
  conv_lhs => rw [← dlrJoin_eta i x]
  conv_rhs => rw [← dlrJoin_eta i x]
  exact dlrCoupleResample_margL_join π hπ i (x i) _

theorem dlrCoupleResample_margR_join
    (π : (ι → Bool) → (ι → Bool) → ℝ) (hπ : PairDist π) (i : ι)
    (bb : Bool) (ry : {j // j ≠ i} → Bool) :
    ∑ x, dlrCoupleResample J h h' i π x (dlrJoin i (bb, ry))
      = dlrResample J h' i (dlrMargR π) (dlrJoin i (bb, ry)) := by
  rw [dlr_sum_split i]
  calc (∑ bx, ∑ rx, dlrCoupleResample J h h' i π
        (dlrJoin i (bx, rx)) (dlrJoin i (bb, ry)))
      = ∑ bx, ∑ rx, dlrPairMass π i rx ry
          * dlrCoupleMat (dlrCondProb J h i rx)
              (dlrCondProb J h' i ry) bx bb :=
        Finset.sum_congr rfl (fun bx _ => Finset.sum_congr rfl
          (fun rx _ => dlrCoupleResample_join i π bx bb rx ry))
    _ = ∑ rx, dlrPairMass π i rx ry
          * (∑ bx, dlrCoupleMat (dlrCondProb J h i rx)
              (dlrCondProb J h' i ry) bx bb) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro rx _
        rw [← Finset.mul_sum]
    _ = ∑ rx, dlrPairMass π i rx ry
          * dlrCondBit J h' i ry bb := by
        apply Finset.sum_congr rfl
        intro rx _
        rw [dlrCoupleMat_col]
        cases bb <;> simp [dlrCondBit, dlrCondProb]
    _ = dlrCondBit J h' i ry bb
          * ∑ rx, dlrPairMass π i rx ry := by
        rw [← Finset.sum_mul]
        ring
    _ = dlrResample J h' i (dlrMargR π) (dlrJoin i (bb, ry)) := by
        rw [dlrPairMass_sum_rx, dlrResample_join]
        ring

theorem dlrCoupleResample_margR
    (π : (ι → Bool) → (ι → Bool) → ℝ) (hπ : PairDist π) (i : ι)
    (y : ι → Bool) :
    ∑ x, dlrCoupleResample J h h' i π x y
      = dlrResample J h' i (dlrMargR π) y := by
  conv_lhs => rw [← dlrJoin_eta i y]
  conv_rhs => rw [← dlrJoin_eta i y]
  exact dlrCoupleResample_margR_join π hπ i (y i) _

theorem dlrCoupleResample_pairDist
    (π : (ι → Bool) → (ι → Bool) → ℝ) (hπ : PairDist π) (i : ι) :
    PairDist (dlrCoupleResample J h h' i π) where
  nonneg x y := by
    unfold dlrCoupleResample
    apply mul_nonneg (dlrPairMass_nonneg π hπ i _ _)
    have hp := dlrCondProb_mem (J := J) (h := h) i (fun j => x (j : ι))
    have hq := dlrCondProb_mem (J := J) (h := h') i (fun j => y (j : ι))
    exact dlrCoupleMat_nonneg hp.1.le hp.2.le hq.1.le hq.2.le _ _
  sum_one := by
    rw [Finset.sum_congr rfl
      (fun x _ => dlrCoupleResample_margL π hπ i x)]
    exact dlrResample_sum_one (dlrMargL_dist π hπ) i

end Coupling

/-! ## Disagreement probabilities and the comparison inequality -/

section Disagreement

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {J : ι → ι → ℝ} {h h' : ι → ℝ}

/-- The Dobrushin interdependence matrix, derived from the
exact conditional comparison: `C i j = |J i j|` for `j ≠ i`,
and `C i i = 0`. -/
def dlrC (J : ι → ι → ℝ) (i j : ι) : ℝ :=
  if j = i then 0 else |J i j|

/-- Disagreement probability at site `k` under a coupling. -/
def dlrDisagree (π : (ι → Bool) → (ι → Bool) → ℝ) (k : ι) : ℝ :=
  ∑ x, ∑ y, if x k = y k then 0 else π x y

theorem dlrDisagree_nonneg
    (π : (ι → Bool) → (ι → Bool) → ℝ) (hπ : PairDist π) (k : ι) :
    0 ≤ dlrDisagree π k := by
  unfold dlrDisagree
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  by_cases hc : x k = y k
  · rw [if_pos hc]
  · rw [if_neg hc]
    exact hπ.nonneg x y

theorem dlrDisagree_le_one
    (π : (ι → Bool) → (ι → Bool) → ℝ) (hπ : PairDist π) (k : ι) :
    dlrDisagree π k ≤ 1 := by
  unfold dlrDisagree
  calc (∑ x, ∑ y, if x k = y k then 0 else π x y)
      ≤ ∑ x, ∑ y, π x y := by
        apply Finset.sum_le_sum
        intro x _
        apply Finset.sum_le_sum
        intro y _
        by_cases hc : x k = y k
        · rw [if_pos hc]
          exact hπ.nonneg x y
        · rw [if_neg hc]
    _ = 1 := hπ.sum_one

/-- Reordering a fourfold split sum: bits outermost to
rests outermost. -/
theorem dlr_sum_reorder {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (F : Bool → ({j // j ≠ i} → Bool) → Bool
      → ({j // j ≠ i} → Bool) → ℝ) :
    (∑ bx, ∑ rx, ∑ bb, ∑ ry, F bx rx bb ry)
      = ∑ rx, ∑ ry, ∑ bx, ∑ bb, F bx rx bb ry := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro rx _
  calc (∑ bx, ∑ bb, ∑ ry, F bx rx bb ry)
      = ∑ bb, ∑ bx, ∑ ry, F bx rx bb ry := Finset.sum_comm
    _ = ∑ bb, ∑ ry, ∑ bx, F bx rx bb ry :=
        Finset.sum_congr rfl (fun bb _ => Finset.sum_comm)
    _ = ∑ ry, ∑ bb, ∑ bx, F bx rx bb ry := Finset.sum_comm
    _ = ∑ ry, ∑ bx, ∑ bb, F bx rx bb ry :=
        Finset.sum_congr rfl (fun ry _ => Finset.sum_comm)

/-- Disagreement at `k ≠ i` depends only on the pair of
rests at `i`, through the pair mass. -/
theorem dlrDisagree_eq_pairMass
    (π : (ι → Bool) → (ι → Bool) → ℝ) {i k : ι} (hk : k ≠ i) :
    dlrDisagree π k
      = ∑ rx, ∑ ry, (if rx ⟨k, hk⟩ = ry ⟨k, hk⟩ then 0
          else dlrPairMass π i rx ry) := by
  have hterm : ∀ (bx : Bool) (rx : {j // j ≠ i} → Bool)
      (bb : Bool) (ry : {j // j ≠ i} → Bool),
      (if dlrJoin i (bx, rx) k = dlrJoin i (bb, ry) k then 0
          else π (dlrJoin i (bx, rx)) (dlrJoin i (bb, ry)))
        = if rx ⟨k, hk⟩ = ry ⟨k, hk⟩ then 0
            else π (dlrJoin i (bx, rx)) (dlrJoin i (bb, ry)) := by
    intro bx rx bb ry
    rw [dlrJoin_ne i bx rx hk, dlrJoin_ne i bb ry hk]
  unfold dlrDisagree
  rw [dlr_sum_split i,
    Finset.sum_congr rfl (fun bx _ => Finset.sum_congr rfl
      (fun rx _ => dlr_sum_split i
        (fun y => if dlrJoin i (bx, rx) k = y k then 0
          else π (dlrJoin i (bx, rx)) y))),
    Finset.sum_congr rfl (fun bx _ => Finset.sum_congr rfl
      (fun rx _ => Finset.sum_congr rfl (fun bb _ =>
        Finset.sum_congr rfl (fun ry _ => hterm bx rx bb ry)))),
    dlr_sum_reorder i]
  apply Finset.sum_congr rfl
  intro rx _
  apply Finset.sum_congr rfl
  intro ry _
  unfold dlrPairMass
  by_cases hc : rx ⟨k, hk⟩ = ry ⟨k, hk⟩
  · rw [if_pos hc,
      Finset.sum_congr rfl (fun bx _ => Finset.sum_congr rfl
        (fun bb _ => if_pos hc))]
    simp
  · rw [if_neg hc,
      Finset.sum_congr rfl (fun bx _ => Finset.sum_congr rfl
        (fun bb _ => if_neg hc))]

theorem dlrPairMass_coupleResample
    (π : (ι → Bool) → (ι → Bool) → ℝ) (hπ : PairDist π) (i : ι)
    (rx ry : {j // j ≠ i} → Bool) :
    dlrPairMass (dlrCoupleResample J h h' i π) i rx ry
      = dlrPairMass π i rx ry := by
  unfold dlrPairMass
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl
    (fun b _ => dlrCoupleResample_join i π a b rx ry))]
  have hrow : ∀ a : Bool,
      (∑ b, dlrCoupleMat (dlrCondProb J h i rx)
        (dlrCondProb J h' i ry) a b) = dlrCondBit J h i rx a := by
    intro a
    rw [dlrCoupleMat_row]
    cases a <;> simp [dlrCondBit, dlrCondProb]
  calc (∑ a, ∑ b, dlrPairMass π i rx ry
        * dlrCoupleMat (dlrCondProb J h i rx)
            (dlrCondProb J h' i ry) a b)
      = ∑ a, dlrPairMass π i rx ry
          * (∑ b, dlrCoupleMat (dlrCondProb J h i rx)
              (dlrCondProb J h' i ry) a b) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.mul_sum]
    _ = ∑ a, dlrPairMass π i rx ry * dlrCondBit J h i rx a := by
        apply Finset.sum_congr rfl
        intro a _
        rw [hrow a]
    _ = dlrPairMass π i rx ry * ∑ a, dlrCondBit J h i rx a := by
        rw [← Finset.mul_sum]
    _ = dlrPairMass π i rx ry := by
        rw [dlrCondBit_sum, mul_one]

/-- **Disagreement at other sites is preserved** by coupled
resampling at `i`. -/
theorem dlrDisagree_coupleResample_ne
    (π : (ι → Bool) → (ι → Bool) → ℝ) (hπ : PairDist π)
    {i k : ι} (hk : k ≠ i) :
    dlrDisagree (dlrCoupleResample J h h' i π) k
      = dlrDisagree π k := by
  rw [dlrDisagree_eq_pairMass π hk,
    dlrDisagree_eq_pairMass (dlrCoupleResample J h h' i π) hk,
    Finset.sum_congr rfl (fun rx _ => Finset.sum_congr rfl
      (fun ry _ => by
        rw [dlrPairMass_coupleResample π hπ i rx ry]))]

/-- Inner bit sum for the disagreement at the resampled site:
only the two disagreeing bit pairs contribute, giving the
pair mass times `|p - q|`. -/
theorem dlrCoupleMat_disagree_sum (PM p q : ℝ) :
    (∑ bx, ∑ bb, (if bx = bb then 0
        else PM * dlrCoupleMat p q bx bb))
      = PM * |p - q| := by
  have hd := dlrCoupleMat_disagree (p := p) (q := q)
  simp only [dlrCoupleMat] at hd
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [dlrCoupleMat]
  rw [ite_true, if_neg (show ¬ ((true : Bool) = false) by decide),
    if_neg (show ¬ ((false : Bool) = true) by decide), ite_true]
  calc (0 + PM * (p - min p q)) + (PM * (q - min p q) + 0)
      = PM * ((p - min p q) + (q - min p q)) := by ring
    _ = PM * |p - q| := by rw [hd]

/-- Disagreement at the resampled site, in pair-mass form. -/
theorem dlrDisagree_coupleResample_self_expr
    (π : (ι → Bool) → (ι → Bool) → ℝ) (hπ : PairDist π) (i : ι) :
    dlrDisagree (dlrCoupleResample J h h' i π) i
      = ∑ rx, ∑ ry, dlrPairMass π i rx ry
          * |dlrCondProb J h i rx - dlrCondProb J h' i ry| := by
  have hterm : ∀ (bx : Bool) (rx : {j // j ≠ i} → Bool)
      (bb : Bool) (ry : {j // j ≠ i} → Bool),
      (if dlrJoin i (bx, rx) i = dlrJoin i (bb, ry) i then
          (0 : ℝ)
          else dlrCoupleResample J h h' i π (dlrJoin i (bx, rx))
            (dlrJoin i (bb, ry)))
        = if bx = bb then 0
            else dlrPairMass π i rx ry
              * dlrCoupleMat (dlrCondProb J h i rx)
                  (dlrCondProb J h' i ry) bx bb := by
    intro bx rx bb ry
    rw [dlrJoin_self, dlrJoin_self, dlrCoupleResample_join]
  unfold dlrDisagree
  rw [dlr_sum_split i,
    Finset.sum_congr rfl (fun bx _ => Finset.sum_congr rfl
      (fun rx _ => dlr_sum_split i
        (fun y => if dlrJoin i (bx, rx) i = y i then 0
          else dlrCoupleResample J h h' i π (dlrJoin i (bx, rx)) y))),
    Finset.sum_congr rfl (fun bx _ => Finset.sum_congr rfl
      (fun rx _ => Finset.sum_congr rfl (fun bb _ =>
        Finset.sum_congr rfl (fun ry _ => hterm bx rx bb ry)))),
    dlr_sum_reorder i]
  apply Finset.sum_congr rfl
  intro rx _
  apply Finset.sum_congr rfl
  intro ry _
  exact dlrCoupleMat_disagree_sum _ _ _

/-- **Dobrushin comparison for one coupled resampling step:**
the disagreement at the resampled site is at most the
interdependence-weighted sum of the disagreements, plus the
field forcing. This is the comparison inequality, derived
from the exact conditional comparison. -/
theorem dlrDisagree_coupleResample_self_le
    (π : (ι → Bool) → (ι → Bool) → ℝ) (hπ : PairDist π) (i : ι) :
    dlrDisagree (dlrCoupleResample J h h' i π) i
      ≤ (∑ j, dlrC J i j * dlrDisagree π j)
        + (1 / 2) * |h i - h' i| := by
  rw [dlrDisagree_coupleResample_self_expr π hπ i]
  have hC : (∑ j, dlrC J i j * dlrDisagree π j)
      = ∑ j : {j // j ≠ i}, |J i (j : ι)| * dlrDisagree π (j : ι) := by
    have hzero : (∑ j : {j // ¬ j ≠ i},
          dlrC J i (j : ι) * dlrDisagree π (j : ι)) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      have hx : (x : ι) = i := by simpa using x.2
      unfold dlrC
      rw [hx, if_pos rfl, zero_mul]
    have hfirst : (∑ j : {j // j ≠ i},
          dlrC J i (j : ι) * dlrDisagree π (j : ι))
        = ∑ j : {j // j ≠ i}, |J i (j : ι)|
            * dlrDisagree π (j : ι) := by
      apply Finset.sum_congr rfl
      intro j _
      unfold dlrC
      rw [if_neg j.2]
    calc (∑ j, dlrC J i j * dlrDisagree π j)
        = (∑ j : {j // j ≠ i}, dlrC J i (j : ι)
              * dlrDisagree π (j : ι))
            + (∑ j : {j // ¬ j ≠ i}, dlrC J i (j : ι)
              * dlrDisagree π (j : ι)) :=
          (Fintype.sum_subtype_add_sum_subtype
            (fun j : ι => j ≠ i)
            (fun j => dlrC J i j * dlrDisagree π j)).symm
      _ = ∑ j : {j // j ≠ i}, |J i (j : ι)|
            * dlrDisagree π (j : ι) := by
          rw [hfirst, hzero, add_zero]
  rw [hC]
  have hbound : ∀ (rx ry : {j // j ≠ i} → Bool),
      dlrPairMass π i rx ry
          * |dlrCondProb J h i rx - dlrCondProb J h' i ry|
        ≤ dlrPairMass π i rx ry
            * ((∑ j : {j // j ≠ i}, |J i (j : ι)|
                * (if rx j = ry j then 0 else 1))
              + (1 / 2) * |h i - h' i|) :=
    fun rx ry => mul_le_mul_of_nonneg_left
      (dlrCondProb_sub_abs_le i rx ry) (dlrPairMass_nonneg π hπ i rx ry)
  calc (∑ rx, ∑ ry, dlrPairMass π i rx ry
        * |dlrCondProb J h i rx - dlrCondProb J h' i ry|)
      ≤ ∑ rx, ∑ ry, dlrPairMass π i rx ry
          * ((∑ j : {j // j ≠ i}, |J i (j : ι)|
              * (if rx j = ry j then 0 else 1))
            + (1 / 2) * |h i - h' i|) :=
        Finset.sum_le_sum (fun rx _ => Finset.sum_le_sum
          (fun ry _ => hbound rx ry))
    _ = (∑ j : {j // j ≠ i}, |J i (j : ι)| * dlrDisagree π (j : ι))
          + (1 / 2) * |h i - h' i| := by
        have hsplit : ∀ (rx ry : {j // j ≠ i} → Bool),
            dlrPairMass π i rx ry
                * ((∑ j : {j // j ≠ i}, |J i (j : ι)|
                    * (if rx j = ry j then 0 else 1))
                  + (1 / 2) * |h i - h' i|)
              = (∑ j : {j // j ≠ i}, dlrPairMass π i rx ry
                    * (|J i (j : ι)| * (if rx j = ry j then 0 else 1)))
                  + dlrPairMass π i rx ry
                    * ((1 / 2) * |h i - h' i|) := by
          intro rx ry
          rw [mul_add, Finset.mul_sum]
        rw [Finset.sum_congr rfl (fun rx _ => Finset.sum_congr rfl
          (fun ry _ => hsplit rx ry))]
        simp only [Finset.sum_add_distrib]
        congr 1
        · calc (∑ rx, ∑ ry, ∑ j : {j // j ≠ i}, dlrPairMass π i rx ry
                * (|J i (j : ι)| * (if rx j = ry j then 0 else 1)))
              = ∑ rx, ∑ j : {j // j ≠ i}, ∑ ry, dlrPairMass π i rx ry
                  * (|J i (j : ι)| * (if rx j = ry j then 0 else 1)) :=
                Finset.sum_congr rfl (fun rx _ => Finset.sum_comm)
            _ = ∑ j : {j // j ≠ i}, ∑ rx, ∑ ry,
                  dlrPairMass π i rx ry
                    * (|J i (j : ι)| * (if rx j = ry j then 0 else 1)) :=
                Finset.sum_comm
            _ = ∑ j : {j // j ≠ i}, |J i (j : ι)|
                  * dlrDisagree π (j : ι) := by
                apply Finset.sum_congr rfl
                intro j _
                calc (∑ rx, ∑ ry, dlrPairMass π i rx ry
                      * (|J i (j : ι)|
                        * (if rx j = ry j then 0 else 1)))
                    = ∑ rx, ∑ ry, |J i (j : ι)|
                        * (if rx ⟨(j : ι), j.2⟩
                            = ry ⟨(j : ι), j.2⟩
                          then 0 else dlrPairMass π i rx ry) := by
                      apply Finset.sum_congr rfl
                      intro rx _
                      apply Finset.sum_congr rfl
                      intro ry _
                      by_cases hc : rx j = ry j
                      · have hc' : rx ⟨(j : ι), j.2⟩
                            = ry ⟨(j : ι), j.2⟩ := hc
                        rw [if_pos hc, if_pos hc']
                        simp
                      · have hc' : ¬ rx ⟨(j : ι), j.2⟩
                            = ry ⟨(j : ι), j.2⟩ := hc
                        rw [if_neg hc, if_neg hc']
                        ring
                  _ = |J i (j : ι)| * ∑ rx, ∑ ry,
                        (if rx ⟨(j : ι), j.2⟩
                            = ry ⟨(j : ι), j.2⟩
                          then 0 else dlrPairMass π i rx ry) := by
                      rw [Finset.mul_sum]
                      apply Finset.sum_congr rfl
                      intro rx _
                      rw [Finset.mul_sum]
                  _ = |J i (j : ι)| * dlrDisagree π (j : ι) := by
                      rw [dlrDisagree_eq_pairMass π j.2]
        · calc (∑ rx, ∑ ry, dlrPairMass π i rx ry
                * ((1 / 2) * |h i - h' i|))
              = ∑ rx, (∑ ry, dlrPairMass π i rx ry)
                  * ((1 / 2) * |h i - h' i|) :=
                Finset.sum_congr rfl (fun rx _ => by
                  rw [← Finset.sum_mul])
            _ = (∑ rx, ∑ ry, dlrPairMass π i rx ry)
                  * ((1 / 2) * |h i - h' i|) := by
                rw [← Finset.sum_mul]
            _ = (1 / 2) * |h i - h' i| := by
                rw [dlrPairMass_total π hπ i, one_mul]

end Disagreement

/-! ## Random-site step, Cesàro averages, and the comparison -/

section Cesaro

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {J : ι → ι → ℝ} {h h' : ι → ℝ}

theorem dlrCard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
  exact_mod_cast Fintype.card_pos

/-- One step of the coupled chain: resample one uniformly
random site with the coupled resampling. -/
noncomputable def dlrCoupleStep (J : ι → ι → ℝ) (h h' : ι → ℝ)
    (π : (ι → Bool) → (ι → Bool) → ℝ) (x y : ι → Bool) : ℝ :=
  (1 / (Fintype.card ι : ℝ))
    * ∑ i, dlrCoupleResample J h h' i π x y

theorem dlrCoupleStep_pairDist
    (π : (ι → Bool) → (ι → Bool) → ℝ) (hπ : PairDist π) :
    PairDist (dlrCoupleStep J h h' π) where
  nonneg x y :=
    mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
      (Finset.sum_nonneg (fun i _ =>
        (dlrCoupleResample_pairDist π hπ i).nonneg x y))
  sum_one := by
    have hn : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt dlrCard_pos
    calc (∑ x, ∑ y, dlrCoupleStep J h h' π x y)
        = (1 / (Fintype.card ι : ℝ))
            * ∑ i, ∑ x, ∑ y, dlrCoupleResample J h h' i π x y := by
          unfold dlrCoupleStep
          rw [Finset.sum_congr rfl (fun x _ =>
            Finset.sum_congr rfl (fun y _ => Finset.mul_sum ..))]
          rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm)]
          rw [Finset.sum_comm]
          rw [Finset.sum_congr rfl (fun i _ => by
            rw [Finset.sum_congr rfl (fun x _ => by
              rw [← Finset.mul_sum]), ← Finset.mul_sum]),
            ← Finset.mul_sum]
      _ = (1 / (Fintype.card ι : ℝ))
            * ∑ _i : ι, (1 : ℝ) := by
          apply congrArg
          apply Finset.sum_congr rfl
          intro i _
          exact (dlrCoupleResample_pairDist π hπ i).sum_one
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_one, one_div, inv_mul_cancel₀ hn]

theorem dlrCoupleStep_margL
    (π : (ι → Bool) → (ι → Bool) → ℝ) (hπ : PairDist π)
    (x : ι → Bool) :
    dlrMargL (dlrCoupleStep J h h' π) x
      = (1 / (Fintype.card ι : ℝ))
        * ∑ i, dlrResample J h i (dlrMargL π) x := by
  unfold dlrMargL dlrCoupleStep
  calc (∑ y, (1 / (Fintype.card ι : ℝ))
        * ∑ i, dlrCoupleResample J h h' i π x y)
      = ∑ y, ∑ i, (1 / (Fintype.card ι : ℝ))
          * dlrCoupleResample J h h' i π x y :=
        Finset.sum_congr rfl (fun y _ => Finset.mul_sum ..)
    _ = ∑ i, ∑ y, (1 / (Fintype.card ι : ℝ))
          * dlrCoupleResample J h h' i π x y := Finset.sum_comm
    _ = (1 / (Fintype.card ι : ℝ))
          * ∑ i, ∑ y, dlrCoupleResample J h h' i π x y := by
        rw [Finset.sum_congr rfl (fun i _ => by
          rw [← Finset.mul_sum]), ← Finset.mul_sum]
    _ = (1 / (Fintype.card ι : ℝ))
          * ∑ i, dlrResample J h i (dlrMargL π) x := by
        apply congrArg
        apply Finset.sum_congr rfl
        intro i _
        exact dlrCoupleResample_margL π hπ i x

theorem dlrCoupleStep_margR
    (π : (ι → Bool) → (ι → Bool) → ℝ) (hπ : PairDist π)
    (y : ι → Bool) :
    dlrMargR (dlrCoupleStep J h h' π) y
      = (1 / (Fintype.card ι : ℝ))
        * ∑ i, dlrResample J h' i (dlrMargR π) y := by
  unfold dlrMargR dlrCoupleStep
  calc (∑ x, (1 / (Fintype.card ι : ℝ))
        * ∑ i, dlrCoupleResample J h h' i π x y)
      = ∑ x, ∑ i, (1 / (Fintype.card ι : ℝ))
          * dlrCoupleResample J h h' i π x y :=
        Finset.sum_congr rfl (fun x _ => Finset.mul_sum ..)
    _ = ∑ i, ∑ x, (1 / (Fintype.card ι : ℝ))
          * dlrCoupleResample J h h' i π x y := Finset.sum_comm
    _ = (1 / (Fintype.card ι : ℝ))
          * ∑ i, ∑ x, dlrCoupleResample J h h' i π x y := by
        rw [Finset.sum_congr rfl (fun i _ => by
          rw [← Finset.mul_sum]), ← Finset.mul_sum]
    _ = (1 / (Fintype.card ι : ℝ))
          * ∑ i, dlrResample J h' i (dlrMargR π) y := by
        apply congrArg
        apply Finset.sum_congr rfl
        intro i _
        exact dlrCoupleResample_margR π hπ i y

theorem dlrCoupleStep_margL_of_dlr
    (π : (ι → Bool) → (ι → Bool) → ℝ) (hπ : PairDist π)
    {μ : (ι → Bool) → ℝ} (hμ : IsDLR J h μ)
    (hmarg : dlrMargL π = μ) (x : ι → Bool) :
    dlrMargL (dlrCoupleStep J h h' π) x = μ x := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt dlrCard_pos
  rw [dlrCoupleStep_margL π hπ x, hmarg]
  rw [Finset.sum_congr rfl (g := fun _ : ι => μ x)
    (fun i _ => by rw [hμ.resample_eq i])]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    one_div, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

theorem dlrCoupleStep_margR_of_dlr
    (π : (ι → Bool) → (ι → Bool) → ℝ) (hπ : PairDist π)
    {ν : (ι → Bool) → ℝ} (hν : IsDLR J h' ν)
    (hmarg : dlrMargR π = ν) (y : ι → Bool) :
    dlrMargR (dlrCoupleStep J h h' π) y = ν y := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt dlrCard_pos
  rw [dlrCoupleStep_margR π hπ y, hmarg]
  rw [Finset.sum_congr rfl (g := fun _ : ι => ν y)
    (fun i _ => by rw [hν.resample_eq i])]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    one_div, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- The coupled chain: iterates of the coupled step. -/
noncomputable def dlrChain (J : ι → ι → ℝ) (h h' : ι → ℝ)
    (π0 : (ι → Bool) → (ι → Bool) → ℝ) (t : ℕ) :
    (ι → Bool) → (ι → Bool) → ℝ :=
  (dlrCoupleStep J h h')^[t] π0

theorem dlrChain_succ
    (π0 : (ι → Bool) → (ι → Bool) → ℝ) (t : ℕ) :
    dlrChain J h h' π0 (t + 1)
      = dlrCoupleStep J h h' (dlrChain J h h' π0 t) :=
  Function.iterate_succ_apply' (dlrCoupleStep J h h') t π0

theorem dlrChain_pairDist
    (π0 : (ι → Bool) → (ι → Bool) → ℝ) (hπ : PairDist π0)
    (t : ℕ) : PairDist (dlrChain J h h' π0 t) := by
  induction t with
  | zero => exact hπ
  | succ t ih =>
      rw [dlrChain_succ]
      exact dlrCoupleStep_pairDist _ ih

theorem dlrChain_margL
    (π0 : (ι → Bool) → (ι → Bool) → ℝ) (hπ : PairDist π0)
    {μ : (ι → Bool) → ℝ} (hμ : IsDLR J h μ)
    (hmarg : dlrMargL π0 = μ) (t : ℕ) :
    dlrMargL (dlrChain J h h' π0 t) = μ := by
  induction t with
  | zero => exact hmarg
  | succ t ih =>
      funext x
      rw [dlrChain_succ]
      exact dlrCoupleStep_margL_of_dlr _ (dlrChain_pairDist π0 hπ t)
        hμ ih x

theorem dlrChain_margR
    (π0 : (ι → Bool) → (ι → Bool) → ℝ) (hπ : PairDist π0)
    {ν : (ι → Bool) → ℝ} (hν : IsDLR J h' ν)
    (hmarg : dlrMargR π0 = ν) (t : ℕ) :
    dlrMargR (dlrChain J h h' π0 t) = ν := by
  induction t with
  | zero => exact hmarg
  | succ t ih =>
      funext y
      rw [dlrChain_succ]
      exact dlrCoupleStep_margR_of_dlr _ (dlrChain_pairDist π0 hπ t)
        hν ih y

/-- Cesàro average of the coupled chain. -/
noncomputable def dlrCesaro (J : ι → ι → ℝ) (h h' : ι → ℝ)
    (π0 : (ι → Bool) → (ι → Bool) → ℝ) (T : ℕ)
    (x y : ι → Bool) : ℝ :=
  (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, dlrChain J h h' π0 t x y

theorem dlrCesaro_pairDist
    (π0 : (ι → Bool) → (ι → Bool) → ℝ) (hπ : PairDist π0)
    {T : ℕ} (hT : 0 < T) : PairDist (dlrCesaro J h h' π0 T) where
  nonneg x y :=
    mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
      (Finset.sum_nonneg (fun t _ =>
        (dlrChain_pairDist π0 hπ t).nonneg x y))
  sum_one := by
    have hT' : (T : ℝ) ≠ 0 := by
      exact_mod_cast hT.ne'
    calc (∑ x, ∑ y, dlrCesaro J h h' π0 T x y)
        = (1 / (T : ℝ))
            * ∑ t ∈ Finset.range T,
              ∑ x, ∑ y, dlrChain J h h' π0 t x y := by
          unfold dlrCesaro
          rw [Finset.sum_congr rfl (fun x _ =>
            Finset.sum_congr rfl (fun y _ => Finset.mul_sum ..))]
          rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm)]
          rw [Finset.sum_comm]
          rw [Finset.sum_congr rfl (fun t _ => by
            rw [Finset.sum_congr rfl (fun x _ => by
              rw [← Finset.mul_sum]), ← Finset.mul_sum]),
            ← Finset.mul_sum]
      _ = (1 / (T : ℝ)) * ∑ _t ∈ Finset.range T, (1 : ℝ) := by
          apply congrArg
          apply Finset.sum_congr rfl
          intro t _
          exact (dlrChain_pairDist π0 hπ t).sum_one
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_one, one_div, inv_mul_cancel₀ hT']

theorem dlrCesaro_margL
    (π0 : (ι → Bool) → (ι → Bool) → ℝ) (hπ : PairDist π0)
    {μ : (ι → Bool) → ℝ} (hμ : IsDLR J h μ)
    (hmarg : dlrMargL π0 = μ) {T : ℕ} (hT : 0 < T) :
    dlrMargL (dlrCesaro J h h' π0 T) = μ := by
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  funext x
  unfold dlrMargL dlrCesaro
  calc (∑ y, (1 / (T : ℝ))
        * ∑ t ∈ Finset.range T, dlrChain J h h' π0 t x y)
      = ∑ y, ∑ t ∈ Finset.range T, (1 / (T : ℝ))
          * dlrChain J h h' π0 t x y :=
        Finset.sum_congr rfl (fun y _ => Finset.mul_sum ..)
    _ = ∑ t ∈ Finset.range T, ∑ y, (1 / (T : ℝ))
          * dlrChain J h h' π0 t x y := Finset.sum_comm
    _ = (1 / (T : ℝ))
          * ∑ t ∈ Finset.range T,
            ∑ y, dlrChain J h h' π0 t x y := by
        rw [Finset.sum_congr rfl (fun t _ => by
          rw [← Finset.mul_sum]), ← Finset.mul_sum]
    _ = (1 / (T : ℝ)) * ∑ _t ∈ Finset.range T, μ x := by
        apply congrArg
        apply Finset.sum_congr rfl
        intro t _
        have hch : dlrMargL (dlrChain J h h' π0 t) = μ :=
          dlrChain_margL π0 hπ hμ hmarg t
        exact congrFun hch x
    _ = μ x := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          one_div, ← mul_assoc, inv_mul_cancel₀ hT', one_mul]

theorem dlrCesaro_margR
    (π0 : (ι → Bool) → (ι → Bool) → ℝ) (hπ : PairDist π0)
    {ν : (ι → Bool) → ℝ} (hν : IsDLR J h' ν)
    (hmarg : dlrMargR π0 = ν) {T : ℕ} (hT : 0 < T) :
    dlrMargR (dlrCesaro J h h' π0 T) = ν := by
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  funext y
  unfold dlrMargR dlrCesaro
  calc (∑ x, (1 / (T : ℝ))
        * ∑ t ∈ Finset.range T, dlrChain J h h' π0 t x y)
      = ∑ x, ∑ t ∈ Finset.range T, (1 / (T : ℝ))
          * dlrChain J h h' π0 t x y :=
        Finset.sum_congr rfl (fun x _ => Finset.mul_sum ..)
    _ = ∑ t ∈ Finset.range T, ∑ x, (1 / (T : ℝ))
          * dlrChain J h h' π0 t x y := Finset.sum_comm
    _ = (1 / (T : ℝ))
          * ∑ t ∈ Finset.range T,
            ∑ x, dlrChain J h h' π0 t x y := by
        rw [Finset.sum_congr rfl (fun t _ => by
          rw [← Finset.mul_sum]), ← Finset.mul_sum]
    _ = (1 / (T : ℝ)) * ∑ _t ∈ Finset.range T, ν y := by
        apply congrArg
        apply Finset.sum_congr rfl
        intro t _
        have hch : dlrMargR (dlrChain J h h' π0 t) = ν :=
          dlrChain_margR π0 hπ hν hmarg t
        exact congrFun hch y
    _ = ν y := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          one_div, ← mul_assoc, inv_mul_cancel₀ hT', one_mul]

/-- Coupled resampling is linear in the coupling. -/
theorem dlrCoupleResample_avg {T : ℕ}
    (πs : ℕ → (ι → Bool) → (ι → Bool) → ℝ) (i : ι)
    (x y : ι → Bool) :
    dlrCoupleResample J h h' i
        (fun x y => (1 / (T : ℝ))
          * ∑ t ∈ Finset.range T, πs t x y) x y
      = (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          dlrCoupleResample J h h' i (πs t) x y := by
  have hPM : dlrPairMass
        (fun x y => (1 / (T : ℝ))
          * ∑ t ∈ Finset.range T, πs t x y) i
        (fun j => x (j : ι)) (fun j => y (j : ι))
      = (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          dlrPairMass (πs t) i (fun j => x (j : ι))
            (fun j => y (j : ι)) := by
    unfold dlrPairMass
    calc (∑ a, ∑ b, (1 / (T : ℝ))
          * ∑ t ∈ Finset.range T,
            πs t (dlrJoin i (a, fun j => x (j : ι)))
              (dlrJoin i (b, fun j => y (j : ι))))
        = ∑ a, ∑ b, ∑ t ∈ Finset.range T, (1 / (T : ℝ))
            * πs t (dlrJoin i (a, fun j => x (j : ι)))
                (dlrJoin i (b, fun j => y (j : ι))) :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl
            (fun b _ => Finset.mul_sum ..))
      _ = ∑ t ∈ Finset.range T, ∑ a, ∑ b, (1 / (T : ℝ))
            * πs t (dlrJoin i (a, fun j => x (j : ι)))
                (dlrJoin i (b, fun j => y (j : ι))) := by
          rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
          exact Finset.sum_comm
      _ = (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
            ∑ a, ∑ b, πs t (dlrJoin i (a, fun j => x (j : ι)))
              (dlrJoin i (b, fun j => y (j : ι))) := by
          rw [Finset.sum_congr rfl (fun t _ => by
            rw [Finset.sum_congr rfl (fun a _ => by
              rw [← Finset.mul_sum]), ← Finset.mul_sum]),
            ← Finset.mul_sum]
  unfold dlrCoupleResample
  rw [hPM, ← Finset.sum_mul]
  ring

/-- Swapping two scalar factors out of a finite sum. -/
theorem dlr_factor_swap {ι' : Type*} {a b : ℝ}
    {s : Finset ι'} {f : ι' → ℝ} :
    a * ∑ i ∈ s, (b * f i) = b * ∑ i ∈ s, (a * f i) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The coupled step of a Cesàro average is the average of
the shifted chain. -/
theorem dlrCoupleStep_cesaro {T : ℕ}
    (π0 : (ι → Bool) → (ι → Bool) → ℝ) :
    dlrCoupleStep J h h' (dlrCesaro J h h' π0 T)
      = fun x y => (1 / (T : ℝ))
          * ∑ t ∈ Finset.range T, dlrChain J h h' π0 (t + 1) x y := by
  funext x y
  unfold dlrCoupleStep dlrCesaro
  calc ((1 / (Fintype.card ι : ℝ)) * ∑ i,
        dlrCoupleResample J h h' i
          (fun x y => (1 / (T : ℝ))
            * ∑ t ∈ Finset.range T, dlrChain J h h' π0 t x y) x y)
      = (1 / (Fintype.card ι : ℝ)) * ∑ i, (1 / (T : ℝ))
          * ∑ t ∈ Finset.range T,
            dlrCoupleResample J h h' i (dlrChain J h h' π0 t)
              x y := by
        apply congrArg
        apply Finset.sum_congr rfl
        intro i _
        exact dlrCoupleResample_avg (fun t => dlrChain J h h' π0 t)
          i x y
    _ = (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          ((1 / (Fintype.card ι : ℝ)) * ∑ i,
            dlrCoupleResample J h h' i (dlrChain J h h' π0 t)
              x y) := by
        rw [Finset.sum_congr rfl (fun i _ => Finset.mul_sum ..),
          Finset.sum_comm,
          Finset.sum_congr rfl (fun t _ => (Finset.mul_sum ..).symm)]
        exact dlr_factor_swap
    _ = (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          dlrChain J h h' π0 (t + 1) x y := by
        apply congrArg
        apply Finset.sum_congr rfl
        intro t _
        show (1 / (Fintype.card ι : ℝ)) * ∑ i,
            dlrCoupleResample J h h' i (dlrChain J h h' π0 t) x y
          = dlrChain J h h' π0 (t + 1) x y
        rw [dlrChain_succ]
        rfl

/-- Telescoping of the range sum. -/
theorem dlr_sum_range_succ (f : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, f (t + 1)
      = ∑ t ∈ Finset.range T, f t + f T - f 0 := by
  have h1 : ∀ t ∈ Finset.range T,
      f (t + 1) = f t + (f (t + 1) - f t) :=
    fun t _ => by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
    Finset.sum_range_sub]
  ring

/-- The Cesàro average is almost invariant under the coupled
step: its disagreement moves by at most `2 / T`. -/
theorem dlrDisagree_step_cesaro
    (π0 : (ι → Bool) → (ι → Bool) → ℝ) (hπ : PairDist π0)
    {T : ℕ} (hT : 0 < T) (k : ι) :
    |dlrDisagree (dlrCoupleStep J h h' (dlrCesaro J h h' π0 T)) k
        - dlrDisagree (dlrCesaro J h h' π0 T) k|
      ≤ 2 / (T : ℝ) := by
  have hTnn : (0 : ℝ) ≤ (1 / (T : ℝ)) :=
    div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hdiff : ∀ x y,
      dlrCoupleStep J h h' (dlrCesaro J h h' π0 T) x y
          - dlrCesaro J h h' π0 T x y
        = (1 / (T : ℝ))
            * (dlrChain J h h' π0 T x y - π0 x y) := by
    intro x y
    have h1 : dlrCoupleStep J h h' (dlrCesaro J h h' π0 T) x y
        = (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
            dlrChain J h h' π0 (t + 1) x y :=
      congrFun (congrFun (dlrCoupleStep_cesaro π0) x) y
    rw [h1]
    unfold dlrCesaro
    rw [dlr_sum_range_succ (fun t => dlrChain J h h' π0 t x y) T]
    have h0 : dlrChain J h h' π0 0 x y = π0 x y := rfl
    rw [h0]
    ring
  have h2 : dlrDisagree (dlrCoupleStep J h h' (dlrCesaro J h h' π0 T)) k
        - dlrDisagree (dlrCesaro J h h' π0 T) k
      = ∑ x, ∑ y, (if x k = y k then 0
          else (dlrCoupleStep J h h' (dlrCesaro J h h' π0 T) x y
            - dlrCesaro J h h' π0 T x y)) := by
    unfold dlrDisagree
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hc : x k = y k <;> simp [hc]
  rw [h2]
  calc |∑ x, ∑ y, (if x k = y k then 0
          else (dlrCoupleStep J h h' (dlrCesaro J h h' π0 T) x y
            - dlrCesaro J h h' π0 T x y))|
      ≤ ∑ x, ∑ y, |(if x k = y k then (0 : ℝ)
          else (dlrCoupleStep J h h' (dlrCesaro J h h' π0 T) x y
            - dlrCesaro J h h' π0 T x y))| := by
        apply le_trans (Finset.abs_sum_le_sum_abs _ _)
        apply Finset.sum_le_sum
        intro x _
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, ∑ y, (1 / (T : ℝ))
          * (dlrChain J h h' π0 T x y + π0 x y) := by
        apply Finset.sum_le_sum
        intro x _
        apply Finset.sum_le_sum
        intro y _
        by_cases hc : x k = y k
        · rw [if_pos hc, abs_zero]
          exact mul_nonneg hTnn
            (add_nonneg ((dlrChain_pairDist π0 hπ T).nonneg x y)
              (hπ.nonneg x y))
        · rw [if_neg hc, hdiff x y, abs_mul,
            abs_of_nonneg hTnn]
          apply mul_le_mul_of_nonneg_left _ hTnn
          calc |dlrChain J h h' π0 T x y - π0 x y|
              ≤ |dlrChain J h h' π0 T x y| + |π0 x y| :=
                abs_sub _ _
            _ = dlrChain J h h' π0 T x y + π0 x y := by
                rw [abs_of_nonneg
                  ((dlrChain_pairDist π0 hπ T).nonneg x y),
                  abs_of_nonneg (hπ.nonneg x y)]
    _ = 2 / (T : ℝ) := by
        calc (∑ x, ∑ y, (1 / (T : ℝ))
              * (dlrChain J h h' π0 T x y + π0 x y))
            = ∑ x, ((1 / (T : ℝ))
                  * ∑ y, dlrChain J h h' π0 T x y
                + (1 / (T : ℝ)) * ∑ y, π0 x y) := by
              apply Finset.sum_congr rfl
              intro x _
              rw [Finset.sum_congr rfl (fun y _ =>
                mul_add (1 / (T : ℝ)) _ _),
                Finset.sum_add_distrib, ← Finset.mul_sum,
                ← Finset.mul_sum]
          _ = (1 / (T : ℝ))
                * (∑ x, ∑ y, dlrChain J h h' π0 T x y
                  + ∑ x, ∑ y, π0 x y) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum,
                ← Finset.mul_sum, ← mul_add]
          _ = (1 / (T : ℝ)) * (1 + 1) := by
              rw [(dlrChain_pairDist π0 hπ T).sum_one, hπ.sum_one]
          _ = 2 / (T : ℝ) := by ring

/-- Disagreement of the coupled step, in terms of the
disagreements before the step. -/
theorem dlrDisagree_step_expr
    (π : (ι → Bool) → (ι → Bool) → ℝ) (k : ι) :
    dlrDisagree (dlrCoupleStep J h h' π) k
      = (1 / (Fintype.card ι : ℝ))
        * ∑ i, dlrDisagree (dlrCoupleResample J h h' i π) k := by
  have hterm : ∀ x y : ι → Bool,
      (if x k = y k then (0 : ℝ)
          else dlrCoupleStep J h h' π x y)
        = (1 / (Fintype.card ι : ℝ))
            * ∑ i, (if x k = y k then 0
                else dlrCoupleResample J h h' i π x y) := by
    intro x y
    unfold dlrCoupleStep
    by_cases hc : x k = y k
    · rw [if_pos hc,
        Finset.sum_congr rfl (fun i _ => if_pos hc)]
      simp
    · rw [if_neg hc,
        Finset.sum_congr rfl (fun i _ => if_neg hc)]
  unfold dlrDisagree
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl
    (fun y _ => hterm x y))]
  calc (∑ x, ∑ y, (1 / (Fintype.card ι : ℝ))
        * ∑ i, (if x k = y k then 0
            else dlrCoupleResample J h h' i π x y))
      = ∑ x, (1 / (Fintype.card ι : ℝ))
          * ∑ y, ∑ i, (if x k = y k then 0
              else dlrCoupleResample J h h' i π x y) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.mul_sum]
    _ = ∑ x, (1 / (Fintype.card ι : ℝ))
          * ∑ i, ∑ y, (if x k = y k then 0
              else dlrCoupleResample J h h' i π x y) := by
        apply Finset.sum_congr rfl
        intro x _
        apply congrArg
        exact Finset.sum_comm
    _ = (1 / (Fintype.card ι : ℝ))
          * ∑ i, ∑ x, ∑ y, (if x k = y k then 0
              else dlrCoupleResample J h h' i π x y) := by
        rw [← Finset.mul_sum, Finset.sum_comm]

/-- One coupled step contracts the disagreement at `k` toward
the comparison bound. -/
theorem dlrDisagree_step_le
    (π : (ι → Bool) → (ι → Bool) → ℝ) (hπ : PairDist π) (k : ι) :
    dlrDisagree (dlrCoupleStep J h h' π) k
      ≤ dlrDisagree π k
          - dlrDisagree π k / (Fintype.card ι : ℝ)
          + ((∑ j, dlrC J k j * dlrDisagree π j)
            + (1 / 2) * |h k - h' k|) / (Fintype.card ι : ℝ) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt dlrCard_pos
  have hsum : ∑ i, dlrDisagree (dlrCoupleResample J h h' i π) k
      ≤ ((Fintype.card ι : ℝ) - 1) * dlrDisagree π k
          + ((∑ j, dlrC J k j * dlrDisagree π j)
            + (1 / 2) * |h k - h' k|) := by
    calc (∑ i, dlrDisagree (dlrCoupleResample J h h' i π) k)
        = dlrDisagree (dlrCoupleResample J h h' k π) k
            + ∑ i ∈ Finset.univ.erase k,
              dlrDisagree (dlrCoupleResample J h h' i π) k :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
      _ ≤ ((∑ j, dlrC J k j * dlrDisagree π j)
              + (1 / 2) * |h k - h' k|)
            + ∑ _i ∈ Finset.univ.erase k, dlrDisagree π k := by
          apply add_le_add
            (dlrDisagree_coupleResample_self_le π hπ k)
          apply Finset.sum_le_sum
          intro i hi
          rw [Finset.mem_erase] at hi
          rw [dlrDisagree_coupleResample_ne π hπ hi.1.symm]
      _ = ((Fintype.card ι : ℝ) - 1) * dlrDisagree π k
            + ((∑ j, dlrC J k j * dlrDisagree π j)
              + (1 / 2) * |h k - h' k|) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem
            (Finset.mem_univ k), Finset.card_univ, nsmul_eq_mul,
            Nat.cast_sub Fintype.card_pos, Nat.cast_one]
          ring
  rw [dlrDisagree_step_expr]
  calc (1 / (Fintype.card ι : ℝ))
        * ∑ i, dlrDisagree (dlrCoupleResample J h h' i π) k
      ≤ (1 / (Fintype.card ι : ℝ))
          * (((Fintype.card ι : ℝ) - 1) * dlrDisagree π k
            + ((∑ j, dlrC J k j * dlrDisagree π j)
              + (1 / 2) * |h k - h' k|)) :=
        mul_le_mul_of_nonneg_left hsum
          (div_nonneg zero_le_one (Nat.cast_nonneg _))
    _ = dlrDisagree π k
          - dlrDisagree π k / (Fintype.card ι : ℝ)
          + ((∑ j, dlrC J k j * dlrDisagree π j)
            + (1 / 2) * |h k - h' k|) / (Fintype.card ι : ℝ) := by
        field_simp

/-- **Dobrushin comparison for exact DLR laws, Cesàro form.**
For the Cesàro coupling `π_T` of two DLR laws, the
disagreement at every site satisfies the Dobrushin comparison
inequality up to the explicit error `2n / T`: letting
`T → ∞` removes the error (see the conclusions section). -/
theorem dlrCesaro_comparison
    (π0 : (ι → Bool) → (ι → Bool) → ℝ) (hπ : PairDist π0)
    {T : ℕ} (hT : 0 < T) (k : ι) :
    dlrDisagree (dlrCesaro J h h' π0 T) k
      ≤ (∑ j, dlrC J k j
            * dlrDisagree (dlrCesaro J h h' π0 T) j)
          + (1 / 2) * |h k - h' k|
          + 2 * (Fintype.card ι : ℝ) / (T : ℝ) := by
  have hn := dlrCard_pos (ι := ι)
  have hπT : PairDist (dlrCesaro J h h' π0 T) :=
    dlrCesaro_pairDist π0 hπ hT
  have hstep := dlrDisagree_step_le (J := J) (h := h) (h' := h')
    (dlrCesaro J h h' π0 T) hπT k
  have hdiff := dlrDisagree_step_cesaro (J := J) (h := h)
    (h' := h') π0 hπ hT k
  have h2 : dlrDisagree (dlrCesaro J h h' π0 T) k
      ≤ dlrDisagree
            (dlrCoupleStep J h h' (dlrCesaro J h h' π0 T)) k
          + 2 / (T : ℝ) := by
    have h := abs_le.mp hdiff
    linarith [h.1, h.2]
  have h3 : dlrDisagree (dlrCesaro J h h' π0 T) k
        / (Fintype.card ι : ℝ)
      ≤ ((∑ j, dlrC J k j
            * dlrDisagree (dlrCesaro J h h' π0 T) j)
          + (1 / 2) * |h k - h' k|) / (Fintype.card ι : ℝ)
          + 2 / (T : ℝ) := by
    linarith [hstep, h2]
  calc dlrDisagree (dlrCesaro J h h' π0 T) k
      = (Fintype.card ι : ℝ)
          * (dlrDisagree (dlrCesaro J h h' π0 T) k
            / (Fintype.card ι : ℝ)) := by
        field_simp
    _ ≤ (Fintype.card ι : ℝ)
          * (((∑ j, dlrC J k j
                * dlrDisagree (dlrCesaro J h h' π0 T) j)
              + (1 / 2) * |h k - h' k|) / (Fintype.card ι : ℝ)
            + 2 / (T : ℝ)) :=
        mul_le_mul_of_nonneg_left h3 hn.le
    _ = (∑ j, dlrC J k j
            * dlrDisagree (dlrCesaro J h h' π0 T) j)
          + (1 / 2) * |h k - h' k|
          + 2 * (Fintype.card ι : ℝ) / (T : ℝ) := by
        field_simp

end Cesaro

/-! ## Conclusions: uniqueness, response, clustering, kills -/

section Conclusions

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {J : ι → ι → ℝ} {h h' : ι → ℝ} {α : ℝ}

/-- The interdependence matrix of a coupling `J` with row sums
`≤ α < 1` off the diagonal inhabits the Dobrushin seat of the
predecessor module. -/
theorem dlrSeat_of_row_sum (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hrow : ∀ i, ∑ j ∈ Finset.univ.erase i, |J i j| ≤ α) :
    DobrushinSeat (dlrC J) α where
  alpha_nonneg := hα0
  alpha_lt_one := hα1
  inter_nonneg i j := by
    unfold dlrC
    by_cases hji : j = i
    · rw [if_pos hji]
    · rw [if_neg hji]; exact abs_nonneg _
  inter_diag i := by
    unfold dlrC
    exact if_pos rfl
  row_sum_le i := by
    have e : ∑ j, dlrC J i j
        = dlrC J i i + ∑ j ∈ Finset.univ.erase i, dlrC J i j :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hdiag0 : dlrC J i i = 0 := by
      unfold dlrC
      exact if_pos rfl
    rw [e, hdiag0, zero_add]
    calc (∑ j ∈ Finset.univ.erase i, dlrC J i j)
        = ∑ j ∈ Finset.univ.erase i, |J i j| := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mem_erase] at hj
          unfold dlrC
          rw [if_neg hj.1]
      _ ≤ α := hrow i

/-- The independent (product) coupling of two laws. -/
def dlrProdCouple (μ ν : (ι → Bool) → ℝ) (x y : ι → Bool) : ℝ :=
  μ x * ν y

theorem dlrProdCouple_pairDist {μ ν : (ι → Bool) → ℝ}
    (hμ : DLRDist μ) (hν : DLRDist ν) :
    PairDist (dlrProdCouple μ ν) where
  nonneg x y := mul_nonneg (hμ.nonneg x) (hν.nonneg y)
  sum_one := by
    unfold dlrProdCouple
    rw [← Finset.sum_mul_sum, hμ.sum_one, hν.sum_one, one_mul]

theorem dlrProdCouple_margL {μ ν : (ι → Bool) → ℝ}
    (hν : DLRDist ν) : dlrMargL (dlrProdCouple μ ν) = μ := by
  funext x
  unfold dlrMargL dlrProdCouple
  rw [← Finset.mul_sum, hν.sum_one, mul_one]

theorem dlrProdCouple_margR {μ ν : (ι → Bool) → ℝ}
    (hμ : DLRDist μ) : dlrMargR (dlrProdCouple μ ν) = ν := by
  funext y
  unfold dlrMargR dlrProdCouple
  rw [Finset.sum_congr rfl (fun x _ => mul_comm _ _),
    ← Finset.mul_sum, hμ.sum_one, mul_one]

/-- Magnetization difference is at most twice the
disagreement, for any coupling of the two laws. -/
theorem dlrMagnet_sub_abs_le
    (π : (ι → Bool) → (ι → Bool) → ℝ) (hπ : PairDist π)
    {μ ν : (ι → Bool) → ℝ} (hmargL : dlrMargL π = μ)
    (hmargR : dlrMargR π = ν) (k : ι) :
    |dlrMagnet μ k - dlrMagnet ν k| ≤ 2 * dlrDisagree π k := by
  have e1 : dlrMagnet μ k
      = ∑ x, ∑ y, π x y * isingSpin (x k) := by
    rw [← hmargL]
    unfold dlrMagnet dlrMargL
    exact Finset.sum_congr rfl (fun x _ => Finset.sum_mul ..)
  have e2 : dlrMagnet ν k
      = ∑ x, ∑ y, π x y * isingSpin (y k) := by
    rw [← hmargR]
    unfold dlrMagnet dlrMargR
    rw [Finset.sum_congr rfl (fun y _ => Finset.sum_mul ..),
      Finset.sum_comm]
  have hspin : ∀ a b : Bool,
      |isingSpin a - isingSpin b|
        ≤ 2 * (if a = b then (0 : ℝ) else 1) := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    · have h2 : |isingSpin a - isingSpin b| = 2 := by
        cases a <;> cases b <;>
          first
            | exact absurd rfl hab
            | norm_num [isingSpin]
      rw [if_neg hab, h2]
      norm_num
  rw [e1, e2]
  calc |∑ x, ∑ y, π x y * isingSpin (x k)
          - ∑ x, ∑ y, π x y * isingSpin (y k)|
      = |∑ x, ∑ y, (π x y * isingSpin (x k)
          - π x y * isingSpin (y k))| := by
        rw [← Finset.sum_sub_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.sum_sub_distrib]
    _ ≤ ∑ x, ∑ y, |π x y * isingSpin (x k)
          - π x y * isingSpin (y k)| := by
        apply le_trans (Finset.abs_sum_le_sum_abs _ _)
        apply Finset.sum_le_sum
        intro x _
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, ∑ y, 2 * (if x k = y k then (0 : ℝ)
          else π x y) := by
        apply Finset.sum_le_sum
        intro x _
        apply Finset.sum_le_sum
        intro y _
        have hπxy := hπ.nonneg x y
        have hfact : π x y * isingSpin (x k)
              - π x y * isingSpin (y k)
            = π x y * (isingSpin (x k) - isingSpin (y k)) := by
          ring
        rw [hfact, abs_mul, abs_of_nonneg hπxy]
        by_cases hc : x k = y k
        · rw [if_pos hc]
          have hz : isingSpin (x k) - isingSpin (y k) = 0 := by
            simp [hc]
          rw [hz, abs_zero, mul_zero, mul_zero]
        · rw [if_neg hc]
          have hs := hspin (x k) (y k)
          rw [if_neg hc] at hs
          calc π x y * |isingSpin (x k) - isingSpin (y k)|
              ≤ π x y * (2 * 1) :=
                mul_le_mul_of_nonneg_left hs hπxy
            _ = 2 * π x y := by ring
    _ = 2 * dlrDisagree π k := by
        unfold dlrDisagree
        rw [Finset.sum_congr rfl (fun x _ => by
          rw [← Finset.mul_sum]), ← Finset.mul_sum]

/-- The total mass of unequal pairs is at most the sum of the
per-site disagreements. -/
theorem dlrPair_ne_le_sum_disagree
    (π : (ι → Bool) → (ι → Bool) → ℝ) (hπ : PairDist π) :
    (∑ x, ∑ y, (if x = y then 0 else π x y))
      ≤ ∑ k, dlrDisagree π k := by
  have hnn : ∀ x y : ι → Bool, ∀ k,
      (0 : ℝ) ≤ (if x k = y k then 0 else π x y) := by
    intro x y k
    by_cases hk : x k = y k <;> simp [hk, hπ.nonneg]
  have hterm : ∀ x y : ι → Bool,
      (if x = y then (0 : ℝ) else π x y)
        ≤ ∑ k, (if x k = y k then 0 else π x y) := by
    intro x y
    by_cases hxy : x = y
    · rw [if_pos hxy]
      exact Finset.sum_nonneg (fun k _ => hnn x y k)
    · obtain ⟨k₀, hk₀⟩ : ∃ k, x k ≠ y k := by
        by_contra hc
        push_neg at hc
        exact hxy (funext hc)
      rw [if_neg hxy]
      have h1 := Finset.single_le_sum
        (f := fun k => if x k = y k then (0 : ℝ) else π x y)
        (fun k _ => hnn x y k) (Finset.mem_univ k₀)
      rwa [if_neg hk₀] at h1
  calc (∑ x, ∑ y, (if x = y then 0 else π x y))
      ≤ ∑ x, ∑ y, ∑ k, (if x k = y k then 0 else π x y) :=
        Finset.sum_le_sum (fun x _ => Finset.sum_le_sum
          (fun y _ => hterm x y))
    _ = ∑ k, dlrDisagree π k := by
        unfold dlrDisagree
        rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm)]
        exact Finset.sum_comm

/-- Two laws with a common coupling differ at any
configuration by at most the total unequal-pair mass. -/
theorem dlrDist_sub_abs_le
    (π : (ι → Bool) → (ι → Bool) → ℝ) (hπ : PairDist π)
    {μ ν : (ι → Bool) → ℝ} (hmargL : dlrMargL π = μ)
    (hmargR : dlrMargR π = ν) (σ : ι → Bool) :
    |μ σ - ν σ|
      ≤ ∑ x, ∑ y, (if x = y then 0 else π x y) := by
  have hsplit : ∀ g : (ι → Bool) → ℝ,
      ∑ y ∈ Finset.univ.erase σ, g y
        = ∑ y, (if σ = y then (0 : ℝ) else g y) := by
    intro g
    have h := Finset.add_sum_erase Finset.univ
      (fun y => if σ = y then (0 : ℝ) else g y)
      (Finset.mem_univ σ)
    rw [if_pos rfl, zero_add] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro y hy
    rw [Finset.mem_erase] at hy
    exact (if_neg (Ne.symm hy.1)).symm
  have hμσ : μ σ = π σ σ
      + ∑ y, (if σ = y then (0 : ℝ) else π σ y) := by
    calc μ σ = ∑ y, π σ y := by rw [← hmargL]; rfl
      _ = π σ σ + ∑ y ∈ Finset.univ.erase σ, π σ y :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ σ)).symm
      _ = π σ σ + ∑ y, (if σ = y then (0 : ℝ) else π σ y) := by
          rw [hsplit]
  have hνσ : ν σ = π σ σ
      + ∑ x, (if σ = x then (0 : ℝ) else π x σ) := by
    calc ν σ = ∑ x, π x σ := by rw [← hmargR]; rfl
      _ = π σ σ + ∑ x ∈ Finset.univ.erase σ, π x σ :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ σ)).symm
      _ = π σ σ + ∑ x, (if σ = x then (0 : ℝ) else π x σ) := by
          rw [hsplit]
  have hrow : ∑ y, (if σ = y then (0 : ℝ) else π σ y)
      ≤ ∑ x, ∑ y, (if x = y then 0 else π x y) :=
    Finset.single_le_sum
      (f := fun x => ∑ y, (if x = y then (0 : ℝ) else π x y))
      (fun x _ => Finset.sum_nonneg (fun y _ => by
        by_cases hy : x = y <;> simp [hy, hπ.nonneg]))
      (Finset.mem_univ σ)
  have hcol : ∑ x, (if σ = x then (0 : ℝ) else π x σ)
      ≤ ∑ x, ∑ y, (if x = y then 0 else π x y) := by
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : σ = x
    · subst hx
      rw [if_pos rfl]
      exact Finset.sum_nonneg (fun y _ => by
        by_cases hy : σ = y <;> simp [hy, hπ.nonneg])
    · rw [if_neg hx]
      have h1 := Finset.single_le_sum
        (f := fun y => if x = y then (0 : ℝ) else π x y)
        (fun y _ => by
          by_cases hy : x = y <;> simp [hy, hπ.nonneg])
        (Finset.mem_univ σ)
      rwa [if_neg (Ne.symm hx)] at h1
  have hr0 : (0 : ℝ)
      ≤ ∑ y, (if σ = y then (0 : ℝ) else π σ y) :=
    Finset.sum_nonneg (fun y _ => by
      by_cases hy : σ = y <;> simp [hy, hπ.nonneg])
  have hc0 : (0 : ℝ)
      ≤ ∑ x, (if σ = x then (0 : ℝ) else π x σ) :=
    Finset.sum_nonneg (fun x _ => by
      by_cases hx : σ = x <;> simp [hx, hπ.nonneg])
  rw [abs_le]
  constructor <;> linarith [hμσ, hνσ, hrow, hcol, hr0, hc0]

/-- The Cesàro disagreement bound, closed by the seat: for
every `T ≥ 1`, the disagreement of the Cesàro coupling of two
DLR laws is at most `((1/2) B + 2n / T) / (1 - α)`, where `B`
bounds the field difference. -/
theorem dlrDisagree_cesaro_le (seat : DobrushinSeat (dlrC J) α)
    (π0 : (ι → Bool) → (ι → Bool) → ℝ) (hπ : PairDist π0)
    {μ ν : (ι → Bool) → ℝ} (hμ : IsDLR J h μ)
    (hν : IsDLR J h' ν) (hmargL : dlrMargL π0 = μ)
    (hmargR : dlrMargR π0 = ν) (B : ℝ)
    (hB : ∀ k, |h k - h' k| ≤ B) {T : ℕ} (hT : 0 < T) (k : ι) :
    dlrDisagree (dlrCesaro J h h' π0 T) k
      ≤ ((1 / 2) * B + 2 * (Fintype.card ι : ℝ) / (T : ℝ))
        / (1 - α) := by
  have hπT : PairDist (dlrCesaro J h h' π0 T) :=
    dlrCesaro_pairDist π0 hπ hT
  have hcomp : ∀ i, |dlrDisagree (dlrCesaro J h h' π0 T) i|
      ≤ (∑ j, dlrC J i j
          * |dlrDisagree (dlrCesaro J h h' π0 T) j|)
        + ((1 / 2) * |h i - h' i|
          + 2 * (Fintype.card ι : ℝ) / (T : ℝ)) := by
    intro i
    have hc := dlrCesaro_comparison (J := J) (h := h) (h' := h')
      π0 hπ hT i
    rw [abs_of_nonneg (dlrDisagree_nonneg _ hπT i)]
    rw [Finset.sum_congr rfl (fun j _ => by
      rw [abs_of_nonneg (dlrDisagree_nonneg _ hπT j)])]
    linarith [hc]
  have hb : ∀ i, (1 / 2) * |h i - h' i|
        + 2 * (Fintype.card ι : ℝ) / (T : ℝ)
      ≤ (1 / 2) * B + 2 * (Fintype.card ι : ℝ) / (T : ℝ) := by
    intro i
    have hBi := hB i
    have hnn : (0 : ℝ) ≤ 2 * (Fintype.card ι : ℝ) / (T : ℝ) :=
      div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    linarith [hBi, hnn]
  have key := dobrushin_abs_le_of_forced seat
    (fun k => dlrDisagree (dlrCesaro J h h' π0 T) k)
    (fun k => (1 / 2) * |h k - h' k|
      + 2 * (Fintype.card ι : ℝ) / (T : ℝ))
    ((1 / 2) * B + 2 * (Fintype.card ι : ℝ) / (T : ℝ))
    hcomp hb k
  rwa [abs_of_nonneg (dlrDisagree_nonneg _ hπT k)] at key

/-- The error term `(c / T) / (1 - α)` is eventually below any
`ε > 0`: if `T > c / ((1 - α) ε)` then `(c / T) / (1 - α) < ε`. -/
theorem dlr_eps_term (seat : DobrushinSeat (dlrC J) α)
    {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) {T : ℕ}
    (hT : c / ((1 - α) * ε) < (T : ℝ)) :
    (c / (T : ℝ)) / (1 - α) < ε := by
  have h1α : (0 : ℝ) < 1 - α := sub_pos.mpr seat.alpha_lt_one
  have hTpos : (0 : ℝ) < (T : ℝ) :=
    lt_of_le_of_lt
      (div_nonneg hc (mul_nonneg h1α.le hε.le)) hT
  have h1 : c < (T : ℝ) * ((1 - α) * ε) := by
    rwa [div_lt_iff₀ (mul_pos h1α hε)] at hT
  rw [div_lt_iff₀ h1α, div_lt_iff₀ hTpos]
  linarith [h1]

/-- A `T` exceeding a nonnegative real bound is positive. -/
theorem dlr_nat_pos_of_gt {c : ℝ} (hc : 0 ≤ c) {T : ℕ}
    (hT : c < (T : ℝ)) : 0 < T := by
  have h : (0 : ℝ) < (T : ℝ) := lt_of_le_of_lt hc hT
  exact_mod_cast h

/-- **Field response (Dobrushin bound) for exact DLR laws.**
Two DLR laws for the same coupling in the Dobrushin seat,
with fields differing by at most `B`, have magnetizations
differing by at most `B / (1 - α)` at every site — uniformly
in the volume. Proved by sending the Cesàro time `T → ∞` in
the disagreement bound. -/
theorem dlrDLR_response (seat : DobrushinSeat (dlrC J) α)
    {μ ν : (ι → Bool) → ℝ} (hμ : IsDLR J h μ)
    (hν : IsDLR J h' ν) (B : ℝ)
    (hB : ∀ k, |h k - h' k| ≤ B) (k : ι) :
    |dlrMagnet μ k - dlrMagnet ν k| ≤ B / (1 - α) := by
  have h1α : (0 : ℝ) < 1 - α := sub_pos.mpr seat.alpha_lt_one
  have hprod : PairDist (dlrProdCouple μ ν) :=
    dlrProdCouple_pairDist hμ.dist hν.dist
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨T, hT⟩ := exists_nat_gt
    (4 * (Fintype.card ι : ℝ) / ((1 - α) * ε))
  have hT1 : 0 < T := dlr_nat_pos_of_gt
    (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (mul_nonneg h1α.le hε.le)) hT
  have hmag := dlrMagnet_sub_abs_le
    (dlrCesaro J h h' (dlrProdCouple μ ν) T)
    (dlrCesaro_pairDist _ hprod hT1)
    (dlrCesaro_margL _ hprod hμ (dlrProdCouple_margL hν.dist)
      hT1)
    (dlrCesaro_margR _ hprod hν (dlrProdCouple_margR hμ.dist)
      hT1) k
  have hd := dlrDisagree_cesaro_le seat (dlrProdCouple μ ν)
    hprod hμ hν (dlrProdCouple_margL hν.dist)
    (dlrProdCouple_margR hμ.dist) B hB hT1 k
  have heps := dlr_eps_term seat
    (c := 4 * (Fintype.card ι : ℝ))
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hε hT
  have hcalc : 2 * (((1 / 2) * B
        + 2 * (Fintype.card ι : ℝ) / (T : ℝ)) / (1 - α))
      = B / (1 - α)
        + (4 * (Fintype.card ι : ℝ) / (T : ℝ)) / (1 - α) := by
    have hne : (1 : ℝ) - α ≠ 0 := ne_of_gt h1α
    have hTne : (T : ℝ) ≠ 0 := by exact_mod_cast hT1.ne'
    field_simp
    ring
  have h2 : 2 * dlrDisagree
        (dlrCesaro J h h' (dlrProdCouple μ ν) T) k
      ≤ B / (1 - α)
        + (4 * (Fintype.card ι : ℝ) / (T : ℝ)) / (1 - α) := by
    rw [← hcalc]
    linarith [hd]
  linarith [hmag, h2, heps]

/-- **Uniqueness of the DLR law in the Dobrushin seat.** Two
DLR laws for the same coupling and field coincide. Proved by
sending the Cesàro time `T → ∞`: the total variation distance
is at most `2n² / ((1 - α) T)`. -/
theorem dlrDLR_unique (seat : DobrushinSeat (dlrC J) α)
    {μ ν : (ι → Bool) → ℝ} (hμ : IsDLR J h μ)
    (hν : IsDLR J h ν) : μ = ν := by
  have h1α : (0 : ℝ) < 1 - α := sub_pos.mpr seat.alpha_lt_one
  have hprod : PairDist (dlrProdCouple μ ν) :=
    dlrProdCouple_pairDist hμ.dist hν.dist
  funext σ
  have habs : |μ σ - ν σ| ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨T, hT⟩ := exists_nat_gt
      (2 * (Fintype.card ι : ℝ) ^ 2 / ((1 - α) * ε))
    have hT1 : 0 < T := dlr_nat_pos_of_gt
      (div_nonneg
        (mul_nonneg (by norm_num)
          (pow_nonneg (Nat.cast_nonneg _) _))
        (mul_nonneg h1α.le hε.le)) hT
    have hπT : PairDist
        (dlrCesaro J h h (dlrProdCouple μ ν) T) :=
      dlrCesaro_pairDist _ hprod hT1
    have hdist := dlrDist_sub_abs_le
      (dlrCesaro J h h (dlrProdCouple μ ν) T) hπT
      (dlrCesaro_margL _ hprod hμ (dlrProdCouple_margL hν.dist)
        hT1)
      (dlrCesaro_margR _ hprod hν (dlrProdCouple_margR hμ.dist)
        hT1) σ
    have hne := dlrPair_ne_le_sum_disagree
      (dlrCesaro J h h (dlrProdCouple μ ν) T) hπT
    have hd : ∀ k, dlrDisagree
          (dlrCesaro J h h (dlrProdCouple μ ν) T) k
        ≤ (2 * (Fintype.card ι : ℝ) / (T : ℝ)) / (1 - α) := by
      intro k
      have hdk := dlrDisagree_cesaro_le seat
        (dlrProdCouple μ ν) hprod hμ hν
        (dlrProdCouple_margL hν.dist)
        (dlrProdCouple_margR hμ.dist) 0
        (fun k => by simp) hT1 k
      simpa using hdk
    have hsum : ∑ k, dlrDisagree
          (dlrCesaro J h h (dlrProdCouple μ ν) T) k
        ≤ (Fintype.card ι : ℝ)
          * ((2 * (Fintype.card ι : ℝ) / (T : ℝ)) / (1 - α)) := by
      calc (∑ k, dlrDisagree
            (dlrCesaro J h h (dlrProdCouple μ ν) T) k)
          ≤ ∑ _k : ι, ((2 * (Fintype.card ι : ℝ) / (T : ℝ))
              / (1 - α)) :=
            Finset.sum_le_sum (fun k _ => hd k)
        _ = (Fintype.card ι : ℝ)
              * ((2 * (Fintype.card ι : ℝ) / (T : ℝ))
                / (1 - α)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have heps := dlr_eps_term seat
      (c := 2 * (Fintype.card ι : ℝ) ^ 2)
      (mul_nonneg (by norm_num)
        (pow_nonneg (Nat.cast_nonneg _) _)) hε hT
    have hcalc : (Fintype.card ι : ℝ)
          * ((2 * (Fintype.card ι : ℝ) / (T : ℝ)) / (1 - α))
        = (2 * (Fintype.card ι : ℝ) ^ 2 / (T : ℝ))
          / (1 - α) := by
      have hne : (1 : ℝ) - α ≠ 0 := ne_of_gt h1α
      have hTne : (T : ℝ) ≠ 0 := by exact_mod_cast hT1.ne'
      field_simp
    have hfin : |μ σ - ν σ|
        ≤ (2 * (Fintype.card ι : ℝ) ^ 2 / (T : ℝ))
          / (1 - α) := by
      rw [← hcalc]
      exact le_trans hdist (le_trans hne hsum)
    linarith [hfin, heps]
  have h0 : |μ σ - ν σ| = 0 :=
    le_antisymm habs (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp h0)

/-- **Magnetization uniqueness:** in the seat, two DLR laws
for the same field have the same magnetization profile
(the `B = 0` case of the response bound). -/
theorem dlrDLR_magnet_unique (seat : DobrushinSeat (dlrC J) α)
    {μ ν : (ι → Bool) → ℝ} (hμ : IsDLR J h μ)
    (hν : IsDLR J h ν) : dlrMagnet μ = dlrMagnet ν := by
  funext k
  have hr := dlrDLR_response seat hμ hν 0
    (fun k => by simp) k
  have h0 : |dlrMagnet μ k - dlrMagnet ν k| ≤ 0 := by
    have h1α : (0 : ℝ) < 1 - α := sub_pos.mpr seat.alpha_lt_one
    rwa [zero_div] at hr
  exact sub_eq_zero.mp (abs_eq_zero.mp
    (le_antisymm h0 (abs_nonneg _)))

/-- **The Gibbs law is the unique DLR law** for its coupling
and field, whenever the coupling inhabits the Dobrushin seat. -/
theorem dlrDLR_eq_gibbs (seat : DobrushinSeat (dlrC J) α)
    {μ : (ι → Bool) → ℝ} (hμ : IsDLR J h μ)
    (hsymm : ∀ a j, J a j = J j a) (hdiag : ∀ a, J a a = 0) :
    μ = dlrGibbs J h :=
  dlrDLR_unique seat hμ (dlrGibbs_isDLR hsymm hdiag)

/-- Geometric sum bound: `∑_{s < R} α^s ≤ 1 / (1 - α)`. -/
theorem dlr_geom_le (seat : DobrushinSeat (dlrC J) α) (R : ℕ) :
    ∑ s ∈ Finset.range R, α ^ s ≤ 1 / (1 - α) := by
  rw [le_div_iff₀ (sub_pos.mpr seat.alpha_lt_one)]
  have h := geom_sum_mul α R
  nlinarith [h, pow_nonneg seat.alpha_nonneg R]

/-- **Spatial clustering with Cesàro error.** A profile
satisfying the forced comparison inequality with forcing `b`
and uniform error `E`, with `b` vanishing within distance `R`
of `i₀`, satisfies
`|f i₀| ≤ α^R * M + E * ∑_{s<R} α^s`. Induction on `R`, as in
the predecessor's spatial lemma, carrying the error. -/
theorem dlrDisagree_spatial_eps (seat : DobrushinSeat (dlrC J) α)
    (dist : ι → ι → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_triangle : ∀ i j k, dist i k ≤ dist i j + dist j k)
    (hlocal : ∀ i j, 1 < dist i j → dlrC J i j = 0)
    (f b : ι → ℝ) (M E : ℝ) (hE : 0 ≤ E)
    (hfM : ∀ j, |f j| ≤ M)
    (hcomp : ∀ i, |f i| ≤ (∑ j, dlrC J i j * |f j|) + b i + E)
    (i₀ : ι) :
    ∀ R : ℕ, (∀ j, dist i₀ j < R → b j = 0)
      → |f i₀| ≤ α ^ R * M
        + E * ∑ s ∈ Finset.range R, α ^ s := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hfM j₀)
  intro R
  induction R generalizing i₀ with
  | zero =>
      intro _
      simpa using hfM i₀
  | succ R ih =>
      intro hb
      have hb₀ : b i₀ = 0 := hb i₀ (by
        rw [hdist_self]; exact Nat.succ_pos R)
      have hG : ∑ s ∈ Finset.range (R + 1), α ^ s
          = 1 + α * ∑ s ∈ Finset.range R, α ^ s := by
        calc (∑ s ∈ Finset.range (R + 1), α ^ s)
            = (∑ s ∈ Finset.range R, α ^ (s + 1)) + α ^ 0 :=
              Finset.sum_range_succ' _ _
          _ = 1 + α * ∑ s ∈ Finset.range R, α ^ s := by
              have e : ∀ s : ℕ, α ^ (s + 1) = α * α ^ s :=
                fun s => by rw [pow_succ, mul_comm]
              rw [pow_zero, Finset.sum_congr rfl (fun s _ => e s),
                ← Finset.mul_sum, add_comm]
      have hneigh : ∀ j, dlrC J i₀ j ≠ 0
          → |f j| ≤ α ^ R * M
            + E * ∑ s ∈ Finset.range R, α ^ s := by
        intro j hj
        have hdist_le : dist i₀ j ≤ 1 := by
          by_contra hgt
          exact hj (hlocal i₀ j (by omega))
        apply ih j
        intro k hk
        apply hb k
        have htri := hdist_triangle i₀ j k
        omega
      calc |f i₀|
          ≤ (∑ j, dlrC J i₀ j * |f j|) + b i₀ + E := hcomp i₀
        _ = (∑ j, dlrC J i₀ j * |f j|) + E := by
            rw [hb₀, add_zero]
        _ ≤ α * (α ^ R * M
              + E * ∑ s ∈ Finset.range R, α ^ s) + E :=
            add_le_add_left
              (dobrushin_sum_mul_abs_le_of_support seat f _
                (add_nonneg
                  (mul_nonneg (pow_nonneg seat.alpha_nonneg R)
                    hM)
                  (mul_nonneg hE (Finset.sum_nonneg
                    (fun s _ => pow_nonneg seat.alpha_nonneg s))))
                i₀ hneigh) E
        _ = α ^ (R + 1) * M
              + E * ∑ s ∈ Finset.range (R + 1), α ^ s := by
            rw [hG]
            ring

/-- **Spatial clustering for exact DLR laws.** If the
coupling is local for `dist` and the two fields agree within
distance `R` of `i₀`, the magnetizations at `i₀` differ by at
most `2 α^R`: boundary influence decays geometrically through
the seat. Proved by applying the spatial induction to the
Cesàro disagreement profile and sending `T → ∞`. -/
theorem dlrDLR_spatial_clustering
    (seat : DobrushinSeat (dlrC J) α)
    (dist : ι → ι → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_triangle : ∀ i j k, dist i k ≤ dist i j + dist j k)
    (hlocalJ : ∀ i j, 1 < dist i j → J i j = 0)
    {μ ν : (ι → Bool) → ℝ} (hμ : IsDLR J h μ)
    (hν : IsDLR J h' ν) (i₀ : ι) (R : ℕ)
    (hbagree : ∀ j, dist i₀ j < R → h j = h' j) :
    |dlrMagnet μ i₀ - dlrMagnet ν i₀| ≤ 2 * α ^ R := by
  have h1α : (0 : ℝ) < 1 - α := sub_pos.mpr seat.alpha_lt_one
  have hprod : PairDist (dlrProdCouple μ ν) :=
    dlrProdCouple_pairDist hμ.dist hν.dist
  have hlocal : ∀ i j, 1 < dist i j → dlrC J i j = 0 := by
    intro i j hd
    by_cases hji : j = i
    · subst hji
      unfold dlrC
      exact if_pos rfl
    · unfold dlrC
      rw [if_neg hji, abs_eq_zero]
      exact hlocalJ i j hd
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨T, hT⟩ := exists_nat_gt
    (4 * (Fintype.card ι : ℝ) / ((1 - α) * ε))
  have hT1 : 0 < T := dlr_nat_pos_of_gt
    (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (mul_nonneg h1α.le hε.le)) hT
  have hπT : PairDist
      (dlrCesaro J h h' (dlrProdCouple μ ν) T) :=
    dlrCesaro_pairDist _ hprod hT1
  have hmag := dlrMagnet_sub_abs_le
    (dlrCesaro J h h' (dlrProdCouple μ ν) T) hπT
    (dlrCesaro_margL _ hprod hμ (dlrProdCouple_margL hν.dist)
      hT1)
    (dlrCesaro_margR _ hprod hν (dlrProdCouple_margR hμ.dist)
      hT1) i₀
  have hcomp : ∀ i, |dlrDisagree
        (dlrCesaro J h h' (dlrProdCouple μ ν) T) i|
      ≤ (∑ j, dlrC J i j
          * |dlrDisagree
            (dlrCesaro J h h' (dlrProdCouple μ ν) T) j|)
        + (1 / 2) * |h i - h' i|
        + 2 * (Fintype.card ι : ℝ) / (T : ℝ) := by
    intro i
    have hc := dlrCesaro_comparison (J := J) (h := h)
      (h' := h') (dlrProdCouple μ ν) hprod hT1 i
    rw [abs_of_nonneg (dlrDisagree_nonneg _ hπT i)]
    rw [Finset.sum_congr rfl (fun j _ => by
      rw [abs_of_nonneg (dlrDisagree_nonneg _ hπT j)])]
    linarith [hc]
  have hsp := dlrDisagree_spatial_eps seat dist hdist_self
    hdist_triangle hlocal
    (fun k => dlrDisagree
      (dlrCesaro J h h' (dlrProdCouple μ ν) T) k)
    (fun k => (1 / 2) * |h k - h' k|) 1
    (2 * (Fintype.card ι : ℝ) / (T : ℝ))
    (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _))
    (fun k => by
      rw [abs_of_nonneg (dlrDisagree_nonneg _ hπT k)]
      exact dlrDisagree_le_one _ hπT k) hcomp i₀ R
    (fun j hj => by
      rw [hbagree j hj]
      simp)
  have hgeom := dlr_geom_le seat R
  have heps := dlr_eps_term seat
    (c := 4 * (Fintype.card ι : ℝ))
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hε hT
  have hE2 : 2 * (2 * (Fintype.card ι : ℝ) / (T : ℝ))
        * ∑ s ∈ Finset.range R, α ^ s
      ≤ (4 * (Fintype.card ι : ℝ) / (T : ℝ)) / (1 - α) := by
    have hTnn : (0 : ℝ) ≤ 2 * (Fintype.card ι : ℝ) / (T : ℝ) :=
      div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    calc 2 * (2 * (Fintype.card ι : ℝ) / (T : ℝ))
          * ∑ s ∈ Finset.range R, α ^ s
        ≤ 2 * (2 * (Fintype.card ι : ℝ) / (T : ℝ))
            * (1 / (1 - α)) :=
          mul_le_mul_of_nonneg_left hgeom
            (mul_nonneg (by norm_num) hTnn)
      _ = (4 * (Fintype.card ι : ℝ) / (T : ℝ))
            / (1 - α) := by
          have hTne : (T : ℝ) ≠ 0 := by
            exact_mod_cast hT1.ne'
          field_simp [ne_of_gt h1α, hTne]
          ring
  have hfin : |dlrMagnet μ i₀ - dlrMagnet ν i₀|
      ≤ 2 * α ^ R
        + (4 * (Fintype.card ι : ℝ) / (T : ℝ)) / (1 - α) := by
    have h2 : 2 * dlrDisagree
          (dlrCesaro J h h' (dlrProdCouple μ ν) T) i₀
        ≤ 2 * α ^ R
          + (4 * (Fintype.card ι : ℝ) / (T : ℝ))
            / (1 - α) := by
      calc 2 * dlrDisagree
            (dlrCesaro J h h' (dlrProdCouple μ ν) T) i₀
          ≤ 2 * (α ^ R * 1 + (2 * (Fintype.card ι : ℝ)
              / (T : ℝ))
              * ∑ s ∈ Finset.range R, α ^ s) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            have hnn : (0 : ℝ)
                ≤ dlrDisagree
                  (dlrCesaro J h h' (dlrProdCouple μ ν) T) i₀ :=
              dlrDisagree_nonneg _ hπT i₀
            rwa [abs_of_nonneg hnn] at hsp
        _ = 2 * α ^ R + 2 * ((2 * (Fintype.card ι : ℝ)
              / (T : ℝ))
              * ∑ s ∈ Finset.range R, α ^ s) := by ring
        _ ≤ 2 * α ^ R
              + (4 * (Fintype.card ι : ℝ) / (T : ℝ))
                / (1 - α) := by
            apply add_le_add_right _ _
            calc 2 * ((2 * (Fintype.card ι : ℝ) / (T : ℝ))
                  * ∑ s ∈ Finset.range R, α ^ s)
                = 2 * (2 * (Fintype.card ι : ℝ) / (T : ℝ))
                    * ∑ s ∈ Finset.range R, α ^ s := by ring
              _ ≤ (4 * (Fintype.card ι : ℝ) / (T : ℝ))
                    / (1 - α) := hE2
    exact le_trans hmag h2
  linarith [hfin, heps]

/-! ## Kills: strong coupling and sharpness at `α = 1` -/

/-- The interdependence matrix of the strong two-site
coupling is exactly `|dobrushinStrongJ|`. -/
theorem dlrC_strongJ_eq :
    dlrC dobrushinStrongJ
      = fun i j => |dobrushinStrongJ i j| := by
  funext i j
  by_cases hji : j = i
  · subst hji
    simp [dlrC, dobrushinStrongJ]
  · simp [dlrC, hji]

/-- **Kill: strong coupling inhabits no Dobrushin seat** with
`α < 1`, for the exact-Gibbs interdependence matrix `dlrC`:
the two-site coupling `2` has row sum `2`. (The finite
two-site Gibbs law itself is of course unique; what dies is
the Dobrushin contraction route — and, by the predecessor's
kill, the conditional-mean specification has three fixed
points.) -/
theorem dlrStrongJ_not_seat {α : ℝ} (hα : α < 1) :
    ¬ DobrushinSeat (dlrC dobrushinStrongJ) α := by
  rw [dlrC_strongJ_eq]
  exact dobrushinStrongJ_not_seat hα

/-- The strong coupling's `dlrC` row sum is exactly `2`. -/
theorem dlrStrongJ_row_sum (i : Bool) :
    ∑ j, dlrC dobrushinStrongJ i j = 2 := by
  rw [Finset.sum_congr rfl (fun j _ =>
    congrFun (congrFun dlrC_strongJ_eq i) j)]
  exact dobrushinStrongJ_row_sum i

/-- **Kill: the conditional-mean specification at strong
coupling is not unique** — it is not the case that any two
fixed points of the strong-coupling mean map agree
(predecessor kill, restated for the record). -/
theorem dlrStrongJ_meanMap_not_unique :
    ¬ ∀ m m' : Bool → ℝ,
      dobrushinMeanMap dobrushinStrongJ (fun _ => 0) m = m →
      dobrushinMeanMap dobrushinStrongJ (fun _ => 0) m' = m' →
      m = m' :=
  dobrushinStrongJ_not_unique

/-- **Kill: `α = 1` is sharp.** The swap interdependence
matrix (row sum exactly `1`, zero diagonal) fixes every
constant profile, so uniqueness fails at `α = 1`
(predecessor kill, restated for the record). -/
theorem dlrSwapC_sharp :
    ¬ ∀ f g : Bool → ℝ,
      (∀ i, f i = dobrushinApply dobrushinSwapC f i) →
      (∀ i, g i = dobrushinApply dobrushinSwapC g i) →
      f = g :=
  dobrushinSwapC_not_unique

end Conclusions

end ThetLogos
