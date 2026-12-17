import ThetLogos.SpectralIntegralBorelSeatPin
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Borel spectral integral from abstract PVM axioms

NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

## Where this sits (checked first, not duplicated)

* `ProjectionValuedMeasureSeatPin.lean` proves the diagonal
  projections `diagPVM a S = P(S)` on `ℓ²(ℕ; ℂ)` are a
  projection-valued measure **at that seat**, and
  `SpectralIntegralBorelSeatPin.lean` proves the simple-to-Borel
  integral limit there, identifying the strong limit with the
  diagonal Borel calculus `diagBorel a f = f(A)`. Both name the
  same frontier: the integral `∫ f(u) dP(u)` for a **general**
  projection-valued measure, i.e. not tied to a diagonal seat.
* This brick is exactly that frontier item, at the level the
  axioms allow: `P` is now an abstract `GenPVM H` on an
  arbitrary complex Hilbert space `H`, given only by the PVM
  axioms -- `P(∅) = 0`, `P(univ) = 1`,
  `P(S ∩ T) = P(S) P(T)`, self-adjointness on Borel sets, and
  countable additivity in the **strong** topology
  (`HasSum (fun k => P(S k) x) (P(⋃ k, S k) x)` for pairwise
  disjoint Borel `S k`). Nothing else is assumed: no operator
  `A`, no eigenvectors, no diagonal form.

From those axioms alone, proved here:

* the orthogonal-projection calculus: idempotence,
  contractivity, `P(Sᶜ) = 1 - P(S)`, finite additivity over
  disjoint Borel unions, disjoint ranges orthogonal, finite
  Pythagoras;
* the scalar measure `μₓ(S) = ‖P(S) x‖²` is a genuine finite
  `MeasureTheory.Measure ℝ` (countable additivity is Pythagoras
  for the orthogonal series), with `μₓ(univ) = ‖x‖²`;
* the simple integral `∫ φ dP = ∑ z ∈ range φ, z • P(φ⁻¹' {z})`
  for a simple function `φ`, independent of the partition
  presenting it, linear, multiplicative, adjoint = conjugate,
  with the exact identity
  `‖(∫ φ dP) x‖² = ∫ u, ‖φ u‖² ∂μₓ`;
* **the Borel integral**: for bounded Borel `f : ℝ → ℂ`,
  `genBorelIntegral P f = ∫ f dP` is constructed as the
  **strong limit** of the canonical simple integrals
  (`SimpleFunc.approxOn` approximants, uniformly bounded,
  pointwise convergent); the approximating vectors are Cauchy
  by dominated convergence against `μₓ`, completeness gives
  the limit vector, and the limit is a bounded operator with
  `‖∫ f dP‖ ≤ C` whenever `‖f‖ ≤ C`. The construction is
  independent of the chosen bound and measurability proof;
* **bounded pointwise convergence is strong convergence**,
  in both forms: simple `φₙ` uniformly bounded with
  `φₙ → f` pointwise gives `(∫ φₙ dP) x → (∫ f dP) x` for
  every `x`, and likewise for bounded Borel `fₙ → f`
  pointwise. Hence the strong limit is unique and any such
  approximating sequence defines the same integral;
* the calculus: `∫ (f + g) dP = ∫ f dP + ∫ g dP`,
  `∫ (f * g) dP = (∫ f dP) (∫ g dP)`, scalar multiples,
  `∫ (conj ∘ f) dP = (∫ f dP)†` (so real `f` gives a
  self-adjoint integral), `∫ 1_S dP = P(S)`,
  `∫ const c dP = c • 1`, commutation with every `P(S)`, and
  the exact norm identity
  `‖(∫ f dP) x‖² = ∫ u, ‖f u‖² ∂μₓ`;
* **uniform convergence does give norm convergence**:
  sup-norm error `εₙ → 0` gives operator-norm convergence
  with `‖∫ φₙ dP - ∫ f dP‖ ≤ εₙ`;
* the diagonal seat is an instance: `diagGenPVM a` satisfies
  the axioms, and its abstract integral is the earlier
  diagonal calculus, `∫ f d(diagPVM a) = diagBorel a f`.

Kills at full volume: bounded pointwise convergence does
**not** upgrade to operator-norm convergence, so `∫ f dP`
is a strong limit, not a norm limit, in general -- the
abstract axioms do not buy norm convergence. At the diagonal
instance with `a n = n`, the simple indicators `1_{(-∞, k]}`
are bounded by `1`, converge pointwise to the constant `1`,
their abstract integrals `P((-∞, k])` converge strongly to
`∫ 1 dP = 1`, yet `‖1 - P((-∞, k])‖ = 1` for every `k`:
no norm convergence, and the sup-norm gap of the functions
stays `1`. Uniform boundedness and pointwise convergence buy
strong convergence only.

FENCE ON ITS FACE: this starts from a projection-valued
measure as **data**. It is **not** a spectral theorem: no
`P` is produced here from a general unbounded self-adjoint
operator, and Mathlib at this pin has no such theorem to
quote. FRONTIER, named not claimed: constructing `P` (hence
`∫ f(u) dP(u)`) from a general unbounded self-adjoint
`LinearPMap` -- in particular the field/momentum operators
of the earlier seats -- the unbounded-`f` integral as a
`LinearPMap` from abstract `P`, and the passage to continuum
spacetime fields remain frontier. No continuum spacetime
field, no OS bundle inhabited, no represented-theory mass
gap, NOT continuum QFT/Yang--Mills/Clay. Euclidean covariance
(E1) stands.
-/

open Filter Topology MeasureTheory

namespace ThetLogos

variable {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## The abstract projection-valued measure -/

/-- A projection-valued measure on `ℝ` with values in the
bounded operators on a complex Hilbert space `H`, given by
its axioms: `P(∅) = 0`, `P(univ) = 1`,
`P(S ∩ T) = P(S) P(T)` and self-adjointness on Borel sets,
and countable additivity in the strong topology. No operator
`A` and no diagonal form are assumed. -/
structure GenPVM (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- The projection assigned to a set (axioms constrain the
  Borel sets). -/
  proj : Set ℝ → H →L[ℂ] H
  proj_empty : proj ∅ = 0
  proj_univ : proj Set.univ = 1
  proj_inter : ∀ {S T : Set ℝ}, MeasurableSet S →
    MeasurableSet T → proj (S ∩ T) = proj S * proj T
  proj_selfAdjoint : ∀ {S : Set ℝ}, MeasurableSet S →
    IsSelfAdjoint (proj S)
  proj_hasSum : ∀ {S : ℕ → Set ℝ},
    (∀ k, MeasurableSet (S k)) →
    (∀ i j : ℕ, i ≠ j → Disjoint (S i) (S j)) → ∀ x : H,
    HasSum (fun k => proj (S k) x) (proj (⋃ k, S k) x)

namespace GenPVM

variable (P : GenPVM H)

/-- Idempotence: `P(S) P(S) = P(S)` for Borel `S`. -/
theorem proj_mul_self {S : Set ℝ} (hS : MeasurableSet S) :
    P.proj S * P.proj S = P.proj S := by
  have h := P.proj_inter hS hS
  rw [Set.inter_self] at h
  exact h.symm

/-- `P(S)` fixes its own range: `P(S) (P(S) x) = P(S) x`. -/
theorem proj_apply_proj {S : Set ℝ} (hS : MeasurableSet S)
    (x : H) : P.proj S (P.proj S x) = P.proj S x := by
  have h := congrFun (congrArg DFunLike.coe
    (P.proj_mul_self hS)) x
  simpa [mul_apply_eq_comp] using h

/-- Self-adjointness in inner-product form:
`⟪P(S) x, y⟫ = ⟪x, P(S) y⟫`. -/
theorem inner_proj_left {S : Set ℝ} (hS : MeasurableSet S)
    (x y : H) :
    inner ℂ (P.proj S x) y = inner ℂ x (P.proj S y) := by
  have hstar : star (P.proj S) = P.proj S :=
    P.proj_selfAdjoint hS
  rw [← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, hstar]

/-- Disjoint Borel sets have orthogonal ranges:
`⟪P(S) x, P(T) y⟫ = 0` when `S` and `T` are disjoint. -/
theorem inner_proj_proj_of_disjoint {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (h : Disjoint S T) (x y : H) :
    inner ℂ (P.proj S x) (P.proj T y) = 0 := by
  rw [P.inner_proj_left hS]
  have hmul : P.proj S * P.proj T = 0 := by
    have hi := P.proj_inter hS hT
    rw [Set.disjoint_iff_inter_eq_empty.mp h,
      P.proj_empty] at hi
    exact hi.symm
  have happly : P.proj S (P.proj T y) = 0 := by
    have := congrFun (congrArg DFunLike.coe hmul) y
    simpa [mul_apply_eq_comp] using this
  rw [happly, inner_zero_right]

/-- Pythagoras at one projection:
`‖x‖² = ‖P(S) x‖² + ‖x - P(S) x‖²`. -/
theorem norm_sq_eq_proj_add_compl {S : Set ℝ}
    (hS : MeasurableSet S) (x : H) :
    ‖x‖ ^ 2 = ‖P.proj S x‖ ^ 2 + ‖x - P.proj S x‖ ^ 2 := by
  have horth : inner ℂ (P.proj S x) (x - P.proj S x) = 0 := by
    rw [P.inner_proj_left hS, map_sub, P.proj_apply_proj hS,
      sub_self, inner_zero_right]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (P.proj S x) (x - P.proj S x) horth
  rw [add_sub_cancel] at h
  ring_nf at h ⊢
  exact h

/-- Contractivity: `‖P(S) x‖ ≤ ‖x‖`. -/
theorem norm_proj_apply_le {S : Set ℝ} (hS : MeasurableSet S)
    (x : H) : ‖P.proj S x‖ ≤ ‖x‖ := by
  have h := P.norm_sq_eq_proj_add_compl hS x
  have hle : ‖P.proj S x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [h]
    exact le_add_of_nonneg_right (by positivity)
  have habs := abs_le_of_sq_le_sq hle (norm_nonneg x)
  rwa [abs_of_nonneg (norm_nonneg _)] at habs

/-- Operator-norm contractivity: `‖P(S)‖ ≤ 1`. -/
theorem proj_opNorm_le_one {S : Set ℝ} (hS : MeasurableSet S) :
    ‖P.proj S‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simpa using P.norm_proj_apply_le hS x

/-- Two-set finite additivity, strong form: for disjoint
Borel `S T`, `P(S ∪ T) x = P(S) x + P(T) x`. This is the
countable-additivity axiom applied to `S, T, ∅, ∅, …`. -/
theorem proj_union_apply_of_disjoint {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (h : Disjoint S T) (x : H) :
    P.proj (S ∪ T) x = P.proj S x + P.proj T x := by
  classical
  set U : ℕ → Set ℝ := fun k =>
    match k with | 0 => S | 1 => T | _ => ∅ with hU
  have hU0 : U 0 = S := rfl
  have hU1 : U 1 = T := rfl
  have hUge : ∀ k, 2 ≤ k → U k = ∅ := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rfl
  have hmeas : ∀ k, MeasurableSet (U k) := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0; exact hS
    by_cases hk1 : k = 1
    · subst hk1; exact hT
    have hk2 : 2 ≤ k := by omega
    rw [hUge k hk2]
    exact MeasurableSet.empty
  have hdisj : ∀ i j : ℕ, i ≠ j → Disjoint (U i) (U j) := by
    intro i j hij
    by_cases hi : 2 ≤ i
    · rw [hUge i hi]; simp
    by_cases hj : 2 ≤ j
    · rw [hUge j hj]; simp
    interval_cases i <;> interval_cases j
    · exact absurd rfl hij
    · exact h
    · exact h.symm
    · exact absurd rfl hij
  have hunion : (⋃ k, U k) = S ∪ T := by
    apply Set.Subset.antisymm
    · intro u hu
      simp only [Set.mem_iUnion] at hu
      obtain ⟨k, hk⟩ := hu
      by_cases hk0 : k = 0
      · subst hk0; exact Or.inl hk
      by_cases hk1 : k = 1
      · subst hk1; exact Or.inr hk
      have hk2 : 2 ≤ k := by omega
      rw [hUge k hk2] at hk
      exact absurd hk (Set.notMem_empty u)
    · rintro u (hu | hu)
      · exact Set.mem_iUnion.mpr ⟨0, hu⟩
      · exact Set.mem_iUnion.mpr ⟨1, hu⟩
  have hsum := P.proj_hasSum hmeas hdisj x
  rw [hunion] at hsum
  have hfin : HasSum (fun k => P.proj (U k) x)
      (P.proj S x + P.proj T x) := by
    have h0 : HasSum (fun k => P.proj (U k) x)
        (∑ k ∈ ({0, 1} : Finset ℕ), P.proj (U k) x) :=
      hasSum_sum_of_ne_finset_zero (s := {0, 1}) (by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton,
          not_or] at hk
        have hk2 : 2 ≤ k := by omega
        rw [hUge k hk2, P.proj_empty]
        simp)
    have hsum01 : (∑ k ∈ ({0, 1} : Finset ℕ),
        P.proj (U k) x) = P.proj S x + P.proj T x := by
      rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1),
        hU0, hU1]
    rwa [hsum01] at h0
  exact tendsto_nhds_unique hsum hfin

/-- Two-set finite additivity: `P(S ∪ T) = P(S) + P(T)` for
disjoint Borel `S T`. -/
theorem proj_union_of_disjoint {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (h : Disjoint S T) :
    P.proj (S ∪ T) = P.proj S + P.proj T := by
  ext x
  rw [P.proj_union_apply_of_disjoint hS hT h x]
  simp

/-- Complement: `P(Sᶜ) = 1 - P(S)` for Borel `S`. -/
theorem proj_compl {S : Set ℝ} (hS : MeasurableSet S) :
    P.proj Sᶜ = 1 - P.proj S := by
  have h := P.proj_union_of_disjoint hS hS.compl
    disjoint_compl_right
  rw [Set.union_compl_self, P.proj_univ] at h
  rw [h]
  abel

/-- Finite additivity over a pairwise disjoint Borel family:
`P(⋃ i ∈ t, S i) = ∑ i ∈ t, P(S i)`. -/
theorem proj_biUnion_sum_of_disjoint {ι : Type*}
    (t : Finset ι) (S : ι → Set ℝ)
    (hmeas : ∀ i ∈ t, MeasurableSet (S i))
    (hdisj : ∀ i ∈ t, ∀ j ∈ t, i ≠ j →
      Disjoint (S i) (S j)) :
    P.proj (⋃ i ∈ t, S i) = ∑ i ∈ t, P.proj (S i) := by
  classical
  induction t using Finset.induction with
  | empty => simp [P.proj_empty]
  | insert i t hi ih =>
    have hmeas_t : ∀ j ∈ t, MeasurableSet (S j) :=
      fun j hj => hmeas j (Finset.mem_insert_of_mem hj)
    have hdisj_t : ∀ j ∈ t, ∀ k ∈ t, j ≠ k →
        Disjoint (S j) (S k) :=
      fun j hj k hk hjk => hdisj j
        (Finset.mem_insert_of_mem hj) k
        (Finset.mem_insert_of_mem hk) hjk
    rw [Finset.sum_insert hi, ← ih hmeas_t hdisj_t,
      Finset.set_biUnion_insert]
    apply P.proj_union_of_disjoint
      (hmeas i (Finset.mem_insert_self i t))
      (Finset.measurableSet_biUnion t hmeas_t)
    rw [Set.disjoint_left]
    rintro u hu hmem
    simp only [Set.mem_iUnion₂] at hmem
    obtain ⟨j, hj, huj⟩ := hmem
    have hij : i ≠ j := fun hh => hi (hh ▸ hj)
    exact Set.disjoint_left.mp
      (hdisj i (Finset.mem_insert_self i t) j
        (Finset.mem_insert_of_mem hj) hij) hu huj

/-! ## Finite Pythagoras and the scalar measure -/

omit [CompleteSpace H] in
/-- Finite Pythagoras for a pairwise orthogonal family. -/
theorem norm_sum_sq_of_pairwise_inner_eq_zero {ι : Type*}
    (t : Finset ι) (v : ι → H)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j →
      inner ℂ (v i) (v j) = 0) :
    ‖∑ i ∈ t, v i‖ ^ 2 = ∑ i ∈ t, ‖v i‖ ^ 2 := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert i t hi ih =>
    have h_t : ∀ a ∈ t, ∀ b ∈ t, a ≠ b →
        inner ℂ (v a) (v b) = 0 :=
      fun a ha b hb hab => h a (Finset.mem_insert_of_mem ha)
        b (Finset.mem_insert_of_mem hb) hab
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      ← ih h_t]
    have horth : inner ℂ (v i) (∑ j ∈ t, v j) = 0 := by
      rw [inner_sum]
      apply Finset.sum_eq_zero
      intro j hj
      exact h i (Finset.mem_insert_self i t) j
        (Finset.mem_insert_of_mem hj)
        (fun hij => hi (hij ▸ hj))
    have hpyth :=
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (v i) (∑ j ∈ t, v j) horth
    ring_nf at hpyth ⊢
    exact hpyth

/-- Countable additivity of the scalar mass: for pairwise
disjoint Borel `S k`,
`∑ k, ‖P(S k) x‖² = ‖P(⋃ k, S k) x‖²` as a `HasSum`.
This is Pythagoras for the orthogonal series supplied by
the strong-additivity axiom. -/
theorem hasSum_norm_sq_proj {S : ℕ → Set ℝ}
    (hmeas : ∀ k, MeasurableSet (S k))
    (hdisj : ∀ i j : ℕ, i ≠ j → Disjoint (S i) (S j))
    (x : H) :
    HasSum (fun k => ‖P.proj (S k) x‖ ^ 2)
      (‖P.proj (⋃ k, S k) x‖ ^ 2) := by
  have horth : ∀ (t : Finset ℕ) (i : ℕ), i ∈ t →
      ∀ j : ℕ, j ∈ t → i ≠ j →
      inner ℂ (P.proj (S i) x) (P.proj (S j) x) = 0 :=
    fun t i _ j _ hij => P.inner_proj_proj_of_disjoint
      (hmeas i) (hmeas j) (hdisj i j hij) x x
  have hpyth : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, ‖P.proj (S k) x‖ ^ 2)
        = ‖∑ k ∈ Finset.range N, P.proj (S k) x‖ ^ 2 := by
    intro N
    rw [norm_sum_sq_of_pairwise_inner_eq_zero
      (Finset.range N) (fun k => P.proj (S k) x)
      (horth (Finset.range N))]
  have hbound : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, ‖P.proj (S k) x‖ ^ 2)
        ≤ ‖x‖ ^ 2 := by
    intro N
    rw [hpyth N]
    have hsum_eq : (∑ k ∈ Finset.range N, P.proj (S k) x)
        = P.proj (⋃ k ∈ Finset.range N, S k) x := by
      rw [P.proj_biUnion_sum_of_disjoint (Finset.range N) S
        (fun k _ => hmeas k)
        (fun i _ j _ hij => hdisj i j hij)]
      simp
    rw [hsum_eq]
    have hle := P.norm_proj_apply_le
      (Finset.measurableSet_biUnion (Finset.range N)
        (fun k _ => hmeas k)) x
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hsumm : Summable (fun k => ‖P.proj (S k) x‖ ^ 2) :=
    summable_of_sum_range_le (fun k => by positivity) hbound
  have htend : Tendsto
      (fun N => ∑ k ∈ Finset.range N, ‖P.proj (S k) x‖ ^ 2)
      atTop (𝓝 (‖P.proj (⋃ k, S k) x‖ ^ 2)) := by
    have hvec := (P.proj_hasSum hmeas hdisj x).tendsto_sum_nat
    have hnorm : Tendsto
        (fun N => ‖∑ k ∈ Finset.range N,
          P.proj (S k) x‖ ^ 2)
        atTop (𝓝 (‖P.proj (⋃ k, S k) x‖ ^ 2)) :=
      (((continuous_norm.tendsto _).comp hvec).pow 2)
    simpa only [hpyth] using hnorm
  have htsum : (∑' k, ‖P.proj (S k) x‖ ^ 2)
      = ‖P.proj (⋃ k, S k) x‖ ^ 2 :=
    tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat htend
  rw [← htsum]
  exact hsumm.hasSum

/-- The scalar measure of `x` against `P`:
`μₓ(S) = ‖P(S) x‖²` on Borel sets, as a genuine finite
measure on `ℝ`. Countable additivity is
`hasSum_norm_sq_proj`. -/
noncomputable def scalarMeasure (x : H) : Measure ℝ :=
  Measure.ofMeasurable
    (fun S _ => ENNReal.ofReal (‖P.proj S x‖ ^ 2))
    (by simp [P.proj_empty])
    (by
      intro S hmeas hdisj
      have hdisj' : ∀ i j : ℕ, i ≠ j →
          Disjoint (S i) (S j) := fun i j hij =>
        hdisj hij
      have hsum := P.hasSum_norm_sq_proj hmeas hdisj' x
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun k => by positivity) hsum.summable,
        hsum.tsum_eq])

/-- The scalar measure on a Borel set:
`μₓ(S) = ENNReal.ofReal ‖P(S) x‖²`. -/
theorem scalarMeasure_apply (x : H) {S : Set ℝ}
    (hS : MeasurableSet S) :
    P.scalarMeasure x S
      = ENNReal.ofReal (‖P.proj S x‖ ^ 2) :=
  Measure.ofMeasurable_apply S hS

/-- Total scalar mass: `μₓ(univ) = ‖x‖²` (as an `ENNReal`). -/
theorem scalarMeasure_univ (x : H) :
    P.scalarMeasure x Set.univ
      = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [P.scalarMeasure_apply x MeasurableSet.univ,
    P.proj_univ]
  simp

/-- The scalar measure is finite. -/
instance scalarMeasure_isFinite (x : H) :
    IsFiniteMeasure (P.scalarMeasure x) :=
  ⟨by rw [P.scalarMeasure_univ x]; exact ENNReal.ofReal_lt_top⟩

end GenPVM

/-! ## Simple integrals in partition form -/

variable (P : GenPVM H)

/-- A finite Borel partition of `ℝ`: measurable, pairwise
disjoint pieces covering `ℝ`. -/
def GenPartition {ι : Type*} (t : Finset ι)
    (S : ι → Set ℝ) : Prop :=
  (∀ i ∈ t, MeasurableSet (S i))
    ∧ (∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (S i) (S j))
    ∧ (⋃ i ∈ t, S i) = Set.univ

/-- The simple function presented by partition data:
`u ↦ ∑ i ∈ t, c i 1_{S i}(u)`. -/
noncomputable def genSimpleFunction {ι : Type*}
    (t : Finset ι) (c : ι → ℂ) (S : ι → Set ℝ) : ℝ → ℂ :=
  fun u => ∑ i ∈ t, (S i).indicator (fun _ => c i) u

/-- The integral of partition data against `P`:
`∑ i ∈ t, c i • P(S i)`. -/
noncomputable def genSimpleIntegral {ι : Type*}
    (t : Finset ι) (c : ι → ℂ) (S : ι → Set ℝ) :
    H →L[ℂ] H :=
  ∑ i ∈ t, c i • P.proj (S i)

/-- Every point lies in a piece of a partition. -/
theorem GenPartition.exists_mem {ι : Type*} {t : Finset ι}
    {S : ι → Set ℝ} (hpart : GenPartition t S) (u : ℝ) :
    ∃ i ∈ t, u ∈ S i := by
  have hu : u ∈ ⋃ i ∈ t, S i := by
    rw [hpart.2.2]
    exact Set.mem_univ u
  obtain ⟨i, hi, hu⟩ := Set.mem_iUnion₂.mp hu
  exact ⟨i, hi, hu⟩

/-- On the piece `S i` the simple function is the constant
`c i`. -/
theorem genSimpleFunction_apply_of_mem {ι : Type*}
    {t : Finset ι} {c : ι → ℂ} {S : ι → Set ℝ}
    (hpart : GenPartition t S) {i : ι} (hi : i ∈ t)
    {u : ℝ} (hu : u ∈ S i) :
    genSimpleFunction t c S u = c i := by
  unfold genSimpleFunction
  refine (Finset.sum_eq_single i ?_ ?_).trans ?_
  · intro j hj hji
    have hju : u ∉ S j := by
      intro hju
      exact Set.disjoint_left.mp
        (hpart.2.1 i hi j hj (fun hh => hji hh.symm)) hu hju
    simp [Set.indicator_of_notMem, hju]
  · intro h
    exact absurd hi h
  · simp [Set.indicator_of_mem, hu]

/-- A partition simple function is Borel measurable. -/
theorem genSimpleFunction_measurable {ι : Type*}
    {t : Finset ι} {c : ι → ℂ} {S : ι → Set ℝ}
    (hpart : GenPartition t S) :
    Measurable (genSimpleFunction t c S) := by
  unfold genSimpleFunction
  exact Finset.measurable_sum t fun i hi =>
    measurable_const.indicator (hpart.1 i hi)

/-- Sup bound from coefficient bound, on a partition. -/
theorem genSimpleFunction_norm_le {ι : Type*}
    {t : Finset ι} {c : ι → ℂ} {S : ι → Set ℝ}
    (hpart : GenPartition t S) {C : ℝ}
    (hc : ∀ i ∈ t, ‖c i‖ ≤ C) (u : ℝ) :
    ‖genSimpleFunction t c S u‖ ≤ C := by
  obtain ⟨i, hi, hu⟩ := hpart.exists_mem u
  rw [genSimpleFunction_apply_of_mem hpart hi hu]
  exact hc i hi

/-- The simple integral applied to a vector. -/
theorem genSimpleIntegral_apply {ι : Type*}
    (t : Finset ι) (c : ι → ℂ) (S : ι → Set ℝ) (x : H) :
    genSimpleIntegral P t c S x
      = ∑ i ∈ t, c i • P.proj (S i) x := by
  simp [genSimpleIntegral]

/-- **Pythagoras for the simple integral**:
`‖(∫ φ dP) x‖² = ∑ i ∈ t, ‖c i‖² ‖P(S i) x‖²`
on a partition. Disjoint ranges are orthogonal; this is
where the PVM axioms enter the integral. -/
theorem genSimpleIntegral_norm_sq_apply {ι : Type*}
    {t : Finset ι} {c : ι → ℂ} {S : ι → Set ℝ}
    (hpart : GenPartition t S) (x : H) :
    ‖genSimpleIntegral P t c S x‖ ^ 2
      = ∑ i ∈ t, ‖c i‖ ^ 2 * ‖P.proj (S i) x‖ ^ 2 := by
  rw [genSimpleIntegral_apply,
    GenPVM.norm_sum_sq_of_pairwise_inner_eq_zero t
      (fun i => c i • P.proj (S i) x) (by
        intro i hi j hj hij
        rw [inner_smul_left, inner_smul_right,
          P.inner_proj_proj_of_disjoint (hpart.1 i hi)
            (hpart.1 j hj) (hpart.2.1 i hi j hj hij) x x]
        simp)]
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_smul, mul_pow]

/-- The pieces of a partition exhaust the mass of `x`:
`∑ i ∈ t, ‖P(S i) x‖² = ‖x‖²`. -/
theorem genPartition_sum_norm_sq_proj {ι : Type*}
    {t : Finset ι} {S : ι → Set ℝ}
    (hpart : GenPartition t S) (x : H) :
    (∑ i ∈ t, ‖P.proj (S i) x‖ ^ 2) = ‖x‖ ^ 2 := by
  have h := genSimpleIntegral_norm_sq_apply P hpart
    (c := fun _ => 1) x
  rw [genSimpleIntegral_apply] at h
  simp only [one_smul, norm_one, one_pow, one_mul] at h
  rw [← h]
  congr 1
  have hsum : (∑ i ∈ t, P.proj (S i) x) = x := by
    have hbi := P.proj_biUnion_sum_of_disjoint t S hpart.1
      hpart.2.1
    rw [hpart.2.2, P.proj_univ] at hbi
    have := congrFun (congrArg DFunLike.coe hbi) x
    simpa using this.symm
  rw [hsum]

/-- Norm bound for the simple integral from a coefficient
bound: `‖(∫ φ dP) x‖ ≤ C ‖x‖`. -/
theorem genSimpleIntegral_norm_apply_le {ι : Type*}
    {t : Finset ι} {c : ι → ℂ} {S : ι → Set ℝ}
    (hpart : GenPartition t S) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ i ∈ t, ‖c i‖ ≤ C) (x : H) :
    ‖genSimpleIntegral P t c S x‖ ≤ C * ‖x‖ := by
  have hsq : ‖genSimpleIntegral P t c S x‖ ^ 2
      ≤ (C * ‖x‖) ^ 2 := by
    rw [genSimpleIntegral_norm_sq_apply P hpart, mul_pow,
      ← genPartition_sum_norm_sq_proj P hpart x,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hci : ‖c i‖ ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hc i hi) 2
    calc ‖c i‖ ^ 2 * ‖P.proj (S i) x‖ ^ 2
        ≤ C ^ 2 * ‖P.proj (S i) x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hci (by positivity)
      _ = C ^ 2 * ‖P.proj (S i) x‖ ^ 2 := rfl
  have habs := abs_le_of_sq_le_sq hsq
    (mul_nonneg hC (norm_nonneg x))
  rwa [abs_of_nonneg (norm_nonneg _)] at habs

/-- Operator-norm bound for the simple integral:
`‖∫ φ dP‖ ≤ C` from a coefficient bound `C`. -/
theorem genSimpleIntegral_opNorm_le {ι : Type*}
    {t : Finset ι} {c : ι → ℂ} {S : ι → Set ℝ}
    (hpart : GenPartition t S) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ i ∈ t, ‖c i‖ ≤ C) :
    ‖genSimpleIntegral P t c S‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun x =>
    genSimpleIntegral_norm_apply_le P hpart hC hc x

/-- **The exact scalar-measure identity for simple
functions**:
`‖(∫ φ dP) x‖² = ∫ u, ‖φ u‖² ∂μₓ`.
This identity is the engine of the strong limit: it turns
operator convergence on a vector into `L²(μₓ)` convergence
of the symbols, where dominated convergence applies. -/
theorem genSimpleIntegral_norm_sq_eq_integral_scalar
    {ι : Type*} {t : Finset ι} {c : ι → ℂ}
    {S : ι → Set ℝ} (hpart : GenPartition t S) (x : H) :
    ‖genSimpleIntegral P t c S x‖ ^ 2
      = ∫ u, ‖genSimpleFunction t c S u‖ ^ 2
          ∂(P.scalarMeasure x) := by
  rw [genSimpleIntegral_norm_sq_apply P hpart]
  have hfun : (fun u => ‖genSimpleFunction t c S u‖ ^ 2)
      = fun u => ∑ i ∈ t,
          (S i).indicator (fun _ => ‖c i‖ ^ 2) u := by
    funext u
    obtain ⟨i, hi, hu⟩ := hpart.exists_mem u
    rw [genSimpleFunction_apply_of_mem hpart hi hu]
    calc ‖c i‖ ^ 2
        = (S i).indicator (fun _ => ‖c i‖ ^ 2) u := by
          simp [Set.indicator_of_mem, hu]
      _ = ∑ j ∈ t,
            (S j).indicator (fun _ => ‖c j‖ ^ 2) u := by
          refine (Finset.sum_eq_single (f := fun j =>
              (S j).indicator (fun _ => ‖c j‖ ^ 2) u) i ?_ ?_).symm
          · intro j hj hji
            have hju : u ∉ S j := by
              intro hju
              exact Set.disjoint_left.mp
                (hpart.2.1 i hi j hj
                  (fun hh => hji hh.symm)) hu hju
            simp [Set.indicator_of_notMem, hju]
          · intro h
            exact absurd hi h
  rw [hfun, integral_finsetSum (μ := P.scalarMeasure x) t
    (f := fun i u => (S i).indicator (fun _ => ‖c i‖ ^ 2) u)
    (fun i hi =>
    (integrable_const (‖c i‖ ^ 2)).indicator (hpart.1 i hi))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_indicator (hpart.1 i hi), setIntegral_const,
    show (P.scalarMeasure x).real (S i)
        = ((P.scalarMeasure x) (S i)).toReal from rfl,
    P.scalarMeasure_apply x (hpart.1 i hi),
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    mul_comm]

/-! ## Independence of presentation and simple algebra -/

/-- Summing the projections of `S ∩ T j` over a partition
recovers `P(S)`. -/
theorem genProj_sum_inter_partition {κ : Type*}
    {t : Finset κ} {T : κ → Set ℝ}
    (hpart : GenPartition t T) {S : Set ℝ}
    (hS : MeasurableSet S) :
    (∑ j ∈ t, P.proj (S ∩ T j)) = P.proj S := by
  rw [← P.proj_biUnion_sum_of_disjoint t
    (fun j => S ∩ T j)
    (fun j hj => hS.inter (hpart.1 j hj))
    (fun i hi j hj hij => by
      rw [Set.disjoint_left]
      rintro u ⟨-, hu⟩ ⟨-, hv⟩
      exact Set.disjoint_left.mp
        (hpart.2.1 i hi j hj hij) hu hv)]
  congr 1
  ext u
  constructor
  · intro hu
    obtain ⟨j, -, huj⟩ := Set.mem_iUnion₂.mp hu
    exact huj.1
  · intro hu
    obtain ⟨j, hj, huj⟩ := hpart.exists_mem u
    exact Set.mem_iUnion₂.mpr ⟨j, hj, hu, huj⟩

/-- **The simple integral is independent of the partition
presenting it**: two partition data with the same simple
function have the same integral. Common refinement. -/
theorem genSimpleIntegral_eq_of_function_eq
    {ι κ : Type*} {t : Finset ι} {c : ι → ℂ}
    {S : ι → Set ℝ} {t' : Finset κ} {d : κ → ℂ}
    {T : κ → Set ℝ}
    (hpart : GenPartition t S) (hpart' : GenPartition t' T)
    (hfun : ∀ u : ℝ,
      genSimpleFunction t c S u
        = genSimpleFunction t' d T u) :
    genSimpleIntegral P t c S
      = genSimpleIntegral P t' d T := by
  have hexpand : genSimpleIntegral P t c S
      = ∑ i ∈ t, ∑ j ∈ t', c i • P.proj (S i ∩ T j) := by
    unfold genSimpleIntegral
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.smul_sum,
      genProj_sum_inter_partition P hpart' (hpart.1 i hi)]
  have hexpand' : genSimpleIntegral P t' d T
      = ∑ j ∈ t', ∑ i ∈ t, d j • P.proj (S i ∩ T j) := by
    unfold genSimpleIntegral
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.smul_sum]
    congr 1
    have h := genProj_sum_inter_partition P hpart
      (hpart'.1 j hj)
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    rw [Set.inter_comm]
  rw [hexpand, hexpand', Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hempty : S i ∩ T j = ∅
  · rw [hempty, P.proj_empty]
    simp
  · obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr hempty
    have hcd : c i = d j := by
      have h1 : genSimpleFunction t c S u = c i :=
        genSimpleFunction_apply_of_mem hpart hi hu.1
      have h2 : genSimpleFunction t' d T u = d j :=
        genSimpleFunction_apply_of_mem hpart' hj hu.2
      rw [← h1, ← h2]
      exact hfun u
    rw [hcd]

/-- The product of two partitions is a partition. -/
theorem GenPartition.product {ι κ : Type*}
    {t : Finset ι} {S : ι → Set ℝ}
    {t' : Finset κ} {T : κ → Set ℝ}
    (hpart : GenPartition t S) (hpart' : GenPartition t' T) :
    GenPartition (t ×ˢ t')
      (fun p : ι × κ => S p.1 ∩ T p.2) := by
  refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_, ?_⟩
  · rw [Finset.mem_product] at hp
    exact (hpart.1 p.1 hp.1).inter (hpart'.1 p.2 hp.2)
  · rw [Finset.mem_product] at hp hq
    rw [Set.disjoint_left]
    rintro u ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := by
        intro h2
        exact hpq (Prod.ext h1 h2)
      exact Set.disjoint_left.mp
        (hpart'.2.1 p.2 hp.2 q.2 hq.2 h2) hu2 hv2
    · exact Set.disjoint_left.mp
        (hpart.2.1 p.1 hp.1 q.1 hq.1 h1) hu1 hv1
  · ext u
    constructor
    · intro _
      exact Set.mem_univ u
    · intro _
      obtain ⟨i, hi, hui⟩ := hpart.exists_mem u
      obtain ⟨j, hj, huj⟩ := hpart'.exists_mem u
      exact Set.mem_iUnion₂.mpr
        ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, hui, huj⟩

/-- Integral of the sum data over the product partition. -/
theorem genSimpleIntegral_product_add
    {ι κ : Type*} {t : Finset ι} {c : ι → ℂ}
    {S : ι → Set ℝ} {t' : Finset κ} {d : κ → ℂ}
    {T : κ → Set ℝ}
    (hpart : GenPartition t S) (hpart' : GenPartition t' T) :
    genSimpleIntegral P (t ×ˢ t')
        (fun p : ι × κ => c p.1 + d p.2)
        (fun p : ι × κ => S p.1 ∩ T p.2)
      = genSimpleIntegral P t c S
        + genSimpleIntegral P t' d T := by
  unfold genSimpleIntegral
  rw [Finset.sum_product]
  dsimp only
  have hterm : ∀ i ∈ t, ∀ j ∈ t',
      (c i + d j) • P.proj (S i ∩ T j)
        = c i • P.proj (S i ∩ T j)
          + d j • P.proj (S i ∩ T j) :=
    fun i _ j _ => add_smul (c i) (d j) _
  rw [Finset.sum_congr rfl (fun i hi =>
    Finset.sum_congr rfl (fun j hj => hterm i hi j hj))]
  simp only [Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.smul_sum,
      genProj_sum_inter_partition P hpart' (hpart.1 i hi)]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.smul_sum]
    congr 1
    have h := genProj_sum_inter_partition P hpart
      (hpart'.1 j hj)
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    rw [Set.inter_comm]

/-- Integral of the difference data over the product
partition. -/
theorem genSimpleIntegral_product_sub
    {ι κ : Type*} {t : Finset ι} {c : ι → ℂ}
    {S : ι → Set ℝ} {t' : Finset κ} {d : κ → ℂ}
    {T : κ → Set ℝ}
    (hpart : GenPartition t S) (hpart' : GenPartition t' T) :
    genSimpleIntegral P (t ×ˢ t')
        (fun p : ι × κ => c p.1 - d p.2)
        (fun p : ι × κ => S p.1 ∩ T p.2)
      = genSimpleIntegral P t c S
        - genSimpleIntegral P t' d T := by
  unfold genSimpleIntegral
  rw [Finset.sum_product]
  dsimp only
  have hterm : ∀ i ∈ t, ∀ j ∈ t',
      (c i - d j) • P.proj (S i ∩ T j)
        = c i • P.proj (S i ∩ T j)
          - d j • P.proj (S i ∩ T j) :=
    fun i _ j _ => sub_smul (c i) (d j) _
  rw [Finset.sum_congr rfl (fun i hi =>
    Finset.sum_congr rfl (fun j hj => hterm i hi j hj))]
  simp only [Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.smul_sum,
      genProj_sum_inter_partition P hpart' (hpart.1 i hi)]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.smul_sum]
    congr 1
    have h := genProj_sum_inter_partition P hpart
      (hpart'.1 j hj)
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    rw [Set.inter_comm]

/-- Integral of the product data over the product
partition: multiplicativity at the simple level, from
`P(S ∩ T) = P(S) P(T)`. -/
theorem genSimpleIntegral_product_mul
    {ι κ : Type*} {t : Finset ι} {c : ι → ℂ}
    {S : ι → Set ℝ} {t' : Finset κ} {d : κ → ℂ}
    {T : κ → Set ℝ}
    (hpart : GenPartition t S) (hpart' : GenPartition t' T) :
    genSimpleIntegral P (t ×ˢ t')
        (fun p : ι × κ => c p.1 * d p.2)
        (fun p : ι × κ => S p.1 ∩ T p.2)
      = genSimpleIntegral P t c S
        * genSimpleIntegral P t' d T := by
  unfold genSimpleIntegral
  rw [Finset.sum_product, Finset.sum_mul_sum]
  dsimp only
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [P.proj_inter (hpart.1 i hi) (hpart'.1 j hj)]
  exact (smul_mul_smul_comm (c i) (P.proj (S i))
      (d j) (P.proj (T j))).symm

/-- Scalar multiple of partition data. -/
theorem genSimpleIntegral_smul_coeff {ι : Type*}
    (t : Finset ι) (c : ι → ℂ) (S : ι → Set ℝ) (a : ℂ) :
    genSimpleIntegral P t (fun i => a * c i) S
      = a • genSimpleIntegral P t c S := by
  unfold genSimpleIntegral
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul]

/-- Conjugate partition data integrates to the adjoint. -/
theorem genSimpleIntegral_conj_coeff {ι : Type*}
    {t : Finset ι} {c : ι → ℂ} {S : ι → Set ℝ}
    (hpart : GenPartition t S) :
    genSimpleIntegral P t
        (fun i => (starRingEnd ℂ) (c i)) S
      = star (genSimpleIntegral P t c S) := by
  unfold genSimpleIntegral
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [star_smul, P.proj_selfAdjoint (hpart.1 i hi)]
  rfl

/-- The product-partition simple function is the pointwise
operation of the two simple functions. -/
theorem genSimpleFunction_product_apply
    {ι κ : Type*} {t : Finset ι} {c : ι → ℂ}
    {S : ι → Set ℝ} {t' : Finset κ} {d : κ → ℂ}
    {T : κ → Set ℝ}
    (hpart : GenPartition t S) (hpart' : GenPartition t' T)
    (op : ℂ → ℂ → ℂ) (u : ℝ) :
    genSimpleFunction (t ×ˢ t')
        (fun p : ι × κ => op (c p.1) (d p.2))
        (fun p : ι × κ => S p.1 ∩ T p.2) u
      = op (genSimpleFunction t c S u)
          (genSimpleFunction t' d T u) := by
  obtain ⟨i, hi, hui⟩ := hpart.exists_mem u
  obtain ⟨j, hj, huj⟩ := hpart'.exists_mem u
  have h1 : genSimpleFunction (t ×ˢ t')
        (fun p : ι × κ => op (c p.1) (d p.2))
        (fun p : ι × κ => S p.1 ∩ T p.2) u
      = op (c i) (d j) :=
    genSimpleFunction_apply_of_mem (i := (i, j))
      (hpart.product hpart')
      (Finset.mem_product.mpr ⟨hi, hj⟩) ⟨hui, huj⟩
  have h2 : genSimpleFunction t c S u = c i :=
    genSimpleFunction_apply_of_mem hpart hi hui
  have h3 : genSimpleFunction t' d T u = d j :=
    genSimpleFunction_apply_of_mem hpart' hj huj
  rw [h1, h2, h3]

/-! ## The integral of a simple function -/

/-- The integral of a simple function `φ` against `P`, in
canonical fibre form:
`∫ φ dP = ∑ z ∈ range φ, z • P(φ⁻¹' {z})`. -/
noncomputable def genSimpleFuncIntegral
    (φ : MeasureTheory.SimpleFunc ℝ ℂ) : H →L[ℂ] H :=
  genSimpleIntegral P φ.range id (fun z => φ ⁻¹' {z})

/-- The fibres of a simple function partition `ℝ`. -/
theorem genPartition_simpleFunc_fibers
    (φ : MeasureTheory.SimpleFunc ℝ ℂ) :
    GenPartition φ.range (fun z => φ ⁻¹' {z}) := by
  refine ⟨fun z _ => φ.measurableSet_fiber z,
    fun z _ w _ hzw => ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro u hu hv
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
      at hu hv
    exact hzw (hu.symm.trans hv)
  · ext u
    constructor
    · intro _
      exact Set.mem_univ u
    · intro _
      exact Set.mem_iUnion₂.mpr
        ⟨φ u, φ.mem_range_self u, rfl⟩

/-- The fibre data presents `φ` itself. -/
theorem genSimpleFunction_fibers
    (φ : MeasureTheory.SimpleFunc ℝ ℂ) (u : ℝ) :
    genSimpleFunction φ.range id (fun z => φ ⁻¹' {z}) u
      = φ u :=
  genSimpleFunction_apply_of_mem
    (genPartition_simpleFunc_fibers φ)
    (φ.mem_range_self u) rfl

/-- Any partition presenting `φ` integrates to `∫ φ dP`. -/
theorem genSimpleIntegral_eq_simpleFuncIntegral
    {ι : Type*} {t : Finset ι} {c : ι → ℂ}
    {S : ι → Set ℝ} (hpart : GenPartition t S)
    (φ : MeasureTheory.SimpleFunc ℝ ℂ)
    (hfun : ∀ u : ℝ, genSimpleFunction t c S u = φ u) :
    genSimpleIntegral P t c S
      = genSimpleFuncIntegral P φ :=
  genSimpleIntegral_eq_of_function_eq P hpart
    (genPartition_simpleFunc_fibers φ)
    (fun u => by rw [hfun u, genSimpleFunction_fibers])

/-- **Exact identity**:
`‖(∫ φ dP) x‖² = ∫ u, ‖φ u‖² ∂μₓ` for simple `φ`. -/
theorem genSimpleFuncIntegral_norm_sq_eq_integral_scalar
    (φ : MeasureTheory.SimpleFunc ℝ ℂ) (x : H) :
    ‖genSimpleFuncIntegral P φ x‖ ^ 2
      = ∫ u, ‖φ u‖ ^ 2 ∂(P.scalarMeasure x) := by
  unfold genSimpleFuncIntegral
  rw [genSimpleIntegral_norm_sq_eq_integral_scalar P
    (genPartition_simpleFunc_fibers φ) x]
  congr 1
  funext u
  rw [genSimpleFunction_fibers]

/-- Norm bound for the simple integral from a sup bound
on `φ`: `‖(∫ φ dP) x‖ ≤ C ‖x‖`. -/
theorem genSimpleFuncIntegral_norm_apply_le
    (φ : MeasureTheory.SimpleFunc ℝ ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hφ : ∀ u : ℝ, ‖φ u‖ ≤ C) (x : H) :
    ‖genSimpleFuncIntegral P φ x‖ ≤ C * ‖x‖ := by
  unfold genSimpleFuncIntegral
  apply genSimpleIntegral_norm_apply_le P
    (genPartition_simpleFunc_fibers φ) hC _ x
  intro z hz
  obtain ⟨u, hu⟩ := MeasureTheory.SimpleFunc.mem_range.mp hz
  rw [← hu]
  exact hφ u

/-- Operator-norm bound: `‖∫ φ dP‖ ≤ C`. -/
theorem genSimpleFuncIntegral_opNorm_le
    (φ : MeasureTheory.SimpleFunc ℝ ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hφ : ∀ u : ℝ, ‖φ u‖ ≤ C) :
    ‖genSimpleFuncIntegral P φ‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun x =>
    genSimpleFuncIntegral_norm_apply_le P φ hC hφ x

/-- Additivity of the simple integral. -/
theorem genSimpleFuncIntegral_add
    (φ ψ : MeasureTheory.SimpleFunc ℝ ℂ) :
    genSimpleFuncIntegral P (φ + ψ)
      = genSimpleFuncIntegral P φ
        + genSimpleFuncIntegral P ψ := by
  have h := genSimpleIntegral_eq_simpleFuncIntegral P
    ((genPartition_simpleFunc_fibers φ).product
      (genPartition_simpleFunc_fibers ψ)) (φ + ψ)
    (fun u => by
      rw [genSimpleFunction_product_apply
        (genPartition_simpleFunc_fibers φ)
        (genPartition_simpleFunc_fibers ψ) (· + ·) u,
        genSimpleFunction_fibers, genSimpleFunction_fibers]
      simp [MeasureTheory.SimpleFunc.coe_add])
  rw [← h, genSimpleIntegral_product_add P
    (genPartition_simpleFunc_fibers φ)
    (genPartition_simpleFunc_fibers ψ)]
  rfl

/-- Subtractivity of the simple integral. -/
theorem genSimpleFuncIntegral_sub
    (φ ψ : MeasureTheory.SimpleFunc ℝ ℂ) :
    genSimpleFuncIntegral P (φ - ψ)
      = genSimpleFuncIntegral P φ
        - genSimpleFuncIntegral P ψ := by
  have h := genSimpleIntegral_eq_simpleFuncIntegral P
    ((genPartition_simpleFunc_fibers φ).product
      (genPartition_simpleFunc_fibers ψ)) (φ - ψ)
    (fun u => by
      rw [genSimpleFunction_product_apply
        (genPartition_simpleFunc_fibers φ)
        (genPartition_simpleFunc_fibers ψ) (· - ·) u,
        genSimpleFunction_fibers, genSimpleFunction_fibers]
      simp [MeasureTheory.SimpleFunc.coe_sub])
  rw [← h, genSimpleIntegral_product_sub P
    (genPartition_simpleFunc_fibers φ)
    (genPartition_simpleFunc_fibers ψ)]
  rfl

/-- Multiplicativity of the simple integral. -/
theorem genSimpleFuncIntegral_mul
    (φ ψ : MeasureTheory.SimpleFunc ℝ ℂ) :
    genSimpleFuncIntegral P (φ * ψ)
      = genSimpleFuncIntegral P φ
        * genSimpleFuncIntegral P ψ := by
  have h := genSimpleIntegral_eq_simpleFuncIntegral P
    ((genPartition_simpleFunc_fibers φ).product
      (genPartition_simpleFunc_fibers ψ)) (φ * ψ)
    (fun u => by
      rw [genSimpleFunction_product_apply
        (genPartition_simpleFunc_fibers φ)
        (genPartition_simpleFunc_fibers ψ) (· * ·) u,
        genSimpleFunction_fibers, genSimpleFunction_fibers]
      simp [MeasureTheory.SimpleFunc.coe_mul])
  rw [← h, genSimpleIntegral_product_mul P
    (genPartition_simpleFunc_fibers φ)
    (genPartition_simpleFunc_fibers ψ)]
  rfl

/-- Scalar multiples of simple functions. -/
theorem genSimpleFuncIntegral_smul (a : ℂ)
    (φ : MeasureTheory.SimpleFunc ℝ ℂ) :
    genSimpleFuncIntegral P (a • φ)
      = a • genSimpleFuncIntegral P φ := by
  have h := genSimpleIntegral_eq_simpleFuncIntegral P
    (genPartition_simpleFunc_fibers φ) (a • φ)
    (c := fun z => a * z)
    (fun u => by
      obtain ⟨z, hz, hu⟩ :=
        (genPartition_simpleFunc_fibers φ).exists_mem u
      have h1 : genSimpleFunction φ.range
            (fun z => a * z) (fun z => φ ⁻¹' {z}) u
          = a * z :=
        genSimpleFunction_apply_of_mem
          (genPartition_simpleFunc_fibers φ) hz hu
      have hφu : φ u = z := hu
      rw [h1, ← hφu]
      simp [smul_eq_mul])
  rw [← h, genSimpleIntegral_smul_coeff]
  rfl

/-- Conjugate simple function integrates to the adjoint. -/
theorem genSimpleFuncIntegral_conj
    (φ : MeasureTheory.SimpleFunc ℝ ℂ) :
    genSimpleFuncIntegral P (φ.map (starRingEnd ℂ))
      = star (genSimpleFuncIntegral P φ) := by
  have h := genSimpleIntegral_eq_simpleFuncIntegral P
    (genPartition_simpleFunc_fibers φ)
    (φ.map (starRingEnd ℂ))
    (c := fun z => (starRingEnd ℂ) z)
    (fun u => by
      obtain ⟨z, hz, hu⟩ :=
        (genPartition_simpleFunc_fibers φ).exists_mem u
      have h1 : genSimpleFunction φ.range
            (fun z => (starRingEnd ℂ) z)
            (fun z => φ ⁻¹' {z}) u
          = (starRingEnd ℂ) z :=
        genSimpleFunction_apply_of_mem
          (genPartition_simpleFunc_fibers φ) hz hu
      have hφu : φ u = z := hu
      rw [h1, ← hφu]
      simp [MeasureTheory.SimpleFunc.map])
  rw [← h, genSimpleIntegral_conj_coeff P
    (genPartition_simpleFunc_fibers φ)]
  rfl

/-- Constant simple function: `∫ const c dP = c • 1`. -/
theorem genSimpleFuncIntegral_const (c : ℂ) :
    genSimpleFuncIntegral P
        (MeasureTheory.SimpleFunc.const ℝ c)
      = c • 1 := by
  have hpart : GenPartition ({()} : Finset Unit)
      (fun _ => Set.univ) := by
    refine ⟨fun _ _ => MeasurableSet.univ, ?_, ?_⟩
    · intro i _ j _ hij
      exact absurd (Subsingleton.elim i j) hij
    · ext u
      simp
  have h := genSimpleIntegral_eq_simpleFuncIntegral P hpart
    (MeasureTheory.SimpleFunc.const ℝ c)
    (c := fun _ => c) (S := fun _ => Set.univ)
    (fun u => by
      have h1 : genSimpleFunction ({()} : Finset Unit)
            (fun _ => c) (fun _ => Set.univ) u = c :=
        genSimpleFunction_apply_of_mem hpart
          (Finset.mem_singleton_self ()) (Set.mem_univ u)
      rw [h1]
      simp [MeasureTheory.SimpleFunc.const])
  rw [← h]
  unfold genSimpleIntegral
  simp [P.proj_univ]

/-- Indicator simple function: `∫ 1_S dP = P(S)` for Borel
`S`, where `1_S` is the piecewise simple function. -/
theorem genSimpleFuncIntegral_indicator {S : Set ℝ}
    (hS : MeasurableSet S) :
    genSimpleFuncIntegral P
        (MeasureTheory.SimpleFunc.piecewise S hS
          (MeasureTheory.SimpleFunc.const ℝ 1)
          (MeasureTheory.SimpleFunc.const ℝ 0))
      = P.proj S := by
  have hpart : GenPartition ({0, 1} : Finset ℕ)
      (fun i => if i = 0 then S else Sᶜ) := by
    refine ⟨fun i _ => ?_, fun i hi j hj hij => ?_, ?_⟩
    · by_cases hi0 : i = 0 <;> simp [hi0, hS, hS.compl]
    · simp only [Finset.mem_insert, Finset.mem_singleton]
        at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hij
      · simp [disjoint_compl_right]
      · simp [disjoint_compl_left]
      · exact absurd rfl hij
    · ext u
      constructor
      · intro _
        exact Set.mem_univ u
      · intro _
        by_cases hu : u ∈ S
        · exact Set.mem_iUnion₂.mpr
            ⟨0, by simp, by simp [hu]⟩
        · exact Set.mem_iUnion₂.mpr
            ⟨1, by simp, by simp [hu]⟩
  have h := genSimpleIntegral_eq_simpleFuncIntegral P hpart
    (MeasureTheory.SimpleFunc.piecewise S hS
      (MeasureTheory.SimpleFunc.const ℝ 1)
      (MeasureTheory.SimpleFunc.const ℝ 0))
    (c := fun i => if i = 0 then (1 : ℂ) else 0)
    (S := fun i => if i = 0 then S else Sᶜ)
    (fun u => by
      by_cases hu : u ∈ S
      · have h1 : genSimpleFunction ({0, 1} : Finset ℕ)
              (fun i => if i = 0 then (1 : ℂ) else 0)
              (fun i => if i = 0 then S else Sᶜ) u = 1 :=
          genSimpleFunction_apply_of_mem (i := 0) hpart
            (by simp) (by simp [hu])
        rw [h1]
        simp [MeasureTheory.SimpleFunc.piecewise_apply, hu,
          MeasureTheory.SimpleFunc.const]
      · have h1 : genSimpleFunction ({0, 1} : Finset ℕ)
              (fun i => if i = 0 then (1 : ℂ) else 0)
              (fun i => if i = 0 then S else Sᶜ) u = 0 :=
          genSimpleFunction_apply_of_mem (i := 1) hpart
            (by simp) (by simp [hu])
        rw [h1]
        simp [MeasureTheory.SimpleFunc.piecewise_apply, hu,
          MeasureTheory.SimpleFunc.const])
  rw [← h]
  unfold genSimpleIntegral
  rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
  simp

/-! ## The Borel integral as a strong limit -/

/-- Canonical simple approximants to a bounded Borel `f`
with `‖f‖ ≤ C`: nearest-point simple approximation inside
the closed disc of radius `C`. -/
noncomputable def genSpectralSimpleApprox {f : ℝ → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    MeasureTheory.SimpleFunc ℝ ℂ :=
  MeasureTheory.SimpleFunc.approxOn f hf
    (Metric.closedBall (0 : ℂ) C) 0
    (Metric.mem_closedBall_self hC) k

theorem genSpectralSimpleApprox_norm_le {f : ℝ → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (k : ℕ)
    (u : ℝ) :
    ‖genSpectralSimpleApprox hf hC k u‖ ≤ C := by
  have h : genSpectralSimpleApprox hf hC k u
      ∈ Metric.closedBall (0 : ℂ) C :=
    MeasureTheory.SimpleFunc.approxOn_mem hf
      (Metric.mem_closedBall_self hC) k u
  rwa [Metric.mem_closedBall, dist_zero_right] at h

theorem genSpectralSimpleApprox_tendsto {f : ℝ → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C) (u : ℝ) :
    Tendsto (fun k => genSpectralSimpleApprox hf hC k u)
      atTop (𝓝 (f u)) := by
  apply MeasureTheory.SimpleFunc.tendsto_approxOn hf
  apply subset_closure
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hb u

/-- **Dominated convergence against the scalar measure**:
uniformly bounded Borel `gₖ → f` pointwise gives
`∫ u, ‖gₖ u - f u‖² ∂μₓ → 0`. -/
theorem gen_tendsto_integral_norm_sq_sub {f : ℝ → ℂ}
    (hf : Measurable f) {C D : ℝ} (_hC : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C) (x : H)
    {g : ℕ → ℝ → ℂ} (hg : ∀ k, Measurable (g k))
    (hgb : ∀ k u, ‖g k u‖ ≤ D)
    (hglim : ∀ u : ℝ,
      Tendsto (fun k => g k u) atTop (𝓝 (f u))) :
    Tendsto (fun k => ∫ u, ‖g k u - f u‖ ^ 2
        ∂(P.scalarMeasure x)) atTop (𝓝 0) := by
  have hbound : ∀ k u, ‖g k u - f u‖ ^ 2 ≤ (D + C) ^ 2 := by
    intro k u
    apply pow_le_pow_left₀ (norm_nonneg _)
    calc ‖g k u - f u‖ ≤ ‖g k u‖ + ‖f u‖ :=
          norm_sub_le _ _
      _ ≤ D + C := add_le_add (hgb k u) (hb u)
  have h := tendsto_integral_of_dominated_convergence
    (μ := P.scalarMeasure x)
    (F := fun k u => ‖g k u - f u‖ ^ 2)
    (f := fun _ => (0 : ℝ))
    (fun _ => (D + C) ^ 2)
    (fun k => (((hg k).sub hf).norm.pow_const 2)
      |>.aestronglyMeasurable)
    (integrable_const _)
    (fun k => ae_of_all _ fun u => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hbound k u)
    (ae_of_all _ fun u => by
      have hlim := ((hglim u).sub
        (tendsto_const_nhds (x := f u))).norm.pow 2
      simpa using hlim)
  simpa using h

/-- Integrability of `‖g - f‖²` against `μₓ` for bounded
Borel `g f`. -/
theorem gen_integrable_norm_sq_sub {f g : ℝ → ℂ}
    (hf : Measurable f) (hg : Measurable g) {C : ℝ}
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C) (hgb : ∀ u : ℝ, ‖g u‖ ≤ C)
    (x : H) :
    Integrable (fun u => ‖g u - f u‖ ^ 2)
      (P.scalarMeasure x) := by
  apply Integrable.of_bound
    (((hg.sub hf).norm.pow_const 2).aestronglyMeasurable)
    ((2 * C) ^ 2)
  apply ae_of_all
  intro u
  rw [Real.norm_of_nonneg (by positivity)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  calc ‖g u - f u‖ ≤ ‖g u‖ + ‖f u‖ := norm_sub_le _ _
    _ ≤ C + C := add_le_add (hgb u) (hb u)
    _ = 2 * C := by ring

/-- The canonical simple integrals are Cauchy on every
vector: the scalar-measure identity plus dominated
convergence. This is the existence step of `∫ f dP`. -/
theorem genSimpleApprox_integral_cauchySeq {f : ℝ → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C) (x : H) :
    CauchySeq (fun k =>
      genSimpleFuncIntegral P
        (genSpectralSimpleApprox hf hC k) x) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hDCT := gen_tendsto_integral_norm_sq_sub P hf hC hb x
    (g := fun k u => genSpectralSimpleApprox hf hC k u)
    (fun k => (genSpectralSimpleApprox hf hC k).measurable)
    (fun k u => genSpectralSimpleApprox_norm_le hf hC k u)
    (fun u => genSpectralSimpleApprox_tendsto hf hC hb u)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hDCT)
    (ε ^ 2 / 4) (by positivity)
  refine ⟨N, fun n hn m hm => ?_⟩
  have hInt : ∀ k : ℕ, N ≤ k → (∫ u,
        ‖genSpectralSimpleApprox hf hC k u - f u‖ ^ 2
        ∂(P.scalarMeasure x)) < ε ^ 2 / 4 := by
    intro k hk
    have hdist := hN k hk
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg_of_ae
        (ae_of_all _ fun u => by positivity))] at hdist
  have hdiff_sq :
      ‖genSimpleFuncIntegral P
          (genSpectralSimpleApprox hf hC n) x
        - genSimpleFuncIntegral P
          (genSpectralSimpleApprox hf hC m) x‖ ^ 2
        < ε ^ 2 := by
    calc ‖genSimpleFuncIntegral P
            (genSpectralSimpleApprox hf hC n) x
          - genSimpleFuncIntegral P
            (genSpectralSimpleApprox hf hC m) x‖ ^ 2
        = ∫ u, ‖genSpectralSimpleApprox hf hC n u
            - genSpectralSimpleApprox hf hC m u‖ ^ 2
            ∂(P.scalarMeasure x) := by
          have h := genSimpleFuncIntegral_norm_sq_eq_integral_scalar
            P (genSpectralSimpleApprox hf hC n
              - genSpectralSimpleApprox hf hC m) x
          rw [genSimpleFuncIntegral_sub, sub_apply] at h
          simpa [MeasureTheory.SimpleFunc.coe_sub] using h
      _ ≤ ∫ u, (2 * ‖genSpectralSimpleApprox hf hC n u
              - f u‖ ^ 2
            + 2 * ‖genSpectralSimpleApprox hf hC m u
              - f u‖ ^ 2) ∂(P.scalarMeasure x) := by
          apply integral_mono_ae
          · exact gen_integrable_norm_sq_sub P
              (genSpectralSimpleApprox hf hC m).measurable
              (genSpectralSimpleApprox hf hC n).measurable
              (genSpectralSimpleApprox_norm_le hf hC m)
              (genSpectralSimpleApprox_norm_le hf hC n) x
          · exact ((gen_integrable_norm_sq_sub P hf
              (genSpectralSimpleApprox hf hC n).measurable
              hb (genSpectralSimpleApprox_norm_le hf hC n)
              x).const_mul 2).add
              ((gen_integrable_norm_sq_sub P hf
              (genSpectralSimpleApprox hf hC m).measurable
              hb (genSpectralSimpleApprox_norm_le hf hC m)
              x).const_mul 2)
          · apply ae_of_all
            intro u
            have htri :
                ‖genSpectralSimpleApprox hf hC n u
                  - genSpectralSimpleApprox hf hC m u‖
                ≤ ‖genSpectralSimpleApprox hf hC n u - f u‖
                  + ‖genSpectralSimpleApprox hf hC m u
                    - f u‖ := by
              have heq :
                  genSpectralSimpleApprox hf hC n u
                    - genSpectralSimpleApprox hf hC m u
                  = (genSpectralSimpleApprox hf hC n u - f u)
                    - (genSpectralSimpleApprox hf hC m u
                      - f u) := by abel
              rw [heq]
              exact norm_sub_le _ _
            have hsq := mul_self_le_mul_self (norm_nonneg _)
              htri
            nlinarith [hsq,
              sq_nonneg
                (‖genSpectralSimpleApprox hf hC n u - f u‖
                  - ‖genSpectralSimpleApprox hf hC m u
                    - f u‖)]
      _ = 2 * (∫ u,
            ‖genSpectralSimpleApprox hf hC n u - f u‖ ^ 2
            ∂(P.scalarMeasure x))
          + 2 * (∫ u,
            ‖genSpectralSimpleApprox hf hC m u - f u‖ ^ 2
            ∂(P.scalarMeasure x)) := by
          rw [integral_add
            ((gen_integrable_norm_sq_sub P hf
              (genSpectralSimpleApprox hf hC n).measurable
              hb (genSpectralSimpleApprox_norm_le hf hC n)
              x).const_mul 2)
            ((gen_integrable_norm_sq_sub P hf
              (genSpectralSimpleApprox hf hC m).measurable
              hb (genSpectralSimpleApprox_norm_le hf hC m)
              x).const_mul 2),
            integral_const_mul, integral_const_mul]
      _ < ε ^ 2 := by
          have hn' := hInt n hn
          have hm' := hInt m hm
          linarith
  rw [dist_eq_norm]
  have habs := abs_lt_of_sq_lt_sq hdiff_sq hε.le
  rwa [abs_of_nonneg (norm_nonneg _)] at habs

/-- The limit vector `(∫ f dP) x`, chosen from completeness
applied to the Cauchy sequence of canonical simple
integrals. -/
noncomputable def genBorelIntegralApply {f : ℝ → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C) (x : H) : H :=
  Classical.choose (cauchySeq_tendsto_of_complete
    (genSimpleApprox_integral_cauchySeq P hf hC hb x))

/-- The canonical simple integrals converge to
`(∫ f dP) x` for every `x`: strong convergence by
construction. -/
theorem genBorelIntegralApply_tendsto {f : ℝ → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C) (x : H) :
    Tendsto (fun k => genSimpleFuncIntegral P
        (genSpectralSimpleApprox hf hC k) x)
      atTop (𝓝 (genBorelIntegralApply P hf hC hb x)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete
    (genSimpleApprox_integral_cauchySeq P hf hC hb x))

/-- Bound on the limit vector: `‖(∫ f dP) x‖ ≤ C ‖x‖`. -/
theorem genBorelIntegralApply_norm_le {f : ℝ → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C) (x : H) :
    ‖genBorelIntegralApply P hf hC hb x‖ ≤ C * ‖x‖ := by
  apply le_of_tendsto_of_tendsto
    (((continuous_norm.tendsto _).comp
      (genBorelIntegralApply_tendsto P hf hC hb x)))
    tendsto_const_nhds
  apply Eventually.of_forall
  intro k
  exact genSimpleFuncIntegral_norm_apply_le P _
    hC (genSpectralSimpleApprox_norm_le hf hC k) x

/-- **The Borel spectral integral** `∫ f dP` of a bounded
Borel `f` against an abstract projection-valued measure
`P`: the strong limit of the canonical simple integrals,
packaged as a bounded operator. Independence of the bound
`C` and of the measurability proof is proved below
(`genBorelIntegral_independent`). -/
noncomputable def genBorelIntegral {f : ℝ → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := genBorelIntegralApply P hf hC hb
      map_add' := by
        intro x y
        apply tendsto_nhds_unique
          (genBorelIntegralApply_tendsto P hf hC hb (x + y))
        have h := (genBorelIntegralApply_tendsto P hf hC hb
          x).add (genBorelIntegralApply_tendsto P hf hC hb y)
        refine h.congr (fun k => ?_)
        simp [map_add]
      map_smul' := by
        intro a x
        apply tendsto_nhds_unique
          (genBorelIntegralApply_tendsto P hf hC hb (a • x))
        have h := (genBorelIntegralApply_tendsto P hf hC hb
          x).const_smul a
        refine h.congr (fun k => ?_)
        simp [map_smul] }
    C (genBorelIntegralApply_norm_le P hf hC hb)

theorem genBorelIntegral_apply {f : ℝ → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C) (x : H) :
    genBorelIntegral P hf hC hb x
      = genBorelIntegralApply P hf hC hb x := rfl

/-- **Strong convergence of the canonical simple
integrals**: `(∫ φₖ dP) x → (∫ f dP) x` for every `x`. -/
theorem genBorelIntegral_tendsto_simpleApprox {f : ℝ → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C) (x : H) :
    Tendsto (fun k => genSimpleFuncIntegral P
        (genSpectralSimpleApprox hf hC k) x)
      atTop (𝓝 (genBorelIntegral P hf hC hb x)) :=
  genBorelIntegralApply_tendsto P hf hC hb x

/-- `‖(∫ f dP) x‖ ≤ C ‖x‖`. -/
theorem genBorelIntegral_norm_apply_le {f : ℝ → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C) (x : H) :
    ‖genBorelIntegral P hf hC hb x‖ ≤ C * ‖x‖ :=
  genBorelIntegralApply_norm_le P hf hC hb x

/-- `‖∫ f dP‖ ≤ C` whenever `‖f‖ ≤ C`. -/
theorem genBorelIntegral_opNorm_le {f : ℝ → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C) :
    ‖genBorelIntegral P hf hC hb‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun x =>
    genBorelIntegral_norm_apply_le P hf hC hb x

/-- Dominated convergence against `μₓ`, shifted form:
`∫ u, ‖h u - gₖ u‖² ∂μₓ → ∫ u, ‖h u - f u‖² ∂μₓ`
for uniformly bounded Borel `gₖ → f` pointwise. -/
theorem gen_tendsto_integral_norm_sq_sub_const
    {f h : ℝ → ℂ} (_hf : Measurable f) (hh : Measurable h)
    {C D E : ℝ} (_hb : ∀ u : ℝ, ‖f u‖ ≤ C)
    (hhb : ∀ u : ℝ, ‖h u‖ ≤ E) (x : H)
    {g : ℕ → ℝ → ℂ} (hg : ∀ k, Measurable (g k))
    (hgb : ∀ k u, ‖g k u‖ ≤ D)
    (hglim : ∀ u : ℝ,
      Tendsto (fun k => g k u) atTop (𝓝 (f u))) :
    Tendsto (fun k => ∫ u, ‖h u - g k u‖ ^ 2
        ∂(P.scalarMeasure x)) atTop
      (𝓝 (∫ u, ‖h u - f u‖ ^ 2 ∂(P.scalarMeasure x))) := by
  have hbound : ∀ k u, ‖h u - g k u‖ ^ 2 ≤ (E + D) ^ 2 := by
    intro k u
    apply pow_le_pow_left₀ (norm_nonneg _)
    calc ‖h u - g k u‖ ≤ ‖h u‖ + ‖g k u‖ :=
          norm_sub_le _ _
      _ ≤ E + D := add_le_add (hhb u) (hgb k u)
  apply tendsto_integral_of_dominated_convergence
    (μ := P.scalarMeasure x)
    (F := fun k u => ‖h u - g k u‖ ^ 2)
    (f := fun u => ‖h u - f u‖ ^ 2)
    (fun _ => (E + D) ^ 2)
    (fun k => (((hh.sub (hg k)).norm.pow_const 2)
      |>.aestronglyMeasurable))
    (integrable_const _)
    (fun k => ae_of_all _ fun u => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hbound k u)
    (ae_of_all _ fun u => by
      have hlim := ((tendsto_const_nhds (x := h u)).sub
        (hglim u)).norm.pow 2
      simpa using hlim)

/-- **Difference identity, simple against Borel**:
`‖(∫ φ dP) x - (∫ f dP) x‖² = ∫ u, ‖φ u - f u‖² ∂μₓ`. -/
theorem genSimpleFuncIntegral_sub_borel_norm_sq
    {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C)
    (φ : MeasureTheory.SimpleFunc ℝ ℂ) {D : ℝ}
    (hφb : ∀ u : ℝ, ‖φ u‖ ≤ D) (x : H) :
    ‖genSimpleFuncIntegral P φ x
        - genBorelIntegral P hf hC hb x‖ ^ 2
      = ∫ u, ‖φ u - f u‖ ^ 2 ∂(P.scalarMeasure x) := by
  have hleft : Tendsto
      (fun k => ‖genSimpleFuncIntegral P φ x
        - genSimpleFuncIntegral P
          (genSpectralSimpleApprox hf hC k) x‖ ^ 2)
      atTop (𝓝 (‖genSimpleFuncIntegral P φ x
        - genBorelIntegral P hf hC hb x‖ ^ 2)) := by
    have h := ((tendsto_const_nhds
        (x := genSimpleFuncIntegral P φ x)).sub
      (genBorelIntegral_tendsto_simpleApprox P hf hC hb
        x)).norm.pow 2
    simpa using h
  have hright : Tendsto
      (fun k => ‖genSimpleFuncIntegral P φ x
        - genSimpleFuncIntegral P
          (genSpectralSimpleApprox hf hC k) x‖ ^ 2)
      atTop (𝓝 (∫ u, ‖φ u - f u‖ ^ 2
        ∂(P.scalarMeasure x))) := by
    have hDCT := gen_tendsto_integral_norm_sq_sub_const P
      hf φ.measurable hb hφb x
      (g := fun k u => genSpectralSimpleApprox hf hC k u)
      (fun k =>
        (genSpectralSimpleApprox hf hC k).measurable)
      (fun k u => genSpectralSimpleApprox_norm_le hf hC k u)
      (fun u => genSpectralSimpleApprox_tendsto hf hC hb u)
    refine hDCT.congr (fun k => ?_)
    have h := genSimpleFuncIntegral_norm_sq_eq_integral_scalar
      P (φ - genSpectralSimpleApprox hf hC k) x
    rw [genSimpleFuncIntegral_sub, sub_apply] at h
    simpa [MeasureTheory.SimpleFunc.coe_sub] using h.symm
  exact tendsto_nhds_unique hleft hright

/-- **Bounded pointwise convergence of simple functions is
strong convergence**: if `φₖ` are uniformly bounded and
`φₖ → f` pointwise, then `(∫ φₖ dP) x → (∫ f dP) x` for
every `x`. Hence any such sequence defines the same
integral; the strong limit is unique. -/
theorem genBorelIntegral_tendsto_simple {f : ℝ → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C)
    {φ : ℕ → MeasureTheory.SimpleFunc ℝ ℂ} {D : ℝ}
    (hφb : ∀ k u, ‖φ k u‖ ≤ D)
    (hφlim : ∀ u : ℝ,
      Tendsto (fun k => φ k u) atTop (𝓝 (f u)))
    (x : H) :
    Tendsto (fun k => genSimpleFuncIntegral P (φ k) x)
      atTop (𝓝 (genBorelIntegral P hf hC hb x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hsq : Tendsto
      (fun k => ‖genSimpleFuncIntegral P (φ k) x
        - genBorelIntegral P hf hC hb x‖ ^ 2)
      atTop (𝓝 0) := by
    have hDCT := gen_tendsto_integral_norm_sq_sub P hf hC hb
      x (g := fun k u => φ k u)
      (fun k => (φ k).measurable) hφb hφlim
    refine hDCT.congr (fun k => ?_)
    exact (genSimpleFuncIntegral_sub_borel_norm_sq P hf hC
      hb (φ k) (hφb k) x).symm
  have hnorm : Tendsto
      (fun k => ‖genSimpleFuncIntegral P (φ k) x
        - genBorelIntegral P hf hC hb x‖)
      atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa only [Function.comp_def, Real.sqrt_zero,
      Real.sqrt_sq_eq_abs, abs_norm] using h
  refine hnorm.congr (fun k => ?_)
  rw [dist_eq_norm]

/-- **Independence of the construction**: `∫ f dP` does not
depend on the chosen bound or measurability proof. -/
theorem genBorelIntegral_independent {f : ℝ → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C)
    (hf' : Measurable f) {C' : ℝ} (hC' : 0 ≤ C')
    (hb' : ∀ u : ℝ, ‖f u‖ ≤ C') :
    genBorelIntegral P hf hC hb
      = genBorelIntegral P hf' hC' hb' := by
  ext x
  apply tendsto_nhds_unique
    (genBorelIntegral_tendsto_simple P hf hC hb
      (φ := fun k => genSpectralSimpleApprox hf' hC' k)
      (fun k u => genSpectralSimpleApprox_norm_le hf' hC'
        k u)
      (fun u => genSpectralSimpleApprox_tendsto hf' hC' hb'
        u) x)
  exact genBorelIntegral_tendsto_simpleApprox P hf' hC' hb' x

/-- The Borel integral of a simple function is its simple
integral. -/
theorem genBorelIntegral_simpleFunc
    (φ : MeasureTheory.SimpleFunc ℝ ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hφ : ∀ u : ℝ, ‖φ u‖ ≤ C) :
    genBorelIntegral P φ.measurable hC hφ
      = genSimpleFuncIntegral P φ := by
  ext x
  apply tendsto_nhds_unique
    (genBorelIntegral_tendsto_simple P φ.measurable hC hφ
      (φ := fun _ => φ) (fun _ u => hφ u)
      (fun _ => tendsto_const_nhds) x)
  exact tendsto_const_nhds

/-- **Exact norm identity**:
`‖(∫ f dP) x‖² = ∫ u, ‖f u‖² ∂μₓ` for bounded Borel `f`. -/
theorem genBorelIntegral_norm_sq_eq_integral_scalar
    {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C) (x : H) :
    ‖genBorelIntegral P hf hC hb x‖ ^ 2
      = ∫ u, ‖f u‖ ^ 2 ∂(P.scalarMeasure x) := by
  have h := genSimpleFuncIntegral_sub_borel_norm_sq P hf hC
    hb (MeasureTheory.SimpleFunc.const ℝ 0) (D := C)
    (fun u => by
      simp only [MeasureTheory.SimpleFunc.const_apply,
        norm_zero]
      exact hC) x
  rw [genSimpleFuncIntegral_const] at h
  simpa [MeasureTheory.SimpleFunc.const] using h

/-- Weak form of the strong limit:
`⟪y, (∫ φₖ dP) x⟫ → ⟪y, (∫ f dP) x⟫` along the canonical
simple approximants. -/
theorem genBorelIntegral_tendsto_inner {f : ℝ → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C) (x y : H) :
    Tendsto (fun k => inner ℂ y
        (genSimpleFuncIntegral P
          (genSpectralSimpleApprox hf hC k) x))
      atTop (𝓝 (inner ℂ y
        (genBorelIntegral P hf hC hb x))) := by
  have h := ((innerSL ℂ y).continuous.tendsto _).comp
    (genBorelIntegral_tendsto_simpleApprox P hf hC hb x)
  simpa only [Function.comp_def, innerSL_apply_apply]
    using h

/-! ## The Borel calculus -/

/-- Additivity: `∫ (f + g) dP = ∫ f dP + ∫ g dP`. -/
theorem genBorelIntegral_add {f g : ℝ → ℂ}
    (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C) (hgb : ∀ u : ℝ, ‖g u‖ ≤ D) :
    genBorelIntegral P (hf.add hg) (add_nonneg hC hD)
        (fun u => (norm_add_le (f u) (g u)).trans
          (add_le_add (hb u) (hgb u)))
      = genBorelIntegral P hf hC hb
        + genBorelIntegral P hg hD hgb := by
  ext x
  apply tendsto_nhds_unique
    (genBorelIntegral_tendsto_simple P (hf.add hg)
      (add_nonneg hC hD)
      (fun u => (norm_add_le (f u) (g u)).trans
        (add_le_add (hb u) (hgb u)))
      (φ := fun k => genSpectralSimpleApprox hf hC k
        + genSpectralSimpleApprox hg hD k)
      (fun k u => by
        simp only [MeasureTheory.SimpleFunc.coe_add,
          Pi.add_apply]
        exact (norm_add_le _ _).trans (add_le_add
          (genSpectralSimpleApprox_norm_le hf hC k u)
          (genSpectralSimpleApprox_norm_le hg hD k u)))
      (fun u => by
        simp only [MeasureTheory.SimpleFunc.coe_add,
          Pi.add_apply]
        exact (genSpectralSimpleApprox_tendsto hf hC hb
          u).add
          (genSpectralSimpleApprox_tendsto hg hD hgb u))
      x)
  refine ((genBorelIntegral_tendsto_simpleApprox P hf hC hb
    x).add (genBorelIntegral_tendsto_simpleApprox P hg hD
    hgb x)).congr (fun k => ?_)
  rw [genSimpleFuncIntegral_add]
  simp [add_apply]

/-- Subtractivity: `∫ (f - g) dP = ∫ f dP - ∫ g dP`. -/
theorem genBorelIntegral_sub {f g : ℝ → ℂ}
    (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C) (hgb : ∀ u : ℝ, ‖g u‖ ≤ D) :
    genBorelIntegral P (hf.sub hg) (add_nonneg hC hD)
        (fun u => (norm_sub_le (f u) (g u)).trans
          (add_le_add (hb u) (hgb u)))
      = genBorelIntegral P hf hC hb
        - genBorelIntegral P hg hD hgb := by
  ext x
  apply tendsto_nhds_unique
    (genBorelIntegral_tendsto_simple P (hf.sub hg)
      (add_nonneg hC hD)
      (fun u => (norm_sub_le (f u) (g u)).trans
        (add_le_add (hb u) (hgb u)))
      (φ := fun k => genSpectralSimpleApprox hf hC k
        - genSpectralSimpleApprox hg hD k)
      (fun k u => by
        simp only [MeasureTheory.SimpleFunc.coe_sub,
          Pi.sub_apply]
        exact (norm_sub_le _ _).trans (add_le_add
          (genSpectralSimpleApprox_norm_le hf hC k u)
          (genSpectralSimpleApprox_norm_le hg hD k u)))
      (fun u => by
        simp only [MeasureTheory.SimpleFunc.coe_sub,
          Pi.sub_apply]
        exact (genSpectralSimpleApprox_tendsto hf hC hb
          u).sub
          (genSpectralSimpleApprox_tendsto hg hD hgb u))
      x)
  refine ((genBorelIntegral_tendsto_simpleApprox P hf hC hb
    x).sub (genBorelIntegral_tendsto_simpleApprox P hg hD
    hgb x)).congr (fun k => ?_)
  rw [genSimpleFuncIntegral_sub]
  simp [sub_apply]

/-- Scalar multiples: `∫ (a • f) dP = a • ∫ f dP`. -/
theorem genBorelIntegral_smul (a : ℂ) {f : ℝ → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C) :
    genBorelIntegral P (hf.const_smul a)
        (mul_nonneg (norm_nonneg a) hC)
        (fun u => by
          simp only [Pi.smul_apply, norm_smul]
          exact mul_le_mul_of_nonneg_left (hb u)
            (norm_nonneg a))
      = a • genBorelIntegral P hf hC hb := by
  ext x
  apply tendsto_nhds_unique
    (genBorelIntegral_tendsto_simple P (hf.const_smul a)
      (mul_nonneg (norm_nonneg a) hC)
      (fun u => by
        simp only [Pi.smul_apply, norm_smul]
        exact mul_le_mul_of_nonneg_left (hb u)
          (norm_nonneg a))
      (φ := fun k => a • genSpectralSimpleApprox hf hC k)
      (fun k u => by
        simp only [MeasureTheory.SimpleFunc.coe_smul,
          Pi.smul_apply, norm_smul]
        exact mul_le_mul_of_nonneg_left
          (genSpectralSimpleApprox_norm_le hf hC k u)
          (norm_nonneg a))
      (fun u => by
        simp only [MeasureTheory.SimpleFunc.coe_smul,
          Pi.smul_apply]
        exact (genSpectralSimpleApprox_tendsto hf hC hb
          u).const_smul a)
      x)
  refine ((genBorelIntegral_tendsto_simpleApprox P hf hC hb
    x).const_smul a).congr (fun k => ?_)
  rw [genSimpleFuncIntegral_smul]
  simp [smul_apply]

/-- Multiplicativity:
`∫ (f * g) dP = (∫ f dP) (∫ g dP)`. The product of the
simple integrals converges strongly because one factor is
uniformly bounded. -/
theorem genBorelIntegral_mul {f g : ℝ → ℂ}
    (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C) (hgb : ∀ u : ℝ, ‖g u‖ ≤ D) :
    genBorelIntegral P (hf.mul hg) (mul_nonneg hC hD)
        (fun u => by
          simp only [Pi.mul_apply, norm_mul]
          exact mul_le_mul (hb u) (hgb u) (norm_nonneg _)
            hC)
      = genBorelIntegral P hf hC hb
        * genBorelIntegral P hg hD hgb := by
  ext x
  apply tendsto_nhds_unique
    (genBorelIntegral_tendsto_simple P (hf.mul hg)
      (mul_nonneg hC hD)
      (fun u => by
        simp only [Pi.mul_apply, norm_mul]
        exact mul_le_mul (hb u) (hgb u) (norm_nonneg _) hC)
      (φ := fun k => genSpectralSimpleApprox hf hC k
        * genSpectralSimpleApprox hg hD k)
      (fun k u => by
        simp only [MeasureTheory.SimpleFunc.coe_mul,
          Pi.mul_apply, norm_mul]
        exact mul_le_mul
          (genSpectralSimpleApprox_norm_le hf hC k u)
          (genSpectralSimpleApprox_norm_le hg hD k u)
          (norm_nonneg _) hC)
      (fun u => by
        simp only [MeasureTheory.SimpleFunc.coe_mul,
          Pi.mul_apply]
        exact (genSpectralSimpleApprox_tendsto hf hC hb
          u).mul
          (genSpectralSimpleApprox_tendsto hg hD hgb u))
      x)
  -- Strong convergence of the product of simple integrals.
  have hprod : Tendsto
      (fun k => (genSimpleFuncIntegral P
          (genSpectralSimpleApprox hf hC k)
        * genSimpleFuncIntegral P
          (genSpectralSimpleApprox hg hD k)) x)
      atTop (𝓝 ((genBorelIntegral P hf hC hb
        * genBorelIntegral P hg hD hgb) x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hnormB : Tendsto
        (fun k => ‖genSimpleFuncIntegral P
            (genSpectralSimpleApprox hg hD k) x
          - genBorelIntegral P hg hD hgb x‖)
        atTop (𝓝 0) := by
      have h := ((genBorelIntegral_tendsto_simpleApprox P
        hg hD hgb x).sub
        (tendsto_const_nhds
          (x := genBorelIntegral P hg hD hgb x))).norm
      simpa using h
    have hnormA : Tendsto
        (fun k => ‖genSimpleFuncIntegral P
            (genSpectralSimpleApprox hf hC k)
            (genBorelIntegral P hg hD hgb x)
          - genBorelIntegral P hf hC hb
            (genBorelIntegral P hg hD hgb x)‖)
        atTop (𝓝 0) := by
      have h := ((genBorelIntegral_tendsto_simpleApprox P
        hf hC hb (genBorelIntegral P hg hD hgb x)).sub
        (tendsto_const_nhds
          (x := genBorelIntegral P hf hC hb
            (genBorelIntegral P hg hD hgb x)))).norm
      simpa using h
    have hbound : Tendsto
        (fun k => C * ‖genSimpleFuncIntegral P
            (genSpectralSimpleApprox hg hD k) x
          - genBorelIntegral P hg hD hgb x‖
          + ‖genSimpleFuncIntegral P
            (genSpectralSimpleApprox hf hC k)
            (genBorelIntegral P hg hD hgb x)
          - genBorelIntegral P hf hC hb
            (genBorelIntegral P hg hD hgb x)‖)
        atTop (𝓝 0) := by
      have h := (hnormB.const_mul C).add hnormA
      simpa using h
    refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_)
      hbound
    rw [dist_eq_norm]
    have heq :
        (genSimpleFuncIntegral P
            (genSpectralSimpleApprox hf hC k)
          * genSimpleFuncIntegral P
            (genSpectralSimpleApprox hg hD k)) x
          - (genBorelIntegral P hf hC hb
            * genBorelIntegral P hg hD hgb) x
        = genSimpleFuncIntegral P
            (genSpectralSimpleApprox hf hC k)
            (genSimpleFuncIntegral P
              (genSpectralSimpleApprox hg hD k) x
              - genBorelIntegral P hg hD hgb x)
          + (genSimpleFuncIntegral P
              (genSpectralSimpleApprox hf hC k)
              (genBorelIntegral P hg hD hgb x)
            - genBorelIntegral P hf hC hb
              (genBorelIntegral P hg hD hgb x)) := by
      simp only [mul_apply_eq_comp, map_sub]
      abel
    rw [heq]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact genSimpleFuncIntegral_norm_apply_le P _ hC
      (genSpectralSimpleApprox_norm_le hf hC k) _
  refine hprod.congr (fun k => ?_)
  rw [genSimpleFuncIntegral_mul]

/-- Adjoint: `∫ (conj ∘ f) dP = (∫ f dP)†`. -/
theorem genBorelIntegral_conj {f : ℝ → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C) :
    genBorelIntegral P
        (f := fun u => (starRingEnd ℂ) (f u))
        (Complex.continuous_conj.measurable.comp hf) hC
        (fun u => by
          simp only [RCLike.norm_conj]
          exact hb u)
      = star (genBorelIntegral P hf hC hb) := by
  ext x
  apply ext_inner_left ℂ
  intro y
  have hadj : ∀ (A : H →L[ℂ] H) (v w : H),
      inner ℂ v ((star A) w) = inner ℂ (A v) w := by
    intro A v w
    rw [ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hseq : Tendsto
      (fun k => inner ℂ y
        (genSimpleFuncIntegral P
          ((genSpectralSimpleApprox hf hC k).map
            (starRingEnd ℂ)) x))
      atTop (𝓝 (inner ℂ y (genBorelIntegral P
        (f := fun u => (starRingEnd ℂ) (f u))
        (Complex.continuous_conj.measurable.comp hf) hC
        (fun u => by
          simp only [RCLike.norm_conj]
          exact hb u) x))) := by
    have h := ((innerSL ℂ y).continuous.tendsto _).comp
      (genBorelIntegral_tendsto_simple P
        (Complex.continuous_conj.measurable.comp hf) hC
        (fun u => by
          simp only [Function.comp_apply, RCLike.norm_conj]
          exact hb u)
        (φ := fun k =>
          (genSpectralSimpleApprox hf hC k).map
            (starRingEnd ℂ))
        (fun k u => by
          simp only [MeasureTheory.SimpleFunc.map_apply,
            RCLike.norm_conj]
          exact genSpectralSimpleApprox_norm_le hf hC k u)
        (fun u => by
          simp only [MeasureTheory.SimpleFunc.map_apply]
          have hlim :=
            genSpectralSimpleApprox_tendsto hf hC hb u
          have hcont :=
            (Complex.continuous_conj.tendsto (f u)).comp hlim
          simpa only [Function.comp_def] using hcont)
        x)
    refine h.congr (fun k => ?_)
    simp only [Function.comp_def, innerSL_apply_apply]
  have hseq2 : Tendsto
      (fun k => inner ℂ y
        (genSimpleFuncIntegral P
          ((genSpectralSimpleApprox hf hC k).map
            (starRingEnd ℂ)) x))
      atTop (𝓝 (inner ℂ y
        ((star (genBorelIntegral P hf hC hb)) x))) := by
    have hlim : Tendsto
        (fun k => inner ℂ
          (genSimpleFuncIntegral P
            (genSpectralSimpleApprox hf hC k) y) x)
        atTop (𝓝 (inner ℂ
          (genBorelIntegral P hf hC hb y) x)) := by
      have hcont : Continuous (fun v : H => inner ℂ v x) :=
        continuous_id.inner continuous_const
      have h := (hcont.tendsto _).comp
        (genBorelIntegral_tendsto_simpleApprox P hf hC hb y)
      simpa only [Function.comp_def] using h
    rw [hadj]
    refine hlim.congr (fun k => ?_)
    rw [genSimpleFuncIntegral_conj, hadj]
  exact tendsto_nhds_unique hseq hseq2

/-- The integral depends only on the function, not on the
presentation of its bound. -/
theorem genBorelIntegral_congr {f g : ℝ → ℂ} (h : f = g)
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C)
    (hg : Measurable g) {D : ℝ} (hD : 0 ≤ D)
    (hgb : ∀ u : ℝ, ‖g u‖ ≤ D) :
    genBorelIntegral P hf hC hb
      = genBorelIntegral P hg hD hgb := by
  subst h
  exact genBorelIntegral_independent P hf hC hb hg hD hgb

/-- Constant function: `∫ const c dP = c • 1`. -/
theorem genBorelIntegral_const (c : ℂ) :
    genBorelIntegral P (f := fun _ => c) measurable_const
        (norm_nonneg c) (fun _ => le_rfl)
      = c • 1 := by
  ext x
  apply tendsto_nhds_unique
    (genBorelIntegral_tendsto_simple P measurable_const
      (norm_nonneg c) (fun _ => le_rfl) (D := ‖c‖)
      (φ := fun _ => MeasureTheory.SimpleFunc.const ℝ c)
      (fun _ u => by
        simp [MeasureTheory.SimpleFunc.const])
      (fun _ => tendsto_const_nhds) x)
  rw [genSimpleFuncIntegral_const]
  exact tendsto_const_nhds

/-- Indicator function: `∫ 1_S dP = P(S)` for Borel `S`. -/
theorem genBorelIntegral_indicator {S : Set ℝ}
    (hS : MeasurableSet S) :
    genBorelIntegral P (f := S.indicator (fun _ => 1))
        (measurable_const.indicator hS) zero_le_one
        (fun u => by
          by_cases hu : u ∈ S <;>
            simp [Set.indicator_of_mem,
              Set.indicator_of_notMem, hu])
      = P.proj S := by
  ext x
  apply tendsto_nhds_unique
    (genBorelIntegral_tendsto_simple P
      (measurable_const.indicator hS) zero_le_one
      (fun u => by
        by_cases hu : u ∈ S <;>
          simp [Set.indicator_of_mem,
            Set.indicator_of_notMem, hu])
      (D := 1)
      (φ := fun _ => MeasureTheory.SimpleFunc.piecewise
        S hS (MeasureTheory.SimpleFunc.const ℝ 1)
        (MeasureTheory.SimpleFunc.const ℝ 0))
      (fun _ u => by
        by_cases hu : u ∈ S <;>
          simp [MeasureTheory.SimpleFunc.piecewise_apply,
            hu, MeasureTheory.SimpleFunc.const])
      (fun u => by
        apply tendsto_const_nhds.congr
        intro _
        by_cases hu : u ∈ S <;>
          simp [MeasureTheory.SimpleFunc.piecewise_apply,
            hu, MeasureTheory.SimpleFunc.const,
            Set.indicator_of_mem, Set.indicator_of_notMem])
      x)
  rw [genSimpleFuncIntegral_indicator P hS]
  exact tendsto_const_nhds

/-- The simple integral commutes with every `P(S)`. -/
theorem genSimpleFuncIntegral_commute_proj
    (φ : MeasureTheory.SimpleFunc ℝ ℂ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    P.proj S * genSimpleFuncIntegral P φ
      = genSimpleFuncIntegral P φ * P.proj S := by
  unfold genSimpleFuncIntegral genSimpleIntegral
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z hz
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  rw [← P.proj_inter hS (φ.measurableSet_fiber z),
    ← P.proj_inter (φ.measurableSet_fiber z) hS,
    Set.inter_comm]

/-- **Commutation**: `∫ f dP` commutes with every `P(S)`. -/
theorem genBorelIntegral_commute_proj {f : ℝ → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C)
    {S : Set ℝ} (hS : MeasurableSet S) :
    P.proj S * genBorelIntegral P hf hC hb
      = genBorelIntegral P hf hC hb * P.proj S := by
  ext x
  have hleft : Tendsto
      (fun k => P.proj S
        (genSimpleFuncIntegral P
          (genSpectralSimpleApprox hf hC k) x))
      atTop (𝓝 (P.proj S
        (genBorelIntegral P hf hC hb x))) :=
    ((P.proj S).continuous.tendsto _).comp
      (genBorelIntegral_tendsto_simpleApprox P hf hC hb x)
  have hright : Tendsto
      (fun k => P.proj S
        (genSimpleFuncIntegral P
          (genSpectralSimpleApprox hf hC k) x))
      atTop (𝓝 (genBorelIntegral P hf hC hb
        (P.proj S x))) := by
    refine (genBorelIntegral_tendsto_simpleApprox P hf hC
      hb (P.proj S x)).congr (fun k => ?_)
    have h := congrFun (congrArg DFunLike.coe
      (genSimpleFuncIntegral_commute_proj P
        (genSpectralSimpleApprox hf hC k) hS)) x
    simpa [mul_apply_eq_comp] using h.symm
  have heq := tendsto_nhds_unique hleft hright
  simpa [mul_apply_eq_comp] using heq

/-- Real-valued `f` gives a self-adjoint integral. -/
theorem genBorelIntegral_isSelfAdjoint_of_real
    {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C)
    (hreal : ∀ u : ℝ, (starRingEnd ℂ) (f u) = f u) :
    IsSelfAdjoint (genBorelIntegral P hf hC hb) := by
  unfold IsSelfAdjoint
  rw [← genBorelIntegral_conj P hf hC hb]
  apply genBorelIntegral_congr P (funext hreal)

/-- Difference identity for two Borel functions:
`‖(∫ f dP) x - (∫ g dP) x‖² = ∫ u, ‖f u - g u‖² ∂μₓ`. -/
theorem genBorelIntegral_sub_norm_sq {f g : ℝ → ℂ}
    (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C) (hgb : ∀ u : ℝ, ‖g u‖ ≤ D)
    (x : H) :
    ‖genBorelIntegral P hf hC hb x
        - genBorelIntegral P hg hD hgb x‖ ^ 2
      = ∫ u, ‖f u - g u‖ ^ 2 ∂(P.scalarMeasure x) := by
  rw [← sub_apply, ← genBorelIntegral_sub P hf hg hC hD
    hb hgb,
    genBorelIntegral_norm_sq_eq_integral_scalar]
  simp only [Pi.sub_apply]

/-- **Bounded pointwise convergence of Borel functions is
strong convergence**: uniformly bounded Borel `gₖ → f`
pointwise gives `(∫ gₖ dP) x → (∫ f dP) x` for every `x`. -/
theorem genBorelIntegral_tendsto_of_pointwise_bounded
    {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C)
    {g : ℕ → ℝ → ℂ} (hg : ∀ k, Measurable (g k))
    {D : ℝ} (hD : 0 ≤ D) (hgb : ∀ k u, ‖g k u‖ ≤ D)
    (hglim : ∀ u : ℝ,
      Tendsto (fun k => g k u) atTop (𝓝 (f u)))
    (x : H) :
    Tendsto (fun k => genBorelIntegral P (hg k) hD
        (hgb k) x)
      atTop (𝓝 (genBorelIntegral P hf hC hb x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hsq : Tendsto
      (fun k => ‖genBorelIntegral P (hg k) hD (hgb k) x
        - genBorelIntegral P hf hC hb x‖ ^ 2)
      atTop (𝓝 0) := by
    have hDCT := gen_tendsto_integral_norm_sq_sub P hf hC
      hb x hg hgb hglim
    refine hDCT.congr (fun k => ?_)
    exact (genBorelIntegral_sub_norm_sq P (hg k) hf hD hC
      (hgb k) hb x).symm
  have hnorm : Tendsto
      (fun k => ‖genBorelIntegral P (hg k) hD (hgb k) x
        - genBorelIntegral P hf hC hb x‖)
      atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa only [Function.comp_def, Real.sqrt_zero,
      Real.sqrt_sq_eq_abs, abs_norm] using h
  refine hnorm.congr (fun k => ?_)
  rw [dist_eq_norm]

/-- **Uniform convergence gives norm convergence**:
sup-norm error `εₖ → 0` gives
`∫ gₖ dP → ∫ f dP` in operator norm, with
`‖∫ gₖ dP - ∫ f dP‖ ≤ εₖ` at every stage. -/
theorem genBorelIntegral_tendsto_norm_of_uniform
    {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C)
    {g : ℕ → ℝ → ℂ} (hg : ∀ k, Measurable (g k))
    {D : ℝ} (hD : 0 ≤ D) (hgb : ∀ k u, ‖g k u‖ ≤ D)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hεb : ∀ k u, ‖g k u - f u‖ ≤ ε k) :
    Tendsto (fun k => genBorelIntegral P (hg k) hD (hgb k))
      atTop (𝓝 (genBorelIntegral P hf hC hb))
    ∧ ∀ k, ‖genBorelIntegral P (hg k) hD (hgb k)
        - genBorelIntegral P hf hC hb‖ ≤ ε k := by
  have hdiff : ∀ k,
      ‖genBorelIntegral P (hg k) hD (hgb k)
        - genBorelIntegral P hf hC hb‖ ≤ ε k := by
    intro k
    have hεk : 0 ≤ ε k :=
      (norm_nonneg _).trans (hεb k 0)
    have heq : genBorelIntegral P (hg k) hD (hgb k)
          - genBorelIntegral P hf hC hb
        = genBorelIntegral P ((hg k).sub hf) hεk
          (hεb k) := by
      rw [← genBorelIntegral_sub P (hg k) hf hD hC
        (hgb k) hb]
      exact genBorelIntegral_independent P _ _ _ _ _ _
    rw [heq]
    exact genBorelIntegral_opNorm_le P _ hεk _
  refine ⟨?_, hdiff⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_)
    hε
  rw [dist_eq_norm]
  exact hdiff k

/-- Uniform convergence of simple functions gives
operator-norm convergence of their integrals. -/
theorem genSimpleFuncIntegral_tendsto_norm_of_uniform
    {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C)
    {φ : ℕ → MeasureTheory.SimpleFunc ℝ ℂ} {D : ℝ}
    (hD : 0 ≤ D) (hφb : ∀ k u, ‖φ k u‖ ≤ D)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hεb : ∀ k u, ‖φ k u - f u‖ ≤ ε k) :
    Tendsto (fun k => genSimpleFuncIntegral P (φ k))
      atTop (𝓝 (genBorelIntegral P hf hC hb)) := by
  have h := (genBorelIntegral_tendsto_norm_of_uniform P
    hf hC hb (fun k => (φ k).measurable) hD hφb hε
    hεb).1
  refine h.congr (fun k => ?_)
  rw [genBorelIntegral_simpleFunc P (φ k) hD (hφb k)]

/-! ## The diagonal seat is an instance; the norm kill -/

/-- The diagonal projections form an abstract
projection-valued measure: the earlier diagonal bricks
supply exactly the axioms. -/
noncomputable def diagGenPVM (a : ℕ → ℝ) :
    GenPVM DiagStoneH where
  proj := diagPVM a
  proj_empty := diagPVM_empty a
  proj_univ := diagPVM_univ a
  proj_inter := fun _hS _hT => diagPVM_inter_mul a _ _
  proj_selfAdjoint := fun _ => diagPVM_isSelfAdjoint a _
  proj_hasSum := fun _ hdisj x =>
    diagPVM_hasSum_of_pairwise_disjoint a hdisj x

/-- At the diagonal instance the abstract integral is the
earlier diagonal Borel calculus:
`∫ f d(diagPVM a) = diagBorel a f = f(A)`. -/
theorem genBorelIntegral_diag_eq_diagBorel (a : ℕ → ℝ)
    {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C) :
    genBorelIntegral (diagGenPVM a) hf hC hb
      = diagBorel a f hf hb := by
  apply ContinuousLinearMap.ext
  intro x
  apply tendsto_nhds_unique
    (genBorelIntegral_tendsto_simpleApprox (diagGenPVM a)
      hf hC hb x)
  exact diagSpectralIntegralApprox_tendsto a hf hC hb x

/-- **Kill: the Borel integral is a strong limit, not a
norm limit, in general.** The abstract axioms do not buy
operator-norm convergence from bounded pointwise
convergence. At the diagonal instance `a n = n`, the simple
indicators `1_{(-∞, k]}` are bounded by `1` and converge
pointwise to the constant `1`; their integrals converge
strongly to `∫ 1 dP = 1`, yet the operator-norm residual is
exactly `1` for every `k`, so there is no norm convergence. -/
theorem genBorelIntegral_norm_convergence_kill :
    (∀ x : DiagStoneH, Tendsto
      (fun k : ℕ => genSimpleFuncIntegral
        (diagGenPVM (fun n : ℕ => (n : ℝ)))
        (MeasureTheory.SimpleFunc.piecewise
          (Set.Iic (k : ℝ)) measurableSet_Iic
          (MeasureTheory.SimpleFunc.const ℝ 1)
          (MeasureTheory.SimpleFunc.const ℝ 0)) x)
      atTop (𝓝 x))
    ∧ (∀ k : ℕ, ‖(1 : DiagStoneH →L[ℂ] DiagStoneH)
        - genSimpleFuncIntegral
          (diagGenPVM (fun n : ℕ => (n : ℝ)))
          (MeasureTheory.SimpleFunc.piecewise
            (Set.Iic (k : ℝ)) measurableSet_Iic
            (MeasureTheory.SimpleFunc.const ℝ 1)
            (MeasureTheory.SimpleFunc.const ℝ 0))‖ = 1)
    ∧ ¬ Tendsto
        (fun k : ℕ => genSimpleFuncIntegral
          (diagGenPVM (fun n : ℕ => (n : ℝ)))
          (MeasureTheory.SimpleFunc.piecewise
            (Set.Iic (k : ℝ)) measurableSet_Iic
            (MeasureTheory.SimpleFunc.const ℝ 1)
            (MeasureTheory.SimpleFunc.const ℝ 0)))
        atTop (𝓝 1) := by
  have hInt : ∀ k : ℕ, genSimpleFuncIntegral
        (diagGenPVM (fun n : ℕ => (n : ℝ)))
        (MeasureTheory.SimpleFunc.piecewise
          (Set.Iic (k : ℝ)) measurableSet_Iic
          (MeasureTheory.SimpleFunc.const ℝ 1)
          (MeasureTheory.SimpleFunc.const ℝ 0))
      = diagPVM (fun n : ℕ => (n : ℝ)) (Set.Iic (k : ℝ)) :=
    fun k => genSimpleFuncIntegral_indicator _
      measurableSet_Iic
  have hres : ∀ k : ℕ,
      ‖(1 : DiagStoneH →L[ℂ] DiagStoneH)
        - genSimpleFuncIntegral
          (diagGenPVM (fun n : ℕ => (n : ℝ)))
          (MeasureTheory.SimpleFunc.piecewise
            (Set.Iic (k : ℝ)) measurableSet_Iic
            (MeasureTheory.SimpleFunc.const ℝ 1)
            (MeasureTheory.SimpleFunc.const ℝ 0))‖ = 1 := by
    intro k
    rw [hInt k, ← diagPVM_compl]
    apply diagPVM_opNorm_eq_one_of_mem
    refine ⟨k + 1, ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_Iic, not_le]
    exact_mod_cast Nat.lt_succ_self k
  refine ⟨fun x => ?_, hres, ?_⟩
  · have h := genBorelIntegral_tendsto_simple
      (diagGenPVM (fun n : ℕ => (n : ℝ)))
      (f := fun _ => (1 : ℂ)) measurable_const zero_le_one
      (fun _ => by simp) (D := 1)
      (φ := fun k => MeasureTheory.SimpleFunc.piecewise
        (Set.Iic (k : ℝ)) measurableSet_Iic
        (MeasureTheory.SimpleFunc.const ℝ 1)
        (MeasureTheory.SimpleFunc.const ℝ 0))
      (fun k u => by
        by_cases hu : u ∈ Set.Iic (k : ℝ) <;>
          simp [MeasureTheory.SimpleFunc.piecewise_apply,
            hu, MeasureTheory.SimpleFunc.const])
      (fun u => by
        obtain ⟨N, hN⟩ := exists_nat_gt u
        refine tendsto_atTop_of_eventually_const
          (i₀ := N) fun k hk => ?_
        have hu : u ∈ Set.Iic (k : ℝ) := by
          simp only [Set.mem_Iic]
          exact hN.le.trans (by exact_mod_cast hk)
        simp [MeasureTheory.SimpleFunc.piecewise_apply, hu,
          MeasureTheory.SimpleFunc.const])
      x
    have hlim_eq : genBorelIntegral
          (diagGenPVM (fun n : ℕ => (n : ℝ)))
          (f := fun _ => (1 : ℂ)) measurable_const
          zero_le_one (fun _ => by simp) x = x := by
      have h1 : genBorelIntegral
            (diagGenPVM (fun n : ℕ => (n : ℝ)))
            (f := fun _ => (1 : ℂ)) measurable_const
            zero_le_one (fun _ => by simp)
          = genBorelIntegral
            (diagGenPVM (fun n : ℕ => (n : ℝ)))
            (f := fun _ => (1 : ℂ)) measurable_const
            (norm_nonneg (1 : ℂ)) (fun _ => le_rfl) :=
        genBorelIntegral_independent _ _ _ _ _ _ _
      rw [h1, genBorelIntegral_const]
      simp
    rwa [hlim_eq] at h
  · intro htend
    have hdiff : Tendsto
        (fun k : ℕ => (1 : DiagStoneH →L[ℂ] DiagStoneH)
          - genSimpleFuncIntegral
            (diagGenPVM (fun n : ℕ => (n : ℝ)))
            (MeasureTheory.SimpleFunc.piecewise
              (Set.Iic (k : ℝ)) measurableSet_Iic
              (MeasureTheory.SimpleFunc.const ℝ 1)
              (MeasureTheory.SimpleFunc.const ℝ 0)))
        atTop (𝓝 0) := by
      have h := (tendsto_const_nhds
        (x := (1 : DiagStoneH →L[ℂ] DiagStoneH))).sub htend
      simpa using h
    have hnorm0 : Tendsto
        (fun k : ℕ => ‖(1 : DiagStoneH →L[ℂ] DiagStoneH)
          - genSimpleFuncIntegral
            (diagGenPVM (fun n : ℕ => (n : ℝ)))
            (MeasureTheory.SimpleFunc.piecewise
              (Set.Iic (k : ℝ)) measurableSet_Iic
              (MeasureTheory.SimpleFunc.const ℝ 1)
              (MeasureTheory.SimpleFunc.const ℝ 0))‖)
        atTop (𝓝 0) := by
      have h := (continuous_norm.tendsto 0).comp hdiff
      simpa only [Function.comp_def, norm_zero] using h
    simp only [hres] at hnorm0
    have h01 : (0 : ℝ) = 1 :=
      tendsto_nhds_unique hnorm0 tendsto_const_nhds
    norm_num at h01

/-! ## The pin -/

/-- The general spectral integral seat pin, assembled: from
the abstract PVM axioms alone, every bounded Borel `f`
admits canonical simple approximants, uniformly bounded and
pointwise convergent, whose integrals are norm-bounded by
`C` and converge **strongly** to `∫ f dP` with
`‖∫ f dP‖ ≤ C`; every uniformly bounded pointwise-convergent
simple sequence has the same strong limit; the exact
scalar-measure identity holds; and the kill: bounded
pointwise convergence does not in general give
operator-norm convergence.
NO CLAIM, dials 1/4: `P` is data here, no spectral theorem
producing `P` from a general self-adjoint operator is
claimed. -/
theorem generalSpectralIntegral_seat_pin (P : GenPVM H)
    {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C) :
    (∀ k u, ‖genSpectralSimpleApprox hf hC k u‖ ≤ C)
    ∧ (∀ u : ℝ, Tendsto
        (fun k => genSpectralSimpleApprox hf hC k u)
        atTop (𝓝 (f u)))
    ∧ (∀ k, ‖genSimpleFuncIntegral P
        (genSpectralSimpleApprox hf hC k)‖ ≤ C)
    ∧ (∀ x : H, Tendsto
        (fun k => genSimpleFuncIntegral P
          (genSpectralSimpleApprox hf hC k) x)
        atTop (𝓝 (genBorelIntegral P hf hC hb x)))
    ∧ ‖genBorelIntegral P hf hC hb‖ ≤ C
    ∧ (∀ (φ : ℕ → MeasureTheory.SimpleFunc ℝ ℂ) (D : ℝ),
        (∀ k u, ‖φ k u‖ ≤ D) →
        (∀ u : ℝ, Tendsto (fun k => φ k u) atTop
          (𝓝 (f u))) →
        ∀ x : H, Tendsto
          (fun k => genSimpleFuncIntegral P (φ k) x)
          atTop (𝓝 (genBorelIntegral P hf hC hb x)))
    ∧ (∀ x : H,
        ‖genBorelIntegral P hf hC hb x‖ ^ 2
          = ∫ u, ‖f u‖ ^ 2 ∂(P.scalarMeasure x))
    ∧ ¬ Tendsto
        (fun k : ℕ => genSimpleFuncIntegral
          (diagGenPVM (fun n : ℕ => (n : ℝ)))
          (MeasureTheory.SimpleFunc.piecewise
            (Set.Iic (k : ℝ)) measurableSet_Iic
            (MeasureTheory.SimpleFunc.const ℝ 1)
            (MeasureTheory.SimpleFunc.const ℝ 0)))
        atTop (𝓝 1) :=
  ⟨fun k u => genSpectralSimpleApprox_norm_le hf hC k u,
    fun u => genSpectralSimpleApprox_tendsto hf hC hb u,
    fun k => genSimpleFuncIntegral_opNorm_le P _ hC
      (genSpectralSimpleApprox_norm_le hf hC k),
    fun x => genBorelIntegral_tendsto_simpleApprox P hf hC
      hb x,
    genBorelIntegral_opNorm_le P hf hC hb,
    fun _φ _D hφb hφlim x =>
      genBorelIntegral_tendsto_simple P hf hC hb hφb hφlim
        x,
    fun x => genBorelIntegral_norm_sq_eq_integral_scalar
      P hf hC hb x,
    genBorelIntegral_norm_convergence_kill.2.2⟩

end ThetLogos
