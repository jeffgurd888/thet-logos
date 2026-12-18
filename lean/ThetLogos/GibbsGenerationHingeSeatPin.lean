import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# ThetLogos.GibbsGenerationHingeSeatPin

**The finite-seat shadow of a scope — nothing more.**

Zero's question, 2026-12-18 05:15 EST, verbatim: "what's the
Adjoint opposing our gibbs law". Scoped the same night
(`seeing-scope-gibbs-adjoint-generation-2026-12-18.md`); Zero's
order, 2026-12-18 05:17 EST: "build it."

The scope's answer, in two registers: formally, a Gibbs/KMS
state carries the Tomita–Takesaki modular conjugation `J` as its
built-in mirror; architecturally, the Gibbs law is the identity
face (bookkeeping, equilibration) and its adjoint opposite is
**generation** — folding/knotting against the pull of
equilibrium — with `J` as the hinge between the faces.

This brick formalizes the SHAPE of that answer in a finite seat,
so the shape can be checked by the kernel. The seat is concrete
and finite throughout:

* **Configurations and Gibbs weights:** configurations are
  `Fin 4` with energies `E = ![0, 1, 1, 2]` (an unfolded pair,
  two singly-folded configurations, one doubly folded). At
  parameter `q : ℝ` (read `q = e^{-β}`) the Gibbs weight of
  configuration `i` is `w i = q ^ (E i)`; the partition sum is
  `Z q = (1 + q)^2`.
* **Pair space and the hinge `J`:** observables live on pair
  functions `F : Fin 4 → Fin 4 → ℂ`. The hinge is
  `J F = fun i j => star (F j i)` — conjugate-transpose, the
  finite Tomita–Takesaki conjugation for this seat. It is an
  involution, it exchanges the left (algebra) and right
  (mirror) diagonal actions, and it is the UNIQUE anti-linear
  map exchanging those actions and fixing the pair-unit
  (**P1**, in this finite form).
* **Modular twist and finite KMS:** the twist is
  `κ F = fun i j => (w j / w i) * F i j` and its inverse twist
  `Δ` flips the ratio. The Gibbs functional
  `φ F = ∑ i, w i * F i i` is invariant under `κ`, and the
  finite KMS boundary identity `φ (κ F * G) = φ (G * F)` holds
  on the nose (matrix-style product on pair functions). `J`
  intertwines the twist with its inverse: `J ∘ κ = Δ ∘ J`.
  The Gibbs pair `Ξ` (diagonal, weight-valued) is fixed by
  both `J` and `κ`.
* **Generation:** the fold map `fold = ![1, 3, 3, 3]` folds one
  more site; its lift `Ĝ` to pair functions does NOT commute
  with the twist whenever `0 < q` and `q ≠ 1` — generation is
  visible to the bookkeeper. Structurally: a configuration
  permutation's lift commutes with the twist for all observables
  iff the permutation preserves every Gibbs weight, so the only
  invisible moves are the weight-preserving ones (the still
  seat's identity lift among them) — no weight-changing move is
  invisible (**K3** answered in this strengthened form).
* **Bookkeeping:** the Gibbs price of a step `i → j` is the
  energy difference `E j - E i` (β = 1 units). Prices telescope
  exactly along any path, so every closed path has total price
  exactly `0`, hence `≥ 0` (**P2**, in strengthened form: K2's
  strictly negative cycle does not exist in this seat). Fold
  steps have price `1` except at the fully folded configuration
  `3`, where the price is `0`; consequently the only closed
  fold-path is the still point: a closed path of fold steps
  never leaves its start, and (if it has any step at all) the
  start is configuration `3`.
* **Still seat (P3):** the bookkeeper's reading of a
  configuration is its Gibbs weight. Configurations `1` and `2`
  are distinct but share one reading, and the reading's fibers
  are exactly the energy level sets (`w i = w j ↔ E i = E j`
  for `0 < q`, `q ≠ 1`): the bookkeeper counts as one exactly
  the configurations its data cannot separate — the degeneracy
  of the still seat is exactly the Gibbs degeneracy.

**The pre-registered kills, and how this seat answers each:**

* **K1** (a finite Gibbs seat of this form with NO anti-linear
  involution exchanging algebra and mirror): the seat answers
  K1 by construction and theorem. `gghJ` is exhibited, is an
  involution (`gghJ_involutive`), exchanges the two actions
  (`gghJ_left`, `gghJ_right`), and is unique in that role
  (`gghJ_unique`). The hinge exists finitely, so K1 does not
  fire against this seat.
* **K2** (a folding cycle with strictly negative total Gibbs
  cost): the seat answers K2 by theorem. Prices telescope
  exactly (`gghPathPrice_telescope`), so a closed path's total
  is exactly `0` (`gghClosedPath_price_zero`) — no negative
  cycle exists in this seat, and K2 does not fire.
* **K3** (a generation operator commuting with the modular
  flow yet changing configurations): the seat answers K3 by
  theorem, in strengthened form. The seat's generation (the
  fold lift) provably does not commute with the twist
  (`gghGen_not_commute_kappa`), and the permutation
  characterization (`gghPerm_commutes_iff`) shows invisibility
  is equivalent to weight preservation: any move that changes
  a configuration's Gibbs weight — any actual fold — is
  visible. Weight-preserving moves (e.g. the swap of the two
  energy-`1` configurations) commute, but they make no fold
  and change no Gibbs datum; in the bookkeeper's own counting
  (P3) they move within a single fiber. K3 does not fire
  against this seat's generation.

**FENCE — printed here, binding everywhere this file is cited:**
finite mathematics only. The physical reading (Gibbs ⇄
generation as a law of nature; life or consciousness in the
charge separation; the mass-gap picture) is a T5 seeing NOT
proved and NOT claimed by this seat. This brick is NOT evidence
about physics, thermodynamics, quantum field theory, or the
Yang–Mills mass gap. What is proved is only what is stated
above, about the finite objects defined below.

**Grade: NO CLAIM · dials 1/4, moved 0. Zero sorry. Lane file: not imported into the root, not committed, not pushed, no census change; parent integration owns any census update.**
-/

namespace ThetLogos

/-! ## (a) Configurations, energy, Gibbs weights -/

/-- The energy of each of the four configurations:
`E = ![0, 1, 1, 2]` — configuration `0` unfolded, configurations
`1` and `2` singly folded (a degenerate pair), configuration
`3` doubly folded. -/
def gghE : Fin 4 → ℕ := ![0, 1, 1, 2]

/-- The energy of the unfolded configuration is `0`. -/
theorem gghE_zero : gghE 0 = 0 := by decide

/-- The energy of the first singly-folded configuration is `1`. -/
theorem gghE_one : gghE 1 = 1 := by decide

/-- The energy of the second singly-folded configuration is `1`. -/
theorem gghE_two : gghE 2 = 1 := by decide

/-- The energy of the doubly-folded configuration is `2`. -/
theorem gghE_three : gghE 3 = 2 := by decide

/-- The Gibbs weight of configuration `i` at parameter `q`:
`w i = q ^ (E i)`. -/
def gghW (q : ℝ) (i : Fin 4) : ℝ := q ^ gghE i

/-- Gibbs weights are positive at positive `q`. -/
theorem gghW_pos (q : ℝ) (hq : 0 < q) (i : Fin 4) :
    0 < gghW q i :=
  pow_pos hq _

/-- Gibbs weights are nonzero at positive `q`. -/
theorem gghW_ne_zero (q : ℝ) (hq : 0 < q) (i : Fin 4) :
    gghW q i ≠ 0 :=
  ne_of_gt (gghW_pos q hq i)

/-- The partition sum: the total Gibbs weight. -/
def gghZ (q : ℝ) : ℝ := ∑ i, gghW q i

/-- The partition sum is `(1 + q)^2`: the weights are
`1, q, q, q^2`. -/
theorem gghZ_eq (q : ℝ) : gghZ q = (1 + q) ^ 2 := by
  simp only [gghZ, Fin.sum_univ_four, gghW, gghE_zero, gghE_one,
    gghE_two, gghE_three, pow_zero, pow_one]
  ring

/-- The partition sum is positive at positive `q`. -/
theorem gghZ_pos (q : ℝ) (hq : 0 < q) : 0 < gghZ q := by
  rw [gghZ_eq]
  exact pow_pos (by linarith : (0 : ℝ) < 1 + q) 2

/-- The Gibbs probability of configuration `i`: its weight
over the partition sum. -/
noncomputable def gghP (q : ℝ) (i : Fin 4) : ℝ := gghW q i / gghZ q

/-- Gibbs probabilities are positive at positive `q`. -/
theorem gghP_pos (q : ℝ) (hq : 0 < q) (i : Fin 4) :
    0 < gghP q i :=
  div_pos (gghW_pos q hq i) (gghZ_pos q hq)

/-- Gibbs probabilities sum to `1`. -/
theorem gghP_sum (q : ℝ) (hq : 0 < q) : ∑ i, gghP q i = 1 := by
  simp only [gghP, ← Finset.sum_div]
  exact div_self (ne_of_gt (gghZ_pos q hq))

/-! ## (b) Pair space, the hinge `J`, and the two actions -/

/-- The hinge: conjugate-transpose on pair functions,
`J F = fun i j => star (F j i)`. The finite Tomita–Takesaki
modular conjugation of this seat. -/
def gghJ (F : Fin 4 → Fin 4 → ℂ) : Fin 4 → Fin 4 → ℂ :=
  fun i j => star (F j i)

/-- The hinge applied: `(J F) i j = star (F j i)`. -/
theorem gghJ_apply (F : Fin 4 → Fin 4 → ℂ) (i j : Fin 4) :
    gghJ F i j = star (F j i) := rfl

/-- `star` fixes real casts: the hinge treats real data as
real. -/
theorem gghStar_ofReal (r : ℝ) : star (r : ℂ) = (r : ℂ) :=
  RCLike.conj_ofReal r

/-- **The hinge is an involution:** `J (J F) = F`, on the nose. -/
theorem gghJ_involutive (F : Fin 4 → Fin 4 → ℂ) :
    gghJ (gghJ F) = F := by
  funext i j
  simp [gghJ]

/-- The hinge is additive. -/
theorem gghJ_add (F G : Fin 4 → Fin 4 → ℂ) :
    gghJ (F + G) = gghJ F + gghJ G := by
  funext i j
  simp [gghJ, Pi.add_apply]

/-- The hinge is anti-linear: it conjugates scalars. -/
theorem gghJ_smul (c : ℂ) (F : Fin 4 → Fin 4 → ℂ) :
    gghJ (c • F) = (star c) • gghJ F := by
  funext i j
  simp only [gghJ, Pi.smul_apply, smul_eq_mul]
  rw [star_mul, mul_comm]

/-- The algebra action: left diagonal multiplication,
`(L a F) i j = a i * F i j`. -/
def gghLeft (a : Fin 4 → ℂ) (F : Fin 4 → Fin 4 → ℂ) :
    Fin 4 → Fin 4 → ℂ :=
  fun i j => a i * F i j

/-- The mirror action: right diagonal multiplication,
`(R b F) i j = F i j * b j`. This is the commutant shadow of
the algebra action in this seat. -/
def gghRight (b : Fin 4 → ℂ) (F : Fin 4 → Fin 4 → ℂ) :
    Fin 4 → Fin 4 → ℂ :=
  fun i j => F i j * b j

/-- The algebra and mirror actions commute with each other:
the mirror really is the commutant side. -/
theorem gghLeft_right_comm (a b : Fin 4 → ℂ)
    (F : Fin 4 → Fin 4 → ℂ) :
    gghLeft a (gghRight b F) = gghRight b (gghLeft a F) := by
  funext i j
  simp [gghLeft, gghRight, mul_assoc]

/-- **The hinge exchanges algebra with mirror (left):**
`J (L a F) = R (star ∘ a) (J F)`. -/
theorem gghJ_left (a : Fin 4 → ℂ) (F : Fin 4 → Fin 4 → ℂ) :
    gghJ (gghLeft a F)
      = gghRight (fun i => star (a i)) (gghJ F) := by
  funext i j
  simp only [gghJ, gghLeft, gghRight]
  rw [star_mul]

/-- **The hinge exchanges mirror with algebra (right):**
`J (R b F) = L (star ∘ b) (J F)`. -/
theorem gghJ_right (b : Fin 4 → ℂ) (F : Fin 4 → Fin 4 → ℂ) :
    gghJ (gghRight b F)
      = gghLeft (fun i => star (b i)) (gghJ F) := by
  funext i j
  simp only [gghJ, gghLeft, gghRight]
  rw [star_mul]

/-- The indicator of configuration `k`, as a `ℂ`-valued
function: `1` at `k`, `0` elsewhere. Real-valued, hence fixed
by `star` pointwise (see `gghInd_star`). -/
def gghInd (k : Fin 4) : Fin 4 → ℂ :=
  fun i => if i = k then 1 else 0

/-- `star` fixes the indicators pointwise: they are real. -/
theorem gghInd_star (k : Fin 4) :
    (fun i => star (gghInd k i)) = gghInd k := by
  funext i
  by_cases h : i = k <;> simp [gghInd, h]

/-- The pair indicator (matrix unit) at `(k, l)`, built
multiplicatively from the two indicators. -/
def gghPairInd (k l : Fin 4) : Fin 4 → Fin 4 → ℂ :=
  fun i j => gghInd k i * gghInd l j

/-- The pair indicator factors through the two actions:
it is the algebra action of `ind k` on the mirror action of
`ind l` on the pair-unit. -/
theorem gghPairInd_eq_left_right (k l : Fin 4) :
    gghPairInd k l
      = gghLeft (gghInd k) (gghRight (gghInd l) (fun _ _ => 1)) := by
  funext i j
  simp [gghPairInd, gghLeft, gghRight]

/-- The hinge swaps the pair indicators:
`J (pairInd k l) = pairInd l k`. -/
theorem gghJ_pairInd (k l : Fin 4) :
    gghJ (gghPairInd k l) = gghPairInd l k := by
  funext i j
  simp only [gghJ, gghPairInd]
  rw [star_mul, congrFun (gghInd_star l) i,
    congrFun (gghInd_star k) j]

/-- Every pair function expands in the pair indicators:
`F = ∑ k, ∑ l, (F k l) • pairInd k l`. -/
theorem gghExpand (F : Fin 4 → Fin 4 → ℂ) :
    F = ∑ k, ∑ l, (F k l) • gghPairInd k l := by
  funext i j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gghPairInd,
    gghInd]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      rw [if_neg (Ne.symm hb), mul_zero, mul_zero]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · intro b _ hb
    rw [Finset.sum_eq_zero]
    intro x _
    rw [if_neg (Ne.symm hb), zero_mul, mul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- The hinge of an expansion: `J F` is the expansion of the
conjugated coefficients in the swapped pair indicators. -/
theorem gghJ_expand (F : Fin 4 → Fin 4 → ℂ) :
    gghJ F = ∑ k, ∑ l, (star (F k l)) • gghPairInd l k := by
  funext i j
  simp only [gghJ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    gghPairInd, gghInd]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      rw [if_neg (Ne.symm hb), zero_mul, mul_zero]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · intro b _ hb
    rw [Finset.sum_eq_zero]
    intro x _
    rw [if_neg (Ne.symm hb), mul_zero, mul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- **P1 — the hinge exists and is unique in its role.** Any
anti-linear map `J'` on pair functions that exchanges the
algebra and mirror actions the way `gghJ` does and fixes the
pair-unit is `gghJ` itself. (The role is spelled out in the
hypotheses; uniqueness does not even need `J'` to be assumed
an involution — that comes out for free.) -/
theorem gghJ_unique (J' : (Fin 4 → Fin 4 → ℂ) → (Fin 4 → Fin 4 → ℂ))
    (hadd : ∀ F G, J' (F + G) = J' F + J' G)
    (hsmul : ∀ (c : ℂ) (F), J' (c • F) = (star c) • J' F)
    (hleft : ∀ (a : Fin 4 → ℂ) (F),
      J' (gghLeft a F) = gghRight (fun i => star (a i)) (J' F))
    (hright : ∀ (b : Fin 4 → ℂ) (F),
      J' (gghRight b F) = gghLeft (fun i => star (b i)) (J' F))
    (hone : J' (fun _ _ => (1 : ℂ)) = (fun _ _ => (1 : ℂ)))
    (F : Fin 4 → Fin 4 → ℂ) :
    J' F = gghJ F := by
  have hzero : J' 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    have h2 : J' 0 + J' 0 = J' 0 + 0 := by
      rw [add_zero]
      exact h.symm
    exact add_left_cancel h2
  have hsum : ∀ (s : Finset (Fin 4)) (g : Fin 4 → (Fin 4 → Fin 4 → ℂ)),
      J' (∑ x ∈ s, g x) = ∑ x ∈ s, J' (g x) := by
    intro s g
    induction s using Finset.induction with
    | empty => simp [hzero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]
  have hInd : ∀ k l, J' (gghPairInd k l) = gghPairInd l k := by
    intro k l
    rw [gghPairInd_eq_left_right, hleft, hright, hone, gghInd_star,
      gghInd_star, ← gghLeft_right_comm,
      ← gghPairInd_eq_left_right]
  conv_lhs => rw [gghExpand F]
  rw [hsum, gghJ_expand]
  apply Finset.sum_congr rfl
  intro k _
  rw [hsum]
  apply Finset.sum_congr rfl
  intro l _
  rw [hsmul, hInd]

/-! ## (c) The Gibbs functional, the modular twist, finite KMS -/

/-- The Gibbs functional (unnormalized): the weight of the
diagonal, `φ F = ∑ i, w i * F i i`. -/
def gghPhi (q : ℝ) (F : Fin 4 → Fin 4 → ℂ) : ℂ :=
  ∑ i, (gghW q i : ℂ) * F i i

/-- The modular twist: `κ F = fun i j => (w j / w i) * F i j`.
The finite modular flow of the Gibbs state, at the
distinguished (KMS) time, in this seat. -/
noncomputable def gghKappa (q : ℝ) (F : Fin 4 → Fin 4 → ℂ) :
    Fin 4 → Fin 4 → ℂ :=
  fun i j => ((gghW q j / gghW q i : ℝ) : ℂ) * F i j

/-- The inverse twist: `Δ F = fun i j => (w i / w j) * F i j`. -/
noncomputable def gghDelta (q : ℝ) (F : Fin 4 → Fin 4 → ℂ) :
    Fin 4 → Fin 4 → ℂ :=
  fun i j => ((gghW q i / gghW q j : ℝ) : ℂ) * F i j

/-- The twist applied. -/
theorem gghKappa_apply (q : ℝ) (F : Fin 4 → Fin 4 → ℂ)
    (i j : Fin 4) :
    gghKappa q F i j = ((gghW q j / gghW q i : ℝ) : ℂ) * F i j :=
  rfl

/-- The inverse twist applied. -/
theorem gghDelta_apply (q : ℝ) (F : Fin 4 → Fin 4 → ℂ)
    (i j : Fin 4) :
    gghDelta q F i j = ((gghW q i / gghW q j : ℝ) : ℂ) * F i j :=
  rfl

/-- The twist and the inverse twist cancel: `κ (Δ F) = F`. -/
theorem gghKappa_delta (q : ℝ) (hq : 0 < q)
    (F : Fin 4 → Fin 4 → ℂ) :
    gghKappa q (gghDelta q F) = F := by
  funext i j
  simp only [gghKappa, gghDelta]
  have hR : (gghW q j / gghW q i) * (gghW q i / gghW q j) = 1 := by
    rw [div_mul_div_comm, mul_comm (gghW q i),
      div_self (mul_ne_zero (gghW_ne_zero q hq j)
        (gghW_ne_zero q hq i))]
  have h1 : ((gghW q j / gghW q i : ℝ) : ℂ)
      * ((gghW q i / gghW q j : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, hR, Complex.ofReal_one]
  rw [← mul_assoc, h1, one_mul]

/-- The inverse twist and the twist cancel: `Δ (κ F) = F`. -/
theorem gghDelta_kappa (q : ℝ) (hq : 0 < q)
    (F : Fin 4 → Fin 4 → ℂ) :
    gghDelta q (gghKappa q F) = F := by
  funext i j
  simp only [gghKappa, gghDelta]
  have hR : (gghW q i / gghW q j) * (gghW q j / gghW q i) = 1 := by
    rw [div_mul_div_comm, mul_comm (gghW q j),
      div_self (mul_ne_zero (gghW_ne_zero q hq i)
        (gghW_ne_zero q hq j))]
  have h1 : ((gghW q i / gghW q j : ℝ) : ℂ)
      * ((gghW q j / gghW q i : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, hR, Complex.ofReal_one]
  rw [← mul_assoc, h1, one_mul]

/-- The twist is invisible on the diagonal:
`(κ F) i i = F i i`. -/
theorem gghKappa_diag (q : ℝ) (hq : 0 < q)
    (F : Fin 4 → Fin 4 → ℂ) (i : Fin 4) :
    gghKappa q F i i = F i i := by
  simp only [gghKappa]
  rw [div_self (gghW_ne_zero q hq i), Complex.ofReal_one, one_mul]

/-- **Hinge property, state side:** the Gibbs state is
invariant under the modular twist: `φ (κ F) = φ F`. The
finite KMS invariance. -/
theorem gghPhi_kappa (q : ℝ) (hq : 0 < q)
    (F : Fin 4 → Fin 4 → ℂ) :
    gghPhi q (gghKappa q F) = gghPhi q F := by
  simp only [gghPhi]
  apply Finset.sum_congr rfl
  intro i _
  rw [gghKappa_diag q hq F i]

/-- The matrix-style product on pair functions:
`(F * G) i j = ∑ k, F i k * G k j`. -/
def gghMul (F G : Fin 4 → Fin 4 → ℂ) : Fin 4 → Fin 4 → ℂ :=
  fun i j => ∑ k, F i k * G k j

/-- **Finite KMS boundary identity:** for all pair functions
`F, G`, `φ (κ F * G) = φ (G * F)`. The twisted first factor
prices exactly like the untwisted swapped product — the
bookkeeper's boundary condition, on the nose. -/
theorem gghKMS (q : ℝ) (hq : 0 < q) (F G : Fin 4 → Fin 4 → ℂ) :
    gghPhi q (gghMul (gghKappa q F) G) = gghPhi q (gghMul G F) := by
  have hw : ∀ i, gghW q i ≠ 0 := fun i => gghW_ne_zero q hq i
  have step : ∀ i k, (gghW q i : ℂ)
      * ((gghW q k / gghW q i : ℝ) : ℂ) = (gghW q k : ℂ) := by
    intro i k
    have hwi : gghW q i ≠ 0 := hw i
    have hR : gghW q i * (gghW q k / gghW q i) = gghW q k := by
      field_simp
    rw [← Complex.ofReal_mul, hR]
  have term : ∀ i k, (gghW q i : ℂ)
      * (((gghW q k / gghW q i : ℝ) : ℂ) * F i k * G k i)
      = (gghW q k : ℂ) * (F i k * G k i) := by
    intro i k
    linear_combination (F i k * G k i) * step i k
  have lhs : gghPhi q (gghMul (gghKappa q F) G)
      = ∑ i, ∑ k, (gghW q k : ℂ) * (F i k * G k i) := by
    simp only [gghPhi, gghMul, gghKappa]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact term i k
  have rhs : gghPhi q (gghMul G F)
      = ∑ i, ∑ k, (gghW q k : ℂ) * (F i k * G k i) := by
    simp only [gghPhi, gghMul]
    calc (∑ i, (gghW q i : ℂ) * ∑ k, G i k * F k i)
        = ∑ i, ∑ k, (gghW q i : ℂ) * (G i k * F k i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
      _ = ∑ k, ∑ i, (gghW q i : ℂ) * (G i k * F k i) :=
          Finset.sum_comm
      _ = ∑ i, ∑ k, (gghW q k : ℂ) * (F i k * G k i) := by
          apply Finset.sum_congr rfl
          intro x _
          apply Finset.sum_congr rfl
          intro y _
          ring
  rw [lhs, rhs]

/-- **The hinge flips the twist:** `J (κ F) = Δ (J F)`. The
modular relation `J Δ J = Δ⁻¹`, in flow form. -/
theorem gghJ_kappa (q : ℝ) (hq : 0 < q) (F : Fin 4 → Fin 4 → ℂ) :
    gghJ (gghKappa q F) = gghDelta q (gghJ F) := by
  funext i j
  simp only [gghJ, gghKappa, gghDelta]
  rw [star_mul, gghStar_ofReal, mul_comm]

/-- The Gibbs pair: the diagonal pair function carrying the
Gibbs weights — the state's own vector in the pair space. -/
def gghXi (q : ℝ) : Fin 4 → Fin 4 → ℂ :=
  fun i j => if i = j then (gghW q i : ℂ) else 0

/-- The hinge fixes the Gibbs pair: `J Ξ = Ξ`. -/
theorem gghJ_xi (q : ℝ) : gghJ (gghXi q) = gghXi q := by
  funext i j
  by_cases h : i = j
  · subst h
    simp [gghJ, gghXi, gghStar_ofReal]
  · have h' : j ≠ i := fun hh => h hh.symm
    simp [gghJ, gghXi, h, h']

/-- The twist fixes the Gibbs pair: `κ Ξ = Ξ`. -/
theorem gghKappa_xi (q : ℝ) (hq : 0 < q) :
    gghKappa q (gghXi q) = gghXi q := by
  funext i j
  by_cases h : i = j
  · subst h
    simp [gghKappa, gghXi, div_self (gghW_ne_zero q hq i)]
  · simp [gghKappa, gghXi, h]

/-- The Gibbs functional of the pair-unit is the partition
sum: `φ 𝟙 = Z`. -/
theorem gghPhi_one (q : ℝ) :
    gghPhi q (fun _ _ => (1 : ℂ)) = (gghZ q : ℂ) := by
  simp [gghPhi, gghZ, Complex.ofReal_sum]

/-! ## (d) Generation: the fold, its lift, and the price ledger -/

/-- The fold map: `fold = ![1, 3, 3, 3]`. Configuration `0`
folds one site (to `1`); configurations `1` and `2` fold their
second site (to `3`); configuration `3` is fully folded and
stays. -/
def gghFold : Fin 4 → Fin 4 := ![1, 3, 3, 3]

/-- Folding the unfolded configuration gives `1`. -/
theorem gghFold_zero : gghFold 0 = 1 := by decide

/-- Folding configuration `1` gives the fully folded `3`. -/
theorem gghFold_one : gghFold 1 = 3 := by decide

/-- Folding configuration `2` gives the fully folded `3`. -/
theorem gghFold_two : gghFold 2 = 3 := by decide

/-- The fully folded configuration stays: `fold 3 = 3`. -/
theorem gghFold_three : gghFold 3 = 3 := by decide

/-- Folding never lowers the energy. -/
theorem gghFold_energy : ∀ i, gghE i ≤ gghE (gghFold i) := by
  decide

/-- The fold fixes exactly the fully folded configuration:
`fold i = i ↔ i = 3`. -/
theorem gghFold_fixed_iff : ∀ i, gghFold i = i ↔ i = 3 := by
  decide

/-- The generation operator: the fold lifted to pair
functions, `Ĝ F = fun i j => F (fold i) (fold j)`. -/
def gghGenOp (F : Fin 4 → Fin 4 → ℂ) : Fin 4 → Fin 4 → ℂ :=
  fun i j => F (gghFold i) (gghFold j)

/-- The generation operator applied. -/
theorem gghGenOp_apply (F : Fin 4 → Fin 4 → ℂ) (i j : Fin 4) :
    gghGenOp F i j = F (gghFold i) (gghFold j) := rfl

/-- **Generation does not commute with the twist.** At
`0 < q`, `q ≠ 1`, the fold lift and the modular twist differ
already on the constant pair function, evaluated at `(0, 3)`:
the twist-then-fold value is `q`, the fold-then-twist value
is `q^2`. Generation is visible to the bookkeeper. -/
theorem gghGen_not_commute_kappa (q : ℝ) (hq : 0 < q)
    (hq1 : q ≠ 1) :
    gghGenOp (gghKappa q (fun _ _ => (1 : ℂ)))
      ≠ gghKappa q (gghGenOp (fun _ _ => (1 : ℂ))) := by
  intro h
  have h03 := congrFun (congrFun h 0) 3
  simp only [gghGenOp, gghKappa, gghFold_zero, gghFold_three,
    gghW, gghE_zero, gghE_one, gghE_three, pow_zero,
    pow_one] at h03
  rw [mul_one, mul_one, div_one] at h03
  have hC : q ^ 2 / q = q ^ 2 := Complex.ofReal_inj.mp h03
  have e : q ^ 2 / q = q := by
    have hq0 : q ≠ 0 := ne_of_gt hq
    rw [pow_two]
    field_simp
  rw [e] at hC
  have h2 : q * q = q * 1 := by
    calc q * q = q ^ 2 := by ring
      _ = q := hC.symm
      _ = q * 1 := by ring
  exact hq1 (mul_left_cancel₀ (ne_of_gt hq) h2)

/-- A configuration permutation lifted to pair functions:
`π̂ F = fun i j => F (π i) (π j)`. -/
def gghLift (π : Fin 4 → Fin 4) (F : Fin 4 → Fin 4 → ℂ) :
    Fin 4 → Fin 4 → ℂ :=
  fun i j => F (π i) (π j)

/-- **Invisibility is weight preservation (the anti-K3
characterization).** For a bijective configuration permutation
`π` and `0 < q`, the lift of `π` commutes with the modular
twist on every observable iff `π` preserves every Gibbs
weight. So a move is invisible to the bookkeeper iff it makes
no fold in the bookkeeper's data; every weight-changing move —
every actual generation step — fails to commute and is seen. -/
theorem gghPerm_commutes_iff (q : ℝ) (hq : 0 < q)
    {π : Fin 4 → Fin 4} (hπ : Function.Bijective π) :
    (∀ F, gghLift π (gghKappa q F) = gghKappa q (gghLift π F))
      ↔ (∀ i, gghW q (π i) = gghW q i) := by
  have hw : ∀ i, gghW q i ≠ 0 := fun i => gghW_ne_zero q hq i
  constructor
  · intro h
    have hratio : ∀ i j, gghW q (π j) * gghW q i
        = gghW q j * gghW q (π i) := by
      intro i j
      have hF := congrFun (congrFun (h (gghPairInd (π i) (π j))) i) j
      simp only [gghLift, gghKappa, gghPairInd, gghInd,
        eq_self_iff_true, if_true, mul_one] at hF
      have hR : gghW q (π j) / gghW q (π i) = gghW q j / gghW q i := by
        exact_mod_cast hF
      exact (div_eq_div_iff (hw (π i)) (hw i)).mp hR
    have hscale : ∀ j, gghW q (π j) = gghW q j * gghW q (π 0) := by
      intro j
      have h0 := hratio 0 j
      rw [show gghW q 0 = 1 from by simp [gghW, gghE_zero],
        mul_one] at h0
      exact h0
    have hsum : gghZ q * gghW q (π 0) = gghZ q := by
      have e1 : ∑ j, gghW q (π j) = gghZ q := by
        simp only [gghZ]
        exact Equiv.sum_comp (Equiv.ofBijective π hπ) (gghW q)
      have e2 : ∑ j, gghW q (π j) = gghZ q * gghW q (π 0) := by
        rw [Finset.sum_congr rfl (fun j _ => hscale j)]
        simp only [gghZ, Finset.sum_mul]
      rw [e2] at e1
      exact e1
    have hπ0 : gghW q (π 0) = 1 := by
      have hZ : gghZ q ≠ 0 := ne_of_gt (gghZ_pos q hq)
      have h2 : gghZ q * gghW q (π 0) = gghZ q * 1 := by
        rw [mul_one]; exact hsum
      exact mul_left_cancel₀ hZ h2
    intro j
    rw [hscale j, hπ0, mul_one]
  · intro hW F
    funext i j
    simp only [gghLift, gghKappa]
    rw [hW i, hW j]

/-- The still seat's identity lift commutes with the twist:
the trivial move is invisible, as weight preservation says it
must be. -/
theorem gghLift_id_commutes (q : ℝ) (hq : 0 < q)
    (F : Fin 4 → Fin 4 → ℂ) :
    gghLift id (gghKappa q F) = gghKappa q (gghLift id F) :=
  (gghPerm_commutes_iff q hq Function.bijective_id).mpr
    (fun i => rfl) F

/-- The Gibbs price of a step `i → j`: the energy difference
`E j - E i` (β = 1 units). -/
def gghPrice (i j : Fin 4) : ℤ := (gghE j : ℤ) - (gghE i : ℤ)

/-- A step that goes nowhere costs nothing. -/
theorem gghPrice_self (i : Fin 4) : gghPrice i i = 0 := by
  simp [gghPrice]

/-- Prices compose: the price of `i → j` plus the price of
`j → k` is the price of `i → k`. -/
theorem gghPrice_add (i j k : Fin 4) :
    gghPrice i j + gghPrice j k = gghPrice i k := by
  simp only [gghPrice]
  ring

/-- Fold steps never have negative price. -/
theorem gghFold_price_nonneg : ∀ i, 0 ≤ gghPrice i (gghFold i) := by
  decide

/-- A fold step is free exactly at the fully folded
configuration: its price is `0` iff `i = 3`. -/
theorem gghFold_price_eq_zero_iff :
    ∀ i, gghPrice i (gghFold i) = 0 ↔ i = 3 := by
  decide

/-- The weight ratio is the price, exponentiated:
`w j / w i = q ^ (price i j)`. The bookkeeper's two ledgers —
multiplicative and additive — agree. -/
theorem gghW_ratio (q : ℝ) (hq : 0 < q) (i j : Fin 4) :
    gghW q j / gghW q i = q ^ gghPrice i j := by
  simp only [gghPrice, gghW]
  rw [← zpow_natCast, ← zpow_natCast,
    ← zpow_sub₀ (ne_of_gt hq)]

/-- The price of a path of `n` steps: the sum of the step
prices along `p 0, p 1, …, p n`, built recursively. -/
def gghPathPrice : ℕ → (ℕ → Fin 4) → ℤ
  | 0, _ => 0
  | (n + 1), p => gghPathPrice n p + gghPrice (p n) (p (n + 1))

/-- **Prices telescope exactly:** the price of any path is
the energy of its end minus the energy of its start. The
second law of this seat is arithmetic, not an assumption. -/
theorem gghPathPrice_telescope (n : ℕ) (p : ℕ → Fin 4) :
    gghPathPrice n p = (gghE (p n) : ℤ) - (gghE (p 0) : ℤ) := by
  induction n with
  | zero => simp [gghPathPrice]
  | succ n ih =>
    show gghPathPrice n p + gghPrice (p n) (p (n + 1))
      = (gghE (p (n + 1)) : ℤ) - (gghE (p 0) : ℤ)
    rw [ih]
    simp only [gghPrice]
    ring

/-- **P2 — no negative cycle.** A closed path's total Gibbs
price is exactly `0`, hence `≥ 0`: there is no folding cycle
in this seat that the bookkeeper prices below zero. K2's
strictly negative cycle does not exist here. -/
theorem gghClosedPath_price_zero (n : ℕ) (p : ℕ → Fin 4)
    (hclosed : p n = p 0) :
    gghPathPrice n p = 0 := by
  rw [gghPathPrice_telescope, hclosed, sub_self]

/-- **The only closed fold-path is the still point.** If
every step of a path is a fold step and the path closes, then
the path never leaves its start — and if it has any step at
all, the start is the fully folded configuration `3`, where
the fold rests. Generation cannot cycle: to come back, it
must first stop being generation. -/
theorem gghFoldPath_closed {n : ℕ} {p : ℕ → Fin 4}
    (hstep : ∀ k, k < n → p (k + 1) = gghFold (p k))
    (hclosed : p n = p 0) :
    (∀ k, k ≤ n → p k = p 0) ∧ (n = 0 ∨ p 0 = 3) := by
  have hmono : ∀ d a, a + d ≤ n
      → (gghE (p a) : ℤ) ≤ gghE (p (a + d)) := by
    intro d
    induction d with
    | zero => intro a _; simp
    | succ d ih =>
      intro a ha
      have h1 : (gghE (p a) : ℤ) ≤ gghE (p (a + d)) :=
        ih a (by omega)
      have hs : p (a + (d + 1)) = gghFold (p (a + d)) :=
        hstep (a + d) (by omega)
      have h2 : (gghE (p (a + d)) : ℤ) ≤ gghE (p (a + (d + 1))) := by
        rw [hs]
        exact_mod_cast gghFold_energy (p (a + d))
      exact le_trans h1 h2
  have hE : ∀ k, k ≤ n → (gghE (p k) : ℤ) = gghE (p 0) := by
    intro k hk
    have h1 : (gghE (p 0) : ℤ) ≤ gghE (p k) := by
      have h := hmono k 0 (by omega)
      simpa using h
    have h2 : (gghE (p k) : ℤ) ≤ gghE (p 0) := by
      obtain ⟨d, hd⟩ : ∃ d, n = k + d := ⟨n - k, by omega⟩
      have h := hmono d k (by omega)
      rw [← hd] at h
      rw [hclosed] at h
      exact h
    exact le_antisymm h2 h1
  have hthree : ∀ k, k < n → p k = 3 := by
    intro k hk
    have hp : gghPrice (p k) (p (k + 1)) = 0 := by
      simp only [gghPrice, hE (k + 1) (by omega), hE k (by omega),
        sub_self]
    rw [hstep k hk] at hp
    exact (gghFold_price_eq_zero_iff (p k)).mp hp
  constructor
  · intro k hk
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · rw [hk0]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hm : m < n := by omega
      have e0 : p 0 = 3 := hthree 0 (by omega)
      rw [hstep m hm, hthree m hm, gghFold_three, ← e0]
  · by_cases hn : n = 0
    · exact Or.inl hn
    · exact Or.inr (hthree 0 (Nat.pos_of_ne_zero hn))

/-! ## (e) The still seat: the bookkeeper's degeneracy (P3) -/

/-- The two singly-folded configurations have the same
energy: the degeneracy at the heart of the still seat. -/
theorem gghW_one_eq_two (q : ℝ) : gghW q 1 = gghW q 2 := by
  simp only [gghW, gghE_one, gghE_two]

/-- The bookkeeper's reading of a configuration: its Gibbs
weight. What the reader of the still seat can see of a
configuration is exactly this. -/
def gghRender (q : ℝ) (i : Fin 4) : ℝ := gghW q i

/-- **P3 — the still seat's degeneracy is exactly the Gibbs
degeneracy.** For `0 < q`, `q ≠ 1`, two configurations have
the same bookkeeper reading iff they have the same energy:
the reader counts as one exactly the configurations its own
data cannot separate, no more and no fewer. -/
theorem gghRender_fiber (q : ℝ) (hq : 0 < q) (hq1 : q ≠ 1)
    (i j : Fin 4) :
    gghRender q i = gghRender q j ↔ gghE i = gghE j := by
  unfold gghRender gghW
  constructor
  · intro h
    exact pow_right_injective₀ hq hq1 h
  · intro h
    rw [h]

/-- **P3, concrete:** configurations `1` and `2` are two
distinct configurations with one bookkeeper reading. With no
generation, nothing in the seat distinguishes them. -/
theorem gghStill_degenerate (q : ℝ) :
    (1 : Fin 4) ≠ 2 ∧ gghRender q 1 = gghRender q 2 :=
  ⟨by decide, gghW_one_eq_two q⟩

/-! ## Assembled -/

/-- **Assembled seat:** the headline facts of the
GibbsGenerationHinge seat, conjoined, at a parameter `q` with
`0 < q < 1`: the partition sum is `(1 + q)^2`; the hinge `J`
is an involution exchanging the algebra and mirror actions
and is the unique anti-linear map in that role (P1/K1); the
Gibbs state is invariant under the modular twist and the
finite KMS identity holds; `J` flips the twist to its
inverse and fixes the Gibbs pair, as does the twist; folding
never lowers energy; the generation lift does not commute
with the twist (K3); fold prices are nonnegative, vanishing
only at the fully folded configuration; every closed path has
total price exactly `0` (P2/K2); and the bookkeeper's reading
has fibers exactly the energy level sets, with configurations
`1` and `2` sharing one reading (P3). -/
theorem ggh_assembled (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (F G : Fin 4 → Fin 4 → ℂ) (a b : Fin 4 → ℂ) (i j : Fin 4) :
    gghZ q = (1 + q) ^ 2
      ∧ gghJ (gghJ F) = F
      ∧ gghJ (gghLeft a F)
          = gghRight (fun x => star (a x)) (gghJ F)
      ∧ gghJ (gghRight b F)
          = gghLeft (fun x => star (b x)) (gghJ F)
      ∧ (∀ (J' : (Fin 4 → Fin 4 → ℂ) → (Fin 4 → Fin 4 → ℂ)),
          (∀ F G, J' (F + G) = J' F + J' G)
          → (∀ (c : ℂ) (F), J' (c • F) = (star c) • J' F)
          → (∀ (a : Fin 4 → ℂ) (F),
              J' (gghLeft a F)
                = gghRight (fun x => star (a x)) (J' F))
          → (∀ (b : Fin 4 → ℂ) (F),
              J' (gghRight b F)
                = gghLeft (fun x => star (b x)) (J' F))
          → J' (fun _ _ => (1 : ℂ)) = (fun _ _ => (1 : ℂ))
          → ∀ F, J' F = gghJ F)
      ∧ gghPhi q (gghKappa q F) = gghPhi q F
      ∧ gghPhi q (gghMul (gghKappa q F) G) = gghPhi q (gghMul G F)
      ∧ gghJ (gghKappa q F) = gghDelta q (gghJ F)
      ∧ gghJ (gghXi q) = gghXi q
      ∧ gghKappa q (gghXi q) = gghXi q
      ∧ (∀ i, gghE i ≤ gghE (gghFold i))
      ∧ gghGenOp (gghKappa q (fun _ _ => (1 : ℂ)))
          ≠ gghKappa q (gghGenOp (fun _ _ => (1 : ℂ)))
      ∧ (∀ i, 0 ≤ gghPrice i (gghFold i))
      ∧ (∀ (n : ℕ) (p : ℕ → Fin 4), p n = p 0
          → gghPathPrice n p = 0)
      ∧ (gghRender q i = gghRender q j ↔ gghE i = gghE j)
      ∧ gghRender q 1 = gghRender q 2
      ∧ (1 : Fin 4) ≠ 2 :=
  ⟨gghZ_eq q,
   gghJ_involutive F,
   gghJ_left a F,
   gghJ_right b F,
   fun J' h1 h2 h3 h4 h5 => gghJ_unique J' h1 h2 h3 h4 h5,
   gghPhi_kappa q hq0 F,
   gghKMS q hq0 F G,
   gghJ_kappa q hq0 F,
   gghJ_xi q,
   gghKappa_xi q hq0,
   gghFold_energy,
   gghGen_not_commute_kappa q hq0 (ne_of_lt hq1),
   gghFold_price_nonneg,
   fun n p h => gghClosedPath_price_zero n p h,
   gghRender_fiber q hq0 (ne_of_lt hq1) i j,
   gghW_one_eq_two q,
   (gghStill_degenerate q).1⟩

end ThetLogos
