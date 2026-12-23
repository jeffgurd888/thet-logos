/-
# CrossSeamCouplingPin — the coupled pairing, its ratio identity, and the separable class

**Lane grade only — built in an isolated worktree, not integrated, not
in the census. NO CLAIM. Dials 1/4, moved 0.**

**X-2 of the cross-seam interaction line.** X-1 (ledger 478,
`CrossSeamInteractionSeatPin`) built the coupled seat: F2's
`tubeEnergy` plus the interaction term `J * c x`, with the canonical
seam-local readout `seamProd` and the contrast family `seamAll`,
and left the positivity exam to this brick and X-3. Scope pointer:
the seat, its recovery laws, and its fences are X-1's; the finite
reflection-positivity seat is ledger 475
(`FiniteReflectionPositivityPin`); this brick works on exactly
those landed objects, unchanged.

THE RATIO IDENTITY (this brick's first product): the coupled
Boltzmann weight is the uncoupled weight times one displayed
factor, `couplingFactor J c β x = exp (-(β * (J * c x)))`, and the
coupled Gibbs expectation is therefore the uncoupled Gibbs
expectation of (observable × factor) divided by that of the factor
itself (`gibbsExpect_coupled_mul`, `coupledForm_ratio`,
`coupledPairing_ratio`). Coupling, at this seat, is exactly a
change of observable against the uncoupled state, with the factor's
own mean as the normalizer.

THE SEPARABLE CLASS: `SepFactor c β J` is the SAME-FUNCTION
separable class: the factor admits a finite expansion
`∑ k, A k (seamLeft x) * A k (seamReflHalf x)` with one and the same
family `A k` on both halves and `A k ≥ 0` pointwise. Under this
form the coupled pairing's numerator is a sum of squares through
475's `gibbs_sum_split`, and positivity follows
(`coupledPairing_nonneg_of_sep`, with the Gram form
`coupledForm_gram_nonneg_of_sep`). **Honesty note, on the face: a
two-function expansion (`A ≠ B`) is a different, weaker object and
is NOT this class — it does not make the numerator a sum of
squares, and nothing in this brick presents it as this class.**

MEMBERSHIP, DECIDED BOTH WAYS FOR `seamProd`: `seamProd` is in the
class iff `β * J ≤ 0` — inward at every `m`
(`sepFactor_seamProd_of_nonpos`: a two-feature expansion, the
constant `1` and `sqrt (exp (-(β * J)) - 1) * halfLast`), outward
at `m ≥ 1` (`not_sepFactor_seamProd`: the expansion at two witness
halves is a Gram matrix, and Cauchy–Schwarz on its 2×2 determinant
forces `exp (-(β * J)) ≥ 1`). Hence positivity of the canonically
coupled pairing on the half-plane `β * J ≤ 0`
(`coupledPairing_seamProd_nonneg`).

`seamAll`: the OUTWARD direction is decided at `m ≥ 1`
(`not_sepFactor_seamAll`, the same Gram/Cauchy–Schwarz argument at
witness halves of activeCount 0 and 1, where `seamAll` reads the
same 2×2 matrix `i * j`). Its INWARD direction is recorded OPEN on
this face: no closed-form same-function feature map for `seamAll`
is known; this brick does not invent a construction. X-3's exam
decides `seamAll` at its seat by computation.

K-SEAM-NEGATIVE: still NOT fired at this brick, and no positivity
counterexample is claimed here. Positivity is proved for the
canonical family on the half-plane `β * J ≤ 0`; the class provably
contains neither family off that half-plane; and the
counterexample question itself — a negative coupled pairing
somewhere off the half-plane — is the exam's (X-3), not settled by
anything in this file. K-SEAM-COSTUME re-examined: `SepFactor` is a
hypothesis on theorems, not a restriction inside any definition —
the coupled objects are X-1's, unchanged, and no sign or range
restriction on `J`, `β`, `τ`, or `m` appears in any definition
here. `β` is an INPUT throughout, never valued or derived
(K-MASSGIBBS-SPLIT); `J` and `τ` carry the same discipline
(K-FT-VALUE).

**FACE STATEMENT, ON THE FACE: this is a FINITE analogue only. It
is NOT Osterwalder–Schrader reflection positivity. It constructs no
Hilbert space, performs no reconstruction, and implies nothing
about any continuum theory. NO CLAIM. Dials 1/4, moved 0.**

FENCES: Gibbs/KMS is the only second-law language; entropy a
bookkeeper, never an author; no arrow of time. K-TST-STRING stays
ARMED — this chain is not a TST string. K-TST-MATTER stays ARMED —
no total here is a mass. FRONTIER: the positivity exam off the
half-plane and the `seamAll` inward question (X-3); the continuum
OS statement itself — neither is in this file.
-/

import ThetLogos.FiniteReflectionPositivityPin
import ThetLogos.CrossSeamInteractionSeatPin

open Finset
open ThetLogos.ModularVariance
open ThetLogos.FiniteReflectionPositivityPin
open ThetLogos.CrossSeamInteractionSeatPin

namespace ThetLogos.CrossSeamCouplingPin

variable {m : ℕ}

/-! ## §0 — the coupling factor, the separable class, the seam feature -/

/-- **The coupling factor**: the ratio of the coupled Boltzmann
weight to the uncoupled one, `exp (-(β * (J * c x)))` — the single
displayed factor by which coupling multiplies the weight. -/
noncomputable def couplingFactor (J : ℝ) (c : (Fin (m + m) → Fin 2) → ℝ) (β : ℝ)
    (x : Fin (m + m) → Fin 2) : ℝ :=
  Real.exp (-(β * (J * c x)))

/-- **The same-function separable class**: the coupling factor
admits a finite expansion `∑ k, A k (seamLeft x) * A k
(seamReflHalf x)` with ONE family `A` used on both halves and
`A k ≥ 0` pointwise. A two-function expansion (`A ≠ B`) is a
different, weaker object and is not this class. -/
def SepFactor (c : (Fin (m + m) → Fin 2) → ℝ) (β J : ℝ) : Prop :=
  ∃ (K : ℕ) (A : Fin K → (Fin m → Fin 2) → ℝ),
    (∀ k a, 0 ≤ A k a) ∧
    ∀ x, Real.exp (-(β * (J * c x))) =
      ∑ k, A k (seamLeft x) * A k (seamReflHalf x)

/-- **The last-link feature** of a half configuration: the
indicator of its last link (index `m - 1`), and `0` when there is
no half chain (`m = 0`). The seam-adjacent feature of the left
half. -/
def halfLast (a : Fin m → Fin 2) : ℝ :=
  if h : 0 < m then ftcInd (a ⟨m - 1, by omega⟩) else 0

/-! ## §A — the ratio identity -/

/-- The coupled Boltzmann weight is the uncoupled weight times
the coupling factor. -/
theorem exp_coupledEnergy (J : ℝ) (c : (Fin (m + m) → Fin 2) → ℝ) (τ β : ℝ)
    (x : Fin (m + m) → Fin 2) :
    Real.exp (-(β * coupledEnergy J c τ x)) =
      Real.exp (-(β * tubeEnergy τ x)) * couplingFactor J c β x := by
  unfold couplingFactor coupledEnergy
  rw [← Real.exp_add]
  congr 1
  ring

/-- The coupled partition sum is the uncoupled-weight sum of the
coupling factor. -/
theorem partSum_coupled (J : ℝ) (c : (Fin (m + m) → Fin 2) → ℝ) (τ β : ℝ) :
    partSum (coupledEnergy J c τ) β =
      ∑ x, Real.exp (-(β * tubeEnergy τ x)) * couplingFactor J c β x := by
  show (∑ x, Real.exp (-(β * coupledEnergy J c τ x))) = _
  exact Finset.sum_congr rfl (fun x _ => exp_coupledEnergy J c τ β x)

/-- **The ratio identity, expectation form**: the coupled Gibbs
expectation of `X`, times the uncoupled expectation of the factor,
is the uncoupled expectation of `X × factor`. -/
theorem gibbsExpect_coupled_mul (J : ℝ) (c : (Fin (m + m) → Fin 2) → ℝ) (τ β : ℝ)
    (X : (Fin (m + m) → Fin 2) → ℝ) :
    gibbsExpect (coupledEnergy J c τ) β X *
        gibbsExpect (tubeEnergy τ) β (couplingFactor J c β) =
      gibbsExpect (tubeEnergy τ) β (fun x => X x * couplingFactor J c β x) := by
  have hPc : partSum (coupledEnergy J c τ) β ≠ 0 := partSum_ne_zero _ _
  have hB : gibbsExpect (tubeEnergy τ) β (couplingFactor J c β)
      = partSum (coupledEnergy J c τ) β
        / partSum (tubeEnergy (n := m + m) τ) β := by
    rw [gibbsExpect_eq_ratio, partSum_coupled]
    congr 1
    exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)
  have hNc : (∑ x, X x * Real.exp (-(β * coupledEnergy J c τ x)))
      = ∑ x, (X x * couplingFactor J c β x)
          * Real.exp (-(β * tubeEnergy τ x)) :=
    Finset.sum_congr rfl (fun x _ => by rw [exp_coupledEnergy]; ring)
  rw [gibbsExpect_eq_ratio, hB, gibbsExpect_eq_ratio, hNc, div_mul_div_comm,
    mul_comm (partSum (coupledEnergy J c τ) β)
      (partSum (tubeEnergy (n := m + m) τ) β),
    mul_div_mul_right _ _ hPc]

/-- **The ratio identity for the coupled form**: the coupled form
is the uncoupled expectation of (reflected product × factor),
divided by the uncoupled expectation of the factor. -/
theorem coupledForm_ratio (J : ℝ) (c : (Fin (m + m) → Fin 2) → ℝ) (τ β : ℝ)
    (f g : (Fin m → Fin 2) → ℝ) :
    coupledForm J c τ β f g =
      gibbsExpect (tubeEnergy τ) β
          (fun x => (halfObs f x * halfObs g (seamReflect x)) *
            couplingFactor J c β x) /
        gibbsExpect (tubeEnergy τ) β (couplingFactor J c β) := by
  have hB : gibbsExpect (tubeEnergy τ) β (couplingFactor J c β)
      = partSum (coupledEnergy J c τ) β
        / partSum (tubeEnergy (n := m + m) τ) β := by
    rw [gibbsExpect_eq_ratio, partSum_coupled]
    congr 1
    exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)
  have hDen : gibbsExpect (tubeEnergy τ) β (couplingFactor J c β) ≠ 0 := by
    rw [hB]
    exact ne_of_gt (div_pos (partSum_pos _ _) (partSum_pos _ _))
  unfold coupledForm
  rw [eq_div_iff hDen]
  exact gibbsExpect_coupled_mul J c τ β
    (fun x => halfObs f x * halfObs g (seamReflect x))

/-- **The ratio identity for the coupled pairing**. -/
theorem coupledPairing_ratio (J : ℝ) (c : (Fin (m + m) → Fin 2) → ℝ) (τ β : ℝ)
    (f : (Fin m → Fin 2) → ℝ) :
    coupledPairing J c τ β f =
      gibbsExpect (tubeEnergy τ) β
          (fun x => (halfObs f x * halfObs f (seamReflect x)) *
            couplingFactor J c β x) /
        gibbsExpect (tubeEnergy τ) β (couplingFactor J c β) := by
  unfold coupledPairing
  exact coupledForm_ratio J c τ β f f

/-! ## §B — factorization and positivity under the separable class -/

/-- **Factorization of the coupled form under a same-function
expansion of the factor**: the form is the sum over features of
the product of the two half-chain Gibbs-weighted feature sums,
over the coupled partition sum. No nonnegativity is needed for
the identity itself. Route: the ratio form of `gibbsExpect`, the
factor expansion, and 475's `gibbs_sum_split`. -/
theorem coupledForm_eq_of_sep (J : ℝ) (c : (Fin (m + m) → Fin 2) → ℝ) (τ β : ℝ)
    (f g : (Fin m → Fin 2) → ℝ) (K : ℕ) (A : Fin K → (Fin m → Fin 2) → ℝ)
    (hfac : ∀ x, couplingFactor J c β x =
      ∑ k, A k (seamLeft x) * A k (seamReflHalf x)) :
    coupledForm J c τ β f g =
      (∑ k, (∑ a, Real.exp (-(β * tubeEnergy τ a)) * (f a * A k a)) *
             (∑ a, Real.exp (-(β * tubeEnergy τ a)) * (g a * A k a))) /
        partSum (coupledEnergy J c τ) β := by
  unfold coupledForm
  rw [gibbsExpect_eq_ratio]
  congr 1
  have hterm : ∀ x : Fin (m + m) → Fin 2,
      (halfObs f x * halfObs g (seamReflect x)) *
          Real.exp (-(β * coupledEnergy J c τ x))
        = ∑ k, Real.exp (-(β * tubeEnergy τ x)) *
            ((f (seamLeft x) * A k (seamLeft x)) *
              (g (seamReflHalf x) * A k (seamReflHalf x))) := by
    intro x
    rw [halfObs_seamReflect, exp_coupledEnergy, hfac x]
    unfold halfObs
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_comm]
  exact Finset.sum_congr rfl (fun k _ =>
    gibbs_sum_split τ β (fun a => f a * A k a) (fun a => g a * A k a))

/-- **Positivity of the coupled pairing under the separable
class**: the numerator is a sum of squares of half-chain feature
sums, the denominator a partition sum. -/
theorem coupledPairing_nonneg_of_sep (J : ℝ) (c : (Fin (m + m) → Fin 2) → ℝ)
    (τ β : ℝ) (f : (Fin m → Fin 2) → ℝ) (hc : SepFactor c β J) :
    0 ≤ coupledPairing J c τ β f := by
  obtain ⟨K, A, _hA, hfac⟩ := hc
  unfold coupledPairing
  rw [coupledForm_eq_of_sep J c τ β f f K A (fun x => hfac x)]
  apply div_nonneg _ (le_of_lt (partSum_pos _ _))
  apply Finset.sum_nonneg
  intro k _
  exact mul_self_nonneg _

/-- **Positive semidefiniteness in the Gram sense under the
separable class**: every finite Gram quadratic form of the
coupled form is nonnegative — it is a sum of squares of combined
feature sums, over the coupled partition sum. -/
theorem coupledForm_gram_nonneg_of_sep (J : ℝ) (c : (Fin (m + m) → Fin 2) → ℝ)
    (τ β : ℝ) (hc : SepFactor c β J) {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (F : ι → (Fin m → Fin 2) → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, v i * v j * coupledForm J c τ β (F i) (F j) := by
  obtain ⟨K, A, _hA, hfac⟩ := hc
  have hform : ∀ i j, coupledForm J c τ β (F i) (F j)
      = (∑ k, (∑ a, Real.exp (-(β * tubeEnergy τ a)) * (F i a * A k a)) *
               (∑ a, Real.exp (-(β * tubeEnergy τ a)) * (F j a * A k a)))
        / partSum (coupledEnergy J c τ) β :=
    fun i j => coupledForm_eq_of_sep J c τ β (F i) (F j) K A (fun x => hfac x)
  have hPc : (0 : ℝ) ≤ partSum (coupledEnergy J c τ) β :=
    le_of_lt (partSum_pos _ _)
  have heq : (∑ i ∈ s, ∑ j ∈ s, v i * v j * coupledForm J c τ β (F i) (F j))
      = (∑ k, (∑ i ∈ s, v i *
            (∑ a, Real.exp (-(β * tubeEnergy τ a)) * (F i a * A k a))) ^ 2)
        / partSum (coupledEnergy J c τ) β := by
    have step1 : ∀ i ∈ s, ∀ j ∈ s,
        v i * v j * coupledForm J c τ β (F i) (F j)
        = (∑ k, (v i *
              (∑ a, Real.exp (-(β * tubeEnergy τ a)) * (F i a * A k a))) *
            (v j *
              (∑ a, Real.exp (-(β * tubeEnergy τ a)) * (F j a * A k a))))
          / partSum (coupledEnergy J c τ) β := by
      intro i _ j _
      rw [hform i j, ← mul_div_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun k _ => by ring)
    have hPc' : partSum (coupledEnergy J c τ) β ≠ 0 := (partSum_pos _ _).ne'
    rw [Finset.sum_congr rfl (fun i hi =>
      Finset.sum_congr rfl (fun j hj => step1 i hi j hj)), eq_div_iff hPc',
      Finset.sum_mul,
      Finset.sum_congr rfl (fun i _ => Finset.sum_mul _ _ _),
      Finset.sum_congr rfl (fun i _ =>
        Finset.sum_congr rfl (fun j _ => div_mul_cancel₀ _ hPc'))]
    have swap1 : (∑ i ∈ s, ∑ j ∈ s, ∑ k,
          (v i * (∑ a, Real.exp (-(β * tubeEnergy τ a)) * (F i a * A k a))) *
            (v j * (∑ a, Real.exp (-(β * tubeEnergy τ a)) * (F j a * A k a))))
        = ∑ i ∈ s, ∑ k, ∑ j ∈ s,
            (v i * (∑ a, Real.exp (-(β * tubeEnergy τ a)) * (F i a * A k a))) *
              (v j * (∑ a, Real.exp (-(β * tubeEnergy τ a)) * (F j a * A k a))) :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    rw [swap1, Finset.sum_comm]
    exact Finset.sum_congr rfl (fun k _ => by rw [pow_two, Finset.sum_mul_sum])
  rw [heq]
  exact div_nonneg (Finset.sum_nonneg (fun k _ => sq_nonneg _)) hPc

/-- **Positivity of the canonically coupled pairing on the
half-plane `β * J ≤ 0`**: the `seamProd` factor admits the
two-feature same-function expansion (proved inline below, ahead
of its standalone form at `sepFactor_seamProd_of_nonpos`), so the
pairing is a sum of squares over a partition sum. -/
theorem coupledPairing_seamProd_nonneg (J : ℝ) (τ β : ℝ)
    (f : (Fin m → Fin 2) → ℝ) (h : β * J ≤ 0) :
    0 ≤ coupledPairing J seamProd τ β f := by
  have h15 : ∀ x : Fin (m + m) → Fin 2,
      seamProd x = halfLast (seamLeft x) * halfLast (seamReflHalf x) := by
    intro x
    by_cases hm : 0 < m
    · have hR : seamReflHalf x ⟨m - 1, by omega⟩ = seamRight x ⟨0, hm⟩ := by
        show x ⟨m + m - 1 - (m - 1), by omega⟩ = x (Fin.natAdd m ⟨0, hm⟩)
        congr 1
        apply Fin.ext
        show m + m - 1 - (m - 1) = m + 0
        omega
      unfold seamProd halfLast
      rw [dif_pos hm, dif_pos hm, dif_pos hm, hR]
    · have e1 : seamProd x = 0 := by
        unfold seamProd
        exact dif_neg hm
      have e2 : halfLast (seamLeft x) = 0 := by
        unfold halfLast
        exact dif_neg hm
      rw [e1, e2]
      simp
  have h01 : ∀ a : Fin m → Fin 2, halfLast a = 0 ∨ halfLast a = 1 := by
    intro a
    by_cases hm : 0 < m
    · have hftc : ∀ j : Fin 2, ftcInd j = 0 ∨ ftcInd j = 1 := by
        intro j
        unfold ftcInd
        split
        · exact Or.inr rfl
        · exact Or.inl rfl
      unfold halfLast
      rw [dif_pos hm]
      exact hftc _
    · unfold halfLast
      rw [dif_neg hm]
      exact Or.inl rfl
  have h16 : ∀ x : Fin (m + m) → Fin 2, seamProd x = 0 ∨ seamProd x = 1 := by
    intro x
    rw [h15 x]
    rcases h01 (seamLeft x) with hL | hL <;>
      rcases h01 (seamReflHalf x) with hR | hR <;> simp [hL, hR]
  have h17 : ∀ x : Fin (m + m) → Fin 2,
      Real.exp (-(β * (J * seamProd x))) =
        1 + (Real.exp (-(β * J)) - 1) * seamProd x := by
    intro x
    rcases h16 x with hx | hx
    · rw [hx]
      simp
    · rw [hx]
      have e : (1 : ℝ) + (Real.exp (-(β * J)) - 1) * 1
          = Real.exp (-(β * J)) := by ring
      rw [e]
      congr 1
      ring
  have hexp1 : (1 : ℝ) ≤ Real.exp (-(β * J)) := by
    have h0 : (0 : ℝ) ≤ -(β * J) := by linarith
    calc (1 : ℝ) = Real.exp 0 := (Real.exp_zero).symm
      _ ≤ Real.exp (-(β * J)) := Real.exp_le_exp.mpr h0
  have hss : Real.sqrt (Real.exp (-(β * J)) - 1)
        * Real.sqrt (Real.exp (-(β * J)) - 1)
      = Real.exp (-(β * J)) - 1 :=
    Real.mul_self_sqrt (by linarith)
  have hfac : ∀ x : Fin (m + m) → Fin 2, couplingFactor J seamProd β x =
      ∑ k : Fin 2, (fun (k : Fin 2) (a : Fin m → Fin 2) =>
          if k = (0 : Fin 2) then (1 : ℝ)
          else Real.sqrt (Real.exp (-(β * J)) - 1) * halfLast a) k (seamLeft x) *
        (fun (k : Fin 2) (a : Fin m → Fin 2) =>
          if k = (0 : Fin 2) then (1 : ℝ)
          else Real.sqrt (Real.exp (-(β * J)) - 1) * halfLast a)
          k (seamReflHalf x) := by
    intro x
    unfold couplingFactor
    rw [h17 x, Fin.sum_univ_two]
    change 1 + (Real.exp (-(β * J)) - 1) * seamProd x
      = 1 * 1 + (Real.sqrt (Real.exp (-(β * J)) - 1) * halfLast (seamLeft x)) *
          (Real.sqrt (Real.exp (-(β * J)) - 1) * halfLast (seamReflHalf x))
    rw [h15 x]
    have hprod : (Real.sqrt (Real.exp (-(β * J)) - 1) * halfLast (seamLeft x)) *
          (Real.sqrt (Real.exp (-(β * J)) - 1) * halfLast (seamReflHalf x))
        = (Real.sqrt (Real.exp (-(β * J)) - 1)
            * Real.sqrt (Real.exp (-(β * J)) - 1)) *
            (halfLast (seamLeft x) * halfLast (seamReflHalf x)) := by ring
    rw [hprod, hss]
    ring
  unfold coupledPairing
  rw [coupledForm_eq_of_sep J seamProd τ β f f 2
    (fun (k : Fin 2) (a : Fin m → Fin 2) => if k = (0 : Fin 2) then (1 : ℝ)
      else Real.sqrt (Real.exp (-(β * J)) - 1) * halfLast a) hfac]
  apply div_nonneg _ (le_of_lt (partSum_pos _ _))
  apply Finset.sum_nonneg
  intro k _
  exact mul_self_nonneg _

/-! ## §C — `seamProd` membership in the separable class -/

/-- The seam feature is nonnegative: it is an indicator. -/
theorem halfLast_nonneg (a : Fin m → Fin 2) : 0 ≤ halfLast a := by
  have hftc : ∀ j : Fin 2, 0 ≤ ftcInd j := by
    intro j
    unfold ftcInd
    split <;> norm_num
  by_cases hm : 0 < m
  · unfold halfLast
    rw [dif_pos hm]
    exact hftc _
  · unfold halfLast
    rw [dif_neg hm]

/-- The seam feature is idempotent: it is `0` or `1`, so it is
its own square. -/
theorem halfLast_mul_self (a : Fin m → Fin 2) :
    halfLast a * halfLast a = halfLast a := by
  by_cases hm : 0 < m
  · unfold halfLast
    rw [dif_pos hm]
    exact ftcInd_mul_self _
  · unfold halfLast
    rw [dif_neg hm]
    simp

/-- **`seamProd` is the product of the two seam features**: the
left half's last link and the reflected half's last link — which
is the right half's first link, the two links adjacent across the
seam. At `m = 0` both sides are `0`. -/
theorem seamProd_eq_halfLast (x : Fin (m + m) → Fin 2) :
    seamProd x = halfLast (seamLeft x) * halfLast (seamReflHalf x) := by
  by_cases hm : 0 < m
  · have hR : seamReflHalf x ⟨m - 1, by omega⟩ = seamRight x ⟨0, hm⟩ := by
      show x ⟨m + m - 1 - (m - 1), by omega⟩ = x (Fin.natAdd m ⟨0, hm⟩)
      congr 1
      apply Fin.ext
      show m + m - 1 - (m - 1) = m + 0
      omega
    unfold seamProd halfLast
    rw [dif_pos hm, dif_pos hm, dif_pos hm, hR]
  · have e1 : seamProd x = 0 := by
      unfold seamProd
      exact dif_neg hm
    have e2 : halfLast (seamLeft x) = 0 := by
      unfold halfLast
      exact dif_neg hm
    rw [e1, e2]
    simp

/-- `seamProd` takes only the values `0` and `1`: it is a product
of two indicators. -/
theorem seamProd_zero_or_one (x : Fin (m + m) → Fin 2) :
    seamProd x = 0 ∨ seamProd x = 1 := by
  have h01 : ∀ a : Fin m → Fin 2, halfLast a = 0 ∨ halfLast a = 1 := by
    intro a
    by_cases hm : 0 < m
    · have hftc : ∀ j : Fin 2, ftcInd j = 0 ∨ ftcInd j = 1 := by
        intro j
        unfold ftcInd
        split
        · exact Or.inr rfl
        · exact Or.inl rfl
      unfold halfLast
      rw [dif_pos hm]
      exact hftc _
    · unfold halfLast
      rw [dif_neg hm]
      exact Or.inl rfl
  rw [seamProd_eq_halfLast]
  rcases h01 (seamLeft x) with hL | hL <;>
    rcases h01 (seamReflHalf x) with hR | hR <;> simp [hL, hR]

/-- **The `seamProd` factor, linearized**: since `seamProd` is
`0` or `1`, its exponential factor is affine in it:
`exp (-(β * (J * seamProd x))) = 1 + (exp (-(β * J)) - 1) *
seamProd x`. -/
theorem exp_seamProd_factor (J β : ℝ) (x : Fin (m + m) → Fin 2) :
    Real.exp (-(β * (J * seamProd x))) =
      1 + (Real.exp (-(β * J)) - 1) * seamProd x := by
  rcases seamProd_zero_or_one x with h | h
  · rw [h]
    simp
  · rw [h]
    have e : (1 : ℝ) + (Real.exp (-(β * J)) - 1) * 1
        = Real.exp (-(β * J)) := by ring
    rw [e]
    congr 1
    ring

/-- **Inward membership**: on the half-plane `β * J ≤ 0`,
`seamProd` is in the separable class — the two-feature expansion
with features `1` and `sqrt (exp (-(β * J)) - 1) * halfLast`
(the square root is real exactly on this half-plane). -/
theorem sepFactor_seamProd_of_nonpos (J β : ℝ) (h : β * J ≤ 0) :
    SepFactor (m := m) seamProd β J := by
  have hexp1 : (1 : ℝ) ≤ Real.exp (-(β * J)) := by
    have h0 : (0 : ℝ) ≤ -(β * J) := by linarith
    calc (1 : ℝ) = Real.exp 0 := (Real.exp_zero).symm
      _ ≤ Real.exp (-(β * J)) := Real.exp_le_exp.mpr h0
  have hss : Real.sqrt (Real.exp (-(β * J)) - 1)
        * Real.sqrt (Real.exp (-(β * J)) - 1)
      = Real.exp (-(β * J)) - 1 :=
    Real.mul_self_sqrt (by linarith)
  refine ⟨2, fun k a => if k = 0 then (1 : ℝ)
      else Real.sqrt (Real.exp (-(β * J)) - 1) * halfLast a, ?_, ?_⟩
  · intro k a
    show (0 : ℝ) ≤ if k = 0 then (1 : ℝ)
      else Real.sqrt (Real.exp (-(β * J)) - 1) * halfLast a
    by_cases hk : k = 0
    · rw [if_pos hk]
      exact zero_le_one
    · rw [if_neg hk]
      exact mul_nonneg (Real.sqrt_nonneg _) (halfLast_nonneg a)
  · intro x
    rw [exp_seamProd_factor, Fin.sum_univ_two]
    change 1 + (Real.exp (-(β * J)) - 1) * seamProd x
      = 1 * 1 + (Real.sqrt (Real.exp (-(β * J)) - 1) * halfLast (seamLeft x)) *
          (Real.sqrt (Real.exp (-(β * J)) - 1) * halfLast (seamReflHalf x))
    rw [seamProd_eq_halfLast]
    have hprod : (Real.sqrt (Real.exp (-(β * J)) - 1) * halfLast (seamLeft x)) *
          (Real.sqrt (Real.exp (-(β * J)) - 1) * halfLast (seamReflHalf x))
        = (Real.sqrt (Real.exp (-(β * J)) - 1)
            * Real.sqrt (Real.exp (-(β * J)) - 1)) *
            (halfLast (seamLeft x) * halfLast (seamReflHalf x)) := by ring
    rw [hprod, hss]
    ring

/-! ## §D — non-membership off the half-plane -/

/-- **The Gram constraint on the class**: for any readout in the
separable class, the factor values at two witness halves and
their cross-term form a positive semidefinite 2×2 Gram matrix —
Cauchy–Schwarz (`Finset.sum_mul_sq_le_sq_mul_sq`) on the feature
sums. The witnesses are assembled by `Fin.append`: the diagonal
witnesses read a half against its own mirror, the cross witness
reads `a₀` against the mirror of `a₁`. -/
theorem sepFactor_cauchy_schwarz (c : (Fin (m + m) → Fin 2) → ℝ) (β J : ℝ)
    (hc : SepFactor c β J) (a₀ a₁ : Fin m → Fin 2) :
    (Real.exp (-(β * (J * c (Fin.append a₀ (a₁ ∘ mirrorIdx)))))) ^ 2 ≤
      Real.exp (-(β * (J * c (Fin.append a₀ (a₀ ∘ mirrorIdx))))) *
        Real.exp (-(β * (J * c (Fin.append a₁ (a₁ ∘ mirrorIdx))))) := by
  obtain ⟨K, A, _hA, hfac⟩ := hc
  have hcomp : ∀ b : Fin m → Fin 2, (b ∘ mirrorIdx) ∘ mirrorIdx = b := by
    intro b
    funext j
    exact congrArg b (mirrorIdx_involutive j)
  have e00 : Real.exp (-(β * (J * c (Fin.append a₀ (a₀ ∘ mirrorIdx)))))
      = ∑ k, (A k a₀) ^ 2 := by
    rw [hfac, seamLeft_append, seamReflHalf_append, hcomp]
    exact Finset.sum_congr rfl (fun k _ => (pow_two _).symm)
  have e11 : Real.exp (-(β * (J * c (Fin.append a₁ (a₁ ∘ mirrorIdx)))))
      = ∑ k, (A k a₁) ^ 2 := by
    rw [hfac, seamLeft_append, seamReflHalf_append, hcomp]
    exact Finset.sum_congr rfl (fun k _ => (pow_two _).symm)
  have e01 : Real.exp (-(β * (J * c (Fin.append a₀ (a₁ ∘ mirrorIdx)))))
      = ∑ k, A k a₀ * A k a₁ := by
    rw [hfac, seamLeft_append, seamReflHalf_append, hcomp]
  rw [e01, e00, e11]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k => A k a₀) (fun k => A k a₁)

/-- **Outward non-membership of `seamProd`**: at `m ≥ 1`, off the
half-plane (`0 < β * J`), `seamProd` is NOT in the separable
class. Witnesses: the zero half and the all-active half — at the
three assembled configurations `seamProd` reads `0`, `0`, `1`, so
the Gram constraint would force `1 ≤ exp (-(β * J))`, i.e.
`β * J ≤ 0`. Together with `sepFactor_seamProd_of_nonpos`,
membership of `seamProd` is decided both ways: in iff
`β * J ≤ 0` (outward at `m ≥ 1`). -/
theorem not_sepFactor_seamProd (hm : 1 ≤ m) (J β : ℝ) (h : 0 < β * J) :
    ¬ SepFactor (m := m) seamProd β J := by
  intro hc
  have hm0 : 0 < m := hm
  have hL0 : halfLast (fun _ : Fin m => (0 : Fin 2)) = 0 := by
    unfold halfLast
    rw [dif_pos hm0]
    show (if (0 : Fin 2) = 1 then (1 : ℝ) else 0) = 0
    exact if_neg (by decide)
  have hL1 : halfLast (fun _ : Fin m => (1 : Fin 2)) = 1 := by
    unfold halfLast
    rw [dif_pos hm0]
    show (if (1 : Fin 2) = 1 then (1 : ℝ) else 0) = 1
    exact if_pos rfl
  have hcomp : ∀ b : Fin m → Fin 2, (b ∘ mirrorIdx) ∘ mirrorIdx = b := by
    intro b
    funext j
    exact congrArg b (mirrorIdx_involutive j)
  have s01 : seamProd (Fin.append (fun _ : Fin m => (0 : Fin 2))
      ((fun _ : Fin m => (1 : Fin 2)) ∘ mirrorIdx)) = 0 := by
    rw [seamProd_eq_halfLast, seamLeft_append, hL0]
    exact zero_mul _
  have s00 : seamProd (Fin.append (fun _ : Fin m => (0 : Fin 2))
      ((fun _ : Fin m => (0 : Fin 2)) ∘ mirrorIdx)) = 0 := by
    rw [seamProd_eq_halfLast, seamLeft_append, hL0]
    exact zero_mul _
  have s11 : seamProd (Fin.append (fun _ : Fin m => (1 : Fin 2))
      ((fun _ : Fin m => (1 : Fin 2)) ∘ mirrorIdx)) = 1 := by
    rw [seamProd_eq_halfLast, seamLeft_append, seamReflHalf_append, hcomp, hL1]
    exact one_mul _
  have hCS := sepFactor_cauchy_schwarz seamProd β J hc
    (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2))
  rw [s01, s00, s11] at hCS
  have e1 : Real.exp (-(β * (J * (0 : ℝ)))) = 1 := by simp
  have e2 : Real.exp (-(β * (J * (1 : ℝ)))) = Real.exp (-(β * J)) := by
    congr 1
    ring
  rw [e1, e2] at hCS
  simp only [one_pow, one_mul] at hCS
  have hge : (0 : ℝ) ≤ -(β * J) := by
    by_contra hc'
    push_neg at hc'
    have hlt : Real.exp (-(β * J)) < Real.exp 0 := Real.exp_strictMono hc'
    rw [Real.exp_zero] at hlt
    linarith
  linarith

/-- **Outward non-membership of `seamAll`**: at `m ≥ 1`, off the
half-plane (`0 < β * J`), `seamAll` is NOT in the separable
class. Witnesses: the zero half (activeCount `0`) and the
single-active half (activeCount `1`) — at the three assembled
configurations `seamAll` reads `0`, `0`, `1` (it is the product
`i * j` of the two witness counts), and the Gram constraint
closes as for `seamProd`. The INWARD direction for `seamAll` is
recorded OPEN on this module's face: no closed-form
same-function feature map is known, and none is invented here. -/
theorem not_sepFactor_seamAll (hm : 1 ≤ m) (J β : ℝ) (h : 0 < β * J) :
    ¬ SepFactor (m := m) seamAll β J := by
  intro hc
  have key : ∀ b : Fin m → Fin 2, activeCount (b ∘ mirrorIdx) = activeCount b := by
    intro b
    have hmir := tubeEnergy_comp_mirror (1 : ℝ) b
    unfold tubeEnergy at hmir
    simpa using hmir
  have ha0 : activeCount (fun _ : Fin m => (0 : Fin 2)) = 0 := by
    unfold activeCount
    simp
  have ha1 : activeCount (fun j : Fin m => if j = ⟨0, hm⟩ then (1 : Fin 2) else 0)
      = 1 := by
    unfold activeCount
    rw [Finset.sum_eq_single ⟨0, hm⟩]
    · show (if (if (⟨0, hm⟩ : Fin m) = ⟨0, hm⟩ then (1 : Fin 2) else 0) = 1
        then (1 : ℝ) else 0) = 1
      rw [if_pos rfl, if_pos rfl]
    · intro b _ hb
      show (if (if b = ⟨0, hm⟩ then (1 : Fin 2) else 0) = 1
        then (1 : ℝ) else 0) = 0
      rw [if_neg hb]
      exact if_neg (by decide)
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  have s01 : seamAll (Fin.append (fun _ : Fin m => (0 : Fin 2))
      ((fun j : Fin m => if j = ⟨0, hm⟩ then (1 : Fin 2) else 0)
        ∘ mirrorIdx)) = 0 := by
    unfold seamAll
    rw [seamLeft_append, ha0]
    exact zero_mul _
  have s00 : seamAll (Fin.append (fun _ : Fin m => (0 : Fin 2))
      ((fun _ : Fin m => (0 : Fin 2)) ∘ mirrorIdx)) = 0 := by
    unfold seamAll
    rw [seamLeft_append, ha0]
    exact zero_mul _
  have s11 : seamAll (Fin.append (fun j : Fin m => if j = ⟨0, hm⟩ then (1 : Fin 2) else 0)
      ((fun j : Fin m => if j = ⟨0, hm⟩ then (1 : Fin 2) else 0)
        ∘ mirrorIdx)) = 1 := by
    unfold seamAll
    rw [seamLeft_append, seamRight_append, key, ha1]
    exact one_mul _
  have hCS := sepFactor_cauchy_schwarz seamAll β J hc
    (fun _ => (0 : Fin 2)) (fun j => if j = ⟨0, hm⟩ then (1 : Fin 2) else 0)
  rw [s01, s00, s11] at hCS
  have e1 : Real.exp (-(β * (J * (0 : ℝ)))) = 1 := by simp
  have e2 : Real.exp (-(β * (J * (1 : ℝ)))) = Real.exp (-(β * J)) := by
    congr 1
    ring
  rw [e1, e2] at hCS
  simp only [one_pow, one_mul] at hCS
  have hge : (0 : ℝ) ≤ -(β * J) := by
    by_contra hc'
    push_neg at hc'
    have hlt : Real.exp (-(β * J)) < Real.exp 0 := Real.exp_strictMono hc'
    rw [Real.exp_zero] at hlt
    linarith
  linarith

end ThetLogos.CrossSeamCouplingPin
