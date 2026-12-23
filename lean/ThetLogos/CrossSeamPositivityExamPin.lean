/-
# CrossSeamPositivityExamPin — the positivity exam at the seat m = 1

**Lane grade only — built in an isolated worktree, not integrated, not
in the census. NO CLAIM. Dials 1/4, moved 0.**

**X-3 of the cross-seam interaction line.** X-1 (ledger 478,
`CrossSeamInteractionSeatPin`) built the coupled seat: F2's
`tubeEnergy` plus the interaction term `J * c x`, with the canonical
seam-local readout `seamProd` and the contrast family `seamAll`.
X-2 (ledger 480, `CrossSeamCouplingPin`) proved the ratio identity
and the separable class: `seamProd` is in the class iff `β * J ≤ 0`,
and positivity of the canonically coupled pairing holds on that
half-plane (`coupledPairing_seamProd_nonneg`). What X-2 did NOT do
is produce a negative pairing anywhere off the half-plane, and it
left `seamAll`'s inward class question open. This brick is the
line's exam: it computes the coupled pairing EXACTLY at the derived
seat and reads the verdict off the computation.

THE SEAT (chair X-C4, derived, not chosen): `m = 1` — the smallest
`m` with a genuine seam (a seam-adjacent pair exists iff `m ≥ 1`),
and both coupling families are nonconstant there (each takes the
values `0` and `1` at `m = 1`). Every statement below is at
`m := 1`. The exam observable is the general two-value observable
on halves `Fin 1 → Fin 2`: `examF u v`, which is `v` on the
all-active half and `u` on every other half; declaration 5
(`f_eq_examF`) shows EVERY observable on the seat's halves is of
this form, so the exam's iff (declarations 15, 19) really is over
ALL observables, not a chosen subclass.

**K-SEAM-NEGATIVE FIRES AT THIS BRICK, AT FULL VOLUME.** The
coupled pairing at the seat is the explicit ratio of declaration
10, whose numerator is the quadratic form with matrix
`[[1, e^{-βτ}], [e^{-βτ}, e^{-β(2τ+J)}]]`. Its determinant
condition is `e^{-β(2τ+J)} ≥ e^{-2βτ}`, i.e. `β * J ≤ 0` —
τ-independent. The moment `β * J > 0`, positivity FAILS: the
displayed witness observable `examWitness τ β J = examF 1
(-e^{β(τ+J)})` makes the numerator exactly `1 - e^{βJ} < 0` at
every `τ`, so the pairing is strictly negative (declaration 16),
with the fully concrete standing counterexample at `τ = 0`,
`β = 1`, `J = 1` packaged as declaration 17, and the same verdict
for the contrast family `seamAll` as declaration 20. Positivity
of the coupled pairing does NOT survive coupling off the
half-plane, at the smallest seat, for both families, at every τ.

**THE BOUNDARY IS THE PRODUCT (chair X-C6).** At the seat,
positivity for all observables holds IFF `β * J ≤ 0`, exactly,
τ-independently — for the canonical family (declaration 15) and
for the contrast family (declaration 19). X-2's sufficient class
boundary is thereby SHARP at the exam seat: the class captured
the truth here. The boundary is a condition on the product
`β * J` alone — neither factor's sign separately decides anything.

LEDGER 475 STANDS UNTOUCHED: its pairing is the `J = 0` slice of
this computation, recovered in the coupled computation's own
terms — at `J = 0` the exam numerator is a perfect square
(declaration 12) and the exam pairing is exactly the square of
475's half-chain Gibbs expectation (declarations 9, 13).
K-SEAM-EXAM-SWAP DOES NOT FIRE: the exam's seat, families, and
observable are the scope's derived ones; the pairing is computed
from the landed definitions (`coupledPairing`, `coupledEnergy`,
`seamProd`, `seamAll`, 475's `halfObs` / `seamReflect`) — no
hand-built substitute anywhere; the witness is a displayed
function of `(τ, β, J)`, not a chosen number. K-SEAM-COSTUME
re-examined: no domain was shrunk to reach the verdict — the iff
is over ALL `f`, ALL `τ`, `β`, `J` at the seat; no sign or range
restriction appears in any definition or statement here.
`seamAll`'s SepFactor membership at general `m` remains the one
open item, named as such: its exam question is decided here
(declarations 18–20, via the seat coincidence
`seamAll = seamProd` at `m = 1`, declaration 6 — a one-link half's
`activeCount` is its `ftcInd`); its class question at general `m`
is not this brick's. `β` is an INPUT throughout, never valued or
derived (K-MASSGIBBS-SPLIT); `J` and `τ` carry the same discipline
(K-FT-VALUE).

**FACE STATEMENT, ON THE FACE: this is a FINITE analogue only.
The verdict is a property of the finite coupled weight at the
seat `m = 1` only (chair X-C8). It is NOT Osterwalder–Schrader
reflection positivity, constructs no Hilbert space, performs no
reconstruction, and implies nothing about any continuum theory.
NO CLAIM. Dials 1/4, moved 0.**

FENCES: Gibbs/KMS is the only second-law language; entropy a
bookkeeper, never an author; no arrow of time. K-TST-STRING stays
ARMED — this chain is not a TST string. K-TST-MATTER stays ARMED —
no total here is a mass. FRONTIER: `seamAll`'s SepFactor
membership at general `m`; the continuum OS statement itself —
neither is in this file.
-/

import Mathlib.Tactic
import ThetLogos.CrossSeamCouplingPin

open Finset
open ThetLogos.ModularVariance
open ThetLogos.FiniteReflectionPositivityPin
open ThetLogos.CrossSeamInteractionSeatPin
open ThetLogos.CrossSeamCouplingPin

namespace ThetLogos.CrossSeamPositivityExamPin

/-! ## §0 — the exam observable and the witness -/

/-- **The exam observable**: the general two-value observable on
the seat's halves `Fin 1 → Fin 2` — value `v` on the all-active
half, value `u` on every other half. By `f_eq_examF` every
observable on these halves is of this form. -/
def examF (u v : ℝ) : (Fin 1 → Fin 2) → ℝ :=
  fun a => if a = (fun _ => 1) then v else u

/-- **The exam witness**: the displayed observable
`examF 1 (-exp (β * (τ + J)))`. At `β * J > 0` its coupled
pairing numerator is exactly `1 - exp (β * J) < 0`
(`coupledPairing_examWitness_neg`). A displayed function of
`(τ, β, J)` — no chosen numbers anywhere. -/
noncomputable def examWitness (τ β J : ℝ) : (Fin 1 → Fin 2) → ℝ :=
  examF 1 (-Real.exp (β * (τ + J)))

/-- The exam observable on the inactive half is `u`. -/
theorem examF_zero (u v : ℝ) : examF u v (fun _ => 0) = u :=
  if_neg (fun h => (by decide : ¬ ((0 : Fin 2) = 1)) (congrFun h 0))

/-- The exam observable on the all-active half is `v`. -/
theorem examF_one (u v : ℝ) : examF u v (fun _ => 1) = v :=
  if_pos rfl

/-- **Every observable on the seat's halves is an exam
observable**: a half `Fin 1 → Fin 2` is determined by its single
link, so `f` is `examF` of its two values. The exam's iff is
therefore over ALL observables. -/
theorem f_eq_examF (f : (Fin 1 → Fin 2) → ℝ) :
    f = examF (f (fun _ => 0)) (f (fun _ => 1)) := by
  funext a
  have ha : a = fun _ => a 0 := by
    funext j
    have hj : j = 0 := by
      apply Fin.ext
      have h := j.isLt
      simp only [Fin.val_zero]
      omega
    rw [hj]
  show f a = if a = (fun _ => (1 : Fin 2)) then f (fun _ => 1)
    else f (fun _ => 0)
  by_cases h1 : a 0 = 1
  · have ha1 : a = fun _ => (1 : Fin 2) := by
      rw [ha]
      funext j
      exact h1
    rw [if_pos ha1, ha1]
  · have h0 : a 0 = 0 := by
      rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) (a 0) with h | h
      · exact h
      · exact absurd h h1
    have ha0 : a = fun _ => (0 : Fin 2) := by
      rw [ha]
      funext j
      exact h0
    have hne : a ≠ fun _ => (1 : Fin 2) := by
      intro h
      have h2 : a 0 = 1 := congrFun h 0
      exact h1 h2
    rw [if_neg hne, ha0]

/-! ## §1 — the two families coincide at the seat -/

/-- **At `m = 1` the two coupling families COINCIDE**: a one-link
half's `activeCount` is its `ftcInd`, so the all-cross-pairs
product `seamAll` is the seam-local product `seamProd`. The
contrast family's exam verdicts follow from the same computation
(declarations 18–20). -/
theorem seamAll_eq_seamProd_at_one :
    (seamAll (m := 1)) = (seamProd (m := 1)) := by
  funext x
  have key : ∀ a : Fin 1 → Fin 2, activeCount a = ftcInd (a 0) := by
    intro a
    show (∑ i, (if a i = 1 then (1 : ℝ) else 0))
      = (if a 0 = 1 then (1 : ℝ) else 0)
    exact Fin.sum_univ_one _
  show seamAll x = seamProd x
  unfold seamAll seamProd
  rw [dif_pos (show (0 : ℕ) < 1 by norm_num), key, key]
  congr 1 <;> congr 1 <;> exact Fin.ext rfl

/-! ## §2 — the exam computation -/

/-- **The exam numerator**: the coupled pairing's unnormalized
numerator at the seat, summed over the four configurations, is
the quadratic form `u² + 2 e^{-βτ} (u v) + e^{-β(2τ+J)} v²`.
Route: 475's chain split, the two-element sums over halves, and
the per-configuration energy `(a + b) τ + J (a b)` in indicators. -/
theorem coupledPairing_exam_num (J τ β : ℝ) (u v : ℝ) :
    (∑ x, (halfObs (examF u v) x * halfObs (examF u v) (seamReflect x)) *
        Real.exp (-(β * coupledEnergy J seamProd τ x))) =
      u^2 + 2 * Real.exp (-(β * τ)) * (u * v) +
        Real.exp (-(β * (2 * τ + J))) * v^2 := by
  have hhalf : ∀ H : (Fin 1 → Fin 2) → ℝ,
      (∑ a, H a) = H (fun _ => 0) + H (fun _ => 1) := by
    intro H
    have h1 : (∑ a, H a) = ∑ j : Fin 2, H (fun _ => j) :=
      (Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)).symm H).symm
    rw [h1, Fin.sum_univ_two]
  have hsum : ∀ G : (Fin (1 + 1) → Fin 2) → ℝ,
      (∑ x, G x) = ∑ a : Fin 1 → Fin 2, ∑ b : Fin 1 → Fin 2,
        G (Fin.append a b) := by
    intro G
    have h1 : (∑ x, G x)
        = ∑ p : (Fin 1 → Fin 2) × (Fin 1 → Fin 2),
            G ((chainSplitEquiv (m := 1)).symm p) :=
      (Equiv.sum_comp (chainSplitEquiv (m := 1)).symm G).symm
    rw [h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    rw [chainSplitEquiv_symm_apply]
  have hRH : ∀ a b : Fin 1 → Fin 2, seamReflHalf (Fin.append a b) = b := by
    intro a b
    rw [seamReflHalf_append]
    funext j
    have hj : j = 0 := by
      apply Fin.ext
      have h := j.isLt
      simp only [Fin.val_zero]
      omega
    rw [hj]
    show b (mirrorIdx 0) = b 0
    congr 1
  have hhl : ∀ p : Fin 2, halfLast (fun _ : Fin 1 => p) = ftcInd p := by
    intro p
    unfold halfLast
    rw [dif_pos (show (0 : ℕ) < 1 by norm_num)]
  have hte1 : ∀ p : Fin 2,
      tubeEnergy τ (fun _ : Fin 1 => p) = τ * ftcInd p := by
    intro p
    unfold tubeEnergy activeCount ftcInd
    rw [Fin.sum_univ_one]
  have henergy : ∀ p q : Fin 2,
      coupledEnergy J seamProd τ (Fin.append (fun _ : Fin 1 => p) (fun _ : Fin 1 => q))
        = τ * (ftcInd p + ftcInd q) + J * (ftcInd p * ftcInd q) := by
    intro p q
    have hsp : seamProd (Fin.append (fun _ : Fin 1 => p) (fun _ : Fin 1 => q))
        = ftcInd p * ftcInd q := by
      rw [seamProd_eq_halfLast, seamLeft_append, hRH, hhl, hhl]
    have hte : tubeEnergy τ (Fin.append (fun _ : Fin 1 => p) (fun _ : Fin 1 => q))
        = τ * (ftcInd p + ftcInd q) := by
      rw [tubeEnergy_split, seamLeft_append, seamRight_append, hte1, hte1]
      ring
    show tubeEnergy τ (Fin.append (fun _ : Fin 1 => p) (fun _ : Fin 1 => q))
        + J * seamProd (Fin.append (fun _ : Fin 1 => p) (fun _ : Fin 1 => q)) = _
    rw [hte, hsp]
  have hobs : ∀ p : Fin 2,
      examF u v (fun _ => p) = if p = 1 then v else u := by
    intro p
    by_cases hp : p = 1
    · subst hp
      show (if (fun _ => (1 : Fin 2)) = (fun _ => 1) then v else u)
        = if (1 : Fin 2) = 1 then v else u
      rw [if_pos rfl, if_pos rfl]
    · show (if (fun _ => p) = (fun _ => (1 : Fin 2)) then v else u)
        = if p = 1 then v else u
      rw [if_neg hp, if_neg (fun h => hp (congrFun h 0))]
  have hpair : ∀ p q : Fin 2,
      (halfObs (examF u v) (Fin.append (fun _ : Fin 1 => p) (fun _ : Fin 1 => q)) *
        halfObs (examF u v)
          (seamReflect (Fin.append (fun _ : Fin 1 => p) (fun _ : Fin 1 => q)))) *
        Real.exp (-(β * coupledEnergy J seamProd τ
          (Fin.append (fun _ : Fin 1 => p) (fun _ : Fin 1 => q))))
        = (if p = 1 then v else u) * (if q = 1 then v else u) *
          Real.exp (-(β * (τ * (ftcInd p + ftcInd q)
            + J * (ftcInd p * ftcInd q)))) := by
    intro p q
    have e1 : halfObs (examF u v) (Fin.append (fun _ : Fin 1 => p) (fun _ : Fin 1 => q))
        = if p = 1 then v else u := by
      show examF u v (seamLeft (Fin.append (fun _ : Fin 1 => p) (fun _ : Fin 1 => q))) = _
      rw [seamLeft_append]
      exact hobs p
    have e2 : halfObs (examF u v)
          (seamReflect (Fin.append (fun _ : Fin 1 => p) (fun _ : Fin 1 => q)))
        = if q = 1 then v else u := by
      rw [halfObs_seamReflect, hRH]
      exact hobs q
    rw [e1, e2, henergy p q]
  have hfi0 : ftcInd (0 : Fin 2) = 0 := if_neg (by decide)
  have hfi1 : ftcInd (1 : Fin 2) = 1 := if_pos rfl
  calc (∑ x : Fin (1 + 1) → Fin 2,
        (halfObs (examF u v) x * halfObs (examF u v) (seamReflect x)) *
          Real.exp (-(β * coupledEnergy J seamProd τ x)))
      = ∑ a : Fin 1 → Fin 2, ∑ b : Fin 1 → Fin 2,
          (halfObs (examF u v) (Fin.append a b) *
            halfObs (examF u v) (seamReflect (Fin.append a b))) *
            Real.exp (-(β * coupledEnergy J seamProd τ
              (Fin.append a b))) := hsum _
    _ = u^2 + 2 * Real.exp (-(β * τ)) * (u * v) +
          Real.exp (-(β * (2 * τ + J))) * v^2 := by
        simp only [hhalf]
        rw [hpair, hpair, hpair, hpair, hfi0, hfi1,
          if_neg (show ¬ ((0 : Fin 2) = 1) by decide),
          if_pos (show ((1 : Fin 2) = 1) from rfl)]
        simp only [mul_zero, mul_one, zero_mul, one_mul, add_zero,
          zero_add, neg_zero, Real.exp_zero]
        ring_nf

/-- **The exam denominator**: the coupled partition sum at the
seat is `1 + 2 e^{-βτ} + e^{-β(2τ+J)}` — the same four
configurations, weights only. -/
theorem coupledPairing_exam_den (J τ β : ℝ) :
    partSum (coupledEnergy (m := 1) J seamProd τ) β =
      1 + 2 * Real.exp (-(β * τ)) + Real.exp (-(β * (2 * τ + J))) := by
  have hhalf : ∀ H : (Fin 1 → Fin 2) → ℝ,
      (∑ a, H a) = H (fun _ => 0) + H (fun _ => 1) := by
    intro H
    have h1 : (∑ a, H a) = ∑ j : Fin 2, H (fun _ => j) :=
      (Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)).symm H).symm
    rw [h1, Fin.sum_univ_two]
  have hsum : ∀ G : (Fin (1 + 1) → Fin 2) → ℝ,
      (∑ x, G x) = ∑ a : Fin 1 → Fin 2, ∑ b : Fin 1 → Fin 2,
        G (Fin.append a b) := by
    intro G
    have h1 : (∑ x, G x)
        = ∑ p : (Fin 1 → Fin 2) × (Fin 1 → Fin 2),
            G ((chainSplitEquiv (m := 1)).symm p) :=
      (Equiv.sum_comp (chainSplitEquiv (m := 1)).symm G).symm
    rw [h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    rw [chainSplitEquiv_symm_apply]
  have hRH : ∀ a b : Fin 1 → Fin 2, seamReflHalf (Fin.append a b) = b := by
    intro a b
    rw [seamReflHalf_append]
    funext j
    have hj : j = 0 := by
      apply Fin.ext
      have h := j.isLt
      simp only [Fin.val_zero]
      omega
    rw [hj]
    show b (mirrorIdx 0) = b 0
    congr 1
  have hhl : ∀ p : Fin 2, halfLast (fun _ : Fin 1 => p) = ftcInd p := by
    intro p
    unfold halfLast
    rw [dif_pos (show (0 : ℕ) < 1 by norm_num)]
  have hte1 : ∀ p : Fin 2,
      tubeEnergy τ (fun _ : Fin 1 => p) = τ * ftcInd p := by
    intro p
    unfold tubeEnergy activeCount ftcInd
    rw [Fin.sum_univ_one]
  have henergy : ∀ p q : Fin 2,
      coupledEnergy J seamProd τ (Fin.append (fun _ : Fin 1 => p) (fun _ : Fin 1 => q))
        = τ * (ftcInd p + ftcInd q) + J * (ftcInd p * ftcInd q) := by
    intro p q
    have hsp : seamProd (Fin.append (fun _ : Fin 1 => p) (fun _ : Fin 1 => q))
        = ftcInd p * ftcInd q := by
      rw [seamProd_eq_halfLast, seamLeft_append, hRH, hhl, hhl]
    have hte : tubeEnergy τ (Fin.append (fun _ : Fin 1 => p) (fun _ : Fin 1 => q))
        = τ * (ftcInd p + ftcInd q) := by
      rw [tubeEnergy_split, seamLeft_append, seamRight_append, hte1, hte1]
      ring
    show tubeEnergy τ (Fin.append (fun _ : Fin 1 => p) (fun _ : Fin 1 => q))
        + J * seamProd (Fin.append (fun _ : Fin 1 => p) (fun _ : Fin 1 => q)) = _
    rw [hte, hsp]
  have hpair : ∀ p q : Fin 2,
      Real.exp (-(β * coupledEnergy J seamProd τ
          (Fin.append (fun _ : Fin 1 => p) (fun _ : Fin 1 => q))))
        = Real.exp (-(β * (τ * (ftcInd p + ftcInd q)
            + J * (ftcInd p * ftcInd q)))) :=
    fun p q => by rw [henergy p q]
  have hfi0 : ftcInd (0 : Fin 2) = 0 := if_neg (by decide)
  have hfi1 : ftcInd (1 : Fin 2) = 1 := if_pos rfl
  show (∑ x : Fin (1 + 1) → Fin 2,
      Real.exp (-(β * coupledEnergy J seamProd τ x))) = _
  calc (∑ x : Fin (1 + 1) → Fin 2,
        Real.exp (-(β * coupledEnergy J seamProd τ x)))
      = ∑ a : Fin 1 → Fin 2, ∑ b : Fin 1 → Fin 2,
          Real.exp (-(β * coupledEnergy J seamProd τ
            (Fin.append a b))) := hsum _
    _ = (Real.exp (-(β * (τ * (ftcInd 0 + ftcInd 0)
            + J * (ftcInd 0 * ftcInd 0)))) +
          Real.exp (-(β * (τ * (ftcInd 0 + ftcInd 1)
            + J * (ftcInd 0 * ftcInd 1))))) +
          (Real.exp (-(β * (τ * (ftcInd 1 + ftcInd 0)
            + J * (ftcInd 1 * ftcInd 0)))) +
          Real.exp (-(β * (τ * (ftcInd 1 + ftcInd 1)
            + J * (ftcInd 1 * ftcInd 1))))) := by
        simp only [hhalf]
        rw [hpair, hpair, hpair, hpair]
    _ = 1 + 2 * Real.exp (-(β * τ)) + Real.exp (-(β * (2 * τ + J))) := by
        rw [hfi0, hfi1]
        simp only [mul_zero, mul_one, zero_mul, one_mul, add_zero,
          zero_add, neg_zero, Real.exp_zero]
        ring_nf

/-- **The half-chain Gibbs expectation at size 1**: 475's
half-expectation of the exam observable, in closed form — the
value whose square the `J = 0` slice recovers (declaration 13). -/
theorem gibbsExpect_half_at_one (τ β : ℝ) (u v : ℝ) :
    gibbsExpect (tubeEnergy τ) β (examF u v) =
      (u + Real.exp (-(β * τ)) * v) / (1 + Real.exp (-(β * τ))) := by
  have hhalf : ∀ H : (Fin 1 → Fin 2) → ℝ,
      (∑ a, H a) = H (fun _ => 0) + H (fun _ => 1) := by
    intro H
    have h1 : (∑ a, H a) = ∑ j : Fin 2, H (fun _ => j) :=
      (Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)).symm H).symm
    rw [h1, Fin.sum_univ_two]
  have ht0 : tubeEnergy τ (fun _ : Fin 1 => (0 : Fin 2)) = 0 := by
    unfold tubeEnergy activeCount
    rw [Fin.sum_univ_one]
    simp
  have ht1 : tubeEnergy τ (fun _ : Fin 1 => (1 : Fin 2)) = τ := by
    unfold tubeEnergy activeCount
    rw [Fin.sum_univ_one]
    simp
  have hnum : (∑ a : Fin 1 → Fin 2,
        examF u v a * Real.exp (-(β * tubeEnergy τ a)))
      = u + Real.exp (-(β * τ)) * v := by
    simp only [hhalf]
    rw [examF_zero, examF_one, ht0, ht1]
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
    ring
  have hden : partSum (tubeEnergy (n := 1) τ) β
      = 1 + Real.exp (-(β * τ)) := by
    show (∑ a : Fin 1 → Fin 2,
        Real.exp (-(β * tubeEnergy τ a))) = _
    simp only [hhalf]
    rw [ht0, ht1]
    simp only [mul_zero, neg_zero, Real.exp_zero]
  rw [gibbsExpect_eq_ratio, hnum, hden]

/-! ## §3 — the exam pairing and its slices -/

/-- **THE EXAM COMPUTATION**: the coupled pairing at the seat is
the explicit ratio — the quadratic form of declaration 7 over the
partition sum of declaration 8. Everything after this is read off
this ratio. -/
theorem coupledPairing_exam (J τ β : ℝ) (u v : ℝ) :
    coupledPairing (m := 1) J seamProd τ β (examF u v) =
      (u^2 + 2 * Real.exp (-(β * τ)) * (u * v) +
          Real.exp (-(β * (2 * τ + J))) * v^2) /
        (1 + 2 * Real.exp (-(β * τ)) + Real.exp (-(β * (2 * τ + J)))) := by
  show gibbsExpect (coupledEnergy (m := 1) J seamProd τ) β
      (fun x => halfObs (examF u v) x
        * halfObs (examF u v) (seamReflect x)) = _
  rw [gibbsExpect_eq_ratio]
  show (∑ x : Fin (1 + 1) → Fin 2,
        (halfObs (examF u v) x * halfObs (examF u v) (seamReflect x)) *
          Real.exp (-(β * coupledEnergy J seamProd τ x))) /
        partSum (coupledEnergy (m := 1) J seamProd τ) β = _
  rw [coupledPairing_exam_num, coupledPairing_exam_den]

/-- The exam denominator is strictly positive — a sum of positive
exponentials in closed form. -/
theorem coupledPairing_exam_den_pos (J τ β : ℝ) :
    0 < 1 + 2 * Real.exp (-(β * τ)) + Real.exp (-(β * (2 * τ + J))) := by
  have h1 := Real.exp_pos (-(β * τ))
  have h2 := Real.exp_pos (-(β * (2 * τ + J)))
  linarith

/-- At `J = 0` the exam numerator is a perfect square — the
algebraic heart of 475's mechanism, inside the coupled
computation. -/
theorem coupledPairing_exam_num_at_zero (τ β : ℝ) (u v : ℝ) :
    u^2 + 2 * Real.exp (-(β * τ)) * (u * v) +
        Real.exp (-(β * (2 * τ + 0))) * v^2 =
      (u + Real.exp (-(β * τ)) * v)^2 := by
  have hexp : Real.exp (-(β * (2 * τ + 0)))
      = Real.exp (-(β * τ)) * Real.exp (-(β * τ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-- **The `J = 0` slice IS 475's seat value**: the coupled
pairing at `J = 0` is the square of declaration 9's half-chain
Gibbs expectation — 475's mechanism, recovered in the coupled
computation's own terms. -/
theorem coupledPairing_exam_at_J_zero (τ β : ℝ) (u v : ℝ) :
    coupledPairing (m := 1) 0 seamProd τ β (examF u v) =
      ((u + Real.exp (-(β * τ)) * v) / (1 + Real.exp (-(β * τ))))^2 := by
  have hden : (1 : ℝ) + 2 * Real.exp (-(β * τ))
        + Real.exp (-(β * (2 * τ + 0)))
      = (1 + Real.exp (-(β * τ)))^2 := by
    have hexp : Real.exp (-(β * (2 * τ + 0)))
        = Real.exp (-(β * τ)) * Real.exp (-(β * τ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  rw [coupledPairing_exam, coupledPairing_exam_num_at_zero, hden,
    div_pow]

/-- The `τ = 0` slice of the exam computation: both links cost
nothing, only the coupling weighs. -/
theorem coupledPairing_exam_at_tau_zero (J β : ℝ) (u v : ℝ) :
    coupledPairing (m := 1) J seamProd 0 β (examF u v) =
      (u^2 + 2 * (u * v) + Real.exp (-(β * J)) * v^2) /
        (3 + Real.exp (-(β * J))) := by
  have eJ : Real.exp (-(β * (2 * (0 : ℝ) + J)))
      = Real.exp (-(β * J)) := by
    congr 1
    ring
  rw [coupledPairing_exam, eJ,
    show (-(β * (0 : ℝ))) = (0 : ℝ) by ring, Real.exp_zero]
  ring_nf

/-! ## §4 — the exam verdicts -/

/-- **THE EXAM VERDICT for the canonical family**: at the seat,
the coupled pairing is nonnegative for ALL observables IFF
`β * J ≤ 0` — exactly, τ-independently. The boundary is the
product (chair X-C6). Forward: the observable
`examF (-e^{-βτ}) 1` forces `e^{-β(2τ+J)} ≥ e^{-2βτ}`, and
`Real.exp_le_exp` reads the boundary off the exponents. Backward:
X-2's `coupledPairing_seamProd_nonneg`. -/
theorem coupledPairing_exam_nonneg_iff (J τ β : ℝ) :
    (∀ f : (Fin 1 → Fin 2) → ℝ,
      0 ≤ coupledPairing (m := 1) J seamProd τ β f) ↔ β * J ≤ 0 := by
  constructor
  · intro h
    have hspec := h (examF (-Real.exp (-(β * τ))) 1)
    rw [coupledPairing_exam] at hspec
    have hden := coupledPairing_exam_den_pos J τ β
    have hnum : (0 : ℝ) ≤ (-Real.exp (-(β * τ)))^2
        + 2 * Real.exp (-(β * τ)) * ((-Real.exp (-(β * τ))) * 1)
        + Real.exp (-(β * (2 * τ + J))) * (1 : ℝ)^2 := by
      by_contra hc
      push_neg at hc
      have hneg : ((-Real.exp (-(β * τ)))^2
          + 2 * Real.exp (-(β * τ)) * ((-Real.exp (-(β * τ))) * 1)
          + Real.exp (-(β * (2 * τ + J))) * (1 : ℝ)^2)
          / (1 + 2 * Real.exp (-(β * τ))
            + Real.exp (-(β * (2 * τ + J)))) < 0 :=
        div_neg_of_neg_of_pos hc hden
      linarith
    have hsq : (Real.exp (-(β * τ)))^2
        = Real.exp (-(β * (2 * τ))) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have hnum2 : Real.exp (-(β * (2 * τ)))
        ≤ Real.exp (-(β * (2 * τ + J))) := by
      have h1 : (-Real.exp (-(β * τ)))^2
          + 2 * Real.exp (-(β * τ)) * ((-Real.exp (-(β * τ))) * 1)
          + Real.exp (-(β * (2 * τ + J))) * (1 : ℝ)^2
          = Real.exp (-(β * (2 * τ + J)))
            - (Real.exp (-(β * τ)))^2 := by ring
      rw [h1, hsq] at hnum
      linarith
    have harg := Real.exp_le_exp.mp hnum2
    have hexpand : β * (2 * τ + J) = β * (2 * τ) + β * J := by ring
    rw [hexpand] at harg
    linarith
  · intro h f
    exact coupledPairing_seamProd_nonneg J τ β f h

/-- **K-SEAM-NEGATIVE FIRES HERE.** At `β * J > 0` the displayed
witness observable has strictly negative coupled pairing, at
every `τ`: its numerator is `1 - e^{βJ} < 0` and the denominator
is positive (declaration 11). Positivity of the coupled pairing
FAILS at the smallest seat the moment `β * J > 0`. -/
theorem coupledPairing_examWitness_neg (J τ β : ℝ) (h : 0 < β * J) :
    coupledPairing (m := 1) J seamProd τ β (examWitness τ β J) < 0 := by
  show coupledPairing (m := 1) J seamProd τ β
    (examF 1 (-Real.exp (β * (τ + J)))) < 0
  rw [coupledPairing_exam]
  have hcw : Real.exp (-(β * τ)) * Real.exp (β * (τ + J))
      = Real.exp (β * J) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hdw : Real.exp (-(β * (2 * τ + J)))
        * (Real.exp (β * (τ + J)))^2
      = Real.exp (β * J) := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hnum : (1 : ℝ)^2
        + 2 * Real.exp (-(β * τ)) * (1 * (-Real.exp (β * (τ + J))))
        + Real.exp (-(β * (2 * τ + J)))
          * (-Real.exp (β * (τ + J)))^2
      = 1 - Real.exp (β * J) := by
    have h1 : (2 : ℝ) * Real.exp (-(β * τ))
          * (1 * (-Real.exp (β * (τ + J))))
        = -2 * (Real.exp (-(β * τ)) * Real.exp (β * (τ + J))) := by
      ring
    have h2 : Real.exp (-(β * (2 * τ + J)))
          * (-Real.exp (β * (τ + J)))^2
        = Real.exp (-(β * (2 * τ + J)))
          * (Real.exp (β * (τ + J)))^2 := by
      ring
    rw [h1, h2, hcw, hdw]
    ring
  rw [hnum]
  have hE : (1 : ℝ) < Real.exp (β * J) := Real.one_lt_exp_iff.mpr h
  have hden := coupledPairing_exam_den_pos J τ β
  exact div_neg_of_neg_of_pos (by linarith) hden

/-- **The fully concrete standing counterexample**: `m = 1`,
`τ = 0`, `β = 1`, `J = 1`, `f = examF 1 (-Real.exp 1)` — the
coupled pairing is strictly negative. A specialization of
declaration 16. K-SEAM-NEGATIVE, exhibited with no parameters
left open. -/
theorem coupledPairing_exam_concrete_neg :
    coupledPairing (m := 1) 1 seamProd 0 1 (examWitness 0 1 1) < 0 :=
  coupledPairing_examWitness_neg 1 0 1 (by norm_num)

/-- At the seat the contrast family's pairing IS the canonical
family's pairing — declaration 6 read through `coupledPairing`. -/
theorem coupledPairing_seamAll_at_one (J τ β : ℝ)
    (f : (Fin 1 → Fin 2) → ℝ) :
    coupledPairing (m := 1) J seamAll τ β f =
      coupledPairing (m := 1) J seamProd τ β f := by
  rw [seamAll_eq_seamProd_at_one]

/-- **THE EXAM VERDICT for the contrast family**: at the seat,
`seamAll`'s coupled pairing is nonnegative for ALL observables
IFF `β * J ≤ 0` — decided at the seat, the case X-2 left open.
Its SepFactor membership at general `m` remains open (see the
module face); its exam question does not. -/
theorem coupledPairing_exam_seamAll_nonneg_iff (J τ β : ℝ) :
    (∀ f : (Fin 1 → Fin 2) → ℝ,
      0 ≤ coupledPairing (m := 1) J seamAll τ β f) ↔ β * J ≤ 0 := by
  have h18 : ∀ f : (Fin 1 → Fin 2) → ℝ,
      coupledPairing (m := 1) J seamAll τ β f
        = coupledPairing (m := 1) J seamProd τ β f :=
    fun f => coupledPairing_seamAll_at_one J τ β f
  simp only [h18]
  exact coupledPairing_exam_nonneg_iff J τ β

/-- **K-SEAM-NEGATIVE FIRES FOR THE CONTRAST FAMILY TOO.** At
`β * J > 0` the same displayed witness has strictly negative
`seamAll`-coupled pairing at the seat, at every `τ`. -/
theorem coupledPairing_examWitness_seamAll_neg (J τ β : ℝ)
    (h : 0 < β * J) :
    coupledPairing (m := 1) J seamAll τ β (examWitness τ β J) < 0 := by
  rw [coupledPairing_seamAll_at_one]
  exact coupledPairing_examWitness_neg J τ β h

end ThetLogos.CrossSeamPositivityExamPin
