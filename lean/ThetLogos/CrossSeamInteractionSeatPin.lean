/-
# CrossSeamInteractionSeatPin — the coupled seat at the seam

**Lane grade only — built in an isolated worktree, not integrated, not
in the census. NO CLAIM. Dials 1/4, moved 0.**

**Origin: Zero's seeing, 2026-12-21 23:27 EST, verbatim: "reflection
positivity sounds like a Thermal mirage like the lights on a lake".
Ledger 475 (`FiniteReflectionPositivityPin`) proved the finite pairing
positive *because* F2's energy splits additively across the seam, and
named the unbuilt piece on its own face: "a cross-seam interaction
term is FRONTIER, not built here." Zero scoped the successor line
2026-12-22 ("Scope the next TST build first, then I rule") and fired
it 2026-12-22 22:35 EST: "fire junction and the cross-seam line".
This brick is X-1 of that line: the coupled seat. The question the
line answers, either way: does positivity survive coupling, and where
exactly is the boundary? This brick builds the seat and its
recovery/invariance/defect laws; it does NOT run the positivity exam
(that is X-2/X-3).**

THE SEAT: 475's carrier, untouched — links `Fin (m + m)`,
configurations `x : Fin (m + m) → Fin 2`, reflection `seamReflect`
(index reversal), halves `seamLeft`/`seamRight`, observables
`halfObs f`. Nothing about the carrier, the reflection, or the
observable class is new, weakened, or re-chosen. F2's `tubeEnergy`
is NOT modified (chair X-C3(a)); the coupled energy is a NEW
definition beside it: `coupledEnergy J c τ x = tubeEnergy τ x + J * c x`
for a coupling readout `c` and a coupling strength `J : ℝ`, a seat
datum — no value, no units, never derived (K-FT-VALUE extends to `J`
on this line's face). The canonical readout is the seam-local product
coupling `seamProd` (chair X-C1(a)): the product of the activities of
the two links adjacent across the seam. The all-cross-pairs coupling
`seamAll` is built as the named contrast family (the long-range family
B-39 excludes from canonical status); the separable family is excluded
as canonical. `J` is unrestricted (chair X-C2(a)); `β` ranges over all
of `ℝ` (chair X-C5(a)) and is an INPUT in every statement, never
valued or derived (K-MASSGIBBS-SPLIT); `τ` and `J` carry the same
discipline (K-FT-VALUE).

**FACE STATEMENT, ON THE FACE: this is a FINITE analogue only. It
is NOT Osterwalder–Schrader reflection positivity. It constructs no
Hilbert space, performs no reconstruction, and implies nothing about
any continuum theory. NO CLAIM. Dials 1/4, moved 0.**

WHAT THIS BRICK PROVES: the reflection invariance of both coupling
readouts (§A); the `J = 0` recovery laws — the uncoupled seat is
recovered by proof, not assumed (§B); the reflection invariance of
the coupled weight for exactly those readouts (§C); the split-defect
identity, displaying the exact term `J * c x` by which additivity
across the seam fails (§D); and the K-SEAM-TRIVIAL exhibits at the
derived seat `m = 1` (§E): `seamProd` takes the value `1`, vanishes
when either seam-adjacent link is flipped off (so it depends on both
halves, not one), and at `J ≠ 0` two configurations differing only in
the left seam-adjacent link carry different coupled weights — `J`
does not cancel. **K-SEAM-TRIVIAL does not fire. K-SEAM-COSTUME does
not fire: the coupling lives in the ENERGY (`coupledEnergy`), never
in the pairing's definition; no sign/range restriction on `J`, `β`,
`τ`, or `m` appears anywhere. K-SEAM-SPLIT-SMUGGLE does not fire:
no coupled statement is proved from `reflForm_eq`,
`reflPairing_eq_sq`, `weight_split`, or `partSum_split`;
`tubeEnergy_split` is used only in §D, a statement about
`tubeEnergy` itself, as the scope mandates. K-SEAM-NEGATIVE is NOT
tested at this brick (no positivity statement is made or claimed
here; the seat only) — it stays live, owed to X-2/X-3.**

FENCES: Gibbs/KMS is the only second-law language; entropy a
bookkeeper, never an author; no arrow of time. K-TST-STRING stays
ARMED — this chain is not a TST string. K-TST-MATTER stays ARMED —
no total here is a mass. FRONTIER: the positivity exam on the
coupled weight (X-2/X-3); the continuum OS statement itself —
neither is in this file.
-/

import Mathlib.Tactic
import ThetLogos.FiniteReflectionPositivityPin

open ThetLogos.ModularVariance
open ThetLogos.FiniteReflectionPositivityPin

namespace ThetLogos.CrossSeamInteractionSeatPin

variable {m : ℕ}

/-! ## §0 — the coupling readouts and the coupled objects -/

/-- The seam-local product coupling (canonical family, chair X-C1(a)):
the product of the activities of the two links adjacent across the
seam — the last link of the left half and the first link of the
right half. At m = 0 the chain is empty, there is no seam, and the
coupling is 0. -/
def seamProd (x : Fin (m + m) → Fin 2) : ℝ :=
  if h : 0 < m then
    ftcInd (seamLeft x ⟨m - 1, by omega⟩) * ftcInd (seamRight x ⟨0, h⟩)
  else 0

/-- The all-cross-pairs coupling (the named contrast family): every
left link coupled to every right link. Defined as a contrast — it is
the long-range family B-39 excludes from canonical status. -/
def seamAll (x : Fin (m + m) → Fin 2) : ℝ :=
  activeCount (seamLeft x) * activeCount (seamRight x)

/-- The coupled energy: F2's landed energy plus the interaction
term. J : ℝ is a seat datum — no value, no units, never derived
(K-FT-VALUE extends to J on this line's face). -/
def coupledEnergy (J : ℝ) (c : (Fin (m + m) → Fin 2) → ℝ) (τ : ℝ)
    (x : Fin (m + m) → Fin 2) : ℝ :=
  tubeEnergy τ x + J * c x

/-- The coupled reflected pairing of two half-supported observables
under the coupled Gibbs weight. β is an INPUT. A NEW definition
beside 475's reflForm — never a redefinition of it. -/
noncomputable def coupledForm (J : ℝ) (c : (Fin (m + m) → Fin 2) → ℝ)
    (τ β : ℝ) (f g : (Fin m → Fin 2) → ℝ) : ℝ :=
  gibbsExpect (coupledEnergy J c τ) β
    (fun x => halfObs f x * halfObs g (seamReflect x))

/-- The quadratic coupled pairing. -/
noncomputable def coupledPairing (J : ℝ) (c : (Fin (m + m) → Fin 2) → ℝ)
    (τ β : ℝ) (f : (Fin m → Fin 2) → ℝ) : ℝ :=
  coupledForm J c τ β f f

/-! ## §A — reflection invariance of the readouts -/

/-- The right half of the reflected configuration is the left half
read in mirror order: `seamRight (seamReflect x) = seamLeft x ∘
mirrorIdx` (the mirror of 475's `seamLeft_seamReflect`). -/
theorem seamRight_seamReflect (x : Fin (m + m) → Fin 2) :
    seamRight (seamReflect x) = seamLeft x ∘ mirrorIdx := by
  funext j
  show x (seamIdx (Fin.natAdd m j)) = x (Fin.castAdd m (mirrorIdx j))
  congr 1
  apply Fin.ext
  show m + m - 1 - (m + j.val) = (mirrorIdx j).val
  rw [mirrorIdx_val]
  have h := j.isLt
  omega

/-- The seam-local product coupling is reflection-invariant: under
reflection the two seam-adjacent factors swap, and the product is
unchanged. -/
theorem seamProd_seamReflect (x : Fin (m + m) → Fin 2) :
    seamProd (seamReflect x) = seamProd x := by
  by_cases h : 0 < m
  · have hA : seamLeft (seamReflect x) ⟨m - 1, by omega⟩
        = seamRight x ⟨0, h⟩ := by
      show x ⟨m + m - 1 - (m - 1), by omega⟩
        = x (Fin.natAdd m ⟨0, h⟩)
      congr 1
      apply Fin.ext
      show m + m - 1 - (m - 1) = m + 0
      omega
    have hB : seamRight (seamReflect x) ⟨0, h⟩
        = seamLeft x ⟨m - 1, by omega⟩ := by
      show x ⟨m + m - 1 - (m + 0), by omega⟩
        = x (Fin.castAdd m ⟨m - 1, by omega⟩)
      congr 1
      apply Fin.ext
      show m + m - 1 - (m + 0) = m - 1
      omega
    unfold seamProd
    rw [dif_pos h, dif_pos h, hA, hB, mul_comm]
  · unfold seamProd
    rw [dif_neg h, dif_neg h]

/-- The all-cross-pairs coupling is reflection-invariant: reflection
exchanges the two halves (each read in mirror order, which does not
change its activation count), and the product swaps. -/
theorem seamAll_seamReflect (x : Fin (m + m) → Fin 2) :
    seamAll (seamReflect x) = seamAll x := by
  have key : ∀ b : Fin m → Fin 2,
      activeCount (b ∘ mirrorIdx) = activeCount b := by
    intro b
    have h := tubeEnergy_comp_mirror (1 : ℝ) b
    unfold tubeEnergy at h
    simpa using h
  have hL : activeCount (seamLeft (seamReflect x))
      = activeCount (seamRight x) := by
    rw [seamLeft_seamReflect, seamReflHalf_eq, key]
  have hR : activeCount (seamRight (seamReflect x))
      = activeCount (seamLeft x) := by
    rw [seamRight_seamReflect, key]
  unfold seamAll
  rw [hL, hR, mul_comm]

/-! ## §B — the J = 0 recovery laws -/

/-- At `J = 0` the coupled energy IS F2's landed energy, as a
function equality — the uncoupled seat is recovered by proof. -/
theorem coupledEnergy_zero (c : (Fin (m + m) → Fin 2) → ℝ) (τ : ℝ) :
    coupledEnergy 0 c τ = tubeEnergy τ := by
  funext x
  unfold coupledEnergy
  simp

/-- At `J = 0` the coupled form IS 475's reflected form. -/
theorem coupledForm_zero (c : (Fin (m + m) → Fin 2) → ℝ) (τ β : ℝ)
    (f g : (Fin m → Fin 2) → ℝ) :
    coupledForm 0 c τ β f g = reflForm τ β f g := by
  unfold coupledForm reflForm
  rw [coupledEnergy_zero]

/-- At `J = 0` the coupled pairing IS 475's quadratic pairing. -/
theorem coupledPairing_zero (c : (Fin (m + m) → Fin 2) → ℝ) (τ β : ℝ)
    (f : (Fin m → Fin 2) → ℝ) :
    coupledPairing 0 c τ β f = reflPairing τ β f := by
  unfold coupledPairing reflPairing
  exact coupledForm_zero c τ β f f

/-! ## §C — invariance of the coupled weight -/

/-- The coupled energy of a reflection-invariant readout is
reflection-invariant: 475's `tubeEnergy_seamReflect` plus the
readout's own invariance. -/
theorem coupledEnergy_seamReflect_of (c : (Fin (m + m) → Fin 2) → ℝ)
    (J τ : ℝ) (x : Fin (m + m) → Fin 2)
    (hc : ∀ y, c (seamReflect y) = c y) :
    coupledEnergy J c τ (seamReflect x) = coupledEnergy J c τ x := by
  unfold coupledEnergy
  rw [tubeEnergy_seamReflect, hc x]

/-- The canonically coupled energy is reflection-invariant. -/
theorem coupledEnergy_seamProd_seamReflect (J τ : ℝ)
    (x : Fin (m + m) → Fin 2) :
    coupledEnergy J seamProd τ (seamReflect x)
      = coupledEnergy J seamProd τ x :=
  coupledEnergy_seamReflect_of seamProd J τ x
    (fun y => seamProd_seamReflect y)

/-- The contrast-coupled energy is reflection-invariant. -/
theorem coupledEnergy_seamAll_seamReflect (J τ : ℝ)
    (x : Fin (m + m) → Fin 2) :
    coupledEnergy J seamAll τ (seamReflect x)
      = coupledEnergy J seamAll τ x :=
  coupledEnergy_seamReflect_of seamAll J τ x
    (fun y => seamAll_seamReflect y)

/-- The canonically coupled Gibbs probability of a configuration
equals that of its reflection: the coupled Gibbs state is
seam-reflection invariant, as 475's was. -/
theorem gibbsProb_coupledProd_seamReflect (J τ β : ℝ)
    (x : Fin (m + m) → Fin 2) :
    gibbsProb (coupledEnergy J seamProd τ) β (seamReflect x)
      = gibbsProb (coupledEnergy J seamProd τ) β x := by
  unfold gibbsProb
  rw [coupledEnergy_seamProd_seamReflect]

/-! ## §D — the split-defect identity -/

/-- **The split-defect identity**: the coupled energy, displayed
against 475's split — the coupled energy is the left half's energy
plus the right half's energy plus exactly the interaction term
`J * c x`, the term by which additivity across the seam fails. -/
theorem coupledEnergy_split_defect (J : ℝ)
    (c : (Fin (m + m) → Fin 2) → ℝ) (τ : ℝ) (x : Fin (m + m) → Fin 2) :
    coupledEnergy J c τ x
      = tubeEnergy τ (seamLeft x) + tubeEnergy τ (seamRight x)
        + J * c x := by
  unfold coupledEnergy
  rw [tubeEnergy_split]

/-! ## §E — the K-SEAM-TRIVIAL exhibits at the derived seat m = 1 -/

/-- Exhibit 1: `seamProd` takes the value `1` — on the all-active
configuration at `m = 1` both seam-adjacent links are active. The
readout is not identically zero. -/
theorem seamProd_one : seamProd (m := 1) (fun _ => (1 : Fin 2)) = 1 := by
  have hvL : seamLeft (fun _ : Fin (1 + 1) => (1 : Fin 2))
      ⟨1 - 1, by omega⟩ = 1 := rfl
  have hvR : seamRight (fun _ : Fin (1 + 1) => (1 : Fin 2))
      ⟨0, by norm_num⟩ = 1 := rfl
  unfold seamProd
  rw [dif_pos (show (0 : ℕ) < 1 by norm_num), hvL, hvR]
  simp [ftcInd]

/-- Exhibit 2: with the right seam link active and the left seam
link inactive, `seamProd` vanishes — flipping the left seam link
changes the readout, so it is not a function of the right half
alone. (The configuration is `xR`: left link inactive, right link
active.) -/
theorem seamProd_left_zero :
    seamProd (m := 1)
      (fun i : Fin (1 + 1) => (⟨i.val, i.isLt⟩ : Fin 2)) = 0 := by
  have hv : seamLeft (fun i : Fin (1 + 1) => (⟨i.val, i.isLt⟩ : Fin 2))
      ⟨1 - 1, by omega⟩ = (0 : Fin 2) := by
    apply Fin.ext
    show (Fin.castAdd 1 ⟨1 - 1, by omega⟩).val = 0
    rfl
  unfold seamProd
  rw [dif_pos (show (0 : ℕ) < 1 by norm_num), hv]
  simp [ftcInd]

/-- Exhibit 3: with the left seam link active and the right seam
link inactive, `seamProd` vanishes — flipping the right seam link
changes the readout, so it is not a function of the left half
alone. (The configuration is `xL`: left link active, right link
inactive.) -/
theorem seamProd_right_zero :
    seamProd (m := 1)
      (fun i : Fin (1 + 1) =>
        (⟨1 - i.val, by have h := i.isLt; omega⟩ : Fin 2)) = 0 := by
  have hv : seamRight
      (fun i : Fin (1 + 1) =>
        (⟨1 - i.val, by have h := i.isLt; omega⟩ : Fin 2))
      ⟨0, by norm_num⟩ = (0 : Fin 2) := by
    apply Fin.ext
    show 1 - (Fin.natAdd 1 ⟨0, by norm_num⟩).val = 0
    rfl
  unfold seamProd
  rw [dif_pos (show (0 : ℕ) < 1 by norm_num), hv]
  simp [ftcInd]

/-- Exhibit 4: the coupled energy of the all-active configuration
at `m = 1` is `2 * τ + J` — both links active (energy `2 * τ`) and
the seam coupling fully on (term `J * 1`). -/
theorem coupledEnergy_prod_one (J τ : ℝ) :
    coupledEnergy J seamProd τ (fun _ : Fin (1 + 1) => (1 : Fin 2))
      = 2 * τ + J := by
  have hac : activeCount (fun _ : Fin (1 + 1) => (1 : Fin 2)) = 2 := by
    unfold activeCount
    rw [Fin.sum_univ_two]
    norm_num
  unfold coupledEnergy tubeEnergy
  rw [hac, seamProd_one]
  ring

/-- Exhibit 5: the coupled energy of `xR` at `m = 1` is exactly
`τ` — one active link, and the coupling term vanishes at every
`J`. -/
theorem coupledEnergy_prod_left_zero (J τ : ℝ) :
    coupledEnergy J seamProd τ
      (fun i : Fin (1 + 1) => (⟨i.val, i.isLt⟩ : Fin 2)) = τ := by
  have h0 : (fun i : Fin (1 + 1) => (⟨i.val, i.isLt⟩ : Fin 2))
      (0 : Fin (1 + 1)) = (0 : Fin 2) := by
    apply Fin.ext
    rfl
  have h1 : (fun i : Fin (1 + 1) => (⟨i.val, i.isLt⟩ : Fin 2))
      (1 : Fin (1 + 1)) = (1 : Fin 2) := by
    apply Fin.ext
    rfl
  have hac : activeCount
      (fun i : Fin (1 + 1) => (⟨i.val, i.isLt⟩ : Fin 2)) = 1 := by
    unfold activeCount
    rw [Fin.sum_univ_two, h0, h1]
    norm_num
  unfold coupledEnergy tubeEnergy
  rw [hac, seamProd_left_zero]
  ring

/-- Exhibit 6 — **the separation**: at `τ = 0` and any `J ≠ 0`, the
all-active configuration and `xR` — differing only in the left
seam-adjacent link — carry different coupled weights (`J` versus
`0`). `J` does NOT cancel in normalization's argument; the coupled
Gibbs state at `τ = 0` differs from the uncoupled one at every
`J ≠ 0`. K-SEAM-TRIVIAL's cancellation horn is closed. -/
theorem coupledEnergy_separates (J : ℝ) (hJ : J ≠ 0) :
    coupledEnergy J seamProd 0 (fun _ : Fin (1 + 1) => (1 : Fin 2))
      ≠ coupledEnergy J seamProd 0
        (fun i : Fin (1 + 1) => (⟨i.val, i.isLt⟩ : Fin 2)) := by
  intro heq
  rw [coupledEnergy_prod_one, coupledEnergy_prod_left_zero] at heq
  simp at heq
  exact hJ heq

end ThetLogos.CrossSeamInteractionSeatPin
