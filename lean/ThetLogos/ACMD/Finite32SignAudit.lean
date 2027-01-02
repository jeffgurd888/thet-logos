/-
REPAIR RECORD — dropped material, ACMD T01–T06 Revision 9
Source: `ACMD_T01-T06_Revision_9_ooyj.zip` (dated 2026-11-27), file `ACMD/Finite32SignAudit.lean`.
Repaired: 2027-01-01, under Zero's repair-ledger ruling (2027-01-01, 14:57 EST).
Repairs are ENGINEERING-ONLY (imports and tactic finishing steps, exactly the
repairs proven in the desk audit of 2027-01-01). Every theorem statement is
byte-identical to the delivered source; no mathematical claim was weakened,
strengthened, or otherwise altered to make Lean accept it.
Audit: acmd-zip-rev9-audit-2027-01-01.md · Repair ledger:
acmd-zip-repair-ledger-2027-01-01.md (goal hidden_files).
Toolchain: Lean v4.35.0-rc3, tree Mathlib (thet-logos pinned environment).
Tier: repaired dropped material. NOT T1. NO CLAIM.
Repairs applied to this file:
* Line 1: `import Mathlib.Data.Complex.Basic` ->
  `import Mathlib.Basic.Complex.Basic` (deprecation cleanup; import-only).
* `gradingApply_sq`: `mul_assoc` -> `<- mul_assoc` in the closing `simp`
  (the product is already right-associated, so the hypothesis never applied).
* `partnerConjugation_smul`: closing `simp` replaced by `simp only [...]`
  followed by `ring` (residual commutativity goal). Statements unchanged.
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-!
# Active Cartesian Modular Dynamics (ACMD)
## T06: reusable finite-state KO-sign audit

This is a generic adapter lemma for the documented 32-state pattern. It does
not redeclare the user's `CGURD_Finite32` constants and does not pretend to
import a source module whose path was not supplied.

To instantiate it, pass the actual `partner` and `chirality` functions together
with their already-proved involution, sign-reversal, and reality lemmas.
The Dirac-operator KO-sign `J D_F = D_F J`, algebra representation,
order-zero, and order-one conditions are intentionally not assumed or proved.
-/

namespace ACMD.Finite32SignAudit

abbrev H32 := Fin 32 → ℂ

/-- Partner permutation followed by complex conjugation. -/
def partnerConjugation (partner : Fin 32 → Fin 32) (v : H32) : H32 :=
  fun k => star (v (partner k))

/-- Diagonal grading action from a chirality function. -/
def gradingApply (chirality : Fin 32 → ℂ) (v : H32) : H32 :=
  fun k => chirality k * v k

/-- If the partner map is an involution, partner-conjugation squares to one. -/
theorem partnerConjugation_sq
    (partner : Fin 32 → Fin 32)
    (hpartner : ∀ k, partner (partner k) = k)
    (v : H32) :
    partnerConjugation partner (partnerConjugation partner v) = v := by
  funext k
  change star (star (v (partner (partner k)))) = v k
  rw [hpartner k]
  simp


/-- The diagonal grading is an involution when each chirality is ±1. -/
theorem gradingApply_sq
    (chirality : Fin 32 → ℂ)
    (hchirality : ∀ k, chirality k * chirality k = 1)
    (v : H32) :
    gradingApply chirality (gradingApply chirality v) = v := by
  funext k
  simp [gradingApply, ← mul_assoc, hchirality k]

/-- The partner-conjugation map is antilinear over complex scalars. -/
theorem partnerConjugation_smul
    (partner : Fin 32 → Fin 32)
    (a : ℂ) (v : H32) :
    partnerConjugation partner (a • v) =
      star a • partnerConjugation partner v := by
  funext k
  simp only [partnerConjugation, Pi.smul_apply, smul_eq_mul, star_mul]
  ring

/-- KO-sign epsilon-double-prime: JΓ = -ΓJ, given partner chirality reversal.

The reality condition on each chirality scalar is explicit because J is
antilinear; it must not be silently omitted for a general scalar field.
-/
theorem partnerConjugation_grading_anticommutes
    (partner : Fin 32 → Fin 32)
    (chirality : Fin 32 → ℂ)
    (hpartnerChi : ∀ k, chirality (partner k) = -chirality k)
    (hrealChi : ∀ k, star (chirality k) = chirality k)
    (v : H32) :
    partnerConjugation partner (gradingApply chirality v) =
      fun k => -(gradingApply chirality (partnerConjugation partner v) k) := by
  funext k
  change star (chirality (partner k) * v (partner k)) =
    -(chirality k * star (v (partner k)))
  calc
    star (chirality (partner k) * v (partner k)) =
        star (v (partner k)) * star (chirality (partner k)) := by
          rw [star_mul]
    _ = star (v (partner k)) * (-chirality k) := by
          rw [hpartnerChi k]
          simp [hrealChi k]
    _ = -(chirality k * star (v (partner k))) := by
          ring

/-- A separate statement of the remaining KO epsilon-prime obligation. -/
def DiracCommutesWithJ (D : H32 → H32)
    (partner : Fin 32 → Fin 32) : Prop :=
  ∀ v, D (partnerConjugation partner v) =
    partnerConjugation partner (D v)

/-- The grading-oddness obligation for the finite Dirac operator. -/
def DiracIsOdd (D : H32 → H32)
    (chirality : Fin 32 → ℂ) : Prop :=
  ∀ v, gradingApply chirality (D v) =
    fun k => -(D (gradingApply chirality v) k)

end ACMD.Finite32SignAudit
