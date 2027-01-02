/-
REPAIR RECORD — dropped material, ACMD T01–T06 Revision 9
Source: `ACMD_T01-T06_Revision_9_ooyj.zip` (dated 2026-11-27), file `ACMD/ThetOperatorCore.lean`.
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
* `partialIsometry_adjoint`: the delivered `simpa [IsPartialIsometry] using h`
  finishing step replaced — simp's normal form right-associates where the goal
  is left-associated. Repaired with an explicit `calc` through `star_star` and
  `mul_assoc`; statement unchanged.
* `partialIsometry_moorePenrosePair` and `rightSupport_idempotent`: the
  delivered `simpa using hAdj` steps replaced by `unfold IsPartialIsometry`
  + `rwa [star_star]`; statements unchanged.
-/

import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic

/-!
# Active Cartesian Modular Dynamics (ACMD)
## T03–T05: partial isometry, Moore–Penrose pair, support projections

Theorems are stated in an abstract ring with involution. The partial-isometry
equation is an explicit hypothesis; no existence of such an element is assumed.
The four Penrose equations are proved for `(v, star v)`. Uniqueness of the
Moore–Penrose inverse is not asserted here: that requires additional ambient
hypotheses (for example, an appropriate C*-algebra or finite-dimensional
operator setting).
-/

universe u

namespace ACMD.ThetOperatorCore

variable {R : Type u} [Ring R] [StarRing R]

/-- T03: algebraic partial-isometry equation. -/
def IsPartialIsometry (v : R) : Prop :=
  v * star v * v = v

/-- The adjoint of a partial isometry is a partial isometry. -/
theorem partialIsometry_adjoint {v : R}
    (hv : IsPartialIsometry v) :
    IsPartialIsometry (star v) := by
  have hv' : v * star v * v = v := hv
  have h := congrArg star hv'
  have h2 : star v * (v * star v) = star v := by
    simpa only [star_mul, star_star] using h
  show star v * star (star v) * star v = star v
  calc star v * star (star v) * star v = star v * v * star v := by rw [star_star]
    _ = star v * (v * star v) := by rw [mul_assoc]
    _ = star v := h2

/-- T04: the four Moore–Penrose equations for a pair `(a,b)`. -/
def IsMoorePenrosePair (a b : R) : Prop :=
  a * b * a = a ∧
  b * a * b = b ∧
  star (a * b) = a * b ∧
  star (b * a) = b * a

/-- A partial isometry has its adjoint as a Moore–Penrose inverse. -/
theorem partialIsometry_moorePenrosePair {v : R}
    (hv : IsPartialIsometry v) :
    IsMoorePenrosePair v (star v) := by
  have hAdj : IsPartialIsometry (star v) :=
    partialIsometry_adjoint hv
  have hv' : v * star v * v = v := hv
  have hAdj' : star v * v * star v = star v := by
    have h2 := hAdj
    unfold IsPartialIsometry at h2
    rwa [star_star] at h2
  refine ⟨hv', hAdj', ?_, ?_⟩ <;> simp

/-- T05: final/range support projection `P = v v*`. -/
def leftSupport (v : R) : R :=
  v * star v

/-- T05: initial/source support projection `Q = v* v`. -/
def rightSupport (v : R) : R :=
  star v * v

/-- A projection in a *-ring is self-adjoint and idempotent. -/
def IsProjection (p : R) : Prop :=
  star p = p ∧ p * p = p

theorem leftSupport_selfAdjoint (v : R) :
    star (leftSupport v) = leftSupport v := by
  simp [leftSupport]

theorem rightSupport_selfAdjoint (v : R) :
    star (rightSupport v) = rightSupport v := by
  simp [rightSupport]

theorem leftSupport_idempotent {v : R}
    (hv : IsPartialIsometry v) :
    leftSupport v * leftSupport v = leftSupport v := by
  have hv' : (v * star v) * v = v := hv
  calc
    (v * star v) * (v * star v) =
        ((v * star v) * v) * star v := by
          rw [← mul_assoc]
    _ = v * star v := by
          rw [hv']

theorem rightSupport_idempotent {v : R}
    (hv : IsPartialIsometry v) :
    rightSupport v * rightSupport v = rightSupport v := by
  have hAdj : IsPartialIsometry (star v) :=
    partialIsometry_adjoint hv
  have hAdj' : (star v * v) * star v = star v := by
    have h2 := hAdj
    unfold IsPartialIsometry at h2
    rwa [star_star] at h2
  calc
    (star v * v) * (star v * v) =
        ((star v * v) * star v) * v := by
          rw [← mul_assoc]
    _ = star v * v := by
          rw [hAdj']

theorem leftSupport_isProjection {v : R}
    (hv : IsPartialIsometry v) :
    IsProjection (leftSupport v) :=
  ⟨leftSupport_selfAdjoint v, leftSupport_idempotent hv⟩

theorem rightSupport_isProjection {v : R}
    (hv : IsPartialIsometry v) :
    IsProjection (rightSupport v) :=
  ⟨rightSupport_selfAdjoint v, rightSupport_idempotent hv⟩

/-- The final projection fixes `v` on the left. -/
theorem leftSupport_fixes_v {v : R}
    (hv : IsPartialIsometry v) :
    leftSupport v * v = v := by
  simpa [leftSupport, IsPartialIsometry] using hv

/-- The initial projection fixes `v` on the right. -/
theorem v_fixes_rightSupport {v : R}
    (hv : IsPartialIsometry v) :
    v * rightSupport v = v := by
  calc
    v * (star v * v) = (v * star v) * v := by
      rw [← mul_assoc]
    _ = v := by
      simpa [IsPartialIsometry] using hv

end ACMD.ThetOperatorCore
