import Mathlib.Tactic
import ThetLogos.TSTVertexTransport
import ThetLogos.TSTVertexNoUniversal
import ThetLogos.EBShapeSpec
import ThetLogos.InversionSplitSpec

/-!
# ThetLogos.TSTVertexSpec — Q1′ brick M4b: sub-verdict (b), the exam sat

Sub-verdict (b) — the inversion split — and the assembly of
the derived pair into the banked P3+P4 specification
(`ThetLogos.EBInversionSpec`).

The inversion is the negative transpose on the matrix seat,
transported to the flip `invP (a, b) = (−a, b)` on the pair
seat (brick M4a: the transport is a theorem, and the split's
origin is the transpose parity of the faces — σ₁ symmetric,
σ₂ antisymmetric — a background distinction, computed, not
assigned). Here the parities of the DERIVED seats are proved
from the computed coordinates (`coords_E`, `coords_B`), the
anticommutation of the two concrete operators is proved on
the pair seat, and the capstone `ebSpec` seats the derived
pair in the banked combined specification with every
requirement discharged by a theorem of this line.

The coupling slot of the specification is `none`, as the
specification requires — the derived coupling of brick M5
lives in B0's `FieldObservables` slot (a function slot, which
the algebra operation fills), not in this specification's
data slot.
-/

namespace ThetLogos.TSTVertex

/-- The pair-seat inversion is an involution. -/
theorem invP_sq (p : ℂ × ℂ) : invP (invP p) = p := by
  obtain ⟨a, b⟩ := p
  ext <;> simp [invP]

/-- **Anticommutation on the pair seat**: inversion and the
quarter-turn anticommute, `P (J p) = − J (P p)` — the
compatibility requirement of the combined specification,
proved here of the two concrete operators. -/
theorem invP_turn_anticommute (p : ℂ × ℂ) :
    invP (pairTurn p) = -pairTurn (invP p) := by
  obtain ⟨a, b⟩ := p
  ext <;> simp [invP, pairTurn]

/-- The derived E-seat is odd under the pair inversion:
`invP (coords E) = −coords E` — computed from `coords_E`. -/
theorem E_odd : invP (coords E) = -(coords E) := by
  rw [coords_E]
  ext <;> simp [invP]

/-- The derived B-seat is even under the pair inversion:
`invP (coords B) = coords B` — computed from `coords_B`. -/
theorem B_even : invP (coords B) = coords B := by
  rw [coords_B]
  ext <;> simp [invP]

/-- **Capstone: the derived pair sits the banked exam.** The
combined P3+P4 specification (`EBInversionSpec`) instantiated
on the pair seat with the DERIVED observables — the
coordinates of the Cartesian faces of the adjoint pair
`(A, A*)`. Every requirement is discharged by a theorem of
this line: `turn_sq` is P1's, `turn_rel` is brick M2's,
the parities and anticommutation are this brick's, and the
coupling slot is `none` as the specification requires.
This is an instance of a SPECIFICATION by derived data —
the derivation audit is in this line's headers: no field of
this instance was defined to make a requirement true. -/
noncomputable def ebSpec : ThetLogos.EBInversionSpec (ℂ × ℂ) ℂ where
  shape :=
    { turn := pairTurn
      turn_sq := pairTurn_sq
      turn_zero := by ext <;> simp [pairTurn]
      E := coords E
      B := coords B
      turn_rel := turn_rel
      coupling := none
      coupling_empty := rfl }
  split :=
    { inv := invP
      inv_sq := invP_sq
      inv_zero := by ext <;> simp [invP]
      E := coords E
      B := coords B
      E_odd := E_odd
      B_even := B_even }
  same_E := rfl
  same_B := rfl
  compat := invP_turn_anticommute

end ThetLogos.TSTVertex
