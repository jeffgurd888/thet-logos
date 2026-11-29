import Mathlib.Tactic
import ThetLogos.TSTVertexFaces
import ThetLogos.QuarterTurnPair

/-!
# ThetLogos.TSTVertexTurn — Q1′ brick M2: sub-verdict (a), the turn relation

The turn under test is P1's `pairTurn` on the pair seat
`ℂ × ℂ`, `J (x, y) = (−y, x)` — defined by the sibling lane
from the pair structure ALONE (no reference to this seat, to
any matrix, or to the Cartesian split). The faces of the vertex
pair are read into the pair seat by the entry coordinates

`coords X = ((X₀₁ + X₁₀)/2, (X₁₀ − X₀₁)/(2i))`,

a linear retraction defined from matrix entries alone — it
does not know which face it is reading. This brick proves:

* `coords E = (1, 0)` and `coords B = (0, 1)` (computations,
  from `E_eq` / `B_eq` of brick M1b);
* **`turn_rel`: `coords B = pairTurn (coords E)`** — sub-verdict
  (a) in its existential form. The relation is a THEOREM about
  the derived pair: the same statement is FALSE for other
  adjoint pairs on this seat (brick M3 kills the universal
  form), so its truth here is content, not definition.

The matrix-side transport (the same turn as conjugation by a
grading-built rotation) is proved in brick M4.
-/

namespace ThetLogos.TSTVertex

/-- The entry coordinates of an operator on the pair seat:
`coords X = ((X₀₁ + X₁₀)/2, (X₁₀ − X₀₁)/(2i))`. On the odd
traceless seat `X = a•σ₁ + b•σ₂` this reads off `(a, b)`; it is
defined from the entries of `X` alone and does not reference
the Cartesian split, the turn, or any face. -/
noncomputable def coords (X : Matrix (Fin 2) (Fin 2) ℂ) : ℂ × ℂ :=
  ((X 0 1 + X 1 0) * (2 : ℂ)⁻¹,
   (X 1 0 - X 0 1) * (-Complex.I * (2 : ℂ)⁻¹))

/-- The E-face's coordinates compute to `(1, 0)`. -/
theorem coords_E : coords E = (1, 0) := by
  rw [E_eq]
  ext <;>
    simp [coords, pauli1, Complex.I_mul_I] <;> norm_num [Complex.ext_iff]

/-- The B-face's coordinates compute to `(0, 1)`. -/
theorem coords_B : coords B = (0, 1) := by
  rw [B_eq]
  ext <;>
    simp [coords, pauli2, Complex.I_mul_I] <;> norm_num [Complex.ext_iff]

/-- The coordinate embedding of the pair seat into the operator
seat: `phi (a, b) = a•σ₁ + b•σ₂`. -/
def phi (p : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  p.1 • pauli1 + p.2 • pauli2

/-- The unnormalized grading rotation `U = diag(1 − i, 1 + i)`
(= √2 · e^{−i(π/4)σ₃}): built from the seat's grading `pauli3`
alone — it is `1 − i•pauli3` read as a diagonal. No reference
to the pair `(A, A*)`, to either face, or to the split. -/
def Umat : Matrix (Fin 2) (Fin 2) ℂ := !![1 - Complex.I, 0; 0, 1 + Complex.I]

/-- The matrix-side quarter-turn: conjugation by the grading
rotation, `turnM X = (2)⁻¹ • (U X U*)` (the `(2)⁻¹` undoes the
unnormalized `U`). Defined from the grading alone. -/
noncomputable def turnM (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℂ)⁻¹ • (Umat * X * star Umat)

/-- The adjoint of the grading rotation, computed:
`star Umat = diag(1 + i, 1 − i)`. -/
theorem star_Umat :
    star Umat = !![1 + Complex.I, 0; 0, 1 - Complex.I] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Umat, Matrix.star_apply] <;> norm_num [Complex.ext_iff]

/-- The grading rotation turns σ₁ to σ₂: `turnM σ₁ = σ₂`,
by entry computation. -/
theorem turnM_pauli1 : turnM pauli1 = pauli2 := by
  simp only [turnM, star_Umat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Umat, pauli1, pauli2, Matrix.mul_apply,
      Fin.sum_univ_two, Complex.I_mul_I] <;> norm_num [Complex.ext_iff]

/-- The grading rotation turns σ₂ to −σ₁: `turnM σ₂ = −σ₁`,
by entry computation — the matrix-side `J² = −1` on the faces. -/
theorem turnM_pauli2 : turnM pauli2 = -pauli1 := by
  simp only [turnM, star_Umat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Umat, pauli1, pauli2, Matrix.mul_apply,
      Fin.sum_univ_two, Complex.I_mul_I] <;> norm_num [Complex.ext_iff]

/-- **Sub-verdict (a) — the turn relation, existential form.**
The derived B-face is the quarter-turn of the derived E-face
on the pair seat: `coords B = pairTurn (coords E)`. The turn is
P1's pair turn (pair structure alone); the faces are the
Cartesian split of the adjoint pair (pair alone); the
coordinates are entry functionals (entries alone). No
definition in the chain encodes this relation — and it fails
for other pairs on the same seat (brick M3). -/
theorem turn_rel : coords B = pairTurn (coords E) := by
  rw [coords_E, coords_B]
  ext <;> simp [pairTurn]

end ThetLogos.TSTVertex
