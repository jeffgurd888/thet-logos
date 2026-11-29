import Mathlib.Tactic
import ThetLogos.TSTVertexTurn

/-!
# ThetLogos.TSTVertexTransport — Q1′ brick M4a: the two transports

The pair-seat operators of this line — P1's quarter-turn
`pairTurn` and the flip `invP` — are identified here with
operators on the matrix seat defined independently of the
pair seat:

* `turnM X = (2)⁻¹ • (U X U*)`, conjugation by the grading
  rotation (brick M2);
* `invM X = −Xᵀ`, the negative transpose — a background
  operation of the matrix seat (transpose is basis structure;
  the sign is the polar/axial distinguisher). It references
  neither the pair `(A, A*)` nor either face.

The transports `phi (pairTurn p) = turnM (phi p)` and
`phi (invP p) = invM (phi p)` say the pair-seat moves ARE
these matrix-seat moves under the coordinate embedding. The
inversion split of brick M4 is thereby computed from the
transpose parities of the faces: σ₁ is symmetric, σ₂ is
antisymmetric — the background transpose already distinguishes
the two derived faces, before any specification is consulted.
-/

namespace ThetLogos.TSTVertex

open Matrix

/-- The pair-seat inversion: flip the E-coordinate's sign,
keep the B-coordinate. `(a, b) ↦ (−a, b)`. -/
def invP (p : ℂ × ℂ) : ℂ × ℂ := (-p.1, p.2)

/-- The matrix-seat inversion: the negative transpose,
`invM X = −Xᵀ`. Background structure of the seat. -/
def invM (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -Xᵀ

/-- σ₁ is symmetric: `pauli1ᵀ = pauli1`. -/
theorem pauli1_transpose : pauli1ᵀ = pauli1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli1, Matrix.transpose_apply]

/-- σ₂ is antisymmetric: `pauli2ᵀ = −pauli2`. This sign is the
entire origin of the inversion split: the transpose — a
background operation — already distinguishes the two faces. -/
theorem pauli2_transpose : pauli2ᵀ = -pauli2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli2, Matrix.transpose_apply]

/-- The matrix turn distributes over addition (conjugation
distributes). -/
theorem turnM_add (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    turnM (X + Y) = turnM X + turnM Y := by
  simp [turnM, mul_add, add_mul, smul_add]

/-- The matrix turn commutes with scalar multiplication
(conjugation is ℂ-linear). -/
theorem turnM_smul (c : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    turnM (c • X) = c • turnM X := by
  simp [turnM, Matrix.smul_mul, smul_smul, mul_comm c]

/-- **Transport (turn).** The pair-seat quarter-turn is the
grading-rotation conjugation on the operator seat:
`phi (pairTurn p) = turnM (phi p)`. Two independently defined
turns — pair combinatorics (P1) and grading conjugation
(brick M2) — agree on the whole pair seat. -/
theorem transport_turn (p : ℂ × ℂ) :
    phi (pairTurn p) = turnM (phi p) := by
  obtain ⟨a, b⟩ := p
  simp only [phi, pairTurn, turnM_add, turnM_smul, turnM_pauli1,
    turnM_pauli2]
  simp [smul_neg, neg_smul, add_comm]

/-- **Transport (inversion).** The pair-seat flip is the
negative transpose on the operator seat:
`phi (invP p) = invM (phi p)`. -/
theorem transport_inv (p : ℂ × ℂ) :
    phi (invP p) = invM (phi p) := by
  obtain ⟨a, b⟩ := p
  simp [phi, invP, invM, Matrix.transpose_add,
    Matrix.transpose_smul, pauli1_transpose, pauli2_transpose,
    smul_neg, neg_smul, neg_add, add_comm]

end ThetLogos.TSTVertex
