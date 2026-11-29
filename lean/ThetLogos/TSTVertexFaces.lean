import Mathlib.Tactic
import ThetLogos.TSTVertexSeat

/-!
# ThetLogos.TSTVertexFaces — Q1′ brick M1b: the faces, computed

The Cartesian faces of the vertex pair `(A, A*)`, COMPUTED —
nothing here is installed: `E` and `B` were defined in
`ThetLogos.TSTVertexSeat` by the split alone, and this brick
proves what they are on this seat: `E = σ₁`, `B = σ₂`, both
self-adjoint, both nonzero, and the Cartesian identity
`A = E + iB` holds. All proofs are entry computations on the
finite seat (the house idiom: `ext` / `fin_cases` / `simp`).
-/

namespace ThetLogos.TSTVertex

/-- **The E-face computes to σ₁.** `E = (A + A*)/2 = σ₁`,
by entry computation. -/
theorem E_eq : E = pauli1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E, Eface, vertex, A, pauli1, Matrix.star_apply] <;> norm_num [Complex.ext_iff]

/-- **The B-face computes to σ₂.** `B = (A − A*)/(2i) = σ₂`,
by entry computation. The B observable is σ₂ because the split
of THIS pair lands there — not because anything defined it so. -/
theorem B_eq : B = pauli2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B, Bface, vertex, A, pauli2, Matrix.star_apply,
      Complex.I_mul_I] <;> norm_num [Complex.ext_iff]

/-- **The Cartesian identity**: the pair generator is the sum
of its faces, `A = E + iB`. The adjoint pair and the face pair
carry the same operator. -/
theorem cartesian : A = E + Complex.I • B := by
  rw [E_eq, B_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A, pauli1, pauli2, Matrix.smul_apply, Matrix.add_apply,
      Complex.I_mul_I] <;> norm_num [Complex.ext_iff]

/-- The derived E observable is self-adjoint: `star E = E`. -/
theorem E_selfadj : star E = E := by
  rw [E_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli1, Matrix.star_apply]

/-- The derived B observable is self-adjoint: `star B = B`. -/
theorem B_selfadj : star B = B := by
  rw [B_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli2, Matrix.star_apply]

/-- The derived E observable is nonzero — the pair's E-face is
a genuine observable, not the zero seat. -/
theorem E_ne_zero : E ≠ 0 := by
  rw [E_eq]
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [pauli1] at h01

/-- The derived B observable is nonzero — the pair's B-face is
a genuine observable, not the zero seat. (This is the
nontriviality Zero's safeguard asks for: the derived structure
does not collapse to the content-free zero candidate.) -/
theorem B_ne_zero : B ≠ 0 := by
  rw [B_eq]
  intro h
  have h10 := congrFun (congrFun h 1) 0
  simp [pauli2] at h10

end ThetLogos.TSTVertex
