import Mathlib.Tactic
import ThetLogos.TSTVertexFaces

/-!
# ThetLogos.TSTVertexNoUniversal — Q1′ brick M3: the universal form, KILLED

Sub-verdict (a) of Q1′ was proved in brick M2 in its
EXISTENTIAL form: this seat's derived pair satisfies the turn
relation. This brick kills the UNIVERSAL form at full rank:

**No operator on the E-face alone can produce the B-face.**
The pairs `A = 2e₁₂` and `(1 + i)•σ₁` have the SAME E-face
(`σ₁`) but DIFFERENT B-faces (`σ₂` versus `σ₁`). So there is no
function `f` of the E-face — in particular no turn defined on
the E-face's seat, and no turn the pair-vertex carries by
itself, without the graded seat around it — with
`Bface X = f (Eface X)` for all `X`.

This is the honest boundary of the Q1′ (a) verdict: the turn
relation is a property of duality-aligned pairs on the graded
seat, not a consequence of adjoint-pair-hood alone.
K-TST-VERTEX fires against the universal reading; the
existential reading of brick M2 stands.
-/

namespace ThetLogos.TSTVertex

/-- The E-face of σ₁ is σ₁ itself (σ₁ is self-adjoint). -/
theorem Eface_pauli1 : Eface pauli1 = pauli1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Eface, pauli1, Matrix.star_apply] <;> norm_num [Complex.ext_iff]

/-- The B-face of σ₁ is zero (σ₁ has no anti-self-adjoint
part). -/
theorem Bface_pauli1 : Bface pauli1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Bface, pauli1, Matrix.star_apply]

/-- The second witness pair: `X = (1 + i)•σ₁` has E-face σ₁ —
the same E-face as `A`. -/
theorem Eface_scaled_pauli1 :
    Eface ((1 + Complex.I) • pauli1) = pauli1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Eface, pauli1, Matrix.star_apply, Matrix.smul_apply,
      Complex.I_mul_I] <;> norm_num [Complex.ext_iff]

/-- …but its B-face is σ₁, not σ₂: `(X − X*)/(2i) = σ₁`. -/
theorem Bface_scaled_pauli1 :
    Bface ((1 + Complex.I) • pauli1) = pauli1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Bface, pauli1, Matrix.star_apply, Matrix.smul_apply,
      Complex.I_mul_I] <;> norm_num [Complex.ext_iff]

/-- σ₁ ≠ σ₂ on this seat (entry (0,1): `1 ≠ −i`). -/
theorem pauli1_ne_pauli2 : pauli1 ≠ pauli2 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [pauli1, pauli2] at h01
  norm_num [Complex.ext_iff] at h01

/-- **The universal turn form is FALSE on this seat.** There
is no function of the E-face that returns the B-face for every
operator: the two witness pairs share an E-face and differ in
the B-face. In particular, no turn defined on the E-seat alone
— and no structure the bare adjoint pair carries by itself —
makes `B = turn E` a theorem for all pairs. The turn of
brick M2 lives on the pair seat / graded seat, and the
relation holds there for duality-aligned pairs only. -/
theorem no_universal_turn :
    ¬ ∃ f : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      ∀ X, Bface X = f (Eface X) := by
  rintro ⟨f, hf⟩
  have hA := hf A
  have hX := hf ((1 + Complex.I) • pauli1)
  rw [Eface_scaled_pauli1, Bface_scaled_pauli1] at hX
  have hE : Eface A = pauli1 := E_eq
  have hB : Bface A = pauli2 := B_eq
  rw [hE, hB] at hA
  exact pauli1_ne_pauli2 (hX.trans hA.symm)

end ThetLogos.TSTVertex
