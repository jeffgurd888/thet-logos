import Mathlib.Tactic
import ThetLogos.TSTVertexCoupling
import ThetLogos.TSTVertexNoUniversal
import ThetLogos.TSTVertexTurn
import ThetLogos.QuarterTurnPair

/-!
# ThetLogos.VertexNinetyPin — the 90° vertex, Brick 1: the C1 seat
# and the C2 first target theorem

**Ruling executed: the 90° vertex family, RULED by Zero
2026-12-31 01:32 EST.** **C1 RULED** — the vertex carries a
complex structure `J` with `J² = −1`, WITH the intertwining
clause (J intertwines the adjoint pair's two legs), seated
first. **C2** — the anticommutation relation — is the first
target theorem under C1, and is this brick's headline
(`anticommute_E_B`). **C3 stands KILLED (K-VERTEX-TRIVIAL);
it is not revived, not used, and not cited as a candidate
anywhere in this brick.** Scope of record:
`~/workspace/your_files/vertex-90-scope-2026-12-31.md` (§2–§3,
Brick 1 only).

TIER: finite-model test grade, the Q1′ line's standing grade.
NO CLAIM beyond the finite verdicts of this line. Finite
results are FINITE results — never promoted. **Dial-ineligible**
(pre-registered in the scope): these theorems close no part of
any official statement. Dials 1/4, moved 0. NO CLAIM.

## The seat and the definition

The carrier is the Q1′ operator seat `M₂(ℂ)`, and the pair is
the adjoint pair `(A, A*)` seated in `ThetLogos.TSTVertexSeat`,
whose Cartesian faces `E = Eface A` and `B = Bface A` are
DERIVED from the pair by the split alone (computed in
`ThetLogos.TSTVertexFaces`: `E = σ₁`, `B = σ₂`). This brick's
single definition is

`J := E * B` —

the product of the pair's two derived faces. **J is derived,
not installed**: nothing is declared, no hypothesis is a
definition field, and the intertwining clause is stated and
proved as theorems about J's action on the faces (§"intertwining"
below). If any part of the clause had failed, this brick would
report a kill, not quietly redefine J.

**Disclosed on the face (K-VERTEX-COSTUME guard):** the
definition of J mentions only the pair's derived faces and the
seat's own product; J adds no import beyond the Q1′ seat's
standing contents. The seat `M₂(ℂ)` itself carries `ℂ` — that
is the Q1′ line's standing finite-model grade, disclosed here
as the Q1′ headers disclose it, not a new import by this brick.
No inner product, norm, or angle appears in any statement or
proof (K-VERTEX-GEOMETRY guard): orthogonality appears only as
anticommutation, `J² = −1`, and no-real-eigenvalue.

## The falsifiability exhibit (K-VERTEX-TRIVIAL's standing guard)

The same construction FAILS on the same seat for the witness
pair `(1 + i)•σ₁` of `ThetLogos.TSTVertexNoUniversal`: both of
its faces are `σ₁`, its face-product is the identity, and its
square is `+1 ≠ −1` (`witness_prod`, `witness_prod_sq`,
`witness_no_J`). The C1 package is a property THIS pair has
and another pair on the same seat lacks — existence is
falsifiable in-tree.

**One correction to the scope, on the face:** the scope's §3.15
stated the witness face-product's value as `σ₁`. Entry
computation on the seat gives `σ₁ * σ₁ = 1`: the product is the
identity, not `σ₁`. `witness_prod` is therefore stated with the
computed value `1`. The falsifiability content is unchanged —
indeed sharper: the witness product IS `+1`, so its square is
`+1 ≠ −1` on the nose. Nothing was weakened; a false statement
was not proved.
-/

namespace ThetLogos.VertexNinety

open ThetLogos.TSTVertex

/-- **The vertex operator (the C1 seat's single definition).**
`J := E * B`, the product of the adjoint pair's two derived
Cartesian faces. Derived, not installed: the faces come from
the pair `(A, A*)` by the Cartesian split alone, and J is
their product in the seat's own algebra. -/
noncomputable def J : Matrix (Fin 2) (Fin 2) ℂ := E * B

/-! ## Auxiliary Pauli computation (in-module, entry computation) -/

/-- `σ₁ * σ₁ = 1` on the seat, by entry computation. -/
theorem pauli1_mul_self : pauli1 * pauli1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli1, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, Complex.I_mul_I] <;> norm_num [Complex.ext_iff]

/-- The face-plane coordinates read off exactly:
`coords (x • E + y • B) = (x, y)`, by entry computation via
`E_eq` / `B_eq`. -/
theorem coords_face (x y : ℂ) : coords (x • E + y • B) = (x, y) := by
  rw [E_eq, B_eq]
  ext <;> apply Complex.ext <;>
    simp [coords, pauli1, pauli2, Matrix.add_apply, Matrix.smul_apply,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.inv_re, Complex.inv_im, Complex.ofReal_re,
      Complex.ofReal_im] <;> ring

/-! ## The C1 package -/

/-- **C1, the computation:** `J = i•σ₃` — one rewrite from the
in-tree `E_mul_B`. -/
theorem J_eq : J = Complex.I • pauli3 := E_mul_B

/-- **The C1 equation: `J * J = -1`.** A theorem about a
pair-derived operator, by entry computation from `J_eq`. -/
theorem J_sq : J * J = -1 := by
  rw [J_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli3, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      Matrix.neg_apply, Matrix.one_apply,
      Complex.I_mul_I] <;> norm_num [Complex.ext_iff]

/-- Four turns is home: `J * J * J * J = 1`, from `J_sq`. -/
theorem J_pow_four : J * J * J * J = 1 := by
  have h : J * J * J * J = (J * J) * (J * J) := Matrix.mul_assoc _ _ _
  rw [h, J_sq]
  simp

/-- The induced turn has period dividing 4 on every operator:
`X * (J * J * J * J) = X`. -/
theorem mul_J_four (X : Matrix (Fin 2) (Fin 2) ℂ) :
    X * (J * J * J * J) = X := by
  rw [J_pow_four, Matrix.mul_one]

/-- `J ≠ 0` — the vertex operator is not the zero seat. -/
theorem J_ne_zero : J ≠ 0 := by
  rw [J_eq]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [pauli3, Matrix.smul_apply] at h00

/-- **J is not a real matrix:** its `(0,0)` entry is `i` itself
— the complex structure made entrywise-explicit. In particular
J is not a leg-wise real scalar (K-VERTEX-TRIVIAL guard). -/
theorem J_entry : J 0 0 = Complex.I := by
  rw [J_eq]
  simp [pauli3, Matrix.smul_apply]

/-! ## The intertwining clause (theorems, not definition fields) -/

/-- **Intertwining, right action on E:** `E * J = B` — right
multiplication by J moves the E-face onto the B-face, by entry
computation. With `B ≠ 0`, `B ≠ E`, this is the move no leg-wise
scalar makes (K-VERTEX-TRIVIAL guard). -/
theorem E_mul_J : E * J = B := by
  show E * (E * B) = B
  rw [E_eq, B_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli1, pauli2, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.I_mul_I] <;> norm_num [Complex.ext_iff]

/-- **Intertwining, right action on B:** `B * J = -E` — the
quarter-turn sign pattern of `pairTurn`: E ↦ B, B ↦ −E. -/
theorem B_mul_J : B * J = -E := by
  show B * (E * B) = -E
  rw [E_eq, B_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli1, pauli2, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.neg_apply, Complex.I_mul_I] <;> norm_num [Complex.ext_iff]

/-- **Intertwining, left action on E:** `J * E = -B` — left
multiplication by J is the inverse turn. -/
theorem J_mul_E : J * E = -B := by
  show (E * B) * E = -B
  rw [E_eq, B_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli1, pauli2, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.neg_apply, Complex.I_mul_I] <;> norm_num [Complex.ext_iff]

/-- **Intertwining, left action on B:** `J * B = E`. -/
theorem J_mul_B : J * B = E := by
  show (E * B) * B = E
  rw [E_eq, B_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli1, pauli2, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.I_mul_I] <;> norm_num [Complex.ext_iff]

/-- **J anticommutes with the E-face:** `J * E + E * J = 0`
(corollary of the two actions). A leg-wise scalar commutes or
annihilates; J anticommutes, with `E ≠ 0` and `J ≠ 0`
(K-VERTEX-TRIVIAL guard). -/
theorem anticommute_J_E : J * E + E * J = 0 := by
  rw [J_mul_E, E_mul_J, neg_add_cancel]

/-- **J anticommutes with the B-face:** `J * B + B * J = 0`. -/
theorem anticommute_J_B : J * B + B * J = 0 := by
  rw [J_mul_B, B_mul_J, add_neg_cancel]

/-- **The turn law on the whole face plane:** right
multiplication by J acts on face coordinates exactly as
`pairTurn (a, b) = (−b, a)`. -/
theorem face_turn (a b : ℂ) :
    (a • E + b • B) * J = (-b) • E + a • B := by
  rw [Matrix.add_mul, smul_mul_assoc, smul_mul_assoc, E_mul_J, B_mul_J,
    smul_neg, ← neg_smul]
  exact add_comm _ _

/-- **The weld to `QuarterTurnPair`:** the operator seat and
the pair seat tell the same turn — the coordinates of the
turned face-plane element are `pairTurn` of its coordinates. -/
theorem coords_face_turn (a b : ℂ) :
    coords ((a • E + b • B) * J) = pairTurn (a, b) := by
  rw [face_turn, coords_face]
  rfl

/-! ## C2 — the first target theorem under C1 (headline) -/

/-- **C2 ITSELF (the headline).** The derived faces
anticommute: `E * B + B * E = 0`, from the in-tree products
`E_mul_B` and `B_mul_E`. Nondegeneracy is on the face:
`E_ne_zero`, `B_ne_zero` (in-tree) and `E_mul_B_ne_zero` below
exclude the `{f, g} = 0`-with-`fg = 0` counterfeit. -/
theorem anticommute_E_B : E * B + B * E = 0 := by
  rw [E_mul_B, B_mul_E, ← add_smul]
  simp

/-- The faces' product is nonzero: `E * B ≠ 0` — `J_ne_zero`
read through the definition. -/
theorem E_mul_B_ne_zero : E * B ≠ 0 := J_ne_zero

/-- **C2's first corollary:** the cross term dies —
`(E + B) * (E + B) = E * E + B * B`, the metric-free
Pythagorean shadow. -/
theorem cross_term_dies : (E + B) * (E + B) = E * E + B * B := by
  calc (E + B) * (E + B) = E * E + (E * B + B * E) + B * B := by
        noncomm_ring
    _ = E * E + B * B := by rw [anticommute_E_B]; simp

/-- The faces' commutator is twice the vertex operator:
`E * B - B * E = 2 • J` — C2 welded to the in-tree coupling
(`couplingOp E B = i • (E*B − B*E) = −2•σ₃`, `coupling_eq`). -/
theorem commutator_eq : E * B - B * E = 2 • J := by
  show E * B - B * E = 2 • (E * B)
  rw [E_mul_B, B_mul_E]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli3, Matrix.smul_apply, Matrix.sub_apply,
      Complex.I_mul_I] <;> norm_num [Complex.ext_iff]

/-! ## No fixed face (the metric-free "orthogonal") -/

/-- **No real eigenvalue:** the vertex leaves no direction
alone. If `J * X = λ • X` for a real `λ`, then `X = 0`:
left-multiplying by J gives `(λ² + 1) • X = 0` via `J_sq`, and
`λ² + 1 ≠ 0` in `ℂ` since its real part is `λ² + 1 > 0`. -/
theorem no_real_eigen (lam : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ)
    (h : J * X = (lam : ℂ) • X) : X = 0 := by
  have h2 : (J * J) * X = (lam : ℂ) • ((lam : ℂ) • X) := by
    calc (J * J) * X = J * (J * X) := Matrix.mul_assoc J J X
      _ = J * ((lam : ℂ) • X) := by rw [h]
      _ = (lam : ℂ) • (J * X) := Matrix.mul_smul J _ X
      _ = (lam : ℂ) • ((lam : ℂ) • X) := by rw [h]
  rw [J_sq, smul_smul] at h2
  have h3 : (-1 : Matrix (Fin 2) (Fin 2) ℂ) * X = -X := by simp
  rw [h3] at h2
  have h4 : ((lam : ℂ) ^ 2 + 1) • X = 0 := by
    rw [pow_two, add_smul, one_smul, ← h2]
    exact neg_add_cancel X
  have hne : ((lam : ℂ) ^ 2 + 1) ≠ 0 := by
    intro hs
    have hre := congrArg Complex.re hs
    simp [pow_two, Complex.add_re, Complex.mul_re, Complex.one_re,
      Complex.ofReal_re, Complex.ofReal_im] at hre
    nlinarith [sq_nonneg lam]
  rcases smul_eq_zero.mp h4 with hsc | hX
  · exact absurd hsc hne
  · exact hX

/-! ## The falsifiability exhibit (the witness pair has no J) -/

/-- **The witness pair's face-product is the identity** — NOT
a vertex operator: on the same seat, the pair `(1 + i)•σ₁` has
both faces equal to `σ₁` (`Eface_scaled_pauli1`,
`Bface_scaled_pauli1`), and `σ₁ * σ₁ = 1`. (The scope stated
this value as `σ₁`; the seat computes `1` — see the header.) -/
theorem witness_prod :
    Eface ((1 + Complex.I) • pauli1) * Bface ((1 + Complex.I) • pauli1)
      = 1 := by
  rw [Eface_scaled_pauli1, Bface_scaled_pauli1]
  exact pauli1_mul_self

/-- **The witness product squares to `+1`:** the C1
construction, run on the witness pair, lands on `+1`. -/
theorem witness_prod_sq :
    (Eface ((1 + Complex.I) • pauli1) * Bface ((1 + Complex.I) • pauli1)) *
      (Eface ((1 + Complex.I) • pauli1) * Bface ((1 + Complex.I) • pauli1))
      = 1 := by
  rw [witness_prod]
  exact mul_one _

/-- **The witness pair has no J:** its face-product does NOT
square to `−1`. Had this computation come out `−1` instead,
K-VERTEX-TRIVIAL would be re-armed against this seat. -/
theorem witness_no_J :
    ¬ (Eface ((1 + Complex.I) • pauli1) * Bface ((1 + Complex.I) • pauli1)) *
        (Eface ((1 + Complex.I) • pauli1) * Bface ((1 + Complex.I) • pauli1))
        = -1 := by
  rw [witness_prod_sq]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.one_apply, Matrix.neg_apply] at h00
  norm_num [Complex.ext_iff] at h00

end ThetLogos.VertexNinety
