import Mathlib.Tactic
import ThetLogos.TSTVertexFaces
import ThetLogos.ThermalStringB0

/-!
# ThetLogos.TSTVertexCoupling — Q1′ brick M5: sub-verdict (c), the coupling

Sub-verdict (c) asks whether a coupling between the derived
faces comes OUT of the pair's own algebra — commutator /
product / flux-shaped, the corpus's native shape being
`φ = i[K, D]` — rather than remaining a free parameter.

The coupling operation of this seat is the flux-shaped
commutator form itself, as a function of two operators:

`couplingOp X Y = i • (X * Y − Y * X)`.

It is defined from the algebra of the seat alone (product,
commutator, the scalar `i`): it is not a parameter, and no
value was chosen for the pair. This brick computes its value
on the derived faces:

* `E * B = i•σ₃` and `B * E = −i•σ₃` (entry computations from
  the computed faces);
* **`couplingOp E B = −2•σ₃ ≠ 0`** — the coupling of the
  derived pair is a definite, nonzero operator, and it is
  (minus twice) the seat's grading: the pair's own algebra
  returns the grading that defined the turn. Nothing in the
  chain chose this value; it is computed.

The capstone welds the result into B0's D0.5 seat:
`fieldObs` is a `FieldObservables` whose electric and
magnetic observables are the derived faces, whose
representation is the identity, and whose coupling SLOT —
a function slot in B0's definition, uninterpreted at
definition-lock grade — is filled by `couplingOp`, the
algebra operation above. Its value on the derived faces is
the theorem `fieldObs_coupling`.

Note the division of labor, stated plainly: the P3
specification's coupling slot (`Option κ`) remains `none`,
as that specification requires (brick M4b). The derived
coupling lives here, in the D0.5 function slot and in the
theorem above. Whether a future specification should be
amended to carry it is a ruling for Zero, not a move this
brick makes.
-/

namespace ThetLogos.TSTVertex

/-- The seat's coupling operation: the flux-shaped commutator
form `couplingOp X Y = i • (X * Y − Y * X)`. Defined from the
operator algebra alone — product, commutator, and the scalar
`i`. It is a function of the two observables, not a chosen
parameter. -/
def couplingOp (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.I • (X * Y - Y * X)

/-- The derived faces multiply to the grading, first order:
`E * B = i•σ₃` (entry computation from the computed faces). -/
theorem E_mul_B : E * B = Complex.I • pauli3 := by
  rw [E_eq, B_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli1, pauli2, pauli3, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.smul_apply, Complex.I_mul_I] <;> norm_num [Complex.ext_iff]

/-- The derived faces multiply to the grading, second order:
`B * E = −i•σ₃`. The two orders differ — the faces do not
commute, which is what makes the coupling below nonzero. -/
theorem B_mul_E : B * E = -Complex.I • pauli3 := by
  rw [E_eq, B_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli1, pauli2, pauli3, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.smul_apply, Complex.I_mul_I] <;> norm_num [Complex.ext_iff]

/-- **Sub-verdict (c) — the derived coupling.**
`couplingOp E B = −2•σ₃`: the coupling of the derived pair,
computed from the pair's own algebra, is a definite operator
— minus twice the seat's grading. It was not chosen, tuned,
or inserted: the definitions of `E`, `B`, and `couplingOp`
nowhere mention `pauli3`. -/
theorem coupling_eq : couplingOp E B = -2 • pauli3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [couplingOp, E_eq, B_eq, pauli1, pauli2, pauli3,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      Matrix.sub_apply, Complex.I_mul_I] <;> norm_num [Complex.ext_iff]

/-- The derived coupling is nonzero: the derived pair is
genuinely coupled, not the content-free zero candidate. -/
theorem coupling_ne_zero : couplingOp E B ≠ 0 := by
  rw [coupling_eq]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [pauli3, Matrix.smul_apply] at h00

/-- **The B0 D0.5 weld.** The derived pair seated in B0's
`FieldObservables`: the electric and magnetic observables are
the derived faces `E` and `B`; the representation is the
identity on the operator seat; the coupling slot — a
function slot at definition-lock grade — is filled by
`couplingOp`, the seat's own flux-shaped commutator
operation, derived in Q1′ as B0 restriction 2 requires. -/
noncomputable def fieldObs : ThetLogos.ThermalStringB0.FieldObservables where
  obs := Matrix (Fin 2) (Fin 2) ℂ
  rep := Matrix (Fin 2) (Fin 2) ℂ
  electric := E
  magnetic := B
  representation := id
  coupling := couplingOp

/-- The D0.5 coupling, evaluated on the derived faces, is
the derived coupling of this brick: `−2•σ₃`. -/
theorem fieldObs_coupling :
    fieldObs.coupling fieldObs.electric fieldObs.magnetic
      = -2 • pauli3 := by
  show couplingOp E B = -2 • pauli3
  exact coupling_eq

end ThetLogos.TSTVertex
