import Mathlib.Tactic
import ThetLogos.ThermalStringB0

/-!
# ThetLogos.TSTVertexSeat — Q1′ brick M1a: the finite seat and the pair

Q1′ — the TST adjoint-pair vertex prove-or-kill test, fired by
Zero's word 2026-11-29 00:51 EST ("run it"). Contract of record:
`~/workspace/your_files/tst-b0-ruling-2026-11-28.md` (the ruling,
incl. Zero's Q1′ safeguard), the build-out
`~/workspace/your_files/tst-thermal-string-theory-buildout-2026-11-28.md`
(§3 Q1′ sharpened; §6 K-TST-VERTEX armed), and the quarter-turn
scoping dossier (K-TURN-BUILT-IN armed).

TIER: finite-model test grade. NO CLAIM beyond the finite
verdicts of this line. Finite results are FINITE results — never
promoted to continuum electromagnetism (B0 restriction 4).
Dials 0/4 under every outcome.

## The seat and the candidate (stated plainly)

The seat is the smallest honest operator algebra: `M₂(ℂ)`, with
grading `pauli3` (= σ₃; the corpus's own `pauliZ` shape, defined
here locally so this line is self-contained). The pair generator
is `A = !![0, 2; 0, 0]` (= 2e₁₂, the raising operator, doubled),
seated in B0's D0.4 structure as `vertex` with the seat's own
adjoint (`star`, conjugate transpose). The adjoint pair under
test is `(vertex.op, vertex.adjoint vertex.op) = (A, A*)`.

The two candidate observables are DERIVED from the pair by the
Cartesian split — the standard decomposition of an operator
into its two self-adjoint faces:

* `Eface X = (X + X*) / 2` (the self-adjoint face),
* `Bface X = (X − X*) / (2i)` (the anti-self-adjoint face,
  rotated back to self-adjoint).

`E := Eface A`, `B := Bface A`. Neither face is defined using
any turn, any inversion, or the other face: the split reads the
pair `(A, A*)` and nothing else. What the faces compute to
(σ₁ and σ₂) is proved in `ThetLogos.TSTVertexFaces`, not
installed here.

This brick is definitions only.
-/

namespace ThetLogos.TSTVertex

/-- σ₁ on the seat. (The corpus's `pauliX` shape, defined
locally; this line is self-contained.) -/
def pauli1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- σ₂ on the seat. -/
def pauli2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- σ₃ on the seat: the seat's grading. (The corpus's `pauliZ`
shape.) -/
def pauli3 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The pair generator `A = 2e₁₂`: the canonical non-self-adjoint
operator on the seat — the raising operator, doubled. Its
adjoint pair `(A, A*)` is the vertex under test. -/
def A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 2; 0, 0]

/-- The B0 adjoint-pair vertex (D0.4) on this seat: the adjoint
is the seat's own `star`, the designated operator is `A`, and
involutivity is `star_star`. The pair under test is
`(vertex.op, vertex.adjoint vertex.op)`. -/
def vertex : ThetLogos.ThermalStringB0.AdjointPairVertex
    (Matrix (Fin 2) (Fin 2) ℂ) where
  adjoint := star
  op := A
  adjoint_adjoint := fun x => star_star x

/-- The Cartesian E-face of an operator: `(X + X*) / 2`.
Defined from the adjoint pair `(X, X*)` alone — no turn, no
inversion, no other face is referenced. -/
noncomputable def Eface (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℂ)⁻¹ • (X + star X)

/-- The Cartesian B-face of an operator: `(X − X*) / (2i)`,
written with the scalar `−i · (2)⁻¹` (the same number:
`2i · (−i/2) = 1`). Defined from the adjoint pair `(X, X*)`
alone. -/
noncomputable def Bface (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-Complex.I * (2 : ℂ)⁻¹) • (X - star X)

/-- **The derived E observable**: the E-face of the vertex's
operator, `E = Eface vertex.op`. Derived from the adjoint pair
by the Cartesian split; nothing else enters. -/
noncomputable def E : Matrix (Fin 2) (Fin 2) ℂ := Eface vertex.op

/-- **The derived B observable**: the B-face of the vertex's
operator, `B = Bface vertex.op`. Derived from the adjoint pair
by the Cartesian split; nothing else enters. In particular `B`
is NOT defined as any turn of `E`. -/
noncomputable def B : Matrix (Fin 2) (Fin 2) ℂ := Bface vertex.op

end ThetLogos.TSTVertex
