import Mathlib.Tactic
import ThetLogos.TSTVertexSeat

/-!
# ThetLogos.SpinBondSeat — SPIN-B0: the two-site seat (definitions only)

The Spin Bond line, fired by Zero's word 2026-11-29 02:36 EST
("fire and run"). Charter of record:
`~/workspace/your_files/spin-bond-scoping-2026-11-29.md` — the
scoping dossier: object, menu, kills K-SPIN-BUILT-IN /
K-SPIN-WELD, fences.

TIER: finite-model grade. NO CLAIM beyond the finite statements
of this line. TWO SITES ONLY — no chain, no thermodynamic
limit, no phase claim, no statement about any physical system.
Dials 0/4 under every outcome.

## The seat

Two spin-½ sites: operators on `M₂(ℂ) ⊗ M₂(ℂ)`, seated as
matrices indexed by `Fin 2 × Fin 2`. The Pauli inputs are the
Q1′ DERIVED FACES — `E` (= σ₁) and `B` (= σ₂), the Cartesian
faces of the adjoint pair `(A, A*)` of `ThetLogos.TSTVertexSeat`,
together with that seat's grading `pauli3` (= σ₃, the operator
the Q1′ coupling theorem computed as the faces' commutator
coupling, `couplingOp E B = -2 • pauli3`). No Pauli matrix is
imported from anywhere else: the bond below is built from the
pair line's own objects, which is the weld this line tests
(K-SPIN-WELD).

This brick is definitions only: 0 strict by design.
-/

namespace ThetLogos.SpinBond

open Matrix
open scoped Kronecker

/-- The left lift: an operator `X` on site 1, `X ⊗ I`. -/
def liftL (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  X ⊗ₖ 1

/-- The right lift: an operator `X` on site 2, `I ⊗ X`. -/
def liftR (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  1 ⊗ₖ X

/-- **The bond operator** `σ₁⊗σ₁ + σ₂⊗σ₂ + σ₃⊗σ₃`, built from
the Q1′ derived faces: the first two terms are `E ⊗ E` and
`B ⊗ B` for the derived faces `E`, `B` of the adjoint pair, and
the third is the seat grading `pauli3` tensored with itself.
Nothing else enters the definition — in particular no spectrum,
no eigenvalue, and no swap operator is referenced here. -/
noncomputable def bond : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ThetLogos.TSTVertex.E ⊗ₖ ThetLogos.TSTVertex.E
    + ThetLogos.TSTVertex.B ⊗ₖ ThetLogos.TSTVertex.B
    + ThetLogos.TSTVertex.pauli3 ⊗ₖ ThetLogos.TSTVertex.pauli3

/-- **The swap operator** `P` on the two-site seat, by its entry
formula: entry `1` exactly where the column index is the row
index with the two sites exchanged, `0` elsewhere. -/
def swapM : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q => if q = Prod.swap p then (1 : ℂ) else 0

/-- `S₁ · S₂ = (1/4) • Bond` (with `S = σ/2` on each site). -/
noncomputable def spinDot : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (4 : ℂ)⁻¹ • bond

/-- The two-site Hamiltonian `H = J • (S₁ · S₂)`. `J` is an
INPUT parameter (a real number, cast to the seat); it is never
derived anywhere in this line. -/
noncomputable def ham (J : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (J : ℂ) • spinDot

/-- The basis vector at one two-site configuration `p`:
`1` at `p`, `0` elsewhere. -/
def basisVec (p : Fin 2 × Fin 2) : (Fin 2 × Fin 2) → ℂ :=
  fun q => if q = p then (1 : ℂ) else 0

/-- The (unnormalized) singlet vector `e₀₁ − e₁₀`. -/
def singlet : (Fin 2 × Fin 2) → ℂ :=
  basisVec (0, 1) - basisVec (1, 0)

/-- The (unnormalized) middle triplet vector `e₀₁ + e₁₀`. -/
def tripMid : (Fin 2 × Fin 2) → ℂ :=
  basisVec (0, 1) + basisVec (1, 0)

end ThetLogos.SpinBond
