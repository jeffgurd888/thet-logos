import Mathlib.Tactic
import ThetLogos.ConnectionCurvatureSeatPin

/-!
# NonabelianCommutatorSeatPin — the commutator term, priced

Ledger 293 census (ruler) 17,415/923. NO CLAIM, dials 1/4,
moved 0. Plain logical name for the final concept: a
*nonabelian* connection takes matrix values, and its
curvature carries one term the abelian seat of ledger 293
cannot see — the commutator `[Aμ, Aν] = Aμ Aν - Aν Aμ`.
This pin prices that term exactly. For matrices over `ℝ`
the commutator vanishes on the diagonal, is antisymmetric,
additive and homogeneous in each argument, vanishes exactly
when the two matrices commute, and satisfies the Jacobi
identity. Scalar matrices commute with everything, so the
abelian (Circle/scalar) seat is exactly the seat where the
term dies. The full affine nonabelian curvature
`F μ ν = (M ν μ - M μ ν) + [a μ, a ν]` is antisymmetric,
vanishes on the diagonal, and reduces to the abelian
curvature when the constant parts commute. Kills at same
volume: the commutator term is not decoration — a constant
connection with zero abelian curvature can carry nonzero
nonabelian curvature purely from noncommuting constant
parts; and nonzero connection does not force curvature —
one repeated nonzero matrix in every direction is flat.
No general smooth matrix connection, covariant derivative,
holonomy, gauge group action by conjugation, continuum
limit, interacting bundle or mass gap is constructed.
NOT continuum QFT, NOT Yang–Mills, NOT Clay.
-/
namespace ThetLogos

/-- The commutator of two matrices: `X Y - Y X`. This is
the term that separates nonabelian curvature from abelian. -/
def matrixCommutator {n : Type*} [Fintype n] [DecidableEq n]
    (X Y : Matrix n n ℝ) : Matrix n n ℝ :=
  X * Y - Y * X

/-- Nonabelian curvature of an affine matrix connection:
constant parts `a μ`, linear parts `M μ ν` (derivative of
component `μ` in direction `ν`). Curvature is the
antisymmetrised derivative plus the commutator term. -/
def nonabelianCurvature {n : Type*} [Fintype n] [DecidableEq n]
    (a : Fin 4 → Matrix n n ℝ)
    (M : Fin 4 → Fin 4 → Matrix n n ℝ) (μ ν : Fin 4) :
    Matrix n n ℝ :=
  (M ν μ - M μ ν) + matrixCommutator (a μ) (a ν)

/-- Nothing fails to commute with itself. -/
theorem matrixCommutator_self {n : Type*} [Fintype n]
    [DecidableEq n] (X : Matrix n n ℝ) :
    matrixCommutator X X = 0 := by
  simp [matrixCommutator]

/-- The commutator is antisymmetric in its two arguments. -/
theorem matrixCommutator_antisymm {n : Type*} [Fintype n]
    [DecidableEq n] (X Y : Matrix n n ℝ) :
    matrixCommutator X Y = -matrixCommutator Y X := by
  simp only [matrixCommutator]
  noncomm_ring

/-- The commutator is additive in its first argument. -/
theorem matrixCommutator_add_left {n : Type*} [Fintype n]
    [DecidableEq n] (X Y Z : Matrix n n ℝ) :
    matrixCommutator (X + Y) Z
      = matrixCommutator X Z + matrixCommutator Y Z := by
  simp [matrixCommutator, add_mul, mul_add]
  noncomm_ring

/-- The commutator is additive in its second argument. -/
theorem matrixCommutator_add_right {n : Type*} [Fintype n]
    [DecidableEq n] (X Y Z : Matrix n n ℝ) :
    matrixCommutator X (Y + Z)
      = matrixCommutator X Y + matrixCommutator X Z := by
  simp [matrixCommutator, add_mul, mul_add]
  noncomm_ring

/-- The commutator is homogeneous: scaling one argument
scales the commutator by the same factor. -/
theorem matrixCommutator_smul_left {n : Type*} [Fintype n]
    [DecidableEq n] (c : ℝ) (X Y : Matrix n n ℝ) :
    matrixCommutator (c • X) Y
      = c • matrixCommutator X Y := by
  simp [matrixCommutator, smul_mul_assoc, mul_smul_comm,
    smul_sub]

/-- Zero commutes with everything. -/
theorem matrixCommutator_zero_left {n : Type*} [Fintype n]
    [DecidableEq n] (Y : Matrix n n ℝ) :
    matrixCommutator 0 Y = 0 := by
  simp [matrixCommutator]

/-- The commutator vanishes exactly when the matrices
commute — priced, neither smaller nor larger. -/
theorem matrixCommutator_eq_zero_iff_commute {n : Type*}
    [Fintype n] [DecidableEq n] (X Y : Matrix n n ℝ) :
    matrixCommutator X Y = 0 ↔ Commute X Y := by
  constructor
  · intro h
    have : X * Y = Y * X := by
      simpa [matrixCommutator, sub_eq_zero] using h
    exact this
  · intro h
    simp [matrixCommutator, h.eq]

/-- Jacobi identity: the cyclic sum of double commutators
vanishes. This is the algebraic heart of the Bianchi
identity at this seat. -/
theorem matrixCommutator_jacobi {n : Type*} [Fintype n]
    [DecidableEq n] (X Y Z : Matrix n n ℝ) :
    matrixCommutator X (matrixCommutator Y Z)
      + matrixCommutator Y (matrixCommutator Z X)
      + matrixCommutator Z (matrixCommutator X Y) = 0 := by
  simp only [matrixCommutator, mul_sub, sub_mul]
  noncomm_ring

/-- Kill, abelian side: scalar matrices commute with
everything. The Circle/scalar seat is exactly where the
nonabelian term dies. -/
theorem matrixCommutator_scalar_eq_zero {n : Type*}
    [Fintype n] [DecidableEq n] (c : ℝ)
    (Y : Matrix n n ℝ) :
    matrixCommutator (c • (1 : Matrix n n ℝ)) Y = 0 := by
  rw [matrixCommutator, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, sub_self]

/-- The seat is not vacuous: some pair of `2 × 2` matrices
genuinely does not commute. The raising and lowering
matrices have commutator `diag(1, -1)`. -/
theorem exists_noncommuting_pair :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℝ,
      matrixCommutator X Y ≠ 0 := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [matrixCommutator, Matrix.mul_apply,
    Fin.sum_univ_two] at h00

/-- Nonabelian curvature vanishes on the diagonal: no
direction curves against itself, commutator included. -/
theorem nonabelianCurvature_self {n : Type*} [Fintype n]
    [DecidableEq n] (a : Fin 4 → Matrix n n ℝ)
    (M : Fin 4 → Fin 4 → Matrix n n ℝ) (μ : Fin 4) :
    nonabelianCurvature a M μ μ = 0 := by
  simp [nonabelianCurvature, matrixCommutator_self]

/-- Nonabelian curvature is antisymmetric in its two
directions. -/
theorem nonabelianCurvature_antisymm {n : Type*}
    [Fintype n] [DecidableEq n]
    (a : Fin 4 → Matrix n n ℝ)
    (M : Fin 4 → Fin 4 → Matrix n n ℝ) (μ ν : Fin 4) :
    nonabelianCurvature a M μ ν
      = -nonabelianCurvature a M ν μ := by
  rw [nonabelianCurvature, nonabelianCurvature,
    matrixCommutator_antisymm]
  noncomm_ring

/-- When the constant parts commute, nonabelian curvature
reduces exactly to the abelian curvature of ledger 293:
the commutator term contributes nothing. -/
theorem nonabelianCurvature_eq_abelian_of_commute
    {n : Type*} [Fintype n] [DecidableEq n]
    (a : Fin 4 → Matrix n n ℝ)
    (M : Fin 4 → Fin 4 → Matrix n n ℝ) (μ ν : Fin 4)
    (h : Commute (a μ) (a ν)) :
    nonabelianCurvature a M μ ν = M ν μ - M μ ν := by
  rw [nonabelianCurvature,
    (matrixCommutator_eq_zero_iff_commute _ _).mpr h,
    add_zero]

/-- Kill: the commutator term is not decoration. A
constant connection (zero linear part, so zero abelian
curvature) whose constant parts do not commute carries
nonzero nonabelian curvature from the commutator alone.
The abelian seat of ledger 293 cannot see this curvature. -/
theorem exists_curvature_from_commutator_only :
    ∃ a : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ,
      nonabelianCurvature a 0 0 1 ≠ 0 := by
  refine ⟨fun μ => if μ = 0 then !![0, 1; 0, 0]
    else !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [nonabelianCurvature, matrixCommutator,
    Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Kill: nonzero connection does not force curvature.
The same nonzero matrix in every direction, with zero
linear part, is flat: a matrix commutes with itself. -/
theorem exists_nonzero_flat_nonabelian_connection :
    ∃ a : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ,
      a ≠ 0 ∧ ∀ μ ν, nonabelianCurvature a 0 μ ν = 0 := by
  refine ⟨fun _ => !![0, 1; 0, 0], ?_, fun μ ν => ?_⟩
  · intro h
    have h1 := congrFun h 0
    have h00 := congrFun (congrFun h1 0) 1
    simp at h00
  · simp [nonabelianCurvature, matrixCommutator_self]

def NonabelianCommutatorSeatCeiling : Prop := True
end ThetLogos
