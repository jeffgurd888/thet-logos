import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel

/-!
# DG01 LocalConnectionCompatibilitySeat — Campaign A, DG-01

Separate seat file, NOT integrated. Census of record 17,445
(ledger 295) unchanged by this file. NO CLAIM, dials 1/4.

Mathlib audit summary (see DG01-audit.md): smooth manifolds
(`IsManifold`, `ContMDiff`), Lie groups
(`Geometry/Manifold/Algebra/LieGroup.lean`), vector bundles
and a `CovariantDerivative` structure exist; differential
forms exist on normed spaces (`extDeriv`), not yet as smooth
forms on manifolds with a wedge algebra in the needed form;
no principal-bundle interface was found. So DG-01's first
seat is the algebraic heart that any smooth construction
must satisfy: local connection forms `A i` on charts `i`,
transition matrices `g i j` with inverses `ginv i j`, and
Maurer–Cartan correction terms `θ i j` (standing for
`-(dg) g⁻¹`), compatible when

  `A j x = g i j x * A i x * ginv i j x + θ i j x`.

Smoothness, chart overlaps, and the identification
`θ = -(dg) g⁻¹` are explicit unresolved obligations, not
assumed here. What is proved: compatibility determines each
local form from any other, the correction term is forced,
compatibility composes across three charts under the cocycle
laws, and the trivial-transition case is exact.
-/

namespace DG01

variable {ι M : Type*} {n : ℕ}

/-- Local connection forms `A i x` (matrix-valued, one chart
index `i`, base point `x`) are compatible under transitions
`g i j x` with inverse `ginv i j x` and correction `θ i j x`
when each form is the conjugate of the other plus the
correction — the algebraic content of
`A^g = g A g⁻¹ - (dg) g⁻¹`. -/
def LocalConnectionCompatible
    (A : ι → M → Matrix (Fin n) (Fin n) ℝ)
    (g ginv θ : ι → ι → M → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j x, A j x = g i j x * A i x * ginv i j x + θ i j x

/-- Compatibility determines the form on chart `j` from the
form on chart `i`: two compatible families agreeing on one
chart agree everywhere the transitions reach. -/
theorem localForm_determined
    {A B : ι → M → Matrix (Fin n) (Fin n) ℝ}
    {g ginv θ : ι → ι → M → Matrix (Fin n) (Fin n) ℝ}
    (hA : LocalConnectionCompatible A g ginv θ)
    (hB : LocalConnectionCompatible B g ginv θ)
    (i : ι) (h : ∀ x, A i x = B i x) (j : ι) (x : M) :
    A j x = B j x := by
  rw [hA i j x, hB i j x, h x]

/-- The correction term is forced by the local forms and the
transition: `θ i j x = A j x - g A i x g⁻¹`. No freedom. -/
theorem correctionTerm_forced
    {A : ι → M → Matrix (Fin n) (Fin n) ℝ}
    {g ginv θ : ι → ι → M → Matrix (Fin n) (Fin n) ℝ}
    (hA : LocalConnectionCompatible A g ginv θ) (i j : ι) (x : M) :
    θ i j x = A j x - g i j x * A i x * ginv i j x := by
  rw [hA i j x]; abel

/-- Self-compatibility on one chart forces the correction to
be the defect of conjugation: with identity transition the
correction vanishes. -/
theorem correctionTerm_self_identity
    {A : ι → M → Matrix (Fin n) (Fin n) ℝ}
    {θ : ι → ι → M → Matrix (Fin n) (Fin n) ℝ}
    (hA : LocalConnectionCompatible A (fun _ _ _ => 1)
      (fun _ _ _ => 1) θ) (i : ι) (x : M) :
    θ i i x = 0 := by
  have h := hA i i x
  simp only [Matrix.one_mul, Matrix.mul_one] at h
  exact (add_eq_left.mp h.symm)

/-- Trivial transitions with zero correction: compatible
local forms are one global form, chart-independent. -/
theorem globalForm_of_trivialTransition
    {A : ι → M → Matrix (Fin n) (Fin n) ℝ}
    (hA : LocalConnectionCompatible A (fun _ _ _ => 1)
      (fun _ _ _ => 1) (fun _ _ _ => 0)) (i j : ι) (x : M) :
    A j x = A i x := by
  have h := hA i j x
  simpa using h

/-- A chart-independent family is compatible under trivial
transitions with zero correction. -/
theorem compatible_of_globalForm
    (a : M → Matrix (Fin n) (Fin n) ℝ) :
    LocalConnectionCompatible (ι := ι) (fun _ => a) (fun _ _ _ => 1)
      (fun _ _ _ => 1) (fun _ _ _ => 0) := by
  intro i j x; simp

/-- Three-chart composition: compatibility on `i→j` and
`j→k` composes to `i→k` when transitions satisfy the cocycle
law `g i k = g j k * g i j` (and inverses in reverse order)
and corrections satisfy
`θ i k = g j k * θ i j * ginv j k + θ j k` — exactly the
identity `-(d(g₂g₁))(g₂g₁)⁻¹` must satisfy. This is the
overlap-consistency heart of DG-01. -/
theorem compatible_trans
    {A : ι → M → Matrix (Fin n) (Fin n) ℝ}
    {g ginv θ : ι → ι → M → Matrix (Fin n) (Fin n) ℝ}
    (hA : LocalConnectionCompatible A g ginv θ)
    (hg : ∀ i j k x, g i k x = g j k x * g i j x)
    (hginv : ∀ i j k x, ginv i k x = ginv i j x * ginv j k x)
    (hθ : ∀ i j k x,
      θ i k x = g j k x * θ i j x * ginv j k x + θ j k x)
    (i j k : ι) (x : M) :
    A k x = g i k x * A i x * ginv i k x + θ i k x := by
  rw [hA j k x, hA i j x, hg i j k x, hginv i j k x, hθ i j k x]
  simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

/-- Zero local forms are compatible iff every correction
term vanishes: a flat trivialization cannot absorb a nonzero
Maurer–Cartan term. -/
theorem zeroForms_compatible_iff
    {g ginv θ : ι → ι → M → Matrix (Fin n) (Fin n) ℝ} :
    LocalConnectionCompatible (fun _ _ => 0) g ginv θ ↔
      ∀ i j x, θ i j x = 0 := by
  constructor
  · intro h i j x
    have := h i j x
    simpa using this.symm
  · intro h i j x
    simp [h i j x]

/-- Kill: compatibility does not make local forms equal.
With a nontrivial correction, chart forms genuinely differ —
global well-definedness is the compatibility law, not
equality of local representatives. Witnessed at `n = 1`. -/
theorem compatible_not_equal_localForms :
    ∃ (A : Fin 2 → Unit → Matrix (Fin 1) (Fin 1) ℝ)
      (θ : Fin 2 → Fin 2 → Unit → Matrix (Fin 1) (Fin 1) ℝ),
      LocalConnectionCompatible A (fun _ _ _ => 1)
        (fun _ _ _ => 1) θ ∧ A 0 () ≠ A 1 () := by
  refine ⟨fun i _ => if i = 0 then 0 else 1,
    fun i j _ => (if j = 0 then 0 else 1) - (if i = 0 then 0 else 1),
    ?_, ?_⟩
  · intro i j x
    simp only [Matrix.one_mul, Matrix.mul_one]
    abel
  · simp

end DG01
