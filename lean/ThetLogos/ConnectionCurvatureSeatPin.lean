import Mathlib.Tactic
import ThetLogos.UniformMassGapPin

/-!
# ConnectionCurvatureSeatPin — connection and curvature, priced

Ledger 292 census (ruler) 17,401/922. NO CLAIM, dials 1/4,
moved 0. Plain logical name for the final concept: a
*connection* over four-dimensional spacetime is a one-form
`A` with components `A μ x`; its *curvature* is the
antisymmetrised derivative `F μ ν = ∂μ Aν - ∂ν Aμ`. This pin
prices the affine seat of that concept exactly: connections
of the form `A μ x = a μ + ∑ ν, M μ ν * x ν`, whose partial
derivative in direction `ν` is the constant `M μ ν`, so the
curvature is the constant antisymmetric matrix
`M ν μ - M μ ν`. Curvature is antisymmetric, vanishes on the
diagonal, is additive and homogeneous in the connection data,
and is unchanged by a pure-gauge shift: adding symmetric data
(the gradient of a quadratic gauge function). Kills at same
volume: flat does not mean zero — a nonzero connection can
have zero curvature; curvature does not determine the
connection — distinct connections share one curvature; and
zero curvature is exactly symmetric data, nothing stronger.
No general smooth connection, covariant derivative, holonomy,
nonabelian commutator term, continuum limit, interacting
bundle or mass gap is constructed. The abelian affine seat
alone is not Yang–Mills data.
NOT continuum QFT, NOT Yang–Mills, NOT Clay.
-/
namespace ThetLogos

/-- An affine connection one-form over 4D spacetime: constant
part `a`, linear part `M`. Component `μ` at point `x` is
`a μ + ∑ ν, M μ ν * x ν`. -/
def connectionOneForm (a : Fin 4 → ℝ)
    (M : Fin 4 → Fin 4 → ℝ) : (Fin 4 → ℝ) → Fin 4 → ℝ :=
  fun x μ => a μ + ∑ ν, M μ ν * x ν

/-- Curvature of the affine connection with linear part `M`:
the antisymmetrised derivative `∂μ Aν - ∂ν Aμ`, which for
affine `A` is the constant `M ν μ - M μ ν` read in the
`μ ν` seat; here written `M μ ν - M ν μ`, the same
antisymmetric matrix up to the overall sign convention. -/
def connectionCurvature (M : Fin 4 → Fin 4 → ℝ)
    (μ ν : Fin 4) : ℝ :=
  M μ ν - M ν μ

theorem connectionOneForm_apply (a : Fin 4 → ℝ)
    (M : Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ : Fin 4) :
    connectionOneForm a M x μ
      = a μ + ∑ ν, M μ ν * x ν :=
  rfl

/-- At the origin the connection reads its constant part. -/
theorem connectionOneForm_zero (a : Fin 4 → ℝ)
    (M : Fin 4 → Fin 4 → ℝ) (μ : Fin 4) :
    connectionOneForm a M 0 μ = a μ := by
  simp [connectionOneForm]

/-- The linear part really is the derivative: moving from `x`
in direction `ν`, component `μ` of the connection changes at
rate exactly `M μ ν`. -/
theorem deriv_connectionOneForm (a : Fin 4 → ℝ)
    (M : Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ)
    (μ ν : Fin 4) :
    deriv (fun t : ℝ => connectionOneForm a M
      (x + t • Pi.single ν (1 : ℝ)) μ) 0 = M μ ν := by
  have hfun : (fun t : ℝ => connectionOneForm a M
        (x + t • Pi.single ν (1 : ℝ)) μ)
      = fun t : ℝ => (a μ + ∑ κ, M μ κ * x κ) + M μ ν * t := by
    funext t
    simp only [connectionOneForm, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mul_add, Finset.sum_add_distrib]
    rw [← add_assoc]
    congr 1
    rw [Finset.sum_eq_single ν]
    · simp
    · intro κ _ hκ
      simp [hκ]
    · simp
  rw [hfun]
  have h : HasDerivAt
      (fun t : ℝ => (a μ + ∑ κ, M μ κ * x κ) + M μ ν * t)
      (M μ ν) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (M μ ν)).const_add
      (a μ + ∑ κ, M μ κ * x κ)
  exact h.deriv

/-- Curvature vanishes on the diagonal: no direction curves
against itself. -/
theorem connectionCurvature_self (M : Fin 4 → Fin 4 → ℝ)
    (μ : Fin 4) :
    connectionCurvature M μ μ = 0 := by
  simp [connectionCurvature]

/-- Curvature is antisymmetric in its two directions. -/
theorem connectionCurvature_antisymm (M : Fin 4 → Fin 4 → ℝ)
    (μ ν : Fin 4) :
    connectionCurvature M μ ν
      = -connectionCurvature M ν μ := by
  simp [connectionCurvature]

/-- Symmetric linear data is flat: it is pure gauge, the
gradient of a quadratic, and carries no curvature. -/
theorem connectionCurvature_eq_zero_of_symmetric
    {M : Fin 4 → Fin 4 → ℝ}
    (hM : ∀ μ ν, M μ ν = M ν μ) (μ ν : Fin 4) :
    connectionCurvature M μ ν = 0 := by
  simp [connectionCurvature, hM μ ν]

/-- A constant connection is flat. -/
theorem connectionCurvature_zero (μ ν : Fin 4) :
    connectionCurvature 0 μ ν = 0 := by
  simp [connectionCurvature]

/-- Curvature is additive in the connection data. -/
theorem connectionCurvature_add (M N : Fin 4 → Fin 4 → ℝ)
    (μ ν : Fin 4) :
    connectionCurvature (fun i j => M i j + N i j) μ ν
      = connectionCurvature M μ ν
        + connectionCurvature N μ ν := by
  simp [connectionCurvature]
  ring

/-- Curvature is homogeneous: scaling the connection scales
the curvature by the same factor. -/
theorem connectionCurvature_smul (c : ℝ)
    (M : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) :
    connectionCurvature (fun i j => c * M i j) μ ν
      = c * connectionCurvature M μ ν := by
  simp [connectionCurvature]
  ring

/-- Gauge invariance at this seat: a pure-gauge shift by
symmetric data does not change the curvature. -/
theorem connectionCurvature_gauge_shift
    (M S : Fin 4 → Fin 4 → ℝ)
    (hS : ∀ μ ν, S μ ν = S ν μ) (μ ν : Fin 4) :
    connectionCurvature (fun i j => M i j + S i j) μ ν
      = connectionCurvature M μ ν := by
  rw [connectionCurvature_add,
    connectionCurvature_eq_zero_of_symmetric hS, add_zero]

/-- Zero curvature is exactly symmetric data — the flat seat
is priced, neither smaller nor larger. -/
theorem connectionCurvature_eq_zero_iff_symmetric
    (M : Fin 4 → Fin 4 → ℝ) :
    (∀ μ ν, connectionCurvature M μ ν = 0)
      ↔ ∀ μ ν, M μ ν = M ν μ := by
  constructor
  · intro h μ ν
    have := h μ ν
    simp [connectionCurvature, sub_eq_zero] at this
    exact this
  · intro h μ ν
    exact connectionCurvature_eq_zero_of_symmetric h μ ν

/-- Kill: flat does not mean zero. The connection with every
linear coefficient equal to `1` is nonzero, yet its curvature
vanishes in every pair of directions. -/
theorem exists_flat_nonzero_connection :
    ∃ a : Fin 4 → ℝ, ∃ M : Fin 4 → Fin 4 → ℝ,
      (∀ μ ν, connectionCurvature M μ ν = 0)
        ∧ connectionOneForm a M ≠ 0 := by
  refine ⟨0, fun _ _ => 1, fun μ ν => ?_, ?_⟩
  · simp [connectionCurvature]
  · intro h
    have h1 := congrFun (congrFun h (fun _ => 1)) 0
    simp [connectionOneForm] at h1

/-- Kill: curvature does not determine the connection.
Distinct linear data — zero and all-ones — carry the same
(zero) curvature. -/
theorem curvature_not_determine_connection :
    ∃ M N : Fin 4 → Fin 4 → ℝ,
      (∀ μ ν, connectionCurvature M μ ν
        = connectionCurvature N μ ν) ∧ M ≠ N := by
  refine ⟨0, fun _ _ => 1, fun μ ν => ?_, ?_⟩
  · simp [connectionCurvature]
  · intro h
    have h1 := congrFun (congrFun h 0) 0
    simp at h1

/-- The seat is not vacuous: some affine connection has
genuinely nonzero curvature. -/
theorem exists_nonzero_curvature :
    ∃ M : Fin 4 → Fin 4 → ℝ, ∃ μ ν : Fin 4,
      connectionCurvature M μ ν ≠ 0 := by
  refine ⟨fun i j => if i = 0 ∧ j = 1 then 1 else 0, 0, 1, ?_⟩
  simp [connectionCurvature]

def ConnectionCurvatureSeatCeiling : Prop := True
end ThetLogos
