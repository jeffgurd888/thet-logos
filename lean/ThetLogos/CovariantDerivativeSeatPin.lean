import Mathlib.Tactic
import ThetLogos.NonabelianCommutatorSeatPin

/-!
# CovariantDerivativeSeatPin — the covariant derivative, priced

Ledger 294 census (ruler) 17,430/924. NO CLAIM, dials 1/4,
moved 0. Plain logical name for the final concept: a charged
field `ψ` over four-dimensional spacetime is differentiated
*covariantly* when the ordinary derivative is corrected by
the connection acting on the field itself,
`D μ ψ = ∂μ ψ + A μ ψ`. This pin prices that seat exactly
for a constant matrix connection `a μ` and affine fields
`ψ x = v + ∑ ν, x ν • w ν`, whose ordinary derivative in
direction `μ` is the constant `w μ`. The covariant
derivative reduces to the ordinary derivative at zero
connection, is additive in the connection and in the field,
homogeneous under constant rescaling of the field, and —
the heart of the seat — its commutator is the curvature
acting on the field:
`D μ (D ν ψ) - D ν (D μ ψ) = [a μ, a ν] ψ`, the
nonabelian curvature of ledger 294 with zero linear part.
When the constant parts commute the commutator vanishes.
Kills at same volume: a constant field need not be
covariantly constant — the connection term survives when
the ordinary derivative dies; covariantly constant at one
point does not mean covariantly constant everywhere; the
covariant derivative of the zero field does not determine
the connection; and the commutator can be genuinely
nonzero, so covariant derivatives do not commute in
general. No general smooth connection or field, holonomy,
parallel transport, gauge covariance under spacetime-varying
transformations, continuum limit, interacting bundle or
mass gap is constructed. The constant-connection affine
seat alone is not Yang–Mills data.
NOT continuum QFT, NOT Yang–Mills, NOT Clay.
-/
namespace ThetLogos

/-- An affine charged field over 4D spacetime: value `v` at
the origin, constant ordinary derivative `w ν` in each
direction `ν`. -/
def affineField {n : Type*} (v : n → ℝ)
    (w : Fin 4 → n → ℝ) : (Fin 4 → ℝ) → n → ℝ :=
  fun x => v + ∑ ν, x ν • w ν

/-- Ordinary directional derivative of a field `ψ` in
direction `μ` at the point `x`. -/
noncomputable def directionalDerivative {n : Type*} [Fintype n]
    (ψ : (Fin 4 → ℝ) → n → ℝ) (μ : Fin 4)
    (x : Fin 4 → ℝ) : n → ℝ :=
  deriv (fun t : ℝ => ψ (x + t • Pi.single μ (1 : ℝ))) 0

/-- Covariant derivative for a constant matrix connection
`a`: ordinary derivative plus the connection acting on the
field, `D μ ψ x = ∂μ ψ x + Matrix.mulVec (a μ) (ψ x)`. -/
noncomputable def covariantDerivative {n : Type*} [Fintype n]
    [DecidableEq n] (a : Fin 4 → Matrix n n ℝ)
    (ψ : (Fin 4 → ℝ) → n → ℝ) (μ : Fin 4)
    (x : Fin 4 → ℝ) : n → ℝ :=
  directionalDerivative ψ μ x + Matrix.mulVec (a μ) (ψ x)

/-- At zero connection the covariant derivative is exactly
the ordinary derivative: the correction term is the whole
difference. -/
theorem covariantDerivative_zero_connection {n : Type*}
    [Fintype n] [DecidableEq n]
    (ψ : (Fin 4 → ℝ) → n → ℝ) (μ : Fin 4)
    (x : Fin 4 → ℝ) :
    covariantDerivative 0 ψ μ x
      = directionalDerivative ψ μ x := by
  simp [covariantDerivative]

/-- The zero field is covariantly constant for every
connection. -/
theorem covariantDerivative_zero_field {n : Type*}
    [Fintype n] [DecidableEq n]
    (a : Fin 4 → Matrix n n ℝ) (μ : Fin 4)
    (x : Fin 4 → ℝ) :
    covariantDerivative a 0 μ x = 0 := by
  simp [covariantDerivative, directionalDerivative]

/-- The covariant derivative is additive in the connection:
adding connection data `b` adds exactly `b μ` acting on
the field. -/
theorem covariantDerivative_add_connection {n : Type*}
    [Fintype n] [DecidableEq n]
    (a b : Fin 4 → Matrix n n ℝ)
    (ψ : (Fin 4 → ℝ) → n → ℝ) (μ : Fin 4)
    (x : Fin 4 → ℝ) :
    covariantDerivative (a + b) ψ μ x
      = covariantDerivative a ψ μ x + Matrix.mulVec (b μ) (ψ x) := by
  simp [covariantDerivative, Matrix.add_mulVec, add_assoc]

/-- The ordinary derivative of an affine field in direction
`μ` is its constant slope `w μ`, at every point. -/
theorem directionalDerivative_affineField {n : Type*} [Fintype n]
    (v : n → ℝ) (w : Fin 4 → n → ℝ) (μ : Fin 4)
    (x : Fin 4 → ℝ) :
    directionalDerivative (affineField v w) μ x = w μ := by
  have hfun : (fun t : ℝ => affineField v w
        (x + t • Pi.single μ (1 : ℝ)))
      = fun t : ℝ => affineField v w x + t • w μ := by
    funext t
    have hterm : ∀ ν : Fin 4,
        (x + t • (Pi.single μ (1 : ℝ) : Fin 4 → ℝ)) ν • w ν
          = x ν • w ν + (t * (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) ν) • w ν := by
      intro ν
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [add_smul]
    have hsum : (∑ ν, (t * (Pi.single μ (1 : ℝ) :
          Fin 4 → ℝ) ν) • w ν) = t • w μ := by
      rw [Finset.sum_eq_single μ]
      · simp
      · intro ν _ hν
        simp [Pi.single_eq_of_ne hν]
      · simp
    simp only [affineField]
    rw [Finset.sum_congr rfl (fun ν _ => hterm ν),
      Finset.sum_add_distrib, hsum, add_assoc]
  rw [directionalDerivative, hfun]
  have h : HasDerivAt
      (fun t : ℝ => affineField v w x + t • w μ) (w μ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (w μ)).const_add (affineField v w x)
  exact h.deriv

/-- The covariant derivative of an affine field, priced:
constant slope plus connection acting on the field value. -/
theorem covariantDerivative_affineField {n : Type*}
    [Fintype n] [DecidableEq n]
    (a : Fin 4 → Matrix n n ℝ) (v : n → ℝ)
    (w : Fin 4 → n → ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    covariantDerivative a (affineField v w) μ x
      = w μ + Matrix.mulVec (a μ) (affineField v w x) := by
  rw [covariantDerivative, directionalDerivative_affineField]

/-- A constant field has zero ordinary derivative, so its
covariant derivative is the connection acting on its value
alone. -/
theorem covariantDerivative_constantField {n : Type*}
    [Fintype n] [DecidableEq n]
    (a : Fin 4 → Matrix n n ℝ) (v : n → ℝ) (μ : Fin 4)
    (x : Fin 4 → ℝ) :
    covariantDerivative a (fun _ => v) μ x
       = Matrix.mulVec (a μ) v := by
  have h : (fun _ : Fin 4 → ℝ => v) = affineField v 0 := by
    funext y
    simp [affineField]
  rw [h, covariantDerivative_affineField]
  simp [affineField]

/-- The covariant derivative is additive in the affine
field: slopes add, values add, connection acts on the sum. -/
theorem covariantDerivative_add_affineField {n : Type*}
    [Fintype n] [DecidableEq n]
    (a : Fin 4 → Matrix n n ℝ) (v v' : n → ℝ)
    (w w' : Fin 4 → n → ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    covariantDerivative a
        (affineField (v + v') (fun ν => w ν + w' ν)) μ x
      = covariantDerivative a (affineField v w) μ x
        + covariantDerivative a (affineField v' w') μ x := by
  rw [covariantDerivative_affineField,
    covariantDerivative_affineField,
    covariantDerivative_affineField]
  have hfield : affineField (v + v')
        (fun ν => w ν + w' ν) x
      = affineField v w x + affineField v' w' x := by
    simp only [affineField, smul_add, Finset.sum_add_distrib]
    abel
  rw [hfield, Matrix.mulVec_add]
  abel

/-- Constant rescaling of the field rescales its covariant
derivative by the same factor: constant gauge covariance
at this seat. -/
theorem covariantDerivative_smul_affineField {n : Type*}
    [Fintype n] [DecidableEq n] (c : ℝ)
    (a : Fin 4 → Matrix n n ℝ) (v : n → ℝ)
    (w : Fin 4 → n → ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    covariantDerivative a
        (affineField (c • v) (fun ν => c • w ν)) μ x
      = c • covariantDerivative a (affineField v w) μ x := by
  rw [covariantDerivative_affineField,
    covariantDerivative_affineField]
  have hfield : affineField (c • v) (fun ν => c • w ν) x
      = c • affineField v w x := by
    simp only [affineField, smul_add, Finset.smul_sum,
      smul_smul, mul_comm c]
  rw [hfield, Matrix.mulVec_smul, smul_add]

/-- The covariant derivative of an affine field is again an
affine field: value `w μ + Matrix.mulVec (a μ) v` at the origin, slope
`Matrix.mulVec (a μ) (w ν)` in direction `ν`. This is what lets the
derivative be applied twice. -/
theorem covariantDerivative_affineField_eq_affineField
    {n : Type*} [Fintype n] [DecidableEq n]
    (a : Fin 4 → Matrix n n ℝ) (v : n → ℝ)
    (w : Fin 4 → n → ℝ) (μ : Fin 4) :
    (fun x => covariantDerivative a (affineField v w) μ x)
      = affineField (w μ + Matrix.mulVec (a μ) v)
          (fun ν => Matrix.mulVec (a μ) (w ν)) := by
  funext x
  rw [covariantDerivative_affineField]
  simp only [affineField, Matrix.mulVec_add, Matrix.mulVec_sum,
    Matrix.mulVec_smul]
  abel

/-- The heart of the seat: the commutator of covariant
derivatives is the curvature acting on the field. For a
constant connection the curvature is the commutator term
of ledger 294, and the second ordinary derivatives cancel
exactly. -/
theorem covariantDerivative_commutator_affineField
    {n : Type*} [Fintype n] [DecidableEq n]
    (a : Fin 4 → Matrix n n ℝ) (v : n → ℝ)
    (w : Fin 4 → n → ℝ) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    covariantDerivative a
        (fun y => covariantDerivative a
          (affineField v w) ν y) μ x
      - covariantDerivative a
        (fun y => covariantDerivative a
          (affineField v w) μ y) ν x
      = Matrix.mulVec (matrixCommutator (a μ) (a ν))
          (affineField v w x) := by
  rw [covariantDerivative_affineField_eq_affineField,
    covariantDerivative_affineField_eq_affineField,
    covariantDerivative_affineField,
    covariantDerivative_affineField]
  have h1 : affineField (w ν + Matrix.mulVec (a ν) v)
        (fun κ => Matrix.mulVec (a ν) (w κ)) x
      = w ν + Matrix.mulVec (a ν) (affineField v w x) := by
    rw [← covariantDerivative_affineField_eq_affineField]
    exact covariantDerivative_affineField a v w ν x
  have h2 : affineField (w μ + Matrix.mulVec (a μ) v)
        (fun κ => Matrix.mulVec (a μ) (w κ)) x
      = w μ + Matrix.mulVec (a μ) (affineField v w x) := by
    rw [← covariantDerivative_affineField_eq_affineField]
    exact covariantDerivative_affineField a v w μ x
  rw [h1, h2]
  simp only [matrixCommutator, Matrix.sub_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_add]
  abel

/-- When the constant parts commute, covariant derivatives
commute: the flat seat of ledger 294, read through the
derivative. -/
theorem covariantDerivative_commute_of_commute {n : Type*}
    [Fintype n] [DecidableEq n]
    (a : Fin 4 → Matrix n n ℝ) (v : n → ℝ)
    (w : Fin 4 → n → ℝ) (μ ν : Fin 4) (x : Fin 4 → ℝ)
    (h : Commute (a μ) (a ν)) :
    covariantDerivative a
        (fun y => covariantDerivative a
          (affineField v w) ν y) μ x
      = covariantDerivative a
        (fun y => covariantDerivative a
          (affineField v w) μ y) ν x := by
  have hcomm := covariantDerivative_commutator_affineField
    a v w μ ν x
  rw [(matrixCommutator_eq_zero_iff_commute _ _).mpr h] at hcomm
  simp only [Matrix.zero_mulVec] at hcomm
  exact sub_eq_zero.mp hcomm

/-- Kill: constant does not mean covariantly constant. A
constant nonzero field under the identity connection has
nonzero covariant derivative everywhere — the connection
term survives when the ordinary derivative dies. -/
theorem exists_constant_not_covariantly_constant :
    ∃ a : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ,
      ∃ v : Fin 2 → ℝ, v ≠ 0 ∧
        ∀ μ x, covariantDerivative a (fun _ => v) μ x ≠ 0 := by
  refine ⟨fun _ => 1, ![1, 0], by simp, fun μ x => ?_⟩
  rw [covariantDerivative_constantField]
  simp

/-- Kill: covariantly constant at one point does not mean
covariantly constant everywhere. Under the identity
connection the affine field `ψ x = (1 - x 0) • e₀` has
`D 0 ψ = 0` at the origin and `D 0 ψ ≠ 0` at `x = e₀`. -/
theorem exists_covariantly_constant_at_origin_not_everywhere :
    ∃ a : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ,
      ∃ v : Fin 2 → ℝ, ∃ w : Fin 4 → Fin 2 → ℝ,
        covariantDerivative a (affineField v w) 0 0 = 0 ∧
        covariantDerivative a (affineField v w) 0
          (Pi.single 0 1) ≠ 0 := by
  refine ⟨fun _ => 1, ![1, 0],
    fun ν => if ν = 0 then -![1, 0] else 0, ?_, ?_⟩
  · rw [covariantDerivative_affineField]
    simp [affineField]
  · rw [covariantDerivative_affineField]
    simp [affineField]

/-- Kill: the covariant derivative of the zero field does
not determine the connection. Distinct connections —
zero and identity — both send the zero field to zero. -/
theorem covariantDerivative_zero_field_not_determine_connection :
    ∃ a b : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ, a ≠ b ∧
      ∀ μ x, covariantDerivative a (0 : (Fin 4 → ℝ) →
          Fin 2 → ℝ) μ x
        = covariantDerivative b 0 μ x := by
  refine ⟨0, fun _ => 1, ?_, fun μ x => ?_⟩
  · intro h
    have h1 := congrFun h 0
    have h00 := congrFun (congrFun h1 0) 0
    simp at h00
  · rw [covariantDerivative_zero_field,
      covariantDerivative_zero_field]

/-- Kill: covariant derivatives do not commute in general.
For the raising/lowering constant connection the commutator
acting on a constant field is nonzero — curvature is felt
by the field, not decoration. -/
theorem exists_nonzero_covariant_commutator :
    ∃ a : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ,
      ∃ v : Fin 2 → ℝ,
        covariantDerivative a
            (fun y => covariantDerivative a
              (affineField v 0) 1 y) 0 0
          - covariantDerivative a
            (fun y => covariantDerivative a
              (affineField v 0) 0 y) 1 0 ≠ 0 := by
  refine ⟨fun μ => if μ = 0 then !![0, 1; 0, 0]
      else !![0, 0; 1, 0], ![1, 0], ?_⟩
  rw [covariantDerivative_commutator_affineField]
  intro h
  have h0 := congrFun h 0
  simp [matrixCommutator, affineField, Matrix.mulVec,
    Fin.sum_univ_two, dotProduct] at h0

def CovariantDerivativeSeatCeiling : Prop := True
end ThetLogos
