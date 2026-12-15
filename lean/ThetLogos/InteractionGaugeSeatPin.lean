import Mathlib.Tactic

/-!
# InteractionGaugeSeatPin — Campaign C (IG) seat, standalone

Audit (2026-12-15): in-tree InteractingBundleInhabitantPin
(ledger 290) prices the interacting inhabitant as bundle +
NonGaussian, neither clause alone sufficient; finite-mode
interaction pins exist. No matter-bundle section, tensor
representation, or gauge-invariant interaction action seat
existed. This standalone file (NOT integrated, NOT in census)
seats exactly that finite layer: matter sections over a base,
pointwise (spacetime-varying) gauge transformations, tensor
product of two matter fields, and a gauge-invariant action
with a quartic coupling term, invariant under pointwise
orthogonal gauge transformations. Kills: non-orthogonal scaling
changes the action; the action does not determine the section;
zero coupling is not interaction. No smooth bundle, principal
bundle, connection compatibility, continuum limit, interacting
bundle inhabitant, continuum QFT, Yang–Mills, or Clay is
constructed. NO CLAIM, dials 1/4, moved 0.
-/
namespace ThetLogos

variable {X n : Type*} [Fintype n] [DecidableEq n]

/-- A matter section: a fiber vector at every base point.
Finite-fiber seat for an associated-bundle section. -/
abbrev MatterSection (X n : Type*) := X → n → ℝ

/-- Pointwise gauge transformation of a matter section by a
base-dependent matrix `U x`. -/
def gaugeTransform (U : X → Matrix n n ℝ)
    (ψ : MatterSection X n) : MatterSection X n :=
  fun x => Matrix.mulVec (U x) (ψ x)

/-- Orthogonal gauge matrix: `U.transpose * U = 1`. -/
def IsOrthogonalGauge (U : Matrix n n ℝ) : Prop :=
  U.transpose * U = 1

/-- Tensor product of two matter fields at each point, as the
outer-product matrix `ψ i * φ j`. -/
def tensorField {m : Type*} (ψ : MatterSection X n)
    (φ : MatterSection X m) : X → Matrix n m ℝ :=
  fun x i j => ψ x i * φ x j

/-- Kinetic/mass density of a matter section at a point. -/
def matterDensity (ψ : MatterSection X n) (x : X) : ℝ :=
  ψ x ⬝ᵥ ψ x

/-- Interaction action over a finite set of base points:
densities of both fields plus quartic coupling
`λ * (ψ ⬝ᵥ φ)^2` at every point. -/
def interactionAction (s : Finset X) (lam : ℝ)
    (ψ φ : MatterSection X n) : ℝ :=
  ∑ x ∈ s, (matterDensity ψ x + matterDensity φ x
    + lam * (ψ x ⬝ᵥ φ x) ^ 2)

theorem gaugeTransform_id (ψ : MatterSection X n) :
    gaugeTransform (fun _ => (1 : Matrix n n ℝ)) ψ = ψ := by
  funext x
  simp [gaugeTransform]

theorem gaugeTransform_comp (U V : X → Matrix n n ℝ)
    (ψ : MatterSection X n) :
    gaugeTransform U (gaugeTransform V ψ)
      = gaugeTransform (fun x => U x * V x) ψ := by
  funext x
  simp [gaugeTransform, Matrix.mulVec_mulVec]

theorem gaugeTransform_zero (U : X → Matrix n n ℝ) :
    gaugeTransform U (0 : MatterSection X n) = 0 := by
  funext x
  simp [gaugeTransform]

theorem tensorField_apply {m : Type*} (ψ : MatterSection X n)
    (φ : MatterSection X m) (x : X) (i : n) (j : m) :
    tensorField ψ φ x i j = ψ x i * φ x j := rfl

/-- Tensor representation: gauge-transforming both factors
transforms the tensor entrywise by the two actions. -/
theorem tensorField_gaugeTransform {m : Type*} [Fintype m]
    [DecidableEq m] (U : X → Matrix n n ℝ)
    (V : X → Matrix m m ℝ) (ψ : MatterSection X n)
    (φ : MatterSection X m) (x : X) (i : n) (j : m) :
    tensorField (gaugeTransform U ψ) (gaugeTransform V φ) x i j
      = (∑ a, U x i a * ψ x a) * ∑ b, V x j b * φ x b := by
  simp [tensorField, gaugeTransform, Matrix.mulVec,
    dotProduct]

theorem matterDensity_nonneg (ψ : MatterSection X n) (x : X) :
    0 ≤ matterDensity ψ x := by
  rw [matterDensity, dotProduct]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- Orthogonal gauge transformations preserve the density. -/
theorem matterDensity_gaugeTransform_of_orthogonal
    (U : X → Matrix n n ℝ)
    (hU : ∀ x, IsOrthogonalGauge (U x))
    (ψ : MatterSection X n) (x : X) :
    matterDensity (gaugeTransform U ψ) x
      = matterDensity ψ x := by
  simp only [matterDensity, gaugeTransform]
  rw [_root_.Matrix.dotProduct_mulVec, _root_.Matrix.vecMul_mulVec, hU x]
  simp

/-- Orthogonal gauge transformations preserve the pairing of
two matter fields — the coupling sees no gauge choice. -/
theorem dotProduct_gaugeTransform_of_orthogonal
    (U : X → Matrix n n ℝ)
    (hU : ∀ x, IsOrthogonalGauge (U x))
    (ψ φ : MatterSection X n) (x : X) :
    gaugeTransform U ψ x ⬝ᵥ gaugeTransform U φ x
      = ψ x ⬝ᵥ φ x := by
  simp only [gaugeTransform]
  rw [_root_.Matrix.dotProduct_mulVec, _root_.Matrix.vecMul_mulVec, hU x]
  simp

/-- The interaction action is gauge invariant under pointwise
orthogonal gauge transformations, for every coupling `λ`. -/
theorem interactionAction_gaugeInvariant (s : Finset X)
    (lam : ℝ) (U : X → Matrix n n ℝ)
    (hU : ∀ x, IsOrthogonalGauge (U x))
    (ψ φ : MatterSection X n) :
    interactionAction s lam (gaugeTransform U ψ)
        (gaugeTransform U φ)
      = interactionAction s lam ψ φ := by
  rw [interactionAction, interactionAction]
  exact Finset.sum_congr rfl fun x _ => by
    rw [matterDensity_gaugeTransform_of_orthogonal U hU ψ x,
      matterDensity_gaugeTransform_of_orthogonal U hU φ x,
      dotProduct_gaugeTransform_of_orthogonal U hU ψ φ x]

/-- Tensor density factors: the squared entries of the tensor
field sum to the product of the two densities. -/
theorem tensorField_density_factor {m : Type*} [Fintype m]
    (ψ : MatterSection X n) (φ : MatterSection X m) (x : X) :
    ∑ i, ∑ j, (tensorField ψ φ x i j) ^ 2
      = matterDensity ψ x * matterDensity φ x := by
  simp only [tensorField, matterDensity, dotProduct]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

theorem interactionAction_zero_fields (s : Finset X) (lam : ℝ) :
    interactionAction s lam (0 : MatterSection X n) 0 = 0 := by
  simp [interactionAction, matterDensity]

/-- Kill: non-orthogonal scaling changes the action — gauge
invariance is not free for arbitrary matrices. -/
theorem interactionAction_scaling_not_invariant :
    interactionAction {()} 0
        (gaugeTransform (fun _ => (2 : ℝ) • (1 : Matrix (Fin 1)
          (Fin 1) ℝ)) ((fun _ _ => 1) : MatterSection Unit (Fin 1)))
        ((fun _ _ => 0) : MatterSection Unit (Fin 1))
      ≠ interactionAction {()} 0 ((fun _ _ => 1) : MatterSection Unit (Fin 1)) ((fun _ _ => 0) : MatterSection Unit (Fin 1)) := by
  norm_num [interactionAction, matterDensity, gaugeTransform,
    dotProduct, Matrix.mulVec]

/-- Kill: the action does not determine the section — `ψ` and
`-ψ` have the same action. -/
theorem interactionAction_neg (s : Finset X) (lam : ℝ)
    (ψ φ : MatterSection X n) :
    interactionAction s lam (-ψ) (-φ)
      = interactionAction s lam ψ φ := by
  rw [interactionAction, interactionAction]
  exact Finset.sum_congr rfl fun x _ => by
    simp [matterDensity, dotProduct, Finset.sum_neg_distrib]

/-- Kill: zero coupling is not interaction — at `λ = 0` the
action is the sum of the two free densities, with no cross
term surviving. -/
theorem interactionAction_zero_coupling (s : Finset X)
    (ψ φ : MatterSection X n) :
    interactionAction s 0 ψ φ
      = ∑ x ∈ s, (matterDensity ψ x + matterDensity φ x) := by
  simp [interactionAction]

end ThetLogos
