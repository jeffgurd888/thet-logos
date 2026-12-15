import ThetLogos.TrivializationMFDerivThetaSeatPin

/-!
# Ledger 310 — Right-translation θ / Lie-algebra-valued form seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

Ledger 309 seated θ(g,x) = -mfderiv g x, landing in the tangent
space at `g x`. Here the missing identification is built: right
translation `R a = (· * a)` is a smooth bijection of the Lie group
with inverse `R a⁻¹`, and its MFDeriv pulls tangent vectors at
`g x` back to the tangent space at the identity — the Lie algebra
seat. The composite `θ_R(g,x) = d(R (g x)⁻¹) ∘ θ(g,x)` is therefore
a Lie-algebra-valued one-form seat: at each point a continuous
linear map from the base tangent space into `TangentSpace I 1`,
i.e. `-(dg)g⁻¹` with the right-translation identification made
explicit. Constant gauge has θ_R = 0, θ_R is linear in the tangent
vector, and at a point where `g x = 1` it reduces to ledger 309's
θ itself. Kills: θ_R does not determine the gauge map (distinct
constants share θ_R = 0), and right translation by `a ≠ 1` is not
the identity. FRONTIER: wedge product of Lie-algebra-valued forms,
smooth curvature `F = dA + A∧A` and Bianchi, the bracket on
`TangentSpace I 1` as a Lie algebra structure in-tree, interacting
inhabitant, continuum limit. NOT continuum QFT/Yang–Mills/Clay.
-/
open scoped Manifold ContDiff
namespace ThetLogos

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {H : Type*} [TopologicalSpace H] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] {I' : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G]
  {n : ℕ∞ω} [LieGroup I n G]

/-- Right translation on the Lie group: `R a x = x * a`. -/
def rightTranslate (a : G) : G → G :=
  fun x => x * a

theorem rightTranslate_apply (a x : G) :
    rightTranslate a x = x * a :=
  rfl

theorem rightTranslate_one_eq_id :
    rightTranslate (1 : G) = id := by
  funext x
  simp [rightTranslate]

theorem rightTranslate_comp (a b : G) :
    rightTranslate b ∘ rightTranslate a = rightTranslate (a * b) := by
  funext x
  simp [rightTranslate, mul_assoc]

theorem rightTranslate_inv_apply (a x : G) :
    rightTranslate a⁻¹ (rightTranslate a x) = x := by
  simp [rightTranslate, mul_assoc]

theorem rightTranslate_apply_inv (a x : G) :
    rightTranslate a (rightTranslate a⁻¹ x) = x := by
  simp [rightTranslate, mul_assoc]

theorem rightTranslate_bijective (a : G) :
    Function.Bijective (rightTranslate a) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨rightTranslate a⁻¹, rightTranslate_inv_apply a,
      rightTranslate_apply_inv a⟩

theorem rightTranslate_contMDiff (a : G) :
    ContMDiff I I n (rightTranslate a) :=
  contMDiff_mul_right

/-- The MFDeriv of right translation by `a⁻¹` at `a` undoes the
MFDeriv of right translation by `a` at the identity: the tangent
identification `TangentSpace I 1 ≃ TangentSpace I a` is invertible,
with inverse given by right translation back. -/
theorem rightTranslate_mfderiv_comp_inv (hn : n ≠ 0) (a : G) :
    ∀ v : TangentSpace I (1 : G),
      (((mfderiv I I (rightTranslate a⁻¹) (rightTranslate a 1)).comp
        (mfderiv I I (rightTranslate a) 1)) v : E) = (v : E) := by
  intro v
  have hg : MDifferentiableAt I I (rightTranslate a⁻¹)
      (rightTranslate a 1) :=
    (contMDiff_mul_right (I := I) (n := n) (a := a⁻¹)).mdifferentiableAt hn
  have hf : MDifferentiableAt I I (rightTranslate a) 1 :=
    (contMDiff_mul_right (I := I) (n := n) (a := a)).mdifferentiableAt hn
  have h := mfderiv_comp (1 : G) hg hf
  rw [rightTranslate_comp, mul_inv_cancel, rightTranslate_one_eq_id,
    mfderiv_id] at h
  exact DFunLike.congr_fun h.symm v

theorem rightTranslate_mfderiv_inv_comp (hn : n ≠ 0) (a : G) :
    ∀ v : TangentSpace I a,
      (((mfderiv I I (rightTranslate a) (rightTranslate a⁻¹ a)).comp
        (mfderiv I I (rightTranslate a⁻¹) a)) v : E) = (v : E) := by
  intro v
  have hg : MDifferentiableAt I I (rightTranslate a)
      (rightTranslate a⁻¹ a) :=
    (contMDiff_mul_right (I := I) (n := n) (a := a)).mdifferentiableAt hn
  have hf : MDifferentiableAt I I (rightTranslate a⁻¹) a :=
    (contMDiff_mul_right (I := I) (n := n) (a := a⁻¹)).mdifferentiableAt hn
  have h := mfderiv_comp a hg hf
  rw [rightTranslate_comp, inv_mul_cancel, rightTranslate_one_eq_id,
    mfderiv_id] at h
  exact DFunLike.congr_fun h.symm v

/-- A Lie-algebra-valued one-form seat: at each base point a
continuous linear map from the base tangent space into the tangent
space at the identity, the Lie algebra seat. -/
abbrev LieAlgebraValuedOneFormSeat (I' : ModelWithCorners 𝕜 E' H')
    (I : ModelWithCorners 𝕜 E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H' M] :=
  ∀ x : M, TangentSpace I' x →L[𝕜] E

/-- θ with the right-translation identification: `-(dg)g⁻¹` seated
as a Lie-algebra-valued one-form, by pulling ledger 309's θ back
along right translation by `(g x)⁻¹` to the identity. -/
noncomputable def lieAlgebraTheta (I' : ModelWithCorners 𝕜 E' H')
    (I : ModelWithCorners 𝕜 E H) (g : M → G) :
    LieAlgebraValuedOneFormSeat I' I M :=
  fun x => (mfderiv I I (rightTranslate (g x)⁻¹) (g x)).comp
    (mfderivTheta I' I g x)

theorem lieAlgebraTheta_const (c : G) (x : M) :
    lieAlgebraTheta I' I (fun _ : M => c) x = 0 := by
  simp only [lieAlgebraTheta, mfderivTheta_const,
    ContinuousLinearMap.comp_zero]
  rfl

theorem lieAlgebraTheta_add (g : M → G) (x : M)
    (v w : TangentSpace I' x) :
    lieAlgebraTheta I' I g x (v + w)
      = lieAlgebraTheta I' I g x v + lieAlgebraTheta I' I g x w :=
  map_add _ _ _

theorem lieAlgebraTheta_smul (g : M → G) (x : M) (c : 𝕜)
    (v : TangentSpace I' x) :
    lieAlgebraTheta I' I g x (c • v)
      = c • lieAlgebraTheta I' I g x v :=
  map_smul _ _ _

/-- At a point where the gauge map is the identity, right
translation back is the identity map and θ_R is ledger 309's θ
itself: the identification is invisible exactly at the identity. -/
theorem lieAlgebraTheta_at_identity_point (g : M → G) (x : M)
    (hx : g x = 1) (v : TangentSpace I' x) :
    lieAlgebraTheta I' I g x v = (mfderivTheta I' I g x v : E) := by
  have hR : rightTranslate (g x)⁻¹ = id := by
    rw [hx, inv_one, rightTranslate_one_eq_id]
  show (mfderiv I I (rightTranslate (g x)⁻¹) (g x)
      (mfderivTheta I' I g x v) : E) = (mfderivTheta I' I g x v : E)
  rw [hR]
  simp [mfderiv_id]

/-- Kill: θ_R does not determine the gauge map — distinct constant
gauge maps both have θ_R = 0 everywhere. -/
theorem lieAlgebraTheta_not_determine_gauge {c : G} (hc : c ≠ 1)
    (x0 : M) :
    (∀ x : M, lieAlgebraTheta I' I (fun _ : M => c) x = 0
      ∧ lieAlgebraTheta I' I (fun _ : M => (1 : G)) x = 0)
    ∧ (fun _ : M => c) ≠ (fun _ : M => (1 : G)) := by
  constructor
  · intro x
    exact ⟨lieAlgebraTheta_const c x, lieAlgebraTheta_const 1 x⟩
  · intro h
    exact hc (congrFun h x0)

/-- Kill: right translation by `a ≠ 1` is not the identity — the
identification genuinely moves the tangent seat. -/
theorem rightTranslate_ne_id {a : G} (ha : a ≠ 1) :
    rightTranslate a ≠ id := by
  intro h
  apply ha
  have h1 := congrFun h 1
  simpa [rightTranslate] using h1

end ThetLogos
