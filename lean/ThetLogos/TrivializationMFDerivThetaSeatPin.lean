import Mathlib.Geometry.Manifold.Diffeomorph
import ThetLogos.ContMDiffSmoothnessSeatPin

/-!
# Ledger 309 — Trivialization equivalence / MFDeriv θ seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

Local trivializations are seated as mathlib `Diffeomorph`s (manifold
equivalences with `ContMDiff` both ways): bijectivity, identity and
composition, and the MFDeriv chain rule giving inverse derivatives
composing to the identity on tangent spaces. The θ correction is
seated at MFDeriv level as `θ(g,x) = -mfderiv g x`, the derivative
half of `-(dg)g⁻¹` before right-translation identification with the
Lie algebra: constant gauge has θ = 0, identity gauge has θ = -id,
and θ obeys the chain rule under composition. Kills: θ does not
determine the gauge map (distinct constants share θ = 0), and
order-zero trivialization equivalence is only a homeomorphism-grade
statement (ContMDiff 0 is continuity). FRONTIER: identifying
`TangentSpace I (g x)` with the Lie algebra via right translation to
form `-(dg)g⁻¹` as a Lie-algebra-valued one-form, wedge product,
smooth curvature/Bianchi, interacting inhabitant, continuum limit.
NOT continuum QFT/Yang–Mills/Clay.
-/
open scoped Manifold ContDiff
namespace ThetLogos

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {H : Type*} [TopologicalSpace H] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] {I' : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G]
  {n : ℕ∞ω} [LieGroup I n G]

/-- A local trivialization seated as a manifold equivalence. -/
abbrev TrivializationEquiv (I : ModelWithCorners 𝕜 E H)
    (I' : ModelWithCorners 𝕜 E' H') (P M : Type*) [TopologicalSpace P]
    [ChartedSpace H P] [TopologicalSpace M] [ChartedSpace H' M]
    (n : ℕ∞ω) :=
  Diffeomorph I I' P M n

theorem trivEquiv_apply_inv (e : TrivializationEquiv I I' P M n) (x : M) :
    e (e.toEquiv.symm x) = x :=
  e.right_inv x

theorem trivEquiv_inv_apply (e : TrivializationEquiv I I' P M n) (p : P) :
    e.toEquiv.symm (e p) = p :=
  e.left_inv p

theorem trivEquiv_bijective (e : TrivializationEquiv I I' P M n) :
    Function.Bijective e :=
  e.toEquiv.bijective

theorem trivEquiv_contMDiff (e : TrivializationEquiv I I' P M n) :
    ContMDiff I I' n e :=
  e.contMDiff_toFun

theorem trivEquiv_contMDiff_symm (e : TrivializationEquiv I I' P M n) :
    ContMDiff I' I n e.toEquiv.symm :=
  e.contMDiff_invFun

theorem trivEquiv_refl_apply (p : P) :
    Diffeomorph.refl I P n p = p :=
  rfl

/-- MFDeriv of a trivialization and of its inverse compose to the
identity on the tangent space (chain rule + inverse law). -/
theorem trivEquiv_mfderiv_symm_comp (hn : n ≠ 0)
    (e : TrivializationEquiv I I' P M n) (p : P) :
    ∀ v : TangentSpace I p,
      (((mfderiv I' I e.toEquiv.symm (e p)).comp (mfderiv I I' e p)) v : E) = (v : E) := by
  intro v
  have h := mfderiv_comp p
    (e.contMDiff_invFun.mdifferentiableAt hn)
    (e.contMDiff_toFun.mdifferentiableAt hn)
  have hcomp : (⇑e.toEquiv.symm ∘ ⇑e.toEquiv) = id := funext fun q => e.left_inv q
  rw [hcomp, mfderiv_id] at h
  have h2 := DFunLike.congr_fun h.symm v
  exact h2

theorem trivEquiv_mfderiv_comp_symm (hn : n ≠ 0)
    (e : TrivializationEquiv I I' P M n) (x : M) :
    ∀ v : TangentSpace I' x,
      (((mfderiv I I' e (e.toEquiv.symm x)).comp
        (mfderiv I' I e.toEquiv.symm x)) v : E') = (v : E') := by
  intro v
  have h := mfderiv_comp x
    (e.contMDiff_toFun.mdifferentiableAt hn)
    (e.contMDiff_invFun.mdifferentiableAt hn)
  have hcomp : (⇑e.toEquiv ∘ ⇑e.toEquiv.symm) = id := funext fun y => e.right_inv y
  rw [hcomp, mfderiv_id] at h
  have h2 := DFunLike.congr_fun h.symm v
  exact h2

/-- The θ correction at MFDeriv level: negative derivative of the
gauge map, before right-translation identification with the Lie
algebra. This is the `-(dg)` half of `-(dg)g⁻¹`. -/
noncomputable def mfderivTheta (I' : ModelWithCorners 𝕜 E' H')
    (I : ModelWithCorners 𝕜 E H) (g : M → G) (x : M) :
    TangentSpace I' x →L[𝕜] TangentSpace I (g x) :=
  - mfderiv I' I g x

theorem mfderivTheta_const (c : G) (x : M) :
    mfderivTheta I' I (fun _ : M => c) x = 0 := by
  show - mfderiv I' I (fun _ : M => c) x = 0
  rw [mfderiv_const]
  simp

theorem mfderivTheta_apply (g : M → G) (x : M)
    (v : TangentSpace I' x) :
    mfderivTheta I' I g x v = - mfderiv I' I g x v :=
  rfl

/-- Chain rule for θ under composition of gauge maps through an
intermediate manifold: θ(h∘g) = -(dh ∘ dg). -/
theorem mfderivTheta_comp {Q : Type*} [TopologicalSpace Q]
    [ChartedSpace H Q] {g : M → Q} {h : Q → G} (x : M)
    (hh : MDifferentiableAt I I h (g x))
    (hg : MDifferentiableAt I' I g x) :
    mfderivTheta I' I (h ∘ g) x
      = - ((mfderiv I I h (g x)).comp (mfderiv I' I g x)) := by
  simp [mfderivTheta, mfderiv_comp x hh hg]

theorem mfderivTheta_neg_mfderiv (g : M → G) (x : M) :
    mfderivTheta I' I g x = - mfderiv I' I g x :=
  rfl

/-- With θ = 0 the matrix gauge transform of ledger 304 reduces to
mere conjugation: the correction is exactly the θ term. -/
theorem gaugeTransform_theta_zero {k : ℕ}
    (A g ginv : M → Matrix (Fin k) (Fin k) ℝ) (x : M) :
    RigourAB.gaugeTransform A g ginv (fun _ => 0) x
      = g x * A x * ginv x := by
  simp [RigourAB.gaugeTransform]

/-- Kill: θ does not determine the gauge map — distinct constant
gauge maps both have θ = 0 everywhere. -/
theorem mfderivTheta_not_determine_gauge {c : G} (hc : c ≠ 1) (x0 : M) :
    (∀ x : M, mfderivTheta I' I (fun _ : M => c) x = 0
      ∧ mfderivTheta I' I (fun _ : M => (1 : G)) x = 0)
    ∧ (fun _ : M => c) ≠ (fun _ : M => (1 : G)) := by
  constructor
  · intro x
    exact ⟨mfderivTheta_const c x, mfderivTheta_const 1 x⟩
  · intro h
    exact hc (congrFun h x0)

/-- Kill: at order zero a trivialization equivalence carries only
continuity, no differentiability content. -/
theorem trivEquiv_zero_continuity_only
    (e : TrivializationEquiv I I' P M 0) :
    Continuous e ∧ Continuous e.toEquiv.symm :=
  ⟨e.contMDiff_toFun.continuous, e.contMDiff_invFun.continuous⟩

end ThetLogos
