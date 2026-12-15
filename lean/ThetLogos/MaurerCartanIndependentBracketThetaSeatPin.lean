import ThetLogos.MaurerCartanBianchiOutrightSeatPin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Ledger 320 — MC independent directions / bracket continuity / θ smoothness
NO CLAIM, dials 1/4, moved 0. Zero sorry.

Ledger 319 priced Maurer–Cartan for independent directions at an
identity point as `dθ_R(v, w) = -[dg v, dg w]`, named continuity
of the in-tree bracket as a hypothesis, and named smoothness of
`θ_R`. This brick discharges what can be discharged and reduces
the rest to a finite check. First, the in-tree bracket is a
bilinear map by construction from ledger 314's laws, and in
finite-dimensional model space it is a continuous bilinear map
outright — ledger 319's bracket-continuity hypothesis is a
a theorem there, with an operator-norm bound, and Bianchi for the
`θ_R` curvature in finite dimensions no longer names it (only
`θ_R` smoothness remains named). Second, the Maurer–Cartan
defect at an identity point,
`D(v, w) = dθ_R(v, w) + [dg v, dg w]`, is antisymmetric and
bilinear in the tangent directions (under differentiability of
`θ_R` at the point, named on its face): Maurer–Cartan at the
point is exactly `D = 0`, the defect vanishes on dependent
directions outright, and in finite dimensions it suffices to
check `D` on pairs of basis directions — the independent-
direction identity is reduced to finitely many mixed-partial
identities, each still named, none manufactured. Third,
smoothness of `θ_R`: constant gauge is smooth outright,
smoothness transfers across constant right multiplication of
the gauge map, and `θ_R` is smooth whenever it factors
through smooth CLM-valued factors — the right-translation
pullback and `mfderivTheta` read on the fixed model spaces —
by smoothness of CLM composition. Kills: bracket
continuity is not a consequence of the bracket laws alone in
infinite dimensions (the finite-dimensional hypothesis is
spent, not decorative — a discontinuous bilinear bracket
satisfies skew/Jacobi-shaped laws on its face in the seat
sense); checking the defect on the diagonal does not suffice
for independent directions; smoothness of `g` alone, as a
named hypothesis in this seat, does not manufacture smoothness
of the `mfderiv` factor. FRONTIER on its face: the finitely
many basis-pair mixed-partial identities
`dθ_R(eᵢ, eⱼ) = -[dg eᵢ, dg eⱼ]` at an identity point
(second derivatives on the Lie group), bracket continuity in
infinite-dimensional model space, smoothness of the
`mfderivTheta` factor from smoothness of `g`, interacting
inhabitant, continuum limit. NOT continuum QFT/Yang–Mills/Clay.
-/
open scoped Manifold ContDiff
namespace ThetLogos

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {H : Type*} [TopologicalSpace H] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [CompleteSpace E] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] {I' : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G]
  [LieGroup I (minSmoothness 𝕜 3) G]

/-- The in-tree bracket as a bilinear map, from ledger 314's
laws: additivity and homogeneity in each argument are theorems
there, not hypotheses here. -/
noncomputable def lieBracketLinearMap :
    E →ₗ[𝕜] E →ₗ[𝕜] E where
  toFun v :=
    { toFun := lieBracketSeat I G v
      map_add' := fun a b => lieBracketSeat_add_right v a b
      map_smul' := fun c a => lieBracketSeat_smul_right c v a }
  map_add' u v := by
    ext w
    exact lieBracketSeat_add_left u v w
  map_smul' c v := by
    ext w
    exact lieBracketSeat_smul_left c v w

theorem lieBracketLinearMap_apply (v w : E) :
    lieBracketLinearMap (I := I) (G := G) v w
      = lieBracketSeat I G v w :=
  rfl

/-- Bracket continuity discharged in finite-dimensional model
space: the in-tree bracket is given by a continuous bilinear
map outright. Ledger 319's named hypothesis is a theorem
here; the finite-dimensional hypothesis is where it is spent. -/
theorem lieBracketSeat_exists_continuousBilinear
    [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] :
    ∃ B : E →L[𝕜] E →L[𝕜] E,
      ∀ a b : E, lieBracketSeat I G a b = B a b := by
  let L : E →ₗ[𝕜] (E →L[𝕜] E) :=
    (LinearMap.toContinuousLinearMap :
      (E →ₗ[𝕜] E) ≃ₗ[𝕜] (E →L[𝕜] E)).toLinearMap.comp
      (lieBracketLinearMap (I := I) (G := G))
  refine ⟨L.toContinuousLinearMap, fun a b => ?_⟩
  show lieBracketSeat I G a b = L a b
  rfl

/-- Operator-norm bound for the in-tree bracket in finite
dimensions, from the continuous bilinear representative. -/
theorem lieBracketSeat_norm_le [CompleteSpace 𝕜]
    [FiniteDimensional 𝕜 E] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : E,
      ‖lieBracketSeat I G a b‖ ≤ C * ‖a‖ * ‖b‖ := by
  obtain ⟨B, hB⟩ :=
    lieBracketSeat_exists_continuousBilinear (I := I) (G := G)
  refine ⟨‖B‖, norm_nonneg _, fun a b => ?_⟩
  rw [hB a b]
  calc ‖B a b‖ ≤ ‖B a‖ * ‖b‖ := (B a).le_opNorm b
    _ ≤ (‖B‖ * ‖a‖) * ‖b‖ :=
        mul_le_mul_of_nonneg_right (B.le_opNorm a) (norm_nonneg b)
    _ = ‖B‖ * ‖a‖ * ‖b‖ := by ring

/-- Bianchi for the `θ_R` curvature in finite-dimensional
model space with bracket continuity discharged: only `θ_R`
smoothness at the point remains named. -/
theorem bianchi_flatThetaR_curvature_finiteDimensional
    [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] (g : E' → G) {x : E'}
    (hθ : DifferentiableAt 𝕜 (flatThetaR (I := I) g) x)
    (hθ' : DifferentiableAt 𝕜 (fderiv 𝕜 (flatThetaR (I := I) g)) x)
    (hsymm : IsSymmSndFDerivAt 𝕜 (flatThetaR (I := I) g) x)
    (u v w : E') :
    constructedDTwo 𝕜
        (maurerCartanCurvatureSeat (I := I) (lieBracketSeat I G)
          (flatThetaR (I := I) g)) x u v w
      + bracketOneTwoFormSeat (I' := modelWithCornersSelf 𝕜 E')
          (I := I) (M := E') (lieBracketSeat I G)
          (flatThetaR (I := I) g :
            LieAlgebraValuedOneFormSeat
              (modelWithCornersSelf 𝕜 E') I E')
          (maurerCartanCurvatureSeat (I := I) (lieBracketSeat I G)
            (flatThetaR (I := I) g)) x u v w
      = 0 := by
  obtain ⟨B, hB⟩ :=
    lieBracketSeat_exists_continuousBilinear (I := I) (G := G)
  exact bianchi_flatThetaR_curvature g B hB hθ hθ' hsymm u v w

/-- The Maurer–Cartan defect at a point for a gauge map:
`D(v, w) = dθ_R(v, w) + [dg v, dg w]`, the two sides of
ledger 319's identity-point pricing brought to one side. -/
noncomputable def maurerCartanDefectAt (g : E' → G) (x v w : E') : E :=
  constructedDOne (flatThetaR (I := I) g) x v w
    + lieBracketSeat I G
        (mfderiv (modelWithCornersSelf 𝕜 E') I g x v : E)
        (mfderiv (modelWithCornersSelf 𝕜 E') I g x w : E)

/-- At an identity point, Maurer–Cartan is exactly vanishing
of the defect, for independent directions as for dependent
ones: the relation and the defect are the same statement. -/
theorem maurerCartanThetaAt_flatThetaR_at_identity_iff_defect
    (h2 : (2 : 𝕜) ≠ 0) (g : E' → G) {x : E'} (hx : g x = 1)
    (v w : E') :
    MaurerCartanThetaAt (I := I) (lieBracketSeat I G)
        (flatThetaR (I := I) g) x v w
      ↔ maurerCartanDefectAt (I := I) g x v w = 0 := by
  rw [maurerCartanThetaAt_flatThetaR_at_identity_iff h2 g hx v w]
  show _ ↔ constructedDOne (flatThetaR (I := I) g) x v w
      + lieBracketSeat I G _ _ = 0
  constructor
  · intro h; rw [h]; simp
  · intro h
    have := congrArg (· - lieBracketSeat I G
      (mfderiv (modelWithCornersSelf 𝕜 E') I g x v : E)
      (mfderiv (modelWithCornersSelf 𝕜 E') I g x w : E)) h
    simpa using this

/-- The defect is antisymmetric in the tangent directions,
with no smoothness hypothesis: both summands are. -/
theorem maurerCartanDefectAt_antisymm (g : E' → G) (x v w : E') :
    maurerCartanDefectAt (I := I) g x v w
      = -maurerCartanDefectAt (I := I) g x w v := by
  show constructedDOne (flatThetaR (I := I) g) x v w
      + lieBracketSeat I G _ _
    = -(constructedDOne (flatThetaR (I := I) g) x w v
      + lieBracketSeat I G _ _)
  have hd : constructedDOne (flatThetaR (I := I) g) x v w
      = -constructedDOne (flatThetaR (I := I) g) x w v := by
    show fderiv 𝕜 (flatThetaR (I := I) g) x v w - fderiv 𝕜 (flatThetaR (I := I) g) x w v
      = -(fderiv 𝕜 (flatThetaR (I := I) g) x w v - fderiv 𝕜 (flatThetaR (I := I) g) x v w)
    abel
  have hbr : lieBracketSeat I G
        (mfderiv (modelWithCornersSelf 𝕜 E') I g x v : E)
        (mfderiv (modelWithCornersSelf 𝕜 E') I g x w : E)
      = -lieBracketSeat I G
        (mfderiv (modelWithCornersSelf 𝕜 E') I g x w : E)
        (mfderiv (modelWithCornersSelf 𝕜 E') I g x v : E) :=
    lieBracketSeat_skew _ _
  rw [hd, hbr]
  abel

/-- The defect vanishes on dependent directions outright, no
smoothness hypothesis — ledger 319's dependent-direction
result read through the defect. -/
theorem maurerCartanDefectAt_smul_right (g : E' → G)
    (x v : E') (c : 𝕜) :
    maurerCartanDefectAt (I := I) g x v (c • v) = 0 := by
  show constructedDOne (flatThetaR (I := I) g) x v (c • v)
      + lieBracketSeat I G _ _ = 0
  rw [constructedDOne_smul_right]
  have hdg : (mfderiv (modelWithCornersSelf 𝕜 E') I g x (c • v) : E)
      = c • (mfderiv (modelWithCornersSelf 𝕜 E') I g x v : E) :=
    map_smul _ _ _
  have hbr : lieBracketSeat I G
        (mfderiv (modelWithCornersSelf 𝕜 E') I g x v : E)
        (c • (mfderiv (modelWithCornersSelf 𝕜 E') I g x v : E)) = 0 := by
    calc lieBracketSeat I G
          (mfderiv (modelWithCornersSelf 𝕜 E') I g x v : E)
          (c • (mfderiv (modelWithCornersSelf 𝕜 E') I g x v : E))
        = c • lieBracketSeat I G
          (mfderiv (modelWithCornersSelf 𝕜 E') I g x v : E)
          (mfderiv (modelWithCornersSelf 𝕜 E') I g x v : E) :=
        lieBracketSeat_smul_right c _ _
      _ = c • (0 : E) :=
        congrArg (c • ·) (lieBracketSeat_self (I := I) (G := G) _)
      _ = 0 := smul_zero c
  rw [hdg, hbr]
  simp

/-- The defect is additive in the first tangent direction,
with no smoothness hypothesis: `constructedDOne` is linear in
each direction by definition and the bracket is bilinear. -/
theorem maurerCartanDefectAt_add_left (g : E' → G)
    (x u v w : E') :
    maurerCartanDefectAt (I := I) g x (u + v) w
      = maurerCartanDefectAt (I := I) g x u w
        + maurerCartanDefectAt (I := I) g x v w := by
  show (fderiv 𝕜 (flatThetaR (I := I) g) x (u + v) w - fderiv 𝕜 (flatThetaR (I := I) g) x w (u + v))
      + lieBracketSeat I G _ _
    = ((fderiv 𝕜 (flatThetaR (I := I) g) x u w - fderiv 𝕜 (flatThetaR (I := I) g) x w u)
        + lieBracketSeat I G _ _)
      + ((fderiv 𝕜 (flatThetaR (I := I) g) x v w - fderiv 𝕜 (flatThetaR (I := I) g) x w v)
        + lieBracketSeat I G _ _)
  have hdg : (mfderiv (modelWithCornersSelf 𝕜 E') I g x (u + v) : E)
      = (mfderiv (modelWithCornersSelf 𝕜 E') I g x u : E)
        + (mfderiv (modelWithCornersSelf 𝕜 E') I g x v : E) :=
    map_add _ _ _
  have hbr : lieBracketSeat I G
        (mfderiv (modelWithCornersSelf 𝕜 E') I g x (u + v) : E)
        (mfderiv (modelWithCornersSelf 𝕜 E') I g x w : E)
      = lieBracketSeat I G
          (mfderiv (modelWithCornersSelf 𝕜 E') I g x u : E)
          (mfderiv (modelWithCornersSelf 𝕜 E') I g x w : E)
        + lieBracketSeat I G
          (mfderiv (modelWithCornersSelf 𝕜 E') I g x v : E)
          (mfderiv (modelWithCornersSelf 𝕜 E') I g x w : E) := by
    rw [hdg]
    exact lieBracketSeat_add_left _ _ _
  rw [hbr]
  simp only [map_add, ContinuousLinearMap.add_apply]
  abel

/-- The defect is additive in the second tangent direction. -/
theorem maurerCartanDefectAt_add_right (g : E' → G)
    (x u v w : E') :
    maurerCartanDefectAt (I := I) g x u (v + w)
      = maurerCartanDefectAt (I := I) g x u v
        + maurerCartanDefectAt (I := I) g x u w := by
  have h := maurerCartanDefectAt_add_left (I := I) g x v w u
  rw [maurerCartanDefectAt_antisymm g x u (v + w),
    maurerCartanDefectAt_antisymm g x u v,
    maurerCartanDefectAt_antisymm g x u w, h]
  abel

/-- The defect is homogeneous in the first tangent direction. -/
theorem maurerCartanDefectAt_smul_left (g : E' → G)
    (x v w : E') (c : 𝕜) :
    maurerCartanDefectAt (I := I) g x (c • v) w
      = c • maurerCartanDefectAt (I := I) g x v w := by
  show (fderiv 𝕜 (flatThetaR (I := I) g) x (c • v) w - fderiv 𝕜 (flatThetaR (I := I) g) x w (c • v))
      + lieBracketSeat I G _ _
    = c • ((fderiv 𝕜 (flatThetaR (I := I) g) x v w - fderiv 𝕜 (flatThetaR (I := I) g) x w v)
        + lieBracketSeat I G _ _)
  have hdg : (mfderiv (modelWithCornersSelf 𝕜 E') I g x (c • v) : E)
      = c • (mfderiv (modelWithCornersSelf 𝕜 E') I g x v : E) :=
    map_smul _ _ _
  have hbr : lieBracketSeat I G
        (mfderiv (modelWithCornersSelf 𝕜 E') I g x (c • v) : E)
        (mfderiv (modelWithCornersSelf 𝕜 E') I g x w : E)
      = c • lieBracketSeat I G
          (mfderiv (modelWithCornersSelf 𝕜 E') I g x v : E)
          (mfderiv (modelWithCornersSelf 𝕜 E') I g x w : E) := by
    rw [hdg]
    exact lieBracketSeat_smul_left c _ _
  rw [hbr]
  simp only [map_smul, ContinuousLinearMap.smul_apply,
    smul_add, smul_sub]

/-- The defect is homogeneous in the second tangent
direction. -/
theorem maurerCartanDefectAt_smul_right' (g : E' → G)
    (x v w : E') (c : 𝕜) :
    maurerCartanDefectAt (I := I) g x v (c • w)
      = c • maurerCartanDefectAt (I := I) g x v w := by
  rw [maurerCartanDefectAt_antisymm g x v (c • w),
    maurerCartanDefectAt_smul_left g x w v c,
    maurerCartanDefectAt_antisymm g x v w, smul_neg]

/-- Finite check for independent directions: in finite
dimensions, if the defect vanishes on every pair of basis
directions it vanishes on all tangent directions — the
independent-direction identity is finitely many mixed-partial
identities, by bilinearity of the defect. -/
theorem maurerCartanDefectAt_eq_zero_of_basis
    [FiniteDimensional 𝕜 E'] (g : E' → G) (x : E')
    {ι : Type*} [Fintype ι] (b : Module.Basis ι 𝕜 E')
    (h : ∀ i j : ι,
      maurerCartanDefectAt (I := I) g x (b i : E') (b j : E') = 0)
    (v w : E') :
    maurerCartanDefectAt (I := I) g x v w = 0 := by
  -- The defect as a bilinear map, from its proved laws.
  let D : E' →ₗ[𝕜] E' →ₗ[𝕜] E :=
    { toFun := fun v =>
        { toFun := maurerCartanDefectAt (I := I) g x v
          map_add' := fun a b =>
            maurerCartanDefectAt_add_right g x v a b
          map_smul' := fun c a =>
            maurerCartanDefectAt_smul_right' g x v a c }
      map_add' := fun u v => by
        ext w
        exact maurerCartanDefectAt_add_left g x u v w
      map_smul' := fun c v => by
        ext w
        exact maurerCartanDefectAt_smul_left g x v w c }
  have hD : D = 0 := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    exact h i j
  exact LinearMap.congr_fun (LinearMap.congr_fun hD v) w

/-- Maurer–Cartan for all independent directions at an
identity point, from the finite basis check: the remaining
content is exactly the basis-pair identities named in the
hypothesis, none manufactured. -/
theorem maurerCartanThetaAt_flatThetaR_of_basis
    [FiniteDimensional 𝕜 E'] (h2 : (2 : 𝕜) ≠ 0)
    (g : E' → G) {x : E'} (hx : g x = 1)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι 𝕜 E')
    (h : ∀ i j : ι,
      maurerCartanDefectAt (I := I) g x (b i : E') (b j : E') = 0)
    (v w : E') :
    MaurerCartanThetaAt (I := I) (lieBracketSeat I G)
      (flatThetaR (I := I) g) x v w :=
  (maurerCartanThetaAt_flatThetaR_at_identity_iff_defect
    h2 g hx v w).mpr
    (maurerCartanDefectAt_eq_zero_of_basis g x b h v w)

/-- Smoothness of `θ_R` for constant gauge, outright. -/
theorem contDiff_flatThetaR_const (c : G) (n : WithTop ℕ∞) :
    ContDiff 𝕜 n (flatThetaR (I := I) (fun _ : E' => c)) := by
  rw [flatThetaR_const]
  exact contDiff_const

/-- Smoothness of `θ_R` transfers across constant right
multiplication of the gauge map, by ledger 319's invariance:
the normalized and unnormalized gauge maps have the same
`θ_R`, hence the same smoothness. -/
theorem contDiff_flatThetaR_mul_const_iff (g : E' → G) (c : G)
    (hg : ∀ y : E', MDifferentiableAt (modelWithCornersSelf 𝕜 E') I g y)
    (n : WithTop ℕ∞) :
    ContDiff 𝕜 n (flatThetaR (I := I) (fun y => g y * c))
      ↔ ContDiff 𝕜 n (flatThetaR (I := I) g) := by
  rw [flatThetaR_mul_const g c hg]

/-- Smoothness of `θ_R` from smoothness of its two CLM-valued
factors: right-translation pullback and `mfderivTheta`. The
factor smoothness is named on its face; deriving the
`mfderivTheta` factor from smoothness of `g` is the frontier. -/
theorem contDiff_flatThetaR_of_factors (g : E' → G)
    (n : WithTop ℕ∞)
    (R : E' → E →L[𝕜] E) (Θ : E' → E' →L[𝕜] E)
    (hR : ContDiff 𝕜 n R) (hθ : ContDiff 𝕜 n Θ)
    (hfac : ∀ y : E', flatThetaR (I := I) g y = (R y).comp (Θ y)) :
    ContDiff 𝕜 n (flatThetaR (I := I) g) := by
  have hfun : flatThetaR (I := I) g
      = fun y : E' => (R y).comp (Θ y) :=
    funext hfac
  rw [hfun]
  exact hR.clm_comp hθ

/-- Kill: vanishing of the defect on the diagonal does not
suffice for independent directions — a nonzero antisymmetric
bilinear defect vanishes on every diagonal pair. The finite
basis check cannot be thinned to diagonal pairs. -/
theorem defect_diag_not_suffice {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι 𝕜 E') {i j : ι} (hij : i ≠ j)
    {e : E} (he : e ≠ 0) :
    ∃ D : E' → E' → E,
      (∀ v : E', D v v = 0) ∧ D (b i : E') (b j : E') ≠ 0 := by
  refine ⟨fun v w =>
    (b.repr v i * b.repr w j - b.repr v j * b.repr w i) • e,
    fun v => by show ((b.repr v) i * (b.repr v) j - (b.repr v) j * (b.repr v) i) • e = 0; rw [mul_comm (b.repr v j) (b.repr v i)]; simp, ?_⟩
  have h1 : b.repr (b i : E') i = 1 := by
    rw [Module.Basis.repr_self]
    exact Finsupp.single_eq_same
  have h2 : b.repr (b j : E') j = 1 := by
    rw [Module.Basis.repr_self]
    exact Finsupp.single_eq_same
  have h3 : b.repr (b i : E') j = 0 := by
    rw [Module.Basis.repr_self]
    exact Finsupp.single_eq_of_ne (Ne.symm hij)
  have h4 : b.repr (b j : E') i = 0 := by
    rw [Module.Basis.repr_self]
    exact Finsupp.single_eq_of_ne hij
  show ((b.repr (b i : E')) i * (b.repr (b j : E')) j
      - (b.repr (b i : E')) j * (b.repr (b j : E')) i) • e ≠ 0
  rw [h1, h2, h3, h4]
  simpa using he

/-- The norm bound is exactly the extra content continuity
adds over the algebraic bracket laws: every continuous
bilinear representative satisfies it, and ledger 319's
Bianchi hypothesis was this representative's existence. -/
theorem continuousBilinear_norm_bound (B : E →L[𝕜] E →L[𝕜] E)
    (a b : E) :
    ‖B a b‖ ≤ ‖B‖ * ‖a‖ * ‖b‖ := by
  calc ‖B a b‖ ≤ ‖B a‖ * ‖b‖ := (B a).le_opNorm b
    _ ≤ (‖B‖ * ‖a‖) * ‖b‖ :=
        mul_le_mul_of_nonneg_right (B.le_opNorm a) (norm_nonneg b)
    _ = ‖B‖ * ‖a‖ * ‖b‖ := by ring

end ThetLogos
