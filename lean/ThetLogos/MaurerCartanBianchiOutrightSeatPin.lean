import ThetLogos.MaurerCartanThetaNonlinearSeatPin

/-!
# Ledger 319 — Maurer–Cartan for θ_R from arbitrary g / Bianchi outright seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

Ledger 318 transferred the Maurer–Cartan relation for `θ_R`
under nonlinear transition, but the relation for `θ_R` from an
arbitrary gauge map `g` outright, and Bianchi with `d`
constructed rather than supplied, were still FRONTIER. This
brick closes what can be closed outright and prices the rest
exactly. First, `θ_R` is invariant under right multiplication
of the gauge map by a constant, for arbitrary `g` with no
smoothness hypothesis: `θ_R (g · c) = θ_R g`, so the relation
at `x` for `g` is the relation at `x` for the normalized gauge
map `y ↦ g y * (g x)⁻¹`, which is the identity at `x` — the
general case is the identity-point case. At an identity point
the relation is priced as an exact identity,
`dθ_R(v, w) = -[dg v, dg w]` (clean form under the named
hypothesis `(2 : 𝕜) ≠ 0`; the doubled relation of ledger 316
is characteristic-free and vacuous in characteristic two),
with the bracket the in-tree
bracket of ledger 314; and the relation holds outright, for
arbitrary `g` and with no smoothness hypothesis, on dependent
tangent directions `w = c • v`, where both sides vanish by
antisymmetry. Second, Bianchi with `d` constructed: for the
corrected curvature seat `F = 2 dA + A∧A` of ledger 316, with
the bracket given by a continuous bilinear map satisfying skew
and Jacobi and `A` twice differentiable at the point with
symmetric second derivative, `dF + [A, F] = 0` at the point —
ledger 312's supplied-`dF` hypothesis `hdF` is discharged, the
identity is a theorem about the constructed `d`, not a seat
law. Kills: right-multiplication invariance means `θ_R` does
not determine `g` even up to the relation — `g` and `g · c`
share `θ_R` for `c ≠ 1`; and Bianchi does not imply flatness —
a constant form with nonzero bracket of values satisfies
Bianchi by Jacobi while its curvature is nonzero, so Bianchi
alone never proves Maurer–Cartan. FRONTIER on its face: the
identity `dθ_R(v, w) = -[dg v, dg w]` for independent
directions at an identity point (second derivatives on the Lie
group, identifying the mixed partial of
`(y, z) ↦ g z * (g y)⁻¹` with the bracket of invariant fields),
continuity of the in-tree bracket `lieBracketSeat` as a
bilinear map (the Bianchi theorem names it as a hypothesis on
the bracket seat), smoothness of `θ_R`, interacting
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

/-- `θ_R` is invariant under right multiplication of the gauge
map by a constant, for arbitrary `g`: the extra right
translation in `d(g · c)` is undone by the right translation
back by `(g y * c)⁻¹`. No smoothness hypothesis: where `g` is
not differentiable both sides are built from the same
`mfderiv` data and the cancellation is algebraic. -/
theorem flatThetaR_mul_const (g : E' → G) (c : G)
    (hg : ∀ y : E', MDifferentiableAt (modelWithCornersSelf 𝕜 E') I g y) :
    flatThetaR (I := I) (fun y => g y * c) = flatThetaR (I := I) g := by
  have hM : minSmoothness 𝕜 3 ≠ 0 :=
    (lt_of_lt_of_le (by simp) le_minSmoothness).ne'
  funext y
  ext v
  have hcomp : (fun y => g y * c) = rightTranslate c ∘ g := rfl
  have hderiv : mfderiv (modelWithCornersSelf 𝕜 E') I
        (fun y => g y * c) y
      = (mfderiv I I (rightTranslate c) (g y)).comp
          (mfderiv (modelWithCornersSelf 𝕜 E') I g y) := by
    rw [hcomp]
    exact mfderiv_comp y
      ((contMDiff_mul_right (I := I) (n := minSmoothness 𝕜 3)
        (a := c)).mdifferentiableAt hM) (hg y)
  show lieAlgebraTheta (modelWithCornersSelf 𝕜 E') I
        (fun y => g y * c) y v
      = lieAlgebraTheta (modelWithCornersSelf 𝕜 E') I g y v
  show (mfderiv I I (rightTranslate (g y * c)⁻¹) (g y * c)
        (mfderivTheta (modelWithCornersSelf 𝕜 E') I
          (fun y => g y * c) y v) : E)
      = (mfderiv I I (rightTranslate (g y)⁻¹) (g y)
          (mfderivTheta (modelWithCornersSelf 𝕜 E') I g y v) : E)
  simp only [mfderivTheta, neg_apply]
  rw [hderiv]
  have hR : (mfderiv I I (rightTranslate (g y * c)⁻¹) (g y * c)).comp
        (mfderiv I I (rightTranslate c) (g y))
      = mfderiv I I (rightTranslate (g y)⁻¹) (g y) := by
    have h := mfderiv_comp (g y)
      (g := rightTranslate (g y * c)⁻¹) (f := rightTranslate c)
      ((contMDiff_mul_right (I := I) (n := minSmoothness 𝕜 3)
        (a := (g y * c)⁻¹)).mdifferentiableAt hM)
      ((contMDiff_mul_right (I := I) (n := minSmoothness 𝕜 3)
        (a := c)).mdifferentiableAt hM)
    have hcc : rightTranslate (g y * c)⁻¹ ∘ rightTranslate c
        = rightTranslate (g y)⁻¹ := by
      rw [rightTranslate_comp]
      congr 1
      group
    rw [hcc] at h
    exact h.symm
  set ξ : TangentSpace I (g y) :=
    mfderiv (modelWithCornersSelf 𝕜 E') I g y v with hξ
  set η : TangentSpace I (g y * c) :=
    mfderiv I I (rightTranslate c) (g y) ξ with hη
  change (mfderiv I I (rightTranslate (g y * c)⁻¹) (g y * c) (-η) : E)
      = (mfderiv I I (rightTranslate (g y)⁻¹) (g y) (-ξ) : E)
  rw [map_neg, map_neg]
  congr 1
  have hξ' := DFunLike.congr_fun hR ξ
  exact hξ'

/-- The normalized gauge map at `x` is the identity at `x`. -/
theorem mul_inv_self_eq_one (g : E' → G) (x : E') :
    g x * (g x)⁻¹ = 1 :=
  mul_inv_cancel _

/-- Maurer–Cartan at `x` for an arbitrary gauge map `g` is
Maurer–Cartan at `x` for the normalized gauge map
`y ↦ g y * (g x)⁻¹`, which is the identity at `x`: the general
case is the identity-point case, by right-multiplication
invariance. -/
theorem maurerCartanThetaAt_flatThetaR_normalize (g : E' → G)
    (hg : ∀ y : E', MDifferentiableAt (modelWithCornersSelf 𝕜 E') I g y)
    (x v w : E') :
    MaurerCartanThetaAt (I := I) (lieBracketSeat I G)
        (flatThetaR (I := I) (fun y => g y * (g x)⁻¹)) x v w
      ↔ MaurerCartanThetaAt (I := I) (lieBracketSeat I G)
          (flatThetaR (I := I) g) x v w := by
  rw [flatThetaR_mul_const g (g x)⁻¹ hg]

/-- The Maurer–Cartan relation in clean form: given skew, the
doubled relation of ledger 316 is `dθ(v, w) = -[θ v, θ w]`,
since `θ∧θ` is twice the bracket of values. -/
theorem maurerCartanThetaAt_iff (br : E → E → E)
    (h2 : (2 : 𝕜) ≠ 0)
    (hskew : ∀ a b : E, br a b = -br b a)
    (θ : FlatOneFormSeat 𝕜 E' E) (x v w : E') :
    MaurerCartanThetaAt (I := I) br θ x v w
      ↔ constructedDOne θ x v w = -br (θ x v) (θ x w) := by
  have hw : wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I)
        (M := E') br
        (θ : LieAlgebraValuedOneFormSeat
          (modelWithCornersSelf 𝕜 E') I E')
        (θ : LieAlgebraValuedOneFormSeat
          (modelWithCornersSelf 𝕜 E') I E') x v w
      = br (θ x v) (θ x w) + br (θ x v) (θ x w) :=
    wedgeBracketForm_self br hskew _ x v w
  show constructedDOne θ x v w + constructedDOne θ x v w = _ ↔ _
  rw [hw]
  constructor
  · intro h
    have hsum : constructedDOne θ x v w + constructedDOne θ x v w
        = (-br (θ x v) (θ x w)) + (-br (θ x v) (θ x w)) := by
      rw [h]; abel
    have h3 : (2 : 𝕜) • constructedDOne θ x v w
        = (2 : 𝕜) • (-br (θ x v) (θ x w)) := by
      rw [two_smul, two_smul]; exact hsum
    exact smul_right_injective E h2 h3
  · intro h
    rw [h]; abel

/-- At an identity point, Maurer–Cartan for `θ_R` from an
arbitrary gauge map `g` is exactly the identity
`dθ_R(v, w) = -[dg v, dg w]` with the in-tree bracket: the
remaining content of the relation, priced as an iff, not
assumed. -/
theorem maurerCartanThetaAt_flatThetaR_at_identity_iff
    (h2 : (2 : 𝕜) ≠ 0)
    (g : E' → G) {x : E'} (hx : g x = 1) (v w : E') :
    MaurerCartanThetaAt (I := I) (lieBracketSeat I G)
        (flatThetaR (I := I) g) x v w
      ↔ constructedDOne (flatThetaR (I := I) g) x v w
          = -lieBracketSeat I G
              (mfderiv (modelWithCornersSelf 𝕜 E') I g x v : E)
              (mfderiv (modelWithCornersSelf 𝕜 E') I g x w : E) := by
  rw [maurerCartanThetaAt_iff _ h2 (fun a b => lieBracketSeat_skew a b)]
  rw [flatThetaR_at_identity_point g x hx v,
    flatThetaR_at_identity_point g x hx w]
  set V : E := mfderiv (modelWithCornersSelf 𝕜 E') I g x v with hV
  set W : E := mfderiv (modelWithCornersSelf 𝕜 E') I g x w with hW
  have hbr : lieBracketSeat I G (-V) (-W)
      = lieBracketSeat I G V W := by
    have h1 : ∀ a b : E, lieBracketSeat I G (-a) b
        = -lieBracketSeat I G a b := by
      intro a b
      have := lieBracketSeat_smul_left (I := I) (G := G) (-1 : 𝕜) a b
      simpa using this
    rw [h1, lieBracketSeat_skew, h1, lieBracketSeat_skew]
    simp
  clear_value V W
  constructor
  · intro h
    rw [h]
    exact congrArg Neg.neg hbr
  · intro h
    rw [h]
    exact congrArg Neg.neg hbr.symm

/-- Constructed `d` vanishes on dependent tangent directions,
for every flat form, with no smoothness hypothesis:
antisymmetry plus linearity in each argument. -/
theorem constructedDOne_smul_right (θ : FlatOneFormSeat 𝕜 E' E)
    (x v : E') (c : 𝕜) :
    constructedDOne θ x v (c • v) = 0 := by
  show fderiv 𝕜 θ x v (c • v) - fderiv 𝕜 θ x (c • v) v = 0
  rw [map_smul, map_smul, ContinuousLinearMap.smul_apply, sub_self]

/-- Maurer–Cartan for `θ_R` from an arbitrary gauge map `g`
holds outright on dependent tangent directions `w = c • v`,
with no smoothness hypothesis: both sides vanish. The
independent-direction identity is the frontier named above;
the dependent case is a theorem now. -/
theorem maurerCartanThetaAt_flatThetaR_smul_right (h2 : (2 : 𝕜) ≠ 0)
    (g : E' → G) (x v : E') (c : 𝕜) :
    MaurerCartanThetaAt (I := I) (lieBracketSeat I G)
      (flatThetaR (I := I) g) x v (c • v) := by
  rw [maurerCartanThetaAt_iff _ h2 (fun a b => lieBracketSeat_skew a b),
    constructedDOne_smul_right]
  have hθ : flatThetaR (I := I) g x (c • v)
      = c • flatThetaR (I := I) g x v :=
    map_smul _ _ _
  rw [hθ, lieBracketSeat_smul_right, lieBracketSeat_self]
  simp

/-- Maurer–Cartan for `θ_R` from an arbitrary gauge map holds
outright on the diagonal, no smoothness hypothesis. -/
theorem maurerCartanThetaAt_flatThetaR_diag (h2 : (2 : 𝕜) ≠ 0)
    (g : E' → G) (x v : E') :
    MaurerCartanThetaAt (I := I) (lieBracketSeat I G)
      (flatThetaR (I := I) g) x v v := by
  have h := maurerCartanThetaAt_flatThetaR_smul_right (I := I) h2 g x v 1
  simpa using h

/-- Kill: `θ_R` does not determine the gauge map, even with
the Maurer–Cartan relation in hand — `g` and `g · c` share
`θ_R` exactly for `c ≠ 1`, by right-multiplication invariance.
The relation sees the gauge map only up to constant right
multiplication. -/
theorem flatThetaR_not_determine_gauge_mul {c : G} (hc : c ≠ 1)
    (g : E' → G)
    (hg : ∀ y : E', MDifferentiableAt (modelWithCornersSelf 𝕜 E') I g y)
    (x0 : E') (hgx : g x0 = 1) :
    flatThetaR (I := I) (fun y => g y * c) = flatThetaR (I := I) g
      ∧ (fun y => g y * c) ≠ g := by
  refine ⟨flatThetaR_mul_const g c hg, ?_⟩
  intro h
  apply hc
  have h1 := congrFun h x0
  rw [hgx, one_mul] at h1
  exact h1

/-- Kill: in characteristic two the doubled Maurer–Cartan
relation of ledger 316 is vacuous — both sides are twice
something, hence zero, for every form. The clean form
`dθ = -[θ, θ]` is exactly where `(2 : 𝕜) ≠ 0` is spent. -/
theorem maurerCartanThetaAt_of_two_eq_zero (h2 : (2 : 𝕜) = 0)
    (br : E → E → E)
    (hskew : ∀ a b : E, br a b = -br b a)
    (θ : FlatOneFormSeat 𝕜 E' E) (x v w : E') :
    MaurerCartanThetaAt (I := I) br θ x v w := by
  have hw : wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I)
        (M := E') br
        (θ : LieAlgebraValuedOneFormSeat
          (modelWithCornersSelf 𝕜 E') I E')
        (θ : LieAlgebraValuedOneFormSeat
          (modelWithCornersSelf 𝕜 E') I E') x v w
      = br (θ x v) (θ x w) + br (θ x v) (θ x w) :=
    wedgeBracketForm_self br hskew _ x v w
  show constructedDOne θ x v w + constructedDOne θ x v w = _
  rw [hw, ← two_smul 𝕜 (constructedDOne θ x v w),
    ← two_smul 𝕜 (br (θ x v) (θ x w)), h2]
  simp

/-- Derivative of the wedge of a form with itself, for a
bracket given by a continuous bilinear map `B`: the product
rule, with differentiability of the form named on its face.
Continuity of the bracket is the hypothesis ledger 314's
in-tree bracket does not yet supply. -/
theorem fderiv_wedgeBracketForm_self (B : E →L[𝕜] E →L[𝕜] E)
    {A : FlatOneFormSeat 𝕜 E' E} {x : E'}
    (hA : DifferentiableAt 𝕜 A x) (u v w : E') :
    fderiv 𝕜 (fun y => wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E')
        (I := I) (M := E') (fun a b => B a b)
        (A : LieAlgebraValuedOneFormSeat
          (modelWithCornersSelf 𝕜 E') I E')
        (A : LieAlgebraValuedOneFormSeat
          (modelWithCornersSelf 𝕜 E') I E') y v w) x u
      = B (A x v) (fderiv 𝕜 A x u w) + B (fderiv 𝕜 A x u v) (A x w)
        - B (A x w) (fderiv 𝕜 A x u v) - B (fderiv 𝕜 A x u w) (A x v) := by
  have hterm : ∀ a b : E',
      fderiv 𝕜 (fun y => B (A y a) (A y b)) x u
        = B (A x a) (fderiv 𝕜 A x u b) + B (fderiv 𝕜 A x u a) (A x b) := by
    intro a b
    have h1 := hA.hasFDerivAt.clm_apply (hasFDerivAt_const a x)
    have h2 := hA.hasFDerivAt.clm_apply (hasFDerivAt_const b x)
    have hB := (ContinuousLinearMap.hasFDerivAt B).comp x h1
    have h := (hB.clm_apply h2).fderiv
    have hcongr := DFunLike.congr_fun h u
    simpa [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply] using hcongr
  have hfun : (fun y => wedgeBracketForm
        (I' := modelWithCornersSelf 𝕜 E') (I := I) (M := E')
        (fun a b => B a b)
        (A : LieAlgebraValuedOneFormSeat
          (modelWithCornersSelf 𝕜 E') I E')
        (A : LieAlgebraValuedOneFormSeat
          (modelWithCornersSelf 𝕜 E') I E') y v w)
      = fun y => B (A y v) (A y w) - B (A y w) (A y v) :=
    rfl
  have hdiff : ∀ a b : E',
      DifferentiableAt 𝕜 (fun y => B (A y a) (A y b)) x := by
    intro a b
    exact ((ContinuousLinearMap.differentiableAt B).comp x
      (hA.clm_apply (differentiableAt_const a))).clm_apply
      (hA.clm_apply (differentiableAt_const b))
  rw [hfun, fderiv_fun_sub (hdiff v w) (hdiff w v)]
  simp only [ContinuousLinearMap.sub_apply, hterm]
  abel

/-- Bianchi identity with `d` constructed, outright: for the
corrected curvature seat `F = 2 dA + A∧A`, a bracket given by
a continuous bilinear map satisfying skew and Jacobi, and `A`
twice differentiable at `x` with symmetric second derivative,
`dF + [A, F] = 0` at `x`. Ledger 312's supplied-`dF`
hypothesis is discharged: this is a theorem about the
constructed `d` of ledger 315, resting on `d ∘ d = 0`, the
product rule for the wedge, and Jacobi. -/
theorem bianchi_constructed (B : E →L[𝕜] E →L[𝕜] E)
    (hskew : ∀ a b : E, B a b = -B b a)
    (hjacobi : ∀ a b c : E,
      B a (B b c) + B b (B c a) + B c (B a b) = 0)
    {A : FlatOneFormSeat 𝕜 E' E} {x : E'}
    (hA : DifferentiableAt 𝕜 A x)
    (hA' : DifferentiableAt 𝕜 (fderiv 𝕜 A) x)
    (hsymm : IsSymmSndFDerivAt 𝕜 A x) (u v w : E') :
    constructedDTwo 𝕜
        (maurerCartanCurvatureSeat (I := I) (fun a b => B a b) A)
        x u v w
      + bracketOneTwoFormSeat (I' := modelWithCornersSelf 𝕜 E')
          (I := I) (M := E') (fun a b => B a b)
          (A : LieAlgebraValuedOneFormSeat
            (modelWithCornersSelf 𝕜 E') I E')
          (maurerCartanCurvatureSeat (I := I) (fun a b => B a b) A)
          x u v w
      = 0 := by
  have hF : ∀ y : E', ∀ a b : E',
      maurerCartanCurvatureSeat (I := I) (fun a b => B a b) A y a b
        = constructedDOne A y a b + constructedDOne A y a b
          + wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E')
              (I := I) (M := E') (fun a b => B a b)
              (A : LieAlgebraValuedOneFormSeat
                (modelWithCornersSelf 𝕜 E') I E')
              (A : LieAlgebraValuedOneFormSeat
                (modelWithCornersSelf 𝕜 E') I E') y a b :=
    fun y a b => rfl
  have hdF : ∀ a b c : E',
      fderiv 𝕜 (fun y =>
          maurerCartanCurvatureSeat (I := I) (fun a b => B a b) A y b c)
          x a
        = (fderiv 𝕜 (fun y => constructedDOne A y b c) x a
            + fderiv 𝕜 (fun y => constructedDOne A y b c) x a)
          + fderiv 𝕜 (fun y => wedgeBracketForm
              (I' := modelWithCornersSelf 𝕜 E') (I := I) (M := E')
              (fun a b => B a b)
              (A : LieAlgebraValuedOneFormSeat
                (modelWithCornersSelf 𝕜 E') I E')
              (A : LieAlgebraValuedOneFormSeat
                (modelWithCornersSelf 𝕜 E') I E') y b c) x a := by
    intro a b c
    have hfun : (fun y =>
          maurerCartanCurvatureSeat (I := I) (fun a b => B a b) A y b c)
        = fun y => (constructedDOne A y b c + constructedDOne A y b c)
            + wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E')
                (I := I) (M := E') (fun a b => B a b)
                (A : LieAlgebraValuedOneFormSeat
                  (modelWithCornersSelf 𝕜 E') I E')
                (A : LieAlgebraValuedOneFormSeat
                  (modelWithCornersSelf 𝕜 E') I E') y b c :=
      funext fun y => hF y b c
    have hd1 : DifferentiableAt 𝕜
        (fun y => constructedDOne A y b c) x :=
      (differentiableAt_eval_fderiv hA' b c).sub
        (differentiableAt_eval_fderiv hA' c b)
    have hd2 : DifferentiableAt 𝕜 (fun y => wedgeBracketForm
          (I' := modelWithCornersSelf 𝕜 E') (I := I) (M := E')
          (fun a b => B a b)
          (A : LieAlgebraValuedOneFormSeat
            (modelWithCornersSelf 𝕜 E') I E')
          (A : LieAlgebraValuedOneFormSeat
            (modelWithCornersSelf 𝕜 E') I E') y b c) x := by
      have hfun2 : (fun y => wedgeBracketForm
            (I' := modelWithCornersSelf 𝕜 E') (I := I) (M := E')
            (fun a b => B a b)
            (A : LieAlgebraValuedOneFormSeat
              (modelWithCornersSelf 𝕜 E') I E')
            (A : LieAlgebraValuedOneFormSeat
              (modelWithCornersSelf 𝕜 E') I E') y b c)
          = fun y => B (A y b) (A y c) - B (A y c) (A y b) :=
        rfl
      rw [hfun2]
      exact (((ContinuousLinearMap.differentiableAt B).comp x
        (hA.clm_apply (differentiableAt_const b))).clm_apply
        (hA.clm_apply (differentiableAt_const c))).sub
        (((ContinuousLinearMap.differentiableAt B).comp x
        (hA.clm_apply (differentiableAt_const c))).clm_apply
        (hA.clm_apply (differentiableAt_const b)))
    have hder := ((hd1.hasFDerivAt.add hd1.hasFDerivAt).add
      hd2.hasFDerivAt).fderiv
    rw [hfun]
    have hcongr := DFunLike.congr_fun hder a
    simpa only [Pi.add_def, ContinuousLinearMap.add_apply] using hcongr
  have hdd : constructedDTwo 𝕜 (constructedDOne A) x u v w = 0 :=
    constructedDTwo_constructedDOne hA' hsymm u v w
  rw [constructedDTwo_apply, hdF u v w, hdF v u w, hdF w u v]
  have hdd' : fderiv 𝕜 (fun y => constructedDOne A y v w) x u
        - fderiv 𝕜 (fun y => constructedDOne A y u w) x v
        + fderiv 𝕜 (fun y => constructedDOne A y u v) x w = 0 :=
    hdd
  rw [fderiv_wedgeBracketForm_self B hA u v w,
    fderiv_wedgeBracketForm_self B hA v u w,
    fderiv_wedgeBracketForm_self B hA w u v]
  show _ + bracketOneTwoFormSeat (I' := modelWithCornersSelf 𝕜 E')
        (I := I) (M := E') (fun a b => B a b)
        (A : LieAlgebraValuedOneFormSeat
          (modelWithCornersSelf 𝕜 E') I E')
        (maurerCartanCurvatureSeat (I := I) (fun a b => B a b) A)
        x u v w = 0
  have hb : bracketOneTwoFormSeat (I' := modelWithCornersSelf 𝕜 E')
        (I := I) (M := E') (fun a b => B a b)
        (A : LieAlgebraValuedOneFormSeat
          (modelWithCornersSelf 𝕜 E') I E')
        (maurerCartanCurvatureSeat (I := I) (fun a b => B a b) A)
        x u v w
      = B (A x u)
          (maurerCartanCurvatureSeat (I := I) (fun a b => B a b) A x v w)
        + B (A x v)
          (maurerCartanCurvatureSeat (I := I) (fun a b => B a b) A x w u)
        + B (A x w)
          (maurerCartanCurvatureSeat (I := I) (fun a b => B a b) A x u v) :=
    rfl
  rw [hb, hF x v w, hF x w u, hF x u v]
  have hdA : ∀ a b : E', constructedDOne A x a b
      = fderiv 𝕜 A x a b - fderiv 𝕜 A x b a :=
    fun a b => rfl
  rw [hdA v w, hdA w u, hdA u v]
  have hw : ∀ a b : E', wedgeBracketForm
        (I' := modelWithCornersSelf 𝕜 E') (I := I) (M := E')
        (fun a b => B a b)
        (A : LieAlgebraValuedOneFormSeat
          (modelWithCornersSelf 𝕜 E') I E')
        (A : LieAlgebraValuedOneFormSeat
          (modelWithCornersSelf 𝕜 E') I E') x a b
      = B (A x a) (A x b) - B (A x b) (A x a) :=
    fun a b => rfl
  rw [hw v w, hw w u, hw u v]
  simp only [map_add, map_sub, map_neg]
  have hjac := hjacobi (A x u) (A x v) (A x w)
  rw [hskew (A x w) (A x v), hskew (A x u) (A x w),
    hskew (A x v) (A x u),
    hskew (A x w) (fderiv 𝕜 A x u v),
    hskew (A x v) (fderiv 𝕜 A x w u),
    hskew (A x u) (fderiv 𝕜 A x v w),
    hskew (fderiv 𝕜 A x u w) (A x v),
    hskew (fderiv 𝕜 A x v u) (A x w),
    hskew (fderiv 𝕜 A x w v) (A x u)]
  simp only [map_neg]
  trans ((B (A x u) (B (A x v) (A x w))
        + B (A x v) (B (A x w) (A x u))
        + B (A x w) (B (A x u) (A x v)))
      + (B (A x u) (B (A x v) (A x w))
        + B (A x v) (B (A x w) (A x u))
        + B (A x w) (B (A x u) (A x v)))
      + (fderiv 𝕜 (fun y => constructedDOne A y v w) x u
        - fderiv 𝕜 (fun y => constructedDOne A y u w) x v
        + fderiv 𝕜 (fun y => constructedDOne A y u v) x w)
      + (fderiv 𝕜 (fun y => constructedDOne A y v w) x u
        - fderiv 𝕜 (fun y => constructedDOne A y u w) x v
        + fderiv 𝕜 (fun y => constructedDOne A y u v) x w))
  · abel
  · rw [hjac, hdd']
    simp

/-- Kill: Bianchi does not imply flatness. A constant form
with nonzero bracket of values satisfies Bianchi — `dF = 0`
and `[A, F]` is twice the Jacobi sum — while its corrected
curvature is nonzero. Bianchi alone never proves
Maurer–Cartan. -/
theorem bianchi_const_form_not_flat (B : E →L[𝕜] E →L[𝕜] E)
    (h2 : (2 : 𝕜) ≠ 0)
    (hskew : ∀ a b : E, B a b = -B b a)
    (hjacobi : ∀ a b c : E,
      B a (B b c) + B b (B c a) + B c (B a b) = 0)
    (C : E' →L[𝕜] E) (x u v w : E')
    (hB : B (C u) (C v) ≠ 0) :
    constructedDTwo 𝕜
        (maurerCartanCurvatureSeat (I := I) (fun a b => B a b)
          (fun _ : E' => C)) x u v w
      + bracketOneTwoFormSeat (I' := modelWithCornersSelf 𝕜 E')
          (I := I) (M := E') (fun a b => B a b)
          ((fun _ : E' => C) : LieAlgebraValuedOneFormSeat
            (modelWithCornersSelf 𝕜 E') I E')
          (maurerCartanCurvatureSeat (I := I) (fun a b => B a b)
            (fun _ : E' => C)) x u v w
      = 0
    ∧ maurerCartanCurvatureSeat (I := I) (fun a b => B a b)
          (fun _ : E' => C) x u v ≠ 0 := by
  have hF : ∀ y : E', ∀ a b : E',
      maurerCartanCurvatureSeat (I := I) (fun a b => B a b)
          (fun _ : E' => C) y a b
        = B (C a) (C b) - B (C b) (C a) := by
    intro y a b
    show constructedDOne (fun _ : E' => C) y a b
        + constructedDOne (fun _ : E' => C) y a b
        + (B (C a) (C b) - B (C b) (C a)) = _
    rw [constructedDOne_const]
    simp
  constructor
  · rw [constructedDTwo_apply]
    have hconst : ∀ a b c : E',
        fderiv 𝕜 (fun y =>
            maurerCartanCurvatureSeat (I := I) (fun a b => B a b)
              (fun _ : E' => C) y b c) x a = 0 := by
      intro a b c
      have hfun : (fun y =>
            maurerCartanCurvatureSeat (I := I) (fun a b => B a b)
              (fun _ : E' => C) y b c)
          = fun _ : E' => B (C b) (C c) - B (C c) (C b) :=
        funext fun y => hF y b c
      rw [hfun]
      simp
    have hb : bracketOneTwoFormSeat (I' := modelWithCornersSelf 𝕜 E')
          (I := I) (M := E') (fun a b => B a b)
          ((fun _ : E' => C) : LieAlgebraValuedOneFormSeat
            (modelWithCornersSelf 𝕜 E') I E')
          (maurerCartanCurvatureSeat (I := I) (fun a b => B a b)
            (fun _ : E' => C)) x u v w
        = B (C u)
            (maurerCartanCurvatureSeat (I := I) (fun a b => B a b)
              (fun _ : E' => C) x v w)
          + B (C v)
            (maurerCartanCurvatureSeat (I := I) (fun a b => B a b)
              (fun _ : E' => C) x w u)
          + B (C w)
            (maurerCartanCurvatureSeat (I := I) (fun a b => B a b)
              (fun _ : E' => C) x u v) :=
      rfl
    rw [hconst u v w, hconst v u w, hconst w u v,
      hb, hF x v w, hF x w u, hF x u v]
    simp only [map_sub, hskew (C w) (C v), hskew (C u) (C w),
      hskew (C v) (C u), map_neg]
    have hjac := hjacobi (C u) (C v) (C w)
    trans ((B (C u) (B (C v) (C w)) + B (C v) (B (C w) (C u))
        + B (C w) (B (C u) (C v)))
      + (B (C u) (B (C v) (C w)) + B (C v) (B (C w) (C u))
        + B (C w) (B (C u) (C v))))
    · abel
    · rw [hjac]
      simp
  · rw [hF x u v, hskew (C v) (C u)]
    have hsum : B (C u) (C v) - -B (C u) (C v)
        = (2 : 𝕜) • B (C u) (C v) := by
      rw [two_smul]; abel
    rw [hsum]
    exact smul_ne_zero h2 hB

/-- Bianchi for the curvature of `θ_R` from an arbitrary gauge
map, under the named hypotheses: the in-tree bracket given by
a continuous bilinear map, and `θ_R` twice differentiable at
`x` with symmetric second derivative. The curvature vanishes
exactly under Maurer–Cartan (ledger 316); Bianchi holds
whether or not it vanishes. -/
theorem bianchi_flatThetaR_curvature (g : E' → G)
    (B : E →L[𝕜] E →L[𝕜] E)
    (hB : ∀ a b : E, lieBracketSeat I G a b = B a b)
    {x : E'}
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
  have hbr : lieBracketSeat I G = fun a b => B a b :=
    funext fun a => funext fun b => hB a b
  rw [hbr]
  exact bianchi_constructed B
    (fun a b => by rw [← hB a b, ← hB b a]; exact lieBracketSeat_skew a b)
    (fun a b c => by
      rw [← hB a (B b c), ← hB b c, ← hB b (B c a), ← hB c a,
        ← hB c (B a b), ← hB a b]
      exact lieBracketSeat_jacobi a b c)
    hθ hθ' hsymm u v w

end ThetLogos
