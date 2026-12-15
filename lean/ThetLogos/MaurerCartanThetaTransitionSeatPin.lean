import ThetLogos.MaurerCartanThetaChartDSeatPin

/-!
# Ledger 317 — Maurer–Cartan for θ_R from g / chart transition seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

Ledger 316 seated chart `d` through a chart map and priced the
Maurer–Cartan relation for `θ_R = -(dg)g⁻¹` with its factor of
two, killing chart-independence: a constant chart annihilates
every chart derivative. This brick proves the transition law
that kill left owed, at the grade currently constructible.
Pullback along a composite chart is pullback along the
transition after pullback along the chart, under
MDifferentiability named on its face, so chart `d` under a chart
change is constructed `d` of the transition pullback — a law,
not independence. For a linear transition `L` the law is exact
and pointwise: chart `d` after `L` is chart `d` before `L`
evaluated on the pushed-forward tangent vectors, the wedge of a
linearly pulled-back form is the wedge on pushed-forward
vectors, and constructed `d` of a linearly pulled-back form is
constructed `d` on pushed-forward vectors. Hence the
Maurer–Cartan relation transfers exactly under linear chart
transition: it holds for the pullback at `x` iff it holds for
the original at `L x`. Applied to a gauge map, `θ_R` of `g ∘ L`
is the linear pullback of `θ_R` of `g` (chain rule, named
MDifferentiability), so Maurer–Cartan for `θ_R` from `g`
transfers to `g ∘ L` wherever it holds for `g`; constant
precomposition and vanishing `θ_R` satisfy it outright. Kills:
a zero linear transition creates Maurer–Cartan out of nothing —
the pullback is the zero form and satisfies the relation for
every `θ`, so transition does not reflect the relation — and a
constant transition collapses chart `d` to zero for every form,
so the transition law is not chart-independence. FRONTIER:
proving the relation for `θ_R` from an arbitrary gauge map `g`
(second derivatives on the Lie group), nonlinear chart
transition with its second-derivative correction term (hence
unconditional Bianchi on a manifold base), smoothness of
`θ_R`, interacting inhabitant, continuum limit. NOT continuum
QFT/Yang–Mills/Clay.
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

/-- Pullback of a flat Lie-algebra-valued one-form along a linear
chart transition `L`: evaluate at `L y`, precompose with `L`. -/
noncomputable def linearPullbackOneForm (L : E' →L[𝕜] E')
    (A : FlatOneFormSeat 𝕜 E' E) : FlatOneFormSeat 𝕜 E' E :=
  fun y => (A (L y)).comp L

theorem linearPullbackOneForm_apply (L : E' →L[𝕜] E')
    (A : FlatOneFormSeat 𝕜 E' E) (y v : E') :
    linearPullbackOneForm L A y v = A (L y) (L v) :=
  rfl

theorem linearPullbackOneForm_zero (L : E' →L[𝕜] E') :
    linearPullbackOneForm L (0 : FlatOneFormSeat 𝕜 E' E) = 0 := by
  funext y
  ext v
  rfl

theorem linearPullbackOneForm_add (L : E' →L[𝕜] E')
    (A B : FlatOneFormSeat 𝕜 E' E) :
    linearPullbackOneForm L (A + B)
      = linearPullbackOneForm L A + linearPullbackOneForm L B := by
  funext y
  ext v
  show (A (L y) + B (L y)) (L v) = A (L y) (L v) + B (L y) (L v)
  exact ContinuousLinearMap.add_apply _ _ _

theorem linearPullbackOneForm_const (L : E' →L[𝕜] E')
    (C : E' →L[𝕜] E) :
    linearPullbackOneForm L (fun _ : E' => C)
      = fun _ : E' => C.comp L :=
  rfl

/-- The wedge of a linearly pulled-back form is the wedge on
pushed-forward tangent vectors: no correction term for a linear
transition. -/
theorem wedgeBracketForm_linearPullback (br : E → E → E)
    (L : E' →L[𝕜] E') (θ : FlatOneFormSeat 𝕜 E' E)
    (x v w : E') :
    wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I)
        (M := E') br
        (linearPullbackOneForm L θ :
          LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E')
        (linearPullbackOneForm L θ :
          LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E')
        x v w
      = wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I)
          (M := E') br
          (θ : LieAlgebraValuedOneFormSeat
            (modelWithCornersSelf 𝕜 E') I E')
          (θ : LieAlgebraValuedOneFormSeat
            (modelWithCornersSelf 𝕜 E') I E')
          (L x) (L v) (L w) :=
  rfl

/-- Constructed `d` of a linearly pulled-back form is constructed
`d` on pushed-forward tangent vectors, under differentiability
of the original form at `L x` named on its face. -/
theorem constructedDOne_linearPullback (L : E' →L[𝕜] E')
    {θ : FlatOneFormSeat 𝕜 E' E} {x : E'}
    (hθ : DifferentiableAt 𝕜 θ (L x)) (v w : E') :
    constructedDOne (linearPullbackOneForm L θ) x v w
      = constructedDOne θ (L x) (L v) (L w) := by
  have hfun : linearPullbackOneForm L θ
      = ((ContinuousLinearMap.compL 𝕜 E' E' E).flip L) ∘ θ ∘ L := by
    funext y
    rfl
  have hderiv : HasFDerivAt (linearPullbackOneForm L θ)
      (((ContinuousLinearMap.compL 𝕜 E' E' E).flip L).comp
        ((fderiv 𝕜 θ (L x)).comp L)) x := by
    rw [hfun]
    exact ((ContinuousLinearMap.hasFDerivAt _).comp x
      (hθ.hasFDerivAt.comp x L.hasFDerivAt))
  have hf : fderiv 𝕜 (linearPullbackOneForm L θ) x
      = ((ContinuousLinearMap.compL 𝕜 E' E' E).flip L).comp
          ((fderiv 𝕜 θ (L x)).comp L) :=
    hderiv.fderiv
  show fderiv 𝕜 (linearPullbackOneForm L θ) x v w
      - fderiv 𝕜 (linearPullbackOneForm L θ) x w v
    = fderiv 𝕜 θ (L x) (L v) (L w)
      - fderiv 𝕜 θ (L x) (L w) (L v)
  rw [hf]
  rfl

/-- Maurer–Cartan transfers exactly under linear chart
transition: for the pullback at `x` iff for the original at
`L x`, under differentiability named on its face. -/
theorem maurerCartanThetaAt_linearPullback_iff (br : E → E → E)
    (L : E' →L[𝕜] E') {θ : FlatOneFormSeat 𝕜 E' E} {x : E'}
    (hθ : DifferentiableAt 𝕜 θ (L x)) (v w : E') :
    MaurerCartanThetaAt (I := I) br (linearPullbackOneForm L θ) x v w
      ↔ MaurerCartanThetaAt (I := I) br θ (L x) (L v) (L w) := by
  show constructedDOne (linearPullbackOneForm L θ) x v w
        + constructedDOne (linearPullbackOneForm L θ) x v w
      = -wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I)
          (M := E') br
          (linearPullbackOneForm L θ :
            LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E')
          (linearPullbackOneForm L θ :
            LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E')
          x v w
    ↔ constructedDOne θ (L x) (L v) (L w)
        + constructedDOne θ (L x) (L v) (L w)
      = -wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I)
          (M := E') br
          (θ : LieAlgebraValuedOneFormSeat
            (modelWithCornersSelf 𝕜 E') I E')
          (θ : LieAlgebraValuedOneFormSeat
            (modelWithCornersSelf 𝕜 E') I E')
          (L x) (L v) (L w)
  rw [constructedDOne_linearPullback L hθ v w,
    wedgeBracketForm_linearPullback br L θ x v w]

/-- `θ_R` of a gauge map precomposed with a linear transition is
the linear pullback of `θ_R`: the chain rule, with
MDifferentiability of `g` at every pushed-forward point named
on its face. -/
theorem flatThetaR_comp_linear (L : E' →L[𝕜] E') (g : E' → G)
    (hg : ∀ y : E', MDifferentiableAt (modelWithCornersSelf 𝕜 E') I g
      (L y)) :
    flatThetaR (I := I) (g ∘ L)
      = linearPullbackOneForm L (flatThetaR (I := I) g) := by
  funext y
  ext v
  have hcomp : mfderiv (modelWithCornersSelf 𝕜 E') I (g ∘ L) y
      = (mfderiv (modelWithCornersSelf 𝕜 E') I g (L y)).comp L := by
    have h := mfderiv_comp y (hg y)
      ((L.contMDiffAt (n := 1)).mdifferentiableAt one_ne_zero)
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
    exact h
  show lieAlgebraTheta (modelWithCornersSelf 𝕜 E') I (g ∘ L) y v
      = flatThetaR (I := I) g (L y) (L v)
  show (mfderiv I I (rightTranslate ((g ∘ L) y)⁻¹) ((g ∘ L) y)
        (mfderivTheta (modelWithCornersSelf 𝕜 E') I (g ∘ L) y v) : E)
      = (mfderiv I I (rightTranslate (g (L y))⁻¹) (g (L y))
          (mfderivTheta (modelWithCornersSelf 𝕜 E') I g (L y) (L v)) : E)
  show (mfderiv I I (rightTranslate (g (L y))⁻¹) (g (L y))
        (-(mfderiv (modelWithCornersSelf 𝕜 E') I (g ∘ L) y) v) : E)
      = (mfderiv I I (rightTranslate (g (L y))⁻¹) (g (L y))
          (-(mfderiv (modelWithCornersSelf 𝕜 E') I g (L y)) (L v)) : E)
  rw [hcomp]
  rfl

/-- Maurer–Cartan for `θ_R` from `g` transfers to `g ∘ L`:
wherever the relation holds for `g` at `L x`, it holds for the
precomposed gauge map at `x`, under the differentiability
hypotheses named on its face. -/
theorem maurerCartanThetaAt_flatThetaR_comp_linear
    (L : E' →L[𝕜] E') (g : E' → G)
    (hg : ∀ y : E', MDifferentiableAt (modelWithCornersSelf 𝕜 E') I g
      (L y))
    {x : E'}
    (hθ : DifferentiableAt 𝕜 (flatThetaR (I := I) g) (L x))
    (h : ∀ v w : E', MaurerCartanThetaAt (I := I) (lieBracketSeat I G)
      (flatThetaR (I := I) g) (L x) v w)
    (v w : E') :
    MaurerCartanThetaAt (I := I) (lieBracketSeat I G)
      (flatThetaR (I := I) (g ∘ L)) x v w := by
  rw [flatThetaR_comp_linear L g hg]
  exact (maurerCartanThetaAt_linearPullback_iff _ L hθ v w).mpr
    (h (L v) (L w))

/-- Vanishing `θ_R` satisfies Maurer–Cartan outright. -/
theorem maurerCartanThetaAt_of_flatThetaR_eq_zero (g : E' → G)
    (hg : flatThetaR (I := I) g = 0) (x v w : E') :
    MaurerCartanThetaAt (I := I) (lieBracketSeat I G)
      (flatThetaR (I := I) g) x v w := by
  rw [hg]
  show constructedDOne (0 : FlatOneFormSeat 𝕜 E' E) x v w
      + constructedDOne (0 : FlatOneFormSeat 𝕜 E' E) x v w = _
  have hd : constructedDOne (0 : FlatOneFormSeat 𝕜 E' E) x v w = 0 :=
    constructedDOne_const 0 x v w
  rw [hd, add_zero]
  have hw : wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I)
        (M := E') (lieBracketSeat I G)
        ((0 : FlatOneFormSeat 𝕜 E' E) :
          LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E')
        ((0 : FlatOneFormSeat 𝕜 E' E) :
          LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E')
        x v w = 0 :=
    wedgeBracketForm_zero_left _ (fun b => lieBracketSeat_zero_left (I := I) b)
      _ x v w
  rw [hw, neg_zero]

/-- Constant precomposition of a gauge map satisfies
Maurer–Cartan outright: the composite gauge map is constant. -/
theorem maurerCartanThetaAt_flatThetaR_comp_const (g : E' → G)
    (c : E') (x v w : E') :
    MaurerCartanThetaAt (I := I) (lieBracketSeat I G)
      (flatThetaR (I := I) (g ∘ fun _ : E' => c)) x v w := by
  have h : g ∘ (fun _ : E' => c) = fun _ : E' => g c := rfl
  rw [h]
  exact maurerCartanThetaAt_const_gauge (g c) x v w

/-- Pullback along a composite chart is pullback along the
transition after pullback along the chart, under
MDifferentiability named on its face: the chart transition law
ledger 316's kill left owed. -/
theorem pullbackOneFormSeat_comp_transition (φ : E' → M)
    (τ : E' → E') (A : LieAlgebraValuedOneFormSeat I' I M)
    (hφ : ∀ y : E', MDifferentiableAt (modelWithCornersSelf 𝕜 E') I' φ
      (τ y))
    (hτ : ∀ y : E', MDifferentiableAt (modelWithCornersSelf 𝕜 E')
      (modelWithCornersSelf 𝕜 E') τ y) :
    pullbackOneFormSeat (φ ∘ τ) A
      = pullbackOneFormSeat (I' := modelWithCornersSelf 𝕜 E') (I := I)
            (M := E') τ
          (pullbackOneFormSeat φ A :
            LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E') := by
  funext y
  ext v
  have hcomp : mfderiv (modelWithCornersSelf 𝕜 E') I' (φ ∘ τ) y
      = (mfderiv (modelWithCornersSelf 𝕜 E') I' φ (τ y)).comp
          (mfderiv (modelWithCornersSelf 𝕜 E')
            (modelWithCornersSelf 𝕜 E') τ y) :=
    mfderiv_comp y (hφ y) (hτ y)
  show A ((φ ∘ τ) y)
        (mfderiv (modelWithCornersSelf 𝕜 E') I' (φ ∘ τ) y v)
      = pullbackOneFormSeat φ A (τ y)
          (mfderiv (modelWithCornersSelf 𝕜 E')
            (modelWithCornersSelf 𝕜 E') τ y v)
  show A (φ (τ y))
        (mfderiv (modelWithCornersSelf 𝕜 E') I' (φ ∘ τ) y v)
      = A (φ (τ y))
          (mfderiv (modelWithCornersSelf 𝕜 E') I' φ (τ y)
            (mfderiv (modelWithCornersSelf 𝕜 E')
              (modelWithCornersSelf 𝕜 E') τ y v))
  rw [hcomp]
  rfl

/-- Chart `d` under a chart change is constructed `d` of the
transition pullback: the transition law, not independence. -/
theorem chartDOne_comp_transition (φ : E' → M) (τ : E' → E')
    (A : LieAlgebraValuedOneFormSeat I' I M)
    (hφ : ∀ y : E', MDifferentiableAt (modelWithCornersSelf 𝕜 E') I' φ
      (τ y))
    (hτ : ∀ y : E', MDifferentiableAt (modelWithCornersSelf 𝕜 E')
      (modelWithCornersSelf 𝕜 E') τ y)
    (x v w : E') :
    chartDOne (φ ∘ τ) A x v w
      = constructedDOne
          (pullbackOneFormSeat (I' := modelWithCornersSelf 𝕜 E') (I := I)
              (M := E') τ
            (pullbackOneFormSeat φ A :
              LieAlgebraValuedOneFormSeat
                (modelWithCornersSelf 𝕜 E') I E')) x v w := by
  show constructedDOne (pullbackOneFormSeat (φ ∘ τ) A) x v w = _
  rw [pullbackOneFormSeat_comp_transition φ τ A hφ hτ]

/-- For a linear transition the chart law is exact and pointwise:
chart `d` after `L` is chart `d` before `L` on pushed-forward
tangent vectors, under the hypotheses named on its face. -/
theorem chartDOne_linear_transition (φ : E' → M)
    (L : E' →L[𝕜] E') (A : LieAlgebraValuedOneFormSeat I' I M)
    (hφ : ∀ y : E', MDifferentiableAt (modelWithCornersSelf 𝕜 E') I' φ
      (L y))
    {x : E'}
    (hA : DifferentiableAt 𝕜 (pullbackOneFormSeat φ A) (L x))
    (v w : E') :
    chartDOne (φ ∘ L) A x v w
      = chartDOne φ A (L x) (L v) (L w) := by
  have hpull : pullbackOneFormSeat (φ ∘ L) A
      = linearPullbackOneForm L (pullbackOneFormSeat φ A) := by
    funext y
    ext u
    have hcomp : mfderiv (modelWithCornersSelf 𝕜 E') I' (φ ∘ L) y
        = (mfderiv (modelWithCornersSelf 𝕜 E') I' φ (L y)).comp L := by
      have h := mfderiv_comp y (hφ y)
        ((L.contMDiffAt (n := 1)).mdifferentiableAt one_ne_zero)
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
      exact h
    show A ((φ ∘ L) y)
          (mfderiv (modelWithCornersSelf 𝕜 E') I' (φ ∘ L) y u)
        = pullbackOneFormSeat φ A (L y) (L u)
    show A (φ (L y))
          (mfderiv (modelWithCornersSelf 𝕜 E') I' (φ ∘ L) y u)
        = A (φ (L y))
            (mfderiv (modelWithCornersSelf 𝕜 E') I' φ (L y) (L u))
    rw [hcomp]
    rfl
  show constructedDOne (pullbackOneFormSeat (φ ∘ L) A) x v w
      = constructedDOne (pullbackOneFormSeat φ A) (L x) (L v) (L w)
  rw [hpull]
  exact constructedDOne_linearPullback L hA v w

/-- Kill: a zero linear transition creates Maurer–Cartan out of
nothing — the pullback is the zero form and satisfies the
relation for every `θ`, so transition does not reflect the
relation. -/
theorem maurerCartanThetaAt_linearPullback_zero_not_reflect
    (θ : FlatOneFormSeat 𝕜 E' E) (x v w : E') :
    linearPullbackOneForm (0 : E' →L[𝕜] E') θ = 0
      ∧ MaurerCartanThetaAt (I := I) (lieBracketSeat I G)
          (linearPullbackOneForm (0 : E' →L[𝕜] E') θ) x v w := by
  have hzero : linearPullbackOneForm (0 : E' →L[𝕜] E') θ = 0 := by
    funext y
    ext u
    show θ ((0 : E' →L[𝕜] E') y) ((0 : E' →L[𝕜] E') u) = 0
    simp
  refine ⟨hzero, ?_⟩
  rw [hzero]
  show constructedDOne (0 : FlatOneFormSeat 𝕜 E' E) x v w
      + constructedDOne (0 : FlatOneFormSeat 𝕜 E' E) x v w = _
  have hd : constructedDOne (0 : FlatOneFormSeat 𝕜 E' E) x v w = 0 :=
    constructedDOne_const 0 x v w
  rw [hd, add_zero]
  have hw : wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I)
        (M := E') (lieBracketSeat I G)
        ((0 : FlatOneFormSeat 𝕜 E' E) :
          LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E')
        ((0 : FlatOneFormSeat 𝕜 E' E) :
          LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E')
        x v w = 0 :=
    wedgeBracketForm_zero_left _ (fun b => lieBracketSeat_zero_left (I := I) b)
      _ x v w
  rw [hw, neg_zero]

/-- Kill: a constant transition collapses chart `d` to zero for
every form — the transition law is not chart-independence. -/
theorem chartDOne_const_transition_not_independent (φ : E' → M)
    (c : E') (A : LieAlgebraValuedOneFormSeat I' I M)
    (x v w : E') :
    chartDOne (φ ∘ fun _ : E' => c) A x v w = 0 := by
  have h : φ ∘ (fun _ : E' => c) = fun _ : E' => φ c := rfl
  rw [h]
  exact chartDOne_not_chart_independent (φ c) A x v w

end ThetLogos
