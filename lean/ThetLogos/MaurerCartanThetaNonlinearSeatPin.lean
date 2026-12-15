import ThetLogos.MaurerCartanThetaTransitionSeatPin

/-!
# Ledger 318 — Maurer–Cartan for θ_R from arbitrary g / nonlinear transition seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

Ledger 317 proved the chart transition law and exact
Maurer–Cartan transfer under a *linear* transition, where no
correction term appears. This brick seats the nonlinear
transition. The pullback of a flat form along a nonlinear map
`τ` is `θ(τ y) ∘ Dτ(y)`, and its constructed exterior derivative
is priced exactly: `d(τ*θ)` at `x` on `v, w` is `dθ` at `τ x`
on the pushed-forward vectors `Dτ v, Dτ w`, plus an explicit
second-derivative correction
`θ(τ x) (D²τ x v w − D²τ x w v)`, under the differentiability
hypotheses named on its face. The correction is the whole
nonlinearity: it vanishes under symmetry of the second
derivative of `τ` (in particular at a `C²` point), and then
the transition is exact pointwise just as in the linear case —
chart `d` after a nonlinear chart change is chart `d` before it
on pushed-forward tangent vectors, and Maurer–Cartan for the
pullback at `x` holds iff it holds for the original at `τ x`.
Applied to an arbitrary gauge map `g`, `θ_R` of `g ∘ τ` is
exactly the nonlinear pullback of `θ_R` of `g` (chain rule,
named MDifferentiability), so wherever Maurer–Cartan holds for
`θ_R` from `g` it holds for `θ_R` from `g ∘ τ` under a `C²`
transition; without the correction vanishing, the relation for
the pullback is priced with the correction doubled, on its
face. Kills: a constant nonlinear transition creates
Maurer–Cartan out of nothing — the pullback is the zero form
for every `θ`, so nonlinear transition does not reflect the
relation — and where the doubled correction is nonzero,
Maurer–Cartan for the original does not transfer to the
pullback: the correction term is a real obstruction, not
bookkeeping. FRONTIER: proving the relation for `θ_R` from an
arbitrary gauge map `g` outright (second derivatives on the Lie
group), unconditional Bianchi on a manifold base, smoothness of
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

/-- Pullback of a flat Lie-algebra-valued one-form along a
nonlinear transition `τ`: evaluate at `τ y`, precompose with
the derivative `Dτ(y)`. -/
noncomputable def nonlinearPullbackOneForm (τ : E' → E')
    (θ : FlatOneFormSeat 𝕜 E' E) : FlatOneFormSeat 𝕜 E' E :=
  fun y => (θ (τ y)).comp (fderiv 𝕜 τ y)

theorem nonlinearPullbackOneForm_apply (τ : E' → E')
    (θ : FlatOneFormSeat 𝕜 E' E) (y v : E') :
    nonlinearPullbackOneForm τ θ y v = θ (τ y) (fderiv 𝕜 τ y v) :=
  rfl

theorem nonlinearPullbackOneForm_zero (τ : E' → E') :
    nonlinearPullbackOneForm τ (0 : FlatOneFormSeat 𝕜 E' E) = 0 := by
  funext y
  ext v
  rfl

theorem nonlinearPullbackOneForm_const (τ : E' → E')
    (C : E' →L[𝕜] E) :
    nonlinearPullbackOneForm τ (fun _ : E' => C)
      = fun y : E' => C.comp (fderiv 𝕜 τ y) :=
  rfl

/-- Nonlinear pullback along the identity transition is the form
itself. -/
theorem nonlinearPullbackOneForm_id (θ : FlatOneFormSeat 𝕜 E' E) :
    nonlinearPullbackOneForm id θ = θ := by
  funext y
  ext v
  show θ y (fderiv 𝕜 id y v) = θ y v
  rw [fderiv_id]
  rfl

/-- The wedge of a nonlinearly pulled-back form is the wedge on
pushed-forward tangent vectors, unconditionally: the wedge sees
only values, so no correction term enters here. -/
theorem wedgeBracketForm_nonlinearPullback (br : E → E → E)
    (τ : E' → E') (θ : FlatOneFormSeat 𝕜 E' E) (x v w : E') :
    wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I)
        (M := E') br
        (nonlinearPullbackOneForm τ θ :
          LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E')
        (nonlinearPullbackOneForm τ θ :
          LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E')
        x v w
      = wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I)
          (M := E') br
          (θ : LieAlgebraValuedOneFormSeat
            (modelWithCornersSelf 𝕜 E') I E')
          (θ : LieAlgebraValuedOneFormSeat
            (modelWithCornersSelf 𝕜 E') I E')
          (τ x) (fderiv 𝕜 τ x v) (fderiv 𝕜 τ x w) :=
  rfl

/-- The nonlinear transition correction: the form at `τ x`
applied to the antisymmetrized second derivative of `τ`. This
is the whole price of nonlinearity in constructed `d` of a
pullback. -/
noncomputable def nonlinearTransitionCorrection (τ : E' → E')
    (θ : FlatOneFormSeat 𝕜 E' E) (x v w : E') : E :=
  θ (τ x) (fderiv 𝕜 (fderiv 𝕜 τ) x v w
    - fderiv 𝕜 (fderiv 𝕜 τ) x w v)

/-- The correction vanishes under symmetry of the second
derivative of `τ` at `x`. -/
theorem nonlinearTransitionCorrection_eq_zero_of_isSymm
    (τ : E' → E') (θ : FlatOneFormSeat 𝕜 E' E) {x : E'}
    (hsymm : IsSymmSndFDerivAt 𝕜 τ x) (v w : E') :
    nonlinearTransitionCorrection τ θ x v w = 0 := by
  show θ (τ x) (fderiv 𝕜 (fderiv 𝕜 τ) x v w
      - fderiv 𝕜 (fderiv 𝕜 τ) x w v) = 0
  rw [hsymm.eq v w, sub_self, map_zero]

/-- The correction vanishes at a `C²` point of `τ`. -/
theorem nonlinearTransitionCorrection_eq_zero_of_contDiffAt
    (τ : E' → E') (θ : FlatOneFormSeat 𝕜 E' E) {x : E'} {n : ℕ∞ω}
    (hτ : ContDiffAt 𝕜 n τ x) (hn : minSmoothness 𝕜 2 ≤ n)
    (v w : E') :
    nonlinearTransitionCorrection τ θ x v w = 0 :=
  nonlinearTransitionCorrection_eq_zero_of_isSymm τ θ
    (hτ.isSymmSndFDerivAt hn) v w

/-- Constructed `d` of a nonlinear pullback, priced exactly:
constructed `d` on pushed-forward tangent vectors plus the
second-derivative correction, under the differentiability
hypotheses named on its face. -/
theorem constructedDOne_nonlinearPullback (τ : E' → E')
    {θ : FlatOneFormSeat 𝕜 E' E} {x : E'}
    (hθ : DifferentiableAt 𝕜 θ (τ x))
    (hτ : DifferentiableAt 𝕜 τ x)
    (hτ' : DifferentiableAt 𝕜 (fderiv 𝕜 τ) x) (v w : E') :
    constructedDOne (nonlinearPullbackOneForm τ θ) x v w
      = constructedDOne θ (τ x) (fderiv 𝕜 τ x v) (fderiv 𝕜 τ x w)
        + nonlinearTransitionCorrection τ θ x v w := by
  have hc : HasFDerivAt (fun y => θ (τ y))
      ((fderiv 𝕜 θ (τ x)).comp (fderiv 𝕜 τ x)) x :=
    hθ.hasFDerivAt.comp x hτ.hasFDerivAt
  have hd : HasFDerivAt (fderiv 𝕜 τ) (fderiv 𝕜 (fderiv 𝕜 τ) x) x :=
    hτ'.hasFDerivAt
  have hcomp := hc.clm_comp hd
  have hf : fderiv 𝕜 (nonlinearPullbackOneForm τ θ) x
      = (ContinuousLinearMap.compL 𝕜 E' E' E) (θ (τ x))
          ∘L fderiv 𝕜 (fderiv 𝕜 τ) x
        + (ContinuousLinearMap.compL 𝕜 E' E' E).flip (fderiv 𝕜 τ x)
          ∘L ((fderiv 𝕜 θ (τ x)).comp (fderiv 𝕜 τ x)) :=
    hcomp.fderiv
  show fderiv 𝕜 (nonlinearPullbackOneForm τ θ) x v w
        - fderiv 𝕜 (nonlinearPullbackOneForm τ θ) x w v
      = (fderiv 𝕜 θ (τ x) (fderiv 𝕜 τ x v) (fderiv 𝕜 τ x w)
          - fderiv 𝕜 θ (τ x) (fderiv 𝕜 τ x w) (fderiv 𝕜 τ x v))
        + θ (τ x) (fderiv 𝕜 (fderiv 𝕜 τ) x v w
            - fderiv 𝕜 (fderiv 𝕜 τ) x w v)
  rw [hf]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  rw [map_sub]
  abel

/-- Under symmetry of the second derivative, constructed `d` of
a nonlinear pullback is exact pointwise, as in the linear case:
no correction term. -/
theorem constructedDOne_nonlinearPullback_of_isSymm (τ : E' → E')
    {θ : FlatOneFormSeat 𝕜 E' E} {x : E'}
    (hθ : DifferentiableAt 𝕜 θ (τ x))
    (hτ : DifferentiableAt 𝕜 τ x)
    (hτ' : DifferentiableAt 𝕜 (fderiv 𝕜 τ) x)
    (hsymm : IsSymmSndFDerivAt 𝕜 τ x) (v w : E') :
    constructedDOne (nonlinearPullbackOneForm τ θ) x v w
      = constructedDOne θ (τ x) (fderiv 𝕜 τ x v)
          (fderiv 𝕜 τ x w) := by
  rw [constructedDOne_nonlinearPullback τ hθ hτ hτ' v w,
    nonlinearTransitionCorrection_eq_zero_of_isSymm τ θ hsymm v w,
    add_zero]

/-- Maurer–Cartan for a nonlinear pullback, priced with the
correction: the relation for the pullback at `x` is the
relation for the original at `τ x` on pushed-forward vectors,
offset by the doubled correction. -/
theorem maurerCartanThetaAt_nonlinearPullback_iff_correction
    (br : E → E → E) (τ : E' → E')
    {θ : FlatOneFormSeat 𝕜 E' E} {x : E'}
    (hθ : DifferentiableAt 𝕜 θ (τ x))
    (hτ : DifferentiableAt 𝕜 τ x)
    (hτ' : DifferentiableAt 𝕜 (fderiv 𝕜 τ) x) (v w : E') :
    MaurerCartanThetaAt (I := I) br (nonlinearPullbackOneForm τ θ)
        x v w
      ↔ (constructedDOne θ (τ x) (fderiv 𝕜 τ x v)
              (fderiv 𝕜 τ x w)
            + constructedDOne θ (τ x) (fderiv 𝕜 τ x v)
              (fderiv 𝕜 τ x w))
          + (nonlinearTransitionCorrection τ θ x v w
            + nonlinearTransitionCorrection τ θ x v w)
        = -wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I)
            (M := E') br
            (θ : LieAlgebraValuedOneFormSeat
              (modelWithCornersSelf 𝕜 E') I E')
            (θ : LieAlgebraValuedOneFormSeat
              (modelWithCornersSelf 𝕜 E') I E')
            (τ x) (fderiv 𝕜 τ x v) (fderiv 𝕜 τ x w) := by
  show constructedDOne (nonlinearPullbackOneForm τ θ) x v w
        + constructedDOne (nonlinearPullbackOneForm τ θ) x v w
      = -wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I)
          (M := E') br
          (nonlinearPullbackOneForm τ θ :
            LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E')
          (nonlinearPullbackOneForm τ θ :
            LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E')
          x v w ↔ _
  rw [constructedDOne_nonlinearPullback τ hθ hτ hτ' v w,
    wedgeBracketForm_nonlinearPullback br τ θ x v w]
  constructor <;> intro h <;> rw [← h] <;> abel

/-- Maurer–Cartan transfers exactly under a nonlinear transition
with symmetric second derivative: for the pullback at `x` iff
for the original at `τ x` on pushed-forward vectors. -/
theorem maurerCartanThetaAt_nonlinearPullback_iff_of_isSymm
    (br : E → E → E) (τ : E' → E')
    {θ : FlatOneFormSeat 𝕜 E' E} {x : E'}
    (hθ : DifferentiableAt 𝕜 θ (τ x))
    (hτ : DifferentiableAt 𝕜 τ x)
    (hτ' : DifferentiableAt 𝕜 (fderiv 𝕜 τ) x)
    (hsymm : IsSymmSndFDerivAt 𝕜 τ x) (v w : E') :
    MaurerCartanThetaAt (I := I) br (nonlinearPullbackOneForm τ θ)
        x v w
      ↔ MaurerCartanThetaAt (I := I) br θ (τ x)
          (fderiv 𝕜 τ x v) (fderiv 𝕜 τ x w) := by
  show constructedDOne (nonlinearPullbackOneForm τ θ) x v w
        + constructedDOne (nonlinearPullbackOneForm τ θ) x v w
      = -wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I)
          (M := E') br
          (nonlinearPullbackOneForm τ θ :
            LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E')
          (nonlinearPullbackOneForm τ θ :
            LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E')
          x v w
    ↔ constructedDOne θ (τ x) (fderiv 𝕜 τ x v) (fderiv 𝕜 τ x w)
        + constructedDOne θ (τ x) (fderiv 𝕜 τ x v)
          (fderiv 𝕜 τ x w)
      = -wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I)
          (M := E') br
          (θ : LieAlgebraValuedOneFormSeat
            (modelWithCornersSelf 𝕜 E') I E')
          (θ : LieAlgebraValuedOneFormSeat
            (modelWithCornersSelf 𝕜 E') I E')
          (τ x) (fderiv 𝕜 τ x v) (fderiv 𝕜 τ x w)
  rw [constructedDOne_nonlinearPullback_of_isSymm τ hθ hτ hτ' hsymm v w,
    wedgeBracketForm_nonlinearPullback br τ θ x v w]

/-- On the flat base, ledger 316's chart pullback along `τ` is
the nonlinear pullback: MFDeriv on the model space is `fderiv`. -/
theorem pullbackOneFormSeat_eq_nonlinearPullback (τ : E' → E')
    (θ : FlatOneFormSeat 𝕜 E' E) :
    pullbackOneFormSeat (I' := modelWithCornersSelf 𝕜 E') (I := I)
        (M := E') τ
        (θ : LieAlgebraValuedOneFormSeat
          (modelWithCornersSelf 𝕜 E') I E')
      = nonlinearPullbackOneForm τ θ := by
  funext y
  ext v
  show θ (τ y) (mfderiv (modelWithCornersSelf 𝕜 E')
      (modelWithCornersSelf 𝕜 E') τ y v) = θ (τ y) (fderiv 𝕜 τ y v)
  rw [mfderiv_eq_fderiv]
  rfl

/-- Chart `d` after a nonlinear chart change is exact pointwise
under symmetry of the second derivative of the transition:
chart `d` before the change, on pushed-forward tangent vectors.
The transition law of ledger 317 with its correction discharged
by `C²` symmetry, not independence. -/
theorem chartDOne_nonlinear_transition_of_isSymm (φ : E' → M)
    (τ : E' → E') (A : LieAlgebraValuedOneFormSeat I' I M)
    (hφ : ∀ y : E', MDifferentiableAt (modelWithCornersSelf 𝕜 E') I' φ
      (τ y))
    (hτ : ∀ y : E', MDifferentiableAt (modelWithCornersSelf 𝕜 E')
      (modelWithCornersSelf 𝕜 E') τ y)
    {x : E'}
    (hA : DifferentiableAt 𝕜 (pullbackOneFormSeat φ A) (τ x))
    (hτx : DifferentiableAt 𝕜 τ x)
    (hτ' : DifferentiableAt 𝕜 (fderiv 𝕜 τ) x)
    (hsymm : IsSymmSndFDerivAt 𝕜 τ x) (v w : E') :
    chartDOne (φ ∘ τ) A x v w
      = chartDOne φ A (τ x) (fderiv 𝕜 τ x v) (fderiv 𝕜 τ x w) := by
  show constructedDOne (pullbackOneFormSeat (φ ∘ τ) A) x v w
      = constructedDOne (pullbackOneFormSeat φ A) (τ x)
          (fderiv 𝕜 τ x v) (fderiv 𝕜 τ x w)
  rw [pullbackOneFormSeat_comp_transition φ τ A hφ hτ,
    pullbackOneFormSeat_eq_nonlinearPullback]
  exact constructedDOne_nonlinearPullback_of_isSymm τ hA hτx hτ'
    hsymm v w

/-- `θ_R` of an arbitrary gauge map precomposed with a nonlinear
transition is the nonlinear pullback of `θ_R`: the chain rule,
with MDifferentiability of `g` and differentiability of `τ`
named on its face. -/
theorem flatThetaR_comp_nonlinear (τ : E' → E') (g : E' → G)
    (hg : ∀ y : E', MDifferentiableAt (modelWithCornersSelf 𝕜 E') I g
      (τ y))
    (hτ : ∀ y : E', DifferentiableAt 𝕜 τ y) :
    flatThetaR (I := I) (g ∘ τ)
      = nonlinearPullbackOneForm τ (flatThetaR (I := I) g) := by
  funext y
  ext v
  have hτm : MDifferentiableAt (modelWithCornersSelf 𝕜 E')
      (modelWithCornersSelf 𝕜 E') τ y :=
    (hτ y).mdifferentiableAt
  have hcomp : mfderiv (modelWithCornersSelf 𝕜 E') I (g ∘ τ) y
      = (mfderiv (modelWithCornersSelf 𝕜 E') I g (τ y)).comp
          (fderiv 𝕜 τ y) := by
    have h := mfderiv_comp y (hg y) hτm
    rw [mfderiv_eq_fderiv] at h
    exact h
  show lieAlgebraTheta (modelWithCornersSelf 𝕜 E') I (g ∘ τ) y v
      = flatThetaR (I := I) g (τ y) (fderiv 𝕜 τ y v)
  show (mfderiv I I (rightTranslate ((g ∘ τ) y)⁻¹) ((g ∘ τ) y)
        (mfderivTheta (modelWithCornersSelf 𝕜 E') I (g ∘ τ) y v) : E)
      = (mfderiv I I (rightTranslate (g (τ y))⁻¹) (g (τ y))
          (mfderivTheta (modelWithCornersSelf 𝕜 E') I g (τ y)
            (fderiv 𝕜 τ y v)) : E)
  show (mfderiv I I (rightTranslate (g (τ y))⁻¹) (g (τ y))
        (-(mfderiv (modelWithCornersSelf 𝕜 E') I (g ∘ τ) y) v) : E)
      = (mfderiv I I (rightTranslate (g (τ y))⁻¹) (g (τ y))
          (-(mfderiv (modelWithCornersSelf 𝕜 E') I g (τ y))
            (fderiv 𝕜 τ y v)) : E)
  rw [hcomp]
  rfl

/-- Maurer–Cartan for `θ_R` from an arbitrary gauge map `g`
transfers to `g ∘ τ` under a nonlinear transition with
symmetric second derivative: wherever the relation holds for
`g` at `τ x`, it holds for the precomposed gauge map at `x`,
under the differentiability hypotheses named on its face. -/
theorem maurerCartanThetaAt_flatThetaR_comp_nonlinear_of_isSymm
    (τ : E' → E') (g : E' → G)
    (hg : ∀ y : E', MDifferentiableAt (modelWithCornersSelf 𝕜 E') I g
      (τ y))
    (hτ : ∀ y : E', DifferentiableAt 𝕜 τ y)
    {x : E'}
    (hθ : DifferentiableAt 𝕜 (flatThetaR (I := I) g) (τ x))
    (hτ' : DifferentiableAt 𝕜 (fderiv 𝕜 τ) x)
    (hsymm : IsSymmSndFDerivAt 𝕜 τ x)
    (h : ∀ v w : E', MaurerCartanThetaAt (I := I) (lieBracketSeat I G)
      (flatThetaR (I := I) g) (τ x) v w)
    (v w : E') :
    MaurerCartanThetaAt (I := I) (lieBracketSeat I G)
      (flatThetaR (I := I) (g ∘ τ)) x v w := by
  rw [flatThetaR_comp_nonlinear τ g hg hτ]
  exact (maurerCartanThetaAt_nonlinearPullback_iff_of_isSymm _
    τ hθ (hτ x) hτ' hsymm v w).mpr
    (h (fderiv 𝕜 τ x v) (fderiv 𝕜 τ x w))

/-- Kill: a constant nonlinear transition creates Maurer–Cartan
out of nothing — the pullback is the zero form and satisfies
the relation for every `θ`, so nonlinear transition does not
reflect the relation. -/
theorem maurerCartanThetaAt_nonlinearPullback_const_not_reflect
    (θ : FlatOneFormSeat 𝕜 E' E) (c : E') (x v w : E') :
    nonlinearPullbackOneForm (fun _ : E' => c) θ = 0
      ∧ MaurerCartanThetaAt (I := I) (lieBracketSeat I G)
          (nonlinearPullbackOneForm (fun _ : E' => c) θ) x v w := by
  have hzero : nonlinearPullbackOneForm (fun _ : E' => c) θ = 0 := by
    funext y
    ext u
    show θ c (fderiv 𝕜 (fun _ : E' => c) y u) = 0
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

/-- Kill: where the doubled correction is nonzero,
Maurer–Cartan for the original does not transfer to the
nonlinear pullback. The correction term is a real obstruction,
not bookkeeping: symmetry of the second derivative is the price
of exact transfer. -/
theorem maurerCartanThetaAt_nonlinearPullback_not_of_correction_ne_zero
    (br : E → E → E) (τ : E' → E')
    {θ : FlatOneFormSeat 𝕜 E' E} {x : E'}
    (hθ : DifferentiableAt 𝕜 θ (τ x))
    (hτ : DifferentiableAt 𝕜 τ x)
    (hτ' : DifferentiableAt 𝕜 (fderiv 𝕜 τ) x)
    {v w : E'}
    (horig : MaurerCartanThetaAt (I := I) br θ (τ x)
      (fderiv 𝕜 τ x v) (fderiv 𝕜 τ x w))
    (hcorr : nonlinearTransitionCorrection τ θ x v w
      + nonlinearTransitionCorrection τ θ x v w ≠ 0) :
    ¬ MaurerCartanThetaAt (I := I) br
        (nonlinearPullbackOneForm τ θ) x v w := by
  intro hpull
  apply hcorr
  have hiff := (maurerCartanThetaAt_nonlinearPullback_iff_correction
    br τ hθ hτ hτ' v w).mp hpull
  have horig' : constructedDOne θ (τ x) (fderiv 𝕜 τ x v)
        (fderiv 𝕜 τ x w)
      + constructedDOne θ (τ x) (fderiv 𝕜 τ x v)
        (fderiv 𝕜 τ x w)
      = -wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I)
          (M := E') br
          (θ : LieAlgebraValuedOneFormSeat
            (modelWithCornersSelf 𝕜 E') I E')
          (θ : LieAlgebraValuedOneFormSeat
            (modelWithCornersSelf 𝕜 E') I E')
          (τ x) (fderiv 𝕜 τ x v) (fderiv 𝕜 τ x w) := horig
  have hsum : (constructedDOne θ (τ x) (fderiv 𝕜 τ x v)
          (fderiv 𝕜 τ x w)
        + constructedDOne θ (τ x) (fderiv 𝕜 τ x v)
          (fderiv 𝕜 τ x w))
      + (nonlinearTransitionCorrection τ θ x v w
        + nonlinearTransitionCorrection τ θ x v w)
      = (constructedDOne θ (τ x) (fderiv 𝕜 τ x v)
          (fderiv 𝕜 τ x w)
        + constructedDOne θ (τ x) (fderiv 𝕜 τ x v)
          (fderiv 𝕜 τ x w)) + 0 := by
    rw [hiff, horig', add_zero]
  exact add_left_cancel hsum

end ThetLogos
