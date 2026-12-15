import ThetLogos.ConstructedExteriorDerivativeMaurerCartanSeatPin

/-!
# Ledger 316 — Maurer–Cartan for θ_R / chart exterior derivative seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

Ledger 315 constructed the exterior derivative on the flat base
and priced the Maurer–Cartan relation for `θ` as the one named
hypothesis left in ledger 314's `hdA'`. This brick does two
things. First, it seats the exterior derivative on a manifold
base through a chart map `φ : E' → M`: pull the form back along
`φ` by its MFDeriv, then apply ledger 315's constructed `d`.
Antisymmetry, diagonal vanishing, additivity under named
differentiability, and `d ∘ d = 0` under named smoothness are
inherited as theorems, and on the flat base with the identity
chart the seat is exactly ledger 315's constructed `d`. The
kill on its face: the chart seat is not chart-independent — a
constant chart map kills every form's chart derivative, so
independence under chart change is a transition law still owed,
not a definition. Second, it prices the Maurer–Cartan relation
for `θ_R = -(dg)g⁻¹` exactly, with the factor the bracket-wedge
convention forces: since `wedgeBracketForm br θ θ` is twice the
bracket of values (ledger 311), the relation a gauge-map `θ_R`
must satisfy is `dθ + dθ = -θ∧θ`, not `dθ = -θ∧θ`. The corrected
curvature seat `dθ + dθ + θ∧θ` vanishes exactly under that
relation, constant gauge satisfies it, and — the audit kill —
under the relation the ledger-311 curvature seat satisfies
`F + F = θ∧θ`, so wherever `θ∧θ ≠ 0` the old seat is not flat
on a Maurer–Cartan form: the factor of two is a real obstruction
in the seat convention, named here rather than absorbed.
FRONTIER: proving the relation for `θ_R` from a gauge map `g`
(second derivatives on the Lie group), chart-independence of the
chart `d` under transitions (hence unconditional Bianchi on a
manifold base), smoothness of `θ_R`, interacting inhabitant,
continuum limit. NOT continuum QFT/Yang–Mills/Clay.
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

/-- Pullback of a Lie-algebra-valued one-form seat along a chart
map `φ : E' → M`, by the MFDeriv of `φ`: a flat one-form on the
model space. -/
noncomputable def pullbackOneFormSeat (φ : E' → M)
    (A : LieAlgebraValuedOneFormSeat I' I M) :
    FlatOneFormSeat 𝕜 E' E :=
  fun y => (A (φ y)).comp
    (mfderiv (modelWithCornersSelf 𝕜 E') I' φ y)

theorem pullbackOneFormSeat_apply (φ : E' → M)
    (A : LieAlgebraValuedOneFormSeat I' I M) (y v : E') :
    pullbackOneFormSeat φ A y v
      = A (φ y) (mfderiv (modelWithCornersSelf 𝕜 E') I' φ y v) :=
  rfl

/-- The exterior derivative on a manifold base, seated through a
chart map: ledger 315's constructed `d` of the pullback form.
Chart-independence is not claimed; see the kill below. -/
noncomputable def chartDOne (φ : E' → M)
    (A : LieAlgebraValuedOneFormSeat I' I M) :
    ∀ x : E', E' → E' → E :=
  constructedDOne (pullbackOneFormSeat φ A)

theorem chartDOne_apply (φ : E' → M)
    (A : LieAlgebraValuedOneFormSeat I' I M) (x v w : E') :
    chartDOne φ A x v w
      = constructedDOne (pullbackOneFormSeat φ A) x v w :=
  rfl

/-- Chart `d` is antisymmetric, unconditionally. -/
theorem chartDOne_antisymm (φ : E' → M)
    (A : LieAlgebraValuedOneFormSeat I' I M) (x v w : E') :
    chartDOne φ A x v w = -chartDOne φ A x w v :=
  constructedDOne_antisymm _ x v w

/-- Chart `d` vanishes on the diagonal, unconditionally. -/
theorem chartDOne_diag (φ : E' → M)
    (A : LieAlgebraValuedOneFormSeat I' I M) (x v : E') :
    chartDOne φ A x v v = 0 :=
  constructedDOne_diag _ x v

/-- Chart `d` of the zero form is zero, for every chart map. -/
theorem chartDOne_zero (φ : E' → M) (x v w : E') :
    chartDOne φ (0 : LieAlgebraValuedOneFormSeat I' I M) x v w = 0 := by
  have h : pullbackOneFormSeat φ
        (0 : LieAlgebraValuedOneFormSeat I' I M)
      = fun _ : E' => (0 : E' →L[𝕜] E) := by
    funext y
    ext v
    rfl
  show constructedDOne _ x v w = 0
  rw [h]
  exact constructedDOne_const 0 x v w

/-- Additivity of chart `d`, under differentiability of the
pullback forms named on its face. -/
theorem chartDOne_add (φ : E' → M)
    {A B : LieAlgebraValuedOneFormSeat I' I M} {x : E'}
    (hA : DifferentiableAt 𝕜 (pullbackOneFormSeat φ A) x)
    (hB : DifferentiableAt 𝕜 (pullbackOneFormSeat φ B) x)
    (v w : E') :
    chartDOne φ (A + B) x v w
      = chartDOne φ A x v w + chartDOne φ B x v w := by
  have h : pullbackOneFormSeat φ (A + B)
      = pullbackOneFormSeat φ A + pullbackOneFormSeat φ B := by
    funext y
    ext v
    show (A (φ y) + B (φ y))
          (mfderiv (modelWithCornersSelf 𝕜 E') I' φ y v)
        = A (φ y) (mfderiv (modelWithCornersSelf 𝕜 E') I' φ y v)
          + B (φ y) (mfderiv (modelWithCornersSelf 𝕜 E') I' φ y v)
    exact ContinuousLinearMap.add_apply _ _ _
  show constructedDOne _ x v w = _
  rw [h]
  exact constructedDOne_add hA hB v w

/-- `d ∘ d = 0` for the chart seat, under the smoothness
hypotheses named on its face: ledger 315's theorem applied to
the pullback form. -/
theorem chartDTwo_chartDOne (φ : E' → M)
    {A : LieAlgebraValuedOneFormSeat I' I M} {x : E'}
    (hA : DifferentiableAt 𝕜
      (fderiv 𝕜 (pullbackOneFormSeat φ A)) x)
    (hsymm : IsSymmSndFDerivAt 𝕜 (pullbackOneFormSeat φ A) x)
    (u v w : E') :
    constructedDTwo 𝕜 (chartDOne φ A) x u v w = 0 :=
  constructedDTwo_constructedDOne hA hsymm u v w

/-- On the flat base, pullback along the identity chart is the
form itself. -/
theorem pullbackOneFormSeat_id_flat
    (A : FlatOneFormSeat 𝕜 E' E) :
    pullbackOneFormSeat (I' := modelWithCornersSelf 𝕜 E') (I := I)
        (M := E') id
        (A : LieAlgebraValuedOneFormSeat
          (modelWithCornersSelf 𝕜 E') I E')
      = A := by
  funext y
  ext v
  show A y (mfderiv (modelWithCornersSelf 𝕜 E')
      (modelWithCornersSelf 𝕜 E') id y v) = A y v
  rw [mfderiv_id]
  rfl

/-- On the flat base with the identity chart, chart `d` is
exactly ledger 315's constructed `d`. -/
theorem chartDOne_id_flat (A : FlatOneFormSeat 𝕜 E' E)
    (x v w : E') :
    chartDOne (I' := modelWithCornersSelf 𝕜 E') (I := I) (M := E')
        id
        (A : LieAlgebraValuedOneFormSeat
          (modelWithCornersSelf 𝕜 E') I E') x v w
      = constructedDOne A x v w := by
  show constructedDOne _ x v w = _
  rw [pullbackOneFormSeat_id_flat]

/-- Kill: chart `d` is not chart-independent — a constant chart
map annihilates the chart derivative of every form, so
independence under chart change is a transition law still owed,
not a definition. -/
theorem chartDOne_not_chart_independent (c : M)
    (A : LieAlgebraValuedOneFormSeat I' I M) (x v w : E') :
    chartDOne (fun _ : E' => c) A x v w = 0 := by
  have h : pullbackOneFormSeat (fun _ : E' => c) A
      = fun _ : E' => (0 : E' →L[𝕜] E) := by
    funext y
    ext v
    show A c (mfderiv (modelWithCornersSelf 𝕜 E') I'
        (fun _ : E' => c) y v) = 0
    rw [mfderiv_const]
    exact map_zero _
  show constructedDOne _ x v w = 0
  rw [h]
  exact constructedDOne_const 0 x v w

/-- `θ_R = -(dg)g⁻¹` for a gauge map on the flat base, as a flat
Lie-algebra-valued one-form: ledger 310's seat at the identity
chart. -/
noncomputable def flatThetaR (g : E' → G) :
    FlatOneFormSeat 𝕜 E' E :=
  lieAlgebraTheta (modelWithCornersSelf 𝕜 E') I g

/-- Constant gauge has `θ_R = 0` on the flat base. -/
theorem flatThetaR_const (c : G) :
    flatThetaR (I := I) (fun _ : E' => c) = 0 := by
  funext x
  exact lieAlgebraTheta_const c x

/-- At a point where the gauge map is the identity, flat `θ_R`
is ledger 309's `θ` itself: `-mfderiv g x`. -/
theorem flatThetaR_at_identity_point (g : E' → G) (x : E')
    (hx : g x = 1) (v : E') :
    flatThetaR (I := I) g x v
      = -(mfderiv (modelWithCornersSelf 𝕜 E') I g x v : E) := by
  have h := lieAlgebraTheta_at_identity_point
    (I' := modelWithCornersSelf 𝕜 E') (I := I) g x hx v
  show lieAlgebraTheta (modelWithCornersSelf 𝕜 E') I g x v
      = (-mfderiv (modelWithCornersSelf 𝕜 E') I g x) v
  exact h

/-- The Maurer–Cartan relation for a flat form, at a point, with
the factor the bracket-wedge convention forces: `θ∧θ` is twice
the bracket of values (ledger 311), so the relation a gauge-map
`θ_R` must satisfy is `dθ + dθ = -θ∧θ`. -/
def MaurerCartanThetaAt (br : E → E → E)
    (θ : FlatOneFormSeat 𝕜 E' E) (x v w : E') : Prop :=
  constructedDOne θ x v w + constructedDOne θ x v w
    = -wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I)
        (M := E') br
        (θ : LieAlgebraValuedOneFormSeat
          (modelWithCornersSelf 𝕜 E') I E')
        (θ : LieAlgebraValuedOneFormSeat
          (modelWithCornersSelf 𝕜 E') I E') x v w

/-- Constant gauge satisfies the Maurer–Cartan relation
everywhere: both sides vanish. -/
theorem maurerCartanThetaAt_const_gauge (c : G) (x v w : E') :
    MaurerCartanThetaAt (I := I) (lieBracketSeat I G)
      (flatThetaR (I := I) (fun _ : E' => c)) x v w := by
  rw [flatThetaR_const]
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

/-- The corrected curvature seat: twice `dθ + ½θ∧θ`, written
without division. It vanishes exactly under the Maurer–Cartan
relation. -/
noncomputable def maurerCartanCurvatureSeat (br : E → E → E)
    (θ : FlatOneFormSeat 𝕜 E' E) :
    ∀ x : E', E' → E' → E :=
  fun x v w => constructedDOne θ x v w + constructedDOne θ x v w
    + wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I)
        (M := E') br
        (θ : LieAlgebraValuedOneFormSeat
          (modelWithCornersSelf 𝕜 E') I E')
        (θ : LieAlgebraValuedOneFormSeat
          (modelWithCornersSelf 𝕜 E') I E') x v w

theorem maurerCartanCurvatureSeat_eq_zero_iff (br : E → E → E)
    (θ : FlatOneFormSeat 𝕜 E' E) (x v w : E') :
    maurerCartanCurvatureSeat (I := I) br θ x v w = 0
      ↔ MaurerCartanThetaAt (I := I) br θ x v w := by
  show constructedDOne θ x v w + constructedDOne θ x v w
      + wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I)
          (M := E') br
          (θ : LieAlgebraValuedOneFormSeat
            (modelWithCornersSelf 𝕜 E') I E')
          (θ : LieAlgebraValuedOneFormSeat
            (modelWithCornersSelf 𝕜 E') I E') x v w = 0 ↔ _
  constructor
  · intro h
    show constructedDOne θ x v w + constructedDOne θ x v w = _
    exact eq_neg_of_add_eq_zero_left h
  · intro h
    rw [h]
    abel

/-- Under the Maurer–Cartan relation, the ledger-311 curvature
seat satisfies `F + F = θ∧θ`: the factor of two, priced. -/
theorem curvatureSeat_add_self_of_maurerCartan (br : E → E → E)
    {θ : FlatOneFormSeat 𝕜 E' E} {x v w : E'}
    (h : MaurerCartanThetaAt (I := I) br θ x v w) :
    curvatureSeat (I' := modelWithCornersSelf 𝕜 E') (I := I)
        (M := E') br (constructedDOne θ)
        (θ : LieAlgebraValuedOneFormSeat
          (modelWithCornersSelf 𝕜 E') I E') x v w
      + curvatureSeat (I' := modelWithCornersSelf 𝕜 E') (I := I)
          (M := E') br (constructedDOne θ)
          (θ : LieAlgebraValuedOneFormSeat
            (modelWithCornersSelf 𝕜 E') I E') x v w
      = wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I)
          (M := E') br
          (θ : LieAlgebraValuedOneFormSeat
            (modelWithCornersSelf 𝕜 E') I E')
          (θ : LieAlgebraValuedOneFormSeat
            (modelWithCornersSelf 𝕜 E') I E') x v w := by
  show (constructedDOne θ x v w + _) + (constructedDOne θ x v w + _) = _
  have h' : constructedDOne θ x v w + constructedDOne θ x v w
      = -wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I)
          (M := E') br
          (θ : LieAlgebraValuedOneFormSeat
            (modelWithCornersSelf 𝕜 E') I E')
          (θ : LieAlgebraValuedOneFormSeat
            (modelWithCornersSelf 𝕜 E') I E') x v w := h
  have hcalc : (constructedDOne θ x v w + wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I) (M := E') br (θ : LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E') (θ : LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E') x v w)
        + (constructedDOne θ x v w + wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I) (M := E') br (θ : LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E') (θ : LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E') x v w)
      = (constructedDOne θ x v w + constructedDOne θ x v w)
        + (wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I) (M := E') br (θ : LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E') (θ : LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E') x v w
          + wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I) (M := E') br (θ : LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E') (θ : LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E') x v w) := by
    abel
  rw [hcalc, h']
  abel

/-- Kill: under the Maurer–Cartan relation, wherever `θ∧θ ≠ 0`
the ledger-311 curvature seat is not flat on `θ`. Flatness of
the old seat on a gauge-map `θ_R` would force `θ∧θ = 0`; the
factor of two is a real obstruction in the seat convention. -/
theorem curvatureSeat_not_flat_of_maurerCartan (br : E → E → E)
    {θ : FlatOneFormSeat 𝕜 E' E} {x v w : E'}
    (h : MaurerCartanThetaAt (I := I) br θ x v w)
    (hw : wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I)
        (M := E') br
        (θ : LieAlgebraValuedOneFormSeat
          (modelWithCornersSelf 𝕜 E') I E')
        (θ : LieAlgebraValuedOneFormSeat
          (modelWithCornersSelf 𝕜 E') I E') x v w ≠ 0) :
    curvatureSeat (I' := modelWithCornersSelf 𝕜 E') (I := I)
        (M := E') br (constructedDOne θ)
        (θ : LieAlgebraValuedOneFormSeat
          (modelWithCornersSelf 𝕜 E') I E') x v w ≠ 0 := by
  intro hF
  apply hw
  rw [← curvatureSeat_add_self_of_maurerCartan br h, hF, add_zero]

/-- Kill: the Maurer–Cartan relation is not automatic — a form
with vanishing wedge and `dθ + dθ ≠ 0` at a point does not
satisfy it there. -/
theorem maurerCartanThetaAt_not_automatic (br : E → E → E)
    {θ : FlatOneFormSeat 𝕜 E' E} {x v w : E'}
    (hw : wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I)
        (M := E') br
        (θ : LieAlgebraValuedOneFormSeat
          (modelWithCornersSelf 𝕜 E') I E')
        (θ : LieAlgebraValuedOneFormSeat
          (modelWithCornersSelf 𝕜 E') I E') x v w = 0)
    (hd : constructedDOne θ x v w + constructedDOne θ x v w ≠ 0) :
    ¬ MaurerCartanThetaAt (I := I) br θ x v w := by
  intro h
  apply hd
  rw [h, hw, neg_zero]

end ThetLogos
