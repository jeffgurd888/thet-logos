import ThetLogos.InTreeBracketAdEquivarianceSeatPin

/-!
# Ledger 315 — constructed exterior derivative / Maurer–Cartan seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

Ledger 313 seated the exterior derivative as a structure whose
fields are its laws, and killed the hope that the laws determine
`d`. This brick constructs `d` where construction is currently
possible in-tree: on the flat base, the model space `E'` itself,
where a Lie-algebra-valued one-form seat is a map
`A : E' → (E' →L[𝕜] E)` and the exterior derivative is the
antisymmetrized derivative
`dA x v w = fderiv A x v w - fderiv A x w v`, with `d` on
two-form data the cyclic antisymmetrized derivative. Constructed,
not supplied: antisymmetry and vanishing on the diagonal hold
unconditionally, constant forms have `d = 0`, additivity holds
under the differentiability hypotheses named on its face, `d` of
a gradient vanishes, and `d ∘ d = 0` is proved from symmetry of
the second derivative under a `ContDiffAt` hypothesis — the seat
law of ledger 313, now a theorem for the constructed `d` on
smooth flat forms. The Maurer–Cartan relation is then priced
exactly: flatness of the constructed curvature
`F = dA + A∧A` is equivalent to the Maurer–Cartan relation
`dA = -A∧A`, and ledger 314's named hypothesis `hdA'` — with
`dA'` now the constructed `d` of the gauge-transformed
connection — is equivalent to the Maurer–Cartan relation for
`θ` alone, since constructed `d` of a gauge transform splits as
`Ad (dA) + dθ`. Everything in `hdA'` is thereby discharged
except the Maurer–Cartan relation for `θ` itself, which remains
named, not manufactured. Kills: constructed `d` does not
determine the form (adding a constant form changes `A`, not
`dA`), and flatness is not automatic (nonzero `dA` with zero
bracket gives nonzero curvature). FRONTIER: the Maurer–Cartan
relation for `θ_R` built from a gauge map `g` (second
derivatives on the Lie group), constructed `d` on a non-flat
manifold base via charts (hence unconditional Bianchi),
smoothness of `θ_R`, interacting inhabitant, continuum limit.
NOT continuum QFT/Yang–Mills/Clay.
-/
open scoped Manifold ContDiff
namespace ThetLogos

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {H : Type*} [TopologicalSpace H] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [CompleteSpace E] {I : ModelWithCorners 𝕜 E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G]
  [LieGroup I (minSmoothness 𝕜 3) G]

/-- A flat Lie-algebra-valued one-form: the ledger-310 seat with
base the model space `E'` itself. -/
abbrev FlatOneFormSeat (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (E' E : Type*) [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :=
  E' → (E' →L[𝕜] E)

/-- The exterior derivative, constructed on the flat base:
antisymmetrized derivative of the form. Ledger 313 seated `d` by
its laws; here `d` is built. -/
noncomputable def constructedDOne (A : FlatOneFormSeat 𝕜 E' E) :
    ∀ x : E', E' → E' → E :=
  fun x v w => fderiv 𝕜 A x v w - fderiv 𝕜 A x w v

theorem constructedDOne_apply (A : FlatOneFormSeat 𝕜 E' E)
    (x v w : E') :
    constructedDOne A x v w
      = fderiv 𝕜 A x v w - fderiv 𝕜 A x w v :=
  rfl

/-- Constructed `d` is antisymmetric, unconditionally. -/
theorem constructedDOne_antisymm (A : FlatOneFormSeat 𝕜 E' E)
    (x v w : E') :
    constructedDOne A x v w = -constructedDOne A x w v := by
  simp only [constructedDOne]
  abel

/-- Constructed `d` vanishes on the diagonal, unconditionally. -/
theorem constructedDOne_diag (A : FlatOneFormSeat 𝕜 E' E)
    (x v : E') :
    constructedDOne A x v v = 0 := by
  simp [constructedDOne]

/-- Constant forms are closed for the constructed `d`. -/
theorem constructedDOne_const (C : E' →L[𝕜] E) (x v w : E') :
    constructedDOne (fun _ : E' => C) x v w = 0 := by
  simp [constructedDOne]

/-- Additivity of constructed `d`, under the differentiability
hypotheses on its face — smoothness is the price, named. -/
theorem constructedDOne_add {A B : FlatOneFormSeat 𝕜 E' E}
    {x : E'} (hA : DifferentiableAt 𝕜 A x)
    (hB : DifferentiableAt 𝕜 B x) (v w : E') :
    constructedDOne (A + B) x v w
      = constructedDOne A x v w + constructedDOne B x v w := by
  simp only [constructedDOne, Pi.add_apply, fderiv_add hA hB,
    ContinuousLinearMap.add_apply]
  abel

/-- `d` of a gradient vanishes: the constructed `d` of
`x ↦ fderiv φ x` is zero at a `C²` point, by symmetry of the
second derivative. This is `d ∘ d = 0` on zero-forms. -/
theorem constructedDOne_fderiv {φ : E' → E} {x : E'} {n : ℕ∞ω}
    (hφ : ContDiffAt 𝕜 n φ x) (hn : minSmoothness 𝕜 2 ≤ n)
    (v w : E') :
    constructedDOne (fun y => fderiv 𝕜 φ y) x v w = 0 := by
  have hsymm := (hφ.isSymmSndFDerivAt hn).eq v w
  simp only [constructedDOne]
  rw [hsymm, sub_self]

/-- The exterior derivative on flat two-form data, constructed:
cyclic antisymmetrized derivative. -/
noncomputable def constructedDTwo (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 E'] [NormedSpace 𝕜 E]
    (F : ∀ x : E', E' → E' → E) :
    ∀ x : E', E' → E' → E' → E :=
  fun x u v w =>
    fderiv 𝕜 (fun y => F y v w) x u
      - fderiv 𝕜 (fun y => F y u w) x v
      + fderiv 𝕜 (fun y => F y u v) x w

theorem constructedDTwo_apply (F : ∀ x : E', E' → E' → E)
    (x u v w : E') :
    constructedDTwo 𝕜 F x u v w
      = fderiv 𝕜 (fun y => F y v w) x u
        - fderiv 𝕜 (fun y => F y u w) x v
        + fderiv 𝕜 (fun y => F y u v) x w :=
  rfl

/-- Two-form data constant in the base point is closed for the
constructed `d`. -/
theorem constructedDTwo_const (F₀ : E' → E' → E)
    (x u v w : E') :
    constructedDTwo 𝕜 (fun _ : E' => F₀) x u v w = 0 := by
  simp [constructedDTwo]

/-- Derivative of an evaluation of the form: differentiating
`y ↦ fderiv A y v w` in direction `u` is the second derivative
of `A` applied to `u`, then `v`, then `w`. -/
theorem fderiv_eval_fderiv {A : FlatOneFormSeat 𝕜 E' E} {x : E'}
    (hA : DifferentiableAt 𝕜 (fderiv 𝕜 A) x) (u v w : E') :
    fderiv 𝕜 (fun y => fderiv 𝕜 A y v w) x u
      = fderiv 𝕜 (fderiv 𝕜 A) x u v w := by
  have h1 := hA.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have h2 := h1.clm_apply (hasFDerivAt_const w x)
  rw [h2.fderiv]
  simp [ContinuousLinearMap.flip_apply]

/-- Evaluation of the derivative is differentiable where the
derivative is. -/
theorem differentiableAt_eval_fderiv
    {A : FlatOneFormSeat 𝕜 E' E} {x : E'}
    (hA : DifferentiableAt 𝕜 (fderiv 𝕜 A) x) (v w : E') :
    DifferentiableAt 𝕜 (fun y => fderiv 𝕜 A y v w) x :=
  (hA.clm_apply (differentiableAt_const v)).clm_apply
    (differentiableAt_const w)

/-- `d ∘ d = 0` for the constructed `d`, proved from symmetry
of the second derivative under the smoothness hypotheses named
on its face. Ledger 313's seat law is here a theorem. -/
theorem constructedDTwo_constructedDOne
    {A : FlatOneFormSeat 𝕜 E' E} {x : E'}
    (hA : DifferentiableAt 𝕜 (fderiv 𝕜 A) x)
    (hsymm : IsSymmSndFDerivAt 𝕜 A x) (u v w : E') :
    constructedDTwo 𝕜 (constructedDOne A) x u v w = 0 := by
  have hterm : ∀ a b c : E',
      fderiv 𝕜 (fun y => constructedDOne A y b c) x a
        = fderiv 𝕜 (fderiv 𝕜 A) x a b c
          - fderiv 𝕜 (fderiv 𝕜 A) x a c b := by
    intro a b c
    have hsub : (fun y => constructedDOne A y b c)
        = fun y => fderiv 𝕜 A y b c - fderiv 𝕜 A y c b :=
      rfl
    rw [hsub, fderiv_fun_sub (differentiableAt_eval_fderiv hA b c)
      (differentiableAt_eval_fderiv hA c b)]
    simp only [ContinuousLinearMap.sub_apply,
      fderiv_eval_fderiv hA]
  rw [constructedDTwo_apply, hterm, hterm, hterm]
  have huv : fderiv 𝕜 (fderiv 𝕜 A) x u v w
      = fderiv 𝕜 (fderiv 𝕜 A) x v u w :=
    DFunLike.congr_fun (hsymm.eq u v) w
  have huw : fderiv 𝕜 (fderiv 𝕜 A) x u w v
      = fderiv 𝕜 (fderiv 𝕜 A) x w u v :=
    DFunLike.congr_fun (hsymm.eq u w) v
  have hvw : fderiv 𝕜 (fderiv 𝕜 A) x v w u
      = fderiv 𝕜 (fderiv 𝕜 A) x w v u :=
    DFunLike.congr_fun (hsymm.eq v w) u
  rw [huv, huw, hvw]
  abel

/-- Constructed `d` commutes with a constant adjoint action:
`d (Ad ∘ A) = Ad (dA)` under differentiability. -/
theorem constructedDOne_comp_clm (Ad : E →L[𝕜] E)
    {A : FlatOneFormSeat 𝕜 E' E} {x : E'}
    (hA : DifferentiableAt 𝕜 A x) (v w : E') :
    constructedDOne (fun y => Ad.comp (A y)) x v w
      = Ad (constructedDOne A x v w) := by
  have hcomp : (fun y => Ad.comp (A y))
      = (ContinuousLinearMap.compL 𝕜 E' E E Ad) ∘ A :=
    rfl
  have hderiv : ∀ u : E',
      fderiv 𝕜 (fun y => Ad.comp (A y)) x u
        = Ad.comp (fderiv 𝕜 A x u) := by
    intro u
    rw [hcomp]
    have hg : HasFDerivAt (ContinuousLinearMap.compL 𝕜 E' E E Ad)
        (ContinuousLinearMap.compL 𝕜 E' E E Ad) (A x) :=
      ContinuousLinearMap.hasFDerivAt _
    have h := (HasFDerivAt.comp (f := A) x hg hA.hasFDerivAt).fderiv
    rw [h]
    rfl
  simp only [constructedDOne, hderiv, ContinuousLinearMap.comp_apply,
    map_sub]

/-- Constructed `d` of a gauge-transformed connection splits:
`d (Ad ∘ A + θ) = Ad (dA) + dθ`, under differentiability of
`A` and `θ` named on its face. The gauge transform is ledger
312's seat on the flat base. -/
theorem constructedDOne_gaugeTransform (Ad : E →L[𝕜] E)
    {θ A : FlatOneFormSeat 𝕜 E' E} {x : E'}
    (hA : DifferentiableAt 𝕜 A x)
    (hθ : DifferentiableAt 𝕜 θ x) (v w : E') :
    constructedDOne
        (gaugeTransformFormSeat (I' := modelWithCornersSelf 𝕜 E')
          (I := I) (M := E') Ad θ A) x v w
      = Ad (constructedDOne A x v w)
        + constructedDOne θ x v w := by
  have hdecomp : gaugeTransformFormSeat
        (I' := modelWithCornersSelf 𝕜 E') (I := I) (M := E')
        Ad θ A
      = (fun y => Ad.comp (A y)) + θ :=
    rfl
  rw [hdecomp, constructedDOne_add _ hθ, constructedDOne_comp_clm Ad hA]
  exact (ContinuousLinearMap.compL 𝕜 E' E E Ad).differentiableAt.comp
    x hA

/-- Ledger 314's named Maurer–Cartan hypothesis `hdA'`, with
`dA'` now the constructed `d` of the transformed connection, is
equivalent to the Maurer–Cartan relation for `θ` alone:
everything else in `hdA'` is discharged by the constructed `d`.
The `θ` relation itself remains named, not manufactured. -/
theorem maurerCartan_hypothesis_iff (Ad : E →L[𝕜] E)
    {θ A : FlatOneFormSeat 𝕜 E' E} {x : E'}
    (hA : DifferentiableAt 𝕜 A x)
    (hθ : DifferentiableAt 𝕜 θ x) (v w : E') :
    (constructedDOne
        (gaugeTransformFormSeat (I' := modelWithCornersSelf 𝕜 E')
          (I := I) (M := E') Ad θ A) x v w
      = Ad (constructedDOne A x v w)
        - wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I) (M := E') (lieBracketSeat I G)
            (gaugeTransformFormSeat (I' := modelWithCornersSelf 𝕜 E')
              (I := I) (M := E') Ad 0 A) (θ : LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E') x v w
        - wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I) (M := E') (lieBracketSeat I G) (θ : LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E')
            (gaugeTransformFormSeat (I' := modelWithCornersSelf 𝕜 E')
              (I := I) (M := E') Ad 0 A) x v w
        - wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I) (M := E') (lieBracketSeat I G) (θ : LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E') (θ : LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E') x v w)
    ↔ constructedDOne θ x v w
      = -wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I) (M := E') (lieBracketSeat I G)
            (gaugeTransformFormSeat (I' := modelWithCornersSelf 𝕜 E')
              (I := I) (M := E') Ad 0 A) (θ : LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E') x v w
        - wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I) (M := E') (lieBracketSeat I G) (θ : LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E')
            (gaugeTransformFormSeat (I' := modelWithCornersSelf 𝕜 E')
              (I := I) (M := E') Ad 0 A) x v w
        - wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E') (I := I) (M := E') (lieBracketSeat I G) (θ : LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E') (θ : LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E') x v w := by
  rw [constructedDOne_gaugeTransform Ad hA hθ]
  constructor
  · intro h
    apply add_left_cancel (a := Ad (constructedDOne A x v w))
    rw [h]
    abel
  · intro h
    rw [h]
    abel

/-- Flatness of the constructed curvature is exactly the
Maurer–Cartan relation: `F = dA + A∧A = 0` iff `dA = -A∧A`,
pointwise on the flat base. -/
theorem curvatureSeat_constructed_flat_iff (br : E → E → E)
    (A : FlatOneFormSeat 𝕜 E' E) (x v w : E') :
    curvatureSeat (I' := modelWithCornersSelf 𝕜 E') (I := I)
        (M := E') br (constructedDOne A) (A : LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E') x v w = 0
    ↔ constructedDOne A x v w
        = -wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E')
            (I := I) (M := E') br (A : LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E') (A : LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E') x v w := by
  show constructedDOne A x v w
      + wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E')
          (I := I) (M := E') br (A : LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E') (A : LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E') x v w = 0 ↔ _
  constructor
  · intro h
    have h2 : constructedDOne A x v w
        = constructedDOne A x v w
          + wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E')
              (I := I) (M := E') br
              (A : LieAlgebraValuedOneFormSeat
                (modelWithCornersSelf 𝕜 E') I E')
              (A : LieAlgebraValuedOneFormSeat
                (modelWithCornersSelf 𝕜 E') I E') x v w
          - wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E')
              (I := I) (M := E') br
              (A : LieAlgebraValuedOneFormSeat
                (modelWithCornersSelf 𝕜 E') I E')
              (A : LieAlgebraValuedOneFormSeat
                (modelWithCornersSelf 𝕜 E') I E') x v w := by
      abel
    rw [h] at h2
    simpa using h2
  · intro h
    rw [h]
    abel

/-- Kill: constructed `d` does not determine the form — adding
a nonzero constant form changes `A` and not `dA`. -/
theorem constructedDOne_not_determine
    {A : FlatOneFormSeat 𝕜 E' E} {x : E'}
    (hA : DifferentiableAt 𝕜 A x) {C : E' →L[𝕜] E} (hC : C ≠ 0)
    (v w : E') :
    constructedDOne (A + fun _ : E' => C) x v w
        = constructedDOne A x v w
      ∧ (A + fun _ : E' => C) ≠ A := by
  constructor
  · rw [constructedDOne_add hA (differentiableAt_const C),
      constructedDOne_const, add_zero]
  · intro h
    apply hC
    have hx := congrFun h x
    simpa using hx

/-- Kill: flatness is not automatic for the constructed `d` —
with zero bracket and nonzero `dA` at a point, the constructed
curvature is nonzero there. Maurer–Cartan is a real condition. -/
theorem curvatureSeat_constructed_not_automatic
    {A : FlatOneFormSeat 𝕜 E' E} {x v w : E'}
    (hA : constructedDOne A x v w ≠ 0) :
    curvatureSeat (I' := modelWithCornersSelf 𝕜 E') (I := I)
        (M := E') (fun _ _ => 0) (constructedDOne A) (A : LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E') x v w ≠ 0 := by
  show constructedDOne A x v w
      + wedgeBracketForm (I' := modelWithCornersSelf 𝕜 E')
          (I := I) (M := E') (fun _ _ => (0 : E)) (A : LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E') (A : LieAlgebraValuedOneFormSeat (modelWithCornersSelf 𝕜 E') I E') x v w ≠ 0
  simp only [wedgeBracketForm, sub_self, add_zero]
  exact hA

end ThetLogos
