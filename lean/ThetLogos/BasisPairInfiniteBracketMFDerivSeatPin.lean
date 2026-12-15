import ThetLogos.MaurerCartanIndependentBracketThetaSeatPin

/-!
# Ledger 321 — basis-pair identities / infinite bracket / mfderiv smoothness
NO CLAIM, dials 1/4, moved 0. Zero sorry.

Ledger 320 reduced Maurer–Cartan for independent directions to
finitely many basis-pair defect identities, discharged bracket
continuity in finite-dimensional model space, and seated `θ_R`
smoothness through smooth CLM-valued factors. This brick sharpens
all three seats. First, the finite check is an exact equivalence
and thins to strict pairs: the defect vanishes on diagonal pairs
outright, antisymmetry identifies the two orders, so vanishing on
pairs `i < j` is equivalent to vanishing everywhere, and at an
identity point Maurer–Cartan for all directions is equivalent to
the basis-pair identities `dθ_R(eᵢ, eⱼ) = -[dg eᵢ, dg eⱼ]` for
`i < j` — the remaining content is exactly those identities, each
still named, none manufactured. The defect also expands in basis
coordinates as the double sum of coordinate products against
basis-pair defects. Second, the infinite-dimensional bracket:
existence of a continuous bilinear representative is equivalent
to an operator-norm bound `‖[a, b]‖ ≤ C‖a‖‖b‖` — the bound is
exactly the extra content, in any dimension, and under it the
bracket is separately continuous and Bianchi for the `θ_R`
curvature holds with only the bound and `θ_R` smoothness named
(ledger 320's finite-dimensional theorem is the case where the
bound is automatic). Third, `mfderiv` smoothness: `θ_R` factors
explicitly as the right-translation pullback composed with
`mfderivTheta`, smoothness of the `mfderivTheta` factor is
equivalent to smoothness of the `mfderiv` factor itself (negation
is smooth both ways), and `θ_R` is smooth, resp. differentiable
at a point, whenever both explicit factors are. Kills: omitting
even one strict basis pair from the finite check does not suffice
— a nonzero antisymmetric bilinear defect can vanish on every
other strict pair; a zero norm bound forces the bracket itself
to vanish, so the bound cannot be thinned to `C = 0` for a
nonzero bracket. FRONTIER on its face: the basis-pair
mixed-partial identities themselves (second derivatives on the
Lie group), the norm bound for the bracket in
infinite-dimensional model space, smoothness of either explicit
`θ_R` factor from smoothness of `g`, interacting inhabitant,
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

/-- The defect vanishes on diagonal basis pairs outright. -/
theorem maurerCartanDefectAt_basis_diag (g : E' → G) (x : E')
    {ι : Type*} (b : Module.Basis ι 𝕜 E') (i : ι) :
    maurerCartanDefectAt (I := I) g x (b i : E') (b i : E') = 0 := by
  have h := maurerCartanDefectAt_smul_right (I := I) g x (b i : E') 1
  simpa using h

/-- The finite check thins to strict pairs: vanishing of the
defect on basis pairs `i < j` implies vanishing everywhere, by
antisymmetry and diagonal vanishing. -/
theorem maurerCartanDefectAt_eq_zero_of_basis_lt
    [FiniteDimensional 𝕜 E'] (g : E' → G) (x : E')
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι 𝕜 E')
    (h : ∀ i j : ι, i < j →
      maurerCartanDefectAt (I := I) g x (b i : E') (b j : E') = 0)
    (v w : E') :
    maurerCartanDefectAt (I := I) g x v w = 0 := by
  apply maurerCartanDefectAt_eq_zero_of_basis g x b _ v w
  intro i j
  rcases lt_trichotomy i j with hij | hij | hij
  · exact h i j hij
  · subst hij; exact maurerCartanDefectAt_basis_diag g x b i
  · rw [maurerCartanDefectAt_antisymm g x (b i : E') (b j : E'),
      h j i hij, neg_zero]

/-- The strict-pair check is exact: defect vanishing everywhere
is equivalent to vanishing on strict basis pairs. -/
theorem maurerCartanDefectAt_eq_zero_iff_basis_lt
    [FiniteDimensional 𝕜 E'] (g : E' → G) (x : E')
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι 𝕜 E') :
    (∀ v w : E', maurerCartanDefectAt (I := I) g x v w = 0)
      ↔ ∀ i j : ι, i < j →
        maurerCartanDefectAt (I := I) g x (b i : E') (b j : E') = 0 :=
  ⟨fun h i j _ => h _ _,
   fun h v w => maurerCartanDefectAt_eq_zero_of_basis_lt g x b h v w⟩

/-- Maurer–Cartan for all independent directions at an identity
point is equivalent to the strict basis-pair identities: the
remaining content is exactly those identities, named on the
face of the equivalence. -/
theorem maurerCartanThetaAt_flatThetaR_iff_basis_lt
    [FiniteDimensional 𝕜 E'] (h2 : (2 : 𝕜) ≠ 0)
    (g : E' → G) {x : E'} (hx : g x = 1)
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι 𝕜 E') :
    (∀ v w : E', MaurerCartanThetaAt (I := I) (lieBracketSeat I G)
        (flatThetaR (I := I) g) x v w)
      ↔ ∀ i j : ι, i < j →
        maurerCartanDefectAt (I := I) g x (b i : E') (b j : E') = 0 := by
  constructor
  · intro h i j _
    exact (maurerCartanThetaAt_flatThetaR_at_identity_iff_defect
      h2 g hx (b i : E') (b j : E')).mp (h _ _)
  · intro h v w
    exact (maurerCartanThetaAt_flatThetaR_at_identity_iff_defect
      h2 g hx v w).mpr
      (maurerCartanDefectAt_eq_zero_of_basis_lt g x b h v w)

/-- A strict basis-pair defect identity in expanded form:
`dθ_R(eᵢ, eⱼ) = -[dg eᵢ, dg eⱼ]`. -/
theorem maurerCartanDefectAt_basis_eq_zero_iff (g : E' → G) (x : E')
    {ι : Type*} (b : Module.Basis ι 𝕜 E') (i j : ι) :
    maurerCartanDefectAt (I := I) g x (b i : E') (b j : E') = 0
      ↔ constructedDOne (flatThetaR (I := I) g) x (b i : E') (b j : E')
        = -lieBracketSeat I G
            (mfderiv (modelWithCornersSelf 𝕜 E') I g x (b i : E') : E)
            (mfderiv (modelWithCornersSelf 𝕜 E') I g x (b j : E') : E) := by
  show constructedDOne (flatThetaR (I := I) g) x (b i : E') (b j : E')
      + lieBracketSeat I G _ _ = 0 ↔ _
  rw [add_eq_zero_iff_eq_neg]

/-- The defect is additive over finite sums in the first
direction. -/
theorem maurerCartanDefectAt_sum_left (g : E' → G) (x w : E')
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι → E') :
    maurerCartanDefectAt (I := I) g x (∑ i ∈ s, u i) w
      = ∑ i ∈ s, maurerCartanDefectAt (I := I) g x (u i) w := by
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      have h := maurerCartanDefectAt_smul_left (I := I) g x w w 0
      simpa using h
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih,
        maurerCartanDefectAt_add_left]

/-- The defect is additive over finite sums in the second
direction. -/
theorem maurerCartanDefectAt_sum_right (g : E' → G) (x v : E')
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι → E') :
    maurerCartanDefectAt (I := I) g x v (∑ i ∈ s, u i)
      = ∑ i ∈ s, maurerCartanDefectAt (I := I) g x v (u i) := by
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      have h := maurerCartanDefectAt_smul_right' (I := I) g x v v 0
      simpa using h
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih,
        maurerCartanDefectAt_add_right]

/-- Basis-coordinate expansion of the defect: the double sum of
coordinate products against basis-pair defects. -/
theorem maurerCartanDefectAt_basis_expansion (g : E' → G) (x v w : E')
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι 𝕜 E') :
    maurerCartanDefectAt (I := I) g x v w
      = ∑ i : ι, ∑ j : ι, (b.repr v i * b.repr w j) •
          maurerCartanDefectAt (I := I) g x (b i : E') (b j : E') := by
  conv_lhs => rw [← b.sum_repr v, ← b.sum_repr w]
  rw [maurerCartanDefectAt_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [maurerCartanDefectAt_smul_left, maurerCartanDefectAt_sum_right,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [maurerCartanDefectAt_smul_right', smul_smul]

/-- The norm bound is exactly the extra content: in any
dimension, the in-tree bracket has a continuous bilinear
representative iff it satisfies an operator-norm bound. Ledger
320's finite-dimensional theorem is the case where the bound is
automatic; here the bound is named, not manufactured. -/
theorem lieBracketSeat_exists_continuousBilinear_iff_norm_le :
    (∃ B : E →L[𝕜] E →L[𝕜] E,
      ∀ a b : E, lieBracketSeat I G a b = B a b)
    ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : E,
        ‖lieBracketSeat I G a b‖ ≤ C * ‖a‖ * ‖b‖ := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨‖B‖, norm_nonneg _, fun a b => ?_⟩
    rw [hB a b]
    exact continuousBilinear_norm_bound B a b
  · rintro ⟨C, hC, hbound⟩
    -- Each `lieBracketSeat a` is continuous with bound `C * ‖a‖`.
    let L₁ : E →ₗ[𝕜] (E →L[𝕜] E) :=
    { toFun := fun a => (lieBracketLinearMap (I := I) (G := G) a).mkContinuous
        (C * ‖a‖) (fun b => by
          show ‖lieBracketSeat I G a b‖ ≤ (C * ‖a‖) * ‖b‖
          calc ‖lieBracketSeat I G a b‖ ≤ C * ‖a‖ * ‖b‖ := hbound a b
            _ = (C * ‖a‖) * ‖b‖ := by ring)
      map_add' := fun a₁ a₂ => by
        ext b
        show lieBracketSeat I G (a₁ + a₂) b
          = lieBracketSeat I G a₁ b + lieBracketSeat I G a₂ b
        exact lieBracketSeat_add_left a₁ a₂ b
      map_smul' := fun c a => by
        ext b
        show lieBracketSeat I G (c • a) b = c • lieBracketSeat I G a b
        exact lieBracketSeat_smul_left c a b }
    refine ⟨L₁.mkContinuous C (fun a => ?_), fun a b => rfl⟩
    show ‖L₁ a‖ ≤ C * ‖a‖
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro b
    show ‖lieBracketSeat I G a b‖ ≤ (C * ‖a‖) * ‖b‖
    calc ‖lieBracketSeat I G a b‖ ≤ C * ‖a‖ * ‖b‖ := hbound a b
      _ = (C * ‖a‖) * ‖b‖ := by ring

/-- Under the norm bound the bracket is separately continuous
in the second argument, in any dimension. -/
theorem lieBracketSeat_continuous_right_of_norm_le
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : E,
      ‖lieBracketSeat I G a b‖ ≤ C * ‖a‖ * ‖b‖) (a : E) :
    Continuous (lieBracketSeat I G a) := by
  obtain ⟨B, hB⟩ :=
    lieBracketSeat_exists_continuousBilinear_iff_norm_le.mpr hbound
  have : lieBracketSeat I G a = B a := funext fun b => hB a b
  rw [this]
  exact (B a).continuous

/-- Under the norm bound the bracket is separately continuous
in the first argument, in any dimension. -/
theorem lieBracketSeat_continuous_left_of_norm_le
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : E,
      ‖lieBracketSeat I G a b‖ ≤ C * ‖a‖ * ‖b‖) (b : E) :
    Continuous (fun a => lieBracketSeat I G a b) := by
  obtain ⟨B, hB⟩ :=
    lieBracketSeat_exists_continuousBilinear_iff_norm_le.mpr hbound
  have : (fun a => lieBracketSeat I G a b) = fun a => B a b :=
    funext fun a => hB a b
  rw [this]
  exact B.continuous.clm_apply continuous_const

/-- Bianchi for the `θ_R` curvature in any dimension under the
norm bound: bracket continuity is spent as the bound, only
`θ_R` smoothness at the point remains named besides it. -/
theorem bianchi_flatThetaR_curvature_of_norm_le (g : E' → G) {x : E'}
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : E,
      ‖lieBracketSeat I G a b‖ ≤ C * ‖a‖ * ‖b‖)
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
    lieBracketSeat_exists_continuousBilinear_iff_norm_le.mpr hbound
  exact bianchi_flatThetaR_curvature g B hB hθ hθ' hsymm u v w

/-- Kill: a zero norm bound forces the bracket to vanish — the
bound cannot be thinned to `C = 0` for a nonzero bracket. -/
theorem lieBracketSeat_eq_zero_of_norm_le_zero
    (hbound : ∀ a b : E, ‖lieBracketSeat I G a b‖ ≤ 0 * ‖a‖ * ‖b‖)
    (a b : E) :
    lieBracketSeat I G a b = 0 := by
  have h := hbound a b
  simp only [zero_mul] at h
  exact norm_le_zero_iff.mp h

/-- `θ_R` factors explicitly: right-translation pullback composed
with `mfderivTheta`, at every point. -/
theorem flatThetaR_eq_comp_factors (g : E' → G) (y : E') :
    flatThetaR (I := I) g y
      = (mfderiv I I (rightTranslate (g y)⁻¹) (g y)).comp
          (mfderivTheta (modelWithCornersSelf 𝕜 E') I g y) :=
  rfl

/-- The `mfderiv` factor of `θ_R`, read on fixed model spaces. -/
noncomputable def mfderivFactor (g : E' → G) (y : E') : E' →L[𝕜] E :=
  mfderiv (modelWithCornersSelf 𝕜 E') I g y

/-- The `mfderivTheta` factor of `θ_R`, on fixed model spaces. -/
noncomputable def mfderivThetaFactor (g : E' → G) (y : E') :
    E' →L[𝕜] E :=
  mfderivTheta (modelWithCornersSelf 𝕜 E') I g y

/-- The right-translation pullback factor of `θ_R`. -/
noncomputable def rightTranslationFactor (g : E' → G) (y : E') :
    E →L[𝕜] E :=
  mfderiv I I (rightTranslate (g y)⁻¹) (g y)

/-- The theta factor is the negation of the mfderiv factor. -/
theorem mfderivThetaFactor_eq_neg (g : E' → G) :
    mfderivThetaFactor (I := I) g
      = fun y : E' => -mfderivFactor (I := I) g y :=
  rfl

/-- The mfderiv factor is the negation of the theta factor. -/
theorem mfderivFactor_eq_neg (g : E' → G) :
    mfderivFactor (I := I) g
      = fun y : E' => -mfderivThetaFactor (I := I) g y := by
  funext y
  show mfderivFactor (I := I) g y = -mfderivThetaFactor (I := I) g y
  exact (neg_neg _).symm

/-- Smoothness of the `mfderivTheta` factor is equivalent to
smoothness of the `mfderiv` factor: negation is smooth both
ways, so the sign in `θ = -(dg)` costs nothing. -/
theorem contDiff_mfderivTheta_iff (g : E' → G) (n : WithTop ℕ∞) :
    ContDiff 𝕜 n
        (mfderivThetaFactor (I := I) g)
      ↔ ContDiff 𝕜 n
        (mfderivFactor (I := I) g) := by
  constructor
  · intro h
    rw [mfderivFactor_eq_neg]
    exact h.neg
  · intro h
    rw [mfderivThetaFactor_eq_neg]
    exact h.neg

/-- `θ_R` is smooth whenever both explicit factors are: the
right-translation pullback factor and the `mfderiv` factor.
Deriving either factor's smoothness from smoothness of `g` is
the frontier, named not manufactured. -/
theorem contDiff_flatThetaR_of_explicit_factors (g : E' → G)
    (n : WithTop ℕ∞)
    (hR : ContDiff 𝕜 n
      (rightTranslationFactor (I := I) g))
    (hdg : ContDiff 𝕜 n
      (mfderivFactor (I := I) g)) :
    ContDiff 𝕜 n (flatThetaR (I := I) g) := by
  refine contDiff_flatThetaR_of_factors g n (rightTranslationFactor (I := I) g) (mfderivThetaFactor (I := I) g) hR ?_ fun y => ?_
  · exact (contDiff_mfderivTheta_iff g n).mpr hdg
  · exact flatThetaR_eq_comp_factors g y

/-- `θ_R` is differentiable at a point whenever both explicit
factors are, by smoothness of CLM composition at `C¹`. -/
theorem differentiableAt_flatThetaR_of_explicit_factors (g : E' → G)
    {x : E'}
    (hR : DifferentiableAt 𝕜
      (rightTranslationFactor (I := I) g) x)
    (hdg : DifferentiableAt 𝕜
      (mfderivFactor (I := I) g) x) :
    DifferentiableAt 𝕜 (flatThetaR (I := I) g) x := by
  have hθ : DifferentiableAt 𝕜
      (mfderivThetaFactor (I := I) g) x := by
    rw [mfderivThetaFactor_eq_neg]
    exact hdg.neg
  have hcomp : DifferentiableAt 𝕜
      (fun y : E' => (rightTranslationFactor (I := I) g y).comp
        (mfderivThetaFactor (I := I) g y)) x :=
    hR.clm_comp hθ
  have hfun : flatThetaR (I := I) g
      = fun y : E' => (rightTranslationFactor (I := I) g y).comp
          (mfderivThetaFactor (I := I) g y) :=
    funext fun y => flatThetaR_eq_comp_factors g y
  rw [hfun]
  exact hcomp

/-- Kill: omitting even one strict basis pair from the finite
check does not suffice — a nonzero antisymmetric bilinear
defect can vanish on every other strict pair. The strict-pair
check cannot be thinned further. -/
theorem defect_strict_pair_omit_not_suffice {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι 𝕜 E') {i j : ι} (hij : i ≠ j)
    {e : E} (he : e ≠ 0) :
    ∃ D : E' → E' → E,
      (∀ p q : ι, (p ≠ i ∨ q ≠ j) → (p ≠ j ∨ q ≠ i) →
        D (b p : E') (b q : E') = 0)
        ∧ D (b i : E') (b j : E') ≠ 0 := by
  refine ⟨fun v w =>
    (b.repr v i * b.repr w j - b.repr v j * b.repr w i) • e, ?_, ?_⟩
  · intro p q hpq hqp
    have hcoord : ∀ a c : ι, b.repr (b a : E') c = if a = c then 1 else 0 := by
      intro a c
      rw [Module.Basis.repr_self, Finsupp.single_apply]
    show (b.repr (b p : E') i * b.repr (b q : E') j
        - b.repr (b p : E') j * b.repr (b q : E') i) • e = 0
    rw [hcoord p i, hcoord q j, hcoord p j, hcoord q i]
    by_cases hpi : p = i
    · have hqj : q ≠ j := by
        rcases hpq with h | h
        · exact absurd hpi h
        · exact h
      have hpj : p ≠ j := by rw [hpi]; exact hij
      simp [hpi, hqj, hij]
    · by_cases hpj : p = j
      · have hqi : q ≠ i := by
          rcases hqp with h | h
          · exact absurd hpj h
          · exact h
        simp [hpj, hqi, Ne.symm hij]
      · simp [hpi, hpj]
  · have hcoord : ∀ a c : ι, b.repr (b a : E') c = if a = c then 1 else 0 := by
      intro a c
      rw [Module.Basis.repr_self, Finsupp.single_apply]
    show (b.repr (b i : E') i * b.repr (b j : E') j
        - b.repr (b i : E') j * b.repr (b j : E') i) • e ≠ 0
    rw [hcoord i i, hcoord j j, hcoord i j, hcoord j i]
    simp [hij, Ne.symm hij, he]

end ThetLogos
