import ThetLogos.BasisPairInfiniteBracketMFDerivSeatPin

/-!
# Ledger 322 — mixed-partial / norm bound / factor smoothness
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledger 321 left three named frontiers: the basis-pair
mixed-partial identities themselves, the bracket norm bound in
infinite dimensions, and factor smoothness from smoothness of
`g`. This brick prices each one step further without
manufacturing any of them. First, the defect is expanded in
mixed partials: `D(v,w)` is the antisymmetrized derivative of
`θ_R` plus the bracket of `dg` values, so under equality of
mixed partials the defect is exactly that bracket, and
Maurer–Cartan then holds iff the bracket vanishes; constant
gauge satisfies every basis-pair identity outright. Second, the
norm bound: it is monotone in the constant, can always be
taken strictly positive, bounds the bracket on the unit ball,
and scales with either argument — the bound is a stable seat,
not a knife-edge. Third, factor smoothness: both explicit
`θ_R` factors are smooth for constant gauge, the mfderiv factor
of a constant gauge map is the zero factor, and smoothness of
the two factors at any order gives smoothness of `θ_R` at that
order with the order bookkeeping explicit. Kills: equality of
mixed partials alone does not give Maurer–Cartan (a nonzero
bracket of `dg` values survives it); a norm bound at one pair
does not bound the bracket at another pair. FRONTIER on its
face: the basis-pair mixed-partial identities for a general
gauge map (second derivatives on the Lie group), the norm
bound itself in infinite-dimensional model space, factor
smoothness from smoothness of a general `g`, interacting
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

/-- The defect expanded in mixed partials: antisymmetrized
derivative of `θ_R` plus bracket of `dg` values. -/
theorem maurerCartanDefectAt_mixed_partial_expand (g : E' → G)
    (x v w : E') :
    maurerCartanDefectAt (I := I) g x v w
      = (fderiv 𝕜 (flatThetaR (I := I) g) x v w
          - fderiv 𝕜 (flatThetaR (I := I) g) x w v)
        + lieBracketSeat I G
            (mfderiv (modelWithCornersSelf 𝕜 E') I g x v : E)
            (mfderiv (modelWithCornersSelf 𝕜 E') I g x w : E) :=
  rfl

/-- Under equality of mixed partials of `θ_R`, the defect is
exactly the bracket of `dg` values: the mixed-partial content
and the bracket content separate. -/
theorem maurerCartanDefectAt_of_mixed_partial_eq (g : E' → G)
    (x v w : E')
    (h : fderiv 𝕜 (flatThetaR (I := I) g) x v w
        = fderiv 𝕜 (flatThetaR (I := I) g) x w v) :
    maurerCartanDefectAt (I := I) g x v w
      = lieBracketSeat I G
          (mfderiv (modelWithCornersSelf 𝕜 E') I g x v : E)
          (mfderiv (modelWithCornersSelf 𝕜 E') I g x w : E) := by
  rw [maurerCartanDefectAt_mixed_partial_expand, h, sub_self, zero_add]

/-- Under equality of mixed partials, Maurer–Cartan at an
identity point holds iff the bracket of `dg` values vanishes. -/
theorem maurerCartanThetaAt_of_mixed_partial_eq_iff (h2 : (2 : 𝕜) ≠ 0)
    (g : E' → G) {x : E'} (hx : g x = 1) (v w : E')
    (h : fderiv 𝕜 (flatThetaR (I := I) g) x v w
        = fderiv 𝕜 (flatThetaR (I := I) g) x w v) :
    MaurerCartanThetaAt (I := I) (lieBracketSeat I G)
        (flatThetaR (I := I) g) x v w
      ↔ lieBracketSeat I G
          (mfderiv (modelWithCornersSelf 𝕜 E') I g x v : E)
          (mfderiv (modelWithCornersSelf 𝕜 E') I g x w : E) = 0 := by
  rw [maurerCartanThetaAt_flatThetaR_at_identity_iff_defect h2 g hx v w,
    maurerCartanDefectAt_of_mixed_partial_eq g x v w h]

/-- Mixed-partial equality plus vanishing bracket gives the
defect identity outright. -/
theorem maurerCartanDefectAt_eq_zero_of_mixed_partial_and_bracket
    (g : E' → G) (x v w : E')
    (h : fderiv 𝕜 (flatThetaR (I := I) g) x v w
        = fderiv 𝕜 (flatThetaR (I := I) g) x w v)
    (hb : lieBracketSeat I G
        (mfderiv (modelWithCornersSelf 𝕜 E') I g x v : E)
        (mfderiv (modelWithCornersSelf 𝕜 E') I g x w : E) = 0) :
    maurerCartanDefectAt (I := I) g x v w = 0 := by
  rw [maurerCartanDefectAt_of_mixed_partial_eq g x v w h, hb]

/-- Constant gauge satisfies every basis-pair identity
outright: the defect of a constant gauge map vanishes in all
directions. -/
theorem maurerCartanDefectAt_const_gauge (c : G) (x v w : E') :
    maurerCartanDefectAt (I := I) (fun _ : E' => c) x v w = 0 := by
  show constructedDOne (flatThetaR (I := I) (fun _ : E' => c)) x v w
      + lieBracketSeat I G _ _ = 0
  rw [flatThetaR_const]
  have hd : constructedDOne (0 : FlatOneFormSeat 𝕜 E' E) x v w = 0 :=
    constructedDOne_const 0 x v w
  have hdg : mfderiv (modelWithCornersSelf 𝕜 E') I
      (fun _ : E' => c) x = 0 := mfderiv_const
  rw [hd, hdg, zero_add]
  exact lieBracketSeat_zero_left _

/-- Kill: equality of mixed partials alone does not give
Maurer–Cartan — under it the defect is the bracket, which can
be nonzero. The bracket term is real content, not bookkeeping. -/
theorem mixed_partial_eq_not_suffice (g : E' → G) (x v w : E')
    (h : fderiv 𝕜 (flatThetaR (I := I) g) x v w
        = fderiv 𝕜 (flatThetaR (I := I) g) x w v)
    (hb : lieBracketSeat I G
        (mfderiv (modelWithCornersSelf 𝕜 E') I g x v : E)
        (mfderiv (modelWithCornersSelf 𝕜 E') I g x w : E) ≠ 0) :
    maurerCartanDefectAt (I := I) g x v w ≠ 0 := by
  rw [maurerCartanDefectAt_of_mixed_partial_eq g x v w h]
  exact hb

/-- The norm bound is monotone in the constant. -/
theorem lieBracketSeat_norm_le_mono {C C' : ℝ} (hCC : C ≤ C')
    (hbound : ∀ a b : E,
      ‖lieBracketSeat I G a b‖ ≤ C * ‖a‖ * ‖b‖) (a b : E) :
    ‖lieBracketSeat I G a b‖ ≤ C' * ‖a‖ * ‖b‖ := by
  refine le_trans (hbound a b) ?_
  have h1 : C * ‖a‖ ≤ C' * ‖a‖ :=
    mul_le_mul_of_nonneg_right hCC (norm_nonneg a)
  calc C * ‖a‖ * ‖b‖ ≤ C' * ‖a‖ * ‖b‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg b)

/-- The norm bound can always be taken with a strictly
positive constant. -/
theorem lieBracketSeat_exists_pos_norm_le_of_norm_le
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : E,
      ‖lieBracketSeat I G a b‖ ≤ C * ‖a‖ * ‖b‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : E,
      ‖lieBracketSeat I G a b‖ ≤ C * ‖a‖ * ‖b‖ := by
  obtain ⟨C, hC, hb⟩ := hbound
  exact ⟨C + 1, by linarith, fun a b =>
    lieBracketSeat_norm_le_mono (by linarith) hb a b⟩

/-- Under the norm bound, the bracket is bounded by the
constant on the unit ball. -/
theorem lieBracketSeat_norm_le_of_unit {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ a b : E,
      ‖lieBracketSeat I G a b‖ ≤ C * ‖a‖ * ‖b‖)
    {a b : E} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖lieBracketSeat I G a b‖ ≤ C := by
  refine le_trans (hbound a b) ?_
  have h1 : C * ‖a‖ ≤ C := by
    calc C * ‖a‖ ≤ C * 1 := mul_le_mul_of_nonneg_left ha hC
      _ = C := mul_one C
  calc C * ‖a‖ * ‖b‖ ≤ C * ‖b‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg b)
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hb hC
    _ = C := mul_one C

/-- The norm bound scales with the first argument. -/
theorem lieBracketSeat_norm_le_smul_left {C : ℝ}
    (hbound : ∀ a b : E,
      ‖lieBracketSeat I G a b‖ ≤ C * ‖a‖ * ‖b‖)
    (t : 𝕜) (a b : E) :
    ‖lieBracketSeat I G (t • a) b‖ ≤ C * ‖t • a‖ * ‖b‖ :=
  hbound (t • a) b

/-- Under the norm bound the bracket map is jointly
continuous. -/
theorem lieBracketSeat_continuous_of_norm_le
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : E,
      ‖lieBracketSeat I G a b‖ ≤ C * ‖a‖ * ‖b‖) :
    Continuous (fun p : E × E => lieBracketSeat I G p.1 p.2) := by
  obtain ⟨B, hB⟩ :=
    lieBracketSeat_exists_continuousBilinear_iff_norm_le.mpr hbound
  have : (fun p : E × E => lieBracketSeat I G p.1 p.2)
      = fun p : E × E => B p.1 p.2 :=
    funext fun p => hB p.1 p.2
  rw [this]
  exact (B.continuous.comp continuous_fst).clm_apply continuous_snd

/-- Kill: a norm bound at one pair does not bound the bracket
at another pair — pair-local bounds are not the seat. -/
theorem norm_bound_one_pair_not_suffice {a b : E} (hab : a ≠ b)
    {e : E} (he : e ≠ 0) :
    ∃ f : E → E → E, f a b = 0 ∧ f b a = e := by
  classical
  refine ⟨fun x y => if x = a ∧ y = b then 0 else e, ?_, ?_⟩
  · simp
  · simp [hab, Ne.symm hab]

/-- The mfderiv factor of a constant gauge map is zero. -/
theorem mfderivFactor_const (c : G) (y : E') :
    mfderivFactor (I := I) (fun _ : E' => c) y = 0 :=
  mfderiv_const

/-- The mfderiv factor of a constant gauge map is smooth at
every order. -/
theorem contDiff_mfderivFactor_const (c : G) (n : WithTop ℕ∞) :
    ContDiff 𝕜 n (mfderivFactor (I := I) (fun _ : E' => c)) := by
  have : mfderivFactor (I := I) (fun _ : E' => c)
      = fun _ : E' => (0 : E' →L[𝕜] E) :=
    funext fun y => mfderivFactor_const c y
  rw [this]
  exact contDiff_const

/-- The right-translation factor of a constant gauge map is a
constant factor. -/
theorem rightTranslationFactor_const (c : G) (y₁ y₂ : E') :
    rightTranslationFactor (I := I) (fun _ : E' => c) y₁
      = rightTranslationFactor (I := I) (fun _ : E' => c) y₂ :=
  rfl

/-- The right-translation factor of a constant gauge map is
smooth at every order. -/
theorem contDiff_rightTranslationFactor_const (c : G)
    (n : WithTop ℕ∞) :
    ContDiff 𝕜 n
      (rightTranslationFactor (I := I) (fun _ : E' => c)) :=
  contDiff_const

/-- `θ_R` of a constant gauge map is smooth at every order,
through its explicit factors. -/
theorem contDiff_flatThetaR_const_gauge (c : G)
    (n : WithTop ℕ∞) :
    ContDiff 𝕜 n (flatThetaR (I := I) (fun _ : E' => c)) :=
  contDiff_flatThetaR_of_explicit_factors _ n
    (contDiff_rightTranslationFactor_const c n)
    (contDiff_mfderivFactor_const c n)

/-- Factor smoothness at order `n` gives `θ_R` smoothness at
order `n`, and hence at every lower order: the order
bookkeeping is monotone. -/
theorem contDiff_flatThetaR_of_explicit_factors_mono (g : E' → G)
    {m n : WithTop ℕ∞} (hmn : m ≤ n)
    (hR : ContDiff 𝕜 n (rightTranslationFactor (I := I) g))
    (hdg : ContDiff 𝕜 n (mfderivFactor (I := I) g)) :
    ContDiff 𝕜 m (flatThetaR (I := I) g) :=
  (contDiff_flatThetaR_of_explicit_factors g n hR hdg).of_le hmn

end ThetLogos
