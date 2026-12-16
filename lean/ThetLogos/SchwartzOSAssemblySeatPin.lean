import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import ThetLogos.TestFunctionClusteringAssemblySeatPin

/-!
# Ledger 344 — Schwartz OS assembly
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledger 343 named Schwartz OS assembly as frontier: smeared
clustering was proved for integrable real test functions, not
for Schwartz test functions with the Osterwalder--Schrader
clauses assembled on one face. This brick assembles, at the
countable-mode spectral seat of ledgers 338--343, fence on
its face:

* E0 temperedness priced: a real Schwartz test function is
  integrable, its L1 mass is bounded by an explicit constant
  times two Schwartz seminorms, and the smeared two-point
  form is bounded by a constant times the product of the
  seminorm masses -- a tempered bilinear form.
* Bilinearity: zero, additivity and homogeneity in each
  Schwartz argument, through the product-space (Fubini)
  representation of the smeared form; the continuum kernel
  is measurable on spacetime pairs (a tsum of continuous
  mode terms).
* E3 symmetry at the two-point seat: the smeared form is
  symmetric in its two Schwartz arguments.
* E2 reflection positivity at the two-point seat: for a
  Schwartz test function supported in positive time, the
  reflected smeared form is nonnegative -- a limit of finite
  partial reflected forms, each a sum over modes of
  nonnegative weights times squared cosine/sine features.
* E4 clustering: time-separated supports and the time-shift
  assembly of ledger 343, now for Schwartz test functions,
  uniform in the finite-mode truncation, epsilon form and
  Wick defect included.
* Kills at full volume: Euclidean covariance is NOT bought
  -- the single-mode rotation witness of ledger 338 stands,
  so E1 fails at this seat; the constant test function is
  not Schwartz-admissible (not integrable, ledger 343); a
  constant kernel does not cluster smeared (ledger 343).

FENCE ON ITS FACE: two-point seat only, real Schwartz test
functions, countable-mode spectral kernel. No n-point
Schwinger distributions assembled, no OS bundle inhabited,
no interacting field, no represented-theory mass gap, NOT
continuum QFT/Yang--Mills/Clay.
FRONTIER: n-point Schwartz Schwinger assembly, profile
general-position RP, interacting continuum construction.
-/
open MeasureTheory Filter Topology
open scoped SchwartzMap
namespace ThetLogos

/-! ## Schwartz test functions and seminorm mass -/

/-- Real Schwartz test function on spacetime. -/
abbrev SchwartzTest4 := 𝓢(Fin 4 → ℝ, ℝ)

/-- Seminorm mass pricing the L1 mass: the two seminorms
appearing in Mathlib's temperate-growth integral bound. -/
noncomputable def schwartzSeminormMass (f : SchwartzTest4) : ℝ :=
  SchwartzMap.seminorm ℝ 0 0 f
    + SchwartzMap.seminorm ℝ
        ((volume : Measure (Fin 4 → ℝ)).integrablePower) 0 f

/-- The temperate-growth constant for spacetime volume. -/
noncomputable def schwartzTemperateConstant : ℝ :=
  2 ^ ((volume : Measure (Fin 4 → ℝ)).integrablePower)
    * ∫ x : Fin 4 → ℝ,
        (1 + ‖x‖) ^ (-(((volume : Measure (Fin 4 → ℝ)).integrablePower) : ℝ))

theorem schwartz_integrable (f : SchwartzTest4) :
    Integrable (fun x => f x) :=
  f.integrable

theorem schwartz_continuous (f : SchwartzTest4) :
    Continuous (fun x => f x) :=
  f.continuous

theorem schwartz_smooth (f : SchwartzTest4) (n : ℕ) :
    ContDiff ℝ n (fun x => f x) :=
  f.smooth n

theorem schwartz_norm_le_seminorm (f : SchwartzTest4)
    (x : Fin 4 → ℝ) :
    ‖f x‖ ≤ SchwartzMap.seminorm ℝ 0 0 f := by
  have h := SchwartzMap.le_seminorm ℝ 0 0 f x
  simpa using h

theorem schwartz_pow_norm_le_seminorm (f : SchwartzTest4)
    (k : ℕ) (x : Fin 4 → ℝ) :
    ‖x‖ ^ k * ‖f x‖
      ≤ SchwartzMap.seminorm ℝ k 0 f := by
  have h := SchwartzMap.le_seminorm ℝ k 0 f x
  simpa using h

theorem schwartzSeminormMass_nonneg (f : SchwartzTest4) :
    0 ≤ schwartzSeminormMass f :=
  add_nonneg (apply_nonneg _ f) (apply_nonneg _ f)

theorem schwartzTemperateConstant_nonneg :
    0 ≤ schwartzTemperateConstant := by
  unfold schwartzTemperateConstant
  apply mul_nonneg (by positivity)
  apply integral_nonneg
  intro x
  positivity

/-- **E0 price.** The L1 mass of a Schwartz test function
is bounded by the temperate constant times its seminorm
mass. -/
theorem schwartz_testL1_le (f : SchwartzTest4) :
    testL1 (fun x => f x)
      ≤ schwartzTemperateConstant
        * schwartzSeminormMass f := by
  have h := SchwartzMap.integral_pow_mul_iteratedFDeriv_le
    ℝ (volume : Measure (Fin 4 → ℝ)) f 0 0
  simpa [testL1, schwartzTemperateConstant,
    schwartzSeminormMass, Real.norm_eq_abs] using h

/-! ## The smeared two-point form at the Schwartz seat -/

/-- Two-point form of the continuum spectral kernel smeared
against Schwartz test functions. -/
noncomputable def schwartzSmeared (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (f g : SchwartzTest4) : ℝ :=
  smearedTwoPoint (continuumModeKernel w k)
    (fun x => f x) (fun y => g y)

theorem schwartzSmeared_abs_le_testL1 {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (f g : SchwartzTest4) :
    |schwartzSmeared w k f g|
      ≤ testL1 (fun x => f x) * testL1 (fun y => g y)
        * (∑' m, continuumModeWeight w k m) :=
  smearedTwoPoint_abs_le _ (schwartz_integrable f)
    (schwartz_integrable g)
    (continuumModeWeight_tsum_nonneg hw k)
    (fun x y _ _ => continuumModeKernel_abs_le hw k hsum x y)

/-- **E0 temperedness, assembled.** The smeared two-point
form is a tempered bilinear form: one constant prices it
by the seminorm masses of both arguments. -/
theorem schwartzSmeared_tempered {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f g : SchwartzTest4,
      |schwartzSmeared w k f g|
        ≤ C * schwartzSeminormMass f
          * schwartzSeminormMass g := by
  refine ⟨schwartzTemperateConstant
      * schwartzTemperateConstant
      * (∑' m, continuumModeWeight w k m),
    mul_nonneg (mul_nonneg schwartzTemperateConstant_nonneg
      schwartzTemperateConstant_nonneg)
      (continuumModeWeight_tsum_nonneg hw k), fun f g => ?_⟩
  refine le_trans (schwartzSmeared_abs_le_testL1 hw k hsum f g) ?_
  have hW := continuumModeWeight_tsum_nonneg hw k
  have hf := schwartz_testL1_le f
  have hg := schwartz_testL1_le g
  have hf0 : 0 ≤ testL1 (fun x => f x) := testL1_nonneg _
  have hC := schwartzTemperateConstant_nonneg
  have hm := schwartzSeminormMass_nonneg f
  calc testL1 (fun x => f x) * testL1 (fun y => g y)
        * (∑' m, continuumModeWeight w k m)
      ≤ (schwartzTemperateConstant
          * schwartzSeminormMass f)
        * (schwartzTemperateConstant
          * schwartzSeminormMass g)
        * (∑' m, continuumModeWeight w k m) := by
        apply mul_le_mul_of_nonneg_right _ hW
        exact mul_le_mul hf hg (testL1_nonneg _)
          (mul_nonneg hC hm)
    _ = schwartzTemperateConstant
          * schwartzTemperateConstant
          * (∑' m, continuumModeWeight w k m)
          * schwartzSeminormMass f
          * schwartzSeminormMass g := by ring

theorem schwartzSmeared_zero_left {w : ℕ → ℝ}
    (k : ℕ → Fin 3 → ℝ) (g : SchwartzTest4) :
    schwartzSmeared w k 0 g = 0 := by
  unfold schwartzSmeared
  simp [smearedTwoPoint]

theorem schwartzSmeared_zero_right {w : ℕ → ℝ}
    (k : ℕ → Fin 3 → ℝ) (f : SchwartzTest4) :
    schwartzSmeared w k f 0 = 0 := by
  unfold schwartzSmeared
  simp [smearedTwoPoint]

theorem schwartzSmeared_smul_left {w : ℕ → ℝ}
    (k : ℕ → Fin 3 → ℝ) (c : ℝ)
    (f g : SchwartzTest4) :
    schwartzSmeared w k (c • f) g
      = c * schwartzSmeared w k f g := by
  unfold schwartzSmeared
  rw [← smearedTwoPoint_smul_left]
  rfl

theorem schwartzSmeared_smul_right {w : ℕ → ℝ}
    (k : ℕ → Fin 3 → ℝ) (c : ℝ)
    (f g : SchwartzTest4) :
    schwartzSmeared w k f (c • g)
      = c * schwartzSmeared w k f g := by
  unfold schwartzSmeared
  rw [← smearedTwoPoint_smul_right]
  rfl


/-! ## Measurability and the Fubini representation -/

theorem continuumModeTerm_continuous_pair (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (m : ℕ) :
    Continuous (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
      continuumModeTerm w k m p.1 p.2) := by
  unfold continuumModeTerm spectralModePhase spatialPart
  apply Continuous.mul
  · apply Continuous.mul continuous_const
    apply Real.continuous_cos.comp
    apply Continuous.sub
    · exact continuous_finsetSum _ fun c _ =>
        continuous_const.mul
          ((continuous_apply c.succ).comp continuous_fst)
    · exact continuous_finsetSum _ fun c _ =>
        continuous_const.mul
          ((continuous_apply c.succ).comp continuous_snd)
  · apply Real.continuous_exp.comp
    apply Continuous.mul continuous_const
    exact continuous_abs.comp
      (((continuous_apply 0).comp continuous_fst).sub
        ((continuous_apply 0).comp continuous_snd))

theorem continuumModeKernel_measurable_pair (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) :
    Measurable (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
      continuumModeKernel w k p.1 p.2) := by
  unfold continuumModeKernel
  exact Measurable.tsum fun m =>
    (continuumModeTerm_continuous_pair w k m).measurable

/-- Product-space integrability of a bounded measurable
kernel smeared against Schwartz test functions. -/
theorem integrable_prod_smeared
    {K : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ}
    (hKmeas : Measurable (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
      K p.1 p.2))
    {B : ℝ} (hK : ∀ x y, |K x y| ≤ B)
    (f g : SchwartzTest4) :
    Integrable (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
      f p.1 * g p.2 * K p.1 p.2)
      ((volume : Measure (Fin 4 → ℝ)).prod volume) := by
  have hB : 0 ≤ B :=
    le_trans (abs_nonneg _) (hK 0 0)
  have hprod : Integrable
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
        (B * |f p.1|) * |g p.2|)
      ((volume : Measure (Fin 4 → ℝ)).prod volume) :=
    ((schwartz_integrable f).abs.const_mul B).mul_prod
      (schwartz_integrable g).abs
  refine hprod.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
  · have hmeas : Measurable
        (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
          f p.1 * g p.2 * K p.1 p.2) :=
      ((f.continuous.comp continuous_fst).measurable.mul
        (g.continuous.comp continuous_snd).measurable).mul
        hKmeas
    exact hmeas.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |f p.1| * |g p.2| * |K p.1 p.2|
        ≤ |f p.1| * |g p.2| * B :=
          mul_le_mul_of_nonneg_left (hK p.1 p.2)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = B * |f p.1| * |g p.2| := by ring

/-- Fubini representation of the smeared form. -/
theorem smearedTwoPoint_eq_integral_prod
    {K : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ}
    (hKmeas : Measurable (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
      K p.1 p.2))
    {B : ℝ} (hK : ∀ x y, |K x y| ≤ B)
    (f g : SchwartzTest4) :
    smearedTwoPoint K (fun x => f x) (fun y => g y)
      = ∫ p : (Fin 4 → ℝ) × (Fin 4 → ℝ),
          f p.1 * g p.2 * K p.1 p.2
          ∂((volume : Measure (Fin 4 → ℝ)).prod volume) :=
  integral_integral (μ := (volume : Measure (Fin 4 → ℝ)))
    (ν := (volume : Measure (Fin 4 → ℝ)))
    (f := fun x y => f x * g y * K x y)
    (integrable_prod_smeared hKmeas hK f g)

theorem schwartzSmeared_add_left {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (f₁ f₂ g : SchwartzTest4) :
    schwartzSmeared w k (f₁ + f₂) g
      = schwartzSmeared w k f₁ g
        + schwartzSmeared w k f₂ g := by
  have hmeas := continuumModeKernel_measurable_pair w k
  have hbound : ∀ x y,
      |continuumModeKernel w k x y|
        ≤ ∑' m, continuumModeWeight w k m :=
    fun x y => continuumModeKernel_abs_le hw k hsum x y
  unfold schwartzSmeared
  rw [smearedTwoPoint_eq_integral_prod hmeas hbound,
    smearedTwoPoint_eq_integral_prod hmeas hbound,
    smearedTwoPoint_eq_integral_prod hmeas hbound,
    ← integral_add
      (integrable_prod_smeared hmeas hbound f₁ g)
      (integrable_prod_smeared hmeas hbound f₂ g)]
  apply integral_congr_ae
  filter_upwards with p
  simp [add_mul]

theorem schwartzSmeared_add_right {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (f g₁ g₂ : SchwartzTest4) :
    schwartzSmeared w k f (g₁ + g₂)
      = schwartzSmeared w k f g₁
        + schwartzSmeared w k f g₂ := by
  have hmeas := continuumModeKernel_measurable_pair w k
  have hbound : ∀ x y,
      |continuumModeKernel w k x y|
        ≤ ∑' m, continuumModeWeight w k m :=
    fun x y => continuumModeKernel_abs_le hw k hsum x y
  unfold schwartzSmeared
  rw [smearedTwoPoint_eq_integral_prod hmeas hbound,
    smearedTwoPoint_eq_integral_prod hmeas hbound,
    smearedTwoPoint_eq_integral_prod hmeas hbound,
    ← integral_add
      (integrable_prod_smeared hmeas hbound f g₁)
      (integrable_prod_smeared hmeas hbound f g₂)]
  apply integral_congr_ae
  filter_upwards with p
  simp [mul_add]
  ring

/-- **E3 symmetry at the two-point seat.** -/
theorem schwartzSmeared_symm {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (f g : SchwartzTest4) :
    schwartzSmeared w k f g = schwartzSmeared w k g f := by
  have hmeas := continuumModeKernel_measurable_pair w k
  have hbound : ∀ x y,
      |continuumModeKernel w k x y|
        ≤ ∑' m, continuumModeWeight w k m :=
    fun x y => continuumModeKernel_abs_le hw k hsum x y
  unfold schwartzSmeared smearedTwoPoint
  rw [integral_integral_swap
    (μ := (volume : Measure (Fin 4 → ℝ)))
    (ν := (volume : Measure (Fin 4 → ℝ)))
    (f := fun x y => f x * g y
      * continuumModeKernel w k x y)
    (integrable_prod_smeared hmeas hbound f g)]
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with x
  rw [continuumModeKernel_symm]
  ring


/-! ## E2 reflection positivity at the Schwartz seat -/

theorem continuous_reflPoint :
    Continuous (fun x : Fin 4 → ℝ => reflPoint x) := by
  apply continuous_pi
  intro c
  by_cases hc : c = 0
  · simp only [reflPoint, hc, if_true]
    exact (continuous_apply 0).neg
  · simp only [reflPoint, hc, if_false]
    exact continuous_apply c

/-- Reflected smeared form of a Schwartz test function. -/
noncomputable def schwartzReflectedForm (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (f : SchwartzTest4) : ℝ :=
  smearedTwoPoint
    (fun x y => continuumModeKernel w k (reflPoint x) y)
    (fun x => f x) (fun y => f y)

/-- One mode's reflected contribution factorises into
cosine and sine features on positive-time support. -/
theorem reflected_mode_factor {w : ℕ → ℝ}
    (k : ℕ → Fin 3 → ℝ) (m : ℕ)
    {x y : Fin 4 → ℝ} (hx : 0 < x 0) (hy : 0 < y 0) :
    continuumModeTerm w k m (reflPoint x) y
      = continuumModeWeight w k m
        * ((Real.exp (-modeOmega (k m) * x 0)
              * Real.cos (spectralModePhase (k m) x))
            * (Real.exp (-modeOmega (k m) * y 0)
              * Real.cos (spectralModePhase (k m) y))
          + (Real.exp (-modeOmega (k m) * x 0)
              * Real.sin (spectralModePhase (k m) x))
            * (Real.exp (-modeOmega (k m) * y 0)
              * Real.sin (spectralModePhase (k m) y))) := by
  unfold continuumModeTerm continuumModeWeight
  have hrefl0 : reflPoint x 0 = -x 0 := by
    simp [reflPoint]
  rw [spectralModePhase_reflPoint, hrefl0,
    Real.cos_sub]
  have habs : |(-x 0) - y 0| = x 0 + y 0 := by
    rw [show (-x 0) - y 0 = -(x 0 + y 0) by ring,
      abs_neg, abs_of_nonneg (by linarith)]
  rw [habs, show -modeOmega (k m) * (x 0 + y 0)
      = (-modeOmega (k m) * x 0)
        + (-modeOmega (k m) * y 0) by ring,
    Real.exp_add]
  ring

theorem integrable_schwartz_feature (f : SchwartzTest4)
    (a : (Fin 4 → ℝ) → ℝ)
    (ha : Continuous (fun x => a x))
    (hbound : ∀ x, f x ≠ 0 → |a x| ≤ 1) :
    Integrable (fun x => f x * a x) := by
  refine (schwartz_integrable f).abs.mono' ?_
    (Filter.Eventually.of_forall fun x => ?_)
  · exact (f.continuous.mul ha).measurable.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    by_cases hx : f x = 0
    · simp [hx]
    · exact mul_le_of_le_one_right (abs_nonneg _)
        (hbound x hx)

/-- Finite partial reflected form is nonnegative: a sum
over modes of nonnegative weights times squared features. -/
theorem partial_reflected_smeared_nonneg {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ) (N : ℕ)
    (f : SchwartzTest4)
    (hf : ∀ x, f x ≠ 0 → 0 < x 0) :
    0 ≤ smearedTwoPoint
      (fun x y => spectralBesselKernel
        (fun m : Fin N => w m) (fun m : Fin N => k m)
        (reflPoint x) y)
      (fun x => f x) (fun y => f y) := by
  have hmeas : Measurable
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
        spectralBesselKernel (fun m : Fin N => w m)
          (fun m : Fin N => k m) (reflPoint p.1) p.2) := by
    unfold spectralBesselKernel
    apply Finset.measurable_sum
    intro m _
    exact ((continuumModeTerm_continuous_pair w k m).comp
      ((continuous_reflPoint.comp continuous_fst).prodMk
        continuous_snd)).measurable
  have hbound : ∀ x y,
      |spectralBesselKernel (fun m : Fin N => w m)
          (fun m : Fin N => k m) (reflPoint x) y|
        ≤ ∑ m : Fin N, continuumModeWeight w k m := by
    intro x y
    refine le_trans (spectralBesselKernel_abs_le _ _ _ _) ?_
    refine Finset.sum_le_sum fun m _ => ?_
    unfold continuumModeWeight
    rw [abs_of_nonneg (hw m)]
  rw [smearedTwoPoint_eq_integral_prod hmeas hbound]
  have hmode : ∀ m : Fin N,
      Integrable (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
        f p.1 * f p.2
          * continuumModeTerm w k m (reflPoint p.1) p.2)
        ((volume : Measure (Fin 4 → ℝ)).prod volume) := by
    intro m
    refine integrable_prod_smeared
      (K := fun x y => continuumModeTerm w k m (reflPoint x) y)
      (B := continuumModeWeight w k m)
      ?_ ?_ f f
    · exact ((continuumModeTerm_continuous_pair w k m).comp
        ((continuous_reflPoint.comp continuous_fst).prodMk
          continuous_snd)).measurable
    · intro x y
      exact continuumModeTerm_abs_le hw k m _ _
  have hexpand : (∫ p : (Fin 4 → ℝ) × (Fin 4 → ℝ),
        f p.1 * f p.2
          * spectralBesselKernel (fun m : Fin N => w m)
            (fun m : Fin N => k m) (reflPoint p.1) p.2
        ∂((volume : Measure (Fin 4 → ℝ)).prod volume))
      = ∑ m : Fin N, ∫ p : (Fin 4 → ℝ) × (Fin 4 → ℝ),
          f p.1 * f p.2
            * continuumModeTerm w k m (reflPoint p.1) p.2
          ∂((volume : Measure (Fin 4 → ℝ)).prod volume) := by
    have hcongr : (∫ p : (Fin 4 → ℝ) × (Fin 4 → ℝ),
          f p.1 * f p.2
            * spectralBesselKernel (fun m : Fin N => w m)
              (fun m : Fin N => k m) (reflPoint p.1) p.2
          ∂((volume : Measure (Fin 4 → ℝ)).prod volume))
        = ∫ p : (Fin 4 → ℝ) × (Fin 4 → ℝ),
            ∑ m : Fin N, f p.1 * f p.2
              * continuumModeTerm w k m (reflPoint p.1) p.2
            ∂((volume : Measure (Fin 4 → ℝ)).prod volume) := by
      apply integral_congr_ae
      filter_upwards with p
      unfold spectralBesselKernel continuumModeTerm
      rw [Finset.mul_sum]
    rw [hcongr, integral_finsetSum _ (fun m _ => hmode m)]
  rw [hexpand]
  apply Finset.sum_nonneg
  intro m _
  -- one mode: weight times sum of two squares
  have hphase_cont : Continuous
      (fun x : Fin 4 → ℝ => spectralModePhase (k m) x) := by
    unfold spectralModePhase spatialPart
    exact continuous_finsetSum _ fun c _ =>
      continuous_const.mul (continuous_apply c.succ)
  have hfeat : ∀ trig : ℝ → ℝ, Continuous trig →
      (∀ t, |trig t| ≤ 1) →
      Integrable (fun x => f x
        * (Real.exp (-modeOmega (k m) * x 0)
          * trig (spectralModePhase (k m) x))) := by
    intro trig htrig htrigbound
    refine integrable_schwartz_feature f _ ?_ ?_
    · exact (Real.continuous_exp.comp
        (continuous_const.mul (continuous_apply 0))).mul
        (htrig.comp hphase_cont)
    · intro x hx
      have hx0 := hf x hx
      rw [abs_mul]
      refine mul_le_one₀ ?_ (abs_nonneg _) (htrigbound _)
      rw [abs_of_nonneg (Real.exp_nonneg _)]
      apply Real.exp_le_one_iff.mpr
      have hnn : 0 ≤ modeOmega (k m) * x 0 :=
        mul_nonneg (le_of_lt (modeOmega_pos _)) (le_of_lt hx0)
      linarith
  have hcosInt := hfeat Real.cos Real.continuous_cos
    Real.abs_cos_le_one
  have hsinInt := hfeat Real.sin Real.continuous_sin
    Real.abs_sin_le_one
  have hpoint : ∀ p : (Fin 4 → ℝ) × (Fin 4 → ℝ),
      f p.1 * f p.2
          * continuumModeTerm w k m (reflPoint p.1) p.2
        = continuumModeWeight w k m
          * ((f p.1 * (Real.exp (-modeOmega (k m) * p.1 0)
                * Real.cos (spectralModePhase (k m) p.1)))
              * (f p.2 * (Real.exp (-modeOmega (k m) * p.2 0)
                * Real.cos (spectralModePhase (k m) p.2)))
            + (f p.1 * (Real.exp (-modeOmega (k m) * p.1 0)
                * Real.sin (spectralModePhase (k m) p.1)))
              * (f p.2 * (Real.exp (-modeOmega (k m) * p.2 0)
                * Real.sin (spectralModePhase (k m) p.2)))) := by
    intro p
    by_cases h1 : f p.1 = 0
    · simp [h1]
    by_cases h2 : f p.2 = 0
    · simp [h2]
    rw [reflected_mode_factor k m (hf p.1 h1) (hf p.2 h2)]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint),
    integral_const_mul,
    integral_add (hcosInt.mul_prod hcosInt)
      (hsinInt.mul_prod hsinInt),
    integral_prod_mul (μ := (volume : Measure (Fin 4 → ℝ)))
      (ν := (volume : Measure (Fin 4 → ℝ)))
      (f := fun x => f x * (Real.exp (-modeOmega (k m) * x 0)
        * Real.cos (spectralModePhase (k m) x)))
      (g := fun y => f y * (Real.exp (-modeOmega (k m) * y 0)
        * Real.cos (spectralModePhase (k m) y))),
    integral_prod_mul (μ := (volume : Measure (Fin 4 → ℝ)))
      (ν := (volume : Measure (Fin 4 → ℝ)))
      (f := fun x => f x * (Real.exp (-modeOmega (k m) * x 0)
        * Real.sin (spectralModePhase (k m) x)))
      (g := fun y => f y * (Real.exp (-modeOmega (k m) * y 0)
        * Real.sin (spectralModePhase (k m) y)))]
  apply mul_nonneg (continuumModeWeight_nonneg hw k m)
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- **E2 reflection positivity at the Schwartz seat.** -/
theorem schwartzReflectedForm_nonneg {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (f : SchwartzTest4)
    (hf : ∀ x, f x ≠ 0 → 0 < x 0) :
    0 ≤ schwartzReflectedForm w k f := by
  have hmeasCont : Measurable
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
        continuumModeKernel w k (reflPoint p.1) p.2) := by
    have h := (continuumModeKernel_measurable_pair w k).comp
      ((continuous_reflPoint.comp continuous_fst).measurable.prodMk measurable_snd)
    exact h
  have hboundCont : ∀ x y,
      |continuumModeKernel w k (reflPoint x) y|
        ≤ ∑' m, continuumModeWeight w k m :=
    fun x y => continuumModeKernel_abs_le hw k hsum _ _
  have hlim : Tendsto (fun N : ℕ =>
      smearedTwoPoint
        (fun x y => spectralBesselKernel
          (fun m : Fin N => w m) (fun m : Fin N => k m)
          (reflPoint x) y)
        (fun x => f x) (fun y => f y))
      atTop (nhds (schwartzReflectedForm w k f)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero_norm (a := fun N : ℕ =>
      testL1 (fun x => f x) * testL1 (fun y => f y)
        * (∑' m, continuumModeWeight w k (m + N))) ?_ ?_
    · intro N
      have hmeasPart : Measurable
          (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
            spectralBesselKernel (fun m : Fin N => w m)
              (fun m : Fin N => k m) (reflPoint p.1) p.2) := by
        unfold spectralBesselKernel
        apply Finset.measurable_sum
        intro m _
        exact ((continuumModeTerm_continuous_pair w k m).comp
          ((continuous_reflPoint.comp continuous_fst).prodMk
            continuous_snd)).measurable
      have hboundPart : ∀ x y,
          |spectralBesselKernel (fun m : Fin N => w m)
              (fun m : Fin N => k m) (reflPoint x) y|
            ≤ ∑ m : Fin N, continuumModeWeight w k m := by
        intro x y
        refine le_trans (spectralBesselKernel_abs_le _ _ _ _) ?_
        refine Finset.sum_le_sum fun m _ => ?_
        unfold continuumModeWeight
        rw [abs_of_nonneg (hw m)]
      have hboundDiff : ∀ x y,
          |continuumModeKernel w k (reflPoint x) y
            - spectralBesselKernel (fun m : Fin N => w m)
              (fun m : Fin N => k m) (reflPoint x) y|
            ≤ ∑' m, continuumModeWeight w k (m + N) :=
        fun x y =>
          continuumModeKernel_sub_partial_abs_le hw k hsum N _ _
      have hdiff : schwartzReflectedForm w k f
          - smearedTwoPoint
            (fun x y => spectralBesselKernel
              (fun m : Fin N => w m) (fun m : Fin N => k m)
              (reflPoint x) y)
            (fun x => f x) (fun y => f y)
          = smearedTwoPoint
            (fun x y => continuumModeKernel w k (reflPoint x) y
              - spectralBesselKernel
                (fun m : Fin N => w m) (fun m : Fin N => k m)
                (reflPoint x) y)
            (fun x => f x) (fun y => f y) := by
        unfold schwartzReflectedForm
        rw [smearedTwoPoint_eq_integral_prod hmeasCont
            hboundCont,
          smearedTwoPoint_eq_integral_prod hmeasPart hboundPart,
          smearedTwoPoint_eq_integral_prod
            (hmeasCont.sub hmeasPart) hboundDiff,
          ← integral_sub
            (integrable_prod_smeared hmeasCont hboundCont f f)
            (integrable_prod_smeared hmeasPart hboundPart f f)]
        apply integral_congr_ae
        filter_upwards with p
        ring
      rw [Real.norm_eq_abs, dist_eq_norm, Real.norm_eq_abs,
        abs_sub_comm,
        show schwartzReflectedForm w k f
            - smearedTwoPoint
              (fun x y => spectralBesselKernel
                (fun m : Fin N => w m) (fun m : Fin N => k m)
                (reflPoint x) y)
              (fun x => f x) (fun y => f y)
          = smearedTwoPoint
            (fun x y => continuumModeKernel w k (reflPoint x) y
              - spectralBesselKernel
                (fun m : Fin N => w m) (fun m : Fin N => k m)
                (reflPoint x) y)
            (fun x => f x) (fun y => f y) from hdiff, abs_abs]
      refine smearedTwoPoint_abs_le _
        (schwartz_integrable f) (schwartz_integrable f) ?_
        (fun x y _ _ => hboundDiff x y)
      exact tsum_nonneg fun m =>
        continuumModeWeight_nonneg hw k _
    · have htail := tendsto_tail_continuumModeWeight k hsum
      simpa using htail.const_mul
        (testL1 (fun x => f x) * testL1 (fun y => f y))
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall
    fun N => partial_reflected_smeared_nonneg hw k N f hf)


/-! ## E4 clustering at the Schwartz seat -/

theorem schwartzSmeared_separation_abs_le {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (f g : SchwartzTest4) {R : ℝ}
    (hsep : ∀ x y, f x ≠ 0 → g y ≠ 0 →
      R ≤ |x 0 - y 0|) :
    |schwartzSmeared w k f g|
      ≤ testL1 (fun x => f x) * testL1 (fun y => g y)
        * ((∑' m, continuumModeWeight w k m)
          * Real.exp (-R)) :=
  continuumSmeared_abs_le_of_separation hw k hsum
    (schwartz_integrable f) (schwartz_integrable g) hsep

theorem schwartz_partial_separation_abs_le {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k)) (N : ℕ)
    (f g : SchwartzTest4) {R : ℝ}
    (hsep : ∀ x y, f x ≠ 0 → g y ≠ 0 →
      R ≤ |x 0 - y 0|) :
    |smearedTwoPoint
        (fun u v => ∑ m ∈ Finset.range N,
          continuumModeTerm w k m u v)
        (fun x => f x) (fun y => g y)|
      ≤ testL1 (fun x => f x) * testL1 (fun y => g y)
        * ((∑' m, continuumModeWeight w k m)
          * Real.exp (-R)) :=
  partialSmeared_abs_le_of_separation hw k hsum N
    (schwartz_integrable f) (schwartz_integrable g) hsep

/-- **E4 clustering at the Schwartz seat:** the shifted
smeared form tends to zero. -/
theorem schwartzSmeared_shift_tendsto_zero {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (f g : SchwartzTest4)
    (hf0 : ∀ x, f x ≠ 0 → x 0 ≤ 0)
    (hg0 : ∀ y, g y ≠ 0 → 0 ≤ y 0) :
    Tendsto (fun T : ℝ =>
      smearedTwoPoint
        (fun x y => continuumModeKernel w k x
          (clusterTimeShift T y))
        (fun x => f x) (fun y => g y))
      atTop (nhds 0) :=
  continuumSmeared_shift_tendsto_zero hw k hsum
    (schwartz_integrable f) (schwartz_integrable g) hf0 hg0

theorem schwartzSmeared_shift_epsilon {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (f g : SchwartzTest4)
    (hf0 : ∀ x, f x ≠ 0 → x 0 ≤ 0)
    (hg0 : ∀ y, g y ≠ 0 → 0 ≤ y 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ S : ℝ, T ≤ S →
      |smearedTwoPoint
          (fun x y => continuumModeKernel w k x
            (clusterTimeShift S y))
          (fun x => f x) (fun y => g y)| < ε :=
  continuumSmeared_shift_epsilon hw k hsum
    (schwartz_integrable f) (schwartz_integrable g)
    hf0 hg0 hε

theorem schwartzSmeared_defect_shift_tendsto_zero
    {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (f g : SchwartzTest4)
    (hf0 : ∀ x, f x ≠ 0 → x 0 ≤ 0)
    (hg0 : ∀ y, g y ≠ 0 → 0 ≤ y 0) :
    Tendsto (fun T : ℝ =>
      smearedTwoPoint
          (fun x y => continuumModeKernel w k x
            (clusterTimeShift T y))
          (fun x => f x) (fun y => g y)
        * smearedTwoPoint
          (fun x y => continuumModeKernel w k x
            (clusterTimeShift T y))
          (fun x => f x) (fun y => g y))
      atTop (nhds 0) :=
  continuumSmeared_defect_shift_tendsto_zero hw k hsum
    (schwartz_integrable f) (schwartz_integrable g) hf0 hg0

/-! ## Kills and the assembled seat -/

/-- **Kill (E1 not bought).** Euclidean covariance fails
at this seat: the single-mode rotation witness of
ledger 338 stands. -/
theorem schwartz_seat_not_rotation_covariant :
    spectralBesselKernel (fun _ : Fin 1 => 1)
        (fun _ : Fin 1 => ![1, 0, 0])
        ![0, Real.pi, 0, 0] ![0, 0, 0, 0]
      ≠ spectralBesselKernel (fun _ : Fin 1 => 1)
        (fun _ : Fin 1 => ![1, 0, 0])
        ![0, 0, Real.pi, 0] ![0, 0, 0, 0] :=
  spectralBesselKernel_single_mode_not_rotation

/-- **Kill.** The constant test function is not admissible:
not integrable, hence not Schwartz. -/
theorem schwartz_const_not_admissible :
    ¬ Integrable (fun _ : Fin 4 → ℝ => (1 : ℝ)) :=
  not_integrable_const_one_testFunction

/-- **Kill.** A constant kernel does not cluster smeared,
Schwartz arguments included: its form is exactly
`c (∫f) (∫g)` at every separation. -/
theorem schwartz_const_kernel_no_clustering
    (c : ℝ) (f g : SchwartzTest4) :
    smearedTwoPoint (fun _ _ => c)
        (fun x => f x) (fun y => g y)
      = c * (∫ x, f x) * (∫ y, g y) :=
  smearedTwoPoint_const_kernel c

/-- Seat statement: Schwartz OS assembly at the two-point
seat -- E0 temperedness, bilinearity, E3 symmetry,
E2 reflection positivity, E4 clustering, with the E1
rotation kill and constant kills on its face. -/
theorem schwartz_os_assembly_seat {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k)) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ f g : SchwartzTest4,
      |schwartzSmeared w k f g|
        ≤ C * schwartzSeminormMass f
          * schwartzSeminormMass g)
    ∧ (∀ f₁ f₂ g : SchwartzTest4,
        schwartzSmeared w k (f₁ + f₂) g
          = schwartzSmeared w k f₁ g
            + schwartzSmeared w k f₂ g)
    ∧ (∀ f g : SchwartzTest4,
        schwartzSmeared w k f g
          = schwartzSmeared w k g f)
    ∧ (∀ f : SchwartzTest4,
        (∀ x, f x ≠ 0 → 0 < x 0) →
        0 ≤ schwartzReflectedForm w k f)
    ∧ (∀ f g : SchwartzTest4,
        (∀ x, f x ≠ 0 → x 0 ≤ 0) →
        (∀ y, g y ≠ 0 → 0 ≤ y 0) →
        Tendsto (fun T : ℝ =>
          smearedTwoPoint
            (fun x y => continuumModeKernel w k x
              (clusterTimeShift T y))
            (fun x => f x) (fun y => g y))
          atTop (nhds 0))
    ∧ spectralBesselKernel (fun _ : Fin 1 => 1)
          (fun _ : Fin 1 => ![1, 0, 0])
          ![0, Real.pi, 0, 0] ![0, 0, 0, 0]
        ≠ spectralBesselKernel (fun _ : Fin 1 => 1)
          (fun _ : Fin 1 => ![1, 0, 0])
          ![0, 0, Real.pi, 0] ![0, 0, 0, 0]
    ∧ ¬ Integrable (fun _ : Fin 4 → ℝ => (1 : ℝ)) :=
  ⟨schwartzSmeared_tempered hw k hsum,
   fun f₁ f₂ g => schwartzSmeared_add_left hw k hsum f₁ f₂ g,
   fun f g => schwartzSmeared_symm hw k hsum f g,
   fun f hf => schwartzReflectedForm_nonneg hw k hsum f hf,
   fun f g hf0 hg0 =>
     schwartzSmeared_shift_tendsto_zero hw k hsum f g hf0 hg0,
   schwartz_seat_not_rotation_covariant,
   schwartz_const_not_admissible⟩

end ThetLogos
