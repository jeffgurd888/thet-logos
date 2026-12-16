import ThetLogos.MassGapSeatNondegenerateSeatPin

/-!
# Ledger 343 — test-function clustering assembly
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledger 341 named test-function clustering assembly as
frontier: clustering was proved pointwise and for finite
clusters, not smeared against test functions. This brick
assembles it at the seats already built, fence on its face:

* Smeared two-point form `∫∫ f x * g y * K x y` for
  integrable real test functions, priced by the L1 masses:
  a kernel bound `B` on the supports gives
  `|smeared| ≤ (∫|f|) (∫|g|) B` outright, no measurability
  hypothesis on the kernel needed for the bound.
* Continuum spectral seat: time-separated supports give
  `|smeared| ≤ (∫|f|) (∫|g|) W exp (-R)`, uniformly in the
  finite-mode truncation `N` -- every partial kernel's
  smeared form obeys the same bound, so smeared clustering
  survives the continuum limit with one rate.
* Shift assembly: with `f` supported at time `≤ 0` and `g`
  at time `≥ 0`, the time-shifted smeared form is at most
  `(∫|f|) (∫|g|) W exp (-T)`, tends to `0` as `T → ∞`,
  epsilon form included.
* Wick assembly: the product of two separated smeared
  cross terms (the smeared clustering defect) is at most
  `((∫|f|) (∫|g|) W)² exp (-2R)` and tends to `0`.
* Kills at full volume: the constant test function is not
  integrable on spacetime (volume is not finite), so it is
  not an admissible smearing; a constant kernel does not
  cluster smeared either -- its smeared form is exactly
  `c (∫f) (∫g)` at every separation, nonzero for
  unit-mean test functions; zero L1 mass on either side
  forces the smeared form to vanish at every separation
  (no signal, not clustering).

FENCE ON ITS FACE: integrable real test functions at the
countable-mode spectral seat only, time-direction
separation. No Schwartz-space OS axioms assembled, no
interacting field, no represented-theory mass gap, NOT
continuum QFT/Yang--Mills/Clay.
FRONTIER: Schwartz OS assembly, profile general-position
RP, interacting continuum construction.
-/
open MeasureTheory Filter Topology
namespace ThetLogos

/-! ## Smeared two-point form -/

/-- Two-point kernel smeared against test functions. -/
noncomputable def smearedTwoPoint
    (K : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (f g : (Fin 4 → ℝ) → ℝ) : ℝ :=
  ∫ x, ∫ y, f x * g y * K x y

/-- L1 mass of a test function. -/
noncomputable def testL1 (f : (Fin 4 → ℝ) → ℝ) : ℝ :=
  ∫ x, |f x|

theorem testL1_nonneg (f : (Fin 4 → ℝ) → ℝ) :
    0 ≤ testL1 f :=
  integral_nonneg fun x => abs_nonneg _

theorem smearedTwoPoint_zero_left
    (K : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (g : (Fin 4 → ℝ) → ℝ) :
    smearedTwoPoint K 0 g = 0 := by
  simp [smearedTwoPoint]

theorem smearedTwoPoint_zero_right
    (K : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (f : (Fin 4 → ℝ) → ℝ) :
    smearedTwoPoint K f 0 = 0 := by
  simp [smearedTwoPoint]

/-- The assembly bound: a kernel bound on the supports
prices the smeared form by the L1 masses. -/
theorem smearedTwoPoint_abs_le
    (K : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    {f g : (Fin 4 → ℝ) → ℝ}
    (hf : Integrable f) (hg : Integrable g)
    {B : ℝ} (hB : 0 ≤ B)
    (hK : ∀ x y, f x ≠ 0 → g y ≠ 0 → |K x y| ≤ B) :
    |smearedTwoPoint K f g|
      ≤ testL1 f * testL1 g * B := by
  have hinner : ∀ x : Fin 4 → ℝ,
      ‖∫ y, f x * g y * K x y‖
        ≤ |f x| * (testL1 g * B) := by
    intro x
    calc ‖∫ y, f x * g y * K x y‖
        ≤ ∫ y, |g y| * (|f x| * B) := by
          apply norm_integral_le_of_norm_le
            (hg.abs.mul_const _)
          filter_upwards with y
          by_cases hfx : f x = 0
          · simp [hfx, mul_nonneg (abs_nonneg _) hB]
          by_cases hgy : g y = 0
          · simp [hgy, mul_nonneg (abs_nonneg _) hB]
          · rw [Real.norm_eq_abs, abs_mul, abs_mul]
            have h1 : |f x| * |g y| * |K x y|
                ≤ |f x| * |g y| * B :=
              mul_le_mul_of_nonneg_left (hK x y hfx hgy)
                (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            have h2 : |g y| * (|f x| * B)
                = |f x| * |g y| * B := by ring
            linarith
      _ = |f x| * (testL1 g * B) := by
          rw [integral_mul_const]
          unfold testL1
          ring
  calc |smearedTwoPoint K f g|
      = ‖∫ x, ∫ y, f x * g y * K x y‖ := by
        rw [Real.norm_eq_abs]
        rfl
    _ ≤ ∫ x, |f x| * (testL1 g * B) :=
        norm_integral_le_of_norm_le
          (hf.abs.mul_const _)
          (Filter.Eventually.of_forall hinner)
    _ = testL1 f * testL1 g * B := by
        rw [integral_mul_const]
        unfold testL1
        ring

/-- Zero L1 mass kills the smeared form at every
separation: no signal, not clustering. -/
theorem smearedTwoPoint_eq_zero_of_testL1_left
    (K : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    {f g : (Fin 4 → ℝ) → ℝ}
    (hf : Integrable f) (hg : Integrable g)
    {B : ℝ} (hB : 0 ≤ B)
    (hK : ∀ x y, f x ≠ 0 → g y ≠ 0 → |K x y| ≤ B)
    (h0 : testL1 f = 0) :
    smearedTwoPoint K f g = 0 := by
  have h := smearedTwoPoint_abs_le K hf hg hB hK
  rw [h0] at h
  simpa using h

theorem smearedTwoPoint_eq_zero_of_testL1_right
    (K : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    {f g : (Fin 4 → ℝ) → ℝ}
    (hf : Integrable f) (hg : Integrable g)
    {B : ℝ} (hB : 0 ≤ B)
    (hK : ∀ x y, f x ≠ 0 → g y ≠ 0 → |K x y| ≤ B)
    (h0 : testL1 g = 0) :
    smearedTwoPoint K f g = 0 := by
  have h := smearedTwoPoint_abs_le K hf hg hB hK
  rw [h0] at h
  simpa using h

/-! ## Continuum seat, separated supports -/

theorem continuumSmeared_abs_le_of_separation
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    {f g : (Fin 4 → ℝ) → ℝ}
    (hf : Integrable f) (hg : Integrable g)
    {R : ℝ}
    (hsep : ∀ x y, f x ≠ 0 → g y ≠ 0 →
      R ≤ |x 0 - y 0|) :
    |smearedTwoPoint (continuumModeKernel w k) f g|
      ≤ testL1 f * testL1 g
        * ((∑' m, continuumModeWeight w k m)
          * Real.exp (-R)) :=
  smearedTwoPoint_abs_le _ hf hg
    (mul_nonneg (continuumModeWeight_tsum_nonneg hw k)
      (Real.exp_nonneg _))
    (fun x y hfx hgy =>
      continuumModeKernel_abs_le_of_time_separation
        hw k hsum x y (hsep x y hfx hgy))

/-- Smeared clustering uniform in the truncation: every
partial kernel's smeared form obeys the continuum bound. -/
theorem partialSmeared_abs_le_of_separation
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (N : ℕ)
    {f g : (Fin 4 → ℝ) → ℝ}
    (hf : Integrable f) (hg : Integrable g)
    {R : ℝ}
    (hsep : ∀ x y, f x ≠ 0 → g y ≠ 0 →
      R ≤ |x 0 - y 0|) :
    |smearedTwoPoint
        (fun u v => ∑ m ∈ Finset.range N,
          continuumModeTerm w k m u v) f g|
      ≤ testL1 f * testL1 g
        * ((∑' m, continuumModeWeight w k m)
          * Real.exp (-R)) :=
  smearedTwoPoint_abs_le _ hf hg
    (mul_nonneg (continuumModeWeight_tsum_nonneg hw k)
      (Real.exp_nonneg _))
    (fun x y hfx hgy =>
      partialModeKernel_abs_le_of_time_separation
        hw k hsum N x y (hsep x y hfx hgy))

/-! ## Shift assembly -/

/-- Time-shifted smeared form, supports on opposite sides
of the time-zero hyperplane. -/
theorem continuumSmeared_shift_abs_le
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    {f g : (Fin 4 → ℝ) → ℝ}
    (hf : Integrable f) (hg : Integrable g)
    (hf0 : ∀ x, f x ≠ 0 → x 0 ≤ 0)
    (hg0 : ∀ y, g y ≠ 0 → 0 ≤ y 0)
    {T : ℝ} (hT : 0 ≤ T) :
    |smearedTwoPoint
        (fun x y => continuumModeKernel w k x
          (clusterTimeShift T y)) f g|
      ≤ testL1 f * testL1 g
        * ((∑' m, continuumModeWeight w k m)
          * Real.exp (-T)) := by
  apply smearedTwoPoint_abs_le _ hf hg
    (mul_nonneg (continuumModeWeight_tsum_nonneg hw k)
      (Real.exp_nonneg _))
  intro x y hfx hgy
  apply continuumModeKernel_abs_le_of_time_separation
    hw k hsum
  rw [clusterTimeShift_zero_apply]
  have hx := hf0 x hfx
  have hy := hg0 y hgy
  rw [abs_sub_comm]
  rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ y 0 + T - x 0)]
  linarith

theorem continuumSmeared_shift_tendsto_zero
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    {f g : (Fin 4 → ℝ) → ℝ}
    (hf : Integrable f) (hg : Integrable g)
    (hf0 : ∀ x, f x ≠ 0 → x 0 ≤ 0)
    (hg0 : ∀ y, g y ≠ 0 → 0 ≤ y 0) :
    Tendsto (fun T : ℝ =>
      smearedTwoPoint
        (fun x y => continuumModeKernel w k x
          (clusterTimeShift T y)) f g)
      atTop (nhds 0) := by
  apply squeeze_zero_norm
    (a := fun T : ℝ => (testL1 f * testL1 g
      * (∑' m, continuumModeWeight w k m)) * Real.exp (-T))
  · intro T
    rw [Real.norm_eq_abs]
    by_cases hT : 0 ≤ T
    · refine le_trans
        (continuumSmeared_shift_abs_le hw k hsum hf hg
          hf0 hg0 hT) ?_
      have hC : (0:ℝ) ≤ testL1 f * testL1 g
          * (∑' m, continuumModeWeight w k m) :=
        mul_nonneg
          (mul_nonneg (testL1_nonneg f) (testL1_nonneg g))
          (continuumModeWeight_tsum_nonneg hw k)
      have heq : testL1 f * testL1 g
            * ((∑' m, continuumModeWeight w k m)
              * Real.exp (-T))
          = (testL1 f * testL1 g
              * (∑' m, continuumModeWeight w k m))
            * Real.exp (-T) := by ring
      rw [heq]
    · have hexp : (1:ℝ) ≤ Real.exp (-T) := by
        rw [Real.one_le_exp_iff]
        linarith [not_le.mp hT]
      have hbound := continuumSmeared_shift_abs_le
        hw k hsum hf hg hf0 hg0 (le_refl 0)
      simp only [clusterTimeShift_zero] at hbound
      -- crude bound at T = 0, then exp (-T) ≥ 1 inflates it;
      -- but the shifted form at negative T is bounded by the
      -- unseparated bound W, and exp (-T) ≥ 1 covers it.
      have hW : |smearedTwoPoint
            (fun x y => continuumModeKernel w k x
              (clusterTimeShift T y)) f g|
          ≤ testL1 f * testL1 g
            * ((∑' m, continuumModeWeight w k m)
              * Real.exp (-(0:ℝ))) := by
        apply smearedTwoPoint_abs_le _ hf hg
          (mul_nonneg
            (continuumModeWeight_tsum_nonneg hw k)
            (Real.exp_nonneg _))
        intro x y _ _
        have h := continuumModeKernel_abs_le_of_time_separation
          hw k hsum x (clusterTimeShift T y)
          (R := (0:ℝ)) (abs_nonneg _)
        simpa using h
      refine le_trans hW ?_
      have hC : (0:ℝ) ≤ testL1 f * testL1 g
          * (∑' m, continuumModeWeight w k m) :=
        mul_nonneg
          (mul_nonneg (testL1_nonneg f) (testL1_nonneg g))
          (continuumModeWeight_tsum_nonneg hw k)
      simp only [neg_zero, Real.exp_zero, mul_one]
      calc testL1 f * testL1 g
            * (∑' m, continuumModeWeight w k m)
          = (testL1 f * testL1 g
              * (∑' m, continuumModeWeight w k m)) * 1 := by
            ring
        _ ≤ (testL1 f * testL1 g
              * (∑' m, continuumModeWeight w k m))
            * Real.exp (-T) :=
            mul_le_mul_of_nonneg_left hexp hC
  · simpa using
      Real.tendsto_exp_neg_atTop_nhds_zero.const_mul
        (testL1 f * testL1 g
          * (∑' m, continuumModeWeight w k m))

theorem continuumSmeared_shift_epsilon
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    {f g : (Fin 4 → ℝ) → ℝ}
    (hf : Integrable f) (hg : Integrable g)
    (hf0 : ∀ x, f x ≠ 0 → x 0 ≤ 0)
    (hg0 : ∀ y, g y ≠ 0 → 0 ≤ y 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ S : ℝ, T ≤ S →
      |smearedTwoPoint
        (fun x y => continuumModeKernel w k x
          (clusterTimeShift S y)) f g| < ε := by
  have hlim := continuumSmeared_shift_tendsto_zero
    hw k hsum hf hg hf0 hg0
  have hev := hlim.eventually
    (Metric.ball_mem_nhds (0:ℝ) hε)
  rw [eventually_atTop] at hev
  obtain ⟨T, hT⟩ := hev
  refine ⟨T, fun S hS => ?_⟩
  have h := hT S hS
  simpa [Real.dist_eq] using h

/-! ## Wick assembly -/

/-- Smeared clustering defect: product of two separated
smeared cross terms. -/
theorem continuumSmeared_defect_abs_le
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    {f g : (Fin 4 → ℝ) → ℝ}
    (hf : Integrable f) (hg : Integrable g)
    {R : ℝ}
    (hsep : ∀ x y, f x ≠ 0 → g y ≠ 0 →
      R ≤ |x 0 - y 0|) :
    |smearedTwoPoint (continuumModeKernel w k) f g
        * smearedTwoPoint (continuumModeKernel w k) f g|
      ≤ (testL1 f * testL1 g
          * (∑' m, continuumModeWeight w k m)) ^ 2
        * Real.exp (-(2 * R)) := by
  have h := continuumSmeared_abs_le_of_separation
    hw k hsum hf hg hsep
  have hnn : (0:ℝ) ≤ testL1 f * testL1 g
      * ((∑' m, continuumModeWeight w k m)
        * Real.exp (-R)) :=
    mul_nonneg
      (mul_nonneg (testL1_nonneg f) (testL1_nonneg g))
      (mul_nonneg (continuumModeWeight_tsum_nonneg hw k)
        (Real.exp_nonneg _))
  rw [abs_mul]
  calc |smearedTwoPoint (continuumModeKernel w k) f g|
        * |smearedTwoPoint (continuumModeKernel w k) f g|
      ≤ (testL1 f * testL1 g
          * ((∑' m, continuumModeWeight w k m)
            * Real.exp (-R))) ^ 2 := by
        rw [sq]
        exact mul_le_mul h h (abs_nonneg _) hnn
    _ = (testL1 f * testL1 g
          * (∑' m, continuumModeWeight w k m)) ^ 2
        * Real.exp (-(2 * R)) := by
        rw [show (-(2 * R)) = -R + -R by ring,
          Real.exp_add]
        ring

/-! ## Kills -/

/-- Kill: the constant test function is not integrable on
spacetime; volume is not a finite measure. -/
theorem not_integrable_const_one_testFunction :
    ¬ Integrable (fun _ : Fin 4 → ℝ => (1:ℝ)) := by
  rw [integrable_const_iff]
  push_neg
  refine ⟨one_ne_zero, ?_⟩
  intro hfin
  have h := hfin.measure_univ_lt_top
  simp [MeasureTheory.volume_pi] at h

/-- Kill: a constant kernel does not cluster smeared; its
smeared form is exactly `c (∫f) (∫g)` at every
separation. -/
theorem smearedTwoPoint_const_kernel
    (c : ℝ) {f g : (Fin 4 → ℝ) → ℝ} :
    smearedTwoPoint (fun _ _ => c) f g
      = c * (∫ x, f x) * (∫ y, g y) := by
  unfold smearedTwoPoint
  have hinner : ∀ x : Fin 4 → ℝ,
      (∫ y, f x * g y * c) = f x * (c * ∫ y, g y) := by
    intro x
    calc (∫ y, f x * g y * c)
        = ∫ y, g y * (f x * c) := by
          apply integral_congr_ae
          filter_upwards with y
          ring
      _ = (∫ y, g y) * (f x * c) := integral_mul_const _ _
      _ = f x * (c * ∫ y, g y) := by ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hinner)]
  calc (∫ x, f x * (c * ∫ y, g y))
      = (∫ x, f x) * (c * ∫ y, g y) := integral_mul_const _ _
    _ = c * (∫ x, f x) * (∫ y, g y) := by ring

theorem smearedTwoPoint_const_kernel_unit_mean_ne_zero
    {f g : (Fin 4 → ℝ) → ℝ}
    (hf : ∫ x, f x = 1) (hg : ∫ y, g y = 1) :
    smearedTwoPoint (fun _ _ => (1:ℝ) / 2) f g ≠ 0 := by
  rw [smearedTwoPoint_const_kernel, hf, hg]
  norm_num

/-- Seat statement: test-function clustering assembled at
the continuum spectral seat, kills and fence on its face. -/
theorem test_function_clustering_assembly_seat
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    {f g : (Fin 4 → ℝ) → ℝ}
    (hf : Integrable f) (hg : Integrable g)
    (hf0 : ∀ x, f x ≠ 0 → x 0 ≤ 0)
    (hg0 : ∀ y, g y ≠ 0 → 0 ≤ y 0) :
    (∀ T : ℝ, 0 ≤ T →
      |smearedTwoPoint
          (fun x y => continuumModeKernel w k x
            (clusterTimeShift T y)) f g|
        ≤ testL1 f * testL1 g
          * ((∑' m, continuumModeWeight w k m)
            * Real.exp (-T)))
    ∧ Tendsto (fun T : ℝ =>
        smearedTwoPoint
          (fun x y => continuumModeKernel w k x
            (clusterTimeShift T y)) f g)
        atTop (nhds 0)
    ∧ ¬ Integrable (fun _ : Fin 4 → ℝ => (1:ℝ)) :=
  ⟨fun T hT => continuumSmeared_shift_abs_le
      hw k hsum hf hg hf0 hg0 hT,
   continuumSmeared_shift_tendsto_zero
     hw k hsum hf hg hf0 hg0,
   not_integrable_const_one_testFunction⟩

theorem testL1_zero : testL1 0 = 0 := by
  simp [testL1]

theorem testL1_neg (f : (Fin 4 → ℝ) → ℝ) :
    testL1 (fun x => -f x) = testL1 f := by
  unfold testL1
  apply integral_congr_ae
  filter_upwards with x
  rw [abs_neg]

theorem smearedTwoPoint_smul_left
    (K : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (c : ℝ) (f g : (Fin 4 → ℝ) → ℝ) :
    smearedTwoPoint K (fun x => c * f x) g
      = c * smearedTwoPoint K f g := by
  unfold smearedTwoPoint
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  ring

theorem smearedTwoPoint_smul_right
    (K : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (c : ℝ) (f g : (Fin 4 → ℝ) → ℝ) :
    smearedTwoPoint K f (fun y => c * g y)
      = c * smearedTwoPoint K f g := by
  unfold smearedTwoPoint
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  ring

/-- Shift bound uniform in the truncation. -/
theorem partialSmeared_shift_abs_le
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (N : ℕ)
    {f g : (Fin 4 → ℝ) → ℝ}
    (hf : Integrable f) (hg : Integrable g)
    (hf0 : ∀ x, f x ≠ 0 → x 0 ≤ 0)
    (hg0 : ∀ y, g y ≠ 0 → 0 ≤ y 0)
    {T : ℝ} (hT : 0 ≤ T) :
    |smearedTwoPoint
        (fun x y => (∑ m ∈ Finset.range N,
          continuumModeTerm w k m x
            (clusterTimeShift T y))) f g|
      ≤ testL1 f * testL1 g
        * ((∑' m, continuumModeWeight w k m)
          * Real.exp (-T)) := by
  apply smearedTwoPoint_abs_le _ hf hg
    (mul_nonneg (continuumModeWeight_tsum_nonneg hw k)
      (Real.exp_nonneg _))
  intro x y hfx hgy
  apply partialModeKernel_abs_le_of_time_separation
    hw k hsum N
  rw [clusterTimeShift_zero_apply]
  have hx := hf0 x hfx
  have hy := hg0 y hgy
  rw [abs_sub_comm, abs_of_nonneg
    (by linarith : (0:ℝ) ≤ y 0 + T - x 0)]
  linarith

/-- Epsilon clustering uniform in truncation and shift:
one radius clusters every partial smeared form and the
continuum smeared form at once. -/
theorem smeared_shift_uniform_epsilon
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    {f g : (Fin 4 → ℝ) → ℝ}
    (hf : Integrable f) (hg : Integrable g)
    (hf0 : ∀ x, f x ≠ 0 → x 0 ≤ 0)
    (hg0 : ∀ y, g y ≠ 0 → 0 ≤ y 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ (N : ℕ) (S : ℝ), T ≤ S →
      |smearedTwoPoint
          (fun x y => (∑ m ∈ Finset.range N,
            continuumModeTerm w k m x
              (clusterTimeShift S y))) f g| < ε
      ∧ |smearedTwoPoint
          (fun x y => continuumModeKernel w k x
            (clusterTimeShift S y)) f g| < ε := by
  have hlim : Tendsto (fun T : ℝ =>
      (testL1 f * testL1 g
        * (∑' m, continuumModeWeight w k m))
        * Real.exp (-T)) atTop (nhds 0) := by
    simpa using
      Real.tendsto_exp_neg_atTop_nhds_zero.const_mul
        (testL1 f * testL1 g
          * (∑' m, continuumModeWeight w k m))
  have hev := hlim.eventually (gt_mem_nhds hε)
  rw [eventually_atTop] at hev
  obtain ⟨T₀, hT₀⟩ := hev
  refine ⟨max T₀ 0, le_max_right _ _, fun N S hS => ?_⟩
  have hS0 : 0 ≤ S := le_trans (le_max_right _ _) hS
  have hbound : testL1 f * testL1 g
        * ((∑' m, continuumModeWeight w k m)
          * Real.exp (-S)) < ε := by
    have h := hT₀ S (le_trans (le_max_left _ _) hS)
    have heq : testL1 f * testL1 g
          * ((∑' m, continuumModeWeight w k m)
            * Real.exp (-S))
        = (testL1 f * testL1 g
            * (∑' m, continuumModeWeight w k m))
          * Real.exp (-S) := by ring
    rw [heq]
    exact h
  exact ⟨lt_of_le_of_lt
      (partialSmeared_shift_abs_le hw k hsum N hf hg
        hf0 hg0 hS0) hbound,
    lt_of_le_of_lt
      (continuumSmeared_shift_abs_le hw k hsum hf hg
        hf0 hg0 hS0) hbound⟩

/-- Smeared defect tends to zero under time shift. -/
theorem continuumSmeared_defect_shift_tendsto_zero
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    {f g : (Fin 4 → ℝ) → ℝ}
    (hf : Integrable f) (hg : Integrable g)
    (hf0 : ∀ x, f x ≠ 0 → x 0 ≤ 0)
    (hg0 : ∀ y, g y ≠ 0 → 0 ≤ y 0) :
    Tendsto (fun T : ℝ =>
      smearedTwoPoint
          (fun x y => continuumModeKernel w k x
            (clusterTimeShift T y)) f g
        * smearedTwoPoint
          (fun x y => continuumModeKernel w k x
            (clusterTimeShift T y)) f g)
      atTop (nhds 0) := by
  have h := continuumSmeared_shift_tendsto_zero
    hw k hsum hf hg hf0 hg0
  simpa using h.mul h


end ThetLogos
