import ThetLogos.KallenLehmannRepresentationSeatPin

/-!
# Ledger 341 — uniform clustering, continuum seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledgers 339--340 named the uniform clustering continuum
limit as frontier. This brick takes it at the seats already
built, fence on its face:

* Continuum spectral seat (ledger 339): clustering is
  uniform in everything that could break it. For time
  separation at least `R`, the two-point kernel is at most
  `W * exp (-R)` (`W` the diagonal weight sum) --
  uniformly in the spatial positions, and uniformly in
  the finite-mode truncation `N`: every partial kernel
  obeys the same bound, so clustering survives the
  continuum limit with one rate for the whole tower.
  Epsilon form: one `R` makes every separated pair, at
  every truncation and in the limit, smaller than `ε`.
* Finite families cluster uniformly: a cross form
  `∑ᵢ∑ⱼ aᵢ bⱼ K (xᵢ) (yⱼ)` between two time-separated
  clusters is at most `(∑|a|)(∑|b|) W exp (-R)`, again
  uniformly in the truncation.
* Wick four-point clustering outright: the Gaussian
  four-point moment factors at large time separation,
  defect `K a c * K b d + K a d * K b c` bounded by
  `2 (W exp (-R))²`, and the shifted moment tends to
  the factorised product `K a b * K c d`.
* Källén--Lehmann seat (ledger 340): the profile
  clusters to its constant term uniformly in direction,
  `0 ≤ profile r - c₀ ≤ (∑' w) / r`, with the mass-gap
  improvement `exp (-μ R) (∑' w) / R` outside radius
  `R` when every mass is at least `μ`.
* Kills at full volume: a nonzero constant term kills
  clustering to zero (the limit is `c₀`, not `0`);
  spatial separation alone does not cluster at the
  spectral seat (the single zero mode is `1/2` at equal
  time however far apart the points are in space); and
  without a mass gap there is no uniform exponential
  rate (the zero-mass profile `1/r` beats every
  `C exp (-μ r)` eventually, for every `μ > 0`).

FENCE ON ITS FACE: clustering is proved at the
countable-mode spectral seat and the countable
Källén--Lehmann seat only -- time-direction clustering
for the spectral seat, radial for the profile. No
test-function/Schwartz OS clustering, no interacting
field, no mass gap for the represented theory, NOT
continuum QFT/Yang--Mills/Clay.
FRONTIER: test-function clustering assembly, profile
general-position RP, mass-gap seat non-degenerate,
interacting continuum construction.
-/
open MeasureTheory Filter Topology
namespace ThetLogos

/-! ## Time shift and cross forms -/

/-- Shift a spacetime point in time by `T`. -/
def clusterTimeShift (T : ℝ) (x : Fin 4 → ℝ) :
    Fin 4 → ℝ :=
  Function.update x 0 (x 0 + T)

theorem clusterTimeShift_zero_apply (T : ℝ)
    (x : Fin 4 → ℝ) :
    clusterTimeShift T x 0 = x 0 + T := by
  simp [clusterTimeShift]

theorem clusterTimeShift_zero (x : Fin 4 → ℝ) :
    clusterTimeShift 0 x = x := by
  simp [clusterTimeShift]

theorem clusterTimeShift_add (S T : ℝ)
    (x : Fin 4 → ℝ) :
    clusterTimeShift S (clusterTimeShift T x)
      = clusterTimeShift (S + T) x := by
  funext i
  by_cases hi : i = 0
  · subst hi
    simp [clusterTimeShift]
    ring
  · simp [clusterTimeShift, Function.update_of_ne hi]

theorem spatialPart_clusterTimeShift (T : ℝ)
    (x : Fin 4 → ℝ) :
    spatialPart (clusterTimeShift T x) = spatialPart x := by
  funext c
  unfold spatialPart clusterTimeShift
  exact Function.update_of_ne (Fin.succ_ne_zero c) _ _

theorem spectralModePhase_clusterTimeShift
    (k : Fin 3 → ℝ) (T : ℝ) (x : Fin 4 → ℝ) :
    spectralModePhase k (clusterTimeShift T x)
      = spectralModePhase k x := by
  unfold spectralModePhase
  rw [spatialPart_clusterTimeShift]

/-- Cross form between two finite clusters. -/
noncomputable def clusterCrossForm
    (K : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ)
    (x : Fin p → Fin 4 → ℝ) (y : Fin q → Fin 4 → ℝ) : ℝ :=
  ∑ i, ∑ j, a i * b j * K (x i) (y j)

/-- Gaussian Wick four-point moment of a kernel. -/
noncomputable def wickFourMoment
    (K : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (a b c d : Fin 4 → ℝ) : ℝ :=
  K a b * K c d + K a c * K b d + K a d * K b c

theorem wickFourMoment_defect_eq
    (K : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (a b c d : Fin 4 → ℝ) :
    wickFourMoment K a b c d - K a b * K c d
      = K a c * K b d + K a d * K b c := by
  unfold wickFourMoment
  ring

/-! ## Uniform two-point clustering, continuum seat -/

theorem continuumModeWeight_tsum_nonneg {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ) :
    0 ≤ ∑' m, continuumModeWeight w k m :=
  tsum_nonneg fun m => continuumModeWeight_nonneg hw k m

/-- Uniform clustering bound: time separation `R` prices
the continuum kernel by `W exp (-R)`, uniformly in the
spatial positions. -/
theorem continuumModeKernel_abs_le_of_time_separation
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    {R : ℝ} (x y : Fin 4 → ℝ)
    (hR : R ≤ |x 0 - y 0|) :
    |continuumModeKernel w k x y|
      ≤ (∑' m, continuumModeWeight w k m)
        * Real.exp (-R) := by
  refine le_trans
    (continuumModeKernel_abs_le_decay hw k hsum x y) ?_
  apply mul_le_mul_of_nonneg_left _
    (continuumModeWeight_tsum_nonneg hw k)
  apply Real.exp_le_exp.mpr
  linarith

/-- The same bound at every finite truncation: clustering
is uniform in `N`, so it survives the continuum limit
with one rate for the whole tower. -/
theorem partialModeKernel_abs_le_of_time_separation
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (N : ℕ) {R : ℝ} (x y : Fin 4 → ℝ)
    (hR : R ≤ |x 0 - y 0|) :
    |(∑ m ∈ Finset.range N,
        continuumModeTerm w k m x y)|
      ≤ (∑' m, continuumModeWeight w k m)
        * Real.exp (-R) := by
  have hexp : (0 : ℝ) ≤ Real.exp (-R) := Real.exp_nonneg _
  calc |(∑ m ∈ Finset.range N,
          continuumModeTerm w k m x y)|
      ≤ ∑ m ∈ Finset.range N,
          |continuumModeTerm w k m x y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range N,
          continuumModeWeight w k m * Real.exp (-R) := by
        apply Finset.sum_le_sum
        intro m _
        refine le_trans
          (continuumModeTerm_abs_le_decay hw k m x y) ?_
        apply mul_le_mul_of_nonneg_left _
          (continuumModeWeight_nonneg hw k m)
        apply Real.exp_le_exp.mpr
        linarith
    _ = (∑ m ∈ Finset.range N,
          continuumModeWeight w k m) * Real.exp (-R) := by
        rw [Finset.sum_mul]
    _ ≤ (∑' m, continuumModeWeight w k m)
          * Real.exp (-R) := by
        apply mul_le_mul_of_nonneg_right _ hexp
        exact hsum.sum_le_tsum _
          (fun m _ => continuumModeWeight_nonneg hw k m)

/-- Epsilon form, uniform in truncation and spatial
position: one separation radius clusters every finite
partial kernel and the continuum limit at once. -/
theorem uniform_clustering_continuum_epsilon
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ (N : ℕ) (x y : Fin 4 → ℝ),
      R ≤ |x 0 - y 0| →
      |(∑ m ∈ Finset.range N,
          continuumModeTerm w k m x y)| < ε
      ∧ |continuumModeKernel w k x y| < ε := by
  have hlim : Tendsto (fun R : ℝ =>
      (∑' m, continuumModeWeight w k m) * Real.exp (-R))
      atTop (nhds 0) := by
    simpa using
      Real.tendsto_exp_neg_atTop_nhds_zero.const_mul
        (∑' m, continuumModeWeight w k m)
  have hev := hlim.eventually (gt_mem_nhds hε)
  rw [eventually_atTop] at hev
  obtain ⟨R, hR⟩ := hev
  refine ⟨R, fun N x y hsep => ⟨?_, ?_⟩⟩
  · exact lt_of_le_of_lt
      (partialModeKernel_abs_le_of_time_separation
        hw k hsum N x y hsep) (hR R le_rfl)
  · exact lt_of_le_of_lt
      (continuumModeKernel_abs_le_of_time_separation
        hw k hsum x y hsep) (hR R le_rfl)

/-! ## Finite clusters and Wick factorisation -/

theorem clusterCrossForm_abs_le
    (K : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ)
    (x : Fin p → Fin 4 → ℝ) (y : Fin q → Fin 4 → ℝ)
    {B : ℝ} (_hB : 0 ≤ B)
    (hK : ∀ i j, |K (x i) (y j)| ≤ B) :
    |clusterCrossForm K a b x y|
      ≤ (∑ i, |a i|) * (∑ j, |b j|) * B := by
  unfold clusterCrossForm
  calc |∑ i, ∑ j, a i * b j * K (x i) (y j)|
      ≤ ∑ i, ∑ j, |a i * b j * K (x i) (y j)| :=
        le_trans (Finset.abs_sum_le_sum_abs _ _)
          (Finset.sum_le_sum fun i _ =>
            Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, |a i| * |b j| * B := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_mul]
        have h1 : |a i| * |b j| * |K (x i) (y j)|
            ≤ |a i| * |b j| * B :=
          mul_le_mul_of_nonneg_left (hK i j)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        linarith [h1]
    _ = (∑ i, ∑ j, |a i| * |b j|) * B := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_mul]
    _ = (∑ i, |a i|) * (∑ j, |b j|) * B := by
        rw [Finset.sum_mul_sum]

theorem continuumClusterCross_abs_le_of_separation
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ)
    (x : Fin p → Fin 4 → ℝ) (y : Fin q → Fin 4 → ℝ)
    {R : ℝ} (hR : ∀ i j, R ≤ |(x i) 0 - (y j) 0|) :
    |clusterCrossForm (continuumModeKernel w k) a b x y|
      ≤ (∑ i, |a i|) * (∑ j, |b j|)
        * ((∑' m, continuumModeWeight w k m)
          * Real.exp (-R)) :=
  clusterCrossForm_abs_le _ a b x y
    (mul_nonneg (continuumModeWeight_tsum_nonneg hw k)
      (Real.exp_nonneg _))
    (fun i j =>
      continuumModeKernel_abs_le_of_time_separation
        hw k hsum (x i) (y j) (hR i j))

/-- Cross clustering uniform in the truncation: every
partial kernel's cross form obeys the continuum bound. -/
theorem partialClusterCross_abs_le_of_separation
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (N : ℕ)
    {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ)
    (x : Fin p → Fin 4 → ℝ) (y : Fin q → Fin 4 → ℝ)
    {R : ℝ} (hR : ∀ i j, R ≤ |(x i) 0 - (y j) 0|) :
    |clusterCrossForm
        (fun u v => ∑ m ∈ Finset.range N,
          continuumModeTerm w k m u v) a b x y|
      ≤ (∑ i, |a i|) * (∑ j, |b j|)
        * ((∑' m, continuumModeWeight w k m)
          * Real.exp (-R)) :=
  clusterCrossForm_abs_le _ a b x y
    (mul_nonneg (continuumModeWeight_tsum_nonneg hw k)
      (Real.exp_nonneg _))
    (fun i j =>
      partialModeKernel_abs_le_of_time_separation
        hw k hsum N (x i) (y j) (hR i j))

theorem wickFourMoment_defect_abs_le
    (K : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ)
    (a b c d : Fin 4 → ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hac : |K a c| ≤ B) (hbd : |K b d| ≤ B)
    (had : |K a d| ≤ B) (hbc : |K b c| ≤ B) :
    |wickFourMoment K a b c d - K a b * K c d|
      ≤ 2 * B ^ 2 := by
  rw [wickFourMoment_defect_eq]
  calc |K a c * K b d + K a d * K b c|
      ≤ |K a c * K b d| + |K a d * K b c| :=
        abs_add_le _ _
    _ ≤ B * B + B * B := by
        have h1 : |K a c * K b d| ≤ B * B := by
          rw [abs_mul]
          exact mul_le_mul hac hbd (abs_nonneg _) hB
        have h2 : |K a d * K b c| ≤ B * B := by
          rw [abs_mul]
          exact mul_le_mul had hbc (abs_nonneg _) hB
        linarith
    _ = 2 * B ^ 2 := by ring

theorem continuumWick_defect_abs_le_of_separation
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (a b c d : Fin 4 → ℝ) {R : ℝ}
    (hac : R ≤ |a 0 - c 0|) (hbd : R ≤ |b 0 - d 0|)
    (had : R ≤ |a 0 - d 0|) (hbc : R ≤ |b 0 - c 0|) :
    |wickFourMoment (continuumModeKernel w k) a b c d
        - continuumModeKernel w k a b
          * continuumModeKernel w k c d|
      ≤ 2 * ((∑' m, continuumModeWeight w k m)
          * Real.exp (-R)) ^ 2 :=
  wickFourMoment_defect_abs_le _ a b c d
    (mul_nonneg (continuumModeWeight_tsum_nonneg hw k)
      (Real.exp_nonneg _))
    (continuumModeKernel_abs_le_of_time_separation
      hw k hsum a c hac)
    (continuumModeKernel_abs_le_of_time_separation
      hw k hsum b d hbd)
    (continuumModeKernel_abs_le_of_time_separation
      hw k hsum a d had)
    (continuumModeKernel_abs_le_of_time_separation
      hw k hsum b c hbc)

/-! ## Shift invariance and clustering limits -/

theorem continuumModeTerm_timeShift_timeShift
    (w : ℕ → ℝ) (k : ℕ → Fin 3 → ℝ) (m : ℕ)
    (T : ℝ) (x y : Fin 4 → ℝ) :
    continuumModeTerm w k m
        (clusterTimeShift T x) (clusterTimeShift T y)
      = continuumModeTerm w k m x y := by
  unfold continuumModeTerm
  rw [spectralModePhase_clusterTimeShift,
    spectralModePhase_clusterTimeShift,
    clusterTimeShift_zero_apply,
    clusterTimeShift_zero_apply]
  congr 2
  congr 1
  ring_nf

theorem continuumModeKernel_timeShift_timeShift
    (w : ℕ → ℝ) (k : ℕ → Fin 3 → ℝ)
    (T : ℝ) (x y : Fin 4 → ℝ) :
    continuumModeKernel w k
        (clusterTimeShift T x) (clusterTimeShift T y)
      = continuumModeKernel w k x y := by
  unfold continuumModeKernel
  exact tsum_congr fun m =>
    continuumModeTerm_timeShift_timeShift w k m T x y

theorem continuumModeKernel_tendsto_timeShift
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (x y : Fin 4 → ℝ) :
    Tendsto (fun T : ℝ =>
        continuumModeKernel w k (clusterTimeShift T x) y)
      atTop (nhds 0) := by
  have hbound : ∀ T : ℝ,
      |continuumModeKernel w k (clusterTimeShift T x) y|
        ≤ (∑' m, continuumModeWeight w k m)
          * Real.exp (-|T + (x 0 - y 0)|) := by
    intro T
    have h := continuumModeKernel_abs_le_decay hw k hsum
      (clusterTimeShift T x) y
    rw [clusterTimeShift_zero_apply] at h
    have heq : x 0 + T - y 0 = T + (x 0 - y 0) := by ring
    rwa [heq] at h
  have hlim : Tendsto (fun T : ℝ =>
      (∑' m, continuumModeWeight w k m)
        * Real.exp (-|T + (x 0 - y 0)|))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun T : ℝ => T + (x 0 - y 0))
        atTop atTop :=
      tendsto_atTop_add_const_right atTop _ tendsto_id
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_abs_atTop_atTop.comp h1)
    simpa using h2.const_mul
      (∑' m, continuumModeWeight w k m)
  exact squeeze_zero_norm hbound hlim

theorem continuumWick_defect_tendsto_timeShift
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (a b c d : Fin 4 → ℝ) :
    Tendsto (fun T : ℝ =>
        wickFourMoment (continuumModeKernel w k)
            (clusterTimeShift T a) (clusterTimeShift T b)
            c d
          - continuumModeKernel w k a b
            * continuumModeKernel w k c d)
      atTop (nhds 0) := by
  have heq : ∀ T : ℝ,
      wickFourMoment (continuumModeKernel w k)
            (clusterTimeShift T a) (clusterTimeShift T b)
            c d
          - continuumModeKernel w k a b
            * continuumModeKernel w k c d
        = continuumModeKernel w k (clusterTimeShift T a) c
            * continuumModeKernel w k
              (clusterTimeShift T b) d
          + continuumModeKernel w k
              (clusterTimeShift T a) d
            * continuumModeKernel w k
              (clusterTimeShift T b) c := by
    intro T
    have h := wickFourMoment_defect_eq
      (continuumModeKernel w k)
      (clusterTimeShift T a) (clusterTimeShift T b) c d
    rwa [continuumModeKernel_timeShift_timeShift] at h
  rw [tendsto_congr (fun T => heq T)]
  have h1 := (continuumModeKernel_tendsto_timeShift
    hw k hsum a c).mul
    (continuumModeKernel_tendsto_timeShift hw k hsum b d)
  have h2 := (continuumModeKernel_tendsto_timeShift
    hw k hsum a d).mul
    (continuumModeKernel_tendsto_timeShift hw k hsum b c)
  simpa using h1.add h2

/-- Wick clustering outright: the shifted four-point
moment tends to the factorised product. -/
theorem continuumWick_tendsto_factorised
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (a b c d : Fin 4 → ℝ) :
    Tendsto (fun T : ℝ =>
        wickFourMoment (continuumModeKernel w k)
          (clusterTimeShift T a) (clusterTimeShift T b)
          c d)
      atTop (nhds (continuumModeKernel w k a b
        * continuumModeKernel w k c d)) := by
  have h := continuumWick_defect_tendsto_timeShift
    hw k hsum a b c d
  have h2 := h.add_const
    (continuumModeKernel w k a b
      * continuumModeKernel w k c d)
  simp only [sub_add_cancel, zero_add] at h2
  exact h2

/-! ## Källén--Lehmann profile: uniform radial clustering -/

theorem klCountableProfile_sub_le_of_radius
    {w m : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hm : ∀ n, 0 ≤ m n) (hsum : Summable w)
    (c0 : ℝ) {R r : ℝ} (hR : 0 < R) (hr : R ≤ r) :
    0 ≤ klCountableProfile c0 w m r - c0
    ∧ klCountableProfile c0 w m r - c0
        ≤ (∑' n, w n) / R := by
  have hr0 : 0 < r := lt_of_lt_of_le hR hr
  refine ⟨klCountableProfile_nonneg_sub hw hm hsum c0 hr0,
    ?_⟩
  have hle := klCountableProfile_le hw hm hsum c0 hr0
  have hW : 0 ≤ ∑' n, w n := tsum_nonneg hw
  have hdiv : (∑' n, w n) / r ≤ (∑' n, w n) / R :=
    div_le_div_of_nonneg_left hW hR hr
  linarith

theorem klCountableProfile_sub_mass_gap_le_of_radius
    {w m : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hsum : Summable w) {μ : ℝ} (hμ : 0 ≤ μ)
    (hm : ∀ n, μ ≤ m n) (c0 : ℝ)
    {R r : ℝ} (hR : 0 < R) (hr : R ≤ r) :
    klCountableProfile c0 w m r - c0
      ≤ Real.exp (-μ * R) * (∑' n, w n) / R := by
  have hr0 : 0 < r := lt_of_lt_of_le hR hr
  have hle := klCountableProfile_mass_gap_le hw hsum hμ hm
    c0 hr0
  have hW : 0 ≤ ∑' n, w n := tsum_nonneg hw
  have hexp : Real.exp (-μ * r) ≤ Real.exp (-μ * R) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hr hμ
    linarith
  have h1 : Real.exp (-μ * r) * (∑' n, w n) / r
      ≤ Real.exp (-μ * R) * (∑' n, w n) / R := by
    calc Real.exp (-μ * r) * (∑' n, w n) / r
        ≤ Real.exp (-μ * R) * (∑' n, w n) / r :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hexp hW)
            (le_of_lt hr0)
      _ ≤ Real.exp (-μ * R) * (∑' n, w n) / R :=
          div_le_div_of_nonneg_left
            (mul_nonneg (Real.exp_nonneg _) hW) hR hr
  linarith

theorem klCountableProfile_tendsto_atTop
    {w m : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hm : ∀ n, 0 ≤ m n) (hsum : Summable w) (c0 : ℝ) :
    Tendsto (fun r : ℝ => klCountableProfile c0 w m r)
      atTop (nhds c0) := by
  have hdiff : Tendsto
      (fun r : ℝ => klCountableProfile c0 w m r - c0)
      atTop (nhds 0) := by
    apply squeeze_zero_norm' _
      (by simpa using
        tendsto_inv_atTop_zero.const_mul (∑' n, w n))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have h := klCountableProfile_sub_le_of_radius
      hw hm hsum c0 hr le_rfl
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    refine le_trans h.2 ?_
    rw [div_eq_mul_inv]
  have hlim := hdiff.add_const c0
  simp only [sub_add_cancel, zero_add] at hlim
  exact hlim

theorem klCountableProfile_uniform_epsilon
    {w m : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hm : ∀ n, 0 ≤ m n) (hsum : Summable w)
    (c0 : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, R ≤ r →
      |klCountableProfile c0 w m r - c0| < ε := by
  have hlim : Tendsto (fun R : ℝ => (∑' n, w n) / R)
      atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hev := (hlim.eventually (gt_mem_nhds hε)).and
    (eventually_gt_atTop (0 : ℝ))
  rw [eventually_atTop] at hev
  obtain ⟨R, hR⟩ := hev
  obtain ⟨hεR, hR0⟩ := hR R le_rfl
  refine ⟨R, hR0, fun r hr => ?_⟩
  have h := klCountableProfile_sub_le_of_radius
    hw hm hsum c0 hR0 hr
  rw [abs_of_nonneg h.1]
  exact lt_of_le_of_lt h.2 hεR

/-- Kill: a nonzero constant term kills clustering to
zero; the profile clusters to `c₀`, not to `0`. -/
theorem klCountableKernel_not_tendsto_zero_of_const_ne
    {w m : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hm : ∀ n, 0 ≤ m n) (hsum : Summable w)
    {c0 : ℝ} (hc0 : c0 ≠ 0) :
    ¬ Tendsto (fun T : ℝ =>
        klCountableKernel c0 w m (axisPoint T)
          (axisPoint 0))
      atTop (nhds 0) := by
  intro h
  exact hc0 (klCountableKernel_const_eq_zero_of_decay
    hw hm hsum h)

theorem klCountableKernel_tendsto_zero_of_const_zero
    {w m : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hm : ∀ n, 0 ≤ m n) (hsum : Summable w) :
    Tendsto (fun T : ℝ =>
        klCountableKernel 0 w m (axisPoint T)
          (axisPoint 0))
      atTop (nhds 0) := by
  simpa using
    klCountableKernel_tendsto_axisPoint hw hm hsum 0

/-! ## Kills: spatial separation and zero mass -/

/-- The single zero mode at equal time is `1/2`,
whatever the spatial positions. -/
theorem continuumModeKernel_single_zero_mode_equal_time
    (x y : Fin 4 → ℝ) (h : x 0 = y 0) :
    continuumModeKernel (fun m => if m = 0 then 1 else 0)
        (fun _ => 0) x y = 1 / 2 := by
  unfold continuumModeKernel
  rw [tsum_eq_single 0]
  · unfold continuumModeTerm
    simp [modeOmega_zero_mode, spectralModePhase, h]
  · intro m hm
    unfold continuumModeTerm
    simp [hm]

/-- Kill: spatial separation alone does not cluster at
the spectral seat. -/
theorem continuumModeKernel_not_spatial_clustering :
    ¬ Tendsto (fun s : ℝ =>
        continuumModeKernel
          (fun m => if m = 0 then 1 else 0) (fun _ => 0)
          (fun c => if c = 1 then s else 0)
          (fun _ => 0))
      atTop (nhds 0) := by
  have heq : ∀ s : ℝ,
      continuumModeKernel
          (fun m => if m = 0 then 1 else 0) (fun _ => 0)
          (fun c => if c = 1 then s else 0)
          (fun _ => 0) = 1 / 2 := by
    intro s
    apply continuumModeKernel_single_zero_mode_equal_time
    simp
  intro h
  rw [tendsto_congr heq] at h
  have h2 : Tendsto (fun _ : ℝ => (1 / 2 : ℝ))
      atTop (nhds (1 / 2)) := tendsto_const_nhds
  have := tendsto_nhds_unique h h2
  norm_num at this

theorem klCountableProfile_zero_mass_single
    {r : ℝ} (_hr : 0 < r) :
    klCountableProfile 0
        (fun n => if n = 0 then 1 else 0) (fun _ => 0) r
      = 1 / r := by
  unfold klCountableProfile klCountableTerm
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

/-- Kill: without a mass gap there is no uniform
exponential clustering rate; `1/r` beats every
`C exp (-μ r)` eventually. -/
theorem klCountableProfile_zero_mass_no_exp_rate :
    ¬ ∃ C μ : ℝ, 0 < μ ∧ ∀ r : ℝ, 1 ≤ r →
      klCountableProfile 0
          (fun n => if n = 0 then 1 else 0)
          (fun _ => 0) r
        ≤ C * Real.exp (-μ * r) := by
  rintro ⟨C, μ, hμ, hC⟩
  have hlim : Tendsto
      (fun r : ℝ => Real.exp (μ * r) / r)
      atTop atTop := by
    have h := tendsto_exp_mul_div_rpow_atTop 1 μ hμ
    simpa using h
  have hev := (hlim.eventually_gt_atTop C).and
    (eventually_ge_atTop (1 : ℝ))
  rw [eventually_atTop] at hev
  obtain ⟨R, hR⟩ := hev
  obtain ⟨hgt, hR1⟩ := hR R le_rfl
  have hR0 : (0 : ℝ) < R := by linarith
  have hle := hC R hR1
  rw [klCountableProfile_zero_mass_single hR0] at hle
  have hmul := mul_le_mul_of_nonneg_left hle
    (Real.exp_pos (μ * R)).le
  rw [mul_one_div] at hmul
  have hCeq : Real.exp (μ * R)
        * (C * Real.exp (-μ * R)) = C := by
    rw [mul_comm C (Real.exp (-μ * R)), ← mul_assoc,
      ← Real.exp_add]
    simp
  rw [hCeq] at hmul
  exact not_lt_of_ge hmul hgt

/-! ## The uniform clustering seat, assembled -/

/-- Uniform clustering on one face: one rate for every
truncation and the continuum limit, Wick factorisation,
Källén--Lehmann radial clustering to the constant term,
and the three kills -- constant term, spatial-only
separation, zero-mass exponential rate. -/
theorem uniform_clustering_continuum_seat
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    {w' m' : ℕ → ℝ} (hw' : ∀ n, 0 ≤ w' n)
    (hm' : ∀ n, 0 ≤ m' n) (hsum' : Summable w')
    (c0 : ℝ) :
    (∀ {ε : ℝ}, 0 < ε → ∃ R : ℝ,
      ∀ (N : ℕ) (x y : Fin 4 → ℝ),
        R ≤ |x 0 - y 0| →
        |(∑ m ∈ Finset.range N,
            continuumModeTerm w k m x y)| < ε
        ∧ |continuumModeKernel w k x y| < ε)
    ∧ (∀ a b c d : Fin 4 → ℝ,
        Tendsto (fun T : ℝ =>
            wickFourMoment (continuumModeKernel w k)
              (clusterTimeShift T a)
              (clusterTimeShift T b) c d)
          atTop (nhds (continuumModeKernel w k a b
            * continuumModeKernel w k c d)))
    ∧ Tendsto (fun r : ℝ =>
        klCountableProfile c0 w' m' r) atTop (nhds c0)
    ∧ (c0 ≠ 0 → ¬ Tendsto (fun T : ℝ =>
          klCountableKernel c0 w' m' (axisPoint T)
            (axisPoint 0)) atTop (nhds 0))
    ∧ ¬ Tendsto (fun s : ℝ =>
          continuumModeKernel
            (fun m => if m = 0 then 1 else 0)
            (fun _ => 0)
            (fun c => if c = 1 then s else 0)
            (fun _ => 0)) atTop (nhds 0)
    ∧ ¬ ∃ C μ : ℝ, 0 < μ ∧ ∀ r : ℝ, 1 ≤ r →
        klCountableProfile 0
            (fun n => if n = 0 then 1 else 0)
            (fun _ => 0) r
          ≤ C * Real.exp (-μ * r) :=
  ⟨fun hε => uniform_clustering_continuum_epsilon
      hw k hsum hε,
    fun a b c d => continuumWick_tendsto_factorised
      hw k hsum a b c d,
    klCountableProfile_tendsto_atTop hw' hm' hsum' c0,
    fun hc0 =>
      klCountableKernel_not_tendsto_zero_of_const_ne
        hw' hm' hsum' hc0,
    continuumModeKernel_not_spatial_clustering,
    klCountableProfile_zero_mass_no_exp_rate⟩

end ThetLogos
