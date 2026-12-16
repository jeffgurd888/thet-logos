import ThetLogos.HamiltonianGapSeatPin

/-!
# Ledger 351 — Arbitrary-measure Källén–Lehmann converse seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledgers 340 and 350 named the arbitrary-measure
Källén--Lehmann converse as frontier: ledger 340 built only
the countable discrete positive spectral measure. This brick
builds the arbitrary finite positive spectral-measure seat
and proves the converse direction that is kernel-checkable
at this seat -- the necessary conditions every represented
profile must obey:

* For an arbitrary finite positive measure `μ` on mass
  space, supported a.e. on nonnegative masses, the profile
  `c₀ + (∫ exp(-mr) dμ)/r` is a genuine radial kernel off
  the diagonal. Dirac masses give the one-mode seat, sums
  of Dirac masses give exactly the countable seat of ledger
  340, and finite mixtures are included outright. No
  discreteness is assumed anywhere.
* Necessary conditions (the converse direction): the
  Laplace numerator `g(r) = ∫ exp(-mr) dμ` is nonnegative,
  antitone, bounded by the total mass, mass-gap priced when
  the measure is supported above `μ₀`, and completely
  monotone in forward-difference form -- every iterated
  forward difference `∫ exp(-mr)(1-exp(-mh))ᵏ dμ` is
  nonnegative. The profile is antitone, tends to `c₀` at
  large separation, and is reflection positive on the time
  axis outright when `c₀ ≥ 0`, for arbitrary `μ`.
* Obstruction, arbitrary-measure form: boundedness near
  the diagonal forces `μ = 0` (the Laplace numerator tends
  to the total mass as `r → 0⁺`), decay forces `c₀ = 0`,
  and both together force the represented kernel to be
  identically zero. The diagonal singularity is the price
  of any nonzero positive spectral measure with decay,
  discrete or not.
* Kills at full volume: a Dirac mass at negative mass
  grows rather than decays; a negative constant term
  destroys reflection positivity at one point; a nonzero
  measure makes the profile strictly exceed `c₀` at every
  separation, so no nonzero represented profile is
  constant.

FENCE ON ITS FACE: this is the arbitrary finite positive
spectral-measure seat plus its necessary conditions. It
does not prove Bernstein sufficiency -- that an arbitrary
completely monotone numerator arises from such a measure
remains FRONTIER -- and does not prove general-position
reflection positivity of the radial profile (killed at
ledger 348), a positive-measure realization of the
interacting family, or a represented-theory mass gap.
No interacting field, no mass gap for Yang--Mills, NOT
continuum QFT/Yang--Mills/Clay. FRONTIER: Bernstein
sufficiency, interacting permutation symmetry, measure
realization, Hamiltonian completion.
-/
open MeasureTheory Filter Topology
namespace ThetLogos

/-! ## Arbitrary finite positive spectral measure -/

/-- Laplace numerator of an arbitrary spectral measure. -/
noncomputable def klMeasureLaplace (μ : Measure ℝ)
    (r : ℝ) : ℝ :=
  ∫ m, Real.exp (-m * r) ∂μ

/-- Arbitrary-measure Källén--Lehmann profile
`c₀ + (∫ exp(-mr) dμ)/r`. -/
noncomputable def klMeasureProfile (c0 : ℝ)
    (μ : Measure ℝ) (r : ℝ) : ℝ :=
  c0 + klMeasureLaplace μ r / r

/-- Radial kernel represented by an arbitrary-measure
profile, diagonal convention `c₀`. -/
noncomputable def klMeasureKernel (c0 : ℝ)
    (μ : Measure ℝ) (x y : Fin 4 → ℝ) : ℝ :=
  if x = y then c0
  else klMeasureProfile c0 μ
    (Real.sqrt (euclidSqDist x y))

theorem integrable_exp_neg_mul_of_ae_nonneg
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ m ∂μ, 0 ≤ m) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun m => Real.exp (-m * r)) μ := by
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [hμ] with m hm
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  have := mul_nonneg hm hr
  linarith

theorem klMeasureLaplace_nonneg {μ : Measure ℝ}
    (r : ℝ) : 0 ≤ klMeasureLaplace μ r :=
  integral_nonneg fun m => Real.exp_nonneg _

theorem klMeasureLaplace_le_total {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ : ∀ᵐ m ∂μ, 0 ≤ m)
    {r : ℝ} (hr : 0 ≤ r) :
    klMeasureLaplace μ r ≤ (μ Set.univ).toReal := by
  unfold klMeasureLaplace
  calc (∫ m, Real.exp (-m * r) ∂μ)
      ≤ ∫ _m, (1 : ℝ) ∂μ := by
        apply integral_mono_ae
          (integrable_exp_neg_mul_of_ae_nonneg hμ hr)
          (integrable_const 1)
        filter_upwards [hμ] with m hm
        rw [← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        have := mul_nonneg hm hr
        linarith
    _ = (μ Set.univ).toReal := by
        rw [integral_const, smul_eq_mul, mul_one, measureReal_def]

theorem klMeasureLaplace_antitone {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ : ∀ᵐ m ∂μ, 0 ≤ m)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    klMeasureLaplace μ s ≤ klMeasureLaplace μ r := by
  unfold klMeasureLaplace
  apply integral_mono_ae
    (integrable_exp_neg_mul_of_ae_nonneg hμ
      (le_trans hr hrs))
    (integrable_exp_neg_mul_of_ae_nonneg hμ hr)
  filter_upwards [hμ] with m hm
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_left hrs hm
  linarith

theorem klMeasureLaplace_mass_gap_le {μ : Measure ℝ}
    [IsFiniteMeasure μ] {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀)
    (hμ : ∀ᵐ m ∂μ, μ₀ ≤ m) {r : ℝ} (hr : 0 ≤ r) :
    klMeasureLaplace μ r
      ≤ Real.exp (-μ₀ * r) * (μ Set.univ).toReal := by
  have hμ0 : ∀ᵐ m ∂μ, 0 ≤ m :=
    hμ.mono fun m hm => le_trans hμ₀ hm
  unfold klMeasureLaplace
  calc (∫ m, Real.exp (-m * r) ∂μ)
      ≤ ∫ _m, Real.exp (-μ₀ * r) ∂μ := by
        apply integral_mono_ae
          (integrable_exp_neg_mul_of_ae_nonneg hμ0 hr)
          (integrable_const _)
        filter_upwards [hμ] with m hm
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_right hm hr
        linarith
    _ = Real.exp (-μ₀ * r) * (μ Set.univ).toReal := by
        rw [integral_const, smul_eq_mul, mul_comm, measureReal_def]

theorem klMeasureLaplace_zero {μ : Measure ℝ}
    [IsFiniteMeasure μ] :
    klMeasureLaplace μ 0 = (μ Set.univ).toReal := by
  unfold klMeasureLaplace
  simp [integral_const, smul_eq_mul, measureReal_def]

/-- The Laplace numerator tends to the total mass at the
diagonal: dominated convergence, bound `1`. -/
theorem tendsto_klMeasureLaplace_nhdsGT_zero
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ m ∂μ, 0 ≤ m) :
    Tendsto (klMeasureLaplace μ) (𝓝[>] 0)
      (nhds (μ Set.univ).toReal) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (l := 𝓝[>] (0 : ℝ))
    (F := fun r m => Real.exp (-m * r))
    (bound := fun _ => (1 : ℝ))
    (Filter.Eventually.of_forall fun r => by fun_prop)
    (by filter_upwards [self_mem_nhdsWithin] with r hr
        filter_upwards [hμ] with m hm
        rw [Real.norm_eq_abs,
          abs_of_nonneg (Real.exp_nonneg _)]
        rw [← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        have := mul_nonneg hm (le_of_lt hr)
        linarith)
    (integrable_const 1)
    (by filter_upwards [hμ] with m _
        have hcont : Continuous
            (fun r : ℝ => Real.exp (-m * r)) := by
          fun_prop
        have h2 : Tendsto (fun r : ℝ => Real.exp (-m * r))
            (𝓝[>] 0) (nhds 1) := by
          have := (hcont.tendsto (0 : ℝ)).mono_left
            (nhdsWithin_le_nhds (a := (0 : ℝ))
              (s := Set.Ioi 0))
          simpa using this
        exact h2)
  have h2 : Tendsto (fun r : ℝ =>
        ∫ m, Real.exp (-m * r) ∂μ) (𝓝[>] 0)
      (nhds (∫ _m, (1 : ℝ) ∂μ)) := h
  rw [integral_const, smul_eq_mul, mul_one,
    measureReal_def] at h2
  exact h2

/-! ## Complete monotonicity: the necessary condition -/

/-- Iterated forward difference of the Laplace numerator,
in integral form. -/
noncomputable def klForwardDiff (μ : Measure ℝ)
    (r h : ℝ) (k : ℕ) : ℝ :=
  ∫ m, Real.exp (-m * r) * (1 - Real.exp (-m * h)) ^ k ∂μ

theorem klForwardDiff_zero (μ : Measure ℝ) (r h : ℝ) :
    klForwardDiff μ r h 0 = klMeasureLaplace μ r := by
  unfold klForwardDiff klMeasureLaplace
  simp

theorem klForwardDiff_nonneg {μ : Measure ℝ}
    (hμ : ∀ᵐ m ∂μ, 0 ≤ m) {r h : ℝ} (hh : 0 ≤ h)
    (k : ℕ) : 0 ≤ klForwardDiff μ r h k := by
  unfold klForwardDiff
  apply integral_nonneg_of_ae
  filter_upwards [hμ] with m hm
  apply mul_nonneg (Real.exp_nonneg _)
  apply pow_nonneg
  have hexp : Real.exp (-m * h) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have := mul_nonneg hm hh
    linarith
  linarith

theorem klForwardDiff_succ {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ : ∀ᵐ m ∂μ, 0 ≤ m)
    {r h : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ h) (k : ℕ) :
    klForwardDiff μ r h (k + 1)
      = klForwardDiff μ r h k
        - klForwardDiff μ (r + h) h k := by
  have hint : ∀ s : ℝ, 0 ≤ s →
      Integrable (fun m => Real.exp (-m * s)
        * (1 - Real.exp (-m * h)) ^ k) μ := by
    intro s hs
    refine Integrable.of_bound
      (by fun_prop) 1 ?_
    filter_upwards [hμ] with m hm
    have hexp1 : Real.exp (-m * s) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have := mul_nonneg hm hs
      linarith
    have hexp2 : Real.exp (-m * h) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have := mul_nonneg hm hh
      linarith
    have hbase : 0 ≤ 1 - Real.exp (-m * h) := by linarith
    have hpow : (1 - Real.exp (-m * h)) ^ k ≤ 1 :=
      pow_le_one₀ hbase (by
        have := Real.exp_nonneg (-m * h); linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.exp_nonneg _) (pow_nonneg hbase k))]
    calc Real.exp (-m * s) * (1 - Real.exp (-m * h)) ^ k
        ≤ 1 * 1 :=
          mul_le_mul hexp1 hpow (pow_nonneg hbase k)
            (by norm_num)
      _ = 1 := mul_one 1
  unfold klForwardDiff
  rw [← integral_sub (hint r hr) (hint (r + h) (by linarith))]
  apply integral_congr_ae
  filter_upwards with m
  have hexp : Real.exp (-m * (r + h))
      = Real.exp (-m * r) * Real.exp (-m * h) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp, pow_succ]
  ring

theorem klForwardDiff_le_laplace {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ : ∀ᵐ m ∂μ, 0 ≤ m)
    {r h : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ h) (k : ℕ) :
    klForwardDiff μ r h k ≤ klMeasureLaplace μ r := by
  unfold klForwardDiff klMeasureLaplace
  apply integral_mono_ae
  · refine Integrable.of_bound
      (by fun_prop) 1 ?_
    filter_upwards [hμ] with m hm
    have hexp1 : Real.exp (-m * r) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have := mul_nonneg hm hr
      linarith
    have hexp2 : Real.exp (-m * h) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have := mul_nonneg hm hh
      linarith
    have hbase : 0 ≤ 1 - Real.exp (-m * h) := by linarith
    have hpow : (1 - Real.exp (-m * h)) ^ k ≤ 1 :=
      pow_le_one₀ hbase (by
        have := Real.exp_nonneg (-m * h); linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.exp_nonneg _) (pow_nonneg hbase k))]
    calc Real.exp (-m * r) * (1 - Real.exp (-m * h)) ^ k
        ≤ 1 * 1 :=
          mul_le_mul hexp1 hpow (pow_nonneg hbase k)
            (by norm_num)
      _ = 1 := mul_one 1
  · exact integrable_exp_neg_mul_of_ae_nonneg hμ hr
  · filter_upwards [hμ] with m hm
    have hexp2 : Real.exp (-m * h) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have := mul_nonneg hm hh
      linarith
    have hbase : 0 ≤ 1 - Real.exp (-m * h) := by linarith
    have hpow : (1 - Real.exp (-m * h)) ^ k ≤ 1 :=
      pow_le_one₀ hbase (by
        have := Real.exp_nonneg (-m * h); linarith)
    calc Real.exp (-m * r) * (1 - Real.exp (-m * h)) ^ k
        ≤ Real.exp (-m * r) * 1 :=
          mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)
      _ = Real.exp (-m * r) := mul_one _

/-! ## The represented profile and kernel -/

theorem klMeasureProfile_nonneg_sub {μ : Measure ℝ}
    (c0 : ℝ) {r : ℝ} (hr : 0 < r) :
    0 ≤ klMeasureProfile c0 μ r - c0 := by
  unfold klMeasureProfile
  rw [add_sub_cancel_left]
  exact div_nonneg (klMeasureLaplace_nonneg r) (le_of_lt hr)

theorem klMeasureProfile_le {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ : ∀ᵐ m ∂μ, 0 ≤ m)
    (c0 : ℝ) {r : ℝ} (hr : 0 < r) :
    klMeasureProfile c0 μ r
      ≤ c0 + (μ Set.univ).toReal / r := by
  unfold klMeasureProfile
  refine add_le_add le_rfl ?_
  exact div_le_div_of_nonneg_right
    (klMeasureLaplace_le_total hμ (le_of_lt hr))
    (le_of_lt hr)

theorem klMeasureProfile_antitone {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ : ∀ᵐ m ∂μ, 0 ≤ m)
    (c0 : ℝ) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    klMeasureProfile c0 μ s ≤ klMeasureProfile c0 μ r := by
  have hs : 0 < s := lt_of_lt_of_le hr hrs
  unfold klMeasureProfile
  refine add_le_add le_rfl ?_
  calc klMeasureLaplace μ s / s
      ≤ klMeasureLaplace μ r / s :=
        div_le_div_of_nonneg_right
          (klMeasureLaplace_antitone hμ (le_of_lt hr) hrs)
          (le_of_lt hs)
    _ ≤ klMeasureLaplace μ r / r :=
        div_le_div_of_nonneg_left
          (klMeasureLaplace_nonneg r) hr hrs

theorem klMeasureProfile_mass_gap_le {μ : Measure ℝ}
    [IsFiniteMeasure μ] {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀)
    (hμ : ∀ᵐ m ∂μ, μ₀ ≤ m) (c0 : ℝ) {r : ℝ} (hr : 0 < r) :
    klMeasureProfile c0 μ r
      ≤ c0 + Real.exp (-μ₀ * r) * (μ Set.univ).toReal / r := by
  unfold klMeasureProfile
  refine add_le_add le_rfl ?_
  exact div_le_div_of_nonneg_right
    (klMeasureLaplace_mass_gap_le hμ₀ hμ (le_of_lt hr))
    (le_of_lt hr)

theorem klMeasureKernel_self (c0 : ℝ) (μ : Measure ℝ)
    (x : Fin 4 → ℝ) :
    klMeasureKernel c0 μ x x = c0 := by
  simp [klMeasureKernel]

theorem klMeasureKernel_symm (c0 : ℝ) (μ : Measure ℝ)
    (x y : Fin 4 → ℝ) :
    klMeasureKernel c0 μ x y = klMeasureKernel c0 μ y x := by
  by_cases h : x = y
  · rw [h]
  · rw [klMeasureKernel, klMeasureKernel,
      if_neg h, if_neg (Ne.symm h), euclidSqDist_symm]

theorem klMeasureKernel_axisPoint (c0 : ℝ) (μ : Measure ℝ)
    {s t : ℝ} (h : s ≠ t) :
    klMeasureKernel c0 μ (axisPoint s) (axisPoint t)
      = klMeasureProfile c0 μ |s - t| := by
  have hne : axisPoint s ≠ axisPoint t := by
    intro heq
    apply h
    have := congrFun heq 0
    rwa [axisPoint_zero_apply, axisPoint_zero_apply] at this
  rw [klMeasureKernel, if_neg hne]
  congr 1
  unfold euclidSqDist axisPoint
  rw [Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero, Real.sqrt_sq_eq_abs]

theorem klMeasureKernel_refl_axisPoint (c0 : ℝ)
    (μ : Measure ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    klMeasureKernel c0 μ (reflPoint (axisPoint s))
        (axisPoint t)
      = klMeasureProfile c0 μ (s + t) := by
  have hne : reflPoint (axisPoint s) ≠ axisPoint t := by
    intro heq
    have h0 := congrFun heq 0
    unfold reflPoint at h0
    simp [axisPoint] at h0
    linarith
  rw [klMeasureKernel, if_neg hne,
    euclidSqDist_reflPoint, spatialSqDist_axisPoint,
    axisPoint_zero_apply, axisPoint_zero_apply, add_zero,
    Real.sqrt_sq_eq_abs,
    abs_of_pos (by linarith : (0 : ℝ) < s + t)]

/-! ## Discrete seats embedded -/

theorem klMeasureProfile_dirac {w : ℝ} (hw : 0 ≤ w)
    (c0 m0 r : ℝ) :
    klMeasureProfile c0
        (ENNReal.ofReal w • Measure.dirac m0) r
      = c0 + w * Real.exp (-m0 * r) / r := by
  unfold klMeasureProfile klMeasureLaplace
  rw [integral_smul_measure, integral_dirac]
  simp [ENNReal.toReal_ofReal hw, smul_eq_mul, mul_div_assoc]

theorem klMeasureProfile_countable {w m : ℕ → ℝ}
    (hw : ∀ n, 0 ≤ w n) (c0 r : ℝ) :
    klMeasureProfile c0
        (Measure.sum fun n =>
          ENNReal.ofReal (w n) • Measure.dirac (m n)) r
      = klCountableProfile c0 w m r := by
  unfold klMeasureProfile klMeasureLaplace
    klCountableProfile klCountableTerm
  rw [integral_sum_dirac (fun n => ENNReal.ofReal_ne_top)]
  rw [tsum_div_const]
  congr 1
  congr 1
  apply tsum_congr
  intro n
  simp [ENNReal.toReal_ofReal (hw n), smul_eq_mul,
    mul_div_assoc]

theorem klMeasureProfile_finite {N : ℕ} (c0 : ℝ)
    {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i)
    (m : Fin N → ℝ) (r : ℝ) :
    klMeasureProfile c0
        (Measure.sum fun n =>
          ENNReal.ofReal
            (if h : n < N then w ⟨n, h⟩ else 0)
            • Measure.dirac
              (if h : n < N then m ⟨n, h⟩ else 0)) r
      = klProfile c0 w m r := by
  rw [klMeasureProfile_countable
    (fun n => by
      by_cases h : n < N
      · simp [h, hw ⟨n, h⟩]
      · simp [h])]
  exact klCountableProfile_finite c0 w m r

theorem klMeasureKernel_const (c0 : ℝ) (x y : Fin 4 → ℝ) :
    klMeasureKernel c0 0 x y = constKernel c0 x y := by
  by_cases h : x = y
  · rw [h, klMeasureKernel_self]
    rfl
  · rw [klMeasureKernel, if_neg h]
    unfold klMeasureProfile klMeasureLaplace constKernel
    simp

/-! ## Decay and the arbitrary-measure obstruction -/

theorem klMeasureKernel_tendsto_axisPoint
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ m ∂μ, 0 ≤ m) (c0 : ℝ) :
    Tendsto (fun T : ℝ =>
      klMeasureKernel c0 μ (axisPoint T) (axisPoint 0))
      atTop (nhds c0) := by
  have hformula : ∀ᶠ T : ℝ in atTop,
      klMeasureKernel c0 μ (axisPoint T) (axisPoint 0)
        = klMeasureProfile c0 μ T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [klMeasureKernel_axisPoint c0 μ (ne_of_gt hT)]
    simp [abs_of_pos hT]
  rw [tendsto_congr' hformula]
  have hdiff : Tendsto
      (fun T : ℝ => klMeasureProfile c0 μ T - c0)
      atTop (nhds 0) := by
    refine squeeze_zero_norm'
      (a := fun T : ℝ => (μ Set.univ).toReal * T⁻¹) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have hnn := klMeasureProfile_nonneg_sub (μ := μ) c0 hT
      have hle := klMeasureProfile_le hμ c0 hT
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hle2 : klMeasureProfile c0 μ T - c0
          ≤ (μ Set.univ).toReal / T := by linarith
      refine le_trans hle2 ?_
      rw [div_eq_mul_inv]
    · simpa using tendsto_inv_atTop_zero.const_mul
        (μ Set.univ).toReal
  have hlim : Tendsto
      (fun T : ℝ => (klMeasureProfile c0 μ T - c0) + c0)
      atTop (nhds (0 + c0)) :=
    hdiff.add tendsto_const_nhds
  show Tendsto (fun T : ℝ => klMeasureProfile c0 μ T)
    atTop (nhds c0)
  simpa only [sub_add_cancel, zero_add] using hlim

theorem klMeasureKernel_const_eq_zero_of_decay
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ m ∂μ, 0 ≤ m) {c0 : ℝ}
    (h : Tendsto (fun T : ℝ =>
      klMeasureKernel c0 μ (axisPoint T) (axisPoint 0))
      atTop (nhds 0)) : c0 = 0 :=
  (tendsto_nhds_unique h
    (klMeasureKernel_tendsto_axisPoint hμ c0)).symm

/-- **Obstruction, diagonal side, arbitrary-measure
form.** Any nonzero positive spectral measure makes the
represented kernel unbounded near the diagonal. -/
theorem klMeasureKernel_not_bounded_near_diagonal
    (c0 : ℝ) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ m ∂μ, 0 ≤ m) (hμ0 : μ ≠ 0) :
    ∀ B : ℝ, ∃ t : ℝ, 0 < t ∧
      B < klMeasureKernel c0 μ (axisPoint t) (axisPoint 0) := by
  intro B
  have htotal : 0 < (μ Set.univ).toReal := by
    rw [ENNReal.toReal_pos_iff]
    constructor
    · by_contra h
      push_neg at h
      apply hμ0
      ext s _
      have h1 : μ s ≤ μ Set.univ :=
        measure_mono (Set.subset_univ s)
      have h2 : μ Set.univ = 0 := le_antisymm h bot_le
      simp [le_antisymm (h2 ▸ h1) bot_le]
    · exact lt_top_iff_ne_top.mpr (measure_ne_top μ _)
  -- Laplace numerator is at least half the total mass
  -- close enough to the diagonal.
  have hlim := tendsto_klMeasureLaplace_nhdsGT_zero hμ
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (μ Set.univ).toReal / 2 < klMeasureLaplace μ t :=
    hlim.eventually (Ioi_mem_nhds
      (show (μ Set.univ).toReal / 2
          < (μ Set.univ).toReal by linarith))
  set ε : ℝ := (μ Set.univ).toReal
    / (2 * (|B - c0| + 1)) with hεdef
  have hε : 0 < ε := by
    rw [hεdef]
    apply div_pos htotal
    have := abs_nonneg (B - c0)
    positivity
  obtain ⟨t, hlap, htε, htpos⟩ :=
    (hev.and ((eventually_nhdsWithin_of_eventually_nhds
      (Iio_mem_nhds hε)).and self_mem_nhdsWithin)).exists
  refine ⟨t, htpos, ?_⟩
  rw [klMeasureKernel_axisPoint c0 μ (ne_of_gt htpos)]
  simp only [sub_zero, abs_of_pos htpos]
  unfold klMeasureProfile
  have hdiv : (|B - c0| + 1)
      < klMeasureLaplace μ t / t := by
    rw [lt_div_iff₀ htpos]
    have h1 : (|B - c0| + 1) * t
        < (|B - c0| + 1) * ε :=
      mul_lt_mul_of_pos_left htε (by
        have := abs_nonneg (B - c0); linarith)
    have h2 : (|B - c0| + 1) * ε
        = (μ Set.univ).toReal / 2 := by
      rw [hεdef]
      field_simp
    linarith
  have hB : B - c0 ≤ |B - c0| := le_abs_self _
  linarith

theorem klMeasureKernel_eq_zero_measure_of_bounded
    (c0 : ℝ) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ m ∂μ, 0 ≤ m)
    (hB : ∃ B : ℝ, ∀ t : ℝ, 0 < t →
      klMeasureKernel c0 μ (axisPoint t) (axisPoint 0)
        ≤ B) : μ = 0 := by
  obtain ⟨B, hB⟩ := hB
  by_contra hμ0
  obtain ⟨t, ht, hgt⟩ :=
    klMeasureKernel_not_bounded_near_diagonal c0 hμ hμ0 B
  exact absurd (hB t ht) (not_le.mpr hgt)

/-- **Arbitrary-measure obstruction.** Bounded near the
diagonal plus decay forces an arbitrary positive
Källén--Lehmann representation to be identically zero. -/
theorem klMeasureKernel_eq_zero_of_bounded_and_decay
    {c0 : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ m ∂μ, 0 ≤ m)
    (hB : ∃ B : ℝ, ∀ t : ℝ, 0 < t →
      klMeasureKernel c0 μ (axisPoint t) (axisPoint 0)
        ≤ B)
    (hdecay : Tendsto (fun T : ℝ =>
      klMeasureKernel c0 μ (axisPoint T) (axisPoint 0))
      atTop (nhds 0))
    (x y : Fin 4 → ℝ) :
    klMeasureKernel c0 μ x y = 0 := by
  have hc0 : c0 = 0 :=
    klMeasureKernel_const_eq_zero_of_decay hμ hdecay
  have hμ0 : μ = 0 :=
    klMeasureKernel_eq_zero_measure_of_bounded c0 hμ hB
  rw [hμ0, klMeasureKernel_const, hc0]
  rfl

/-! ## Reflection positivity on the time axis -/

/-- **Arbitrary-measure representation RP.** An arbitrary
finite positive spectral measure with nonnegative constant
term is reflection positive on the time axis, outright:
each mass mode is, by the Laplace representation, and
positivity integrates over the measure. -/
theorem klMeasureKernel_axis_reflected_psd
    {c0 : ℝ} (hc0 : 0 ≤ c0) {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ : ∀ᵐ m ∂μ, 0 ≤ m)
    {k : ℕ} (t : Fin k → ℝ) (ht : ∀ i, 0 < t i)
    (a : Fin k → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
        * ((klMeasureKernel c0 μ
            (reflPoint (axisPoint (t i)))
            (axisPoint (t j)) : ℝ) : ℂ)) = r := by
  obtain ⟨r0, hr0, hconst⟩ :=
    constKernel_reflected_psd hc0
      (fun i => axisPoint (t i)) a
  -- The mode form at mass `m`, as a function of `m`.
  set G : ℝ → ℂ := fun m =>
    ∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
      * ((Real.exp (-m * (t i + t j))
          / (t i + t j) : ℝ) : ℂ) with hG
  have hGpsd : ∀ m : ℝ, ∃ r : ℝ, 0 ≤ r ∧ G m = r := by
    intro m
    obtain ⟨r, hr, hform⟩ :=
      klMode_axis_reflected_psd t ht a
        (show (0 : ℝ) ≤ 1 by norm_num)
    refine ⟨r, hr, ?_⟩
    rw [hG]
    simp only [one_mul] at hform ⊢
    exact hform
  have hGint : Integrable G μ := by
    refine Integrable.of_bound (by fun_prop)
      (∑ i, ∑ j, ‖a i‖ * ‖a j‖ / (t i + t j)) ?_
    filter_upwards [hμ] with m hm
    rw [hG]
    calc ‖∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
          * ((Real.exp (-m * (t i + t j))
              / (t i + t j) : ℝ) : ℂ)‖
        ≤ ∑ i, ∑ j, ‖(starRingEnd ℂ) (a i) * a j
            * ((Real.exp (-m * (t i + t j))
                / (t i + t j) : ℝ) : ℂ)‖ :=
          le_trans (norm_sum_le _ _)
            (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ ≤ ∑ i, ∑ j, ‖a i‖ * ‖a j‖ / (t i + t j) := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          have hd : (0 : ℝ) < t i + t j := by
            linarith [ht i, ht j]
          have hexp : Real.exp (-m * (t i + t j)) ≤ 1 := by
            rw [← Real.exp_zero]
            apply Real.exp_le_exp.mpr
            have := mul_nonneg hm (le_of_lt hd)
            linarith
          rw [norm_mul, norm_mul, RCLike.norm_conj,
            Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg (Real.exp_nonneg _)
              (le_of_lt hd))]
          calc ‖a i‖ * ‖a j‖
                * (Real.exp (-m * (t i + t j)) / (t i + t j))
              ≤ ‖a i‖ * ‖a j‖ * (1 / (t i + t j)) := by
                apply mul_le_mul_of_nonneg_left _
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                exact div_le_div_of_nonneg_right hexp
                  (le_of_lt hd)
            _ = ‖a i‖ * ‖a j‖ / (t i + t j) := by ring
  have hGim : (∫ m, G m ∂μ).im = 0 := by
    show RCLike.im (∫ m, G m ∂μ) = 0
    rw [← integral_im hGint]
    apply integral_eq_zero_of_ae
    filter_upwards with m
    obtain ⟨r, -, hr⟩ := hGpsd m
    rw [hr]
    simp
  have hGre : 0 ≤ (∫ m, G m ∂μ).re := by
    show 0 ≤ RCLike.re (∫ m, G m ∂μ)
    rw [← integral_re hGint]
    apply integral_nonneg_of_ae
    filter_upwards with m
    obtain ⟨r, hr0, hr⟩ := hGpsd m
    rw [hr]
    simpa using hr0
  refine ⟨r0 + (∫ m, G m ∂μ).re,
    add_nonneg hr0 hGre, ?_⟩
  have hsplit : (∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
        * ((klMeasureKernel c0 μ
            (reflPoint (axisPoint (t i)))
            (axisPoint (t j)) : ℝ) : ℂ))
      = (∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
          * ((constKernel c0
              (reflPoint (axisPoint (t i)))
              (axisPoint (t j)) : ℝ) : ℂ))
        + ∫ m, G m ∂μ := by
    have hterm : ∀ i j : Fin k,
        (starRingEnd ℂ) (a i) * a j
            * ((klMeasureKernel c0 μ
                (reflPoint (axisPoint (t i)))
                (axisPoint (t j)) : ℝ) : ℂ)
          = (starRingEnd ℂ) (a i) * a j
              * ((constKernel c0
                  (reflPoint (axisPoint (t i)))
                  (axisPoint (t j)) : ℝ) : ℂ)
            + ∫ m, (starRingEnd ℂ) (a i) * a j
                * ((Real.exp (-m * (t i + t j))
                    / (t i + t j) : ℝ) : ℂ) ∂μ := by
      intro i j
      have hd : (0 : ℝ) < t i + t j := by
        linarith [ht i, ht j]
      rw [klMeasureKernel_refl_axisPoint c0 μ (ht i) (ht j)]
      unfold klMeasureProfile klMeasureLaplace constKernel
      rw [← integral_div]
      push_cast
      rw [mul_add]
      congr 1
      rw [← integral_complex_ofReal,
        ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with m
      push_cast
      ring
    have hint : ∀ i j : Fin k,
        Integrable (fun m => (starRingEnd ℂ) (a i) * a j
          * ((Real.exp (-m * (t i + t j))
              / (t i + t j) : ℝ) : ℂ)) μ := by
      intro i j
      have hd : (0 : ℝ) < t i + t j := by
        linarith [ht i, ht j]
      refine Integrable.of_bound (by fun_prop)
        (‖a i‖ * ‖a j‖ / (t i + t j)) ?_
      filter_upwards [hμ] with m hm
      have hexp : Real.exp (-m * (t i + t j)) ≤ 1 := by
        rw [← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        have := mul_nonneg hm (le_of_lt hd)
        linarith
      rw [norm_mul, norm_mul, RCLike.norm_conj,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (Real.exp_nonneg _)
          (le_of_lt hd))]
      calc ‖a i‖ * ‖a j‖
            * (Real.exp (-m * (t i + t j)) / (t i + t j))
          ≤ ‖a i‖ * ‖a j‖ * (1 / (t i + t j)) := by
            apply mul_le_mul_of_nonneg_left _
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            exact div_le_div_of_nonneg_right hexp
              (le_of_lt hd)
        _ = ‖a i‖ * ‖a j‖ / (t i + t j) := by ring
    calc (∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
          * ((klMeasureKernel c0 μ
              (reflPoint (axisPoint (t i)))
              (axisPoint (t j)) : ℝ) : ℂ))
        = ∑ i, ∑ j, ((starRingEnd ℂ) (a i) * a j
            * ((constKernel c0
                (reflPoint (axisPoint (t i)))
                (axisPoint (t j)) : ℝ) : ℂ)
          + ∫ m, (starRingEnd ℂ) (a i) * a j
              * ((Real.exp (-m * (t i + t j))
                  / (t i + t j) : ℝ) : ℂ) ∂μ) :=
          Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => hterm i j
      _ = (∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
            * ((constKernel c0
                (reflPoint (axisPoint (t i)))
                (axisPoint (t j)) : ℝ) : ℂ))
          + ∑ i, ∑ j, ∫ m, (starRingEnd ℂ) (a i) * a j
              * ((Real.exp (-m * (t i + t j))
                  / (t i + t j) : ℝ) : ℂ) ∂μ := by
          conv_lhs =>
            arg 2
            ext i
            rw [Finset.sum_add_distrib]
          rw [Finset.sum_add_distrib]
      _ = (∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
            * ((constKernel c0
                (reflPoint (axisPoint (t i)))
                (axisPoint (t j)) : ℝ) : ℂ))
          + ∫ m, G m ∂μ := by
          congr 1
          rw [hG, integral_finsetSum _
            (fun i _ => integrable_finsetSum _
              fun j _ => hint i j)]
          apply Finset.sum_congr rfl
          intro i _
          rw [integral_finsetSum _
            (fun j _ => hint i j)]
  rw [hsplit, hconst]
  have hGeq : (∫ m, G m ∂μ)
      = ((∫ m, G m ∂μ).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [hGim]
  rw [hGeq, Complex.ofReal_add]
  simp

/-! ## Kills -/

/-- **Kill.** A nonzero represented profile is never
constant: it strictly exceeds `c₀` at every separation. -/
theorem klMeasureProfile_gt_of_ne_zero
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ m ∂μ, 0 ≤ m) (hμ0 : μ ≠ 0)
    (c0 : ℝ) {r : ℝ} (hr : 0 < r) :
    c0 < klMeasureProfile c0 μ r := by
  haveI : NeZero μ := ⟨hμ0⟩
  have hlap : 0 < klMeasureLaplace μ r :=
    integral_exp_pos
      (integrable_exp_neg_mul_of_ae_nonneg hμ (le_of_lt hr))
  unfold klMeasureProfile
  have : 0 < klMeasureLaplace μ r / r :=
    div_pos hlap hr
  linarith

/-- **Kill.** A Dirac mass at negative mass destroys
decay: the profile grows like `exp(r)/r`. -/
theorem klMeasureProfile_negative_mass_tendsto :
    Tendsto (fun r : ℝ => klMeasureProfile 0
        (ENNReal.ofReal 1 • Measure.dirac (-1)) r)
      atTop atTop := by
  have heq : ∀ r : ℝ, klMeasureProfile 0
        (ENNReal.ofReal 1 • Measure.dirac (-1)) r
      = Real.exp r / r := by
    intro r
    rw [klMeasureProfile_dirac (by norm_num)]
    simp
  rw [tendsto_congr' (Filter.Eventually.of_forall heq)]
  simpa using Real.tendsto_exp_div_pow_atTop 1

/-- **Kill.** A negative constant term destroys reflection
positivity already at one point. -/
theorem klMeasureKernel_negative_const_not_psd
    {c0 : ℝ} (hc0 : c0 < 0) :
    ¬ ∃ r : ℝ, 0 ≤ r ∧
      (∑ i : Fin 1, ∑ j : Fin 1,
        (starRingEnd ℂ) (1 : ℂ) * 1
        * ((klMeasureKernel c0 0
            (reflPoint (axisPoint 1))
            (axisPoint 1) : ℝ) : ℂ)) = r := by
  rintro ⟨r, hr, hform⟩
  rw [klMeasureKernel_const] at hform
  simp only [constKernel, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton,
    map_one, one_mul] at hform
  have : (c0 : ℂ) = r := hform
  have hre := congrArg Complex.re this
  simp at hre
  linarith

/-! ## The converse seat, assembled -/

/-- The arbitrary-measure Källén--Lehmann converse seat on
one face: discrete seats embedded, complete monotonicity
of the Laplace numerator, axis reflection positivity
outright, decay to the constant term, and the
bounded-plus-decay obstruction forcing the represented
kernel to vanish. Bernstein sufficiency is not claimed. -/
theorem arbitrary_measure_kl_converse_seat
    {c0 : ℝ} (hc0 : 0 ≤ c0) {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ : ∀ᵐ m ∂μ, 0 ≤ m) :
    (∀ {w m : ℕ → ℝ}, (∀ n, 0 ≤ w n) → ∀ r : ℝ,
        klMeasureProfile c0
            (Measure.sum fun n =>
              ENNReal.ofReal (w n) • Measure.dirac (m n)) r
          = klCountableProfile c0 w m r)
    ∧ (∀ {r h : ℝ}, 0 ≤ h → ∀ k : ℕ,
        0 ≤ klForwardDiff μ r h k)
    ∧ (∀ {k : ℕ} (t : Fin k → ℝ),
        (∀ i, 0 < t i) → ∀ a : Fin k → ℂ,
        ∃ r : ℝ, 0 ≤ r ∧
          (∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
            * ((klMeasureKernel c0 μ
                (reflPoint (axisPoint (t i)))
                (axisPoint (t j)) : ℝ) : ℂ)) = r)
    ∧ Tendsto (fun T : ℝ =>
        klMeasureKernel c0 μ (axisPoint T) (axisPoint 0))
        atTop (nhds c0)
    ∧ ((∃ B : ℝ, ∀ t : ℝ, 0 < t →
          klMeasureKernel c0 μ
            (axisPoint t) (axisPoint 0) ≤ B)
        → Tendsto (fun T : ℝ =>
            klMeasureKernel c0 μ
              (axisPoint T) (axisPoint 0))
            atTop (nhds 0)
        → ∀ x y : Fin 4 → ℝ,
            klMeasureKernel c0 μ x y = 0) :=
  ⟨fun hw r => klMeasureProfile_countable hw c0 r,
    fun hh k => klForwardDiff_nonneg hμ hh k,
    fun t ht a =>
      klMeasureKernel_axis_reflected_psd hc0 hμ t ht a,
    klMeasureKernel_tendsto_axisPoint hμ c0,
    fun hB hdecay x y =>
      klMeasureKernel_eq_zero_of_bounded_and_decay
        hμ hB hdecay x y⟩

end ThetLogos
