import Mathlib.Tactic
import ThetLogos.ThermalStringSlackFifthFieldPin

/-!
# InfiniteRelaxationToZeroPin — entropy production tendsto 0

Ledger 287 census (ruler) 17,332/917. NO CLAIM, dials 1/4,
move 0. Plain relaxation seat with logical names: entropy
production `σ(t) = σ₀ • exp(-rate t)` at initial production
`σ₀ ≥ 0` and relaxation rate `rate`. At positive rate it is
nonnegative (second-law shape at this seat), strictly
decreasing in time when `σ₀ > 0`, and tends to `0` as
`t → ∞` — equilibrium is reached in the infinite-time
limit. Kills at same volume: at every finite time
production is still strictly positive when `σ₀ > 0` (zero
is asymptotic, never attained); zero rate never relaxes;
negative rate grows. This is a finite relaxation seat
only — no Gibbs/KMS state, no thermodynamic limit, and no
interacting statement is proved;
`InteractingOSMeasureStatement` /
`InteractingWightmanStatement` remain unproved. NOT a
continuum interacting QFT, NOT Yang–Mills, NOT Clay.
-/
namespace ThetLogos

/-- Entropy production under exponential relaxation:
initial production `σ₀`, relaxation rate `rate`, time `t`. -/
noncomputable def entropyProductionRelaxation
    (σ₀ rate t : ℝ) : ℝ :=
  σ₀ * Real.exp (-rate * t)

/-- Initial production is the time-zero value. -/
theorem entropyProductionRelaxation_zero_time
    (σ₀ rate : ℝ) :
    entropyProductionRelaxation σ₀ rate 0 = σ₀ := by
  simp [entropyProductionRelaxation]

/-- Second-law shape at this seat: nonnegative initial
production stays nonnegative at every time and rate. -/
theorem entropyProductionRelaxation_nonneg
    {σ₀ : ℝ} (hσ : 0 ≤ σ₀) (rate t : ℝ) :
    0 ≤ entropyProductionRelaxation σ₀ rate t :=
  mul_nonneg hσ (Real.exp_pos _).le

/-- Positive initial production stays strictly positive
at every finite time. -/
theorem entropyProductionRelaxation_pos
    {σ₀ : ℝ} (hσ : 0 < σ₀) (rate t : ℝ) :
    0 < entropyProductionRelaxation σ₀ rate t :=
  mul_pos hσ (Real.exp_pos _)

/-- Advancing time multiplies production by the pure
relaxation factor. -/
theorem entropyProductionRelaxation_add_time
    (σ₀ rate t u : ℝ) :
    entropyProductionRelaxation σ₀ rate (t + u)
      = entropyProductionRelaxation σ₀ rate t
        * Real.exp (-rate * u) := by
  unfold entropyProductionRelaxation
  rw [show -rate * (t + u) = -rate * t + -rate * u by ring,
    Real.exp_add]
  ring

/-- Positive rate: production strictly decreases over any
positive time step, when initial production is positive. -/
theorem entropyProductionRelaxation_strictAnti_step
    {σ₀ rate : ℝ} (hσ : 0 < σ₀) (hrate : 0 < rate)
    (t : ℝ) {u : ℝ} (hu : 0 < u) :
    entropyProductionRelaxation σ₀ rate (t + u)
      < entropyProductionRelaxation σ₀ rate t := by
  rw [entropyProductionRelaxation_add_time]
  have hpos := entropyProductionRelaxation_pos hσ rate t
  have hexp : Real.exp (-rate * u) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < rate * u := mul_pos hrate hu
    linarith
  nlinarith [mul_lt_mul_of_pos_left hexp hpos]

/-- **Infinite relaxation to zero:** at positive rate,
entropy production tends to `0` as time tends to infinity,
for every initial production. -/
theorem entropyProductionRelaxation_tendsto_zero
    (σ₀ : ℝ) {rate : ℝ} (hrate : 0 < rate) :
    Filter.Tendsto (entropyProductionRelaxation σ₀ rate)
      Filter.atTop (nhds 0) := by
  have h2 : Filter.Tendsto (fun t : ℝ => Real.exp (-rate * t))
      Filter.atTop (nhds 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.Tendsto.const_mul_atTop hrate
        Filter.tendsto_id)).congr
      (fun t => by simp [neg_mul])
  have h3 := h2.const_mul σ₀
  have hfun : (fun t : ℝ => σ₀ * Real.exp (-rate * t))
      = entropyProductionRelaxation σ₀ rate := rfl
  rw [← hfun]
  simpa only [mul_zero] using h3

/-- Rate is read off the production ratio over one time
unit: log-ratio is `-rate`, independent of initial production. -/
theorem entropyProductionRelaxation_log_ratio
    {σ₀ : ℝ} (hσ : 0 < σ₀) (rate t : ℝ) :
    Real.log (entropyProductionRelaxation σ₀ rate (t + 1)
      / entropyProductionRelaxation σ₀ rate t) = -rate := by
  rw [entropyProductionRelaxation_add_time]
  have hpos := entropyProductionRelaxation_pos hσ rate t
  rw [mul_div_cancel_left₀ _ (ne_of_gt hpos)]
  simp [Real.log_exp]

/-- Kill: zero is asymptotic only — at positive initial
production, no finite time attains zero production, at
any rate. Infinite relaxation is necessary, not a shortcut. -/
theorem entropyProductionRelaxation_ne_zero_finite_time
    {σ₀ : ℝ} (hσ : 0 < σ₀) (rate t : ℝ) :
    entropyProductionRelaxation σ₀ rate t ≠ 0 :=
  ne_of_gt (entropyProductionRelaxation_pos hσ rate t)

/-- Kill: zero relaxation rate never relaxes — production
is constant at its initial value. -/
theorem entropyProductionRelaxation_zero_rate
    (σ₀ t : ℝ) :
    entropyProductionRelaxation σ₀ 0 t = σ₀ := by
  simp [entropyProductionRelaxation]

/-- Kill: zero rate with positive initial production does
not tend to zero. -/
theorem entropyProductionRelaxation_zero_rate_not_tendsto_zero
    {σ₀ : ℝ} (hσ : 0 < σ₀) :
    ¬ Filter.Tendsto (entropyProductionRelaxation σ₀ 0)
      Filter.atTop (nhds 0) := by
  intro h
  have hconst : Filter.Tendsto
      (entropyProductionRelaxation σ₀ 0)
      Filter.atTop (nhds σ₀) := by
    have hfun : entropyProductionRelaxation σ₀ 0
        = fun _ : ℝ => σ₀ := by
      funext t
      exact entropyProductionRelaxation_zero_rate σ₀ t
    rw [hfun]
    exact tendsto_const_nhds
  have heq : σ₀ = 0 := tendsto_nhds_unique hconst h
  exact absurd heq (ne_of_gt hσ)

/-- Kill: negative relaxation rate grows production above
its initial value at positive time. -/
theorem entropyProductionRelaxation_negative_rate_grows
    {σ₀ rate : ℝ} (hσ : 0 < σ₀) (hrate : rate < 0)
    {t : ℝ} (ht : 0 < t) :
    σ₀ < entropyProductionRelaxation σ₀ rate t := by
  unfold entropyProductionRelaxation
  have hexp : 1 < Real.exp (-rate * t) := by
    rw [Real.one_lt_exp_iff]
    exact mul_pos (by linarith) ht
  nlinarith [mul_lt_mul_of_pos_left hexp hσ]

/-- Zero initial production is equilibrium already:
production is identically zero and tends to zero at
every rate. -/
theorem entropyProductionRelaxation_zero_initial
    (rate t : ℝ) :
    entropyProductionRelaxation 0 rate t = 0 := by
  simp [entropyProductionRelaxation]

def InfiniteRelaxationToZeroCeiling : Prop := True
end ThetLogos
