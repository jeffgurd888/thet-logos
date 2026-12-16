import ThetLogos.UniformClusteringContinuumSeatPin

/-!
# Ledger 342 — mass-gap seat, non-degenerate
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledgers 339--341 named the mass-gap seat non-degenerate
as frontier. A gap bound alone is degenerate in three
ways: the bound may not be attained by any mode, the
attaining mode may carry zero weight, or the kernel may
vanish so every rate holds vacuously. This brick prices
non-degeneracy at the two seats already built, fence on
its face:

* `AttainedMassGap w m μ`: `μ > 0`, every mass is at
  least `μ`, and some mode attains `μ` with positive
  weight. Then `μ` is the greatest lower bound of the
  masses: no larger number bounds every mass below.
* Källén--Lehmann seat (ledger 340): the profile decay
  is two-sided at exactly the gap rate,
  `wⱼ exp (-μr)/r ≤ profile r - c₀ ≤ exp (-μr) (∑' w)/r`,
  equivalently `wⱼ/r ≤ exp (μr) (profile r - c₀) ≤ (∑' w)/r`.
  The rate is sharp: for every `μ' > μ`,
  `exp (μ'r) * r * (profile r - c₀) → ∞`, so no faster
  exponential rate bounds the profile. A stronger mass
  bound `μ + δ` improves the upper rate to `μ + δ`.
* Spectral seat (ledgers 338--339): the unit gap
  `ω = √(|k|²+1) ≥ 1` is attained exactly at the zero
  mode (`ω k = 1 ↔ k = 0`, else `ω k > 1`). On the time
  axis the kernel is a positive mode sum
  `∑' (wₘ/2ωₘ) exp (-ωₘ|T|)`; a positive-weight zero
  mode makes the rate exactly `1`, two-sided,
  `(wⱼ/2) exp (-T) ≤ K ≤ W exp (-T)`, and no faster
  rate holds. The diagonal is strictly positive, so
  the seat is not the zero kernel. If every frequency
  is at least `1 + δ`, the decay rate improves to
  `1 + δ` outright.
* Kills at full volume: `μ = 0` is never a
  non-degenerate gap; masses `μ + 1/(n+1)` obey the gap
  bound at `μ` with no attaining mode, so a bound is
  not a gap; all-zero weights give the constant profile
  and the zero kernel, where every rate is vacuous;
  modes bounded away from zero momentum never attain
  the unit rate.

FENCE ON ITS FACE: non-degeneracy is proved at the
countable Källén--Lehmann seat and the countable-mode
spectral seat only -- a sharp exponential rate for
those represented kernels. No Hamiltonian spectrum, no
interacting field, no mass gap for a represented
theory, NOT continuum QFT/Yang--Mills/Clay.
FRONTIER: test-function clustering assembly, profile
general-position RP, interacting continuum
construction, Hamiltonian gap seat.
-/
open MeasureTheory Filter Topology
namespace ThetLogos

/-! ## Attained mass gap: definition and greatest lower bound -/

/-- A non-degenerate mass gap at rate `μ`: positive,
every mass at least `μ`, and some mode attains `μ`
carrying positive spectral weight. -/
def AttainedMassGap (w m : ℕ → ℝ) (μ : ℝ) : Prop :=
  0 < μ ∧ (∀ n, μ ≤ m n) ∧ ∃ j, m j = μ ∧ 0 < w j

theorem attainedMassGap_pos {w m : ℕ → ℝ} {μ : ℝ}
    (h : AttainedMassGap w m μ) : 0 < μ :=
  h.1

theorem attainedMassGap_le_mass {w m : ℕ → ℝ} {μ : ℝ}
    (h : AttainedMassGap w m μ) (n : ℕ) : μ ≤ m n :=
  h.2.1 n

theorem attainedMassGap_exists {w m : ℕ → ℝ} {μ : ℝ}
    (h : AttainedMassGap w m μ) :
    ∃ j, m j = μ ∧ 0 < w j :=
  h.2.2

/-- The attained gap is the greatest lower bound of the
masses: any number bounding every mass below is at
most `μ`. -/
theorem attainedMassGap_isGreatest_lower_bound
    {w m : ℕ → ℝ} {μ : ℝ}
    (h : AttainedMassGap w m μ)
    {μ' : ℝ} (hμ' : ∀ n, μ' ≤ m n) : μ' ≤ μ := by
  obtain ⟨j, hj, -⟩ := h.2.2
  rw [← hj]
  exact hμ' j

/-- No rate above the attained gap bounds every mass. -/
theorem not_forall_gt_le_mass_of_attained
    {w m : ℕ → ℝ} {μ μ' : ℝ}
    (h : AttainedMassGap w m μ) (hgt : μ < μ') :
    ¬ ∀ n, μ' ≤ m n := by
  intro hμ'
  have := attainedMassGap_isGreatest_lower_bound h hμ'
  linarith

/-! ## Källén--Lehmann seat: two-sided sharp rate -/

/-- Lower bound: the attaining mode alone sits inside
the profile. -/
theorem klCountableProfile_sub_ge_attained
    {w m : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hsum : Summable w) {μ : ℝ}
    (hgap : AttainedMassGap w m μ)
    (c0 : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ j, 0 < w j ∧
      w j * Real.exp (-μ * r) / r
        ≤ klCountableProfile c0 w m r - c0 := by
  obtain ⟨j, hj, hwj⟩ := hgap.2.2
  refine ⟨j, hwj, ?_⟩
  have hm0 : ∀ n, 0 ≤ m n :=
    fun n => le_trans (le_of_lt hgap.1) (hgap.2.1 n)
  have hsingle : klCountableTerm w m j r
      ≤ ∑' n, klCountableTerm w m n r :=
    Summable.le_tsum
      (summable_klCountableTerm hw hm0 hsum hr) j
      (fun n _ => klCountableTerm_nonneg hw n hr)
  have hterm : klCountableTerm w m j r
      = w j * Real.exp (-μ * r) / r := by
    unfold klCountableTerm
    rw [hj]
  unfold klCountableProfile
  rw [add_sub_cancel_left, ← hterm]
  exact hsingle

/-- Upper bound at the gap rate (ledger 340, restated
for the profile excess). -/
theorem klCountableProfile_sub_le_gap
    {w m : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hsum : Summable w) {μ : ℝ}
    (hgap : AttainedMassGap w m μ)
    (c0 : ℝ) {r : ℝ} (hr : 0 < r) :
    klCountableProfile c0 w m r - c0
      ≤ Real.exp (-μ * r) * (∑' n, w n) / r := by
  have h := klCountableProfile_mass_gap_le hw hsum
    (le_of_lt hgap.1) hgap.2.1 c0 hr
  linarith

/-- Two-sided decay at exactly the gap rate. -/
theorem klCountableProfile_two_sided_gap
    {w m : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hsum : Summable w) {μ : ℝ}
    (hgap : AttainedMassGap w m μ)
    (c0 : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ j, 0 < w j ∧
      w j * Real.exp (-μ * r) / r
        ≤ klCountableProfile c0 w m r - c0 ∧
      klCountableProfile c0 w m r - c0
        ≤ Real.exp (-μ * r) * (∑' n, w n) / r := by
  obtain ⟨j, hwj, hge⟩ :=
    klCountableProfile_sub_ge_attained hw hsum hgap c0 hr
  exact ⟨j, hwj, hge,
    klCountableProfile_sub_le_gap hw hsum hgap c0 hr⟩

/-- Rescaled form: `exp (μr)` times the excess is
trapped between `wⱼ/r` and `(∑' w)/r`. -/
theorem klCountableProfile_exp_mul_bounds
    {w m : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hsum : Summable w) {μ : ℝ}
    (hgap : AttainedMassGap w m μ)
    (c0 : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ j, 0 < w j ∧
      w j / r ≤ Real.exp (μ * r)
        * (klCountableProfile c0 w m r - c0) ∧
      Real.exp (μ * r)
          * (klCountableProfile c0 w m r - c0)
        ≤ (∑' n, w n) / r := by
  obtain ⟨j, hwj, hge, hle⟩ :=
    klCountableProfile_two_sided_gap hw hsum hgap c0 hr
  refine ⟨j, hwj, ?_, ?_⟩
  · have hexp : (0:ℝ) < Real.exp (μ * r) := Real.exp_pos _
    have h := mul_le_mul_of_nonneg_left hge (le_of_lt hexp)
    rw [show Real.exp (μ * r)
        * (w j * Real.exp (-μ * r) / r) = w j / r by
      field_simp
      rw [← Real.exp_add]
      simp] at h
    exact h
  · have hexp : (0:ℝ) < Real.exp (μ * r) := Real.exp_pos _
    have h := mul_le_mul_of_nonneg_left hle (le_of_lt hexp)
    rw [show Real.exp (μ * r)
        * (Real.exp (-μ * r) * (∑' n, w n) / r)
        = (∑' n, w n) / r by
      field_simp
      rw [← Real.exp_add]
      simp] at h
    exact h

/-- The excess is strictly positive: the seat is not
the constant profile. -/
theorem klCountableProfile_sub_pos_of_attained
    {w m : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hsum : Summable w) {μ : ℝ}
    (hgap : AttainedMassGap w m μ)
    (c0 : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < klCountableProfile c0 w m r - c0 := by
  obtain ⟨j, hwj, hge⟩ :=
    klCountableProfile_sub_ge_attained hw hsum hgap c0 hr
  have hpos : 0 < w j * Real.exp (-μ * r) / r :=
    div_pos (mul_pos hwj (Real.exp_pos _)) hr
  linarith

/-- Sharpness: no faster exponential rate bounds the
profile; the rescaled excess at any `μ' > μ` diverges. -/
theorem klCountableProfile_no_faster_rate_tendsto
    {w m : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hsum : Summable w) {μ μ' : ℝ}
    (hgap : AttainedMassGap w m μ) (hgt : μ < μ')
    (c0 : ℝ) :
    Tendsto (fun r : ℝ => Real.exp (μ' * r) * r
        * (klCountableProfile c0 w m r - c0))
      atTop atTop := by
  obtain ⟨j, hj, hwj⟩ := hgap.2.2
  refine tendsto_atTop_mono' atTop
    (f₁ := fun r : ℝ => w j * Real.exp ((μ' - μ) * r)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    have hm0 : ∀ n, 0 ≤ m n :=
      fun n => le_trans (le_of_lt hgap.1) (hgap.2.1 n)
    have hsingle : klCountableTerm w m j r
        ≤ klCountableProfile c0 w m r - c0 := by
      unfold klCountableProfile
      rw [add_sub_cancel_left]
      exact Summable.le_tsum
        (summable_klCountableTerm hw hm0 hsum hr) j
        (fun n _ => klCountableTerm_nonneg hw n hr)
    have hterm : klCountableTerm w m j r
        = w j * Real.exp (-μ * r) / r := by
      unfold klCountableTerm
      rw [hj]
    rw [hterm] at hsingle
    have hcoef : (0:ℝ) ≤ Real.exp (μ' * r) * r :=
      mul_nonneg (Real.exp_nonneg _) (le_of_lt hr)
    have h := mul_le_mul_of_nonneg_left hsingle hcoef
    refine le_trans ?_ h
    rw [show Real.exp (μ' * r) * r
        * (w j * Real.exp (-μ * r) / r)
        = w j * Real.exp ((μ' - μ) * r) by
      field_simp
      rw [← Real.exp_add]
      ring_nf]
  · have hδ : 0 < μ' - μ := by linarith
    have h1 : Tendsto (fun r : ℝ => (μ' - μ) * r)
        atTop atTop :=
      Tendsto.const_mul_atTop hδ tendsto_id
    have h2 := Real.tendsto_exp_atTop.comp h1
    exact Tendsto.const_mul_atTop hwj h2

/-- Sharpness, bounded form: the rescaled excess at a
faster rate is not bounded above on `[1, ∞)`. -/
theorem klCountableProfile_not_bounded_faster_rate
    {w m : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hsum : Summable w) {μ μ' : ℝ}
    (hgap : AttainedMassGap w m μ) (hgt : μ < μ')
    (c0 : ℝ) :
    ¬ ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      Real.exp (μ' * r) * r
        * (klCountableProfile c0 w m r - c0) ≤ C := by
  rintro ⟨C, hC⟩
  have hlim := klCountableProfile_no_faster_rate_tendsto
    hw hsum hgap hgt c0
  obtain ⟨r, hrC, hr1⟩ :=
    ((hlim.eventually_gt_atTop C).and
      (eventually_ge_atTop (1:ℝ))).exists
  exact absurd (hC r hr1) (not_le_of_gt hrC)

/-- A stronger mass bound improves the upper rate. -/
theorem klCountableProfile_sub_le_gap_add
    {w m : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hsum : Summable w) {μ δ : ℝ}
    (hμ : 0 ≤ μ + δ) (hm : ∀ n, μ + δ ≤ m n)
    (c0 : ℝ) {r : ℝ} (hr : 0 < r) :
    klCountableProfile c0 w m r - c0
      ≤ Real.exp (-(μ + δ) * r) * (∑' n, w n) / r := by
  have h := klCountableProfile_mass_gap_le hw hsum
    hμ hm c0 hr
  linarith

/-! ## Kills: degenerate gaps -/

/-- **Kill.** Zero is never a non-degenerate gap. -/
theorem not_attainedMassGap_zero (w m : ℕ → ℝ) :
    ¬ AttainedMassGap w m 0 := by
  intro h
  exact lt_irrefl 0 h.1

/-- **Kill.** A gap bound need not be attained: masses
`μ + 1/(n+1)` all exceed `μ`, so no mode attains it,
whatever the weights. -/
theorem gap_bound_not_attained_example
    {μ : ℝ} (w : ℕ → ℝ) :
    (∀ n : ℕ, μ ≤ μ + 1 / (n + 1 : ℝ)) ∧
      ¬ AttainedMassGap w
        (fun n : ℕ => μ + 1 / (n + 1 : ℝ)) μ := by
  constructor
  · intro n
    have h : (0:ℝ) < 1 / (n + 1 : ℝ) := one_div_pos.mpr (by exact_mod_cast Nat.succ_pos n)
    linarith
  · rintro ⟨-, -, j, hj, -⟩
    have h : (0:ℝ) < 1 / (j + 1 : ℝ) := one_div_pos.mpr (by exact_mod_cast Nat.succ_pos j)
    simp only [] at hj
    linarith

/-- **Kill.** All-zero weights: the profile is the
constant term, every rate vacuous, no particle. -/
theorem klCountableProfile_zero_weights
    (c0 : ℝ) (m : ℕ → ℝ) (r : ℝ) :
    klCountableProfile c0 0 m r = c0 := by
  unfold klCountableProfile klCountableTerm
  simp

/-- The single-mode seat does attain its gap. -/
theorem attainedMassGap_single_mode
    {μ : ℝ} (hμ : 0 < μ) :
    AttainedMassGap
      (fun n => if n = 0 then 1 else 0)
      (fun _ => μ) μ :=
  ⟨hμ, fun _ => le_rfl, 0, rfl, by simp⟩

/-! ## Spectral seat: unit gap attained at the zero mode -/

/-- The unit frequency is attained exactly at zero
momentum. -/
theorem modeOmega_eq_one_iff (k : Fin 3 → ℝ) :
    modeOmega k = 1 ↔ k = 0 := by
  constructor
  · intro h
    have hsq := modeOmega_sq k
    rw [h] at hsq
    have hsum : (∑ c, k c ^ 2) = 0 := by linarith
    funext c
    have hc := (Finset.sum_eq_zero_iff_of_nonneg
      (fun c _ => sq_nonneg (k c))).mp hsum c
      (Finset.mem_univ c)
    simp only [Pi.zero_apply]
    exact pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp hc
  · intro h
    rw [h]
    exact modeOmega_zero_mode

/-- Every nonzero mode sits strictly above the gap. -/
theorem modeOmega_gt_one_of_ne_zero
    {k : Fin 3 → ℝ} (hk : k ≠ 0) :
    1 < modeOmega k :=
  lt_of_le_of_ne (modeOmega_ge_one k)
    (fun h => hk ((modeOmega_eq_one_iff k).mp h.symm))

theorem spatialPart_axisPoint (t : ℝ) :
    spatialPart (axisPoint t) = 0 := by
  funext c
  unfold spatialPart axisPoint
  simp [Fin.succ_ne_zero]

theorem spectralModePhase_axisPoint
    (k : Fin 3 → ℝ) (t : ℝ) :
    spectralModePhase k (axisPoint t) = 0 := by
  unfold spectralModePhase
  rw [spatialPart_axisPoint]
  simp

/-- On the time axis each mode contributes its diagonal
weight times its exponential decay, no phase. -/
theorem continuumModeTerm_axis_eq
    (w : ℕ → ℝ) (k : ℕ → Fin 3 → ℝ) (m : ℕ) (T : ℝ) :
    continuumModeTerm w k m (axisPoint T) (axisPoint 0)
      = continuumModeWeight w k m
        * Real.exp (-modeOmega (k m) * |T|) := by
  unfold continuumModeTerm continuumModeWeight
  rw [spectralModePhase_axisPoint, spectralModePhase_axisPoint,
    axisPoint_zero_apply, axisPoint_zero_apply, sub_zero]
  simp

theorem continuumModeKernel_axis_eq_tsum
    (w : ℕ → ℝ) (k : ℕ → Fin 3 → ℝ) (T : ℝ) :
    continuumModeKernel w k (axisPoint T) (axisPoint 0)
      = ∑' m, continuumModeWeight w k m
          * Real.exp (-modeOmega (k m) * |T|) := by
  unfold continuumModeKernel
  exact tsum_congr fun m =>
    continuumModeTerm_axis_eq w k m T

theorem continuumModeKernel_axis_nonneg
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (T : ℝ) :
    0 ≤ continuumModeKernel w k (axisPoint T) (axisPoint 0) := by
  rw [continuumModeKernel_axis_eq_tsum]
  exact tsum_nonneg fun m =>
    mul_nonneg (continuumModeWeight_nonneg hw k m)
      (Real.exp_nonneg _)

/-- Lower bound: a positive-weight zero mode decays at
exactly the unit rate inside the axis kernel. -/
theorem continuumModeKernel_axis_ge_zero_mode
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    {j : ℕ} (hkj : k j = 0) {T : ℝ} (hT : 0 ≤ T) :
    (w j / 2) * Real.exp (-T)
      ≤ continuumModeKernel w k (axisPoint T) (axisPoint 0) := by
  rw [continuumModeKernel_axis_eq_tsum]
  have hsingle : continuumModeWeight w k j
        * Real.exp (-modeOmega (k j) * |T|)
      ≤ ∑' m, continuumModeWeight w k m
          * Real.exp (-modeOmega (k m) * |T|) := by
    have hsumm : Summable fun m => continuumModeWeight w k m
        * Real.exp (-modeOmega (k m) * |T|) :=
      Summable.of_nonneg_of_le
        (fun m => mul_nonneg
          (continuumModeWeight_nonneg hw k m)
          (Real.exp_nonneg _))
        (fun m => by
          have hexp : Real.exp (-modeOmega (k m) * |T|) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have hnn := mul_nonneg
              (le_of_lt (modeOmega_pos (k m))) (abs_nonneg T)
            linarith
          calc continuumModeWeight w k m
                * Real.exp (-modeOmega (k m) * |T|)
              ≤ continuumModeWeight w k m * 1 :=
                mul_le_mul_of_nonneg_left hexp
                  (continuumModeWeight_nonneg hw k m)
            _ = continuumModeWeight w k m := mul_one _)
        hsum
    exact Summable.le_tsum hsumm j
      (fun m _ => mul_nonneg
        (continuumModeWeight_nonneg hw k m)
        (Real.exp_nonneg _))
  refine le_trans ?_ hsingle
  unfold continuumModeWeight
  rw [hkj, modeOmega_zero_mode, abs_of_nonneg hT,
    show w j / (2 * 1) * Real.exp (-1 * T)
      = (w j / 2) * Real.exp (-T) by ring_nf]

/-- Upper bound at the unit rate on the axis. -/
theorem continuumModeKernel_axis_le_gap
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    {T : ℝ} (hT : 0 ≤ T) :
    continuumModeKernel w k (axisPoint T) (axisPoint 0)
      ≤ (∑' m, continuumModeWeight w k m) * Real.exp (-T) := by
  have h := continuumModeKernel_abs_le_decay hw k hsum
    (axisPoint T) (axisPoint 0)
  rw [axisPoint_zero_apply, axisPoint_zero_apply,
    sub_zero, abs_of_nonneg hT] at h
  exact le_trans (le_abs_self _) h

/-- Two-sided unit-rate decay on the axis when a
positive-weight zero mode is present. -/
theorem continuumModeKernel_axis_two_sided_gap
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    {j : ℕ} (hkj : k j = 0) (hwj : 0 < w j)
    {T : ℝ} (hT : 0 ≤ T) :
    (w j / 2) * Real.exp (-T)
        ≤ continuumModeKernel w k (axisPoint T) (axisPoint 0) ∧
      continuumModeKernel w k (axisPoint T) (axisPoint 0)
        ≤ (∑' m, continuumModeWeight w k m)
          * Real.exp (-T) :=
  ⟨continuumModeKernel_axis_ge_zero_mode hw k hsum hkj hT,
    continuumModeKernel_axis_le_gap hw k hsum hT⟩

/-- The diagonal is strictly positive when some mode
carries positive weight: the seat is not the zero
kernel, so its rate is not vacuous. -/
theorem continuumModeKernel_diagonal_pos
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    {j : ℕ} (hwj : 0 < w j) (x : Fin 4 → ℝ) :
    0 < continuumModeKernel w k x x := by
  rw [continuumModeKernel_self]
  have hsingle : continuumModeWeight w k j
      ≤ ∑' m, continuumModeWeight w k m :=
    Summable.le_tsum hsum j
      (fun m _ => continuumModeWeight_nonneg hw k m)
  have hpos : 0 < continuumModeWeight w k j :=
    div_pos hwj (by positivity [modeOmega_pos (k j)])
  linarith

/-- Sharpness at the spectral seat: no faster rate
bounds the axis kernel when the zero mode carries
positive weight. -/
theorem continuumModeKernel_axis_no_faster_rate_tendsto
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    {j : ℕ} (hkj : k j = 0) (hwj : 0 < w j)
    {μ' : ℝ} (hgt : 1 < μ') :
    Tendsto (fun T : ℝ => Real.exp (μ' * T)
        * continuumModeKernel w k (axisPoint T) (axisPoint 0))
      atTop atTop := by
  refine tendsto_atTop_mono' atTop
    (f₁ := fun T : ℝ => (w j / 2) * Real.exp ((μ' - 1) * T)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
    have hge := continuumModeKernel_axis_ge_zero_mode
      hw k hsum hkj hT
    have hcoef : (0:ℝ) ≤ Real.exp (μ' * T) :=
      Real.exp_nonneg _
    have h := mul_le_mul_of_nonneg_left hge hcoef
    refine le_trans ?_ h
    rw [show Real.exp (μ' * T) * ((w j / 2) * Real.exp (-T))
        = (w j / 2) * Real.exp ((μ' - 1) * T) by
      rw [show Real.exp (μ' * T) * ((w j / 2) * Real.exp (-T))
          = (w j / 2)
            * (Real.exp (μ' * T) * Real.exp (-T)) by ring,
        ← Real.exp_add]
      ring_nf]
  · have hδ : 0 < μ' - 1 := by linarith
    have h1 : Tendsto (fun T : ℝ => (μ' - 1) * T)
        atTop atTop :=
      Tendsto.const_mul_atTop hδ tendsto_id
    have h2 := Real.tendsto_exp_atTop.comp h1
    exact Tendsto.const_mul_atTop
      (by linarith : (0:ℝ) < w j / 2) h2

/-- Term bound at any rate below every frequency. -/
theorem continuumModeTerm_abs_le_rate
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ) {γ : ℝ}
    (hγ : ∀ m, γ ≤ modeOmega (k m))
    (m : ℕ) (x y : Fin 4 → ℝ) :
    |continuumModeTerm w k m x y|
      ≤ continuumModeWeight w k m
        * Real.exp (-γ * |x 0 - y 0|) := by
  unfold continuumModeTerm continuumModeWeight
  have hcoef : 0 ≤ w m / (2 * modeOmega (k m)) :=
    div_nonneg (hw m) (by positivity [modeOmega_pos (k m)])
  have hcos : |Real.cos (spectralModePhase (k m) x
      - spectralModePhase (k m) y)| ≤ 1 :=
    Real.abs_cos_le_one _
  have hexpnn : 0 ≤ Real.exp (-modeOmega (k m) * |x 0 - y 0|) :=
    Real.exp_nonneg _
  have hexple : Real.exp (-modeOmega (k m) * |x 0 - y 0|)
      ≤ Real.exp (-γ * |x 0 - y 0|) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (hγ m)
      (abs_nonneg (x 0 - y 0))
    linarith
  calc |(w m / (2 * modeOmega (k m)))
        * Real.cos (spectralModePhase (k m) x
            - spectralModePhase (k m) y)
        * Real.exp (-modeOmega (k m) * |x 0 - y 0|)|
      = (w m / (2 * modeOmega (k m)))
        * |Real.cos (spectralModePhase (k m) x
            - spectralModePhase (k m) y)|
        * Real.exp (-modeOmega (k m) * |x 0 - y 0|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hcoef,
          abs_of_nonneg hexpnn]
    _ ≤ (w m / (2 * modeOmega (k m))) * 1
        * Real.exp (-γ * |x 0 - y 0|) := by
        apply mul_le_mul _ hexple (Real.exp_nonneg _)
          (mul_nonneg hcoef (by norm_num))
        exact mul_le_mul_of_nonneg_left hcos hcoef
    _ = (w m / (2 * modeOmega (k m)))
        * Real.exp (-γ * |x 0 - y 0|) := by ring

/-- Frequencies bounded below by `1 + δ` improve the
kernel decay rate to `1 + δ` outright. -/
theorem continuumModeKernel_abs_le_gap_add
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    {δ : ℝ} (hδ : ∀ m, 1 + δ ≤ modeOmega (k m))
    (x y : Fin 4 → ℝ) :
    |continuumModeKernel w k x y|
      ≤ (∑' m, continuumModeWeight w k m)
        * Real.exp (-(1 + δ) * |x 0 - y 0|) := by
  have h1 : |continuumModeKernel w k x y|
      ≤ ∑' m, continuumModeWeight w k m
          * Real.exp (-(1 + δ) * |x 0 - y 0|) := by
    unfold continuumModeKernel
    refine le_trans ?_ (Summable.tsum_le_tsum
      (fun m => continuumModeTerm_abs_le_rate hw k hδ m x y)
      (summable_continuumModeTerm hw k hsum x y |>.abs)
      (hsum.mul_right _))
    rw [← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm
      ((summable_continuumModeTerm hw k hsum x y).norm)
  rwa [tsum_mul_right] at h1

/-- **Kill.** Modes bounded away from zero momentum
never attain the unit rate. -/
theorem modeOmega_not_attained_of_ne_zero
    {k : ℕ → Fin 3 → ℝ} (hk : ∀ m, k m ≠ 0) :
    ¬ ∃ m, modeOmega (k m) = 1 := by
  rintro ⟨m, hm⟩
  exact hk m ((modeOmega_eq_one_iff (k m)).mp hm)

/-- **Kill.** All-zero weights: the spectral kernel is
identically zero and its diagonal is not positive. -/
theorem continuumModeKernel_zero_weights_not_diagonal_pos
    (k : ℕ → Fin 3 → ℝ) (x : Fin 4 → ℝ) :
    continuumModeKernel 0 k x x = 0 ∧
      ¬ 0 < continuumModeKernel 0 k x x := by
  rw [continuumModeKernel_zero_weights]
  exact ⟨rfl, lt_irrefl 0⟩

/-! ## The non-degenerate gap seat, assembled -/

/-- The mass-gap seat, non-degenerate, on one face:
attained gap is the greatest lower bound, KL profile
decay is two-sided and sharp at the gap rate, and the
spectral axis kernel with a positive-weight zero mode
decays two-sided at exactly the unit rate with
positive diagonal. -/
theorem mass_gap_seat_nondegenerate
    {w m : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hsum : Summable w) {μ : ℝ}
    (hgap : AttainedMassGap w m μ) (c0 : ℝ)
    {ws : ℕ → ℝ} (hws : ∀ n, 0 ≤ ws n)
    (k : ℕ → Fin 3 → ℝ)
    (hsums : Summable (continuumModeWeight ws k))
    {j : ℕ} (hkj : k j = 0) (hwj : 0 < ws j) :
    (∀ μ' : ℝ, (∀ n, μ' ≤ m n) → μ' ≤ μ)
    ∧ (∀ r : ℝ, 0 < r → ∃ j', 0 < w j' ∧
        w j' * Real.exp (-μ * r) / r
          ≤ klCountableProfile c0 w m r - c0 ∧
        klCountableProfile c0 w m r - c0
          ≤ Real.exp (-μ * r) * (∑' n, w n) / r)
    ∧ (∀ μ' : ℝ, μ < μ' →
        Tendsto (fun r : ℝ => Real.exp (μ' * r) * r
            * (klCountableProfile c0 w m r - c0))
          atTop atTop)
    ∧ (∀ T : ℝ, 0 ≤ T →
        (ws j / 2) * Real.exp (-T)
            ≤ continuumModeKernel ws k
                (axisPoint T) (axisPoint 0) ∧
          continuumModeKernel ws k (axisPoint T) (axisPoint 0)
            ≤ (∑' n, continuumModeWeight ws k n)
              * Real.exp (-T))
    ∧ (∀ x : Fin 4 → ℝ,
        0 < continuumModeKernel ws k x x) :=
  ⟨fun μ' hμ' =>
      attainedMassGap_isGreatest_lower_bound hgap hμ',
    fun r hr =>
      klCountableProfile_two_sided_gap hw hsum hgap c0 hr,
    fun μ' hgt =>
      klCountableProfile_no_faster_rate_tendsto
        hw hsum hgap hgt c0,
    fun T hT =>
      continuumModeKernel_axis_two_sided_gap
        hws k hsums hkj hwj hT,
    fun x =>
      continuumModeKernel_diagonal_pos hws k hsums hwj x⟩

end ThetLogos
