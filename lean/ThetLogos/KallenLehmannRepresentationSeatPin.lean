import ThetLogos.ContinuumModeLimitSeatPin

/-!
# Ledger 340 — Källén–Lehmann representation seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledgers 337--339 named the Källén--Lehmann representation
as frontier: ledger 337 priced only finite positive mixtures
`c₀ + ∑ wᵢ exp(-mᵢr)/r`, while ledgers 338--339 built a
spectral seat paying with rotation covariance. This brick
builds the countable positive spectral-measure seat itself:

* For nonnegative weights `wₙ`, nonnegative masses `mₙ`,
  and summable total weight, the countable profile
  `c₀ + ∑' wₙ exp(-mₙr)/r` is a genuine radial kernel off
  the diagonal. Finite mixtures are its finite-support
  special case; the constant and Bessel/Yukawa seats are
  included outright.
* Finite partial profiles converge to it, uniformly on
  `r ≥ δ > 0`, with tail-weight error control. The profile
  is antitone in separation, has a mass-gap exponential
  bound when every mass is at least `μ > 0`, and tends to
  `c₀` at large separation.
* If `c₀ ≥ 0`, it is reflection positive on the time axis
  outright: every finite partial mixture is, by the Laplace
  representation of each Yukawa mode, and positivity
  survives the limit.
* The ledger-337 obstruction extends from finite to
  countable spectral measures: boundedness near the
  diagonal forces every weight to vanish, decay forces
  `c₀ = 0`, and both together force the represented kernel
  to be identically zero. The diagonal singularity is the
  price of a nonzero positive spectral measure with decay.
* Kills at full volume: summability cannot be dropped
  (constant zero-mass partial profiles grow like `N/r`);
  a negative spectral weight makes the profile negative;
  a negative mass makes it grow rather than decay. Under
  bounded masses, summability of the represented terms
  conversely forces summability of the weights.

FENCE ON ITS FACE: this is the countable discrete positive
spectral-measure representation seat. It does not prove
that an arbitrary radial reflection-positive profile has
such a representation (the general Källén--Lehmann /
Bernstein converse for arbitrary measures remains
FRONTIER), does not prove general-position reflection
positivity of the radial profile, and does not identify a
continuum spectral integral with `K₁(r)/r`. No interacting
field, no mass gap for Yang--Mills, NOT continuum
QFT/Yang--Mills/Clay. FRONTIER: arbitrary-measure
Källén--Lehmann converse, profile identification / Fourier
integral seat, general-position profile RP, uniform
clustering continuum limit, mass-gap seat non-degenerate.
-/
open MeasureTheory Filter Topology
namespace ThetLogos

/-! ## Countable positive spectral measure: profile and kernel -/

/-- One countable Källén--Lehmann spectral mode. -/
noncomputable def klCountableTerm (w m : ℕ → ℝ) (n : ℕ)
    (r : ℝ) : ℝ :=
  w n * Real.exp (-m n * r) / r

/-- Countable Källén--Lehmann profile
`c₀ + ∑' wₙ exp(-mₙr)/r`. -/
noncomputable def klCountableProfile (c0 : ℝ)
    (w m : ℕ → ℝ) (r : ℝ) : ℝ :=
  c0 + ∑' n, klCountableTerm w m n r

/-- Radial kernel represented by a countable
Källén--Lehmann profile, with diagonal convention `c₀`.
The possible diagonal singularity is priced below. -/
noncomputable def klCountableKernel (c0 : ℝ)
    (w m : ℕ → ℝ) (x y : Fin 4 → ℝ) : ℝ :=
  if x = y then c0
  else klCountableProfile c0 w m
    (Real.sqrt (euclidSqDist x y))

theorem klCountableTerm_nonneg {w m : ℕ → ℝ}
    (hw : ∀ n, 0 ≤ w n) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    0 ≤ klCountableTerm w m n r :=
  div_nonneg (mul_nonneg (hw n) (Real.exp_nonneg _))
    (le_of_lt hr)

theorem klCountableTerm_le {w m : ℕ → ℝ}
    (hw : ∀ n, 0 ≤ w n) (hm : ∀ n, 0 ≤ m n)
    (n : ℕ) {r : ℝ} (hr : 0 < r) :
    klCountableTerm w m n r ≤ w n / r := by
  unfold klCountableTerm
  apply div_le_div_of_nonneg_right _ (le_of_lt hr)
  have hexp : Real.exp (-m n * r) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have := mul_nonneg (hm n) (le_of_lt hr)
    linarith
  calc w n * Real.exp (-m n * r)
      ≤ w n * 1 :=
        mul_le_mul_of_nonneg_left hexp (hw n)
    _ = w n := mul_one _

theorem summable_klCountableTerm {w m : ℕ → ℝ}
    (hw : ∀ n, 0 ≤ w n) (hm : ∀ n, 0 ≤ m n)
    (hsum : Summable w) {r : ℝ} (hr : 0 < r) :
    Summable fun n => klCountableTerm w m n r :=
  Summable.of_norm_bounded (hsum.div_const r) fun n => by
    rw [Real.norm_eq_abs,
      abs_of_nonneg (klCountableTerm_nonneg hw n hr)]
    exact klCountableTerm_le hw hm n hr

theorem klCountableProfile_nonneg_sub {w m : ℕ → ℝ}
    (hw : ∀ n, 0 ≤ w n) (hm : ∀ n, 0 ≤ m n)
    (hsum : Summable w) (c0 : ℝ) {r : ℝ} (hr : 0 < r) :
    0 ≤ klCountableProfile c0 w m r - c0 := by
  unfold klCountableProfile
  rw [add_sub_cancel_left]
  exact tsum_nonneg fun n =>
    klCountableTerm_nonneg hw n hr

theorem klCountableProfile_le {w m : ℕ → ℝ}
    (hw : ∀ n, 0 ≤ w n) (hm : ∀ n, 0 ≤ m n)
    (hsum : Summable w) (c0 : ℝ) {r : ℝ} (hr : 0 < r) :
    klCountableProfile c0 w m r
      ≤ c0 + (∑' n, w n) / r := by
  unfold klCountableProfile
  refine add_le_add le_rfl ?_
  calc (∑' n, klCountableTerm w m n r)
      ≤ ∑' n, w n / r :=
        Summable.tsum_le_tsum
          (fun n => klCountableTerm_le hw hm n hr)
          (summable_klCountableTerm hw hm hsum hr)
          (hsum.div_const r)
    _ = (∑' n, w n) / r := tsum_div_const

theorem tendsto_partial_klCountableProfile
    {w m : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hm : ∀ n, 0 ≤ m n) (hsum : Summable w)
    (c0 : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun N : ℕ => c0
        + ∑ n ∈ Finset.range N, klCountableTerm w m n r)
      atTop (nhds (klCountableProfile c0 w m r)) := by
  have h := (summable_klCountableTerm hw hm hsum hr).hasSum
  have hlim := h.tendsto_sum_nat
  unfold klCountableProfile
  exact tendsto_const_nhds.add hlim

theorem klCountableProfile_sub_partial_abs_le
    {w m : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hm : ∀ n, 0 ≤ m n) (hsum : Summable w)
    (c0 : ℝ) (N : ℕ) {r : ℝ} (hr : 0 < r) :
    |klCountableProfile c0 w m r
        - (c0 + ∑ n ∈ Finset.range N,
            klCountableTerm w m n r)|
      ≤ (∑' n, w (n + N)) / r := by
  have hterm := summable_klCountableTerm hw hm hsum hr
  have htail : Summable fun n =>
      klCountableTerm w m (n + N) r :=
    (summable_nat_add_iff N).mpr hterm
  have hsplit := hterm.sum_add_tsum_nat_add N
  have hdiff : klCountableProfile c0 w m r
        - (c0 + ∑ n ∈ Finset.range N,
            klCountableTerm w m n r)
      = ∑' n, klCountableTerm w m (n + N) r := by
    unfold klCountableProfile
    rw [← hsplit]
    ring
  rw [hdiff, abs_of_nonneg (tsum_nonneg fun n =>
    klCountableTerm_nonneg hw (n + N) hr)]
  calc (∑' n, klCountableTerm w m (n + N) r)
      ≤ ∑' n, w (n + N) / r :=
        Summable.tsum_le_tsum
          (fun n => klCountableTerm_le hw hm (n + N) hr)
          htail (((summable_nat_add_iff N).mpr hsum).div_const r)
    _ = (∑' n, w (n + N)) / r := tsum_div_const

theorem klCountableProfile_antitone {w m : ℕ → ℝ}
    (hw : ∀ n, 0 ≤ w n) (hm : ∀ n, 0 ≤ m n)
    (hsum : Summable w) (c0 : ℝ)
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    klCountableProfile c0 w m s
      ≤ klCountableProfile c0 w m r := by
  have hs : 0 < s := lt_of_lt_of_le hr hrs
  unfold klCountableProfile
  refine add_le_add le_rfl ?_
  apply Summable.tsum_le_tsum _ 
    (summable_klCountableTerm hw hm hsum hs)
    (summable_klCountableTerm hw hm hsum hr)
  intro n
  unfold klCountableTerm
  have hexp : Real.exp (-m n * s)
      ≤ Real.exp (-m n * r) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hrs (hm n)
    linarith
  calc w n * Real.exp (-m n * s) / s
      ≤ w n * Real.exp (-m n * r) / s :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp (hw n))
          (le_of_lt hs)
    _ ≤ w n * Real.exp (-m n * r) / r :=
        div_le_div_of_nonneg_left
          (mul_nonneg (hw n) (Real.exp_nonneg _)) hr hrs

theorem klCountableProfile_mass_gap_le {w m : ℕ → ℝ}
    (hw : ∀ n, 0 ≤ w n) (hsum : Summable w)
    {μ : ℝ} (hμ : 0 ≤ μ) (hm : ∀ n, μ ≤ m n)
    (c0 : ℝ) {r : ℝ} (hr : 0 < r) :
    klCountableProfile c0 w m r
      ≤ c0 + Real.exp (-μ * r) * (∑' n, w n) / r := by
  have hm0 : ∀ n, 0 ≤ m n :=
    fun n => le_trans hμ (hm n)
  have hterm_le : ∀ n, klCountableTerm w m n r
      ≤ Real.exp (-μ * r) * w n / r := by
    intro n
    unfold klCountableTerm
    apply div_le_div_of_nonneg_right _ (le_of_lt hr)
    have hexp : Real.exp (-m n * r)
        ≤ Real.exp (-μ * r) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right (hm n)
        (le_of_lt hr)
      linarith
    calc w n * Real.exp (-m n * r)
        ≤ w n * Real.exp (-μ * r) :=
          mul_le_mul_of_nonneg_left hexp (hw n)
      _ = Real.exp (-μ * r) * w n := by ring
  unfold klCountableProfile
  refine add_le_add le_rfl ?_
  calc (∑' n, klCountableTerm w m n r)
      ≤ ∑' n, Real.exp (-μ * r) * w n / r :=
        Summable.tsum_le_tsum hterm_le
          (summable_klCountableTerm hw hm0 hsum hr)
          ((hsum.mul_left _).div_const r)
    _ = Real.exp (-μ * r) * (∑' n, w n) / r := by
        rw [tsum_div_const, tsum_mul_left]

/-! ## The represented radial kernel -/

theorem klCountableKernel_self (c0 : ℝ) (w m : ℕ → ℝ)
    (x : Fin 4 → ℝ) :
    klCountableKernel c0 w m x x = c0 := by
  simp [klCountableKernel]

theorem klCountableKernel_symm (c0 : ℝ) (w m : ℕ → ℝ)
    (x y : Fin 4 → ℝ) :
    klCountableKernel c0 w m x y
      = klCountableKernel c0 w m y x := by
  by_cases h : x = y
  · rw [h]
  · rw [klCountableKernel, klCountableKernel,
      if_neg h, if_neg (Ne.symm h), euclidSqDist_symm]

theorem klCountableKernel_motion (c0 : ℝ) (w m : ℕ → ℝ)
    (R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (hR : IsOrthogonal R)
    (b x y : Fin 4 → ℝ) :
    klCountableKernel c0 w m (fun k => R x k + b k)
        (fun k => R y k + b k)
      = klCountableKernel c0 w m x y := by
  by_cases h : x = y
  · rw [h]
    simp [klCountableKernel]
  · have hne : (fun k => R x k + b k)
        ≠ (fun k => R y k + b k) := by
      intro heq
      apply h
      have hdist : euclidSqDist (fun k => R x k + b k)
            (fun k => R y k + b k) = 0 := by
        rw [heq, euclidSqDist_self]
      rw [euclidSqDist_motion R hR] at hdist
      exact (euclidSqDist_eq_zero_iff x y).mp hdist
    rw [klCountableKernel, klCountableKernel,
      if_neg hne, if_neg h, euclidSqDist_motion R hR]

theorem klCountableKernel_axisPoint (c0 : ℝ) (w m : ℕ → ℝ)
    {s t : ℝ} (h : s ≠ t) :
    klCountableKernel c0 w m (axisPoint s) (axisPoint t)
      = klCountableProfile c0 w m |s - t| := by
  have hne : axisPoint s ≠ axisPoint t := by
    intro heq
    apply h
    have := congrFun heq 0
    rwa [axisPoint_zero_apply, axisPoint_zero_apply] at this
  rw [klCountableKernel, if_neg hne]
  congr 1
  unfold euclidSqDist axisPoint
  rw [Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero, Real.sqrt_sq_eq_abs]

theorem klCountableKernel_refl_axisPoint (c0 : ℝ)
    (w m : ℕ → ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    klCountableKernel c0 w m
        (reflPoint (axisPoint s)) (axisPoint t)
      = klCountableProfile c0 w m (s + t) := by
  have hne : reflPoint (axisPoint s) ≠ axisPoint t := by
    intro heq
    have h0 := congrFun heq 0
    unfold reflPoint at h0
    simp [axisPoint] at h0
    linarith
  rw [klCountableKernel, if_neg hne,
    euclidSqDist_reflPoint, spatialSqDist_axisPoint,
    axisPoint_zero_apply, axisPoint_zero_apply, add_zero,
    Real.sqrt_sq_eq_abs,
    abs_of_pos (by linarith : (0 : ℝ) < s + t)]

/-- Finite Källén--Lehmann mixtures are exactly the
finite-support countable representations. -/
theorem klCountableProfile_finite {N : ℕ} (c0 : ℝ)
    (w m : Fin N → ℝ) (r : ℝ) :
    klCountableProfile c0
        (fun n => if h : n < N then w ⟨n, h⟩ else 0)
        (fun n => if h : n < N then m ⟨n, h⟩ else 0) r
      = klProfile c0 w m r := by
  unfold klCountableProfile klProfile
  congr 1
  rw [tsum_eq_sum (s := Finset.range N)]
  · trans ∑ n ∈ Finset.range N,
        (if h : n < N then
          w ⟨n, h⟩ * Real.exp (-m ⟨n, h⟩ * r) / r else 0)
    · apply Finset.sum_congr rfl
      intro n hn
      have hnN : n < N := Finset.mem_range.mp hn
      unfold klCountableTerm
      show (if h : n < N then w ⟨n, h⟩ else 0) *
          Real.exp (-(if h : n < N then m ⟨n, h⟩ else 0) * r)
          / r = _
      rw [dif_pos hnN, dif_pos hnN, dif_pos hnN]
    · rw [← Fin.sum_univ_eq_sum_range
        (fun n => if h : n < N then
          w ⟨n, h⟩ * Real.exp (-m ⟨n, h⟩ * r) / r else 0) N]
      apply Finset.sum_congr rfl
      intro i _
      rw [dif_pos i.isLt]
  · intro n hn
    have hnN : ¬ n < N := by
      simpa using hn
    unfold klCountableTerm
    show (if h : n < N then w ⟨n, h⟩ else 0) *
        Real.exp (-(if h : n < N then m ⟨n, h⟩ else 0) * r)
        / r = 0
    rw [dif_neg hnN]
    simp

theorem klCountableKernel_finite {N : ℕ} (c0 : ℝ)
    (w m : Fin N → ℝ) (x y : Fin 4 → ℝ) :
    klCountableKernel c0
        (fun n => if h : n < N then w ⟨n, h⟩ else 0)
        (fun n => if h : n < N then m ⟨n, h⟩ else 0) x y
      = klKernel c0 w m x y := by
  by_cases h : x = y
  · rw [h, klCountableKernel_self, klKernel_self]
  · rw [klCountableKernel, klKernel, if_neg h, if_neg h,
      klCountableProfile_finite]

theorem klCountableKernel_const (c0 : ℝ) (m : ℕ → ℝ)
    (x y : Fin 4 → ℝ) :
    klCountableKernel c0 0 m x y = constKernel c0 x y := by
  by_cases h : x = y
  · rw [h, klCountableKernel_self]
    rfl
  · rw [klCountableKernel, if_neg h]
    unfold klCountableProfile klCountableTerm constKernel
    simp

theorem klCountableKernel_bessel (x y : Fin 4 → ℝ) :
    klCountableKernel 0
        (fun n => if h : n < 1 then (1 : ℝ) else 0)
        (fun n => if h : n < 1 then (1 : ℝ) else 0) x y
      = besselYukawaKernel x y := by
  have h := klCountableKernel_finite (0 : ℝ)
    (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) x y
  rw [klKernel_bessel] at h
  exact h

/-! ## Decay and the countable obstruction -/

theorem klCountableKernel_tendsto_axisPoint
    {w m : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hm : ∀ n, 0 ≤ m n) (hsum : Summable w) (c0 : ℝ) :
    Tendsto (fun T : ℝ =>
      klCountableKernel c0 w m (axisPoint T) (axisPoint 0))
      atTop (nhds c0) := by
  have hformula : ∀ᶠ T : ℝ in atTop,
      klCountableKernel c0 w m (axisPoint T) (axisPoint 0)
        = klCountableProfile c0 w m T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [klCountableKernel_axisPoint c0 w m (ne_of_gt hT)]
    simp [abs_of_pos hT]
  rw [tendsto_congr' hformula]
  have hdiff : Tendsto
      (fun T : ℝ => klCountableProfile c0 w m T - c0)
      atTop (nhds 0) := by
    apply squeeze_zero_norm' _
      (by simpa using
        tendsto_inv_atTop_zero.const_mul (∑' n, w n))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hnn := klCountableProfile_nonneg_sub hw hm hsum c0 hT
    have hle := klCountableProfile_le hw hm hsum c0 hT
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have : klCountableProfile c0 w m T - c0
        ≤ (∑' n, w n) / T := by linarith
    refine le_trans this ?_
    rw [div_eq_mul_inv]
  have hlim : Tendsto
      (fun T : ℝ => (klCountableProfile c0 w m T - c0) + c0)
      atTop (nhds (0 + c0)) :=
    hdiff.add tendsto_const_nhds
  simpa using hlim

theorem klCountableKernel_const_eq_zero_of_decay
    {w m : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hm : ∀ n, 0 ≤ m n) (hsum : Summable w) {c0 : ℝ}
    (h : Tendsto (fun T : ℝ =>
      klCountableKernel c0 w m (axisPoint T) (axisPoint 0))
      atTop (nhds 0)) : c0 = 0 :=
  (tendsto_nhds_unique h
    (klCountableKernel_tendsto_axisPoint hw hm hsum c0)).symm

/-- **Obstruction, diagonal side, countable form.** Any
positive spectral weight makes the represented kernel
unbounded near the diagonal. -/
theorem klCountableKernel_not_bounded_near_diagonal
    (c0 : ℝ) {w m : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hm : ∀ n, 0 ≤ m n) (hsum : Summable w)
    {j : ℕ} (hj : 0 < w j) :
    ∀ B : ℝ, ∃ t : ℝ, 0 < t ∧
      B < klCountableKernel c0 w m
        (axisPoint t) (axisPoint 0) := by
  intro B
  obtain ⟨N, hN⟩ := exists_nat_gt
    ((B - c0) * Real.exp |m j| / w j)
  refine ⟨1 / (N + 1 : ℝ), by positivity, ?_⟩
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  have htpos : (0 : ℝ) < 1 / (N + 1 : ℝ) := by positivity
  rw [klCountableKernel_axisPoint c0 w m (ne_of_gt htpos)]
  simp only [sub_zero, abs_of_pos htpos]
  unfold klCountableProfile
  have hsingle : klCountableTerm w m j (1 / (N + 1 : ℝ))
      ≤ ∑' n, klCountableTerm w m n (1 / (N + 1 : ℝ)) :=
    Summable.le_tsum
      (summable_klCountableTerm hw hm hsum htpos) j
      (fun n _ => klCountableTerm_nonneg hw n htpos)
  have hexp_lb : Real.exp (-|m j|)
      ≤ Real.exp (-m j * (1 / (N + 1 : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have h1 : (1 / (N + 1 : ℝ)) ≤ 1 := by
      rw [div_le_one hN1]
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith
    have h2 : m j * (1 / (N + 1 : ℝ)) ≤ |m j| := by
      calc m j * (1 / (N + 1 : ℝ))
          ≤ |m j| * (1 / (N + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _)
              (by positivity)
        _ ≤ |m j| * 1 :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = |m j| := mul_one _
    linarith
  have hterm_lb : w j * (N + 1 : ℝ) * Real.exp (-|m j|)
      ≤ klCountableTerm w m j (1 / (N + 1 : ℝ)) := by
    unfold klCountableTerm
    rw [div_div_eq_mul_div, div_one]
    have := mul_le_mul_of_nonneg_left hexp_lb
      (mul_nonneg (le_of_lt hj) (le_of_lt hN1))
    convert this using 1 <;> ring
  have hN' : (B - c0) * Real.exp |m j| / w j
      < (N : ℝ) + 1 := by
    have hNnn : (0 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.zero_le N
    linarith
  have hB : B - c0
      < w j * (N + 1 : ℝ) * Real.exp (-|m j|) := by
    rw [Real.exp_neg]
    rw [div_lt_iff₀ hj] at hN'
    have hmul := mul_lt_mul_of_pos_right hN'
      (inv_pos.mpr (Real.exp_pos |m j|))
    rw [mul_inv_cancel_right₀ (Real.exp_ne_zero _)] at hmul
    convert hmul using 1
    ring
  linarith [hsingle, hterm_lb, hB]

theorem klCountableKernel_weights_eq_zero_of_bounded
    (c0 : ℝ) {w m : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hm : ∀ n, 0 ≤ m n) (hsum : Summable w)
    (hB : ∃ B : ℝ, ∀ t : ℝ, 0 < t →
      klCountableKernel c0 w m (axisPoint t) (axisPoint 0)
        ≤ B)
    (j : ℕ) : w j = 0 := by
  obtain ⟨B, hB⟩ := hB
  by_contra hj
  have hjpos : 0 < w j :=
    lt_of_le_of_ne (hw j) (Ne.symm hj)
  obtain ⟨t, ht, hgt⟩ :=
    klCountableKernel_not_bounded_near_diagonal
      c0 hw hm hsum hjpos B
  exact absurd (hB t ht) (not_le.mpr hgt)

/-- **Countable obstruction.** Bounded near the diagonal
plus decay forces a countable positive Källén--Lehmann
representation to be identically zero. -/
theorem klCountableKernel_eq_zero_of_bounded_and_decay
    {c0 : ℝ} {w m : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hm : ∀ n, 0 ≤ m n) (hsum : Summable w)
    (hB : ∃ B : ℝ, ∀ t : ℝ, 0 < t →
      klCountableKernel c0 w m (axisPoint t) (axisPoint 0)
        ≤ B)
    (hdecay : Tendsto (fun T : ℝ =>
      klCountableKernel c0 w m (axisPoint T) (axisPoint 0))
      atTop (nhds 0))
    (x y : Fin 4 → ℝ) :
    klCountableKernel c0 w m x y = 0 := by
  have hc0 : c0 = 0 :=
    klCountableKernel_const_eq_zero_of_decay
      hw hm hsum hdecay
  have hw0 : ∀ j, w j = 0 := fun j =>
    klCountableKernel_weights_eq_zero_of_bounded
      c0 hw hm hsum hB j
  have hconst := klCountableKernel_const c0 m x y
  rw [show w = 0 from funext hw0, hconst, hc0]
  rfl

/-! ## Reflection positivity on the time axis -/

theorem klKernel_refl_axisPoint {N : ℕ} (c0 : ℝ)
    (w m : Fin N → ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    klKernel c0 w m (reflPoint (axisPoint s)) (axisPoint t)
      = c0 + ∑ i, w i * Real.exp (-m i * (s + t)) / (s + t) := by
  have hne : reflPoint (axisPoint s) ≠ axisPoint t := by
    intro heq
    have h0 := congrFun heq 0
    unfold reflPoint at h0
    simp [axisPoint] at h0
    linarith
  rw [klKernel, if_neg hne]
  unfold klProfile
  congr 1
  rw [euclidSqDist_reflPoint, spatialSqDist_axisPoint,
    axisPoint_zero_apply, axisPoint_zero_apply, add_zero,
    Real.sqrt_sq_eq_abs,
    abs_of_pos (by linarith : (0 : ℝ) < s + t)]

/-- Laplace representation of one Källén--Lehmann mode. -/
theorem klModeProfile_eq_integral (m : ℝ)
    {d : ℝ} (hd : 0 < d) :
    Real.exp (-m * d) / d
      = ∫ u : ℝ in Set.Ioi 0, Real.exp (-(m + u) * d) := by
  have heq : (fun u : ℝ => Real.exp (-(m + u) * d))
      = fun u => Real.exp (-m * d) * Real.exp ((-d) * u) := by
    funext u
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq, integral_const_mul,
    integral_exp_mul_Ioi (by linarith : (-d : ℝ) < 0) 0]
  simp
  field_simp

/-- One nonnegative Källén--Lehmann mode is reflection
positive on the time axis, outright. -/
theorem klMode_axis_reflected_psd {k : ℕ}
    (t : Fin k → ℝ) (ht : ∀ i, 0 < t i) (a : Fin k → ℂ)
    {w m : ℝ} (hw : 0 ≤ w) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
        * ((w * Real.exp (-m * (t i + t j))
            / (t i + t j) : ℝ) : ℂ)) = r := by
  set Φ : Fin k → ℝ → ℂ := fun j u =>
    a j * ((Real.sqrt w * Real.exp (-(m + u) * t j) : ℝ) : ℂ)
    with hΦ
  refine ⟨∫ u : ℝ in Set.Ioi 0,
      Complex.normSq (∑ j, Φ j u),
    integral_nonneg fun u => Complex.normSq_nonneg _, ?_⟩
  have hterm : ∀ i j : Fin k,
      (starRingEnd ℂ) (a i) * a j
          * ((w * Real.exp (-m * (t i + t j))
              / (t i + t j) : ℝ) : ℂ)
        = ∫ u : ℝ in Set.Ioi 0,
            (starRingEnd ℂ) (Φ i u) * Φ j u := by
    intro i j
    have hd : (0 : ℝ) < t i + t j := by linarith [ht i, ht j]
    have hmode : w * Real.exp (-m * (t i + t j)) / (t i + t j)
        = ∫ u : ℝ in Set.Ioi 0,
            w * Real.exp (-(m + u) * (t i + t j)) := by
      rw [mul_div_assoc, klModeProfile_eq_integral m hd,
        integral_const_mul]
    rw [hmode, ← integral_complex_ofReal,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    rw [hΦ]
    simp only [map_mul, Complex.conj_ofReal]
    have hexp : Real.exp (-(m + u) * (t i + t j))
        = Real.exp (-(m + u) * t i)
          * Real.exp (-(m + u) * t j) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hsqrt : Real.sqrt w * Real.sqrt w = w :=
      Real.mul_self_sqrt hw
    have hsqrtC : (Real.sqrt w : ℂ) * (Real.sqrt w : ℂ)
        = (w : ℂ) := by exact_mod_cast hsqrt
    rw [hexp]
    simp only [Complex.ofReal_mul]
    linear_combination
      -((starRingEnd ℂ) (a i) * a j
        * (Real.exp (-(m + u) * t i) : ℂ)
        * (Real.exp (-(m + u) * t j) : ℂ)) * hsqrtC
  have hint : ∀ i j : Fin k,
      IntegrableOn (fun u : ℝ =>
        (starRingEnd ℂ) (Φ i u) * Φ j u) (Set.Ioi 0) := by
    intro i j
    have hd : (0 : ℝ) < t i + t j := by linarith [ht i, ht j]
    have hreal : IntegrableOn
        (fun u : ℝ => w * Real.exp (-(m + u) * (t i + t j)))
        (Set.Ioi 0) := by
      have heq : (fun u : ℝ =>
            w * Real.exp (-(m + u) * (t i + t j)))
          = fun u => (w * Real.exp (-m * (t i + t j)))
              * Real.exp ((-(t i + t j)) * u) := by
        funext u
        rw [show -(m + u) * (t i + t j)
            = -m * (t i + t j) + (-(t i + t j)) * u by ring,
          Real.exp_add]
        ring
      rw [heq]
      exact (integrableOn_exp_mul_Ioi
        (by linarith : (-(t i + t j) : ℝ) < 0) 0).const_mul _
    have h := (hreal.ofReal).const_mul
      ((starRingEnd ℂ) (a i) * a j)
    refine h.congr ?_
    filter_upwards with u
    show ((starRingEnd ℂ) (a i) * a j)
        * ((w * Real.exp (-(m + u) * (t i + t j)) : ℝ) : ℂ)
      = (starRingEnd ℂ) (Φ i u) * Φ j u
    rw [hΦ]
    simp only [map_mul, Complex.conj_ofReal]
    have hexp : Real.exp (-(m + u) * (t i + t j))
        = Real.exp (-(m + u) * t i)
          * Real.exp (-(m + u) * t j) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hsqrt : Real.sqrt w * Real.sqrt w = w :=
      Real.mul_self_sqrt hw
    have hsqrtC : (Real.sqrt w : ℂ) * (Real.sqrt w : ℂ)
        = (w : ℂ) := by exact_mod_cast hsqrt
    rw [hexp]
    simp only [Complex.ofReal_mul]
    linear_combination
      -((starRingEnd ℂ) (a i) * a j
        * (Real.exp (-(m + u) * t i) : ℂ)
        * (Real.exp (-(m + u) * t j) : ℂ)) * hsqrtC
  calc (∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
        * ((w * Real.exp (-m * (t i + t j))
            / (t i + t j) : ℝ) : ℂ))
      = ∑ i, ∑ j, ∫ u : ℝ in Set.Ioi 0,
            (starRingEnd ℂ) (Φ i u) * Φ j u :=
        Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => hterm i j
    _ = ∫ u : ℝ in Set.Ioi 0, ∑ i, ∑ j,
            (starRingEnd ℂ) (Φ i u) * Φ j u := by
        rw [integral_finsetSum _ (fun i _ =>
          integrable_finsetSum _ fun j _ => hint i j)]
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_finsetSum _ (fun j _ => hint i j)]
    _ = ((∫ u : ℝ in Set.Ioi 0,
            Complex.normSq (∑ j, Φ j u) : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        apply integral_congr_ae
        filter_upwards with u
        rw [Complex.normSq_eq_conj_mul_self, map_sum,
          Finset.sum_mul_sum]

/-- Finite positive Källén--Lehmann mixtures are
reflection positive on the time axis, outright. -/
theorem klKernel_axis_reflected_psd {N k : ℕ}
    {c0 : ℝ} (hc0 : 0 ≤ c0) {w m : Fin N → ℝ}
    (hw : ∀ i, 0 ≤ w i)
    (t : Fin k → ℝ) (ht : ∀ i, 0 < t i) (a : Fin k → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
        * ((klKernel c0 w m
            (reflPoint (axisPoint (t i)))
            (axisPoint (t j)) : ℝ) : ℂ)) = r := by
  obtain ⟨r0, hr0, hconst⟩ :=
    constKernel_reflected_psd hc0
      (fun i => axisPoint (t i)) a
  have hmode : ∀ n : Fin N, ∃ r : ℝ, 0 ≤ r ∧
      (∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
        * ((w n * Real.exp (-m n * (t i + t j))
            / (t i + t j) : ℝ) : ℂ)) = r :=
    fun n => klMode_axis_reflected_psd t ht a (hw n)
  choose rn hrn0 hrn using hmode
  refine ⟨r0 + ∑ n, rn n,
    add_nonneg hr0 (Finset.sum_nonneg fun n _ => hrn0 n), ?_⟩
  have hsplit : (∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
        * ((klKernel c0 w m
            (reflPoint (axisPoint (t i)))
            (axisPoint (t j)) : ℝ) : ℂ))
      = (∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
          * ((constKernel c0
              (reflPoint (axisPoint (t i)))
              (axisPoint (t j)) : ℝ) : ℂ))
        + ∑ n, ∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
            * ((w n * Real.exp (-m n * (t i + t j))
                / (t i + t j) : ℝ) : ℂ) := by
    calc (∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
          * ((klKernel c0 w m
              (reflPoint (axisPoint (t i)))
              (axisPoint (t j)) : ℝ) : ℂ))
        = ∑ i, ∑ j, ((starRingEnd ℂ) (a i) * a j
            * ((constKernel c0
                (reflPoint (axisPoint (t i)))
                (axisPoint (t j)) : ℝ) : ℂ)
          + ∑ n, (starRingEnd ℂ) (a i) * a j
              * ((w n * Real.exp (-m n * (t i + t j))
                  / (t i + t j) : ℝ) : ℂ)) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [klKernel_refl_axisPoint c0 w m (ht i) (ht j)]
          simp only [constKernel]
          push_cast
          rw [mul_add, Finset.mul_sum]
      _ = (∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
            * ((constKernel c0
                (reflPoint (axisPoint (t i)))
                (axisPoint (t j)) : ℝ) : ℂ))
          + ∑ n, ∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
              * ((w n * Real.exp (-m n * (t i + t j))
                  / (t i + t j) : ℝ) : ℂ) := by
          conv_lhs =>
            arg 2
            ext i
            rw [Finset.sum_add_distrib]
          rw [Finset.sum_add_distrib]
          congr 1
          conv_lhs =>
            arg 2
            ext i
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
  rw [hsplit, hconst, Complex.ofReal_add,
    Complex.ofReal_sum]
  congr 1
  exact Finset.sum_congr rfl fun n _ => hrn n

/-- **Countable representation RP.** A countable positive
Källén--Lehmann representation with nonnegative constant
term is reflection positive on the time axis, outright:
positivity of the finite partial mixtures survives the
limit. -/
theorem klCountableKernel_axis_reflected_psd
    {c0 : ℝ} (hc0 : 0 ≤ c0) {w m : ℕ → ℝ}
    (hw : ∀ n, 0 ≤ w n) (hm : ∀ n, 0 ≤ m n)
    (hsum : Summable w)
    {k : ℕ} (t : Fin k → ℝ) (ht : ∀ i, 0 < t i)
    (a : Fin k → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
        * ((klCountableKernel c0 w m
            (reflPoint (axisPoint (t i)))
            (axisPoint (t j)) : ℝ) : ℂ)) = r := by
  set A : ℂ := ∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
    * ((klCountableKernel c0 w m
        (reflPoint (axisPoint (t i)))
        (axisPoint (t j)) : ℝ) : ℂ) with hA
  have hpartial : ∀ N i j,
      klKernel c0 (fun n : Fin N => w n)
          (fun n : Fin N => m n)
          (reflPoint (axisPoint (t i))) (axisPoint (t j))
        = c0 + ∑ n ∈ Finset.range N,
            klCountableTerm w m n (t i + t j) := by
    intro N i j
    rw [klKernel_refl_axisPoint c0 _ _ (ht i) (ht j),
      Fin.sum_univ_eq_sum_range
        (fun n => w n * Real.exp (-m n * (t i + t j))
          / (t i + t j)) N]
    rfl
  have hlim : Tendsto (fun N : ℕ =>
      ∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
        * ((klKernel c0 (fun n : Fin N => w n)
            (fun n : Fin N => m n)
            (reflPoint (axisPoint (t i)))
            (axisPoint (t j)) : ℝ) : ℂ))
      atTop (nhds A) := by
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    apply Tendsto.const_mul
    have hprof := tendsto_partial_klCountableProfile
      hw hm hsum c0 (show (0 : ℝ) < t i + t j by
        linarith [ht i, ht j])
    have hreal : Tendsto (fun N : ℕ =>
        klKernel c0 (fun n : Fin N => w n)
          (fun n : Fin N => m n)
          (reflPoint (axisPoint (t i))) (axisPoint (t j)))
        atTop (nhds (klCountableKernel c0 w m
          (reflPoint (axisPoint (t i))) (axisPoint (t j)))) := by
      rw [klCountableKernel_refl_axisPoint c0 w m (ht i) (ht j)]
      exact hprof.congr fun N => (hpartial N i j).symm
    exact (Complex.continuous_ofReal.tendsto _).comp hreal
  have hform : ∀ N : ℕ, ∃ r : ℝ, 0 ≤ r ∧
      (∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
        * ((klKernel c0 (fun n : Fin N => w n)
            (fun n : Fin N => m n)
            (reflPoint (axisPoint (t i)))
            (axisPoint (t j)) : ℝ) : ℂ)) = r :=
    fun N => klKernel_axis_reflected_psd hc0
      (fun n => hw n) t ht a
  have him : A.im = 0 := by
    have h := (Complex.continuous_im.tendsto A).comp hlim
    have hev : ∀ N : ℕ,
        (∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
          * ((klKernel c0 (fun n : Fin N => w n)
              (fun n : Fin N => m n)
              (reflPoint (axisPoint (t i)))
              (axisPoint (t j)) : ℝ) : ℂ)).im = 0 := by
      intro N
      obtain ⟨r, -, hr⟩ := hform N
      rw [hr]
      simp
    have h0 : Tendsto (fun _ : ℕ => (0 : ℝ))
        atTop (nhds A.im) :=
      h.congr fun N => hev N
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  have hre : 0 ≤ A.re := by
    have h := (Complex.continuous_re.tendsto A).comp hlim
    refine ge_of_tendsto h
      (Filter.Eventually.of_forall fun N => ?_)
    obtain ⟨r, hr0, hr⟩ := hform N
    show 0 ≤ (∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
      * ((klKernel c0 (fun n : Fin N => w n)
          (fun n : Fin N => m n)
          (reflPoint (axisPoint (t i)))
          (axisPoint (t j)) : ℝ) : ℂ)).re
    rw [hr]
    simpa using hr0
  refine ⟨A.re, hre, ?_⟩
  have hAeq : A = (A.re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [him]
  exact hAeq

/-! ## Kills and the summability converse -/

theorem klCountableProfile_gt_of_pos_weight
    {w m : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hm : ∀ n, 0 ≤ m n) (hsum : Summable w)
    (c0 : ℝ) {j : ℕ} (hj : 0 < w j)
    {r : ℝ} (hr : 0 < r) :
    c0 < klCountableProfile c0 w m r := by
  unfold klCountableProfile
  have hterm_pos : 0 < klCountableTerm w m j r :=
    div_pos (mul_pos hj (Real.exp_pos _)) hr
  have hsingle : klCountableTerm w m j r
      ≤ ∑' n, klCountableTerm w m n r :=
    Summable.le_tsum
      (summable_klCountableTerm hw hm hsum hr) j
      (fun n _ => klCountableTerm_nonneg hw n hr)
  linarith

/-- Summability of the weights is necessary, not merely
sufficient, when the masses are bounded above. -/
theorem summable_weights_of_summable_klCountableTerm
    {w m : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    {M r : ℝ} (hr : 0 < r) (hm : ∀ n, m n ≤ M)
    (hterm : Summable fun n => klCountableTerm w m n r) :
    Summable w := by
  set c : ℝ := Real.exp (-M * r) / r with hc
  have hcpos : 0 < c := div_pos (Real.exp_pos _) hr
  have hle : ∀ n, c * w n ≤ klCountableTerm w m n r := by
    intro n
    unfold klCountableTerm
    rw [hc, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (le_of_lt hr)
    have hexp : Real.exp (-M * r)
        ≤ Real.exp (-m n * r) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right (hm n)
        (le_of_lt hr)
      linarith
    calc Real.exp (-M * r) * w n
        ≤ Real.exp (-m n * r) * w n :=
          mul_le_mul_of_nonneg_right hexp (hw n)
      _ = w n * Real.exp (-m n * r) := by ring
  have hcws : Summable fun n => c * w n :=
    Summable.of_nonneg_of_le
      (fun n => mul_nonneg (le_of_lt hcpos) (hw n))
      hle hterm
  have h := hcws.mul_left c⁻¹
  refine h.congr fun n => ?_
  field_simp

/-- **Kill.** Summability cannot be dropped: constant
weights at zero mass have partial profile `N/r`,
unbounded in `N`. -/
theorem klCountable_partial_const_unbounded
    {r : ℝ} (hr : 0 < r) (B : ℝ) :
    ∃ N : ℕ, B < ∑ n ∈ Finset.range N,
      klCountableTerm (fun _ => 1) (fun _ => 0) n r := by
  obtain ⟨N, hN⟩ := exists_nat_gt (B * r)
  refine ⟨N, ?_⟩
  have hsum : (∑ n ∈ Finset.range N,
        klCountableTerm (fun _ => 1) (fun _ => 0) n r)
      = N / r := by
    rw [Finset.sum_congr rfl
      (g := fun _ : ℕ => (1 : ℝ) / r) ?_]
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    · intro n _
      unfold klCountableTerm
      simp
  rw [hsum, lt_div_iff₀ hr]
  calc B * r < N := hN
    _ = (N : ℝ) := by ring

/-- **Kill.** A negative spectral weight destroys profile
positivity: the one-mode negative representation is
`-1` at unit separation. -/
theorem klCountableProfile_negative_weight :
    klCountableProfile 0
        (fun n => if n = 0 then -1 else 0)
        (fun _ => 0) 1 = -1 := by
  unfold klCountableProfile
  rw [tsum_eq_single 0]
  · unfold klCountableTerm
    simp
  · intro n hn
    unfold klCountableTerm
    simp [hn]

/-- **Kill.** A negative mass destroys decay: the
one-mode negative-mass profile grows like `exp(r)/r`. -/
theorem klCountableProfile_negative_mass_tendsto :
    Tendsto (fun r : ℝ => klCountableProfile 0
        (fun n => if n = 0 then 1 else 0)
        (fun _ => -1) r) atTop atTop := by
  have heq : ∀ r : ℝ, klCountableProfile 0
        (fun n => if n = 0 then (1 : ℝ) else 0)
        (fun _ => -1) r = Real.exp r / r := by
    intro r
    unfold klCountableProfile
    rw [tsum_eq_single 0]
    · unfold klCountableTerm
      simp
    · intro n hn
      unfold klCountableTerm
      simp [hn]
  rw [tendsto_congr' (Filter.Eventually.of_forall heq)]
  simpa using Real.tendsto_exp_div_pow_atTop 1

/-! ## The representation seat, assembled -/

/-- The countable Källén--Lehmann representation seat on
one face: finite mixtures embedded, axis reflection
positivity outright, decay to the constant term, and the
bounded-plus-decay obstruction forcing the represented
kernel to vanish. -/
theorem kallen_lehmann_representation_seat
    {c0 : ℝ} (hc0 : 0 ≤ c0) {w m : ℕ → ℝ}
    (hw : ∀ n, 0 ≤ w n) (hm : ∀ n, 0 ≤ m n)
    (hsum : Summable w) :
    (∀ {N : ℕ} (wf mf : Fin N → ℝ) (x y : Fin 4 → ℝ),
        klCountableKernel c0
            (fun n => if h : n < N then wf ⟨n, h⟩ else 0)
            (fun n => if h : n < N then mf ⟨n, h⟩ else 0)
            x y = klKernel c0 wf mf x y)
    ∧ (∀ {k : ℕ} (t : Fin k → ℝ),
        (∀ i, 0 < t i) → ∀ a : Fin k → ℂ,
        ∃ r : ℝ, 0 ≤ r ∧
          (∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
            * ((klCountableKernel c0 w m
                (reflPoint (axisPoint (t i)))
                (axisPoint (t j)) : ℝ) : ℂ)) = r)
    ∧ Tendsto (fun T : ℝ =>
        klCountableKernel c0 w m (axisPoint T) (axisPoint 0))
        atTop (nhds c0)
    ∧ ((∃ B : ℝ, ∀ t : ℝ, 0 < t →
          klCountableKernel c0 w m
            (axisPoint t) (axisPoint 0) ≤ B)
        → Tendsto (fun T : ℝ =>
            klCountableKernel c0 w m
              (axisPoint T) (axisPoint 0))
            atTop (nhds 0)
        → ∀ x y : Fin 4 → ℝ,
            klCountableKernel c0 w m x y = 0) :=
  ⟨fun wf mf x y => klCountableKernel_finite c0 wf mf x y,
    fun t ht a =>
      klCountableKernel_axis_reflected_psd
        hc0 hw hm hsum t ht a,
    klCountableKernel_tendsto_axisPoint hw hm hsum c0,
    fun hB hdecay x y =>
      klCountableKernel_eq_zero_of_bounded_and_decay
        hw hm hsum hB hdecay x y⟩

end ThetLogos
