import ThetLogos.ArbitraryDegreeAssembledRPSeatPin
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Ledger 337 — rotation-covariant RP covariance, bounded diagonal: priced
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledger 336 named as frontier a general-position
rotation-covariant reflection-positive covariance with a
bounded diagonal. This brick prices that frontier honestly:
at seat level the three demands — rotation covariance,
reflection positivity in general position, bounded diagonal
with decay — form a trichotomy, and each naive seat buys
two by paying with the third:

* The constant kernel is rotation covariant, reflection
  positive in general position outright (its reflected Gram
  form is `c * |∑ cᵢ|²`), and bounded — but it does not
  decay: its value at every separation is `c`. Kill:
  clustering/decay fails for every `c ≠ 0`.
* The radial exponential kernel `exp(-|x-y|)` is rotation
  covariant, bounded by `1` with diagonal `1`, and decays —
  but it is NOT reflection positive in general position.
  Kill at full volume: at the three points
  `(1/2,-2), (1/2,-1), (3/2,-2)` (time, first spatial
  coordinate) with coefficients `(-3,-1,10)` its reflected
  quadratic form is
  `10/e + 100/e³ + 6e^{-√2} - 60/e² - 20e^{-√5} < 0`.
  Its axis reflection positivity (ledger 332) does not
  survive general position.
* The Bessel/Yukawa seat `exp(-|x-y|)/|x-y|` is rotation
  covariant and reflection positive on the time axis
  (ledger 333) with decay — but unbounded near the
  diagonal (ledger 333 kill, repriced here).
* Obstruction in the Källén–Lehmann seat class: a finite
  positive mixture `c₀ + ∑ wᵢ exp(-mᵢr)/r` (`wᵢ ≥ 0`,
  `mᵢ ≥ 0`) — which contains both the constant seat
  (`w = 0`) and the Bessel seat (`c₀ = 0`, one term) — if
  bounded near the diagonal then every `wᵢ = 0`; if it
  decays at large separation then `c₀ = 0`. Bounded
  diagonal plus decay in this class forces the kernel to
  be identically zero. The singularity is not an accident
  of the Bessel profile; in this class it is the price of
  reflection positivity with decay.

FENCE ON ITS FACE: the obstruction is proved for the
finite Källén–Lehmann mixture class, not for arbitrary
radial profiles (the general statement needs the
Källén–Lehmann representation theorem, FRONTIER); general
-position reflection positivity of the Bessel seat itself
is not proved here (axis only, ledger 333); no interacting
field, no mass gap, no continuum limit, NOT continuum
QFT/Yang–Mills/Clay. FRONTIER: Källén–Lehmann
representation for radial RP profiles, general-position
Bessel RP, uniform clustering continuum limit, mass-gap
seat non-degenerate.
-/
open MeasureTheory Filter Topology
namespace ThetLogos

/-! ## The constant seat: RP + bounded, no decay -/

/-- Constant kernel: the bounded reflection-positive
rotation-covariant seat that does not decay. -/
def constKernel (c : ℝ) (_x _y : Fin 4 → ℝ) : ℝ := c

theorem constKernel_apply (c : ℝ) (x y : Fin 4 → ℝ) :
    constKernel c x y = c := rfl

theorem constKernel_self (c : ℝ) (x : Fin 4 → ℝ) :
    constKernel c x x = c := rfl

theorem constKernel_symm (c : ℝ) (x y : Fin 4 → ℝ) :
    constKernel c x y = constKernel c y x := rfl

theorem constKernel_motion (c : ℝ)
    (R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (_hR : IsOrthogonal R)
    (b x y : Fin 4 → ℝ) :
    constKernel c (fun k => R x k + b k)
        (fun k => R y k + b k)
      = constKernel c x y := rfl

theorem constKernel_abs_le (c : ℝ) (x y : Fin 4 → ℝ) :
    |constKernel c x y| ≤ |c| := le_rfl

/-- Reflection positivity of the constant seat in general
position, outright: the reflected Gram form is
`c * |∑ cᵢ|²`. -/
theorem constKernel_reflected_psd {c : ℝ} (hc : 0 ≤ c)
    {k : ℕ} (p : Fin k → Fin 4 → ℝ) (a : Fin k → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
        * ((constKernel c (reflPoint (p i)) (p j) : ℝ) : ℂ))
      = r := by
  refine ⟨c * Complex.normSq (∑ j, a j),
    mul_nonneg hc (Complex.normSq_nonneg _), ?_⟩
  push_cast
  rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [constKernel]
  ring

/-- **Kill.** The constant seat does not decay: at every
time separation its value is still `c`. -/
theorem constKernel_axisPoint (c T : ℝ) :
    constKernel c (axisPoint 0) (axisPoint T) = c := rfl

theorem constKernel_eq_zero_of_tendsto_zero {c : ℝ}
    (h : Tendsto (fun T : ℝ =>
      constKernel c (axisPoint 0) (axisPoint T)) atTop (nhds 0)) :
    c = 0 := by
  have hconst : Tendsto (fun _ : ℝ => c) atTop (nhds c) :=
    tendsto_const_nhds
  have heq : (fun T : ℝ =>
        constKernel c (axisPoint 0) (axisPoint T))
      = fun _ : ℝ => c := funext fun _ => rfl
  rw [heq] at h
  exact (tendsto_nhds_unique h hconst).symm

theorem constKernel_ne_radialExpKernel {c : ℝ} (hc : c ≠ 1) :
    constKernel c ≠ radialExpKernel := by
  intro h
  have hval := congrFun (congrFun h 0) 0
  rw [constKernel_self, radialExpKernel_self] at hval
  exact hc hval

/-! ## Radial exponential: bounded + decay, RP fails off-axis -/

theorem radialExpKernel_le_one (x y : Fin 4 → ℝ) :
    radialExpKernel x y ≤ 1 := by
  unfold radialExpKernel
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  have := Real.sqrt_nonneg (euclidSqDist x y)
  linarith

theorem radialExpKernel_abs_le_one (x y : Fin 4 → ℝ) :
    |radialExpKernel x y| ≤ 1 :=
  abs_le.mpr ⟨by linarith [radialExpKernel_pos x y],
    radialExpKernel_le_one x y⟩

theorem radialExpKernel_axisPoint (s t : ℝ) :
    radialExpKernel (axisPoint s) (axisPoint t)
      = Real.exp (-|s - t|) := by
  unfold radialExpKernel euclidSqDist axisPoint
  rw [Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero, Real.sqrt_sq_eq_abs]

theorem radialExpKernel_tendsto_axisPoint :
    Tendsto (fun T : ℝ =>
      radialExpKernel (axisPoint 0) (axisPoint T))
      atTop (nhds 0) := by
  have hformula : ∀ T : ℝ,
      radialExpKernel (axisPoint 0) (axisPoint T)
        = Real.exp (-|T|) := by
    intro T
    rw [radialExpKernel_axisPoint]
    simp
  rw [tendsto_congr' (Eventually.of_forall hformula)]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
    tendsto_abs_atTop_atTop

/-- Point with given time and first spatial coordinate. -/
def pointTX (t x : ℝ) : Fin 4 → ℝ := ![t, x, 0, 0]

theorem pointTX_zero_apply (t x : ℝ) : pointTX t x 0 = t := rfl

theorem euclidSqDist_refl_pointTX (t x s y : ℝ) :
    euclidSqDist (reflPoint (pointTX t x)) (pointTX s y)
      = (t + s) ^ 2 + (x - y) ^ 2 := by
  unfold euclidSqDist reflPoint pointTX
  rw [Fin.sum_univ_four]
  simp
  ring

theorem radialExpKernel_refl_pointTX (t x s y : ℝ) :
    radialExpKernel (reflPoint (pointTX t x)) (pointTX s y)
      = Real.exp (-Real.sqrt ((t + s) ^ 2 + (x - y) ^ 2)) := by
  unfold radialExpKernel
  rw [euclidSqDist_refl_pointTX]

/-- The three witness points for the general-position kill. -/
noncomputable def witnessPoint : Fin 3 → Fin 4 → ℝ :=
  ![pointTX (1 / 2) (-2), pointTX (1 / 2) (-1),
    pointTX (3 / 2) (-2)]

theorem witnessPoint_time_pos (i : Fin 3) :
    0 < witnessPoint i 0 := by
  fin_cases i <;> simp [witnessPoint, pointTX]

/-- Reflected quadratic form of the radial exponential
kernel at the witness points with coefficients
`(-3, -1, 10)`, priced exactly. -/
theorem radialExpKernel_witness_form :
    (∑ i, ∑ j, (starRingEnd ℂ) (![-3, -1, 10] i : ℂ)
        * (![-3, -1, 10] j : ℂ)
        * ((radialExpKernel (reflPoint (witnessPoint i))
            (witnessPoint j) : ℝ) : ℂ))
      = ((10 * Real.exp (-1) + 100 * Real.exp (-3)
          + 6 * Real.exp (-Real.sqrt 2)
          - 60 * Real.exp (-2)
          - 20 * Real.exp (-Real.sqrt 5) : ℝ) : ℂ) := by
  have h11 : radialExpKernel (reflPoint (witnessPoint 0))
        (witnessPoint 0) = Real.exp (-1) := by
    rw [show witnessPoint 0 = pointTX (1 / 2) (-2) from rfl,
      radialExpKernel_refl_pointTX]
    norm_num
  have h22 : radialExpKernel (reflPoint (witnessPoint 1))
        (witnessPoint 1) = Real.exp (-1) := by
    rw [show witnessPoint 1 = pointTX (1 / 2) (-1) from rfl,
      radialExpKernel_refl_pointTX]
    norm_num
  have h33 : radialExpKernel (reflPoint (witnessPoint 2))
        (witnessPoint 2) = Real.exp (-3) := by
    rw [show witnessPoint 2 = pointTX (3 / 2) (-2) from rfl,
      radialExpKernel_refl_pointTX]
    norm_num
  have h12 : radialExpKernel (reflPoint (witnessPoint 0))
        (witnessPoint 1) = Real.exp (-Real.sqrt 2) := by
    rw [show witnessPoint 0 = pointTX (1 / 2) (-2) from rfl,
      show witnessPoint 1 = pointTX (1 / 2) (-1) from rfl,
      radialExpKernel_refl_pointTX]
    norm_num
  have h21 : radialExpKernel (reflPoint (witnessPoint 1))
        (witnessPoint 0) = Real.exp (-Real.sqrt 2) := by
    rw [show witnessPoint 1 = pointTX (1 / 2) (-1) from rfl,
      show witnessPoint 0 = pointTX (1 / 2) (-2) from rfl,
      radialExpKernel_refl_pointTX]
    norm_num
  have h13 : radialExpKernel (reflPoint (witnessPoint 0))
        (witnessPoint 2) = Real.exp (-2) := by
    rw [show witnessPoint 0 = pointTX (1 / 2) (-2) from rfl,
      show witnessPoint 2 = pointTX (3 / 2) (-2) from rfl,
      radialExpKernel_refl_pointTX]
    norm_num
  have h31 : radialExpKernel (reflPoint (witnessPoint 2))
        (witnessPoint 0) = Real.exp (-2) := by
    rw [show witnessPoint 2 = pointTX (3 / 2) (-2) from rfl,
      show witnessPoint 0 = pointTX (1 / 2) (-2) from rfl,
      radialExpKernel_refl_pointTX]
    norm_num
  have h23 : radialExpKernel (reflPoint (witnessPoint 1))
        (witnessPoint 2) = Real.exp (-Real.sqrt 5) := by
    rw [show witnessPoint 1 = pointTX (1 / 2) (-1) from rfl,
      show witnessPoint 2 = pointTX (3 / 2) (-2) from rfl,
      radialExpKernel_refl_pointTX]
    norm_num
  have h32 : radialExpKernel (reflPoint (witnessPoint 2))
        (witnessPoint 1) = Real.exp (-Real.sqrt 5) := by
    rw [show witnessPoint 2 = pointTX (3 / 2) (-2) from rfl,
      show witnessPoint 1 = pointTX (1 / 2) (-1) from rfl,
      radialExpKernel_refl_pointTX]
    norm_num
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  rw [h11, h12, h13, h21, h22, h23, h31, h32, h33]
  simp only [map_neg, map_ofNat, map_one, Complex.conj_ofReal]
  push_cast
  ring

/-- Numeric heart of the kill:
`10/e + 100/e³ + 6e^{-√2} < 60/e² + 20e^{-√5}`. -/
theorem radialExpKernel_witness_neg :
    10 * Real.exp (-1) + 100 * Real.exp (-3)
        + 6 * Real.exp (-Real.sqrt 2)
      < 60 * Real.exp (-2) + 20 * Real.exp (-Real.sqrt 5) := by
  have he_lo : (2.718 : ℝ) < Real.exp 1 :=
    lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.719 : ℝ) :=
    lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsqrt2 : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt5 : Real.sqrt 5 < (2.24 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  -- exp (√2) ≥ e * (1 + (√2-1)/2)² > 4.05
  have hexp_sqrt2 : (4.05 : ℝ) < Real.exp (Real.sqrt 2) := by
    have hsplit : Real.exp (Real.sqrt 2)
        = Real.exp 1 * Real.exp (Real.sqrt 2 - 1) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hquad : (1 + (Real.sqrt 2 - 1) / 8) ^ 8
        ≤ Real.exp (Real.sqrt 2 - 1) := by
      have h := Real.add_one_le_exp ((Real.sqrt 2 - 1) / 8)
      have hpow : Real.exp (Real.sqrt 2 - 1)
          = Real.exp ((Real.sqrt 2 - 1) / 8) ^ 8 := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [hpow]
      have h' : 1 + (Real.sqrt 2 - 1) / 8
          ≤ Real.exp ((Real.sqrt 2 - 1) / 8) := by linarith [h]
      exact pow_le_pow_left₀ (by linarith [hsqrt2]) h' 8
    rw [hsplit]
    have hbase : (1.0517 : ℝ) < 1 + (Real.sqrt 2 - 1) / 8 := by
      linarith [hsqrt2]
    calc (4.05 : ℝ) < 2.718 * (1.0517 : ℝ) ^ 8 := by norm_num
      _ ≤ Real.exp 1 * (1 + (Real.sqrt 2 - 1) / 8) ^ 8 := by
          apply mul_le_mul (le_of_lt he_lo)
            (pow_le_pow_left₀ (by norm_num) (le_of_lt hbase) 8)
            (by positivity) (by positivity)
      _ ≤ Real.exp 1 * Real.exp (Real.sqrt 2 - 1) :=
          mul_le_mul_of_nonneg_left hquad (Real.exp_nonneg 1)
  -- exp (√5) ≤ e² / (1 - (√5-2)) < 9.75
  have hexp_sqrt5 : Real.exp (Real.sqrt 5) < (9.75 : ℝ) := by
    have hsplit : Real.exp (Real.sqrt 5)
        = Real.exp 2 * Real.exp (Real.sqrt 5 - 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hupper : Real.exp (Real.sqrt 5 - 2)
        ≤ 1 / (1 - (Real.sqrt 5 - 2)) := by
      have h := Real.add_one_le_exp (-(Real.sqrt 5 - 2))
      have hpos : (0 : ℝ) < 1 - (Real.sqrt 5 - 2) := by
        linarith [hsqrt5]
      have hexp_neg : Real.exp (-(Real.sqrt 5 - 2))
          = (Real.exp (Real.sqrt 5 - 2))⁻¹ := by
        rw [Real.exp_neg]
      rw [hexp_neg] at h
      rw [le_div_iff₀ hpos]
      have h2 : (1 - (Real.sqrt 5 - 2))
          ≤ (Real.exp (Real.sqrt 5 - 2))⁻¹ := by linarith [h]
      have := mul_le_mul_of_nonneg_right h2
        (Real.exp_nonneg (Real.sqrt 5 - 2))
      rw [inv_mul_cancel₀ (Real.exp_ne_zero _)] at this
      rwa [mul_comm] at this
    have he2 : Real.exp 2 < (7.4 : ℝ) := by
      have : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [this]
      calc Real.exp 1 ^ 2 < (2.719 : ℝ) ^ 2 :=
            pow_lt_pow_left₀ he_hi (Real.exp_nonneg 1)
              (by norm_num)
        _ < 7.4 := by norm_num
    rw [hsplit]
    calc Real.exp 2 * Real.exp (Real.sqrt 5 - 2)
        ≤ 7.4 * (1 / (1 - (Real.sqrt 5 - 2))) :=
          mul_le_mul (le_of_lt he2) hupper (by positivity)
            (by norm_num)
      _ < 9.75 := by
          rw [mul_one_div, div_lt_iff₀ (by linarith [hsqrt5] :
            (0 : ℝ) < 1 - (Real.sqrt 5 - 2))]
          linarith [hsqrt5]
  have h1 : 10 * Real.exp (-1) < 3.68 := by
    rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos 1)]
    linarith [he_lo]
  have h3 : 100 * Real.exp (-3) < 4.99 := by
    have he3 : (20.05 : ℝ) < Real.exp 3 := by
      have : Real.exp 3 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [this]
      calc (20.05 : ℝ) < (2.718 : ℝ) ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 :=
            pow_le_pow_left₀ (by norm_num) (le_of_lt he_lo) 3
    rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos 3)]
    linarith [he3]
  have hsqrt2_term : 6 * Real.exp (-Real.sqrt 2) < 1.485 := by
    rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]
    linarith [hexp_sqrt2]
  have h2 : (8.108 : ℝ) < 60 * Real.exp (-2) := by
    have he2 : Real.exp 2 < (7.4 : ℝ) := by
      have : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [this]
      calc Real.exp 1 ^ 2 < (2.719 : ℝ) ^ 2 :=
            pow_lt_pow_left₀ he_hi (Real.exp_nonneg 1)
              (by norm_num)
        _ < 7.4 := by norm_num
    rw [Real.exp_neg, lt_mul_inv_iff₀ (Real.exp_pos 2)]
    linarith [he2]
  have hsqrt5_term : (2.05 : ℝ) < 20 * Real.exp (-Real.sqrt 5) := by
    rw [Real.exp_neg, lt_mul_inv_iff₀ (Real.exp_pos _)]
    linarith [hexp_sqrt5]
  linarith [h1, h3, hsqrt2_term, h2, hsqrt5_term]

/-- **Kill.** The radial exponential kernel — rotation
covariant, bounded diagonal, decaying — is not reflection
positive in general position. Axis reflection positivity
does not survive off-axis. -/
theorem radialExpKernel_not_reflectionPositive_general :
    ¬ ∀ {k : ℕ} (p : Fin k → Fin 4 → ℝ),
      (∀ i, 0 < p i 0) → ∀ a : Fin k → ℂ,
      ∃ r : ℝ, 0 ≤ r ∧
        (∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
          * ((radialExpKernel (reflPoint (p i)) (p j) : ℝ) : ℂ))
        = r := by
  intro h
  obtain ⟨r, hr, heq⟩ := h witnessPoint witnessPoint_time_pos
    ![-3, -1, 10]
  rw [radialExpKernel_witness_form] at heq
  have hreal : 10 * Real.exp (-1) + 100 * Real.exp (-3)
        + 6 * Real.exp (-Real.sqrt 2)
        - 60 * Real.exp (-2) - 20 * Real.exp (-Real.sqrt 5)
      = r := by
    exact_mod_cast heq
  have := radialExpKernel_witness_neg
  linarith

/-! ## Källén–Lehmann finite mixture seat class -/

/-- Finite Källén–Lehmann profile:
`c₀ + ∑ wᵢ exp(-mᵢr)/r`. -/
noncomputable def klProfile {n : ℕ} (c0 : ℝ)
    (w m : Fin n → ℝ) (r : ℝ) : ℝ :=
  c0 + ∑ i, w i * Real.exp (-m i * r) / r

/-- Kernel of a finite Källén–Lehmann profile, diagonal
convention `c₀` (the singularity, when present, is priced
by the unboundedness theorem below, not hidden). -/
noncomputable def klKernel {n : ℕ} (c0 : ℝ)
    (w m : Fin n → ℝ) (x y : Fin 4 → ℝ) : ℝ :=
  if x = y then c0
  else klProfile c0 w m (Real.sqrt (euclidSqDist x y))

theorem klKernel_self {n : ℕ} (c0 : ℝ) (w m : Fin n → ℝ)
    (x : Fin 4 → ℝ) : klKernel c0 w m x x = c0 := by
  simp [klKernel]

theorem klKernel_symm {n : ℕ} (c0 : ℝ) (w m : Fin n → ℝ)
    (x y : Fin 4 → ℝ) :
    klKernel c0 w m x y = klKernel c0 w m y x := by
  by_cases h : x = y
  · rw [h]
  · rw [klKernel, klKernel, if_neg h, if_neg (Ne.symm h),
      euclidSqDist_symm]

theorem klKernel_motion {n : ℕ} (c0 : ℝ) (w m : Fin n → ℝ)
    (R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (hR : IsOrthogonal R)
    (b x y : Fin 4 → ℝ) :
    klKernel c0 w m (fun k => R x k + b k)
        (fun k => R y k + b k)
      = klKernel c0 w m x y := by
  by_cases h : x = y
  · rw [h]
    simp [klKernel]
  · have hne : (fun k => R x k + b k) ≠ (fun k => R y k + b k) := by
      intro heq
      apply h
      have hdist : euclidSqDist (fun k => R x k + b k)
            (fun k => R y k + b k) = 0 := by
        rw [heq, euclidSqDist_self]
      rw [euclidSqDist_motion R hR] at hdist
      exact (euclidSqDist_eq_zero_iff x y).mp hdist
    rw [klKernel, klKernel, if_neg hne, if_neg h,
      euclidSqDist_motion R hR]

theorem klKernel_axisPoint {n : ℕ} (c0 : ℝ) (w m : Fin n → ℝ)
    {s t : ℝ} (h : s ≠ t) :
    klKernel c0 w m (axisPoint s) (axisPoint t)
      = c0 + ∑ i, w i * Real.exp (-m i * |s - t|) / |s - t| := by
  have hne : axisPoint s ≠ axisPoint t := by
    intro heq
    apply h
    have := congrFun heq 0
    rwa [axisPoint_zero_apply, axisPoint_zero_apply] at this
  rw [klKernel, if_neg hne]
  unfold klProfile euclidSqDist axisPoint
  rw [Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero, Real.sqrt_sq_eq_abs]

/-- The constant seat is the `w = 0` Källén–Lehmann
mixture. -/
theorem klKernel_const {n : ℕ} (c0 : ℝ) (m : Fin n → ℝ)
    (x y : Fin 4 → ℝ) :
    klKernel c0 0 m x y = constKernel c0 x y := by
  by_cases h : x = y
  · rw [h, klKernel_self]
    rfl
  · rw [klKernel, if_neg h]
    simp [klProfile, constKernel]

/-- The Bessel/Yukawa seat is the one-term
Källén–Lehmann mixture `c₀ = 0, w = 1, m = 1`. -/
theorem klKernel_bessel (x y : Fin 4 → ℝ) :
    klKernel 0 (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) x y
      = besselYukawaKernel x y := by
  by_cases h : x = y
  · rw [h, klKernel_self, besselYukawaKernel_self]
  · rw [klKernel, if_neg h, besselYukawaKernel_of_ne h]
    simp [klProfile]

/-- **Obstruction, diagonal side.** A finite positive
Källén–Lehmann mixture with any nonzero weight is
unbounded near the diagonal. -/
theorem klKernel_not_bounded_near_diagonal {n : ℕ}
    (c0 : ℝ) {w m : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    {j : Fin n} (hj : 0 < w j) :
    ∀ B : ℝ, ∃ t : ℝ, 0 < t ∧
      B < klKernel c0 w m (axisPoint t) (axisPoint 0) := by
  intro B
  obtain ⟨N, hN⟩ := exists_nat_gt
    ((B - c0) * Real.exp |m j| / w j)
  refine ⟨1 / (N + 1 : ℝ), by positivity, ?_⟩
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  have ht : (1 / (N + 1 : ℝ)) ≠ 0 := by positivity
  rw [klKernel_axisPoint c0 w m ht]
  simp only [sub_zero, abs_of_pos (by positivity :
    (0 : ℝ) < 1 / (N + 1 : ℝ))]
  have hterm_nonneg : ∀ i : Fin n,
      0 ≤ w i * Real.exp (-m i * (1 / (N + 1 : ℝ)))
        / (1 / (N + 1 : ℝ)) :=
    fun i => div_nonneg
      (mul_nonneg (hw i) (Real.exp_nonneg _)) (by positivity)
  have hsingle := Finset.single_le_sum
    (fun i _ => hterm_nonneg i) (Finset.mem_univ j)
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
      ≤ w j * Real.exp (-m j * (1 / (N + 1 : ℝ)))
        / (1 / (N + 1 : ℝ)) := by
    rw [div_div_eq_mul_div, div_one]
    have := mul_le_mul_of_nonneg_left hexp_lb
      (mul_nonneg (le_of_lt hj) (le_of_lt hN1))
    convert this using 1 <;> ring
  have hN' : (B - c0) * Real.exp |m j| / w j < (N : ℝ) + 1 := by
    have hNnn : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.zero_le N
    have : (N : ℝ) ≤ (N : ℝ) + 1 := by linarith
    linarith
  have hB : B - c0
      < w j * (N + 1 : ℝ) * Real.exp (-|m j|) := by
    rw [Real.exp_neg]
    rw [div_lt_iff₀ hj] at hN'
    have hmul := mul_lt_mul_of_pos_right hN'
      (inv_pos.mpr (Real.exp_pos |m j|))
    rw [mul_inv_cancel_right₀ (Real.exp_ne_zero _)] at hmul
    calc B - c0 = w j * (N + 1 : ℝ) * (Real.exp |m j|)⁻¹
          - (w j * (N + 1 : ℝ) * (Real.exp |m j|)⁻¹
            - (B - c0)) := by ring
      _ < w j * (N + 1 : ℝ) * (Real.exp |m j|)⁻¹ := by
          have : (0 : ℝ) < w j * (N + 1 : ℝ)
              * (Real.exp |m j|)⁻¹ - (B - c0) := by
            have heq : w j * (N + 1 : ℝ) * (Real.exp |m j|)⁻¹
                = (w j * (N + 1 : ℝ)) / Real.exp |m j| := by
              rw [div_eq_mul_inv]
            rw [heq]
            linarith [hmul]
          linarith
  linarith [hsingle, hterm_lb, hB]

/-- Bounded near the diagonal forces every
Källén–Lehmann weight to vanish. -/
theorem klKernel_weights_eq_zero_of_bounded {n : ℕ}
    (c0 : ℝ) {w m : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hB : ∃ B : ℝ, ∀ t : ℝ, 0 < t →
      klKernel c0 w m (axisPoint t) (axisPoint 0) ≤ B)
    (j : Fin n) : w j = 0 := by
  obtain ⟨B, hB⟩ := hB
  by_contra hj
  have hjpos : 0 < w j := lt_of_le_of_ne (hw j) (Ne.symm hj)
  obtain ⟨t, ht, hgt⟩ :=
    klKernel_not_bounded_near_diagonal c0 hw hjpos B
  exact absurd (hB t ht) (not_le.mpr hgt)

/-- **Obstruction, decay side.** A finite
Källén–Lehmann mixture with nonnegative masses tends to
its constant term at large time separation. -/
theorem klKernel_tendsto_axisPoint {n : ℕ}
    (c0 : ℝ) (w : Fin n → ℝ) {m : Fin n → ℝ}
    (hm : ∀ i, 0 ≤ m i) :
    Tendsto (fun T : ℝ =>
      klKernel c0 w m (axisPoint T) (axisPoint 0))
      atTop (nhds c0) := by
  have hformula : ∀ᶠ T : ℝ in atTop,
      klKernel c0 w m (axisPoint T) (axisPoint 0)
        = c0 + ∑ i, w i * Real.exp (-m i * T) / T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [klKernel_axisPoint c0 w m (ne_of_gt hT)]
    simp [abs_of_pos hT]
  rw [tendsto_congr' hformula]
  have hterm : ∀ i : Fin n,
      Tendsto (fun T : ℝ => w i * Real.exp (-m i * T) / T)
        atTop (nhds 0) := by
    intro i
    apply squeeze_zero_norm' _
      (by simpa using tendsto_inv_atTop_zero.const_mul (|w i| + 1))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hexp_le : Real.exp (-m i * T) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have := mul_nonneg (hm i) (by linarith : (0 : ℝ) ≤ T)
      linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith :
      (0 : ℝ) < T)]
    calc |w i * Real.exp (-m i * T)| / T
        ≤ |w i| / T := by
          apply div_le_div_of_nonneg_right _ (by linarith)
          rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
          exact mul_le_of_le_one_right (abs_nonneg _) hexp_le
      _ = |w i| * T⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ (|w i| + 1) * T⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith [abs_nonneg (w i)]
  have hsum : Tendsto (fun T : ℝ =>
        ∑ i, w i * Real.exp (-m i * T) / T)
      atTop (nhds 0) := by
    have := tendsto_finset_sum Finset.univ
      (fun i _ => hterm i)
    simpa using this
  have hlim : Tendsto (fun T : ℝ =>
        c0 + ∑ i, w i * Real.exp (-m i * T) / T)
      atTop (nhds (c0 + 0)) :=
    tendsto_const_nhds.add hsum
  simpa only [add_zero] using hlim

theorem klKernel_const_eq_zero_of_decay {n : ℕ}
    (c0 : ℝ) (w : Fin n → ℝ) {m : Fin n → ℝ}
    (hm : ∀ i, 0 ≤ m i)
    (h : Tendsto (fun T : ℝ =>
      klKernel c0 w m (axisPoint T) (axisPoint 0))
      atTop (nhds 0)) : c0 = 0 :=
  (tendsto_nhds_unique h
    (klKernel_tendsto_axisPoint c0 w hm)).symm

/-- **Trichotomy obstruction.** In the finite
Källén–Lehmann class, bounded near the diagonal plus
decay forces the kernel to be identically zero. -/
theorem klKernel_eq_zero_of_bounded_and_decay {n : ℕ}
    (c0 : ℝ) {w m : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i, 0 ≤ m i)
    (hB : ∃ B : ℝ, ∀ t : ℝ, 0 < t →
      klKernel c0 w m (axisPoint t) (axisPoint 0) ≤ B)
    (hdecay : Tendsto (fun T : ℝ =>
      klKernel c0 w m (axisPoint T) (axisPoint 0))
      atTop (nhds 0))
    (x y : Fin 4 → ℝ) : klKernel c0 w m x y = 0 := by
  have hc0 : c0 = 0 :=
    klKernel_const_eq_zero_of_decay c0 w hm hdecay
  have hw0 : ∀ j, w j = 0 :=
    fun j => klKernel_weights_eq_zero_of_bounded c0 hw hB j
  by_cases h : x = y
  · rw [h, klKernel_self, hc0]
  · rw [klKernel, if_neg h]
    simp [klProfile, hc0, hw0]

/-! ## Trichotomy, assembled -/

/-- The trichotomy on one face: constant seat (RP +
bounded, no decay), radial exponential (bounded + decay,
not RP in general position), Bessel seat (axis RP +
decay, unbounded near diagonal). -/
theorem rotation_rp_bounded_trichotomy :
    (∀ (p : Fin 3 → Fin 4 → ℝ) (a : Fin 3 → ℂ),
        ∃ r : ℝ, 0 ≤ r ∧
          (∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
            * ((constKernel 1 (reflPoint (p i)) (p j) : ℝ) : ℂ))
          = r)
    ∧ (∀ T : ℝ, constKernel 1 (axisPoint 0) (axisPoint T) = 1)
    ∧ (∀ x y : Fin 4 → ℝ, |radialExpKernel x y| ≤ 1)
    ∧ Tendsto (fun T : ℝ =>
        radialExpKernel (axisPoint 0) (axisPoint T))
        atTop (nhds 0)
    ∧ ¬ (∀ {k : ℕ} (p : Fin k → Fin 4 → ℝ),
          (∀ i, 0 < p i 0) → ∀ a : Fin k → ℂ,
          ∃ r : ℝ, 0 ≤ r ∧
            (∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
              * ((radialExpKernel (reflPoint (p i)) (p j) : ℝ) : ℂ))
            = r)
    ∧ (∀ B : ℝ, ∃ t : ℝ, 0 < t ∧
          B < besselYukawaKernel (axisPoint t) (axisPoint 0))
    ∧ Tendsto (fun T : ℝ =>
          besselYukawaKernel (axisPoint T) (axisPoint 0))
        atTop (nhds 0) := by
  refine ⟨fun p a => constKernel_reflected_psd (by norm_num) p a,
    fun T => constKernel_axisPoint 1 T,
    radialExpKernel_abs_le_one,
    radialExpKernel_tendsto_axisPoint,
    radialExpKernel_not_reflectionPositive_general,
    besselYukawaKernel_not_bounded_near_diagonal, ?_⟩
  have h := klKernel_tendsto_axisPoint (0 : ℝ)
    (fun _ : Fin 1 => 1) (m := fun _ : Fin 1 => 1)
    (fun _ => by norm_num)
  have heq : (fun T : ℝ =>
        klKernel 0 (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1)
          (axisPoint T) (axisPoint 0))
      = fun T : ℝ =>
          besselYukawaKernel (axisPoint T) (axisPoint 0) :=
    funext fun T => klKernel_bessel _ _
  rwa [heq] at h

end ThetLogos
