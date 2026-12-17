import ThetLogos.QuarticDensityFiniteSeatPin
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Quartic kurtosis seat pin
NO CLAIM, dials 1/4, moved 0. Zero sorry.

Discharges, at the finite one-mode seat of
`QuarticDensityFiniteSeatPin`, the two items that file
named as its FRONTIER: the moment recurrence and the
exact kurtosis comparison against the Gaussian Wick
value.  The seat is the normalized quartic measure with
density proportional to `exp (-λ x⁴)`, `λ > 0`, against
Lebesgue measure on `ℝ`; `Mₙ(λ) = ∫ xⁿ exp (-λ x⁴)` is
`quarticDensityMoment`, `Z(λ)` is `quarticPartition`, and
`mₙ = Z⁻¹ Mₙ` is the normalized moment
(`quarticNormalizedMoment`, proved below to be the
`n`-th moment of `quarticMeasure`).

What is proved:

* **Exact recurrence (step 4, not Wick step 2).** By
  integration by parts on `ℝ` against
  `d/dx exp (-λ x⁴) = -4λ x³ exp (-λ x⁴)`, for every `n`,
  `4λ Mₙ₊₄ = (n+1) Mₙ`, hence also
  `mₙ₊₄ = ((n+1)/(4λ)) mₙ`.  In particular
  `M₄ = Z/(4λ)`, `m₄ = 1/(4λ)`, `M₆ = (3/(4λ)) M₂`,
  `m₆ = 3 m₂ m₄`, `m₈ = 5/(16λ²) = 5 m₄²`,
  `m₁₀ = (21/(16λ²)) m₂`, `m₁₂ = 45/(64λ³)`, and the
  closed product forms for `m₄ₖ` and `m₄ₖ₊₂`.
* **Strict Cauchy--Schwarz at the two adjacent seats.**
  `M₂² < Z M₄` (variance of `x²` is strictly positive:
  the integrand `(x² - M₂/Z)² exp (-λ x⁴)` is positive
  at `x = 0`) and `M₄² < M₂ M₆` (the integrand
  `(x³ - (M₄/M₂) x)² exp (-λ x⁴)` is positive at
  `x = 1` or `x = 2`).  Combined with the recurrence
  these give `Z²/(12λ) < M₂²` and
  `1/(12λ) < m₂² < 1/(4λ)`.
* **Kurtosis strictly between the degenerate and Wick
  values.** For `κ = M₄ Z / M₂² = m₄/m₂²`,
  `1 < κ < 3`; in particular the excess kurtosis
  `κ - 3` is strictly negative.
* **Kills (Wick fails, at full volume).** `κ ≠ 3`;
  `m₄ ≠ 3 m₂²` (indeed `m₄ < 3 m₂²`); the connected
  four-point value `m₄ - 3 m₂²` is strictly negative,
  hence nonzero; `3 m₂³ < m₆ < 9 m₂³`, so
  `m₆ ≠ 15 m₂³` (the Wick pairing value);
  `5 m₂⁴ < m₈ < 45 m₂⁴`, so `m₈ ≠ 105 m₂⁴`;
  and the Wick step-2 recurrence
  `mₙ₊₂ = (n+1) m₂ mₙ` does not hold for all `n`
  (it already fails at `n = 2`, and the `n = 4` step
  would give `5 m₂ m₄` where the true value is
  `3 m₂ m₄`).  The exact sixth cumulant formula
  `m₆ - 15 m₄ m₂ + 30 m₂³ = 30 m₂³ - 12 m₂ m₄` is
  proved, with no sign claimed for it.

FENCE ON ITS FACE: one real mode, Lebesgue reference
measure.  NOT a measure on field configurations, NOT
`exp (-λ ∫ φ⁴)` against a Gaussian field measure, no
dynamics, no OS bundle, no continuum limit, NOT
continuum QFT / Yang--Mills / Clay.
FRONTIER: the exact Gamma-function value of `κ`
(and of `Z(λ)`, `m₂`), the scaling law
`Z(λ) = λ⁻¹ᐟ⁴ Z(1)` and the resulting
`λ`-independence of `κ`, the sign of the sixth
cumulant, and any multi-mode / continuum lift.
-/

open MeasureTheory Set Filter Topology

namespace ThetLogos

/-- Normalized `n`-th moment `mₙ = Z(λ)⁻¹ Mₙ(λ)` of the
one-mode quartic measure. -/
noncomputable def quarticNormalizedMoment (lam : ℝ) (n : ℕ) : ℝ :=
  (quarticPartition lam)⁻¹ * quarticDensityMoment lam n

/-- Kurtosis of the one-mode quartic measure,
`κ = M₄ Z / M₂²` (proved below to equal `m₄ / m₂²`). -/
noncomputable def quarticKurtosis (lam : ℝ) : ℝ :=
  quarticDensityMoment lam 4 * quarticPartition lam
    / quarticDensityMoment lam 2 ^ 2

/-- Connected four-point value `m₄ - 3 m₂²`: the deviation
from the Gaussian Wick pairing formula at fourth order. -/
noncomputable def quarticConnectedFour (lam : ℝ) : ℝ :=
  quarticNormalizedMoment lam 4
    - 3 * quarticNormalizedMoment lam 2 ^ 2

/-! ## Basic normalized-moment facts -/

theorem quarticNormalizedMoment_eq_integral {lam : ℝ}
    (hlam : 0 < lam) (n : ℕ) :
    quarticNormalizedMoment lam n
      = ∫ x : ℝ, x ^ n ∂(quarticMeasure lam) :=
  (integral_pow_quarticMeasure hlam n).symm

theorem quarticNormalizedMoment_zero {lam : ℝ} (hlam : 0 < lam) :
    quarticNormalizedMoment lam 0 = 1 := by
  unfold quarticNormalizedMoment
  rw [quarticDensityMoment_zero]
  exact inv_mul_cancel₀ (quarticPartition_ne_zero hlam)

theorem quarticDensityMoment_two_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < quarticDensityMoment lam 2 := by
  have h := quarticDensityMoment_even_pos hlam 1
  norm_num at h
  exact h

theorem quarticDensityMoment_four_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < quarticDensityMoment lam 4 := by
  have h := quarticDensityMoment_even_pos hlam 2
  norm_num at h
  exact h

theorem quarticDensityMoment_six_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < quarticDensityMoment lam 6 := by
  have h := quarticDensityMoment_even_pos hlam 3
  norm_num at h
  exact h

theorem quarticNormalizedMoment_two_pos {lam : ℝ}
    (hlam : 0 < lam) :
    0 < quarticNormalizedMoment lam 2 :=
  mul_pos (inv_pos.mpr (quarticPartition_pos hlam))
    (quarticDensityMoment_two_pos hlam)

theorem quarticNormalizedMoment_four_pos {lam : ℝ}
    (hlam : 0 < lam) :
    0 < quarticNormalizedMoment lam 4 :=
  mul_pos (inv_pos.mpr (quarticPartition_pos hlam))
    (quarticDensityMoment_four_pos hlam)

/-! ## The exact moment recurrence, by integration by parts -/

theorem hasDerivAt_quarticDensity (lam x : ℝ) :
    HasDerivAt (quarticDensity lam)
      ((-4 * lam * x ^ 3) * quarticDensity lam x) x := by
  have h := ((hasDerivAt_pow 4 x).const_mul (-lam)).exp
  convert h using 1
  · funext y
    rfl
  · unfold quarticDensity
    ring

/-- **Exact quartic moment recurrence.** For `λ > 0` and
every `n`, `4λ Mₙ₊₄ = (n+1) Mₙ`.  The step is `4`
(the degree of the density's exponent), where a Gaussian
Wick recurrence steps by `2`. -/
theorem quarticDensityMoment_recurrence {lam : ℝ}
    (hlam : 0 < lam) (n : ℕ) :
    4 * lam * quarticDensityMoment lam (n + 4)
      = (n + 1 : ℝ) * quarticDensityMoment lam n := by
  have huv' : Integrable
      ((fun x : ℝ => x ^ (n + 1))
        * fun x : ℝ => (-4 * lam * x ^ 3)
            * quarticDensity lam x) := by
    have heq : ((fun x : ℝ => x ^ (n + 1))
          * fun x : ℝ => (-4 * lam * x ^ 3)
              * quarticDensity lam x)
        = fun x : ℝ => (-4 * lam)
            * (x ^ (n + 4) * quarticDensity lam x) := by
      funext x
      simp only [Pi.mul_apply]
      have hpow : x ^ (n + 1) * x ^ 3 = x ^ (n + 4) := by
        rw [← pow_add]
      calc x ^ (n + 1)
            * ((-4 * lam * x ^ 3) * quarticDensity lam x)
          = (-4 * lam) * (x ^ (n + 1) * x ^ 3)
              * quarticDensity lam x := by ring
        _ = (-4 * lam)
              * (x ^ (n + 4) * quarticDensity lam x) := by
            rw [hpow]; ring
    rw [heq]
    exact (integrable_pow_mul_quarticDensity hlam
      (n + 4)).const_mul _
  have hu'v : Integrable
      ((fun x : ℝ => ((n : ℝ) + 1) * x ^ n)
        * quarticDensity lam) := by
    have heq : ((fun x : ℝ => ((n : ℝ) + 1) * x ^ n)
          * quarticDensity lam)
        = fun x : ℝ => ((n : ℝ) + 1)
            * (x ^ n * quarticDensity lam x) := by
      funext x
      simp only [Pi.mul_apply]
      ring
    rw [heq]
    exact (integrable_pow_mul_quarticDensity hlam n).const_mul _
  have huv : Integrable
      ((fun x : ℝ => x ^ (n + 1)) * quarticDensity lam) := by
    have heq : ((fun x : ℝ => x ^ (n + 1)) * quarticDensity lam)
        = fun x : ℝ => x ^ (n + 1) * quarticDensity lam x := by
      funext x
      rfl
    rw [heq]
    exact integrable_pow_mul_quarticDensity hlam (n + 1)
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => x ^ (n + 1))
    (v := quarticDensity lam)
    (u' := fun x : ℝ => ((n : ℝ) + 1) * x ^ n)
    (v' := fun x : ℝ => (-4 * lam * x ^ 3)
      * quarticDensity lam x)
    (fun x _ => by
      have h := hasDerivAt_pow (n + 1) x
      convert h using 1
      push_cast
      ring)
    (fun x _ => hasDerivAt_quarticDensity lam x)
    huv' hu'v huv
  have hleft : (∫ x : ℝ, x ^ (n + 1)
        * ((-4 * lam * x ^ 3) * quarticDensity lam x))
      = (-4 * lam) * quarticDensityMoment lam (n + 4) := by
    have heq : (fun x : ℝ => x ^ (n + 1)
          * ((-4 * lam * x ^ 3) * quarticDensity lam x))
        = fun x : ℝ => (-4 * lam)
            * (x ^ (n + 4) * quarticDensity lam x) := by
      funext x
      have hpow : x ^ (n + 1) * x ^ 3 = x ^ (n + 4) := by
        rw [← pow_add]
      calc x ^ (n + 1)
            * ((-4 * lam * x ^ 3) * quarticDensity lam x)
          = (-4 * lam) * (x ^ (n + 1) * x ^ 3)
              * quarticDensity lam x := by ring
        _ = (-4 * lam)
              * (x ^ (n + 4) * quarticDensity lam x) := by
            rw [hpow]; ring
    rw [heq, integral_const_mul]
    rfl
  have hright : (∫ x : ℝ, ((n : ℝ) + 1) * x ^ n
        * quarticDensity lam x)
      = ((n : ℝ) + 1) * quarticDensityMoment lam n := by
    have heq : (fun x : ℝ => ((n : ℝ) + 1) * x ^ n
          * quarticDensity lam x)
        = fun x : ℝ => ((n : ℝ) + 1)
            * (x ^ n * quarticDensity lam x) := by
      funext x
      ring
    rw [heq, integral_const_mul]
    rfl
  rw [hleft, hright] at hibp
  have hcast : ((n : ℝ) + 1) = (n + 1 : ℝ) := by ring
  rw [hcast] at hibp
  linarith

theorem quarticDensityMoment_add_four {lam : ℝ}
    (hlam : 0 < lam) (n : ℕ) :
    quarticDensityMoment lam (n + 4)
      = ((n + 1 : ℝ) / (4 * lam))
        * quarticDensityMoment lam n := by
  have h := quarticDensityMoment_recurrence hlam n
  field_simp
  linarith

theorem quarticNormalizedMoment_recurrence {lam : ℝ}
    (hlam : 0 < lam) (n : ℕ) :
    4 * lam * quarticNormalizedMoment lam (n + 4)
      = (n + 1 : ℝ) * quarticNormalizedMoment lam n := by
  unfold quarticNormalizedMoment
  have h := quarticDensityMoment_recurrence hlam n
  calc 4 * lam * ((quarticPartition lam)⁻¹
        * quarticDensityMoment lam (n + 4))
      = (quarticPartition lam)⁻¹
          * (4 * lam * quarticDensityMoment lam (n + 4)) := by
        ring
    _ = (quarticPartition lam)⁻¹
          * ((n + 1 : ℝ) * quarticDensityMoment lam n) := by
        rw [h]
    _ = (n + 1 : ℝ) * ((quarticPartition lam)⁻¹
          * quarticDensityMoment lam n) := by ring

theorem quarticNormalizedMoment_add_four {lam : ℝ}
    (hlam : 0 < lam) (n : ℕ) :
    quarticNormalizedMoment lam (n + 4)
      = ((n + 1 : ℝ) / (4 * lam))
        * quarticNormalizedMoment lam n := by
  have h := quarticNormalizedMoment_recurrence hlam n
  field_simp
  linarith

/-! ## Exact low moments -/

theorem quarticDensityMoment_four_eq {lam : ℝ} (hlam : 0 < lam) :
    quarticDensityMoment lam 4
      = quarticPartition lam / (4 * lam) := by
  have h := quarticDensityMoment_recurrence hlam 0
  norm_num [quarticDensityMoment_zero] at h
  field_simp
  linarith

theorem quarticNormalizedMoment_four_eq {lam : ℝ}
    (hlam : 0 < lam) :
    quarticNormalizedMoment lam 4 = 1 / (4 * lam) := by
  unfold quarticNormalizedMoment
  rw [quarticDensityMoment_four_eq hlam]
  field_simp [quarticPartition_ne_zero hlam]

theorem quarticDensityMoment_six_eq {lam : ℝ} (hlam : 0 < lam) :
    quarticDensityMoment lam 6
      = (3 / (4 * lam)) * quarticDensityMoment lam 2 := by
  have h := quarticDensityMoment_add_four hlam 2
  norm_num at h
  exact h

theorem quarticNormalizedMoment_six_eq {lam : ℝ}
    (hlam : 0 < lam) :
    quarticNormalizedMoment lam 6
      = (3 / (4 * lam)) * quarticNormalizedMoment lam 2 := by
  have h := quarticNormalizedMoment_add_four hlam 2
  norm_num at h
  exact h

/-- Sixth moment in Wick-comparison form: `m₆ = 3 m₂ m₄`,
where the Wick step-2 recurrence would give `5 m₂ m₄`. -/
theorem quarticNormalizedMoment_six_eq_three_mul {lam : ℝ}
    (hlam : 0 < lam) :
    quarticNormalizedMoment lam 6
      = 3 * quarticNormalizedMoment lam 2
        * quarticNormalizedMoment lam 4 := by
  rw [quarticNormalizedMoment_six_eq hlam,
    quarticNormalizedMoment_four_eq hlam]
  field_simp

theorem quarticNormalizedMoment_eight_eq {lam : ℝ}
    (hlam : 0 < lam) :
    quarticNormalizedMoment lam 8 = 5 / (16 * lam ^ 2) := by
  have h := quarticNormalizedMoment_add_four hlam 4
  norm_num at h
  rw [h, quarticNormalizedMoment_four_eq hlam]
  field_simp
  ring

theorem quarticNormalizedMoment_eight_eq_five_mul_sq {lam : ℝ}
    (hlam : 0 < lam) :
    quarticNormalizedMoment lam 8
      = 5 * quarticNormalizedMoment lam 4 ^ 2 := by
  rw [quarticNormalizedMoment_eight_eq hlam,
    quarticNormalizedMoment_four_eq hlam]
  field_simp
  ring

theorem quarticNormalizedMoment_ten_eq {lam : ℝ}
    (hlam : 0 < lam) :
    quarticNormalizedMoment lam 10
      = (21 / (16 * lam ^ 2)) * quarticNormalizedMoment lam 2 := by
  have h := quarticNormalizedMoment_add_four hlam 6
  norm_num at h
  rw [h, quarticNormalizedMoment_six_eq hlam]
  field_simp
  ring

theorem quarticNormalizedMoment_twelve_eq {lam : ℝ}
    (hlam : 0 < lam) :
    quarticNormalizedMoment lam 12 = 45 / (64 * lam ^ 3) := by
  have h := quarticNormalizedMoment_add_four hlam 8
  norm_num at h
  rw [h, quarticNormalizedMoment_eight_eq hlam]
  field_simp
  ring

/-- Closed product form along the `0 mod 4` ladder:
`m₄ₖ = (∏ j < k, (4j+1)) / (4λ)ᵏ`. -/
theorem quarticNormalizedMoment_four_mul {lam : ℝ}
    (hlam : 0 < lam) (k : ℕ) :
    quarticNormalizedMoment lam (4 * k)
      = (∏ j ∈ Finset.range k, (4 * (j : ℝ) + 1))
        / (4 * lam) ^ k := by
  induction k with
  | zero =>
      simp [quarticNormalizedMoment_zero hlam]
  | succ k ih =>
      have hstep : quarticNormalizedMoment lam (4 * (k + 1))
          = ((4 * k + 1 : ℕ) : ℝ) / (4 * lam)
            * quarticNormalizedMoment lam (4 * k) := by
        have h := quarticNormalizedMoment_add_four hlam (4 * k)
        have hidx : 4 * k + 4 = 4 * (k + 1) := by ring
        rw [hidx] at h
        convert h using 2
        push_cast
        ring
      rw [hstep, ih, Finset.prod_range_succ]
      field_simp
      push_cast
      ring

/-- Closed product form along the `2 mod 4` ladder:
`m₄ₖ₊₂ = m₂ * (∏ j < k, (4j+3)) / (4λ)ᵏ`. -/
theorem quarticNormalizedMoment_four_mul_add_two {lam : ℝ}
    (hlam : 0 < lam) (k : ℕ) :
    quarticNormalizedMoment lam (4 * k + 2)
      = quarticNormalizedMoment lam 2
        * (∏ j ∈ Finset.range k, (4 * (j : ℝ) + 3))
        / (4 * lam) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep : quarticNormalizedMoment lam (4 * (k + 1) + 2)
          = ((4 * k + 3 : ℕ) : ℝ) / (4 * lam)
            * quarticNormalizedMoment lam (4 * k + 2) := by
        have h := quarticNormalizedMoment_add_four hlam
          (4 * k + 2)
        have hidx : 4 * k + 2 + 4 = 4 * (k + 1) + 2 := by ring
        rw [hidx] at h
        convert h using 2
        push_cast
        ring
      rw [hstep, ih, Finset.prod_range_succ]
      field_simp
      push_cast
      ring

/-! ## Strict Cauchy--Schwarz at the adjacent seats -/

theorem integral_sq_sub_quarticDensity_eq {lam : ℝ}
    (hlam : 0 < lam) (s : ℝ) :
    (∫ x : ℝ, (x ^ 2 - s) ^ 2 * quarticDensity lam x)
      = quarticDensityMoment lam 4
        - 2 * s * quarticDensityMoment lam 2
        + s ^ 2 * quarticPartition lam := by
  have heq : (fun x : ℝ => (x ^ 2 - s) ^ 2
        * quarticDensity lam x)
      = fun x : ℝ => x ^ 4 * quarticDensity lam x
          - (2 * s) * (x ^ 2 * quarticDensity lam x)
          + s ^ 2 * quarticDensity lam x := by
    funext x
    ring
  rw [heq]
  calc (∫ x : ℝ, x ^ 4 * quarticDensity lam x
          - (2 * s) * (x ^ 2 * quarticDensity lam x)
          + s ^ 2 * quarticDensity lam x)
      = (∫ x : ℝ, x ^ 4 * quarticDensity lam x
            - (2 * s) * (x ^ 2 * quarticDensity lam x))
          + ∫ x : ℝ, s ^ 2 * quarticDensity lam x :=
        integral_add
          ((integrable_pow_mul_quarticDensity hlam 4).sub
            ((integrable_pow_mul_quarticDensity hlam 2).const_mul
              (2 * s)))
          ((integrable_quarticDensity hlam).const_mul (s ^ 2))
    _ = quarticDensityMoment lam 4
          - 2 * s * quarticDensityMoment lam 2
          + s ^ 2 * quarticPartition lam := by
        rw [integral_sub (integrable_pow_mul_quarticDensity hlam 4)
          ((integrable_pow_mul_quarticDensity hlam 2).const_mul
            (2 * s)), integral_const_mul, integral_const_mul]
        unfold quarticDensityMoment quarticPartition
        ring

theorem integrable_sq_sub_quarticDensity {lam : ℝ}
    (hlam : 0 < lam) (s : ℝ) :
    Integrable (fun x : ℝ => (x ^ 2 - s) ^ 2
      * quarticDensity lam x) := by
  have heq : (fun x : ℝ => (x ^ 2 - s) ^ 2
        * quarticDensity lam x)
      = fun x : ℝ => x ^ 4 * quarticDensity lam x
          - (2 * s) * (x ^ 2 * quarticDensity lam x)
          + s ^ 2 * quarticDensity lam x := by
    funext x
    ring
  rw [heq]
  exact ((integrable_pow_mul_quarticDensity hlam 4).sub
    ((integrable_pow_mul_quarticDensity hlam 2).const_mul
      (2 * s))).add
    ((integrable_quarticDensity hlam).const_mul (s ^ 2))

/-- Strict Cauchy--Schwarz, lower seat: `M₂² < Z M₄`.
The variance of `x²` under the quartic measure is
strictly positive, since `(x² - M₂/Z)² exp (-λ x⁴)` is
positive at `x = 0`. -/
theorem quarticDensityMoment_two_sq_lt {lam : ℝ}
    (hlam : 0 < lam) :
    quarticDensityMoment lam 2 ^ 2
      < quarticPartition lam * quarticDensityMoment lam 4 := by
  set s := quarticDensityMoment lam 2 / quarticPartition lam
    with hs
  have hspos : 0 < s :=
    div_pos (quarticDensityMoment_two_pos hlam)
      (quarticPartition_pos hlam)
  have hpos : 0 < ∫ x : ℝ, (x ^ 2 - s) ^ 2
      * quarticDensity lam x := by
    apply integral_pos_of_integrable_nonneg_nonzero
      (x := (0 : ℝ))
    · exact ((continuous_id.pow 2).sub continuous_const).pow 2
        |>.mul (continuous_quarticDensity lam)
    · exact integrable_sq_sub_quarticDensity hlam s
    · intro x
      exact mul_nonneg (sq_nonneg _)
        (quarticDensity_nonneg lam x)
    · simp [quarticDensity_zero, hspos.ne']
  rw [integral_sq_sub_quarticDensity_eq hlam s] at hpos
  have hZ := quarticPartition_pos hlam
  have key : quarticDensityMoment lam 2 ^ 2
        / quarticPartition lam
      < quarticDensityMoment lam 4 := by
    have h2 : (0 : ℝ) < quarticDensityMoment lam 4
        - quarticDensityMoment lam 2 ^ 2
          / quarticPartition lam := by
      convert hpos using 1
      rw [hs]
      field_simp
      ring
    linarith
  have := (div_lt_iff₀ hZ).mp key
  linarith

theorem integral_sq_cube_sub_quarticDensity_eq {lam : ℝ}
    (hlam : 0 < lam) (t : ℝ) :
    (∫ x : ℝ, (x ^ 3 - t * x) ^ 2 * quarticDensity lam x)
      = quarticDensityMoment lam 6
        - 2 * t * quarticDensityMoment lam 4
        + t ^ 2 * quarticDensityMoment lam 2 := by
  have heq : (fun x : ℝ => (x ^ 3 - t * x) ^ 2
        * quarticDensity lam x)
      = fun x : ℝ => x ^ 6 * quarticDensity lam x
          - (2 * t) * (x ^ 4 * quarticDensity lam x)
          + t ^ 2 * (x ^ 2 * quarticDensity lam x) := by
    funext x
    ring
  rw [heq]
  calc (∫ x : ℝ, x ^ 6 * quarticDensity lam x
          - (2 * t) * (x ^ 4 * quarticDensity lam x)
          + t ^ 2 * (x ^ 2 * quarticDensity lam x))
      = (∫ x : ℝ, x ^ 6 * quarticDensity lam x
            - (2 * t) * (x ^ 4 * quarticDensity lam x))
          + ∫ x : ℝ, t ^ 2 * (x ^ 2 * quarticDensity lam x) :=
        integral_add
          ((integrable_pow_mul_quarticDensity hlam 6).sub
            ((integrable_pow_mul_quarticDensity hlam 4).const_mul
              (2 * t)))
          ((integrable_pow_mul_quarticDensity hlam 2).const_mul
            (t ^ 2))
    _ = quarticDensityMoment lam 6
          - 2 * t * quarticDensityMoment lam 4
          + t ^ 2 * quarticDensityMoment lam 2 := by
        rw [integral_sub (integrable_pow_mul_quarticDensity hlam 6)
          ((integrable_pow_mul_quarticDensity hlam 4).const_mul
            (2 * t)), integral_const_mul, integral_const_mul]
        unfold quarticDensityMoment
        ring

theorem integrable_sq_cube_sub_quarticDensity {lam : ℝ}
    (hlam : 0 < lam) (t : ℝ) :
    Integrable (fun x : ℝ => (x ^ 3 - t * x) ^ 2
      * quarticDensity lam x) := by
  have heq : (fun x : ℝ => (x ^ 3 - t * x) ^ 2
        * quarticDensity lam x)
      = fun x : ℝ => x ^ 6 * quarticDensity lam x
          - (2 * t) * (x ^ 4 * quarticDensity lam x)
          + t ^ 2 * (x ^ 2 * quarticDensity lam x) := by
    funext x
    ring
  rw [heq]
  exact ((integrable_pow_mul_quarticDensity hlam 6).sub
    ((integrable_pow_mul_quarticDensity hlam 4).const_mul
      (2 * t))).add
    ((integrable_pow_mul_quarticDensity hlam 2).const_mul
      (t ^ 2))

/-- Strict Cauchy--Schwarz, upper seat: `M₄² < M₂ M₆`.
`x³` is not a scalar multiple of `x` against the quartic
density: `(x³ - (M₄/M₂) x)² exp (-λ x⁴)` is positive at
`x = 1` or at `x = 2`. -/
theorem quarticDensityMoment_four_sq_lt {lam : ℝ}
    (hlam : 0 < lam) :
    quarticDensityMoment lam 4 ^ 2
      < quarticDensityMoment lam 2
        * quarticDensityMoment lam 6 := by
  set t := quarticDensityMoment lam 4
    / quarticDensityMoment lam 2 with ht
  have hpos : 0 < ∫ x : ℝ, (x ^ 3 - t * x) ^ 2
      * quarticDensity lam x := by
    by_cases ht4 : t = 4
    · apply integral_pos_of_integrable_nonneg_nonzero
        (x := (1 : ℝ))
      · exact ((continuous_id.pow 3).sub
          (continuous_const.mul continuous_id)).pow 2
          |>.mul (continuous_quarticDensity lam)
      · exact integrable_sq_cube_sub_quarticDensity hlam t
      · intro x
        exact mul_nonneg (sq_nonneg _)
          (quarticDensity_nonneg lam x)
      · rw [ht4]
        exact mul_ne_zero (by norm_num)
          (quarticDensity_pos lam 1).ne'
    · apply integral_pos_of_integrable_nonneg_nonzero
        (x := (2 : ℝ))
      · exact ((continuous_id.pow 3).sub
          (continuous_const.mul continuous_id)).pow 2
          |>.mul (continuous_quarticDensity lam)
      · exact integrable_sq_cube_sub_quarticDensity hlam t
      · intro x
        exact mul_nonneg (sq_nonneg _)
          (quarticDensity_nonneg lam x)
      · have hne : (2 : ℝ) ^ 3 - t * 2 ≠ 0 := by
          intro hcon
          apply ht4
          linarith
        exact mul_ne_zero (pow_ne_zero 2 hne)
          (quarticDensity_pos lam 2).ne'
  rw [integral_sq_cube_sub_quarticDensity_eq hlam t] at hpos
  have hM2 := quarticDensityMoment_two_pos hlam
  have key : quarticDensityMoment lam 4 ^ 2
        / quarticDensityMoment lam 2
      < quarticDensityMoment lam 6 := by
    have h2 : (0 : ℝ) < quarticDensityMoment lam 6
        - quarticDensityMoment lam 4 ^ 2
          / quarticDensityMoment lam 2 := by
      convert hpos using 1
      rw [ht]
      field_simp
      ring
    linarith
  have := (div_lt_iff₀ hM2).mp key
  linarith

/-! ## Kurtosis: strictly between `1` and the Wick value `3` -/

theorem quarticNormalizedMoment_two_sq_lt_four {lam : ℝ}
    (hlam : 0 < lam) :
    quarticNormalizedMoment lam 2 ^ 2
      < quarticNormalizedMoment lam 4 := by
  have h := quarticDensityMoment_two_sq_lt hlam
  have hZ := quarticPartition_pos hlam
  unfold quarticNormalizedMoment
  have hmul := mul_lt_mul_of_pos_left h
    (show (0 : ℝ) < (quarticPartition lam ^ 2)⁻¹ from
      inv_pos.mpr (pow_pos hZ 2))
  convert hmul using 1 <;> field_simp

/-- The upper kurtosis bound in unnormalized form:
`Z M₄ < 3 M₂²`, from `M₄² < M₂ M₆` and the recurrence
values `M₄ = Z/(4λ)`, `M₆ = (3/(4λ)) M₂`. -/
theorem quarticPartition_mul_moment_four_lt {lam : ℝ}
    (hlam : 0 < lam) :
    quarticPartition lam * quarticDensityMoment lam 4
      < 3 * quarticDensityMoment lam 2 ^ 2 := by
  have hCS := quarticDensityMoment_four_sq_lt hlam
  rw [quarticDensityMoment_four_eq hlam,
    quarticDensityMoment_six_eq hlam] at hCS
  have hgoal : quarticPartition lam
        * (quarticPartition lam / (4 * lam))
      < 3 * quarticDensityMoment lam 2 ^ 2 := by
    have hmul := mul_lt_mul_of_pos_left hCS
      (show (0 : ℝ) < 4 * lam by linarith)
    have hZ := quarticPartition_pos hlam
    have hM2 := quarticDensityMoment_two_pos hlam
    field_simp at hmul ⊢
    nlinarith [hmul, hZ, hM2, hlam]
  rwa [quarticDensityMoment_four_eq hlam]

theorem quarticNormalizedMoment_four_lt_three_mul_sq {lam : ℝ}
    (hlam : 0 < lam) :
    quarticNormalizedMoment lam 4
      < 3 * quarticNormalizedMoment lam 2 ^ 2 := by
  have h := quarticPartition_mul_moment_four_lt hlam
  have hZ := quarticPartition_pos hlam
  unfold quarticNormalizedMoment
  have hmul := mul_lt_mul_of_pos_left h
    (show (0 : ℝ) < (quarticPartition lam ^ 2)⁻¹ from
      inv_pos.mpr (pow_pos hZ 2))
  convert hmul using 1 <;> field_simp

theorem quarticKurtosis_eq_normalized {lam : ℝ}
    (_hlam : 0 < lam) :
    quarticKurtosis lam
      = quarticNormalizedMoment lam 4
        / quarticNormalizedMoment lam 2 ^ 2 := by
  unfold quarticKurtosis quarticNormalizedMoment
  field_simp

theorem quarticKurtosis_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < quarticKurtosis lam := by
  unfold quarticKurtosis
  exact div_pos
    (mul_pos (quarticDensityMoment_four_pos hlam)
      (quarticPartition_pos hlam))
    (pow_pos (quarticDensityMoment_two_pos hlam) 2)

theorem one_lt_quarticKurtosis {lam : ℝ} (hlam : 0 < lam) :
    1 < quarticKurtosis lam := by
  rw [quarticKurtosis_eq_normalized hlam]
  have hm2 := quarticNormalizedMoment_two_pos hlam
  rw [lt_div_iff₀ (pow_pos hm2 2)]
  have h := quarticNormalizedMoment_two_sq_lt_four hlam
  linarith

/-- **Kurtosis is strictly below the Gaussian Wick value
`3`.** -/
theorem quarticKurtosis_lt_three {lam : ℝ} (hlam : 0 < lam) :
    quarticKurtosis lam < 3 := by
  rw [quarticKurtosis_eq_normalized hlam]
  have hm2 := quarticNormalizedMoment_two_pos hlam
  rw [div_lt_iff₀ (pow_pos hm2 2)]
  exact quarticNormalizedMoment_four_lt_three_mul_sq hlam

theorem quarticKurtosis_mem_Ioo {lam : ℝ} (hlam : 0 < lam) :
    quarticKurtosis lam ∈ Ioo 1 3 :=
  ⟨one_lt_quarticKurtosis hlam, quarticKurtosis_lt_three hlam⟩

/-- Kill: the quartic kurtosis is not the Gaussian value. -/
theorem quarticKurtosis_ne_three {lam : ℝ} (hlam : 0 < lam) :
    quarticKurtosis lam ≠ 3 :=
  ne_of_lt (quarticKurtosis_lt_three hlam)

/-- Excess kurtosis is strictly negative (platykurtic
against the Wick value, at this one-mode seat). -/
theorem quarticKurtosis_sub_three_neg {lam : ℝ}
    (hlam : 0 < lam) :
    quarticKurtosis lam - 3 < 0 := by
  have h := quarticKurtosis_lt_three hlam
  linarith

/-- Explicit two-sided bound on the variance scale:
`1/(12λ) < m₂² < 1/(4λ)`. -/
theorem quarticNormalizedMoment_two_sq_mem_Ioo {lam : ℝ}
    (hlam : 0 < lam) :
    quarticNormalizedMoment lam 2 ^ 2
      ∈ Ioo (1 / (12 * lam)) (1 / (4 * lam)) := by
  constructor
  · have h4 := quarticNormalizedMoment_four_eq hlam
    have hlt := quarticNormalizedMoment_four_lt_three_mul_sq hlam
    rw [h4] at hlt
    have h : 1 / (4 * lam)
        < 3 * quarticNormalizedMoment lam 2 ^ 2 := hlt
    have hmul := mul_lt_mul_of_pos_left h
      (show (0 : ℝ) < 1 / 3 by norm_num)
    calc 1 / (12 * lam) = 1 / 3 * (1 / (4 * lam)) := by
          field_simp
          ring
      _ < 1 / 3 * (3 * quarticNormalizedMoment lam 2 ^ 2) :=
          hmul
      _ = quarticNormalizedMoment lam 2 ^ 2 := by ring
  · have h4 := quarticNormalizedMoment_four_eq hlam
    have hlt := quarticNormalizedMoment_two_sq_lt_four hlam
    rwa [h4] at hlt

/-- Unnormalized form of the lower variance bound:
`Z²/(12λ) < M₂²`. -/
theorem quarticPartition_sq_div_lt_moment_two_sq {lam : ℝ}
    (hlam : 0 < lam) :
    quarticPartition lam ^ 2 / (12 * lam)
      < quarticDensityMoment lam 2 ^ 2 := by
  have h := quarticPartition_mul_moment_four_lt hlam
  rw [quarticDensityMoment_four_eq hlam] at h
  have hZ := quarticPartition_pos hlam
  field_simp at h ⊢
  nlinarith [h, hZ, hlam]

/-! ## Kills: Wick pairing and Wick recurrence fail -/

/-- Kill: fourth moment is not the Wick pairing value
`3 m₂²`. -/
theorem quarticNormalizedMoment_four_ne_wick {lam : ℝ}
    (hlam : 0 < lam) :
    quarticNormalizedMoment lam 4
      ≠ 3 * quarticNormalizedMoment lam 2 ^ 2 :=
  ne_of_lt (quarticNormalizedMoment_four_lt_three_mul_sq hlam)

/-- The connected four-point value is strictly negative. -/
theorem quarticConnectedFour_neg {lam : ℝ} (hlam : 0 < lam) :
    quarticConnectedFour lam < 0 := by
  unfold quarticConnectedFour
  have h := quarticNormalizedMoment_four_lt_three_mul_sq hlam
  linarith

/-- Kill: the connected four-point value does not vanish;
the one-mode quartic state is not Gaussian at fourth
order. -/
theorem quarticConnectedFour_ne_zero {lam : ℝ}
    (hlam : 0 < lam) :
    quarticConnectedFour lam ≠ 0 :=
  ne_of_lt (quarticConnectedFour_neg hlam)

theorem quarticConnectedFour_eq {lam : ℝ} (hlam : 0 < lam) :
    quarticConnectedFour lam
      = quarticNormalizedMoment lam 2 ^ 2
        * (quarticKurtosis lam - 3) := by
  unfold quarticConnectedFour
  rw [quarticKurtosis_eq_normalized hlam]
  have hm2 := quarticNormalizedMoment_two_pos hlam
  field_simp

/-- Sixth moment strictly between `3 m₂³` and `9 m₂³`;
the Wick pairing value is `15 m₂³`. -/
theorem quarticNormalizedMoment_six_mem_Ioo {lam : ℝ}
    (hlam : 0 < lam) :
    quarticNormalizedMoment lam 6
      ∈ Ioo (3 * quarticNormalizedMoment lam 2 ^ 3)
        (9 * quarticNormalizedMoment lam 2 ^ 3) := by
  have hm2 := quarticNormalizedMoment_two_pos hlam
  rw [quarticNormalizedMoment_six_eq_three_mul hlam]
  constructor
  · have h := quarticNormalizedMoment_two_sq_lt_four hlam
    nlinarith [mul_lt_mul_of_pos_left h
      (show (0 : ℝ) < 3 * quarticNormalizedMoment lam 2 by
        linarith)]
  · have h := quarticNormalizedMoment_four_lt_three_mul_sq hlam
    nlinarith [mul_lt_mul_of_pos_left h
      (show (0 : ℝ) < 3 * quarticNormalizedMoment lam 2 by
        linarith)]

/-- Kill: sixth moment is not the Wick pairing value
`15 m₂³`. -/
theorem quarticNormalizedMoment_six_ne_wick {lam : ℝ}
    (hlam : 0 < lam) :
    quarticNormalizedMoment lam 6
      ≠ 15 * quarticNormalizedMoment lam 2 ^ 3 := by
  have h := (quarticNormalizedMoment_six_mem_Ioo hlam).2
  have hm2 := quarticNormalizedMoment_two_pos hlam
  intro hcon
  rw [hcon] at h
  nlinarith [pow_pos hm2 3]

/-- Eighth moment strictly between `5 m₂⁴` and `45 m₂⁴`;
the Wick pairing value is `105 m₂⁴`. -/
theorem quarticNormalizedMoment_eight_mem_Ioo {lam : ℝ}
    (hlam : 0 < lam) :
    quarticNormalizedMoment lam 8
      ∈ Ioo (5 * quarticNormalizedMoment lam 2 ^ 4)
        (45 * quarticNormalizedMoment lam 2 ^ 4) := by
  have hm2 := quarticNormalizedMoment_two_pos hlam
  have hm4 := quarticNormalizedMoment_four_pos hlam
  rw [quarticNormalizedMoment_eight_eq_five_mul_sq hlam]
  have hlow := quarticNormalizedMoment_two_sq_lt_four hlam
  have hhigh := quarticNormalizedMoment_four_lt_three_mul_sq hlam
  constructor
  · have hsq : (quarticNormalizedMoment lam 2 ^ 2) ^ 2
        < quarticNormalizedMoment lam 4 ^ 2 :=
      pow_lt_pow_left₀ hlow (sq_nonneg _) (by norm_num)
    nlinarith [hsq]
  · have hsq : quarticNormalizedMoment lam 4 ^ 2
        < (3 * quarticNormalizedMoment lam 2 ^ 2) ^ 2 :=
      pow_lt_pow_left₀ hhigh hm4.le (by norm_num)
    nlinarith [hsq]

/-- Kill: eighth moment is not the Wick pairing value
`105 m₂⁴`. -/
theorem quarticNormalizedMoment_eight_ne_wick {lam : ℝ}
    (hlam : 0 < lam) :
    quarticNormalizedMoment lam 8
      ≠ 105 * quarticNormalizedMoment lam 2 ^ 4 := by
  have h := (quarticNormalizedMoment_eight_mem_Ioo hlam).2
  have hm2 := quarticNormalizedMoment_two_pos hlam
  intro hcon
  rw [hcon] at h
  nlinarith [pow_pos hm2 4]

/-- Kill: the Wick step-2 recurrence
`mₙ₊₂ = (n+1) m₂ mₙ` does not hold for all `n` at the
quartic seat; it fails already at `n = 2`.  The true
recurrence steps by `4` (`quarticNormalizedMoment_add_four`). -/
theorem quarticNormalizedMoment_not_wick_recurrence {lam : ℝ}
    (hlam : 0 < lam) :
    ¬ ∀ n : ℕ, quarticNormalizedMoment lam (n + 2)
        = (n + 1 : ℝ) * quarticNormalizedMoment lam 2
          * quarticNormalizedMoment lam n := by
  intro h
  have h2 := h 2
  norm_num at h2
  apply quarticNormalizedMoment_four_ne_wick hlam
  rw [h2]
  ring

/-- Kill: the `n = 4` Wick step would give `5 m₂ m₄`;
the true sixth moment is `3 m₂ m₄`, and `m₂ m₄ > 0`. -/
theorem quarticNormalizedMoment_six_ne_wick_step {lam : ℝ}
    (hlam : 0 < lam) :
    quarticNormalizedMoment lam 6
      ≠ 5 * quarticNormalizedMoment lam 2
        * quarticNormalizedMoment lam 4 := by
  rw [quarticNormalizedMoment_six_eq_three_mul hlam]
  have hm2 := quarticNormalizedMoment_two_pos hlam
  have hm4 := quarticNormalizedMoment_four_pos hlam
  intro hcon
  nlinarith [mul_pos hm2 hm4]

/-- Exact sixth-cumulant combination
`m₆ - 15 m₄ m₂ + 30 m₂³ = 30 m₂³ - 12 m₂ m₄`.
No sign is claimed (FRONTIER in the header). -/
theorem quarticSixthCumulant_eq {lam : ℝ} (hlam : 0 < lam) :
    quarticNormalizedMoment lam 6
        - 15 * quarticNormalizedMoment lam 4
          * quarticNormalizedMoment lam 2
        + 30 * quarticNormalizedMoment lam 2 ^ 3
      = 30 * quarticNormalizedMoment lam 2 ^ 3
        - 12 * quarticNormalizedMoment lam 2
          * quarticNormalizedMoment lam 4 := by
  rw [quarticNormalizedMoment_six_eq_three_mul hlam]
  ring

end ThetLogos
