import ThetLogos.InteractingGaussianPerturbationSeatPin
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Quartic density finite seat pin
NO CLAIM, dials 1/4, moved 0. Zero sorry.

The genuine one-mode quartic density named as FRONTIER by
`InteractingGaussianPerturbationSeatPin` (whose perturbation
was a convex mixture, not an interacting density), at the
finite one-mode seat only:

  `quarticDensity λ x = exp (-λ x⁴)`,  `λ > 0`,

against Lebesgue measure on `ℝ`.  What is proved:

* **Gaussian domination.** For `λ > 0`,
  `exp (-λ x⁴) ≤ exp (1/(4λ)) * exp (-x²)` pointwise
  (from `x² ≤ λ x⁴ + 1/(4λ)`), hence the density and
  every polynomial moment `xⁿ * exp (-λ x⁴)` are
  integrable, with absolute moments bounded by
  `exp (1/(4λ))` times the corresponding absolute
  Gaussian moment `∫ |x|ⁿ exp (-x²)`.
* **Sharp normalizability.** The density is integrable
  iff `0 < λ`: for `λ ≤ 0` it is `≥ 1` everywhere, so
  integrability would make the constant `1` integrable
  on `ℝ`, which it is not (kill).
* **Partition function.** `Z(λ) = ∫ exp (-λ x⁴)` satisfies
  `exp (-λ) ≤ Z(λ) ≤ exp (1/(4λ)) * √π`, in particular
  `0 < Z(λ)`; `Z` and every even moment are antitone
  in `λ`; the tail `∫_{|x| ≥ R} exp (-λ x⁴)` is at most
  `√(π / (λ R²))` for `R > 0`.
* **Moments.** Odd moments vanish exactly; even moments
  are strictly positive with an explicit lower bound;
  `M₂² ≤ Z * M₄` (Cauchy–Schwarz at this seat, via
  `∫ (x² - M₂/Z)² exp (-λ x⁴) ≥ 0`); exponential moments
  `∫ exp (t x) exp (-λ x⁴)` are finite with an explicit
  bound through `Z(λ/2)`.
* **Normalized measure.** `quarticMeasure λ` is a
  probability measure for `λ > 0`, every power is
  integrable under it, its `n`-th moment is
  `Z(λ)⁻¹ * Mₙ(λ)`, mean `0`, second moment `> 0`, and
  fourth moment at least the square of the second.
* **Kill.** For `λ > 0` the quartic density is not any
  Gaussian density `exp (-b x²)` (values at `x = 1, 2`
  force `b = λ` and `b = 4λ`).

FENCE ON ITS FACE: one real mode, Lebesgue reference
measure.  NOT a measure on field configurations, NOT
`exp (-λ ∫ φ⁴)` against a Gaussian field measure, no
dynamics, no OS bundle, no continuum limit, NOT
continuum QFT / Yang--Mills / Clay.
FRONTIER: exact Gamma-function values of `Z(λ)` and the
moments, the scaling law `Z(λ) = λ⁻¹ᐟ⁴ Z(1)`, the exact
kurtosis ratio `M₄ Z / M₂²` (in particular `< 3`, the
Gaussian Wick value), the moment recurrence
`Mₙ = (n-3)/(4λ) * Mₙ₋₄`, and any multi-mode /
continuum lift.
-/

open MeasureTheory Set

namespace ThetLogos

/-- The one-mode quartic density `exp (-lam x⁴)`. -/
noncomputable def quarticDensity (lam x : ℝ) : ℝ :=
  Real.exp (-lam * x ^ 4)

/-- Partition function `Z(lam) = ∫ exp (-lam x⁴) dx`. -/
noncomputable def quarticPartition (lam : ℝ) : ℝ :=
  ∫ x : ℝ, quarticDensity lam x

/-- Unnormalized `n`-th moment `∫ xⁿ exp (-lam x⁴) dx`. -/
noncomputable def quarticDensityMoment (lam : ℝ) (n : ℕ) : ℝ :=
  ∫ x : ℝ, x ^ n * quarticDensity lam x

/-- The normalized quartic probability measure (a genuine
probability measure for `lam > 0`, proved below). -/
noncomputable def quarticMeasure (lam : ℝ) : Measure ℝ :=
  volume.withDensity fun x =>
    ENNReal.ofReal ((quarticPartition lam)⁻¹ * quarticDensity lam x)

/-! ## Pointwise facts -/

theorem quarticDensity_pos (lam x : ℝ) :
    0 < quarticDensity lam x :=
  Real.exp_pos _

theorem quarticDensity_nonneg (lam x : ℝ) :
    0 ≤ quarticDensity lam x :=
  (quarticDensity_pos lam x).le

theorem quarticDensity_zero (lam : ℝ) :
    quarticDensity lam 0 = 1 := by
  simp [quarticDensity]

theorem quarticDensity_even (lam x : ℝ) :
    quarticDensity lam (-x) = quarticDensity lam x := by
  unfold quarticDensity
  congr 1
  ring

theorem continuous_quarticDensity (lam : ℝ) :
    Continuous (quarticDensity lam) := by
  unfold quarticDensity
  fun_prop

theorem measurable_quarticDensity (lam : ℝ) :
    Measurable (quarticDensity lam) :=
  (continuous_quarticDensity lam).measurable

theorem quarticDensity_le_one {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    quarticDensity lam x ≤ 1 := by
  unfold quarticDensity
  calc Real.exp (-lam * x ^ 4) ≤ Real.exp 0 :=
        Real.exp_le_exp.mpr (by
          have h : (0 : ℝ) ≤ lam * x ^ 4 :=
            mul_nonneg hlam (by positivity)
          linarith)
    _ = 1 := Real.exp_zero

theorem quarticDensity_antitone {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂)
    (x : ℝ) :
    quarticDensity lam₂ x ≤ quarticDensity lam₁ x := by
  unfold quarticDensity
  apply Real.exp_le_exp.mpr
  have h4 : (0 : ℝ) ≤ x ^ 4 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h h4]

/-- The completing-the-square bound behind Gaussian
domination: `x² ≤ μ x⁴ + 1/(4μ)` for `μ > 0`. -/
theorem sq_le_quartic_add {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    x ^ 2 ≤ μ * x ^ 4 + 1 / (4 * μ) := by
  have h : (0 : ℝ) ≤ μ * (x ^ 2 - 1 / (2 * μ)) ^ 2 :=
    mul_nonneg hμ.le (sq_nonneg _)
  have hexp : μ * (x ^ 2 - 1 / (2 * μ)) ^ 2
      = μ * x ^ 4 - x ^ 2 + 1 / (4 * μ) := by
    field_simp
    ring
  linarith

/-- Gaussian domination of the quartic density. -/
theorem quarticDensity_le_gaussian {lam : ℝ} (hlam : 0 < lam)
    (x : ℝ) :
    quarticDensity lam x
      ≤ Real.exp (1 / (4 * lam)) * Real.exp (-x ^ 2) := by
  unfold quarticDensity
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := sq_le_quartic_add hlam x
  linarith

/-- For `|x| ≥ 1` the quartic density is below the
Gaussian density with the same coupling. -/
theorem quarticDensity_le_gaussian_of_one_le_abs
    {lam : ℝ} (hlam : 0 ≤ lam) {x : ℝ} (hx : 1 ≤ |x|) :
    quarticDensity lam x ≤ Real.exp (-lam * x ^ 2) := by
  unfold quarticDensity
  apply Real.exp_le_exp.mpr
  have h : x ^ 2 ≤ x ^ 4 := by
    have h2 : (1 : ℝ) ≤ x ^ 2 := by
      rw [← sq_abs]
      exact one_le_pow₀ hx
    nlinarith [sq_nonneg x]
  nlinarith [mul_le_mul_of_nonneg_left h hlam]

/-- Kill: for `lam > 0` the quartic density is not any
Gaussian density `exp (-b x²)`. -/
theorem quarticDensity_ne_gaussian {lam : ℝ} (hlam : 0 < lam)
    (b : ℝ) :
    ¬ ∀ x : ℝ, quarticDensity lam x = Real.exp (-b * x ^ 2) := by
  intro h
  have h1 := h 1
  have h2 := h 2
  unfold quarticDensity at h1 h2
  norm_num at h1 h2
  linarith

/-! ## Integrability -/

theorem integrable_abs_pow_mul_gaussian (n : ℕ) :
    Integrable (fun x : ℝ => |x| ^ n * Real.exp (-x ^ 2)) := by
  have h0 := integrable_rpow_mul_exp_neg_mul_sq
    (b := (1 : ℝ)) one_pos (s := (n : ℝ))
    (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n))
  have h : Integrable (fun x : ℝ =>
      x ^ n * Real.exp (-(1 : ℝ) * x ^ 2)) := by
    simpa [Real.rpow_natCast] using h0
  refine h.mono ?_ (ae_of_all _ fun x => ?_)
  · exact ((continuous_abs.pow n).mul
      (Real.continuous_exp.comp
        (continuous_id.pow 2).neg)).aestronglyMeasurable
  · apply le_of_eq
    calc ‖|x| ^ n * Real.exp (-x ^ 2)‖
        = ‖x‖ ^ n * ‖Real.exp (-x ^ 2)‖ := by
          rw [norm_mul, norm_pow]
          simp [Real.norm_eq_abs]
      _ = ‖x ^ n * Real.exp (-(1 : ℝ) * x ^ 2)‖ := by
          rw [norm_mul, norm_pow]
          simp

theorem integrable_pow_mul_quarticDensity {lam : ℝ}
    (hlam : 0 < lam) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * quarticDensity lam x) := by
  have hg := (integrable_abs_pow_mul_gaussian n).const_mul
    (Real.exp (1 / (4 * lam)))
  refine hg.mono' ?_ (ae_of_all _ fun x => ?_)
  · exact ((continuous_id.pow n).mul
      (continuous_quarticDensity lam)).aestronglyMeasurable
  · have hle := quarticDensity_le_gaussian hlam x
    have hmul : |x| ^ n * quarticDensity lam x
        ≤ |x| ^ n
          * (Real.exp (1 / (4 * lam)) * Real.exp (-x ^ 2)) :=
      mul_le_mul_of_nonneg_left hle
        (pow_nonneg (abs_nonneg x) n)
    simp only [Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_nonneg (quarticDensity_nonneg lam x)]
    calc |x| ^ n * quarticDensity lam x
        ≤ |x| ^ n
            * (Real.exp (1 / (4 * lam)) * Real.exp (-x ^ 2)) :=
          hmul
      _ = Real.exp (1 / (4 * lam))
            * (|x| ^ n * Real.exp (-x ^ 2)) := by ring

theorem integrable_quarticDensity {lam : ℝ} (hlam : 0 < lam) :
    Integrable (quarticDensity lam) := by
  simpa using integrable_pow_mul_quarticDensity hlam 0

theorem integrable_abs_pow_mul_quarticDensity {lam : ℝ}
    (hlam : 0 < lam) (n : ℕ) :
    Integrable (fun x : ℝ => |x| ^ n * quarticDensity lam x) := by
  refine (integrable_pow_mul_quarticDensity hlam n).mono ?_
    (ae_of_all _ fun x => ?_)
  · exact ((continuous_abs.pow n).mul
      (continuous_quarticDensity lam)).aestronglyMeasurable
  · apply le_of_eq
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    simp [Real.norm_eq_abs]

/-- Kill: for `lam ≤ 0` the density is `≥ 1` everywhere and
not integrable. -/
theorem not_integrable_quarticDensity_of_nonpos {lam : ℝ}
    (hlam : lam ≤ 0) :
    ¬ Integrable (quarticDensity lam) := by
  intro h
  have hge : ∀ x : ℝ, (1 : ℝ) ≤ quarticDensity lam x := by
    intro x
    unfold quarticDensity
    apply Real.one_le_exp_iff.mpr
    have : (0 : ℝ) ≤ (-lam) * x ^ 4 :=
      mul_nonneg (neg_nonneg.mpr hlam) (by positivity)
    linarith
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) :=
    h.mono' aestronglyMeasurable_const
      (ae_of_all _ fun x => by
        simp only [Real.norm_eq_abs, abs_one]
        exact hge x)
  rw [integrable_const_iff] at h1
  rcases h1 with h10 | hfin
  · exact one_ne_zero h10
  · have hlt := measure_lt_top (volume : Measure ℝ) univ
    simp at hlt

/-- Sharp normalizability: integrable iff `0 < lam`. -/
theorem integrable_quarticDensity_iff {lam : ℝ} :
    Integrable (quarticDensity lam) ↔ 0 < lam :=
  ⟨fun h => by
    by_contra hlam
    exact not_integrable_quarticDensity_of_nonpos
      (le_of_not_gt hlam) h,
   integrable_quarticDensity⟩

/-! ## Partition function and moment bounds -/

/-- Lower bound for a nonnegative integral from a constant
lower bound on an interval. -/
theorem integral_ge_of_Icc_lower {f : ℝ → ℝ} {a b c : ℝ}
    (hint : Integrable f) (hnn : ∀ x, 0 ≤ f x) (hab : a ≤ b)
    (hlower : ∀ x ∈ Icc a b, c ≤ f x) :
    c * (b - a) ≤ ∫ x : ℝ, f x := by
  have hvol : (volume (Icc a b)).toReal = b - a := by
    rw [Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  calc c * (b - a) = ∫ _x in Icc a b, c := by
        rw [integral_const]
        simp only [Measure.real, Measure.restrict_apply_univ,
          hvol, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in Icc a b, f x :=
        setIntegral_mono_on
          (integrableOn_const (hs := by
            simp [Real.volume_Icc]))
          hint.integrableOn measurableSet_Icc hlower
    _ ≤ ∫ x : ℝ, f x :=
        setIntegral_le_integral hint (ae_of_all _ hnn)

theorem quarticDensity_ge_exp_neg_on_Icc {lam : ℝ}
    (hlam : 0 ≤ lam) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Real.exp (-lam) ≤ quarticDensity lam x := by
  unfold quarticDensity
  apply Real.exp_le_exp.mpr
  have h4 : x ^ 4 ≤ 1 :=
    pow_le_one₀ hx.1 hx.2
  nlinarith [mul_le_mul_of_nonneg_left h4 hlam]

theorem exp_neg_le_quarticPartition {lam : ℝ} (hlam : 0 < lam) :
    Real.exp (-lam) ≤ quarticPartition lam := by
  have h := integral_ge_of_Icc_lower
    (integrable_quarticDensity hlam)
    (quarticDensity_nonneg lam) (by norm_num)
    (fun x hx => quarticDensity_ge_exp_neg_on_Icc hlam.le hx)
  simpa [quarticPartition] using h

theorem quarticPartition_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < quarticPartition lam :=
  lt_of_lt_of_le (Real.exp_pos _)
    (exp_neg_le_quarticPartition hlam)

theorem quarticPartition_ne_zero {lam : ℝ} (hlam : 0 < lam) :
    quarticPartition lam ≠ 0 :=
  (quarticPartition_pos hlam).ne'

theorem quarticPartition_le_gaussian {lam : ℝ} (hlam : 0 < lam) :
    quarticPartition lam
      ≤ Real.exp (1 / (4 * lam)) * Real.sqrt Real.pi := by
  unfold quarticPartition
  calc ∫ x : ℝ, quarticDensity lam x
      ≤ ∫ x : ℝ, Real.exp (1 / (4 * lam))
            * Real.exp (-(1 : ℝ) * x ^ 2) :=
        integral_mono_ae (integrable_quarticDensity hlam)
          ((integrable_exp_neg_mul_sq one_pos).const_mul _)
          (ae_of_all _ fun x => by
            have h := quarticDensity_le_gaussian hlam x
            simpa using h)
    _ = Real.exp (1 / (4 * lam)) * Real.sqrt Real.pi := by
        rw [integral_const_mul, integral_gaussian]
        simp

theorem quarticPartition_antitone {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (h : lam₁ ≤ lam₂) :
    quarticPartition lam₂ ≤ quarticPartition lam₁ := by
  unfold quarticPartition
  exact integral_mono_ae
    (integrable_quarticDensity (lt_of_lt_of_le hlam₁ h))
    (integrable_quarticDensity hlam₁)
    (ae_of_all _ fun x => quarticDensity_antitone h x)

/-- Absolute moment bound against the Gaussian moment. -/
theorem abs_quarticDensityMoment_le_gaussian {lam : ℝ} (hlam : 0 < lam)
    (n : ℕ) :
    |quarticDensityMoment lam n|
      ≤ Real.exp (1 / (4 * lam))
        * ∫ x : ℝ, |x| ^ n * Real.exp (-x ^ 2) := by
  unfold quarticDensityMoment
  calc |∫ x : ℝ, x ^ n * quarticDensity lam x|
      = ‖∫ x : ℝ, x ^ n * quarticDensity lam x‖ := by
        rw [Real.norm_eq_abs]
    _ ≤ ∫ x : ℝ, ‖x ^ n * quarticDensity lam x‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x : ℝ, |x| ^ n * quarticDensity lam x := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          simp [Real.norm_eq_abs,
            abs_of_nonneg (quarticDensity_nonneg lam x)]
    _ ≤ ∫ x : ℝ, Real.exp (1 / (4 * lam))
          * (|x| ^ n * Real.exp (-x ^ 2)) :=
        integral_mono_ae
          (integrable_abs_pow_mul_quarticDensity hlam n)
          ((integrable_abs_pow_mul_gaussian n).const_mul _)
          (ae_of_all _ fun x => by
            have hle := quarticDensity_le_gaussian hlam x
            have hmul := mul_le_mul_of_nonneg_left hle
              (pow_nonneg (abs_nonneg x) n)
            calc |x| ^ n * quarticDensity lam x
                ≤ |x| ^ n * (Real.exp (1 / (4 * lam))
                    * Real.exp (-x ^ 2)) := hmul
              _ = Real.exp (1 / (4 * lam))
                    * (|x| ^ n * Real.exp (-x ^ 2)) := by ring)
    _ = Real.exp (1 / (4 * lam))
          * ∫ x : ℝ, |x| ^ n * Real.exp (-x ^ 2) :=
        integral_const_mul _ _

theorem quarticDensityMoment_zero (lam : ℝ) :
    quarticDensityMoment lam 0 = quarticPartition lam := by
  simp [quarticDensityMoment, quarticPartition]

/-- Odd moments vanish exactly. -/
theorem quarticDensityMoment_odd (lam : ℝ) (k : ℕ) :
    quarticDensityMoment lam (2 * k + 1) = 0 := by
  have hneg : quarticDensityMoment lam (2 * k + 1)
      = -quarticDensityMoment lam (2 * k + 1) := by
    unfold quarticDensityMoment
    calc (∫ x : ℝ, x ^ (2 * k + 1) * quarticDensity lam x)
        = ∫ x : ℝ, (-x) ^ (2 * k + 1)
            * quarticDensity lam (-x) :=
          (integral_neg_eq_self _ volume).symm
      _ = ∫ x : ℝ, -(x ^ (2 * k + 1)
            * quarticDensity lam x) := by
          apply integral_congr_ae
          exact ae_of_all _ fun x => by
            dsimp only
            rw [quarticDensity_even,
              Odd.neg_pow ⟨k, rfl⟩]
            ring
      _ = -∫ x : ℝ, x ^ (2 * k + 1)
            * quarticDensity lam x := integral_neg _
  linarith

theorem quarticDensityMoment_one (lam : ℝ) :
    quarticDensityMoment lam 1 = 0 := by
  simpa using quarticDensityMoment_odd lam 0

theorem quarticDensityMoment_three (lam : ℝ) :
    quarticDensityMoment lam 3 = 0 := by
  have h := quarticDensityMoment_odd lam 1
  norm_num at h
  exact h

/-- Even moments have an explicit positive lower bound. -/
theorem quarticDensityMoment_even_lower {lam : ℝ} (hlam : 0 < lam)
    (k : ℕ) :
    (1 / 2 : ℝ) ^ (2 * k) * Real.exp (-lam) * (1 / 2)
      ≤ quarticDensityMoment lam (2 * k) := by
  have h := integral_ge_of_Icc_lower
    (f := fun x : ℝ => x ^ (2 * k) * quarticDensity lam x)
    (a := (1 / 2 : ℝ)) (b := 1)
    (c := (1 / 2 : ℝ) ^ (2 * k) * Real.exp (-lam))
    (integrable_pow_mul_quarticDensity hlam _)
    (fun x => mul_nonneg
      (Even.pow_nonneg ⟨k, by ring⟩ x)
      (quarticDensity_nonneg lam x)) (by norm_num)
    (fun x hx => by
      have hx01 : x ∈ Icc (0 : ℝ) 1 :=
        ⟨le_trans (by norm_num) hx.1, hx.2⟩
      have hpow : (1 / 2 : ℝ) ^ (2 * k) ≤ x ^ (2 * k) :=
        pow_le_pow_left₀ (by norm_num) hx.1 _
      have hden := quarticDensity_ge_exp_neg_on_Icc
        hlam.le hx01
      exact mul_le_mul hpow hden (Real.exp_pos _).le
        (pow_nonneg hx01.1 _))
  have h' : (1 / 2 : ℝ) ^ (2 * k) * Real.exp (-lam) * (1 / 2)
      ≤ ∫ x : ℝ, x ^ (2 * k) * quarticDensity lam x := by
    convert h using 1
    ring
  exact h'

theorem quarticDensityMoment_even_pos {lam : ℝ} (hlam : 0 < lam)
    (k : ℕ) :
    0 < quarticDensityMoment lam (2 * k) :=
  lt_of_lt_of_le
    (by positivity : (0 : ℝ)
      < (1 / 2 : ℝ) ^ (2 * k) * Real.exp (-lam) * (1 / 2))
    (quarticDensityMoment_even_lower hlam k)

theorem quarticDensityMoment_even_antitone {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (h : lam₁ ≤ lam₂) (k : ℕ) :
    quarticDensityMoment lam₂ (2 * k) ≤ quarticDensityMoment lam₁ (2 * k) := by
  unfold quarticDensityMoment
  exact integral_mono_ae
    (integrable_pow_mul_quarticDensity
      (lt_of_lt_of_le hlam₁ h) _)
    (integrable_pow_mul_quarticDensity hlam₁ _)
    (ae_of_all _ fun x =>
      mul_le_mul_of_nonneg_left
        (quarticDensity_antitone h x)
        (Even.pow_nonneg ⟨k, by ring⟩ x))

/-- Cauchy–Schwarz at this seat: `M₂² ≤ Z * M₄`. -/
theorem quarticDensityMoment_two_sq_le {lam : ℝ} (hlam : 0 < lam) :
    quarticDensityMoment lam 2 ^ 2
      ≤ quarticPartition lam * quarticDensityMoment lam 4 := by
  set t := quarticDensityMoment lam 2 / quarticPartition lam with ht
  have hnn : (0 : ℝ) ≤ ∫ x : ℝ,
      (x ^ 2 - t) ^ 2 * quarticDensity lam x :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _)
      (quarticDensity_nonneg lam x)
  have hexp : (∫ x : ℝ, (x ^ 2 - t) ^ 2
        * quarticDensity lam x)
      = quarticDensityMoment lam 4 - 2 * t * quarticDensityMoment lam 2
        + t ^ 2 * quarticPartition lam := by
    have hcong : (∫ x : ℝ, (x ^ 2 - t) ^ 2
          * quarticDensity lam x)
        = ∫ x : ℝ, (x ^ 4 * quarticDensity lam x
          - (2 * t) * (x ^ 2 * quarticDensity lam x)
          + t ^ 2 * quarticDensity lam x) := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by ring
    rw [hcong]
    calc (∫ x : ℝ, x ^ 4 * quarticDensity lam x
            - (2 * t) * (x ^ 2 * quarticDensity lam x)
            + t ^ 2 * quarticDensity lam x)
        = (∫ x : ℝ, x ^ 4 * quarticDensity lam x
              - (2 * t) * (x ^ 2 * quarticDensity lam x))
            + ∫ x : ℝ, t ^ 2 * quarticDensity lam x :=
          integral_add
            ((integrable_pow_mul_quarticDensity hlam 4).sub
              ((integrable_pow_mul_quarticDensity hlam 2).const_mul
                (2 * t)))
            ((integrable_quarticDensity hlam).const_mul (t ^ 2))
      _ = ((∫ x : ℝ, x ^ 4 * quarticDensity lam x)
              - ∫ x : ℝ, (2 * t)
                  * (x ^ 2 * quarticDensity lam x))
            + ∫ x : ℝ, t ^ 2 * quarticDensity lam x := by
          rw [integral_sub
            (integrable_pow_mul_quarticDensity hlam 4)
            ((integrable_pow_mul_quarticDensity hlam 2).const_mul
              (2 * t))]
      _ = quarticDensityMoment lam 4
            - 2 * t * quarticDensityMoment lam 2
            + t ^ 2 * quarticPartition lam := by
          rw [integral_const_mul, integral_const_mul]
          rfl
  rw [hexp] at hnn
  have hZ := quarticPartition_pos hlam
  have key : quarticDensityMoment lam 2 ^ 2 / quarticPartition lam
      ≤ quarticDensityMoment lam 4 := by
    have h2 : (0 : ℝ) ≤ quarticDensityMoment lam 4
        - quarticDensityMoment lam 2 ^ 2 / quarticPartition lam := by
      convert hnn using 1
      rw [ht]
      field_simp
      ring
    linarith
  have := (div_le_iff₀ hZ).mp key
  linarith [this]

/-- Tail bound against the Gaussian tail scale. -/
theorem quarticDensity_tail_le {lam R : ℝ} (hlam : 0 < lam)
    (hR : 0 < R) :
    ∫ x in {x : ℝ | R ≤ |x|}, quarticDensity lam x
      ≤ Real.sqrt (Real.pi / (lam * R ^ 2)) := by
  have hb : (0 : ℝ) < lam * R ^ 2 :=
    mul_pos hlam (by positivity)
  calc ∫ x in {x : ℝ | R ≤ |x|}, quarticDensity lam x
      ≤ ∫ x in {x : ℝ | R ≤ |x|},
          Real.exp (-(lam * R ^ 2) * x ^ 2) := by
        apply setIntegral_mono_on
          (integrable_quarticDensity hlam).integrableOn
          (integrable_exp_neg_mul_sq hb).integrableOn
        · exact measurableSet_le measurable_const
            continuous_abs.measurable
        · intro x hx
          unfold quarticDensity
          apply Real.exp_le_exp.mpr
          have hR2 : R ^ 2 ≤ x ^ 2 := by
            have h := pow_le_pow_left₀ hR.le hx 2
            rwa [sq_abs] at h
          have hmul := mul_le_mul_of_nonneg_left hR2
            (show (0 : ℝ) ≤ lam * x ^ 2 from
              mul_nonneg hlam.le (sq_nonneg x))
          nlinarith [hmul]
    _ ≤ ∫ x : ℝ, Real.exp (-(lam * R ^ 2) * x ^ 2) :=
        setIntegral_le_integral
          (integrable_exp_neg_mul_sq hb)
          (ae_of_all _ fun x => (Real.exp_pos _).le)
    _ = Real.sqrt (Real.pi / (lam * R ^ 2)) :=
        integral_gaussian _

/-! ## Exponential moments -/

theorem exp_mul_quarticDensity_le {lam : ℝ} (hlam : 0 < lam)
    (t x : ℝ) :
    Real.exp (t * x) * quarticDensity lam x
      ≤ Real.exp (t ^ 2 / 4 + 1 / (2 * lam))
        * quarticDensity (lam / 2) x := by
  unfold quarticDensity
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 := sq_le_quartic_add (μ := lam / 2) (by linarith) x
  have hscale : (1 : ℝ) / (4 * (lam / 2)) = 1 / (2 * lam) := by
    field_simp
    ring
  rw [hscale] at h1
  have h2 : (0 : ℝ) ≤ x ^ 2 - t * x + t ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - t / 2)]
  linarith

theorem integrable_exp_mul_quarticDensity {lam : ℝ}
    (hlam : 0 < lam) (t : ℝ) :
    Integrable (fun x : ℝ =>
      Real.exp (t * x) * quarticDensity lam x) := by
  have hg := (integrable_quarticDensity
    (show (0 : ℝ) < lam / 2 by linarith)).const_mul
    (Real.exp (t ^ 2 / 4 + 1 / (2 * lam)))
  refine hg.mono' ?_ (ae_of_all _ fun x => ?_)
  · exact ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).mul
      (continuous_quarticDensity lam)).aestronglyMeasurable
  · have hle := exp_mul_quarticDensity_le hlam t x
    simp only [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.exp_pos _).le,
      abs_of_nonneg (quarticDensity_nonneg lam x)]
    exact hle

theorem integral_exp_mul_quarticDensity_le {lam : ℝ}
    (hlam : 0 < lam) (t : ℝ) :
    ∫ x : ℝ, Real.exp (t * x) * quarticDensity lam x
      ≤ Real.exp (t ^ 2 / 4 + 1 / (2 * lam))
        * quarticPartition (lam / 2) := by
  calc ∫ x : ℝ, Real.exp (t * x) * quarticDensity lam x
      ≤ ∫ x : ℝ, Real.exp (t ^ 2 / 4 + 1 / (2 * lam))
          * quarticDensity (lam / 2) x :=
        integral_mono_ae
          (integrable_exp_mul_quarticDensity hlam t)
          ((integrable_quarticDensity
            (show (0 : ℝ) < lam / 2 by linarith)).const_mul _)
          (ae_of_all _ fun x =>
            exp_mul_quarticDensity_le hlam t x)
    _ = Real.exp (t ^ 2 / 4 + 1 / (2 * lam))
          * quarticPartition (lam / 2) := by
        rw [integral_const_mul]
        rfl

/-! ## The normalized measure -/

theorem measurable_quarticMeasure_density (lam : ℝ) :
    Measurable (fun x : ℝ => ENNReal.ofReal
      ((quarticPartition lam)⁻¹ * quarticDensity lam x)) :=
  (measurable_const.mul
    (measurable_quarticDensity lam)).ennreal_ofReal

theorem quarticMeasure_density_lt_top_ae (lam : ℝ) :
    ∀ᵐ x : ℝ ∂volume, ENNReal.ofReal
      ((quarticPartition lam)⁻¹ * quarticDensity lam x) < ⊤ :=
  ae_of_all _ fun _ => ENNReal.ofReal_lt_top

theorem quarticMeasure_univ {lam : ℝ} (hlam : 0 < lam) :
    quarticMeasure lam univ = 1 := by
  unfold quarticMeasure
  rw [withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_quarticDensity hlam).const_mul _)
      (ae_of_all _ fun x => mul_nonneg
        (inv_nonneg.mpr (quarticPartition_pos hlam).le)
        (quarticDensity_nonneg lam x)),
    integral_const_mul]
  have hZ : quarticPartition lam ≠ 0 :=
    quarticPartition_ne_zero hlam
  change ENNReal.ofReal
    ((quarticPartition lam)⁻¹ * quarticPartition lam) = 1
  rw [inv_mul_cancel₀ hZ, ENNReal.ofReal_one]

theorem isProbabilityMeasure_quarticMeasure {lam : ℝ}
    (hlam : 0 < lam) :
    IsProbabilityMeasure (quarticMeasure lam) :=
  ⟨quarticMeasure_univ hlam⟩

theorem integrable_pow_quarticMeasure {lam : ℝ} (hlam : 0 < lam)
    (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (quarticMeasure lam) := by
  unfold quarticMeasure
  rw [integrable_withDensity_iff_integrable_smul'
    (measurable_quarticMeasure_density lam)
    (quarticMeasure_density_lt_top_ae lam)]
  have hnn : ∀ x : ℝ, (0 : ℝ)
      ≤ (quarticPartition lam)⁻¹ * quarticDensity lam x :=
    fun x => mul_nonneg
      (inv_nonneg.mpr (quarticPartition_pos hlam).le)
      (quarticDensity_nonneg lam x)
  have hcong : (fun x : ℝ =>
        (ENNReal.ofReal ((quarticPartition lam)⁻¹
          * quarticDensity lam x)).toReal • x ^ n)
      = fun x : ℝ => (quarticPartition lam)⁻¹
          * (x ^ n * quarticDensity lam x) := by
    funext x
    show (ENNReal.ofReal ((quarticPartition lam)⁻¹
        * quarticDensity lam x)).toReal • x ^ n
      = (quarticPartition lam)⁻¹
        * (x ^ n * quarticDensity lam x)
    rw [ENNReal.toReal_ofReal (hnn x), smul_eq_mul]
    ring
  rw [hcong]
  exact (integrable_pow_mul_quarticDensity hlam n).const_mul _

theorem integral_pow_quarticMeasure {lam : ℝ} (hlam : 0 < lam)
    (n : ℕ) :
    ∫ x : ℝ, x ^ n ∂(quarticMeasure lam)
      = (quarticPartition lam)⁻¹ * quarticDensityMoment lam n := by
  unfold quarticMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_quarticMeasure_density lam)
    (quarticMeasure_density_lt_top_ae lam)]
  have hnn : ∀ x : ℝ, (0 : ℝ)
      ≤ (quarticPartition lam)⁻¹ * quarticDensity lam x :=
    fun x => mul_nonneg
      (inv_nonneg.mpr (quarticPartition_pos hlam).le)
      (quarticDensity_nonneg lam x)
  calc (∫ x : ℝ, (ENNReal.ofReal ((quarticPartition lam)⁻¹
          * quarticDensity lam x)).toReal • x ^ n)
      = ∫ x : ℝ, (quarticPartition lam)⁻¹
          * (x ^ n * quarticDensity lam x) := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          dsimp only
          rw [ENNReal.toReal_ofReal (hnn x), smul_eq_mul]
          ring
    _ = (quarticPartition lam)⁻¹ * quarticDensityMoment lam n := by
        rw [integral_const_mul]
        rfl

theorem integral_id_quarticMeasure {lam : ℝ} (hlam : 0 < lam) :
    ∫ x : ℝ, x ∂(quarticMeasure lam) = 0 := by
  have h := integral_pow_quarticMeasure hlam 1
  simp [quarticDensityMoment_one] at h
  simpa using h

theorem integral_sq_quarticMeasure_pos {lam : ℝ}
    (hlam : 0 < lam) :
    0 < ∫ x : ℝ, x ^ 2 ∂(quarticMeasure lam) := by
  rw [integral_pow_quarticMeasure hlam 2]
  apply mul_pos (inv_pos.mpr (quarticPartition_pos hlam))
  have h := quarticDensityMoment_even_pos hlam 1
  norm_num at h
  exact h

theorem integral_pow_four_quarticMeasure_ge_sq {lam : ℝ}
    (hlam : 0 < lam) :
    (∫ x : ℝ, x ^ 2 ∂(quarticMeasure lam)) ^ 2
      ≤ ∫ x : ℝ, x ^ 4 ∂(quarticMeasure lam) := by
  rw [integral_pow_quarticMeasure hlam 2,
    integral_pow_quarticMeasure hlam 4]
  have hcs := quarticDensityMoment_two_sq_le hlam
  have hZ := quarticPartition_pos hlam
  have hmul := mul_le_mul_of_nonneg_left hcs
    (show (0 : ℝ) ≤ (quarticPartition lam ^ 2)⁻¹ from
      inv_nonneg.mpr (sq_nonneg _))
  convert hmul using 1 <;> field_simp

/-- Normalized density against the Gaussian density,
pointwise. -/
theorem normalized_quarticDensity_le_gaussian {lam : ℝ}
    (hlam : 0 < lam) (x : ℝ) :
    (quarticPartition lam)⁻¹ * quarticDensity lam x
      ≤ (quarticPartition lam)⁻¹ * Real.exp (1 / (4 * lam))
        * Real.exp (-x ^ 2) := by
  calc (quarticPartition lam)⁻¹ * quarticDensity lam x
      ≤ (quarticPartition lam)⁻¹
          * (Real.exp (1 / (4 * lam)) * Real.exp (-x ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (quarticDensity_le_gaussian hlam x)
          (inv_nonneg.mpr (quarticPartition_pos hlam).le)
    _ = (quarticPartition lam)⁻¹ * Real.exp (1 / (4 * lam))
          * Real.exp (-x ^ 2) := by ring

end ThetLogos

