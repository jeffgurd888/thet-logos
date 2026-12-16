import ThetLogos.LaplaceUniquenessSeatPin
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Ledger 358 — Gaussian converse at the marginal seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledger 355 settled measure realization at the
one-test-function marginal seat by a kill: a finite
positive measure realizing the quartic-cumulant self
moments at pairing value `b` and connected four-point
value `c` forces `c = 0` and `b ≥ 0`, and named the
Gaussian converse at `b > 0`, `c = 0` as frontier. This
brick closes that frontier outright, fence on its face:

* **The Gaussian marginal realizes.** For every variance
  `v : ℝ≥0` the centred Gaussian `gaussianReal 0 v` has
  every power integrable and its moments are exactly the
  `c = 0` self moments at `b = v`: the moment recurrence
  `m_{n+2} = (n+1) v m_n` is read off the mgf
  `exp (v t² / 2)` by Leibniz at the linear factor, the
  `c = 0` self moments obey the same two-step recurrence,
  and two-step induction identifies them. Hence every
  `b ≥ 0` is realized at `c = 0`.
* **The realizing measure is unique.** A realizing
  measure has `cosh` integrable at every scale (even
  series, summable integral norms from ledger 355), so
  `exp (t x)` is integrable at every `t`, its complex
  mgf is analytic on the whole plane, and its iterated
  derivatives at `0` are the moments. The Gaussian
  complex mgf is `exp (b z² / 2)` with the same
  derivatives at `0`; analytic identity (order at `0`
  infinite, then the identity theorem) identifies the
  complex mgfs, and complex mgfs separate measures. So
  the realizing measure *is* the centred Gaussian of
  variance `b` — existence and uniqueness in one seat.
* **Realization iff Gaussian case.** A finite positive
  measure with all moments integrable realizing the
  self moments at `(b, c)` exists iff `c = 0 ∧ 0 ≤ b`,
  and then it is unique and Gaussian. At the Schwartz
  marginal: realization exists iff `λ ∫ f⁴ = 0` and the
  smeared pairing is nonnegative. Kills at full volume
  restated by the iff: `c ≠ 0` not realizable, `b < 0`
  not realizable; positive variance is not Dirac.

FENCE ON ITS FACE: one-test-function marginal seat only
-- a finite positive measure on `ℝ` realizing the self
moments of the truncated quartic-cumulant family, now
identified as the centred Gaussian in the only
realizable case. No measure on field configurations
constructed, no OS bundle inhabited, no interacting
field as a represented theory, no represented-theory
mass gap, NOT continuum QFT/Yang--Mills/Clay. Euclidean
covariance (E1) stands. FRONTIER: interacting
Hamiltonian.
-/
open MeasureTheory Filter Topology ProbabilityTheory
open scoped SchwartzMap NNReal
namespace ThetLogos

/-! ## The Gaussian marginal and its moments -/

/-- Centred Gaussian marginal of variance `v`. -/
noncomputable abbrev gaussianMarginal (v : ℝ≥0) : Measure ℝ :=
  gaussianReal 0 v

/-- Every power is integrable under the Gaussian
marginal. -/
theorem integrable_pow_gaussianMarginal (v : ℝ≥0)
    (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n)
      (gaussianMarginal v) := by
  have hexp : (0 : ℝ) ∈ interior
      (integrableExpSet id (gaussianMarginal v)) := by
    rw [integrableExpSet_id_gaussianReal]
    simp
  exact integrable_pow_of_mem_interior_integrableExpSet
    hexp n

/-- Mgf of the Gaussian marginal, closed form. -/
theorem mgf_gaussianMarginal (v : ℝ≥0) (t : ℝ) :
    mgf id (gaussianMarginal v) t
      = Real.exp ((v : ℝ) * t ^ 2 / 2) := by
  rw [mgf_id_gaussianReal]
  simp

/-- Derivative of the Gaussian mgf: the Stein factor
`v t` times the mgf. -/
theorem deriv_mgf_gaussianMarginal (v : ℝ≥0) :
    deriv (mgf id (gaussianMarginal v))
      = fun t : ℝ => (v : ℝ) * t
          * Real.exp ((v : ℝ) * t ^ 2 / 2) := by
  have hfun : mgf id (gaussianMarginal v)
      = fun t : ℝ => Real.exp ((v : ℝ) * t ^ 2 / 2) :=
    funext (mgf_gaussianMarginal v)
  rw [hfun]
  funext t
  rw [deriv_exp (by fun_prop)]
  simp only [deriv_div_const, deriv_const_mul_field,
    deriv_id'']
  rw [show deriv (fun y : ℝ => y ^ 2) t = 2 * t from
    by simpa using (hasDerivAt_pow 2 t).deriv]
  ring

/-- Iterated derivatives of the linear factor `v t` at
zero: only the first survives. -/
theorem iteratedDeriv_linear_mul_zero (v : ℝ) (i : ℕ) :
    iteratedDeriv i (fun t : ℝ => v * t) 0
      = if i = 1 then v else 0 := by
  match i with
  | 0 => simp
  | 1 =>
      simp [iteratedDeriv_one, deriv_const_mul_field]
  | i + 2 =>
      have hderiv : deriv (fun t : ℝ => v * t)
          = fun _ : ℝ => v := by
        funext t
        simp [deriv_const_mul_field]
      rw [show i + 2 = (i + 1) + 1 from rfl,
        iteratedDeriv_succ', hderiv]
      simp [iteratedDeriv_succ']

/-- **Gaussian moment recurrence.** The `(n+2)`-nd
moment is `(n+1) v` times the `n`-th, by Leibniz on
`deriv mgf = (v t) * mgf` at zero. -/
theorem gaussianMoment_add_two (v : ℝ≥0) (n : ℕ) :
    (∫ x : ℝ, x ^ (n + 2) ∂(gaussianMarginal v))
      = ((n : ℝ) + 1) * (v : ℝ)
          * ∫ x : ℝ, x ^ n ∂(gaussianMarginal v) := by
  have hexp : (0 : ℝ) ∈ interior
      (integrableExpSet id (gaussianMarginal v)) := by
    rw [gaussianMarginal, integrableExpSet_id_gaussianReal]
    simp
  have hderiv : ∀ k : ℕ,
      iteratedDeriv k (mgf id (gaussianMarginal v)) 0
        = ∫ x : ℝ, x ^ k ∂(gaussianMarginal v) := by
    intro k
    rw [iteratedDeriv_mgf_zero hexp k]
    simp [integral]
  rw [← hderiv (n + 2), ← hderiv n]
  have hstep : iteratedDeriv (n + 2)
        (mgf id (gaussianMarginal v)) 0
      = iteratedDeriv (n + 1)
          (deriv (mgf id (gaussianMarginal v))) 0 := by
    rw [show n + 2 = (n + 1) + 1 from rfl,
      iteratedDeriv_succ']
  rw [hstep, deriv_mgf_gaussianMarginal v]
  have hfun : (fun t : ℝ => (v : ℝ) * t
        * Real.exp ((v : ℝ) * t ^ 2 / 2))
      = (fun t : ℝ => (v : ℝ) * t)
        * (fun t : ℝ =>
            Real.exp ((v : ℝ) * t ^ 2 / 2)) := by
    funext t
    simp only [Pi.mul_apply]
  rw [hfun, iteratedDeriv_mul (by fun_prop)
    (by fun_prop)]
  rw [Finset.sum_eq_single 1]
  · simp only [iteratedDeriv_linear_mul_zero, if_true,
      Nat.add_sub_cancel]
    have hmgf : (fun t : ℝ =>
          Real.exp ((v : ℝ) * t ^ 2 / 2))
        = mgf id (gaussianMarginal v) :=
      (funext (mgf_gaussianMarginal v)).symm
    rw [hmgf]
    have hchoose : (n + 1).choose 1 = n + 1 :=
      Nat.choose_one_right _
    rw [hchoose]
    push_cast
    ring
  · intro i _ hi
    rw [iteratedDeriv_linear_mul_zero, if_neg hi]
    simp
  · intro h
    simp at h

/-- Zeroth Gaussian moment: total mass one. -/
theorem gaussianMoment_zero (v : ℝ≥0) :
    (∫ x : ℝ, x ^ 0 ∂(gaussianMarginal v)) = 1 := by
  simp

/-- First Gaussian moment: centred. -/
theorem gaussianMoment_one (v : ℝ≥0) :
    (∫ x : ℝ, x ^ 1 ∂(gaussianMarginal v)) = 0 := by
  simp

/-- Second Gaussian moment: the variance. -/
theorem gaussianMoment_two (v : ℝ≥0) :
    (∫ x : ℝ, x ^ 2 ∂(gaussianMarginal v)) = (v : ℝ) := by
  have h := gaussianMoment_add_two v 0
  rw [gaussianMoment_zero] at h
  convert h using 1
  norm_num

/-- Third Gaussian moment vanishes. -/
theorem gaussianMoment_three (v : ℝ≥0) :
    (∫ x : ℝ, x ^ 3 ∂(gaussianMarginal v)) = 0 := by
  have h := gaussianMoment_add_two v 1
  rw [show (∫ x : ℝ, x ^ 1 ∂(gaussianMarginal v))
      = 0 from gaussianMoment_one v] at h
  simpa using h

/-- Fourth Gaussian moment: `3 v²`, Wick. -/
theorem gaussianMoment_four (v : ℝ≥0) :
    (∫ x : ℝ, x ^ 4 ∂(gaussianMarginal v))
      = 3 * (v : ℝ) ^ 2 := by
  have h := gaussianMoment_add_two v 2
  rw [gaussianMoment_two] at h
  convert h using 1
  ring

/-- Sixth Gaussian moment: `15 v³`, Wick. -/
theorem gaussianMoment_six (v : ℝ≥0) :
    (∫ x : ℝ, x ^ 6 ∂(gaussianMarginal v))
      = 15 * (v : ℝ) ^ 3 := by
  have h := gaussianMoment_add_two v 4
  rw [gaussianMoment_four] at h
  convert h using 1
  ring

/-- Odd Gaussian moments vanish. -/
theorem gaussianMoment_odd (v : ℝ≥0) {n : ℕ}
    (hn : Odd n) :
    (∫ x : ℝ, x ^ n ∂(gaussianMarginal v)) = 0 := by
  obtain ⟨k, rfl⟩ := hn
  induction k with
  | zero => simpa using gaussianMoment_one v
  | succ k ih =>
      have h := gaussianMoment_add_two v (2 * k + 1)
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring,
        h, ih]
      simp

/-! ## Realization: the converse -/

/-- **Two-step recurrence at `c = 0`.** The Gaussian-case
self moments obey `m_{n+2} = (n+1) b m_n`. -/
theorem quarticSelfMoment_zero_connected_add_two
    (b : ℝ) (n : ℕ) :
    quarticSelfMoment b 0 (n + 2)
      = ((n : ℝ) + 1) * b * quarticSelfMoment b 0 n := by
  match n with
  | 0 =>
      simp [quarticSelfMoment_two, quarticSelfMoment_zero]
  | 1 =>
      simp [quarticSelfMoment_three, quarticSelfMoment_one]
  | n + 2 =>
      have h := quarticSelfMoment_add_four b 0 n
      rw [show n + 2 + 2 = n + 4 from rfl, h]
      push_cast
      ring

/-- **Gaussian converse, existence.** The centred
Gaussian of variance `v` realizes the `c = 0` self
moments at `b = v`. -/
theorem gaussianMarginal_realizes (v : ℝ≥0) :
    ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂(gaussianMarginal v)
      = quarticSelfMoment (v : ℝ) 0 n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
      rw [gaussianMoment_zero, quarticSelfMoment_zero]
  | one =>
      rw [gaussianMoment_one, quarticSelfMoment_one]
  | more n ih =>
      rw [gaussianMoment_add_two,
        quarticSelfMoment_zero_connected_add_two, ih]

/-- Every nonnegative pairing value is realized at
`c = 0`, by the centred Gaussian of that variance. -/
theorem gaussian_realizes_of_nonneg {b : ℝ} (hb : 0 ≤ b) :
    ∀ n : ℕ,
      ∫ x : ℝ, x ^ n ∂(gaussianReal 0 (Real.toNNReal b))
        = quarticSelfMoment b 0 n := by
  intro n
  have h := gaussianMarginal_realizes (Real.toNNReal b) n
  have hcoe : ((Real.toNNReal b) : ℝ) = b :=
          Real.coe_toNNReal b hb
  rw [hcoe] at h
  exact h

/-- Powers are integrable under the realizing Gaussian
at every nonnegative pairing value. -/
theorem gaussian_integrable_of_nonneg {b : ℝ}
    (hb : 0 ≤ b) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n)
      (gaussianReal 0 (Real.toNNReal b)) := by
  exact integrable_pow_gaussianMarginal (Real.toNNReal b) n

/-- Characteristic function of the Gaussian marginal. -/
theorem charFun_gaussianMarginal (v : ℝ≥0) (t : ℝ) :
    charFun (gaussianMarginal v) t
      = Complex.exp (-(v : ℝ) * t ^ 2 / 2) := by
  rw [charFun_gaussianReal]
  congr 1
  push_cast
  ring

/-- Cos integral of the Gaussian marginal, exact. -/
theorem integral_cos_gaussianMarginal (v : ℝ≥0)
    (s : ℝ) :
    ∫ x : ℝ, Real.cos (s * x) ∂(gaussianMarginal v)
      = Real.exp (-(v : ℝ) * s ^ 2 / 2) := by
  have h := integral_cos_eq_exp_of_moments
    (μ := gaussianMarginal v) (b := (v : ℝ)) (c := 0)
    (integrable_pow_gaussianMarginal v)
    (gaussianMarginal_realizes v) s
  simpa using h

/-- Cosh integral of the Gaussian marginal, exact. -/
theorem integral_cosh_gaussianMarginal (v : ℝ≥0)
    (s : ℝ) :
    ∫ x : ℝ, Real.cosh (s * x) ∂(gaussianMarginal v)
      = Real.exp ((v : ℝ) * s ^ 2 / 2) := by
  have h := integral_cosh_eq_exp_of_moments
    (μ := gaussianMarginal v) (b := (v : ℝ)) (c := 0)
    (integrable_pow_gaussianMarginal v)
    (gaussianMarginal_realizes v) s
  simpa using h

/-! ## Uniqueness of the realizing measure -/

/-- **Cosh is integrable under any realizing measure**,
at every scale: the even series has summable integral
norms (ledger 355) and nonnegative terms. -/
theorem integrable_cosh_of_moments
    {μ : Measure ℝ} [IsFiniteMeasure μ] {b c : ℝ}
    (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
    (hmom : ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂μ
      = quarticSelfMoment b c n) (s : ℝ) :
    Integrable (fun x : ℝ => Real.cosh (s * x)) μ := by
  have hterm : ∀ n : ℕ, Integrable
      (fun x : ℝ => (s * x) ^ (2 * n)
        / ((2 * n).factorial : ℝ)) μ := by
    intro n
    have h := (hint (2 * n)).const_mul
      (s ^ (2 * n) / ((2 * n).factorial : ℝ))
    refine h.congr ?_
    filter_upwards with x
    rw [mul_pow]
    ring
  have hnonneg : ∀ n : ℕ, ∀ x : ℝ,
      0 ≤ (s * x) ^ (2 * n) / ((2 * n).factorial : ℝ) := by
    intro n x
    apply div_nonneg _ (by positivity)
    exact Even.pow_nonneg ⟨n, by ring⟩ _
  have hsum := summable_integral_norm_even_term
    hint hmom s
  have hpoint : ∀ x : ℝ, Real.cosh (s * x)
      = ∑' n : ℕ, (s * x) ^ (2 * n)
          / ((2 * n).factorial : ℝ) := by
    intro x
    rw [Real.cosh_eq_tsum]
  refine ⟨by fun_prop, ?_⟩
  have hlin : ∫⁻ x : ℝ,
        ‖Real.cosh (s * x)‖ₑ ∂μ
      = ∑' n : ℕ, ENNReal.ofReal
          (∫ x : ℝ, (s * x) ^ (2 * n)
            / ((2 * n).factorial : ℝ) ∂μ) := by
    have h1 : ∀ x : ℝ, ‖Real.cosh (s * x)‖ₑ
        = ∑' n : ℕ, ENNReal.ofReal
            ((s * x) ^ (2 * n)
              / ((2 * n).factorial : ℝ)) := by
      intro x
      rw [hpoint x, Real.enorm_of_nonneg]
      · rw [ENNReal.ofReal_tsum_of_nonneg
          (fun n => hnonneg n x)]
        exact Summable.of_nonneg_of_le
          (fun n => hnonneg n x)
          (fun n => by
            have hle : (s * x) ^ (2 * n)
                  / ((2 * n).factorial : ℝ)
                ≤ |s * x| ^ (2 * n)
                  / ((2 * n).factorial : ℝ) := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              · rw [← abs_pow]
                exact le_abs_self _
            exact hle)
          (by
            have h := Real.summable_pow_div_factorial
              |s * x|
            exact h.comp_injective
              (fun a b hab => by omega))
      · apply tsum_nonneg
        intro n
        exact hnonneg n x
    rw [lintegral_congr_ae (Eventually.of_forall h1),
      lintegral_tsum]
    · apply tsum_congr
      intro n
      rw [← ofReal_integral_eq_lintegral_ofReal
        (hterm n)
        (Eventually.of_forall (hnonneg n))]
    · intro n
      exact (hterm n).aestronglyMeasurable.enorm.congr
        (Eventually.of_forall fun x => by
          show ‖_‖ₑ = _
          rw [Real.enorm_of_nonneg (hnonneg n x)])
  rw [HasFiniteIntegral, hlin]
  have hle : ∀ n : ℕ,
      ENNReal.ofReal
          (∫ x : ℝ, (s * x) ^ (2 * n)
            / ((2 * n).factorial : ℝ) ∂μ)
        ≤ ENNReal.ofReal
          (∫ x : ℝ, ‖(s * x) ^ (2 * n)
            / ((2 * n).factorial : ℝ)‖ ∂μ) := by
    intro n
    apply ENNReal.ofReal_le_ofReal
    apply integral_mono (hterm n) (hterm n).norm
    intro x
    show _ ≤ ‖_‖
    rw [Real.norm_eq_abs]; exact le_abs_self _
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hle) ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n => integral_nonneg
      (fun x => norm_nonneg _)) hsum]
  exact ENNReal.ofReal_lt_top

/-- **Exponential integrability of a realizing
measure** at every scale, dominated by `2 cosh`. -/
theorem integrable_exp_mul_of_moments
    {μ : Measure ℝ} [IsFiniteMeasure μ] {b c : ℝ}
    (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
    (hmom : ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂μ
      = quarticSelfMoment b c n) (t : ℝ) :
    Integrable (fun x : ℝ => Real.exp (t * x)) μ := by
  refine Integrable.mono'
    ((integrable_cosh_of_moments hint hmom t).const_mul 2)
    (by fun_prop) ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (by positivity :
      (0:ℝ) ≤ 2 * Real.cosh (t * x))]
  rw [Real.cosh_eq]
  have h1 : Real.exp (t * x)
      ≤ Real.exp (t * x) + Real.exp (-(t * x)) := by
    have := Real.exp_pos (-(t * x))
    linarith
  have h2 : (2:ℝ) * ((Real.exp (t * x)
      + Real.exp (-(t * x))) / 2)
      = Real.exp (t * x) + Real.exp (-(t * x)) := by
    ring
  rw [h2]
  exact h1

/-- A realizing measure has full exponential
integrability: `integrableExpSet` is everything. -/
theorem integrableExpSet_eq_univ_of_moments
    {μ : Measure ℝ} [IsFiniteMeasure μ] {b c : ℝ}
    (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
    (hmom : ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂μ
      = quarticSelfMoment b c n) :
    integrableExpSet id μ = Set.univ := by
  ext t
  simp only [integrableExpSet, Set.mem_setOf_eq,
    Set.mem_univ, iff_true]
  exact integrable_exp_mul_of_moments hint hmom t

/-- **Complex mgf of a realizing measure is Gaussian.**
Analytic on the whole plane, derivatives at zero are
the moments, analytic identity against the Gaussian
complex mgf `exp (b z² / 2)`. -/
theorem complexMGF_eq_exp_of_moments
    {μ : Measure ℝ} [IsFiniteMeasure μ] {b : ℝ}
    (hb : 0 ≤ b)
    (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
    (hmom : ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂μ
      = quarticSelfMoment b 0 n) :
    complexMGF id μ
      = fun z : ℂ => Complex.exp ((b : ℂ) * z ^ 2 / 2) := by
  have hμexp := integrableExpSet_eq_univ_of_moments
    hint hmom
  have hgauss : complexMGF id (gaussianMarginal (Real.toNNReal b))
      = fun z : ℂ =>
          Complex.exp ((b : ℂ) * z ^ 2 / 2) := by
    funext z
    rw [complexMGF_id_gaussianReal]
    congr 1
    simp only [Real.coe_toNNReal b hb, Complex.ofReal_zero,
      mul_zero, zero_add]
  rw [← hgauss]
  have hanμ : AnalyticOnNhd ℂ (complexMGF id μ)
      Set.univ := by
    have h := analyticOnNhd_complexMGF
      (X := id) (μ := μ)
    rw [hμexp] at h
    simpa using h
  have hgaussexp : integrableExpSet id
      (gaussianMarginal (Real.toNNReal b)) = Set.univ := by
    rw [integrableExpSet_id_gaussianReal]
  have hang : AnalyticOnNhd ℂ
      (complexMGF id (gaussianMarginal (Real.toNNReal b)))
      Set.univ := by
    have h := analyticOnNhd_complexMGF
      (X := id) (μ := gaussianMarginal (Real.toNNReal b))
    rw [hgaussexp] at h
    simpa using h
  apply AnalyticOnNhd.eq_of_eventuallyEq hanμ hang
    (z₀ := (0 : ℂ))
  have hdiff : AnalyticAt ℂ
      (complexMGF id μ
        - complexMGF id (gaussianMarginal (Real.toNNReal b))) 0 :=
    (hanμ 0 (Set.mem_univ 0)).sub
      (hang 0 (Set.mem_univ 0))
  have hderiv : ∀ n : ℕ,
      iteratedDeriv n (complexMGF id μ) 0
        = iteratedDeriv n
            (complexMGF id (gaussianMarginal (Real.toNNReal b)))
            0 := by
    intro n
    have h1 : iteratedDeriv n (complexMGF id μ) 0
        = (quarticSelfMoment b 0 n : ℂ) := by
      rw [iteratedDeriv_complexMGF (by
        rw [hμexp]; simp) n]
      simp only [id_eq, zero_mul, Complex.exp_zero,
        mul_one, ← Complex.ofReal_pow]
      rw [integral_complex_ofReal, hmom n]
    have h2 : iteratedDeriv n
          (complexMGF id (gaussianMarginal (Real.toNNReal b))) 0
        = (quarticSelfMoment b 0 n : ℂ) := by
      rw [iteratedDeriv_complexMGF (by
        rw [hgaussexp]; simp) n]
      have hg := gaussianMarginal_realizes (Real.toNNReal b) n
      have hcoe : ((Real.toNNReal b) : ℝ) = b :=
          Real.coe_toNNReal b hb
      rw [hcoe] at hg
      simp only [id_eq, zero_mul, Complex.exp_zero,
        mul_one, ← Complex.ofReal_pow]
      rw [integral_complex_ofReal, hg]
    rw [h1, h2]
  have horder : analyticOrderAt
      (complexMGF id μ
        - complexMGF id (gaussianMarginal (Real.toNNReal b))) 0
      = ⊤ := by
    apply le_antisymm le_top
    rw [← ENat.forall_natCast_le_iff_le]
    intro n _
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
      hdiff]
    intro i _
    rw [iteratedDeriv_sub
      ((hanμ 0 (Set.mem_univ 0)).contDiffAt)
      ((hang 0 (Set.mem_univ 0)).contDiffAt),
      hderiv i, sub_self]
  have hev := analyticOrderAt_eq_top.mp horder
  filter_upwards [hev] with z hz
  have : (complexMGF id μ
      - complexMGF id (gaussianMarginal (Real.toNNReal b))) z
      = 0 := hz
  simpa [Pi.sub_apply, sub_eq_zero] using this

/-- **Uniqueness: the realizing measure is the
Gaussian.** Complex mgfs separate measures. -/
theorem eq_gaussianMarginal_of_moments
    {μ : Measure ℝ} [IsFiniteMeasure μ] {b : ℝ}
    (hb : 0 ≤ b)
    (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
    (hmom : ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂μ
      = quarticSelfMoment b 0 n) :
    μ = gaussianMarginal (Real.toNNReal b) := by
  have h := Measure.ext_of_complexMGF_eq
    (μ := μ) (μ' := gaussianMarginal (Real.toNNReal b))
    (X := id) (Y := id) aemeasurable_id aemeasurable_id
    (by
      rw [complexMGF_eq_exp_of_moments hb hint hmom]
      funext z
      rw [complexMGF_id_gaussianReal]
      congr 1
      simp only [Real.coe_toNNReal b hb,
        Complex.ofReal_zero, mul_zero, zero_add])
  simpa using h

/-- **Exists-unique realizing measure** at every
nonnegative pairing value, `c = 0`: the centred
Gaussian, and no other. -/
theorem existsUnique_realizing_of_nonneg {b : ℝ}
    (hb : 0 ≤ b) :
    ∃! μ : Measure ℝ,
      IsFiniteMeasure μ
      ∧ (∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
      ∧ ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂μ
          = quarticSelfMoment b 0 n := by
  refine ⟨gaussianMarginal (Real.toNNReal b),
    ⟨inferInstance,
      integrable_pow_gaussianMarginal _,
      by
        intro n
        have h := gaussianMarginal_realizes (Real.toNNReal b) n
        have hcoe : ((Real.toNNReal b) : ℝ) = b :=
          Real.coe_toNNReal b hb
        rw [hcoe] at h
        exact h⟩, ?_⟩
  intro μ hμ
  obtain ⟨hfin, hint, hmom⟩ := hμ
  exact eq_gaussianMarginal_of_moments hb hint hmom

/-- **Realization iff Gaussian case.** A realizing
measure exists iff `c = 0 ∧ 0 ≤ b` (ledger 355 kill
plus Gaussian converse). -/
theorem realization_exists_iff (b c : ℝ) :
    (∃ μ : Measure ℝ, IsFiniteMeasure μ
      ∧ (∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
      ∧ ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂μ
          = quarticSelfMoment b c n)
      ↔ c = 0 ∧ 0 ≤ b := by
  constructor
  · rintro ⟨μ, hfin, hint, hmom⟩
    exact measure_realization_necessary hint hmom
  · rintro ⟨rfl, hb⟩
    exact ⟨gaussianMarginal (Real.toNNReal b), inferInstance,
      integrable_pow_gaussianMarginal _,
      by
        intro n
        have h := gaussianMarginal_realizes (Real.toNNReal b) n
        have hcoe : ((Real.toNNReal b) : ℝ) = b :=
          Real.coe_toNNReal b hb
        rw [hcoe] at h
        exact h⟩

/-- **Schwartz marginal realization iff.** At one test
function, a realizing marginal measure exists iff
`λ ∫ f⁴ = 0` and the smeared pairing is nonnegative;
then it is the centred Gaussian of that variance. -/
theorem schwartz_marginal_realization_exists_iff
    (w : ℕ → ℝ) (k : ℕ → Fin 3 → ℝ) (lam : ℝ)
    (f : SchwartzTest4) :
    (∃ μ : Measure ℝ, IsFiniteMeasure μ
      ∧ (∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
      ∧ ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂μ
          = schwartzInteracting w k lam
              (List.replicate n f))
      ↔ lam * (∫ x, (f x) ^ 4) = 0
        ∧ 0 ≤ schwartzSmeared w k f f := by
  have hiff := realization_exists_iff
    (schwartzSmeared w k f f)
    (lam * contactCumulant f f f f)
  rw [contact_self_eq_pow] at hiff
  refine Iff.trans ?_ hiff
  constructor
  · rintro ⟨μ, hfin, hint, hmom⟩
    refine ⟨μ, hfin, hint, fun n => ?_⟩
    rw [hmom n, schwartzInteracting_replicate,
      contact_self_eq_pow]
  · rintro ⟨μ, hfin, hint, hmom⟩
    refine ⟨μ, hfin, hint, fun n => ?_⟩
    rw [hmom n, ← contact_self_eq_pow,
      ← schwartzInteracting_replicate]

/-- Zero variance is Dirac at zero, recovering the
ledger-355 zero seat inside the Gaussian family. -/
theorem gaussianMarginal_zero :
    gaussianMarginal 0 = Measure.dirac 0 := by
  simp

/-- **Kill: positive variance is not Dirac.** The
second moment prices it. -/
theorem gaussianMarginal_ne_dirac_of_pos {v : ℝ≥0}
    (hv : 0 < v) :
    gaussianMarginal v ≠ Measure.dirac 0 := by
  intro h
  have h2 := gaussianMoment_two v
  rw [h] at h2
  simp at h2
  have : (0:ℝ) < (v : ℝ) := by exact_mod_cast hv
  linarith

/-- **Ledger 358 seat.** Gaussian converse outright at
the marginal seat: every `b ≥ 0` realized at `c = 0`
by the centred Gaussian, uniquely; realization exists
iff `c = 0 ∧ 0 ≤ b`; Schwartz marginal iff
`λ ∫ f⁴ = 0` with nonnegative smeared pairing. Kills:
`c ≠ 0` and `b < 0` not realizable (by the iff),
positive variance not Dirac. Fence: one-test-function
marginal seat only; no field-configuration measure, no
OS bundle, no interacting represented field, no
represented-theory mass gap. NOT continuum
QFT/Yang--Mills/Clay. FRONTIER: interacting
Hamiltonian. -/
theorem gaussian_converse_marginal_seat :
    (∀ b : ℝ, 0 ≤ b → ∃! μ : Measure ℝ,
      IsFiniteMeasure μ
      ∧ (∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
      ∧ ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂μ
          = quarticSelfMoment b 0 n)
    ∧ (∀ b c : ℝ,
        (∃ μ : Measure ℝ, IsFiniteMeasure μ
          ∧ (∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
          ∧ ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂μ
              = quarticSelfMoment b c n)
          ↔ c = 0 ∧ 0 ≤ b)
    ∧ (∀ (w : ℕ → ℝ) (k : ℕ → Fin 3 → ℝ) (lam : ℝ)
        (f : SchwartzTest4),
        (∃ μ : Measure ℝ, IsFiniteMeasure μ
          ∧ (∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
          ∧ ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂μ
              = schwartzInteracting w k lam
                  (List.replicate n f))
          ↔ lam * (∫ x, (f x) ^ 4) = 0
            ∧ 0 ≤ schwartzSmeared w k f f) := by
  refine ⟨fun b hb => existsUnique_realizing_of_nonneg hb,
    fun b c => realization_exists_iff b c,
    fun w k lam f =>
      schwartz_marginal_realization_exists_iff w k lam f⟩

end ThetLogos
