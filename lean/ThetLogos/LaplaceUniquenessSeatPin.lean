import ThetLogos.HamiltonianCompletionSeatPin
import ThetLogos.BernsteinWeakLimitExtractionSeatPin
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Ledger 357 — Laplace uniqueness
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledgers 351--356 named Laplace uniqueness as frontier:
ledger 351 built the arbitrary finite positive
spectral-measure seat and its necessary conditions,
ledger 353 represented every completely monotone numerator
by such a measure with uniqueness explicitly not claimed,
and ledger 356 completed the Hamiltonian. This brick
closes the uniqueness frontier at the spectral seat,
fence on its face.

The theorem: two finite positive measures supported a.e.
on nonnegative masses with the same Laplace numerator
`∫ exp(-mr) dμ` -- at the natural numbers alone, hence
on `(0, ∞)`, hence everywhere -- are the same measure.
The road is Hausdorff moments: the values at natural
`r` are the moments of the pushforward under
`m ↦ exp(-m)`, polynomials are dense on `[0,1]`
(Weierstrass), bounded continuous test functions
therefore have equal integrals against both pushforwards,
the pushforwards are equal, and `-log` inverts `exp(-·)`
exactly, so the measures are equal. Consequences banked
outright: the Bernstein representing measure of ledger
353 is unique (existence plus uniqueness, `∃!`); the
Källén--Lehmann profile determines both its constant and
its spectral measure; atomic (countable Dirac) spectral
measures are determined by their exponential series;
total mass and the atom at zero mass are read off the
Laplace numerator at the two ends (`r → 0⁺` and
`r → ∞`); a single Dirac mass is determined by its
Laplace numerator.

Kills at full volume: equality of Laplace numerators at
`r = 0` alone does not determine the measure (total mass
only), and equality at any single positive separation
does not determine the measure either -- a heavier atom
at positive mass matches a unit atom at zero mass at
exactly one separation. Uniqueness is a statement about
the whole numerator, not one value of it.

FENCE ON ITS FACE: finite positive measures supported
a.e. on nonnegative masses only -- the spectral seat of
ledgers 351--353. No signed-measure uniqueness, no
general-position profile reflection positivity (killed
at ledger 348), no interacting field, no OS bundle
inhabited, no represented-theory mass gap, NOT continuum
QFT/Yang--Mills/Clay. Euclidean covariance (E1, the
single-mode rotation witness of ledger 338) stands.
FRONTIER: Gaussian converse at the marginal seat,
interacting Hamiltonian.
-/
open MeasureTheory Filter Topology
open scoped Polynomial

namespace ThetLogos

/-! ## Moments: Laplace values at the naturals -/

theorem klMeasureLaplace_natCast {μ : Measure ℝ}
    (n : ℕ) :
    klMeasureLaplace μ (n : ℝ)
      = ∫ m, (Real.exp (-m)) ^ n ∂μ := by
  unfold klMeasureLaplace
  apply integral_congr_ae
  filter_upwards with m
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem integrable_exp_neg_pow_of_ae_nonneg
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ m ∂μ, 0 ≤ m) (n : ℕ) :
    Integrable (fun m => (Real.exp (-m)) ^ n) μ := by
  have h := integrable_exp_neg_mul_of_ae_nonneg hμ
    (Nat.cast_nonneg n)
  refine h.congr ?_
  filter_upwards with m
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem integrable_polynomial_expNeg
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ m ∂μ, 0 ≤ m) (p : ℝ[X]) :
    Integrable (fun m => p.eval (Real.exp (-m))) μ := by
  have hfun : (fun m => p.eval (Real.exp (-m)))
      = fun m => ∑ k ∈ Finset.range (p.natDegree + 1),
          p.coeff k * (Real.exp (-m)) ^ k := by
    funext m
    rw [Polynomial.eval_eq_sum_range]
  rw [hfun]
  apply integrable_finsetSum
  intro k _
  exact (integrable_exp_neg_pow_of_ae_nonneg hμ k).const_mul
    (p.coeff k)

theorem integral_polynomial_expNeg
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ m ∂μ, 0 ≤ m) (p : ℝ[X]) :
    (∫ m, p.eval (Real.exp (-m)) ∂μ)
      = ∑ k ∈ Finset.range (p.natDegree + 1),
          p.coeff k * klMeasureLaplace μ (k : ℝ) := by
  have hfun : (fun m => p.eval (Real.exp (-m)))
      = fun m => ∑ k ∈ Finset.range (p.natDegree + 1),
          p.coeff k * (Real.exp (-m)) ^ k := by
    funext m
    rw [Polynomial.eval_eq_sum_range]
  rw [hfun, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul, ← klMeasureLaplace_natCast]
  · intro k _
    exact (integrable_exp_neg_pow_of_ae_nonneg hμ k).const_mul
      (p.coeff k)

/-! ## Bounded continuous tests from moments -/

theorem integrable_boundedContinuous_expNeg
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (f : BoundedContinuousFunction ℝ ℝ) :
    Integrable (fun m => f (Real.exp (-m))) μ := by
  refine Integrable.of_bound ?_ ‖f‖ ?_
  · exact (f.continuous.comp (by fun_prop)).aestronglyMeasurable
  · filter_upwards with m
    exact BoundedContinuousFunction.norm_coe_le_norm f _

theorem abs_integral_sub_polynomial_expNeg_le
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ m ∂μ, 0 ≤ m) (f : BoundedContinuousFunction ℝ ℝ) (p : ℝ[X])
    {ε : ℝ} (_hε : 0 ≤ ε)
    (happrox : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |p.eval y - f y| ≤ ε) :
    |(∫ m, f (Real.exp (-m)) ∂μ)
      - ∫ m, p.eval (Real.exp (-m)) ∂μ|
      ≤ ε * (μ Set.univ).toReal := by
  have hsub : (∫ m, f (Real.exp (-m)) ∂μ)
        - ∫ m, p.eval (Real.exp (-m)) ∂μ
      = ∫ m, (f (Real.exp (-m))
          - p.eval (Real.exp (-m))) ∂μ := by
    rw [integral_sub (integrable_boundedContinuous_expNeg f)
      (integrable_polynomial_expNeg hμ p)]
  rw [hsub, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (μ := μ) (C := ε) ?_).trans_eq ?_
  · filter_upwards [hμ] with m hm
    rw [Real.norm_eq_abs, ← abs_neg]
    have hy : Real.exp (-m) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact (Real.exp_pos _).le
      · rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith)
    have h := happrox (Real.exp (-m)) hy
    have heq : -(f (Real.exp (-m))
          - p.eval (Real.exp (-m)))
        = p.eval (Real.exp (-m)) - f (Real.exp (-m)) := by
      ring
    rw [heq]
    exact h
  · rw [MeasureTheory.measureReal_def]

theorem integral_boundedContinuous_expNeg_eq_of_laplace_nat_eq
    {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (hμ : ∀ᵐ m ∂μ, 0 ≤ m) (hν : ∀ᵐ m ∂ν, 0 ≤ m)
    (hlap : ∀ n : ℕ,
      klMeasureLaplace μ (n : ℝ)
        = klMeasureLaplace ν (n : ℝ))
    (f : BoundedContinuousFunction ℝ ℝ) :
    (∫ m, f (Real.exp (-m)) ∂μ)
      = ∫ m, f (Real.exp (-m)) ∂ν := by
  apply le_antisymm <;> apply le_of_forall_pos_le_add
  · intro ε hε
    set T : ℝ := (μ Set.univ).toReal
      + (ν Set.univ).toReal + 1 with hT
    have hTpos : 0 < T := by
      rw [hT]
      have h1 : 0 ≤ (μ Set.univ).toReal :=
        ENNReal.toReal_nonneg
      have h2 : 0 ≤ (ν Set.univ).toReal :=
        ENNReal.toReal_nonneg
      linarith
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn
      0 1 f f.continuous.continuousOn (ε / T)
      (div_pos hε hTpos)
    have hple : ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |p.eval y - f y| ≤ ε / T :=
      fun y hy => (hp y hy).le
    have hμle := abs_integral_sub_polynomial_expNeg_le
      hμ f p (div_pos hε hTpos).le hple
    have hνle := abs_integral_sub_polynomial_expNeg_le
      hν f p (div_pos hε hTpos).le hple
    have hpoly : (∫ m, p.eval (Real.exp (-m)) ∂μ)
        = ∫ m, p.eval (Real.exp (-m)) ∂ν := by
      rw [integral_polynomial_expNeg hμ,
        integral_polynomial_expNeg hν]
      apply Finset.sum_congr rfl
      intro k _
      rw [hlap k]
    have hbound : ε / T * (μ Set.univ).toReal
        + ε / T * (ν Set.univ).toReal ≤ ε := by
      have hsum : ε / T * ((μ Set.univ).toReal
            + (ν Set.univ).toReal)
          ≤ ε / T * T := by
        apply mul_le_mul_of_nonneg_left _ (div_pos hε hTpos).le
        rw [hT]
        linarith
      rw [div_mul_cancel₀ ε hTpos.ne'] at hsum
      have heq : ε / T * (μ Set.univ).toReal
            + ε / T * (ν Set.univ).toReal
          = ε / T * ((μ Set.univ).toReal
            + (ν Set.univ).toReal) := by ring
      rw [heq]
      exact hsum
    have h1 := neg_abs_le ((∫ m, f (Real.exp (-m)) ∂μ)
      - ∫ m, p.eval (Real.exp (-m)) ∂μ)
    have h2 := le_abs_self ((∫ m, f (Real.exp (-m)) ∂ν)
      - ∫ m, p.eval (Real.exp (-m)) ∂ν)
    linarith [abs_le.mp hμle |>.2, abs_le.mp hνle |>.1]
  · intro ε hε
    set T : ℝ := (μ Set.univ).toReal
      + (ν Set.univ).toReal + 1 with hT
    have hTpos : 0 < T := by
      rw [hT]
      have h1 : 0 ≤ (μ Set.univ).toReal :=
        ENNReal.toReal_nonneg
      have h2 : 0 ≤ (ν Set.univ).toReal :=
        ENNReal.toReal_nonneg
      linarith
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn
      0 1 f f.continuous.continuousOn (ε / T)
      (div_pos hε hTpos)
    have hple : ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |p.eval y - f y| ≤ ε / T :=
      fun y hy => (hp y hy).le
    have hμle := abs_integral_sub_polynomial_expNeg_le
      hμ f p (div_pos hε hTpos).le hple
    have hνle := abs_integral_sub_polynomial_expNeg_le
      hν f p (div_pos hε hTpos).le hple
    have hpoly : (∫ m, p.eval (Real.exp (-m)) ∂μ)
        = ∫ m, p.eval (Real.exp (-m)) ∂ν := by
      rw [integral_polynomial_expNeg hμ,
        integral_polynomial_expNeg hν]
      apply Finset.sum_congr rfl
      intro k _
      rw [hlap k]
    have hbound : ε / T * (μ Set.univ).toReal
        + ε / T * (ν Set.univ).toReal ≤ ε := by
      have hsum : ε / T * ((μ Set.univ).toReal
            + (ν Set.univ).toReal)
          ≤ ε / T * T := by
        apply mul_le_mul_of_nonneg_left _ (div_pos hε hTpos).le
        rw [hT]
        linarith
      rw [div_mul_cancel₀ ε hTpos.ne'] at hsum
      have heq : ε / T * (μ Set.univ).toReal
            + ε / T * (ν Set.univ).toReal
          = ε / T * ((μ Set.univ).toReal
            + (ν Set.univ).toReal) := by ring
      rw [heq]
      exact hsum
    linarith [abs_le.mp hμle |>.1, abs_le.mp hνle |>.2]

/-! ## Uniqueness of the spectral measure -/

theorem map_expNeg_eq_of_laplace_nat_eq
    {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (hμ : ∀ᵐ m ∂μ, 0 ≤ m) (hν : ∀ᵐ m ∂ν, 0 ≤ m)
    (hlap : ∀ n : ℕ,
      klMeasureLaplace μ (n : ℝ)
        = klMeasureLaplace ν (n : ℝ)) :
    Measure.map (fun m => Real.exp (-m)) μ
      = Measure.map (fun m => Real.exp (-m)) ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (by fun_prop : Measurable
        (fun m : ℝ => Real.exp (-m))).aemeasurable
      f.continuous.aestronglyMeasurable,
    integral_map (by fun_prop : Measurable
        (fun m : ℝ => Real.exp (-m))).aemeasurable
      f.continuous.aestronglyMeasurable]
  exact integral_boundedContinuous_expNeg_eq_of_laplace_nat_eq
    hμ hν hlap f

theorem map_neg_log_map_expNeg (μ : Measure ℝ) :
    Measure.map (fun y => -Real.log y)
        (Measure.map (fun m => Real.exp (-m)) μ)
      = μ := by
  rw [Measure.map_map
    (show Measurable (fun y : ℝ => -Real.log y) from
      measurable_neg.comp Real.measurable_log)
    (by fun_prop : Measurable
      (fun m : ℝ => Real.exp (-m)))]
  have hcomp : (fun y => -Real.log y)
        ∘ (fun m => Real.exp (-m)) = id := by
    funext m
    simp [Real.log_exp]
  rw [hcomp, Measure.map_id]

/-- **Laplace uniqueness, moment seat.** Finite positive
measures supported a.e. on nonnegative masses with equal
Laplace numerators at the natural numbers are equal. -/
theorem eq_of_laplace_nat_eq
    {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (hμ : ∀ᵐ m ∂μ, 0 ≤ m) (hν : ∀ᵐ m ∂ν, 0 ≤ m)
    (hlap : ∀ n : ℕ,
      klMeasureLaplace μ (n : ℝ)
        = klMeasureLaplace ν (n : ℝ)) :
    μ = ν := by
  have hmap := map_expNeg_eq_of_laplace_nat_eq hμ hν hlap
  calc μ = Measure.map (fun y => -Real.log y)
        (Measure.map (fun m => Real.exp (-m)) μ) :=
      (map_neg_log_map_expNeg μ).symm
    _ = Measure.map (fun y => -Real.log y)
        (Measure.map (fun m => Real.exp (-m)) ν) := by
      rw [hmap]
    _ = ν := map_neg_log_map_expNeg ν

theorem total_toReal_eq_of_laplace_eq_pos
    {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (hμ : ∀ᵐ m ∂μ, 0 ≤ m) (hν : ∀ᵐ m ∂ν, 0 ≤ m)
    (hlap : ∀ r : ℝ, 0 < r →
      klMeasureLaplace μ r = klMeasureLaplace ν r) :
    (μ Set.univ).toReal = (ν Set.univ).toReal := by
  have htendμ := tendsto_klMeasureLaplace_nhdsGT_zero hμ
  have htendν : Tendsto (klMeasureLaplace ν) (𝓝[>] 0)
      (nhds (μ Set.univ).toReal) := by
    refine htendμ.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hlap r hr
  exact tendsto_nhds_unique
    (tendsto_klMeasureLaplace_nhdsGT_zero hν) htendν |>.symm

theorem laplace_nat_eq_of_laplace_eq_pos
    {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (hμ : ∀ᵐ m ∂μ, 0 ≤ m) (hν : ∀ᵐ m ∂ν, 0 ≤ m)
    (hlap : ∀ r : ℝ, 0 < r →
      klMeasureLaplace μ r = klMeasureLaplace ν r)
    (n : ℕ) :
    klMeasureLaplace μ (n : ℝ)
      = klMeasureLaplace ν (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp only [Nat.cast_zero]
    rw [klMeasureLaplace_zero, klMeasureLaplace_zero]
    exact total_toReal_eq_of_laplace_eq_pos hμ hν hlap
  · exact hlap (n : ℝ) (Nat.cast_pos.mpr hn)

/-- **Laplace uniqueness.** Finite positive measures
supported a.e. on nonnegative masses with equal Laplace
numerators on `(0, ∞)` are equal. -/
theorem eq_of_laplace_eq_pos
    {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (hμ : ∀ᵐ m ∂μ, 0 ≤ m) (hν : ∀ᵐ m ∂ν, 0 ≤ m)
    (hlap : ∀ r : ℝ, 0 < r →
      klMeasureLaplace μ r = klMeasureLaplace ν r) :
    μ = ν :=
  eq_of_laplace_nat_eq hμ hν
    (laplace_nat_eq_of_laplace_eq_pos hμ hν hlap)

theorem eq_of_laplace_eq_nonneg
    {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (hμ : ∀ᵐ m ∂μ, 0 ≤ m) (hν : ∀ᵐ m ∂ν, 0 ≤ m)
    (hlap : ∀ r : ℝ, 0 ≤ r →
      klMeasureLaplace μ r = klMeasureLaplace ν r) :
    μ = ν :=
  eq_of_laplace_eq_pos hμ hν
    fun r hr => hlap r hr.le

theorem eq_of_laplace_eq
    {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (hμ : ∀ᵐ m ∂μ, 0 ≤ m) (hν : ∀ᵐ m ∂ν, 0 ≤ m)
    (hlap : ∀ r : ℝ,
      klMeasureLaplace μ r = klMeasureLaplace ν r) :
    μ = ν :=
  eq_of_laplace_eq_pos hμ hν fun r _ => hlap r

theorem laplace_injective_on_spectral :
    Set.InjOn klMeasureLaplace
      {μ : Measure ℝ | IsFiniteMeasure μ
        ∧ ∀ᵐ m ∂μ, 0 ≤ m} := by
  intro μ hμ ν hν hlap
  exact @eq_of_laplace_eq μ ν hμ.1 hν.1 hμ.2 hν.2
    fun r => congrFun hlap r

/-! ## Bernstein representing measure is unique -/

theorem representing_measure_unique
    {g : ℝ → ℝ} {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ m ∂μ, 0 ≤ m) (hν : ∀ᵐ m ∂ν, 0 ≤ m)
    (hrepμ : ∀ r : ℝ, 0 < r → klMeasureLaplace μ r = g r)
    (hrepν : ∀ r : ℝ, 0 < r → klMeasureLaplace ν r = g r) :
    μ = ν :=
  eq_of_laplace_eq_pos hμ hν
    fun r hr => by rw [hrepμ r hr, hrepν r hr]

/-- **Bernstein representation, existence plus
uniqueness.** Every completely monotone `g` has exactly
one finite positive representing spectral measure with
total mass at most `g(0)`. -/
theorem bernstein_representation_existsUnique
    {g : ℝ → ℝ} (hg : CompletelyMonotone g) :
    ∃! μ : Measure ℝ,
      IsFiniteMeasure μ
      ∧ (∀ᵐ m ∂μ, 0 ≤ m)
      ∧ (μ Set.univ).toReal ≤ g 0
      ∧ ∀ r : ℝ, 0 < r → klMeasureLaplace μ r = g r := by
  obtain ⟨μ, hfin, hae, htotal, hrep⟩ :=
    bernstein_weakLimit_extraction hg
  refine ⟨μ, ⟨hfin, hae, htotal, hrep⟩, ?_⟩
  intro ν hν
  exact (@representing_measure_unique g μ ν hfin hν.1
    hae hν.2.1
    hrep hν.2.2.2).symm

/-! ## Profile determines constant and measure -/

theorem tendsto_klMeasureProfile_atTop
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ m ∂μ, 0 ≤ m) (c0 : ℝ) :
    Tendsto (klMeasureProfile c0 μ) atTop (nhds c0) := by
  have hdiv : Tendsto
      (fun r : ℝ => klMeasureLaplace μ r / r)
      atTop (nhds 0) := by
    apply squeeze_zero' (g := fun r : ℝ =>
      (μ Set.univ).toReal / r)
    · filter_upwards [eventually_gt_atTop 0] with r hr
      exact div_nonneg (klMeasureLaplace_nonneg r) hr.le
    · filter_upwards [eventually_gt_atTop 0] with r hr
      exact div_le_div_of_nonneg_right
        (klMeasureLaplace_le_total hμ hr.le) hr.le
    · exact tendsto_id.const_div_atTop _
  have hsum : Tendsto (fun r : ℝ =>
        c0 + klMeasureLaplace μ r / r)
      atTop (nhds (c0 + 0)) :=
    tendsto_const_nhds.add hdiv
  rw [add_zero] at hsum
  unfold klMeasureProfile
  exact hsum

theorem profile_const_eq_of_profile_eq_pos
    {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (hμ : ∀ᵐ m ∂μ, 0 ≤ m) (hν : ∀ᵐ m ∂ν, 0 ≤ m)
    {c0 d0 : ℝ}
    (hprof : ∀ r : ℝ, 0 < r →
      klMeasureProfile c0 μ r
        = klMeasureProfile d0 ν r) :
    c0 = d0 := by
  have htendν : Tendsto (klMeasureProfile d0 ν)
      atTop (nhds c0) := by
    refine (tendsto_klMeasureProfile_atTop hμ c0).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    exact hprof r hr
  exact tendsto_nhds_unique htendν
    (tendsto_klMeasureProfile_atTop hν d0)

/-- **Profile uniqueness.** Equal Källén--Lehmann
profiles on `(0, ∞)` have equal constants and equal
spectral measures. -/
theorem profile_eq_pos_iff
    {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (hμ : ∀ᵐ m ∂μ, 0 ≤ m) (hν : ∀ᵐ m ∂ν, 0 ≤ m)
    {c0 d0 : ℝ} :
    (∀ r : ℝ, 0 < r →
      klMeasureProfile c0 μ r
        = klMeasureProfile d0 ν r)
    ↔ c0 = d0 ∧ μ = ν := by
  constructor
  · intro hprof
    have hc : c0 = d0 :=
      profile_const_eq_of_profile_eq_pos hμ hν hprof
    refine ⟨hc, eq_of_laplace_eq_pos hμ hν fun r hr => ?_⟩
    have h := hprof r hr
    unfold klMeasureProfile at h
    rw [hc] at h
    have hdiv : klMeasureLaplace μ r / r
        = klMeasureLaplace ν r / r := by linarith
    have hmul := (div_eq_div_iff hr.ne' hr.ne').mp hdiv
    exact mul_right_cancel₀ hr.ne' hmul
  · rintro ⟨rfl, rfl⟩ r _
    rfl

/-! ## Atomic spectral measures are determined -/

theorem klAtomicMeasure_isFinite
    {w m : ℕ → ℝ} (_hw : ∀ n, 0 ≤ w n)
    (hsum : Summable w) :
    IsFiniteMeasure (klAtomicMeasure w m) := by
  refine ⟨?_⟩
  rw [klAtomicMeasure_univ]
  exact hsum.tsum_ofReal_lt_top

theorem klAtomicMeasure_eq_of_series_eq_pos
    {w m w' m' : ℕ → ℝ}
    (hw : ∀ n, 0 ≤ w n) (hm : ∀ n, 0 ≤ m n)
    (hsum : Summable w)
    (hw' : ∀ n, 0 ≤ w' n) (hm' : ∀ n, 0 ≤ m' n)
    (hsum' : Summable w')
    (hseries : ∀ r : ℝ, 0 < r →
      (∑' n, w n * Real.exp (-m n * r))
        = ∑' n, w' n * Real.exp (-m' n * r)) :
    klAtomicMeasure w m = klAtomicMeasure w' m' := by
  apply @eq_of_laplace_eq_pos _ _
    (klAtomicMeasure_isFinite (m := m) hw hsum)
    (klAtomicMeasure_isFinite (m := m') hw' hsum')
    (klAtomicMeasure_ae_nonneg hm)
    (klAtomicMeasure_ae_nonneg hm')
  intro r hr
  rw [klAtomicMeasure_laplace hw,
    klAtomicMeasure_laplace hw']
  exact hseries r hr

/-! ## Ends of the numerator: total mass and zero atom -/

theorem tendsto_klMeasureLaplace_atTop
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ m ∂μ, 0 ≤ m) :
    Tendsto (klMeasureLaplace μ) atTop
      (nhds (μ {0}).toReal) := by
  have h : Tendsto (fun r : ℝ =>
        ∫ m, Real.exp (-m * r) ∂μ) atTop
      (nhds (∫ m, Set.indicator {0} (fun _ => (1 : ℝ)) m ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (l := atTop)
    (F := fun r m => Real.exp (-m * r))
    (bound := fun _ => (1 : ℝ))
    (Eventually.of_forall fun r => by fun_prop)
    (by filter_upwards [eventually_ge_atTop 0] with r hr
        filter_upwards [hμ] with m hm
        rw [Real.norm_eq_abs,
          abs_of_nonneg (Real.exp_nonneg _)]
        rw [← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        have := mul_nonneg hm hr
        linarith)
    (integrable_const 1)
    (by filter_upwards [hμ] with m hm
        by_cases hm0 : m = 0
        · subst hm0
          simp [Set.indicator_of_mem]
        · have hmpos : 0 < m := lt_of_le_of_ne hm
            (Ne.symm hm0)
          have hlim : Tendsto
              (fun r : ℝ => Real.exp (-m * r))
              atTop (nhds 0) := by
            have h1 : Tendsto (fun r : ℝ => m * r)
                atTop atTop :=
              (tendsto_const_mul_atTop_of_pos hmpos).mpr
                tendsto_id
            have h2 : Tendsto (fun r : ℝ => -(m * r))
                atTop atBot :=
              tendsto_neg_atTop_atBot.comp h1
            have h3 := Real.tendsto_exp_atBot.comp h2
            refine h3.congr (fun r => ?_)
            simp only [Function.comp_apply]
            rw [neg_mul]
          have hmem : m ∉ ({0} : Set ℝ) := by
            simp [hm0]
          simpa [Set.indicator_of_notMem hmem] using hlim)
  rwa [integral_indicator_const 1 (measurableSet_singleton 0),
    smul_eq_mul, mul_one] at h

theorem atom_zero_toReal_eq_of_laplace_eq_pos
    {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (hμ : ∀ᵐ m ∂μ, 0 ≤ m) (hν : ∀ᵐ m ∂ν, 0 ≤ m)
    (hlap : ∀ r : ℝ, 0 < r →
      klMeasureLaplace μ r = klMeasureLaplace ν r) :
    (μ {0}).toReal = (ν {0}).toReal := by
  have htendν : Tendsto (klMeasureLaplace ν) atTop
      (nhds (μ {0}).toReal) := by
    refine (tendsto_klMeasureLaplace_atTop hμ).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    exact hlap r hr
  exact tendsto_nhds_unique htendν
    (tendsto_klMeasureLaplace_atTop hν)

theorem tendsto_klMeasureLaplace_atTop_zero_of_gap
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (hμ : ∀ᵐ m ∂μ, μ₀ ≤ m) :
    Tendsto (klMeasureLaplace μ) atTop (nhds 0) := by
  have hμ0 : ∀ᵐ m ∂μ, 0 ≤ m :=
    hμ.mono fun m hm => le_trans hμ₀.le hm
  have hatom : μ {0} = 0 := by
    have hset : μ {m : ℝ | ¬ μ₀ ≤ m} = 0 := ae_iff.mp hμ
    refine le_antisymm ?_ bot_le
    refine (measure_mono ?_).trans_eq hset
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst hx
    exact not_le.mpr hμ₀
  have h := tendsto_klMeasureLaplace_atTop hμ0
  rw [hatom] at h
  simpa using h

/-! ## Dirac seat -/

theorem klMeasureLaplace_dirac (a r : ℝ) :
    klMeasureLaplace (Measure.dirac a) r
      = Real.exp (-a * r) := by
  unfold klMeasureLaplace
  rw [integral_dirac]

theorem klMeasureLaplace_smul_dirac {w : ℝ} (hw : 0 ≤ w)
    (a r : ℝ) :
    klMeasureLaplace
        (ENNReal.ofReal w • Measure.dirac a) r
      = w * Real.exp (-a * r) := by
  unfold klMeasureLaplace
  rw [integral_smul_measure, integral_dirac]
  simp [ENNReal.toReal_ofReal hw, smul_eq_mul]

theorem dirac_eq_of_laplace_eq_pos
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlap : ∀ r : ℝ, 0 < r →
      klMeasureLaplace (Measure.dirac a) r
        = klMeasureLaplace (Measure.dirac b) r) :
    a = b := by
  have hmeas : Measure.dirac a = Measure.dirac b :=
    eq_of_laplace_eq_pos
      ((ae_dirac_iff measurableSet_Ici).mpr ha)
      ((ae_dirac_iff measurableSet_Ici).mpr hb) hlap
  have h := congrFun (congrArg DFunLike.coe hmeas) {a}
  by_contra hne
  simp [hne] at h

/-! ## Kills: one value does not determine the measure -/

theorem laplace_eq_zero_not_unique :
    ∃ μ ν : Measure ℝ,
      IsFiniteMeasure μ ∧ IsFiniteMeasure ν
      ∧ (∀ᵐ m ∂μ, 0 ≤ m) ∧ (∀ᵐ m ∂ν, 0 ≤ m)
      ∧ klMeasureLaplace μ 0 = klMeasureLaplace ν 0
      ∧ μ ≠ ν := by
  refine ⟨Measure.dirac 0, Measure.dirac 1,
    inferInstance, inferInstance,
    (ae_dirac_iff measurableSet_Ici).mpr le_rfl,
    (ae_dirac_iff measurableSet_Ici).mpr zero_le_one,
    ?_, ?_⟩
  · rw [klMeasureLaplace_dirac, klMeasureLaplace_dirac]
    simp
  · intro h
    have h1 := congrFun (congrArg DFunLike.coe h) {0}
    simp at h1

theorem laplace_eq_single_pos_not_unique
    {r0 : ℝ} (hr0 : 0 < r0) :
    ∃ μ ν : Measure ℝ,
      IsFiniteMeasure μ ∧ IsFiniteMeasure ν
      ∧ (∀ᵐ m ∂μ, 0 ≤ m) ∧ (∀ᵐ m ∂ν, 0 ≤ m)
      ∧ klMeasureLaplace μ r0 = klMeasureLaplace ν r0
      ∧ μ ≠ ν := by
  refine ⟨Measure.dirac 0,
    ENNReal.ofReal (Real.exp r0) • Measure.dirac 1,
    inferInstance, ?_,
    (ae_dirac_iff measurableSet_Ici).mpr le_rfl,
    Measure.ae_smul_measure
      ((ae_dirac_iff measurableSet_Ici).mpr zero_le_one) _,
    ?_, ?_⟩
  · exact ⟨by simp⟩
  · rw [klMeasureLaplace_dirac,
      klMeasureLaplace_smul_dirac (Real.exp_pos r0).le]
    simp [← Real.exp_add]
  · intro h
    have htotal := congrFun (congrArg DFunLike.coe h)
      Set.univ
    simp only [Measure.smul_apply, smul_eq_mul] at htotal
    have hreal := congrArg ENNReal.toReal htotal
    simp [ENNReal.toReal_ofReal (Real.exp_pos r0).le] at hreal
    have hexp : 1 < Real.exp r0 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr hr0
    linarith

/-! ## Assembled seat -/

/-- **Ledger 357 seat.** Laplace uniqueness outright at
the finite positive spectral seat: equality at the
naturals, on `(0, ∞)`, or everywhere determines the
measure; the Bernstein representing measure is unique;
the profile determines constant and measure; total mass
and zero atom are read off the ends. Kills: one value,
at zero or at a single positive separation, does not
determine the measure. Fence: finite positive measures
supported a.e. on nonnegative masses only; no signed
uniqueness, no interacting field, no represented-theory
mass gap. NOT continuum QFT/Yang--Mills/Clay.
FRONTIER: Gaussian converse at the marginal seat,
interacting Hamiltonian. -/
theorem laplace_uniqueness_seat
    {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (hμ : ∀ᵐ m ∂μ, 0 ≤ m) (hν : ∀ᵐ m ∂ν, 0 ≤ m) :
    ((∀ n : ℕ, klMeasureLaplace μ (n : ℝ)
        = klMeasureLaplace ν (n : ℝ)) → μ = ν)
    ∧ ((∀ r : ℝ, 0 < r →
        klMeasureLaplace μ r
          = klMeasureLaplace ν r) → μ = ν)
    ∧ (∀ g : ℝ → ℝ, CompletelyMonotone g →
        ∃! ρ : Measure ℝ,
          IsFiniteMeasure ρ
          ∧ (∀ᵐ m ∂ρ, 0 ≤ m)
          ∧ (ρ Set.univ).toReal ≤ g 0
          ∧ ∀ r : ℝ, 0 < r →
            klMeasureLaplace ρ r = g r)
    ∧ (∀ c0 d0 : ℝ,
        (∀ r : ℝ, 0 < r →
          klMeasureProfile c0 μ r
            = klMeasureProfile d0 ν r)
        ↔ c0 = d0 ∧ μ = ν)
    ∧ (∃ ρ σ : Measure ℝ,
        IsFiniteMeasure ρ ∧ IsFiniteMeasure σ
        ∧ (∀ᵐ m ∂ρ, 0 ≤ m) ∧ (∀ᵐ m ∂σ, 0 ≤ m)
        ∧ klMeasureLaplace ρ 0
            = klMeasureLaplace σ 0
        ∧ ρ ≠ σ) :=
  ⟨fun h => eq_of_laplace_nat_eq hμ hν h,
    fun h => eq_of_laplace_eq_pos hμ hν h,
    fun _ hg => bernstein_representation_existsUnique hg,
    fun _ _ => profile_eq_pos_iff hμ hν,
    laplace_eq_zero_not_unique⟩

end ThetLogos
