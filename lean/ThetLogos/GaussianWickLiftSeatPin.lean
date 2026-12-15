import ThetLogos.PairwiseReflectionPositivitySeatPin

/-!
# Ledger 331 — Gaussian Wick lift of the covariance seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledger 330 left a positive seat: the pairwise covariance
kernel `C(x,y) = exp(-|x₀-y₀|) · A(x,y)`, symmetric,
translation invariant, reflected finite matrix positive
semidefinite, exponentially decaying in time separation —
but only a two-point kernel. This brick lifts it to a full
Schwinger family by the Gaussian Wick rule: the `n`-point
kernel is the sum over fixed-point-free involutions
(pairings) of the product of covariances over the pairs,
written as a product of square roots over all points so
each pair contributes exactly one covariance. The kernel
is bounded, hence a tempered distribution by density.
Priced exactly:

* Vacuum normalization, one-point vanishing, two-point
  kernel exactly `C`, four-point kernel exactly the three
  Wick pairings.
* Permutation symmetry and translation covariance outright
  for every `n`.
* Gaussianity outright: for every factorized one-point
  witness, `S₄ = 3 (S₂)²` — so the lift is NOT
  NonGaussian. Kill at full volume: a Gaussian lift is
  free, not interacting.
* Two-point clustering: the separated bump pairing decays
  to `0 = S₁ · S₁` exponentially.
* Kill: the covariance kernel is not rotation invariant —
  time/space swap sends a positive value to `0` at spatial
  separation beyond the bump diameter. The seat breaks
  `O(4)` to time/space; Euclidean covariance is NOT
  assembled here.

FENCE ON ITS FACE: this is a free (Gaussian) family with a
time/space-split covariance, not moments of an interacting
field, no Euclidean covariance, reflection positivity of
the assembled family not yet proved (the covariance seat's
finite-matrix positivity is ledger 330), no mass gap, no
continuum limit, NOT continuum QFT/Yang–Mills/Clay. What
is proved is the exact Wick lift of the ledger-330 seat
and its price. FRONTIER: reflection positivity assembled
for the Wick family, rotation-covariant covariance
(free-field Bessel kernel type), uniform clustering
continuum limit, mass-gap seat non-degenerate.
-/
open MeasureTheory Filter Topology
namespace ThetLogos

/-! ## Bounds on the covariance seat -/

theorem spatialBump_le_one (ξ : Fin 3 → ℝ) :
    spatialBump ξ ≤ 1 :=
  Finset.prod_le_one₀ (fun c _ => bump1d_nonneg _)
    (fun c _ => bump1d_le_one _)

theorem integral_bump1d_le_four :
    (∫ t : ℝ, bump1d t) ≤ 4 := by
  have hint : Integrable bump1d :=
    bump1d_contDiff.continuous.integrable_of_hasCompactSupport
      (by
        apply HasCompactSupport.of_support_subset_isCompact
          (K := Set.Icc (-2 : ℝ) 2) isCompact_Icc
        intro t ht
        simp only [Function.mem_support, ne_eq] at ht
        by_contra hcon
        apply ht
        apply bump1d_eq_zero
        simp only [Set.mem_Icc, not_and_or] at hcon
        rcases hcon with h | h
        · rw [abs_of_neg (by linarith [not_le.mp h])]
          linarith [not_le.mp h]
        · rw [abs_of_pos (by linarith [not_le.mp h])]
          linarith [not_le.mp h])
  calc (∫ t : ℝ, bump1d t)
      ≤ ∫ t : ℝ, Set.indicator (Set.Icc (-2 : ℝ) 2) 1 t := by
        apply integral_mono hint
          (integrable_indicator_iff measurableSet_Icc |>.mpr
            (integrable_const 1))
        intro t
        by_cases ht : t ∈ Set.Icc (-2 : ℝ) 2
        · rw [Set.indicator_of_mem ht]
          exact bump1d_le_one t
        · rw [Set.indicator_of_notMem ht]
          have h2 : 2 ≤ |t| := by
            simp only [Set.mem_Icc, not_and_or] at ht
            rcases ht with h | h
            · rw [abs_of_neg (by linarith [not_le.mp h])]
              linarith [not_le.mp h]
            · rw [abs_of_pos (by linarith [not_le.mp h])]
              linarith [not_le.mp h]
          rw [bump1d_eq_zero h2]
    _ = 4 := by
        rw [integral_indicator measurableSet_Icc]
        simp only [Pi.one_apply, setIntegral_const,
          MeasureTheory.Measure.real, Real.volume_Icc,
          smul_eq_mul, mul_one]
        norm_num

theorem integral_spatialBump_le :
    (∫ ξ : Fin 3 → ℝ, spatialBump ξ) ≤ 64 := by
  have h : (∫ ξ : Fin 3 → ℝ, spatialBump ξ)
      = (∫ t : ℝ, bump1d t) ^ 3 := by
    unfold spatialBump
    rw [integral_fintype_prod_volume_eq_pow]
    norm_num [Fintype.card_fin]
  rw [h]
  have h0 : 0 ≤ ∫ t : ℝ, bump1d t :=
    integral_nonneg fun t => bump1d_nonneg t
  nlinarith [integral_bump1d_le_four, h0,
    sq_nonneg (∫ t : ℝ, bump1d t)]

theorem spatialAutocorr_le (x y : Fin 4 → ℝ) :
    spatialAutocorr x y ≤ 64 := by
  unfold spatialAutocorr
  calc (∫ a : Fin 3 → ℝ, spatialBump (spatialPart x - a)
        * spatialBump (spatialPart y - a))
      ≤ ∫ a : Fin 3 → ℝ, spatialBump (spatialPart x - a) := by
        apply integral_mono
          (integrable_spatialBump_mul_shift _ _)
          ?_
        · intro a
          have h1 := spatialBump_nonneg (spatialPart x - a)
          have h2 := spatialBump_le_one (spatialPart y - a)
          nlinarith [mul_le_mul_of_nonneg_left h2 h1]
        · -- integrability of the shifted bump
          have h := (spatialBump_contDiff.continuous).integrable_of_hasCompactSupport
            (μ := volume)
            (by
              apply HasCompactSupport.of_support_subset_isCompact
                (K := Set.pi Set.univ
                  fun c => Set.Icc (-2 : ℝ) 2)
                (isCompact_univ_pi fun _ => isCompact_Icc)
              intro ξ hξ
              simp only [Function.mem_support, ne_eq] at hξ
              by_contra hcon
              apply hξ
              simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc,
                true_implies, not_forall] at hcon
              obtain ⟨c, hc⟩ := hcon
              unfold spatialBump
              apply Finset.prod_eq_zero (Finset.mem_univ c)
              apply bump1d_eq_zero
              rcases not_and_or.mp hc with hh | hh
              · rw [abs_of_neg (by linarith [not_le.mp hh])]
                linarith [not_le.mp hh]
              · rw [abs_of_pos (by linarith [not_le.mp hh])]
                linarith [not_le.mp hh])
          have h2 : Integrable
              (fun a : Fin 3 → ℝ =>
                spatialBump (spatialPart x - a)) := by
            have := h.comp_sub_left (spatialPart x)
            simpa using this
          exact h2
    _ = ∫ ξ : Fin 3 → ℝ, spatialBump ξ := by
        exact integral_sub_left_eq_self (μ := volume) spatialBump _
    _ ≤ 64 := integral_spatialBump_le

theorem spatialAutocorr_nonneg (x y : Fin 4 → ℝ) :
    0 ≤ spatialAutocorr x y := by
  unfold spatialAutocorr
  exact integral_nonneg fun a =>
    mul_nonneg (spatialBump_nonneg _) (spatialBump_nonneg _)

theorem pairwiseCovKernel_le (x y : Fin 4 → ℝ) :
    pairwiseCovKernel x y ≤ 64 := by
  unfold pairwiseCovKernel
  have hexp : Real.exp (-|x 0 - y 0|) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (abs_nonneg _)
  calc Real.exp (-|x 0 - y 0|) * spatialAutocorr x y
      ≤ 1 * 64 :=
        mul_le_mul hexp (spatialAutocorr_le x y)
          (spatialAutocorr_nonneg x y) zero_le_one
    _ = 64 := one_mul 64

theorem spatialPart_continuous : Continuous spatialPart := by
  unfold spatialPart
  fun_prop

theorem spatialAutocorr_measurable :
    Measurable (Function.uncurry spatialAutocorr) := by
  apply StronglyMeasurable.measurable
  show StronglyMeasurable fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
    ∫ a : Fin 3 → ℝ, spatialBump (spatialPart p.1 - a)
      * spatialBump (spatialPart p.2 - a)
  refine MeasureTheory.StronglyMeasurable.integral_prod_right'
    (f := fun q : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × (Fin 3 → ℝ) =>
      spatialBump (spatialPart q.1.1 - q.2)
        * spatialBump (spatialPart q.1.2 - q.2)) ?_
  apply Continuous.stronglyMeasurable
  apply Continuous.mul
  · exact spatialBump_contDiff.continuous.comp
      ((spatialPart_continuous.comp (by fun_prop)).sub
        continuous_snd)
  · exact spatialBump_contDiff.continuous.comp
      ((spatialPart_continuous.comp (by fun_prop)).sub
        continuous_snd)

theorem pairwiseCovKernel_measurable :
    Measurable (Function.uncurry pairwiseCovKernel) := by
  unfold pairwiseCovKernel
  apply Measurable.mul _ spatialAutocorr_measurable
  fun_prop

/-! ## The Wick kernel -/

/-- The `i`-th point of an `n`-tuple. -/
def pointOf {n : ℕ} (z : Fin n × Fin 4 → ℝ) (i : Fin n) :
    Fin 4 → ℝ :=
  fun c => z (i, c)

/-- Gaussian Wick kernel of the covariance seat: sum over
pairings (fixed-point-free involutions) of the product of
covariances over the pairs, as a product of square roots
over all points. -/
noncomputable def gaussianWickKernel (n : ℕ)
    (z : Fin n × Fin 4 → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n),
    if (∀ i, σ i ≠ i ∧ σ (σ i) = i) then
      ∏ i, Real.sqrt (pairwiseCovKernel (pointOf z i)
        (pointOf z (σ i)))
    else 0

theorem gaussianWickKernel_nonneg (n : ℕ)
    (z : Fin n × Fin 4 → ℝ) :
    0 ≤ gaussianWickKernel n z := by
  unfold gaussianWickKernel
  apply Finset.sum_nonneg
  intro σ _
  split_ifs
  · exact Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
  · exact le_rfl

theorem gaussianWickKernel_le (n : ℕ)
    (z : Fin n × Fin 4 → ℝ) :
    gaussianWickKernel n z
      ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * 8 ^ n := by
  unfold gaussianWickKernel
  calc (∑ σ : Equiv.Perm (Fin n),
        if (∀ i, σ i ≠ i ∧ σ (σ i) = i) then
          ∏ i, Real.sqrt (pairwiseCovKernel (pointOf z i)
            (pointOf z (σ i)))
        else 0)
      ≤ ∑ _σ : Equiv.Perm (Fin n), 8 ^ n := by
        apply Finset.sum_le_sum
        intro σ _
        split_ifs
        · calc (∏ i, Real.sqrt (pairwiseCovKernel (pointOf z i)
                  (pointOf z (σ i))))
              ≤ ∏ _i : Fin n, 8 := by
                refine Finset.prod_le_prod₀
                  (fun i _ => Real.sqrt_nonneg _) ?_
                intro i _
                rw [Real.sqrt_le_iff]
                constructor
                · norm_num
                · have h := pairwiseCovKernel_le
                    (pointOf z i) (pointOf z (σ i))
                  nlinarith
            _ = 8 ^ n := by
                rw [Finset.prod_const, Finset.card_univ,
                  Fintype.card_fin]
        · positivity
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * 8 ^ n := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem gaussianWickKernel_measurable (n : ℕ) :
    Measurable (gaussianWickKernel n) := by
  unfold gaussianWickKernel
  apply Finset.measurable_sum
  intro σ _
  by_cases hσ : ∀ i, σ i ≠ i ∧ σ (σ i) = i
  · have heq : (fun a : Fin n × Fin 4 → ℝ =>
        if (∀ i, σ i ≠ i ∧ σ (σ i) = i) then
          ∏ i, Real.sqrt (pairwiseCovKernel (pointOf a i)
            (pointOf a (σ i)))
        else 0)
        = fun a => ∏ i, Real.sqrt (pairwiseCovKernel
            (pointOf a i) (pointOf a (σ i))) :=
      funext fun a => if_pos hσ
    rw [heq]
    apply Finset.measurable_prod
    intro i _
    apply Measurable.sqrt
    have hpoint : ∀ j : Fin n,
        Measurable fun a : Fin n × Fin 4 → ℝ => pointOf a j :=
      fun j => Measurable.of_eval fun c =>
        measurable_pi_apply (j, c)
    exact pairwiseCovKernel_measurable.comp
      ((hpoint i).prodMk (hpoint (σ i)))
  · have heq : (fun a : Fin n × Fin 4 → ℝ =>
        if (∀ i, σ i ≠ i ∧ σ (σ i) = i) then
          ∏ i, Real.sqrt (pairwiseCovKernel (pointOf a i)
            (pointOf a (σ i)))
        else 0)
        = fun _ => (0 : ℝ) :=
      funext fun a => if_neg hσ
    rw [heq]
    exact measurable_const

/-! ## The Wick family as tempered distributions -/

/-- The Gaussian Wick lift of the covariance seat, as a
Schwinger family: density given by the Wick kernel, which
is nonnegative and bounded, hence of temperate growth. -/
instance gaussianWickDensity_hasTemperateGrowth (n : ℕ) :
    (volume.withDensity
      (fun z => ((Real.toNNReal (gaussianWickKernel n z) :
        NNReal) : ENNReal))).HasTemperateGrowth :=
    ⟨⟨(volume : Measure (Fin n × Fin 4 → ℝ)).integrablePower, by
      rw [integrable_withDensity_iff_integrable_smul
        ((gaussianWickKernel_measurable n).real_toNNReal)]
      apply Integrable.mono'
        ((MeasureTheory.Measure.integrable_pow_neg_integrablePower
          volume).mul_const
          ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) * 8 ^ n))
      · apply AEStronglyMeasurable.mul
        · exact ((gaussianWickKernel_measurable n).real_toNNReal
            |>.coe_nnreal_real).aestronglyMeasurable
        · exact (by fun_prop : Measurable
              fun z : Fin n × Fin 4 → ℝ =>
                (1 + ‖z‖) ^
                  (-((volume :
                    Measure (Fin n × Fin 4 → ℝ)).integrablePower :
                    ℝ))).aestronglyMeasurable
      · filter_upwards with z
        simp only [NNReal.smul_def, Real.coe_toNNReal _
          (gaussianWickKernel_nonneg n z), smul_eq_mul,
          Real.norm_eq_abs]
        rw [abs_mul, abs_of_nonneg
          (gaussianWickKernel_nonneg n z),
          abs_of_nonneg (by positivity :
            (0:ℝ) ≤ (1 + ‖z‖) ^
              (-((volume : Measure (Fin n × Fin 4 → ℝ)).integrablePower : ℝ)))]
        have hbound := gaussianWickKernel_le n z
        have hpow : (0:ℝ) ≤ (1 + ‖z‖) ^
            (-((volume : Measure (Fin n × Fin 4 → ℝ)).integrablePower : ℝ)) := by positivity
        calc gaussianWickKernel n z
              * (1 + ‖z‖) ^ (-((volume : Measure (Fin n × Fin 4 → ℝ)).integrablePower : ℝ))
            ≤ ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)
                * 8 ^ n)
              * (1 + ‖z‖) ^ (-((volume : Measure (Fin n × Fin 4 → ℝ)).integrablePower : ℝ)) :=
              mul_le_mul_of_nonneg_right hbound hpow
          _ = (1 + ‖z‖) ^ (-((volume : Measure (Fin n × Fin 4 → ℝ)).integrablePower : ℝ))
              * ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)
                * 8 ^ n) := by ring⟩⟩

noncomputable def gaussianWickFamily (n : ℕ) :
    SchwingerDist n :=
  (volume.withDensity
    (fun z => ((Real.toNNReal (gaussianWickKernel n z) :
      NNReal) : ENNReal))).toTemperedDistribution

theorem gaussianWickFamily_apply (n : ℕ) (F : EucTest n) :
    gaussianWickFamily n F
      = ∫ z : Fin n × Fin 4 → ℝ,
          ((gaussianWickKernel n z : ℝ) : ℂ) * F z := by
  unfold gaussianWickFamily
  change (∫ z : Fin n × Fin 4 → ℝ, F z
      ∂(volume.withDensity
        (fun z => ((Real.toNNReal (gaussianWickKernel n z) :
          NNReal) : ENNReal)))) = _
  rw [integral_withDensity_eq_integral_smul
      ((gaussianWickKernel_measurable n).real_toNNReal)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [NNReal.smul_def, Real.coe_toNNReal _
    (gaussianWickKernel_nonneg n z)]
  rw [Complex.real_smul]

/-! ## Kernel values in low degree -/

theorem gaussianWickKernel_zero (z : Fin 0 × Fin 4 → ℝ) :
    gaussianWickKernel 0 z = 1 := by
  unfold gaussianWickKernel
  simp

theorem gaussianWickKernel_one (z : Fin 1 × Fin 4 → ℝ) :
    gaussianWickKernel 1 z = 0 := by
  unfold gaussianWickKernel
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 1)))
      = {1} := by decide
  rw [huniv, Finset.sum_singleton]
  have h : ¬ (∀ i : Fin 1, (1 : Equiv.Perm (Fin 1)) i ≠ i
      ∧ (1 : Equiv.Perm (Fin 1)) ((1 : Equiv.Perm (Fin 1)) i)
        = i) := by
    intro hcon
    exact (hcon 0).1 rfl
  rw [if_neg h]

theorem gaussianWickKernel_two (z : Fin 2 × Fin 4 → ℝ) :
    gaussianWickKernel 2 z
      = pairwiseCovKernel (pointOf z 0) (pointOf z 1) := by
  unfold gaussianWickKernel
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2)))
      = {1, Equiv.swap 0 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2))
    ≠ Equiv.swap 0 1)]
  have h1 : ¬ (∀ i : Fin 2, (1 : Equiv.Perm (Fin 2)) i ≠ i
      ∧ (1 : Equiv.Perm (Fin 2)) ((1 : Equiv.Perm (Fin 2)) i)
        = i) := fun hcon => (hcon 0).1 rfl
  have h2 : ∀ i : Fin 2, Equiv.swap (0 : Fin 2) 1 i ≠ i
      ∧ Equiv.swap (0 : Fin 2) 1 (Equiv.swap (0 : Fin 2) 1 i)
        = i := by decide
  rw [if_neg h1, if_pos h2, Fin.prod_univ_two]
  have hswap0 : Equiv.swap (0 : Fin 2) 1 0 = 1 := by decide
  have hswap1 : Equiv.swap (0 : Fin 2) 1 1 = 0 := by decide
  rw [hswap0, hswap1, pairwiseCovKernel_symm (pointOf z 1)
    (pointOf z 0), zero_add]
  exact Real.mul_self_sqrt (pairwiseCovKernel_nonneg _ _)

theorem gaussianWickKernel_four (z : Fin 4 × Fin 4 → ℝ) :
    gaussianWickKernel 4 z
      = pairwiseCovKernel (pointOf z 0) (pointOf z 1)
          * pairwiseCovKernel (pointOf z 2) (pointOf z 3)
        + pairwiseCovKernel (pointOf z 0) (pointOf z 2)
          * pairwiseCovKernel (pointOf z 1) (pointOf z 3)
        + pairwiseCovKernel (pointOf z 0) (pointOf z 3)
          * pairwiseCovKernel (pointOf z 1) (pointOf z 2) := by
  set σ₁ : Equiv.Perm (Fin 4) :=
    Equiv.swap 0 1 * Equiv.swap 2 3 with hσ₁
  set σ₂ : Equiv.Perm (Fin 4) :=
    Equiv.swap 0 2 * Equiv.swap 1 3 with hσ₂
  set σ₃ : Equiv.Perm (Fin 4) :=
    Equiv.swap 0 3 * Equiv.swap 1 2 with hσ₃
  have hclass : ∀ σ : Equiv.Perm (Fin 4),
      (∀ i, σ i ≠ i ∧ σ (σ i) = i) →
      σ = σ₁ ∨ σ = σ₂ ∨ σ = σ₃ := by
    simp only [hσ₁, hσ₂, hσ₃]
    decide
  unfold gaussianWickKernel
  rw [← Finset.sum_subset (Finset.subset_univ {σ₁, σ₂, σ₃})
    (fun σ _ hσ => by
      by_cases hfpf : ∀ i, σ i ≠ i ∧ σ (σ i) = i
      · exfalso
        apply hσ
        rcases hclass σ hfpf with rfl | rfl | rfl <;> simp
      · rw [if_neg hfpf])]
  have hfpf : ∀ σ ∈ ({σ₁, σ₂, σ₃} : Finset (Equiv.Perm (Fin 4))),
      ∀ i, σ i ≠ i ∧ σ (σ i) = i := by
    intro σ hσ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl <;> decide
  rw [Finset.sum_congr rfl (fun σ hσ => if_pos (hfpf σ hσ))]
  have hne12 : σ₁ ≠ σ₂ := by decide
  have hne13 : σ₁ ≠ σ₃ := by decide
  have hne23 : σ₂ ≠ σ₃ := by decide
  rw [Finset.sum_insert (by simp [hne12, hne13]),
    Finset.sum_insert (by simp [hne23]),
    Finset.sum_singleton]
  have e1 : (∏ i, Real.sqrt (pairwiseCovKernel (pointOf z i)
        (pointOf z (σ₁ i))))
      = pairwiseCovKernel (pointOf z 0) (pointOf z 1)
        * pairwiseCovKernel (pointOf z 2) (pointOf z 3) := by
    rw [Fin.prod_univ_four]
    have v0 : σ₁ 0 = 1 := by decide
    have v1 : σ₁ 1 = 0 := by decide
    have v2 : σ₁ 2 = 3 := by decide
    have v3 : σ₁ 3 = 2 := by decide
    rw [v0, v1, v2, v3,
      pairwiseCovKernel_symm (pointOf z 1) (pointOf z 0),
      pairwiseCovKernel_symm (pointOf z 3) (pointOf z 2)]
    set a := Real.sqrt (pairwiseCovKernel (pointOf z 0)
      (pointOf z 1)) with ha
    set b := Real.sqrt (pairwiseCovKernel (pointOf z 2)
      (pointOf z 3)) with hb
    have haa : a * a = pairwiseCovKernel (pointOf z 0)
        (pointOf z 1) :=
      Real.mul_self_sqrt (pairwiseCovKernel_nonneg _ _)
    have hbb : b * b = pairwiseCovKernel (pointOf z 2)
        (pointOf z 3) :=
      Real.mul_self_sqrt (pairwiseCovKernel_nonneg _ _)
    calc a * a * b * b = (a * a) * (b * b) := by ring
      _ = pairwiseCovKernel (pointOf z 0) (pointOf z 1)
          * pairwiseCovKernel (pointOf z 2) (pointOf z 3) := by
          rw [haa, hbb]
  have e2 : (∏ i, Real.sqrt (pairwiseCovKernel (pointOf z i)
        (pointOf z (σ₂ i))))
      = pairwiseCovKernel (pointOf z 0) (pointOf z 2)
        * pairwiseCovKernel (pointOf z 1) (pointOf z 3) := by
    rw [Fin.prod_univ_four]
    have v0 : σ₂ 0 = 2 := by decide
    have v1 : σ₂ 1 = 3 := by decide
    have v2 : σ₂ 2 = 0 := by decide
    have v3 : σ₂ 3 = 1 := by decide
    rw [v0, v1, v2, v3,
      pairwiseCovKernel_symm (pointOf z 2) (pointOf z 0),
      pairwiseCovKernel_symm (pointOf z 3) (pointOf z 1)]
    set a := Real.sqrt (pairwiseCovKernel (pointOf z 0)
      (pointOf z 2)) with ha
    set b := Real.sqrt (pairwiseCovKernel (pointOf z 1)
      (pointOf z 3)) with hb
    have haa : a * a = pairwiseCovKernel (pointOf z 0)
        (pointOf z 2) :=
      Real.mul_self_sqrt (pairwiseCovKernel_nonneg _ _)
    have hbb : b * b = pairwiseCovKernel (pointOf z 1)
        (pointOf z 3) :=
      Real.mul_self_sqrt (pairwiseCovKernel_nonneg _ _)
    calc a * b * a * b = (a * a) * (b * b) := by ring
      _ = pairwiseCovKernel (pointOf z 0) (pointOf z 2)
          * pairwiseCovKernel (pointOf z 1) (pointOf z 3) := by
          rw [haa, hbb]
  have e3 : (∏ i, Real.sqrt (pairwiseCovKernel (pointOf z i)
        (pointOf z (σ₃ i))))
      = pairwiseCovKernel (pointOf z 0) (pointOf z 3)
        * pairwiseCovKernel (pointOf z 1) (pointOf z 2) := by
    rw [Fin.prod_univ_four]
    have v0 : σ₃ 0 = 3 := by decide
    have v1 : σ₃ 1 = 2 := by decide
    have v2 : σ₃ 2 = 1 := by decide
    have v3 : σ₃ 3 = 0 := by decide
    rw [v0, v1, v2, v3,
      pairwiseCovKernel_symm (pointOf z 2) (pointOf z 1),
      pairwiseCovKernel_symm (pointOf z 3) (pointOf z 0)]
    set a := Real.sqrt (pairwiseCovKernel (pointOf z 0)
      (pointOf z 3)) with ha
    set b := Real.sqrt (pairwiseCovKernel (pointOf z 1)
      (pointOf z 2)) with hb
    have haa : a * a = pairwiseCovKernel (pointOf z 0)
        (pointOf z 3) :=
      Real.mul_self_sqrt (pairwiseCovKernel_nonneg _ _)
    have hbb : b * b = pairwiseCovKernel (pointOf z 1)
        (pointOf z 2) :=
      Real.mul_self_sqrt (pairwiseCovKernel_nonneg _ _)
    calc a * b * b * a = (a * a) * (b * b) := by ring
      _ = pairwiseCovKernel (pointOf z 0) (pointOf z 3)
          * pairwiseCovKernel (pointOf z 1) (pointOf z 2) := by
          rw [haa, hbb]
  rw [e1, e2, e3]
  ring

theorem gaussianWickFamily_vacuum (f : EucTest 0) :
    gaussianWickFamily 0 f = f 0 := by
  rw [gaussianWickFamily_apply]
  have hconst : (∫ z : Fin 0 × Fin 4 → ℝ,
        ((gaussianWickKernel 0 z : ℝ) : ℂ) * f z)
      = ∫ _z : Fin 0 × Fin 4 → ℝ, f 0 := by
    apply integral_congr_ae
    filter_upwards with z
    rw [gaussianWickKernel_zero]
    simp only [Complex.ofReal_one, one_mul]
    congr 1
    funext p
    exact p.1.elim0
  rw [hconst, integral_const,
    MeasureTheory.Measure.volume_pi_eq_dirac]
  simp

theorem gaussianWickFamily_one (F : EucTest 1) :
    gaussianWickFamily 1 F = 0 := by
  rw [gaussianWickFamily_apply]
  simp [gaussianWickKernel_one]

theorem gaussianWickFamily_two (F : EucTest 2) :
    gaussianWickFamily 2 F
      = ∫ z : Fin 2 × Fin 4 → ℝ,
          ((pairwiseCovKernel (pointOf z 0) (pointOf z 1) : ℝ)
            : ℂ) * F z := by
  rw [gaussianWickFamily_apply]
  apply integral_congr_ae
  filter_upwards with z
  rw [gaussianWickKernel_two]

/-! ## Symmetry and translation covariance -/

theorem gaussianWickKernel_perm (n : ℕ) (τ : Equiv.Perm (Fin n))
    (z : Fin n × Fin 4 → ℝ) :
    gaussianWickKernel n (fun p => z (τ p.1, p.2))
      = gaussianWickKernel n z := by
  unfold gaussianWickKernel
  apply Finset.sum_bij (fun σ _ => τ * σ * τ⁻¹)
  · intro σ _
    exact Finset.mem_univ _
  · intro σ₁ _ σ₂ _ h
    have h2 := congrArg (fun ρ => τ⁻¹ * ρ * τ) h
    simpa [mul_assoc] using h2
  · intro ρ _
    exact ⟨τ⁻¹ * ρ * τ, Finset.mem_univ _, by
      simp [mul_assoc]⟩
  · intro σ _
    by_cases hfpf : ∀ i, σ i ≠ i ∧ σ (σ i) = i
    · have hfpf' : ∀ i, (τ * σ * τ⁻¹) i ≠ i
          ∧ (τ * σ * τ⁻¹) ((τ * σ * τ⁻¹) i) = i := by
        intro i
        constructor
        · intro hcon
          apply (hfpf (τ⁻¹ i)).1
          have h2 := congrArg τ.symm hcon
          simpa [Equiv.Perm.mul_apply] using h2
        · have h2 := (hfpf (τ⁻¹ i)).2
          simp only [Equiv.Perm.mul_apply, Equiv.Perm.coe_inv,
            Equiv.symm_apply_apply]
          simp only [Equiv.Perm.coe_inv] at h2
          rw [h2]
          simp
      rw [if_pos hfpf, if_pos hfpf']
      rw [← Equiv.prod_comp τ
        (fun j => Real.sqrt (pairwiseCovKernel (pointOf z j)
          (pointOf z ((τ * σ * τ⁻¹) j))))]
      apply Finset.prod_congr rfl
      intro i _
      have hpoint : ∀ j : Fin n,
          pointOf (fun p => z (τ p.1, p.2)) j
            = pointOf z (τ j) := fun j => rfl
      rw [hpoint i, hpoint (σ i)]
      congr 2
      simp [Equiv.Perm.mul_apply]
    · have hfpf' : ¬ ∀ i, (τ * σ * τ⁻¹) i ≠ i
          ∧ (τ * σ * τ⁻¹) ((τ * σ * τ⁻¹) i) = i := by
        intro hcon
        apply hfpf
        intro i
        have h := hcon (τ i)
        constructor
        · intro hne
          apply h.1
          simp [Equiv.Perm.mul_apply, hne]
        · have h2 := h.2
          simp only [Equiv.Perm.mul_apply, Equiv.Perm.coe_inv,
            Equiv.symm_apply_apply] at h2
          have h3 := congrArg τ.symm h2
          simpa using h3
      rw [if_neg hfpf, if_neg hfpf']

theorem integral_perm_points (n : ℕ) (τ : Equiv.Perm (Fin n))
    (Φ : (Fin n × Fin 4 → ℝ) → ℂ) :
    (∫ z : Fin n × Fin 4 → ℝ, Φ (fun p => z (τ p.1, p.2)))
      = ∫ z : Fin n × Fin 4 → ℝ, Φ z := by
  have h := (volume_measurePreserving_piCongrLeft
    (fun _ : Fin n × Fin 4 => ℝ)
    (Equiv.prodCongr τ⁻¹ (Equiv.refl (Fin 4)))).integral_comp' Φ
  rw [← h]
  apply integral_congr_ae
  filter_upwards with z
  congr 1
  funext p
  change z (τ p.1, p.2)
    = Equiv.piCongrLeft (fun _ : Fin n × Fin 4 => ℝ)
      (τ⁻¹.prodCongr (Equiv.refl (Fin 4))) z p
  have key := Equiv.piCongrLeft_apply_apply
    (fun _ : Fin n × Fin 4 => ℝ)
    (τ⁻¹.prodCongr (Equiv.refl (Fin 4))) z (τ p.1, p.2)
  simp only [Equiv.prodCongr_apply, Prod.map, Equiv.Perm.coe_inv, Equiv.refl_apply,
    Equiv.symm_apply_apply, Prod.mk.eta] at key
  exact key.symm

theorem gaussianWickFamily_symmetric (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (F F' : EucTest n)
    (hF : ∀ x, F' x = F (fun p => x (σ p.1, p.2))) :
    gaussianWickFamily n F' = gaussianWickFamily n F := by
  rw [gaussianWickFamily_apply, gaussianWickFamily_apply]
  calc (∫ z : Fin n × Fin 4 → ℝ,
        ((gaussianWickKernel n z : ℝ) : ℂ) * F' z)
      = ∫ z : Fin n × Fin 4 → ℝ,
          ((gaussianWickKernel n
              (fun p => z (σ (σ⁻¹ p.1), p.2)) : ℝ) : ℂ)
            * F (fun p => z (σ p.1, p.2)) := by
        apply integral_congr_ae
        filter_upwards with z
        rw [hF z,
          show (fun p => z (σ (σ⁻¹ p.1), p.2)) = z from by
            funext p
            simp]
    _ = ∫ w : Fin n × Fin 4 → ℝ,
          ((gaussianWickKernel n
              (fun p => w (σ⁻¹ p.1, p.2)) : ℝ) : ℂ) * F w :=
        integral_perm_points n σ
          (fun w => ((gaussianWickKernel n
            (fun p => w (σ⁻¹ p.1, p.2)) : ℝ) : ℂ) * F w)
    _ = ∫ w : Fin n × Fin 4 → ℝ,
          ((gaussianWickKernel n w : ℝ) : ℂ) * F w := by
        apply integral_congr_ae
        filter_upwards with w
        rw [gaussianWickKernel_perm n σ⁻¹ w]

theorem gaussianWickKernel_add (n : ℕ) (b : Fin 4 → ℝ)
    (z : Fin n × Fin 4 → ℝ) :
    gaussianWickKernel n (fun p => z p + b p.2)
      = gaussianWickKernel n z := by
  unfold gaussianWickKernel
  apply Finset.sum_congr rfl
  intro σ _
  split_ifs with hfpf
  · apply Finset.prod_congr rfl
    intro i _
    have hpoint : ∀ j : Fin n,
        pointOf (fun p => z p + b p.2) j
          = pointOf z j + b := by
      intro j
      funext c
      simp [pointOf, Pi.add_apply]
    rw [hpoint i, hpoint (σ i),
      pairwiseCovKernel_add_right]
  · rfl

theorem gaussianWickFamily_translation (n : ℕ) (b : Fin 4 → ℝ)
    (F F' : EucTest n)
    (hF : ∀ x, F' x = F (euclidMotion LinearMap.id b x)) :
    gaussianWickFamily n F' = gaussianWickFamily n F := by
  rw [gaussianWickFamily_apply, gaussianWickFamily_apply]
  have hshift : ∀ z : Fin n × Fin 4 → ℝ,
      euclidMotion LinearMap.id b z
        = fun p => z p + b p.2 := by
    intro z
    funext p
    simp [euclidMotion]
  calc (∫ z : Fin n × Fin 4 → ℝ,
        ((gaussianWickKernel n z : ℝ) : ℂ) * F' z)
      = ∫ z : Fin n × Fin 4 → ℝ,
          ((gaussianWickKernel n
              (fun p => z p + b p.2 + (-b) p.2) : ℝ) : ℂ)
            * F (fun p => z p + b p.2) := by
        apply integral_congr_ae
        filter_upwards with z
        rw [hF z, hshift z,
          show (fun p => z p + b p.2 + (-b) p.2) = z from by
            funext p
            simp]
    _ = ∫ w : Fin n × Fin 4 → ℝ,
          ((gaussianWickKernel n
              (fun p => w p + (-b) p.2) : ℝ) : ℂ) * F w :=
        integral_add_right_eq_self
          (fun w => ((gaussianWickKernel n
            (fun p => w p + (-b) p.2) : ℝ) : ℂ) * F w)
          (fun p => b p.2)
    _ = ∫ w : Fin n × Fin 4 → ℝ,
          ((gaussianWickKernel n w : ℝ) : ℂ) * F w := by
        apply integral_congr_ae
        filter_upwards with w
        rw [gaussianWickKernel_add n (-b) w]

/-! ## Gaussianity: the Wick identity and its kill -/

theorem integrable_kernel_mul_test (n : ℕ) (K : (Fin n × Fin 4 → ℝ) → ℝ)
    (hK : Measurable K) {B : ℝ} (hB : ∀ z, |K z| ≤ B)
    (F : EucTest n) :
    Integrable (fun z => ((K z : ℝ) : ℂ) * F z) := by
  apply Integrable.mono'
    ((F.integrable (μ := volume)).norm.const_mul B)
  · exact ((hK.complex_ofReal).mul F.continuous.measurable).aestronglyMeasurable
  · filter_upwards with z
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _)

theorem covPair_measurable (n : ℕ) (i j : Fin n) :
    Measurable (fun z : Fin n × Fin 4 → ℝ =>
      pairwiseCovKernel (pointOf z i) (pointOf z j)) := by
  have hpoint : ∀ k : Fin n,
      Measurable fun a : Fin n × Fin 4 → ℝ => pointOf a k :=
    fun k => Measurable.of_eval fun c =>
      measurable_pi_apply (k, c)
  exact pairwiseCovKernel_measurable.comp
    ((hpoint i).prodMk (hpoint j))

/-- Wick identity outright: the four-point pairing on a
factorized witness is exactly three times the square of the
two-point pairing. The lift is Gaussian. -/
theorem gaussianWickFamily_wick (f : EucTest 1) (F₂ : EucTest 2)
    (F₄ : EucTest 4)
    (h₂ : ∀ z, F₂ z = f (fun p => z ((0 : Fin 2), p.2))
        * f (fun p => z ((1 : Fin 2), p.2)))
    (h₄ : ∀ z, F₄ z = f (fun p => z ((0 : Fin 4), p.2))
        * f (fun p => z ((1 : Fin 4), p.2))
        * f (fun p => z ((2 : Fin 4), p.2))
        * f (fun p => z ((3 : Fin 4), p.2))) :
    gaussianWickFamily 4 F₄
      = 3 * (gaussianWickFamily 2 F₂) ^ 2 := by
  -- The two-point value as a block integral.
  have hS2 : gaussianWickFamily 2 F₂
      = ∫ z : Fin 2 × Fin 4 → ℝ,
          ((pairwiseCovKernel (pointOf z 0) (pointOf z 1) : ℝ)
            : ℂ)
          * (f (fun p => z ((0 : Fin 2), p.2))
            * f (fun p => z ((1 : Fin 2), p.2))) := by
    rw [gaussianWickFamily_two]
    apply integral_congr_ae
    filter_upwards with z
    rw [h₂ z]
  -- One pairing term, as a block product.
  have hterm1 : (∫ z : Fin 4 × Fin 4 → ℝ,
        ((pairwiseCovKernel (pointOf z 0) (pointOf z 1)
          * pairwiseCovKernel (pointOf z 2) (pointOf z 3) : ℝ)
          : ℂ) * F₄ z)
      = (gaussianWickFamily 2 F₂) ^ 2 := by
    have hblock : (∫ z : Fin 4 × Fin 4 → ℝ,
          ((pairwiseCovKernel (pointOf z 0) (pointOf z 1)
            * pairwiseCovKernel (pointOf z 2) (pointOf z 3) : ℝ)
            : ℂ) * F₄ z)
        = ∫ z : Fin (2 + 2) × Fin 4 → ℝ,
            (fun x : Fin 2 × Fin 4 → ℝ =>
              ((pairwiseCovKernel (pointOf x 0) (pointOf x 1) : ℝ)
                : ℂ)
              * (f (fun p => x ((0 : Fin 2), p.2))
                * f (fun p => x ((1 : Fin 2), p.2))))
              (firstBlock z)
            * (fun y : Fin 2 × Fin 4 → ℝ =>
              ((pairwiseCovKernel (pointOf y 0) (pointOf y 1) : ℝ)
                : ℂ)
              * (f (fun p => y ((0 : Fin 2), p.2))
                * f (fun p => y ((1 : Fin 2), p.2))))
              (secondBlock z) := by
      apply integral_congr_ae
      filter_upwards with z
      rw [h₄ z]
      show ((pairwiseCovKernel (pointOf z 0) (pointOf z 1)
            * pairwiseCovKernel (pointOf z 2) (pointOf z 3) : ℝ)
            : ℂ)
          * (f (fun p => z ((0 : Fin 4), p.2))
            * f (fun p => z ((1 : Fin 4), p.2))
            * f (fun p => z ((2 : Fin 4), p.2))
            * f (fun p => z ((3 : Fin 4), p.2)))
        = (((pairwiseCovKernel (pointOf z 0) (pointOf z 1) : ℝ)
              : ℂ)
            * (f (fun p => z ((0 : Fin 4), p.2))
              * f (fun p => z ((1 : Fin 4), p.2))))
          * (((pairwiseCovKernel (pointOf z 2) (pointOf z 3) : ℝ)
              : ℂ)
            * (f (fun p => z ((2 : Fin 4), p.2))
              * f (fun p => z ((3 : Fin 4), p.2))))
      push_cast
      ring
    rw [hblock]
    calc (∫ z : Fin (2 + 2) × Fin 4 → ℝ,
            (fun x : Fin 2 × Fin 4 → ℝ =>
              ((pairwiseCovKernel (pointOf x 0) (pointOf x 1) : ℝ)
                : ℂ)
              * (f (fun p => x ((0 : Fin 2), p.2))
                * f (fun p => x ((1 : Fin 2), p.2))))
              (firstBlock z)
            * (fun y : Fin 2 × Fin 4 → ℝ =>
              ((pairwiseCovKernel (pointOf y 0) (pointOf y 1) : ℝ)
                : ℂ)
              * (f (fun p => y ((0 : Fin 2), p.2))
                * f (fun p => y ((1 : Fin 2), p.2))))
              (secondBlock z))
        = (∫ x : Fin 2 × Fin 4 → ℝ,
              ((pairwiseCovKernel (pointOf x 0) (pointOf x 1) : ℝ)
                : ℂ)
              * (f (fun p => x ((0 : Fin 2), p.2))
                * f (fun p => x ((1 : Fin 2), p.2))))
          * (∫ y : Fin 2 × Fin 4 → ℝ,
              ((pairwiseCovKernel (pointOf y 0) (pointOf y 1) : ℝ)
                : ℂ)
              * (f (fun p => y ((0 : Fin 2), p.2))
                * f (fun p => y ((1 : Fin 2), p.2)))) :=
        integral_block_mul 2 2
          (fun x : Fin 2 × Fin 4 → ℝ =>
            ((pairwiseCovKernel (pointOf x 0) (pointOf x 1) : ℝ)
              : ℂ)
            * (f (fun p => x ((0 : Fin 2), p.2))
              * f (fun p => x ((1 : Fin 2), p.2))))
          (fun y : Fin 2 × Fin 4 → ℝ =>
            ((pairwiseCovKernel (pointOf y 0) (pointOf y 1) : ℝ)
              : ℂ)
            * (f (fun p => y ((0 : Fin 2), p.2))
              * f (fun p => y ((1 : Fin 2), p.2))))
      _ = (gaussianWickFamily 2 F₂) ^ 2 := by
          rw [← hS2, pow_two]
  -- The other two pairing terms by point permutation.
  have hperm : ∀ (τ : Equiv.Perm (Fin 4)),
      (∫ z : Fin 4 × Fin 4 → ℝ,
          ((pairwiseCovKernel (pointOf z (τ 0)) (pointOf z (τ 1))
            * pairwiseCovKernel (pointOf z (τ 2))
              (pointOf z (τ 3)) : ℝ)
            : ℂ) * F₄ z)
        = (gaussianWickFamily 2 F₂) ^ 2 := by
    intro τ
    have heq : (∫ z : Fin 4 × Fin 4 → ℝ,
          ((pairwiseCovKernel (pointOf z (τ 0)) (pointOf z (τ 1))
            * pairwiseCovKernel (pointOf z (τ 2))
              (pointOf z (τ 3)) : ℝ)
            : ℂ) * F₄ z)
        = ∫ z : Fin 4 × Fin 4 → ℝ,
            (fun w => ((pairwiseCovKernel (pointOf w 0)
                (pointOf w 1)
              * pairwiseCovKernel (pointOf w 2)
                (pointOf w 3) : ℝ) : ℂ) * F₄ w)
              (fun p => z (τ p.1, p.2)) := by
      apply integral_congr_ae
      filter_upwards with z
      have hpoint : ∀ i : Fin 4,
          pointOf (fun p => z (τ p.1, p.2)) i
            = pointOf z (τ i) := fun i => rfl
      rw [hpoint 0, hpoint 1, hpoint 2, hpoint 3]
      congr 1
      rw [h₄ z, h₄ (fun p => z (τ p.1, p.2))]
      show f (fun p => z ((0 : Fin 4), p.2))
            * f (fun p => z ((1 : Fin 4), p.2))
            * f (fun p => z ((2 : Fin 4), p.2))
            * f (fun p => z ((3 : Fin 4), p.2))
          = f (fun p => z (τ 0, p.2))
            * f (fun p => z (τ 1, p.2))
            * f (fun p => z (τ 2, p.2))
            * f (fun p => z (τ 3, p.2))
      rw [← Fin.prod_univ_four (fun i => f (fun p => z (i, p.2))),
        ← Fin.prod_univ_four (fun i => f (fun p => z (τ i, p.2)))]
      exact (Equiv.prod_comp τ
        (fun i => f (fun p => z (i, p.2)))).symm
    rw [heq, integral_perm_points 4 τ
      (fun w => ((pairwiseCovKernel (pointOf w 0)
          (pointOf w 1)
        * pairwiseCovKernel (pointOf w 2)
          (pointOf w 3) : ℝ) : ℂ) * F₄ w)]
    exact hterm1
  have hterm2 : (∫ z : Fin 4 × Fin 4 → ℝ,
        ((pairwiseCovKernel (pointOf z 0) (pointOf z 2)
          * pairwiseCovKernel (pointOf z 1) (pointOf z 3) : ℝ)
          : ℂ) * F₄ z)
      = (gaussianWickFamily 2 F₂) ^ 2 := by
    have h := hperm (Equiv.swap 1 2)
    rwa [show Equiv.swap (1 : Fin 4) 2 0 = 0 by decide,
      show Equiv.swap (1 : Fin 4) 2 1 = 2 by decide,
      show Equiv.swap (1 : Fin 4) 2 2 = 1 by decide,
      show Equiv.swap (1 : Fin 4) 2 3 = 3 by decide] at h
  have hterm3 : (∫ z : Fin 4 × Fin 4 → ℝ,
        ((pairwiseCovKernel (pointOf z 0) (pointOf z 3)
          * pairwiseCovKernel (pointOf z 1) (pointOf z 2) : ℝ)
          : ℂ) * F₄ z)
      = (gaussianWickFamily 2 F₂) ^ 2 := by
    have h := hperm (Equiv.swap 2 3 * Equiv.swap 1 2)
    rwa [show (Equiv.swap 2 3 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 0 = 0 by decide,
      show (Equiv.swap 2 3 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 1 = 3 by decide,
      show (Equiv.swap 2 3 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 2 = 1 by decide,
      show (Equiv.swap 2 3 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 3 = 2 by decide] at h
  -- Assemble: kernel is the sum of the three pairing terms.
  have hint : ∀ (a b c d : Fin 4),
      Integrable (fun z : Fin 4 × Fin 4 → ℝ =>
        ((pairwiseCovKernel (pointOf z a) (pointOf z b)
          * pairwiseCovKernel (pointOf z c) (pointOf z d) : ℝ)
          : ℂ) * F₄ z) := by
    intro a b c d
    refine integrable_kernel_mul_test 4
      (fun z => pairwiseCovKernel (pointOf z a) (pointOf z b)
        * pairwiseCovKernel (pointOf z c) (pointOf z d))
      ?_ (B := 64 * 64) ?_ F₄
    · exact (covPair_measurable 4 a b).mul
        (covPair_measurable 4 c d)
    · intro z
      rw [abs_mul, abs_of_nonneg (pairwiseCovKernel_nonneg _ _),
        abs_of_nonneg (pairwiseCovKernel_nonneg _ _)]
      exact mul_le_mul (pairwiseCovKernel_le _ _)
        (pairwiseCovKernel_le _ _) (pairwiseCovKernel_nonneg _ _)
        (by norm_num)
  rw [gaussianWickFamily_apply]
  have hsplit : (∫ z : Fin 4 × Fin 4 → ℝ,
        ((gaussianWickKernel 4 z : ℝ) : ℂ) * F₄ z)
      = (∫ z : Fin 4 × Fin 4 → ℝ,
          ((pairwiseCovKernel (pointOf z 0) (pointOf z 1)
            * pairwiseCovKernel (pointOf z 2) (pointOf z 3) : ℝ)
            : ℂ) * F₄ z)
        + (∫ z : Fin 4 × Fin 4 → ℝ,
          ((pairwiseCovKernel (pointOf z 0) (pointOf z 2)
            * pairwiseCovKernel (pointOf z 1) (pointOf z 3) : ℝ)
            : ℂ) * F₄ z)
        + (∫ z : Fin 4 × Fin 4 → ℝ,
          ((pairwiseCovKernel (pointOf z 0) (pointOf z 3)
            * pairwiseCovKernel (pointOf z 1) (pointOf z 2) : ℝ)
            : ℂ) * F₄ z) := by
    calc (∫ z : Fin 4 × Fin 4 → ℝ,
          ((gaussianWickKernel 4 z : ℝ) : ℂ) * F₄ z)
        = ∫ z : Fin 4 × Fin 4 → ℝ,
            (((pairwiseCovKernel (pointOf z 0) (pointOf z 1)
              * pairwiseCovKernel (pointOf z 2) (pointOf z 3) : ℝ)
              : ℂ) * F₄ z
            + ((pairwiseCovKernel (pointOf z 0) (pointOf z 2)
              * pairwiseCovKernel (pointOf z 1) (pointOf z 3) : ℝ)
              : ℂ) * F₄ z)
            + ((pairwiseCovKernel (pointOf z 0) (pointOf z 3)
              * pairwiseCovKernel (pointOf z 1) (pointOf z 2) : ℝ)
              : ℂ) * F₄ z := by
          apply integral_congr_ae
          filter_upwards with z
          rw [gaussianWickKernel_four]
          push_cast
          ring
      _ = (∫ z : Fin 4 × Fin 4 → ℝ,
            ((pairwiseCovKernel (pointOf z 0) (pointOf z 1)
              * pairwiseCovKernel (pointOf z 2) (pointOf z 3) : ℝ)
              : ℂ) * F₄ z)
          + (∫ z : Fin 4 × Fin 4 → ℝ,
            ((pairwiseCovKernel (pointOf z 0) (pointOf z 2)
              * pairwiseCovKernel (pointOf z 1) (pointOf z 3) : ℝ)
              : ℂ) * F₄ z)
          + (∫ z : Fin 4 × Fin 4 → ℝ,
            ((pairwiseCovKernel (pointOf z 0) (pointOf z 3)
              * pairwiseCovKernel (pointOf z 1) (pointOf z 2) : ℝ)
              : ℂ) * F₄ z) := by
          exact (integral_add (Integrable.add (hint 0 1 2 3)
              (hint 0 2 1 3)) (hint 0 3 1 2)).trans
            (congrArg (· + ∫ z : Fin 4 × Fin 4 → ℝ,
              ((pairwiseCovKernel (pointOf z 0) (pointOf z 3)
                * pairwiseCovKernel (pointOf z 1) (pointOf z 2) : ℝ)
                : ℂ) * F₄ z)
              (integral_add (hint 0 1 2 3) (hint 0 2 1 3)))
  rw [hsplit, hterm1, hterm2, hterm3]
  ring

/-- Kill: the Gaussian Wick lift is not NonGaussian. A free
family is not an interacting inhabitant. -/
theorem gaussianWickFamily_not_nonGaussian :
    ¬ NonGaussian gaussianWickFamily := by
  rintro ⟨f, F₂, F₄, h₂, h₄, -, hne⟩
  exact hne (gaussianWickFamily_wick f F₂ F₄ h₂ h₄)

/-! ## Two-point clustering -/

theorem integral_bumpProd_two_le :
    (∫ z : Fin 2 × Fin 4 → ℝ, bumpProd 2 z) ≤ 65536 := by
  have h : (∫ z : Fin 2 × Fin 4 → ℝ, bumpProd 2 z)
      = (∫ t : ℝ, bump1d t) ^ 8 := by
    unfold bumpProd
    rw [integral_fintype_prod_volume_eq_pow]
    norm_num [Fintype.card_prod, Fintype.card_fin]
  rw [h]
  have h0 : 0 ≤ ∫ t : ℝ, bump1d t :=
    integral_nonneg fun t => bump1d_nonneg t
  calc (∫ t : ℝ, bump1d t) ^ 8 ≤ 4 ^ 8 :=
        pow_le_pow_left₀ h0 integral_bump1d_le_four 8
    _ = 65536 := by norm_num

theorem gaussianWickFamily_two_shifted_norm_le (T : ℝ) :
    ‖gaussianWickFamily 2 (shiftedBumpTest T)‖
      ≤ 64 * Real.exp (4 - T) * 65536 := by
  rw [gaussianWickFamily_two]
  calc ‖∫ z : Fin 2 × Fin 4 → ℝ,
        ((pairwiseCovKernel (pointOf z 0) (pointOf z 1) : ℝ)
          : ℂ) * shiftedBumpTest T z‖
      ≤ ∫ z : Fin 2 × Fin 4 → ℝ,
          64 * Real.exp (4 - T) * shiftedBumpProd T z := by
        apply le_trans (norm_integral_le_integral_norm _)
        apply integral_mono
        · apply Integrable.mono'
            (((shiftedBumpTest T).integrable (μ := volume)).norm.const_mul 64)
          · have hmeas : Measurable
                (fun z : Fin 2 × Fin 4 → ℝ =>
                  ((pairwiseCovKernel (pointOf z 0)
                    (pointOf z 1) : ℝ) : ℂ)
                  * shiftedBumpTest T z) :=
              (covPair_measurable 2 0 1).complex_ofReal.mul
                ((shiftedBumpTest T).continuous.measurable :
                  Measurable (fun z : Fin 2 × Fin 4 → ℝ =>
                    shiftedBumpTest T z))
            exact (continuous_norm.measurable.comp hmeas).aestronglyMeasurable
          · filter_upwards with z
            rw [norm_mul, Complex.norm_real]
            have hnorm : ‖pairwiseCovKernel (pointOf z 0)
                  (pointOf z 1)‖ ≤ 64 := by
              rw [Real.norm_of_nonneg
                (pairwiseCovKernel_nonneg _ _)]
              exact pairwiseCovKernel_le _ _
            rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
              (norm_nonneg _))]
            exact mul_le_mul_of_nonneg_right hnorm
              (norm_nonneg (shiftedBumpTest T z))
        · have hint : Integrable (shiftedBumpProd T) := by
            have heq : shiftedBumpProd T
                = fun z => bumpProd 2
                    (z + fun p => if p = ((1 : Fin 2), (0 : Fin 4))
                      then T else 0) := by
              funext z
              unfold shiftedBumpProd bumpProd
              apply Finset.prod_congr rfl
              intro p _
              rw [Pi.add_apply]
            rw [heq]
            exact ((bumpProd_contDiff 2).continuous.integrable_of_hasCompactSupport
              (bumpProd_hasCompactSupport 2)).comp_add_right _
          exact hint.const_mul _
        · intro z
          show ‖((pairwiseCovKernel (pointOf z 0) (pointOf z 1) : ℝ)
                : ℂ) * shiftedBumpTest T z‖
              ≤ 64 * Real.exp (4 - T) * shiftedBumpProd T z
          rw [shiftedBumpTest_apply, norm_mul, Complex.norm_real,
            Complex.norm_real,
            Real.norm_of_nonneg (pairwiseCovKernel_nonneg _ _),
            Real.norm_of_nonneg (by
              unfold shiftedBumpProd
              exact Finset.prod_nonneg fun p _ => bump1d_nonneg _)]
          by_cases hprod : shiftedBumpProd T z = 0
          · rw [hprod, mul_zero, mul_zero]
          · have hfactor : ∀ p : Fin 2 × Fin 4,
                bump1d (z p + if p = ((1 : Fin 2), (0 : Fin 4))
                  then T else 0) ≠ 0 := by
              intro p
              have h := hprod
              unfold shiftedBumpProd at h
              exact fun hp => h (Finset.prod_eq_zero
                (Finset.mem_univ p) hp)
            have hlt : ∀ p : Fin 2 × Fin 4,
                |z p + if p = ((1 : Fin 2), (0 : Fin 4))
                  then T else 0| < 2 := by
              intro p
              by_contra hcon
              exact hfactor p (bump1d_eq_zero (not_lt.mp hcon))
            have h0 := hlt ((0 : Fin 2), (0 : Fin 4))
            have h1 := hlt ((1 : Fin 2), (0 : Fin 4))
            simp only [show ((0 : Fin 2), (0 : Fin 4))
                ≠ ((1 : Fin 2), (0 : Fin 4)) by decide,
              ↓reduceIte, add_zero] at h0
            simp only [↓reduceIte] at h1
            have hexp : Real.exp
                  (-|pointOf z 0 0 - pointOf z 1 0|)
                ≤ Real.exp (4 - T) := by
              apply Real.exp_le_exp.mpr
              have hle := le_abs_self (z ((0 : Fin 2), (0 : Fin 4))
                - z ((1 : Fin 2), (0 : Fin 4)))
              rw [abs_lt] at h0 h1
              show -|z ((0 : Fin 2), (0 : Fin 4))
                  - z ((1 : Fin 2), (0 : Fin 4))| ≤ 4 - T
              linarith [h0.1, h1.2]
            have hC : pairwiseCovKernel (pointOf z 0)
                  (pointOf z 1)
                ≤ 64 * Real.exp (4 - T) := by
              unfold pairwiseCovKernel
              calc Real.exp (-|pointOf z 0 0 - pointOf z 1 0|)
                    * spatialAutocorr (pointOf z 0) (pointOf z 1)
                  ≤ Real.exp (4 - T) * 64 :=
                    mul_le_mul hexp (spatialAutocorr_le _ _)
                      (spatialAutocorr_nonneg _ _)
                      (Real.exp_nonneg _)
                _ = 64 * Real.exp (4 - T) := by ring
            calc pairwiseCovKernel (pointOf z 0) (pointOf z 1)
                  * shiftedBumpProd T z
                ≤ (64 * Real.exp (4 - T)) * shiftedBumpProd T z :=
                  mul_le_mul_of_nonneg_right hC (by
                    unfold shiftedBumpProd
                    exact Finset.prod_nonneg fun p _ =>
                      bump1d_nonneg _)
              _ = 64 * Real.exp (4 - T) * shiftedBumpProd T z := by
                  ring
    _ = 64 * Real.exp (4 - T)
          * ∫ z : Fin 2 × Fin 4 → ℝ, shiftedBumpProd T z :=
        integral_const_mul _ _
    _ ≤ 64 * Real.exp (4 - T) * 65536 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have heq : (∫ z : Fin 2 × Fin 4 → ℝ,
              shiftedBumpProd T z)
            = ∫ z : Fin 2 × Fin 4 → ℝ, bumpProd 2 z := by
          have hfun : shiftedBumpProd T
              = fun z => bumpProd 2
                  (z + fun p => if p = ((1 : Fin 2), (0 : Fin 4))
                    then T else 0) := by
            funext z
            unfold shiftedBumpProd bumpProd
            apply Finset.prod_congr rfl
            intro p _
            rw [Pi.add_apply]
          rw [hfun]
          exact integral_add_right_eq_self (bumpProd 2) _
        rw [heq]
        exact integral_bumpProd_two_le

/-- Two-point clustering outright: the separated bump
pairing decays to `0 = S₁ · S₁`. -/
theorem gaussianWickFamily_twoPoint_clustering :
    Tendsto (fun T : ℝ =>
        gaussianWickFamily 2 (shiftedBumpTest T))
      atTop (nhds 0) := by
  apply squeeze_zero_norm gaussianWickFamily_two_shifted_norm_le
  have h : Tendsto (fun T : ℝ =>
        (64 * 65536 * Real.exp 4) * Real.exp (-T))
      atTop (nhds 0) := by
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul
      (64 * 65536 * Real.exp 4)
    simpa using h2
  apply h.congr
  intro T
  rw [show (4 - T) = 4 + (-T) by ring, Real.exp_add]
  ring

/-! ## Kill: rotation invariance fails -/

/-- Kill: the covariance kernel is not rotation invariant.
Swapping time and first space coordinate sends the value
at time separation `5` (positive) to spatial separation
`5` (zero, beyond the bump diameter). The seat breaks
`O(4)`; Euclidean covariance is not assembled here. -/
theorem pairwiseCovKernel_not_rotation_invariant :
    pairwiseCovKernel
        (coordPermLinear (Equiv.swap 0 1)
          (fun c => if c = 0 then (5 : ℝ) else 0))
        (coordPermLinear (Equiv.swap 0 1) 0)
      ≠ pairwiseCovKernel
          (fun c => if c = 0 then (5 : ℝ) else 0) 0 := by
  have hrot : coordPermLinear (Equiv.swap 0 1)
        (fun c => if c = 0 then (5 : ℝ) else 0)
      = fun c => if c = 1 then (5 : ℝ) else 0 := by
    funext c
    fin_cases c <;> simp [coordPermLinear] <;> decide
  have hzero : pairwiseCovKernel
        (fun c => if c = 1 then (5 : ℝ) else 0) 0 = 0 := by
    unfold pairwiseCovKernel spatialAutocorr
    have hint0 : (∫ a : Fin 3 → ℝ,
          spatialBump (spatialPart (fun c => if c = 1 then (5 : ℝ)
              else 0) - a)
            * spatialBump (spatialPart (0 : Fin 4 → ℝ) - a)) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards with a
      have hsp1 : spatialPart (fun c => if c = 1 then (5 : ℝ)
            else 0)
          = fun c : Fin 3 => if c = 0 then (5 : ℝ) else 0 := by
        funext c
        fin_cases c <;> simp [spatialPart]
      have hsp0 : spatialPart (0 : Fin 4 → ℝ) = 0 := by
        funext c
        simp [spatialPart]
      rw [hsp1, hsp0]
      show spatialBump ((fun c : Fin 3 => if c = 0 then (5 : ℝ)
            else 0) - a)
          * spatialBump ((0 : Fin 3 → ℝ) - a) = 0
      by_cases ha : 2 ≤ |a 0|
      · have hfactor : spatialBump ((0 : Fin 3 → ℝ) - a) = 0 := by
          unfold spatialBump
          apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3))
          simp only [Pi.zero_apply, Pi.sub_apply, zero_sub]
          exact bump1d_eq_zero (by rwa [abs_neg])
        rw [hfactor, mul_zero]
      · have hfactor : spatialBump
            ((fun c : Fin 3 => if c = 0 then (5 : ℝ) else 0)
              - a) = 0 := by
          unfold spatialBump
          apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3))
          simp only [Pi.sub_apply, ↓reduceIte]
          apply bump1d_eq_zero
          have ha0 : a 0 < 2 := by
            have h := not_le.mp ha
            rw [abs_lt] at h
            exact h.2
          rw [abs_of_pos (by linarith)]
          linarith
        rw [hfactor, zero_mul]
    rw [hint0, mul_zero]
  have hpos : 0 < pairwiseCovKernel
        (fun c => if c = 0 then (5 : ℝ) else 0) 0 := by
    have hsp : spatialPart (fun c => if c = 0 then (5 : ℝ)
          else 0)
        = spatialPart (0 : Fin 4 → ℝ) := by
      funext c
      simp [spatialPart]
    have hA : spatialAutocorr (fun c => if c = 0 then (5 : ℝ)
          else 0) 0
        = spatialAutocorr 0 0 := by
      unfold spatialAutocorr
      rw [hsp]
    have hself := pairwiseCovKernel_self_ge (0 : Fin 4 → ℝ)
    unfold pairwiseCovKernel at hself ⊢
    simp only [Pi.zero_apply, sub_zero, abs_zero, neg_zero,
      Real.exp_zero, one_mul] at hself
    apply mul_pos (Real.exp_pos _)
    rw [hA]
    linarith
  rw [hrot]
  simp only [map_zero]
  rw [hzero]
  exact ne_of_lt hpos

end ThetLogos
