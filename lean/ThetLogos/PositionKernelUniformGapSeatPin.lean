import ThetLogos.AmplitudeKernelDynamicsSeatPin
import ThetLogos.DeltaFamilyPin

/-!
# Ledger 328 — position-dependent kernel / uniform gap
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledger 327 priced the amplitude-only road and killed it as a
source of spatial dynamics: clustering forces deterministic
amplitude. This brick takes the first genuinely
position-dependent step: the convex mix
`S_t = (1-t) • constantKernel + t • deltaAtZero`, a kernel with
a distinguished point. Priced exactly:

* Vacuum, permutation symmetry, orthogonal covariance at zero
  translation, and reflection positivity for `0 ≤ t ≤ 1` hold
  outright.
* At `t = 1/2` the family is NonGaussian outright on the bump
  witness, and distinct from both the constant kernel and the
  delta family.
* Kills: translation covariance fails at `t = 1/2` (the delta
  sits at zero and translation moves it), and clustering fails
  at `t = 1/2` (the separated value is eventually constant
  `u²/2`, not the factorized square). A distinguished point is
  exactly what covariance and clustering forbid.
* Uniform gap face: pointwise limits of families keep
  NonGaussianity under an eventual uniform Wick gap; the mix
  with `t_k → 1/2` has such a gap eventually, so its limit is
  NonGaussian. Without a uniform gap the defect can die:
  `1/(k+1)` admits no positive uniform lower bound.

FENCE ON ITS FACE: this is a two-component mix, not moments of
an interacting field, no mass gap, no continuum limit, NOT
continuum QFT/Yang–Mills/Clay. What is proved is the exact
price of the simplest position dependence and the uniform-gap
condition under which NonGaussianity survives a limit.
FRONTIER: a translation-covariant position-dependent kernel
(pairwise-distance dependence) satisfying OS axioms, uniform
clustering in a continuum limit, mass-gap seat.
-/
open MeasureTheory Filter Topology
namespace ThetLogos

/-- Position-dependent kernel family: convex mix of the constant
kernel with a delta at the zero tuple. The delta component is
the position dependence — a distinguished point. -/
noncomputable def positionKernelFamily (t : ℝ) :
    (n : ℕ) → SchwingerDist n :=
  fun n => ((1 - t : ℝ) : ℂ) • constantKernelFamily n
    + (t : ℂ) • deltaFamily n

theorem positionKernelFamily_apply (t : ℝ) (n : ℕ)
    (F : EucTest n) :
    positionKernelFamily t n F
      = ((1 - t : ℝ) : ℂ) * constantKernelFamily n F
        + (t : ℂ) * deltaFamily n F := by
  simp [positionKernelFamily, smul_eq_mul]

theorem positionKernelFamily_vacuum (t : ℝ) (f : EucTest 0) :
    positionKernelFamily t 0 f = f 0 := by
  rw [positionKernelFamily_apply, constantKernelFamily_vacuum,
    deltaFamily_vacuum]
  push_cast
  ring

theorem positionKernelFamily_symmetric (t : ℝ) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (F F' : EucTest n)
    (hF : ∀ x, F' x = F (fun p => x (σ p.1, p.2))) :
    positionKernelFamily t n F' = positionKernelFamily t n F := by
  rw [positionKernelFamily_apply, positionKernelFamily_apply,
    constantKernel_obligations_outright.symmetric n σ F F' hF,
    deltaFamily_symmetric n σ F F' hF]

theorem positionKernelFamily_orthogonalCovariant_zeroTranslation
    (t : ℝ) (n : ℕ) (R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (hR : IsOrthogonal R) (F F' : EucTest n)
    (hF : ∀ x, F' x = F (euclidMotion R 0 x)) :
    positionKernelFamily t n F' = positionKernelFamily t n F := by
  rw [positionKernelFamily_apply, positionKernelFamily_apply,
    constantKernel_obligations_outright.covariant n R hR 0 F F' hF,
    deltaFamily_orthogonalCovariant_zeroTranslation n R hR F F' hF]

theorem positionKernelFamily_reflectionPositive {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) (ns : Fin k → ℕ)
    (F : (i : Fin k) → EucTest (ns i))
    (hF : ∀ i, InPositiveTime (F i))
    (G : (i j : Fin k) → EucTest (ns i + ns j))
    (hG : ∀ i j (z : Fin (ns i + ns j) × Fin 4 → ℝ),
      G i j z = (starRingEnd ℂ) (F i (reflFirst z))
        * F j (secondBlock z)) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∑ i, ∑ j, positionKernelFamily t (ns i + ns j)
        (G i j)) = r := by
  obtain ⟨r₁, hr₁, h₁⟩ := constantKernel_reflectionPositive k ns F hF G hG
  obtain ⟨r₂, hr₂, h₂⟩ := deltaFamily_reflectionPositive k ns F hF G hG
  refine ⟨(1 - t) * r₁ + t * r₂,
    add_nonneg (mul_nonneg (by linarith) hr₁) (mul_nonneg ht0 hr₂), ?_⟩
  have hterm : ∀ i j, positionKernelFamily t (ns i + ns j) (G i j)
      = ((1 - t : ℝ) : ℂ)
          * constantKernelFamily (ns i + ns j) (G i j)
        + (t : ℂ) * deltaFamily (ns i + ns j) (G i j) :=
    fun i j => positionKernelFamily_apply t _ _
  rw [Finset.sum_congr rfl (fun i _ =>
    Finset.sum_congr rfl (fun j _ => hterm i j))]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h₁, h₂]
  push_cast
  ring

/-! ## Bump values -/

theorem bumpTest_zero_apply (n : ℕ) : bumpTest n 0 = 1 := by
  rw [bumpTest_apply]
  simp [bumpProd, bump1d_eq_one]

/-- The one-point bump integral, as a real number at least `16`:
the bump is `1` on the unit box of volume `16` and nonnegative. -/
theorem integral_bumpProd_one_ge :
    16 ≤ ∫ z : Fin 1 × Fin 4 → ℝ, bumpProd 1 z := by
  have hint : Integrable (bumpProd 1) :=
    (bumpProd_contDiff 1).continuous.integrable_of_hasCompactSupport
      (bumpProd_hasCompactSupport 1)
  have hbox : (∫ z in Set.pi Set.univ
        (fun _ : Fin 1 × Fin 4 => Set.Icc (-1 : ℝ) 1), bumpProd 1 z)
      = ∏ _p : Fin 1 × Fin 4, (2 : ℝ) := by
    rw [setIntegral_congr_fun
      (MeasurableSet.pi Set.countable_univ
        fun _ _ => measurableSet_Icc)
      (fun z hz => bumpProd_eq_one (fun p => by
        have := hz p (Set.mem_univ p)
        simpa [abs_le] using this))]
    rw [setIntegral_const, smul_eq_mul, mul_one]
    simp only [MeasureTheory.Measure.real,
      MeasureTheory.volume_pi_pi, Real.volume_Icc]
    norm_num [Finset.prod_const, Finset.card_univ]
  have hle : (∫ z in Set.pi Set.univ
        (fun _ : Fin 1 × Fin 4 => Set.Icc (-1 : ℝ) 1), bumpProd 1 z)
      ≤ ∫ z, bumpProd 1 z :=
    setIntegral_le_integral hint
      (Filter.Eventually.of_forall fun z => bumpProd_nonneg 1 z)
  rw [hbox] at hle
  refine le_trans ?_ hle
  norm_num [Finset.prod_const, Finset.card_univ]

theorem constantKernel_bumpTest_one_eq_ofReal :
    constantKernelFamily 1 (bumpTest 1)
      = ((∫ z : Fin 1 × Fin 4 → ℝ, bumpProd 1 z : ℝ) : ℂ) := by
  rw [constantKernelFamily_apply]
  calc (∫ z : Fin 1 × Fin 4 → ℝ, bumpTest 1 z)
      = ∫ z : Fin 1 × Fin 4 → ℝ, (bumpProd 1 z : ℂ) := by
        apply integral_congr_ae
        filter_upwards with z
        rw [bumpTest_apply]
    _ = ((∫ z, bumpProd 1 z : ℝ) : ℂ) := integral_ofReal

theorem positionKernelFamily_bump_one (t : ℝ) :
    positionKernelFamily t 1 (bumpTest 1)
      = ((1 - t : ℝ) : ℂ) * constantKernelFamily 1 (bumpTest 1)
        + t := by
  rw [positionKernelFamily_apply, deltaFamily_apply,
    bumpTest_zero_apply, mul_one]

theorem positionKernelFamily_bump_two (t : ℝ) :
    positionKernelFamily t 2 (bumpTest 2)
      = ((1 - t : ℝ) : ℂ)
          * (constantKernelFamily 1 (bumpTest 1)) ^ 2 + t := by
  rw [positionKernelFamily_apply, deltaFamily_apply,
    bumpTest_zero_apply, mul_one,
    constantKernel_wick_twoPoint (bumpTest 1) (bumpTest 2)
      bumpTest_twoPoint_factor]

theorem positionKernelFamily_bump_four (t : ℝ) :
    positionKernelFamily t 4 (bumpTest 4)
      = ((1 - t : ℝ) : ℂ)
          * (constantKernelFamily 1 (bumpTest 1)) ^ 4 + t := by
  rw [positionKernelFamily_apply, deltaFamily_apply,
    bumpTest_zero_apply, mul_one,
    constantKernel_wick_fourPoint (bumpTest 1) (bumpTest 4)
      bumpTest_fourPoint_factor]

/-- NonGaussianity at the half mix, outright on the bump
witness: with `U ≥ 16` the Wick defect is
`-(U⁴ + 6U² + 1)/4 ≠ 0`. -/
theorem positionKernelFamily_half_nonGaussian :
    NonGaussian (positionKernelFamily (1 / 2)) := by
  set U : ℝ := ∫ z : Fin 1 × Fin 4 → ℝ, bumpProd 1 z with hU
  have hU16 : 16 ≤ U := integral_bumpProd_one_ge
  refine ⟨bumpTest 1, bumpTest 2, bumpTest 4,
    bumpTest_twoPoint_factor, bumpTest_fourPoint_factor, ?_, ?_⟩
  · rw [positionKernelFamily_bump_two,
      constantKernel_bumpTest_one_eq_ofReal]
    have h : (((1 - (1 / 2 : ℝ) : ℝ) : ℂ) * (U : ℂ) ^ 2
        + ((1 / 2 : ℝ) : ℂ)) = (((U ^ 2 + 1) / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h]
    exact_mod_cast (by positivity : (0:ℝ) < (U ^ 2 + 1) / 2).ne'
  · rw [positionKernelFamily_bump_four,
      positionKernelFamily_bump_two,
      constantKernel_bumpTest_one_eq_ofReal]
    intro heq
    have hreal : (U ^ 4 + 1) / 2 = 3 * ((U ^ 2 + 1) / 2) ^ 2 := by
      have h1 : (((1 - (1 / 2 : ℝ) : ℝ) : ℂ) * (U : ℂ) ^ 4
          + ((1 / 2 : ℝ) : ℂ)) = (((U ^ 4 + 1) / 2 : ℝ) : ℂ) := by
        push_cast
        ring
      have h2 : (3 : ℂ) * (((1 - (1 / 2 : ℝ) : ℝ) : ℂ)
            * (U : ℂ) ^ 2 + ((1 / 2 : ℝ) : ℂ)) ^ 2
          = ((3 * ((U ^ 2 + 1) / 2) ^ 2 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [h1, h2] at heq
      exact_mod_cast heq
    nlinarith [sq_nonneg U, sq_nonneg (U ^ 2), hU16]

theorem positionKernelFamily_half_ne_constantKernel :
    positionKernelFamily (1 / 2) ≠ constantKernelFamily := by
  intro heq
  have h := congrFun (congrArg DFunLike.coe
    (congrFun heq 1)) (bumpTest 1)
  rw [positionKernelFamily_bump_one,
    constantKernel_bumpTest_one_eq_ofReal] at h
  set U : ℝ := ∫ z : Fin 1 × Fin 4 → ℝ, bumpProd 1 z with hU
  have hU16 : 16 ≤ U := integral_bumpProd_one_ge
  have hreal : (1 - (1 / 2 : ℝ)) * U + 1 / 2 = U := by
    have h1 : (((1 - (1 / 2 : ℝ) : ℝ) : ℂ) * (U : ℂ)
        + ((1 / 2 : ℝ) : ℂ))
        = (((1 - (1 / 2 : ℝ)) * U + 1 / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h1] at h
    exact_mod_cast h
  linarith

theorem positionKernelFamily_half_ne_deltaFamily :
    positionKernelFamily (1 / 2) ≠ deltaFamily := by
  intro heq
  have h := congrFun (congrArg DFunLike.coe
    (congrFun heq 1)) (bumpTest 1)
  rw [positionKernelFamily_bump_one,
    constantKernel_bumpTest_one_eq_ofReal, deltaFamily_apply,
    bumpTest_zero_apply] at h
  set U : ℝ := ∫ z : Fin 1 × Fin 4 → ℝ, bumpProd 1 z with hU
  have hU16 : 16 ≤ U := integral_bumpProd_one_ge
  have hreal : (1 - (1 / 2 : ℝ)) * U + 1 / 2 = 1 := by
    have h1 : (((1 - (1 / 2 : ℝ) : ℝ) : ℂ) * (U : ℂ)
        + ((1 / 2 : ℝ) : ℂ))
        = (((1 - (1 / 2 : ℝ)) * U + 1 / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h1] at h
    exact_mod_cast h
  linarith

/-! ## Shifted one-point bump: translation witness -/

/-- One-point bump with time coordinate shifted by `T`. -/
noncomputable def shiftedBump1Prod (T : ℝ)
    (z : Fin 1 × Fin 4 → ℝ) : ℝ :=
  ∏ p, bump1d (z p + if p.2 = 0 then T else 0)

theorem shiftedBump1Prod_contDiff (T : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (shiftedBump1Prod T) := by
  unfold shiftedBump1Prod
  apply contDiff_prod
  intro p _
  exact bump1d_contDiff.comp
    ((contDiff_apply ℝ ℝ p).add contDiff_const)

theorem shiftedBump1Prod_hasCompactSupport (T : ℝ) :
    HasCompactSupport (shiftedBump1Prod T) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (K := Set.pi Set.univ
      fun _ => Set.Icc (-(2 + |T|)) (2 + |T|))
    (isCompact_univ_pi fun _ => isCompact_Icc)
  intro z hz
  simp only [Function.mem_support, ne_eq] at hz
  by_contra hcon
  apply hz
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies,
      not_forall] at hcon
  obtain ⟨p, hp⟩ := hcon
  unfold shiftedBump1Prod
  apply Finset.prod_eq_zero (Finset.mem_univ p)
  apply bump1d_eq_zero
  have hshift : |(if p.2 = 0 then T else 0)| ≤ |T| := by
    by_cases h : p.2 = 0 <;> simp [h]
  rcases not_and_or.mp hp with h | h
  · have hz1 : z p < -(2 + |T|) := not_le.mp h
    have : z p + (if p.2 = 0 then T else 0) < -2 := by
      have hle := (abs_le.mp hshift).2
      linarith
    rw [abs_of_neg (by linarith)]
    linarith
  · have hz1 : 2 + |T| < z p := not_le.mp h
    have : 2 < z p + (if p.2 = 0 then T else 0) := by
      have hle := (abs_le.mp hshift).1
      linarith
    rw [abs_of_nonneg (by linarith)]
    linarith

noncomputable def shiftedBump1Test (T : ℝ) : EucTest 1 :=
  ((shiftedBump1Prod_hasCompactSupport T).comp_left
    (g := fun r : ℝ => (r : ℂ)) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (shiftedBump1Prod_contDiff T))

theorem shiftedBump1Test_apply (T : ℝ) (z : Fin 1 × Fin 4 → ℝ) :
    shiftedBump1Test T z = (shiftedBump1Prod T z : ℂ) := rfl

theorem shiftedBump1Test_eq_bump_euclidMotion (T : ℝ)
    (z : Fin 1 × Fin 4 → ℝ) :
    shiftedBump1Test T z
      = bumpTest 1 (euclidMotion LinearMap.id
          (fun c => if c = 0 then T else 0) z) := by
  rw [shiftedBump1Test_apply, bumpTest_apply]
  congr 1

theorem shiftedBump1Test_zero_of_ge {T : ℝ} (hT : 2 ≤ T) :
    shiftedBump1Test T 0 = 0 := by
  rw [shiftedBump1Test_apply]
  have : shiftedBump1Prod T 0 = 0 := by
    unfold shiftedBump1Prod
    apply Finset.prod_eq_zero
      (Finset.mem_univ ((0 : Fin 1), (0 : Fin 4)))
    simp only [Pi.zero_apply, zero_add, ↓reduceIte]
    apply bump1d_eq_zero
    rw [abs_of_nonneg (by linarith)]
    exact hT
  rw [this]
  simp

/-- Kill: translation covariance fails at the half mix. The
delta sits at zero; translating the bump by `3` in time moves
its mass off the delta while the constant part is invariant. -/
theorem positionKernelFamily_half_not_covariant :
    ¬ ∀ (n : ℕ) (R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)),
      IsOrthogonal R → ∀ (b : Fin 4 → ℝ) (F F' : EucTest n),
      (∀ x, F' x = F (euclidMotion R b x)) →
      positionKernelFamily (1 / 2) n F'
        = positionKernelFamily (1 / 2) n F := by
  intro hcov
  have hid : IsOrthogonal (LinearMap.id :
      (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) := by
    intro x y
    simp
  have h := hcov 1 LinearMap.id hid
    (fun c => if c = 0 then (3 : ℝ) else 0)
    (bumpTest 1) (shiftedBump1Test 3)
    (fun z => shiftedBump1Test_eq_bump_euclidMotion 3 z)
  rw [positionKernelFamily_apply, positionKernelFamily_apply,
    deltaFamily_apply, deltaFamily_apply,
    shiftedBump1Test_zero_of_ge (by norm_num : (2:ℝ) ≤ 3),
    bumpTest_zero_apply,
    constantKernel_obligations_outright.covariant 1 LinearMap.id hid
      (fun c => if c = 0 then (3 : ℝ) else 0)
      (bumpTest 1) (shiftedBump1Test 3)
      (fun z => shiftedBump1Test_eq_bump_euclidMotion 3 z)] at h
  simp at h

/-! ## Clustering kill -/

theorem positionKernelFamily_half_separated_value {T : ℝ}
    (hT : 2 ≤ T) :
    positionKernelFamily (1 / 2) 2 (shiftedBumpTest T)
      = ((1 / 2 : ℝ) : ℂ)
        * (constantKernelFamily 1 (bumpTest 1)) ^ 2 := by
  rw [positionKernelFamily_apply, constantKernel_shiftedBumpTest]
  have hdelta : deltaFamily 2 (shiftedBumpTest T) = 0 := by
    rw [deltaFamily_apply, shiftedBumpTest_apply]
    have : shiftedBumpProd T 0 = 0 := by
      unfold shiftedBumpProd
      apply Finset.prod_eq_zero
        (Finset.mem_univ ((1 : Fin 2), (0 : Fin 4)))
      simp only [Pi.zero_apply, zero_add, ↓reduceIte, if_true]
      apply bump1d_eq_zero
      rw [abs_of_nonneg (by linarith)]
      exact hT
    rw [this]
    simp
  rw [hdelta, mul_zero, add_zero]
  norm_num

/-- Kill: clustering fails at the half mix. The separated value
is eventually the constant `u²/2`, while the factorized target
is `((u+1)/2)²`, and `u ≥ 16` separates them. -/
theorem positionKernelFamily_half_not_clustering :
    ¬ Tendsto
      (fun T : ℝ =>
        positionKernelFamily (1 / 2) 2 (shiftedBumpTest T))
      atTop (nhds (positionKernelFamily (1 / 2) 1 (bumpTest 1)
        * positionKernelFamily (1 / 2) 1 (bumpTest 1))) := by
  intro hcl
  have hev : (fun T : ℝ =>
        positionKernelFamily (1 / 2) 2 (shiftedBumpTest T))
      =ᶠ[atTop] fun _ : ℝ => ((1 / 2 : ℝ) : ℂ)
          * (constantKernelFamily 1 (bumpTest 1)) ^ 2 :=
    Filter.eventually_atTop.mpr
      ⟨2, fun T hT => positionKernelFamily_half_separated_value hT⟩
  have hlim : Tendsto
      (fun T : ℝ =>
        positionKernelFamily (1 / 2) 2 (shiftedBumpTest T))
      atTop (nhds (((1 / 2 : ℝ) : ℂ)
        * (constantKernelFamily 1 (bumpTest 1)) ^ 2)) :=
    Tendsto.congr' hev.symm tendsto_const_nhds
  have heq := tendsto_nhds_unique hcl hlim
  rw [positionKernelFamily_bump_one,
    constantKernel_bumpTest_one_eq_ofReal] at heq
  set U : ℝ := ∫ z : Fin 1 × Fin 4 → ℝ, bumpProd 1 z with hU
  have hU16 : 16 ≤ U := integral_bumpProd_one_ge
  have hreal : ((U + 1) / 2) ^ 2 = U ^ 2 / 2 := by
    have h1 : (((1 - (1 / 2 : ℝ) : ℝ) : ℂ) * (U : ℂ)
          + ((1 / 2 : ℝ) : ℂ))
        * (((1 - (1 / 2 : ℝ) : ℝ) : ℂ) * (U : ℂ)
          + ((1 / 2 : ℝ) : ℂ))
        = ((((U + 1) / 2) ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    have h2 : (((1 / 2 : ℝ) : ℂ) * (U : ℂ) ^ 2)
        = ((U ^ 2 / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h1, h2] at heq
    exact_mod_cast heq
  nlinarith [sq_nonneg U, hU16]

/-! ## Uniform Wick gap face -/

theorem positionKernelFamily_tendsto {t : ℕ → ℝ} {t' : ℝ}
    (ht : Tendsto t atTop (nhds t')) (n : ℕ) (F : EucTest n) :
    Tendsto (fun k => positionKernelFamily (t k) n F)
      atTop (nhds (positionKernelFamily t' n F)) := by
  simp only [positionKernelFamily_apply]
  have h1 : Tendsto (fun k => ((1 - t k : ℝ) : ℂ))
      atTop (nhds ((1 - t' : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp
      (tendsto_const_nhds.sub ht)
  have h2 : Tendsto (fun k => (t k : ℂ)) atTop (nhds (t' : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ht
  exact (h1.mul tendsto_const_nhds).add
    (h2.mul tendsto_const_nhds)

/-- Wick defect of a family on a fixed witness tends to the
defect of the pointwise limit. -/
theorem wickDefect_tendsto_of_pointwise
    {S : ℕ → (n : ℕ) → SchwingerDist n}
    {S' : (n : ℕ) → SchwingerDist n}
    (hlim : ∀ (n : ℕ) (F : EucTest n),
      Tendsto (fun k => S k n F) atTop (nhds (S' n F)))
    (F₂ : EucTest 2) (F₄ : EucTest 4) :
    Tendsto (fun k => S k 4 F₄ - 3 * (S k 2 F₂) ^ 2)
      atTop (nhds (S' 4 F₄ - 3 * (S' 2 F₂) ^ 2)) :=
  (hlim 4 F₄).sub
    (tendsto_const_nhds.mul ((hlim 2 F₂).pow 2))

/-- NonGaussianity passes to a pointwise limit of families
(not only bundles) under an eventual uniform Wick gap. -/
theorem nonGaussian_of_uniform_gap_pointwise
    {S : ℕ → (n : ℕ) → SchwingerDist n}
    {S' : (n : ℕ) → SchwingerDist n}
    (hlim : ∀ (n : ℕ) (F : EucTest n),
      Tendsto (fun k => S k n F) atTop (nhds (S' n F)))
    (f : EucTest 1) (F₂ : EucTest 2) (F₄ : EucTest 4)
    (h₂ : ∀ z, F₂ z = f (fun p => z ((0 : Fin 2), p.2))
        * f (fun p => z ((1 : Fin 2), p.2)))
    (h₄ : ∀ z, F₄ z = f (fun p => z ((0 : Fin 4), p.2))
        * f (fun p => z ((1 : Fin 4), p.2))
        * f (fun p => z ((2 : Fin 4), p.2))
        * f (fun p => z ((3 : Fin 4), p.2)))
    (h2ne : S' 2 F₂ ≠ 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ᶠ k in atTop,
      δ ≤ ‖S k 4 F₄ - 3 * (S k 2 F₂) ^ 2‖) :
    NonGaussian S' := by
  refine ⟨f, F₂, F₄, h₂, h₄, h2ne, ?_⟩
  intro heq
  have htend := wickDefect_tendsto_of_pointwise hlim F₂ F₄
  rw [heq, sub_self] at htend
  have hnorm : Tendsto
      (fun k => ‖S k 4 F₄ - 3 * (S k 2 F₂) ^ 2‖)
      atTop (nhds 0) := by
    simpa using htend.norm
  have hle : δ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hnorm hgap
  linarith

/-- The mix approaching the half mix carries an eventual
uniform Wick gap on the bump witness. -/
theorem positionKernelFamily_eventual_uniform_gap
    {t : ℕ → ℝ} (ht : Tendsto t atTop (nhds (1 / 2))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop,
      δ ≤ ‖positionKernelFamily (t k) 4 (bumpTest 4)
        - 3 * (positionKernelFamily (t k) 2 (bumpTest 2)) ^ 2‖ := by
  have hdef : positionKernelFamily (1 / 2) 4 (bumpTest 4)
      - 3 * (positionKernelFamily (1 / 2) 2 (bumpTest 2)) ^ 2
      ≠ 0 := by
    have h := positionKernelFamily_half_nonGaussian
    obtain ⟨f, F₂, F₄, h₂, h₄, _h2ne, hne⟩ := h
    -- the bump witness is the one used in the proof above;
    -- recompute directly instead
    rw [positionKernelFamily_bump_four,
      positionKernelFamily_bump_two,
      constantKernel_bumpTest_one_eq_ofReal]
    set U : ℝ := ∫ z : Fin 1 × Fin 4 → ℝ, bumpProd 1 z with hU
    have hU16 : 16 ≤ U := integral_bumpProd_one_ge
    intro heq
    have hreal : (U ^ 4 + 1) / 2 - 3 * ((U ^ 2 + 1) / 2) ^ 2 = 0 := by
      have h1 : (((1 - (1 / 2 : ℝ) : ℝ) : ℂ) * (U : ℂ) ^ 4
            + ((1 / 2 : ℝ) : ℂ))
          - 3 * (((1 - (1 / 2 : ℝ) : ℝ) : ℂ) * (U : ℂ) ^ 2
            + ((1 / 2 : ℝ) : ℂ)) ^ 2
          = (((U ^ 4 + 1) / 2 - 3 * ((U ^ 2 + 1) / 2) ^ 2 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [h1] at heq
      exact_mod_cast heq
    nlinarith [sq_nonneg U, sq_nonneg (U ^ 2), hU16]
  have htend := wickDefect_tendsto_of_pointwise
    (S := fun k => positionKernelFamily (t k))
    (S' := positionKernelFamily (1 / 2))
    (fun n F => positionKernelFamily_tendsto ht n F)
    (bumpTest 2) (bumpTest 4)
  have hpos : 0 < ‖positionKernelFamily (1 / 2) 4 (bumpTest 4)
      - 3 * (positionKernelFamily (1 / 2) 2 (bumpTest 2)) ^ 2‖ :=
    norm_pos_iff.mpr hdef
  refine ⟨‖positionKernelFamily (1 / 2) 4 (bumpTest 4)
      - 3 * (positionKernelFamily (1 / 2) 2 (bumpTest 2)) ^ 2‖ / 2,
    by linarith, ?_⟩
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend
    (‖positionKernelFamily (1 / 2) 4 (bumpTest 4)
      - 3 * (positionKernelFamily (1 / 2) 2 (bumpTest 2)) ^ 2‖ / 2)
    (by linarith)
  refine Filter.eventually_atTop.mpr ⟨K, fun k hk => ?_⟩
  have hd := hK k hk
  have htri := norm_le_norm_add_norm_sub'
    (positionKernelFamily (1 / 2) 4 (bumpTest 4)
      - 3 * (positionKernelFamily (1 / 2) 2 (bumpTest 2)) ^ 2)
    (positionKernelFamily (t k) 4 (bumpTest 4)
      - 3 * (positionKernelFamily (t k) 2 (bumpTest 2)) ^ 2)
  rw [dist_eq_norm, norm_sub_rev] at hd
  linarith

/-- Limit of mixes approaching the half mix is NonGaussian,
via the eventual uniform gap. -/
theorem positionKernelFamily_limit_half_nonGaussian
    {t : ℕ → ℝ} (ht : Tendsto t atTop (nhds (1 / 2))) :
    NonGaussian (positionKernelFamily (1 / 2)) := by
  obtain ⟨δ, hδ, hgap⟩ :=
    positionKernelFamily_eventual_uniform_gap ht
  have h2ne : positionKernelFamily (1 / 2) 2 (bumpTest 2) ≠ 0 := by
    obtain ⟨f, F₂, F₄, h₂, h₄, h2ne, hne⟩ :=
      positionKernelFamily_half_nonGaussian
    -- recompute on the bump witness directly
    rw [positionKernelFamily_bump_two,
      constantKernel_bumpTest_one_eq_ofReal]
    set U : ℝ := ∫ z : Fin 1 × Fin 4 → ℝ, bumpProd 1 z with hU
    have h : (((1 - (1 / 2 : ℝ) : ℝ) : ℂ) * (U : ℂ) ^ 2
        + ((1 / 2 : ℝ) : ℂ)) = (((U ^ 2 + 1) / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h]
    exact_mod_cast (by positivity : (0:ℝ) < (U ^ 2 + 1) / 2).ne'
  exact nonGaussian_of_uniform_gap_pointwise
    (fun n F => positionKernelFamily_tendsto ht n F)
    (bumpTest 1) (bumpTest 2) (bumpTest 4)
    bumpTest_twoPoint_factor bumpTest_fourPoint_factor
    h2ne hδ hgap

/-- Kill: a defect sequence `1/(k+1)` admits no positive
uniform gap — uniformity is a real hypothesis, not a
formality. -/
theorem no_uniform_gap_one_div :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, δ ≤ 1 / ((k : ℝ) + 1) := by
  rintro ⟨δ, hδ, hall⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  have h := hall k
  linarith

end ThetLogos
