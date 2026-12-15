import ThetLogos.PositionKernelUniformGapSeatPin

/-!
# Ledger 329 — pairwise-distance covariant kernel
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledger 328 priced the distinguished point: the constant/delta
mix is NonGaussian and reflection positive, but translation
covariance and clustering die because the delta sits at zero.
This brick removes the distinguished point by averaging the
delta over its translation orbit: the pairwise-diagonal kernel
`S₀ = δ₀`, `Sₙ₊₁ F = ∫ a, F(a, …, a) da`. Its kernel is
supported exactly where every pairwise distance vanishes, and
the common position is integrated out, so no point is
distinguished. Priced exactly:

* Vacuum normalization, permutation symmetry, and full
  Euclidean covariance (orthogonal maps AND translations)
  hold outright — the covariance kill of ledger 328 is
  repaired by the orbit average.
* NonGaussianity holds outright on the bump witness:
  two-point `∫ g² ≥ 16`, four-point `∫ g⁴ ≤ ∫ g²`, Wick
  defect nonzero. Distinct from the delta family (two-point
  `1`), from the ledger-328 half mix (not covariant), and
  from the constant kernel (clusters).
* Kills: clustering fails — the separated two-point value is
  eventually `0`, not the factorized square `(∫ g)² ≥ 256`;
  reflection positivity fails — a vacuum/positive-time
  two-by-two witness has double sum `1 - 2∫ g ≤ -31 < 0`.
  Zero pairwise distance is too rigid: covariance is bought
  at the price of positivity and clustering.

FENCE ON ITS FACE: this is a diagonal-supported kernel, not
moments of an interacting field, no mass gap, no continuum
limit, NOT continuum QFT/Yang–Mills/Clay. What is proved is
the exact price of the extreme pairwise-distance kernel.
FRONTIER: a pairwise-distance kernel with reflection
positivity (free-field covariance type), uniform clustering
in a continuum limit, mass-gap seat non-degenerate.
-/
open MeasureTheory Filter Topology
namespace ThetLogos

/-- The diagonal embedding `a ↦ (a, …, a)` as a continuous
linear map. -/
noncomputable def diagCLM (n : ℕ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin n × Fin 4 → ℝ) :=
  ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj p.2

theorem diagCLM_apply (n : ℕ) (a : Fin 4 → ℝ) :
    diagCLM n a = constTuple a := rfl

/-- The diagonal embedding in positive degree is antilipschitz:
every coordinate of `a` appears in the tuple. -/
theorem constTuple_antilipschitz (n : ℕ) :
    AntilipschitzWith 1 (constTuple (n := n + 1)) := by
  intro x y
  have h : ‖x - y‖ ≤ ‖constTuple (n := n + 1) x
      - constTuple (n := n + 1) y‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro c
    have hc := norm_le_pi_norm
      (constTuple (n := n + 1) x - constTuple (n := n + 1) y)
      ((0 : Fin (n + 1)), c)
    simpa [constTuple, Pi.sub_apply] using hc
  have h2 : dist x y ≤ dist (constTuple (n := n + 1) x)
      (constTuple (n := n + 1) y) := by
    simpa [dist_eq_norm] using h
  simpa [edist_dist] using ENNReal.ofReal_le_ofReal h2

/-- The pairwise-diagonal kernel family: delta in degree `0`,
diagonal average `F ↦ ∫ a, F(a, …, a) da` in positive degree.
The delta of ledger 328 averaged over its translation orbit. -/
noncomputable def pairwiseDiagonalFamily :
    (n : ℕ) → SchwingerDist n
  | 0 => TemperedDistribution.delta 0
  | n + 1 =>
      (MeasureTheory.volume.toTemperedDistribution).comp
        (SchwartzMap.compCLMOfAntilipschitz ℂ (K := 1)
          (g := constTuple (n := n + 1))
          (diagCLM (n + 1)).hasTemperateGrowth
          (constTuple_antilipschitz n))

theorem pairwiseDiagonalFamily_vacuum (f : EucTest 0) :
    pairwiseDiagonalFamily 0 f = f 0 := rfl

theorem pairwiseDiagonalFamily_succ_apply (n : ℕ)
    (F : EucTest (n + 1)) :
    pairwiseDiagonalFamily (n + 1) F
      = ∫ a : Fin 4 → ℝ, F (constTuple a) := rfl

/-- On the diagonal every pairwise squared distance vanishes:
the kernel is supported at zero pairwise distance. -/
theorem constTuple_pairwise_sqdist_zero (n : ℕ)
    (a : Fin 4 → ℝ) (i j : Fin n) :
    (∑ c, (constTuple a (i, c) - constTuple a (j, c)) ^ 2) = 0 := by
  simp [constTuple]

theorem pairwiseDiagonalFamily_symmetric (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (F F' : EucTest n)
    (hF : ∀ x, F' x = F (fun p => x (σ p.1, p.2))) :
    pairwiseDiagonalFamily n F' = pairwiseDiagonalFamily n F := by
  cases n with
  | zero =>
    show F' 0 = F 0
    rw [hF 0]
    congr 1
  | succ n =>
    rw [pairwiseDiagonalFamily_succ_apply,
      pairwiseDiagonalFamily_succ_apply]
    apply integral_congr_ae
    filter_upwards with a
    rw [hF (constTuple a)]
    congr 1

/-- Orthogonal integral invariance on `ℝ⁴`, outright: an
orthogonal map has `|det| = 1`. -/
theorem integral_orthogonal_apply
    {R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)} (hR : IsOrthogonal R)
    (Φ : (Fin 4 → ℝ) → ℂ) :
    (∫ a, Φ (R a)) = ∫ a, Φ a := by
  have hdet := abs_det_eq_one_of_preserves_dot hR
  have hne : LinearMap.det R ≠ 0 := by
    intro h0; rw [h0] at hdet; norm_num at hdet
  have hmap : Measure.map R volume = volume := by
    rw [MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
      volume hne]
    have h1 : |(LinearMap.det R)⁻¹| = 1 := by
      rw [abs_inv, hdet, inv_one]
    rw [h1]
    simp
  have hcont : Continuous R :=
    LinearMap.continuous_of_finiteDimensional _
  let e := (R.equivOfDetNeZero hne).toContinuousLinearEquiv
    |>.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume :=
    ⟨e.measurable, by
      rw [show ⇑e = R from rfl]; exact hmap⟩
  exact hmp.integral_comp' Φ

theorem euclidMotion_constTuple (n : ℕ)
    (R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (b a : Fin 4 → ℝ) :
    euclidMotion (n := n) R b (constTuple a)
      = constTuple (R a + b) := rfl

/-- Full Euclidean covariance, outright: orthogonal maps and
translations both act on the common position, which is
integrated out. The ledger-328 covariance kill is repaired. -/
theorem pairwiseDiagonalFamily_covariant (n : ℕ)
    (R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (hR : IsOrthogonal R)
    (b : Fin 4 → ℝ) (F F' : EucTest n)
    (hF : ∀ x, F' x = F (euclidMotion R b x)) :
    pairwiseDiagonalFamily n F' = pairwiseDiagonalFamily n F := by
  cases n with
  | zero =>
    show F' 0 = F 0
    rw [hF 0]
    congr 1
    funext p
    exact p.1.elim0
  | succ n =>
    rw [pairwiseDiagonalFamily_succ_apply,
      pairwiseDiagonalFamily_succ_apply]
    calc (∫ a : Fin 4 → ℝ, F' (constTuple a))
        = ∫ a : Fin 4 → ℝ, F (constTuple (R a + b)) := by
          apply integral_congr_ae
          filter_upwards with a
          rw [hF (constTuple a), euclidMotion_constTuple]
      _ = ∫ a : Fin 4 → ℝ, F (constTuple (a + b)) :=
          integral_orthogonal_apply hR
            (fun y => F (constTuple (y + b)))
      _ = ∫ a : Fin 4 → ℝ, F (constTuple a) :=
          integral_add_right_eq_self
            (fun y => F (constTuple y)) b

/-! ## Diagonal bump values -/

theorem bump1d_le_one (t : ℝ) : bump1d t ≤ 1 := by
  unfold bump1d
  calc Real.smoothTransition (2 - t)
        * Real.smoothTransition (2 + t)
      ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _)
        (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem bump1d_neg (t : ℝ) : bump1d (-t) = bump1d t := by
  unfold bump1d
  ring_nf

/-- The one-point bump read on the diagonal: `g a = ∏ c,
bump1d (a c)`. -/
noncomputable def diagBump (a : Fin 4 → ℝ) : ℝ :=
  ∏ c, bump1d (a c)

theorem diagBump_nonneg (a : Fin 4 → ℝ) : 0 ≤ diagBump a :=
  Finset.prod_nonneg fun _c _ => bump1d_nonneg _

theorem diagBump_le_one (a : Fin 4 → ℝ) : diagBump a ≤ 1 :=
  Finset.prod_le_one₀ (fun _c _ => bump1d_nonneg _)
    (fun _c _ => bump1d_le_one _)

theorem diagBump_eq_one {a : Fin 4 → ℝ}
    (ha : ∀ c, |a c| ≤ 1) : diagBump a = 1 :=
  Finset.prod_eq_one fun c _ => bump1d_eq_one (ha c)

theorem diagBump_contDiff :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) diagBump := by
  unfold diagBump
  apply contDiff_prod
  intro c _
  exact bump1d_contDiff.comp (contDiff_apply ℝ ℝ c)

theorem diagBump_hasCompactSupport :
    HasCompactSupport diagBump := by
  apply HasCompactSupport.of_support_subset_isCompact
    (K := Set.pi Set.univ fun _ => Set.Icc (-2 : ℝ) 2)
    (isCompact_univ_pi fun _ => isCompact_Icc)
  intro a ha
  simp only [Function.mem_support, ne_eq] at ha
  by_contra hcon
  apply ha
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies,
      not_forall] at hcon
  obtain ⟨c, hc⟩ := hcon
  unfold diagBump
  apply Finset.prod_eq_zero (Finset.mem_univ c)
  apply bump1d_eq_zero
  rcases not_and_or.mp hc with h | h
  · rw [abs_of_neg (by linarith : a c < 0)]; linarith [not_le.mp h]
  · rw [abs_of_nonneg (by linarith : 0 ≤ a c)]; linarith [not_le.mp h]

theorem integrable_diagBump_pow {k : ℕ} (hk : k ≠ 0) :
    Integrable (fun a => diagBump a ^ k) :=
  ((diagBump_contDiff.pow k).continuous).integrable_of_hasCompactSupport
    (diagBump_hasCompactSupport.comp_left
      (g := fun r : ℝ => r ^ k) (by simp [hk]))

/-- The diagonal two-point bump value is at least `16`: the
bump is `1` on the unit box of volume `16`. -/
theorem integral_diagBump_sq_ge :
    16 ≤ ∫ a : Fin 4 → ℝ, diagBump a ^ 2 := by
  have hbox : (∫ a in Set.pi Set.univ
        (fun _ : Fin 4 => Set.Icc (-1 : ℝ) 1), diagBump a ^ 2)
      = ∏ _c : Fin 4, (2 : ℝ) := by
    rw [setIntegral_congr_fun
      (MeasurableSet.pi Set.countable_univ
        fun _ _ => measurableSet_Icc)
      (fun a ha => show diagBump a ^ 2 = 1 from by
        have h1 : diagBump a = 1 := diagBump_eq_one (fun c => by
          have := ha c (Set.mem_univ c)
          simpa [abs_le] using this)
        rw [h1]
        norm_num)]
    rw [setIntegral_const, smul_eq_mul, mul_one]
    simp only [MeasureTheory.Measure.real,
      MeasureTheory.volume_pi_pi, Real.volume_Icc]
    norm_num [Finset.prod_const, Finset.card_univ]
  have hle : (∫ a in Set.pi Set.univ
        (fun _ : Fin 4 => Set.Icc (-1 : ℝ) 1), diagBump a ^ 2)
      ≤ ∫ a, diagBump a ^ 2 :=
    setIntegral_le_integral (integrable_diagBump_pow (by norm_num : (2:ℕ) ≠ 0))
      (Filter.Eventually.of_forall fun a => by positivity)
  rw [hbox] at hle
  refine le_trans ?_ hle
  norm_num [Finset.prod_const, Finset.card_univ]

theorem integral_diagBump_ge :
    16 ≤ ∫ a : Fin 4 → ℝ, diagBump a := by
  refine le_trans integral_diagBump_sq_ge ?_
  apply integral_mono_ae (integrable_diagBump_pow (by norm_num : (2:ℕ) ≠ 0))
    (by simpa using integrable_diagBump_pow (by norm_num : (1:ℕ) ≠ 0))
  filter_upwards with a
  have h0 := diagBump_nonneg a
  have h1 := diagBump_le_one a
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]

theorem bumpProd_constTuple (n : ℕ) (a : Fin 4 → ℝ) :
    bumpProd n (constTuple a) = diagBump a ^ n := by
  unfold bumpProd diagBump constTuple
  rw [Fintype.prod_prod_type]
  simp [Finset.prod_const, Finset.card_univ]

theorem pairwiseDiagonalFamily_bump_pow (n : ℕ) :
    pairwiseDiagonalFamily (n + 1) (bumpTest (n + 1))
      = ((∫ a : Fin 4 → ℝ, diagBump a ^ (n + 1) : ℝ) : ℂ) := by
  rw [pairwiseDiagonalFamily_succ_apply]
  calc (∫ a : Fin 4 → ℝ, bumpTest (n + 1) (constTuple a))
      = ∫ a : Fin 4 → ℝ, ((diagBump a ^ (n + 1) : ℝ) : ℂ) := by
        apply integral_congr_ae
        filter_upwards with a
        rw [bumpTest_apply, bumpProd_constTuple]
    _ = ((∫ a : Fin 4 → ℝ, diagBump a ^ (n + 1) : ℝ) : ℂ) :=
        integral_ofReal

theorem pairwiseDiagonalFamily_bump_one :
    pairwiseDiagonalFamily 1 (bumpTest 1)
      = ((∫ a : Fin 4 → ℝ, diagBump a : ℝ) : ℂ) := by
  have h := pairwiseDiagonalFamily_bump_pow 0
  simpa using h

theorem pairwiseDiagonalFamily_bump_two :
    pairwiseDiagonalFamily 2 (bumpTest 2)
      = ((∫ a : Fin 4 → ℝ, diagBump a ^ 2 : ℝ) : ℂ) :=
  pairwiseDiagonalFamily_bump_pow 1

theorem pairwiseDiagonalFamily_bump_four :
    pairwiseDiagonalFamily 4 (bumpTest 4)
      = ((∫ a : Fin 4 → ℝ, diagBump a ^ 4 : ℝ) : ℂ) :=
  pairwiseDiagonalFamily_bump_pow 3

/-- NonGaussianity outright on the bump witness: with
`V = ∫ g² ≥ 16` and `∫ g⁴ ≤ V`, the Wick defect
`∫ g⁴ - 3V² ≤ V - 3V² < 0`. -/
theorem pairwiseDiagonalFamily_nonGaussian :
    NonGaussian pairwiseDiagonalFamily := by
  refine ⟨bumpTest 1, bumpTest 2, bumpTest 4,
    bumpTest_twoPoint_factor, bumpTest_fourPoint_factor, ?_, ?_⟩
  · rw [pairwiseDiagonalFamily_bump_two]
    exact_mod_cast integral_diagBump_sq_ge.trans_lt'
      (by norm_num : (0:ℝ) < 16) |>.ne'
  · rw [pairwiseDiagonalFamily_bump_four,
      pairwiseDiagonalFamily_bump_two]
    intro heq
    have hreal : (∫ a : Fin 4 → ℝ, diagBump a ^ 4)
        = 3 * (∫ a : Fin 4 → ℝ, diagBump a ^ 2) ^ 2 := by
      have h2 : (3 : ℂ)
          * ((∫ a : Fin 4 → ℝ, diagBump a ^ 2 : ℝ) : ℂ) ^ 2
          = ((3 * (∫ a : Fin 4 → ℝ, diagBump a ^ 2) ^ 2 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [h2] at heq
      exact_mod_cast heq
    have hle : (∫ a : Fin 4 → ℝ, diagBump a ^ 4)
        ≤ ∫ a : Fin 4 → ℝ, diagBump a ^ 2 := by
      apply integral_mono_ae (integrable_diagBump_pow (by norm_num : (4:ℕ) ≠ 0))
        (integrable_diagBump_pow (by norm_num : (2:ℕ) ≠ 0))
      filter_upwards with a
      have h0 := diagBump_nonneg a
      have h1 := diagBump_le_one a
      nlinarith [sq_nonneg (diagBump a), h0, h1,
        mul_nonneg h0 (sub_nonneg.mpr h1)]
    have hV := integral_diagBump_sq_ge
    nlinarith [hreal, hle, hV]

theorem pairwiseDiagonalFamily_ne_deltaFamily :
    pairwiseDiagonalFamily ≠ deltaFamily := by
  intro heq
  have h := congrFun (congrArg DFunLike.coe
    (congrFun heq 2)) (bumpTest 2)
  rw [pairwiseDiagonalFamily_bump_two, deltaFamily_apply,
    bumpTest_zero_apply] at h
  have hreal : (∫ a : Fin 4 → ℝ, diagBump a ^ 2) = 1 := by
    exact_mod_cast h
  have hV := integral_diagBump_sq_ge
  linarith

theorem pairwiseDiagonalFamily_ne_positionKernel_half :
    pairwiseDiagonalFamily ≠ positionKernelFamily (1 / 2) := by
  intro heq
  apply positionKernelFamily_half_not_covariant
  intro n R hR b F F' hF
  rw [← heq]
  exact pairwiseDiagonalFamily_covariant n R hR b F F' hF

/-! ## Shifted product bump: clustering and positivity witnesses -/

/-- Coordinate-product bump with per-coordinate shifts. -/
noncomputable def shiftedProdBump {n : ℕ}
    (s : Fin n × Fin 4 → ℝ) (z : Fin n × Fin 4 → ℝ) : ℝ :=
  ∏ p, bump1d (z p + s p)

theorem shiftedProdBump_contDiff {n : ℕ}
    (s : Fin n × Fin 4 → ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (shiftedProdBump s) := by
  unfold shiftedProdBump
  apply contDiff_prod
  intro p _
  exact bump1d_contDiff.comp
    ((contDiff_apply ℝ ℝ p).add contDiff_const)

theorem shiftedProdBump_hasCompactSupport {n : ℕ}
    (s : Fin n × Fin 4 → ℝ) :
    HasCompactSupport (shiftedProdBump s) := by
  set M : ℝ := ∑ p, |s p| with hM
  apply HasCompactSupport.of_support_subset_isCompact
    (K := Set.pi Set.univ fun _ => Set.Icc (-(2 + M)) (2 + M))
    (isCompact_univ_pi fun _ => isCompact_Icc)
  intro z hz
  simp only [Function.mem_support, ne_eq] at hz
  by_contra hcon
  apply hz
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies,
      not_forall] at hcon
  obtain ⟨p, hp⟩ := hcon
  unfold shiftedProdBump
  apply Finset.prod_eq_zero (Finset.mem_univ p)
  apply bump1d_eq_zero
  have hshift : |s p| ≤ M :=
    Finset.single_le_sum (fun q _ => abs_nonneg (s q))
      (Finset.mem_univ p)
  rcases not_and_or.mp hp with h | h
  · have hz1 : z p < -(2 + M) := not_le.mp h
    have : z p + s p < -2 := by
      have hle := (abs_le.mp hshift).2
      linarith
    rw [abs_of_neg (by linarith)]
    linarith
  · have hz1 : 2 + M < z p := not_le.mp h
    have : 2 < z p + s p := by
      have hle := (abs_le.mp hshift).1
      linarith
    rw [abs_of_nonneg (by linarith)]
    linarith

noncomputable def shiftedProdTest {n : ℕ}
    (s : Fin n × Fin 4 → ℝ) : EucTest n :=
  ((shiftedProdBump_hasCompactSupport s).comp_left
    (g := fun r : ℝ => (r : ℂ)) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (shiftedProdBump_contDiff s))

theorem shiftedProdTest_apply {n : ℕ}
    (s : Fin n × Fin 4 → ℝ) (z : Fin n × Fin 4 → ℝ) :
    shiftedProdTest s z = (shiftedProdBump s z : ℂ) := rfl

/-- Kill face: the separated two-point diagonal value is
eventually zero — on the diagonal the two points coincide, so
separation `T ≥ 4` pushes one bump factor off support. -/
theorem pairwiseDiagonalFamily_shiftedBumpTest_eq_zero_of_ge
    {T : ℝ} (hT : 4 ≤ T) :
    pairwiseDiagonalFamily 2 (shiftedBumpTest T) = 0 := by
  have h := pairwiseDiagonalFamily_succ_apply 1 (shiftedBumpTest T)
  rw [h]
  apply integral_eq_zero_of_ae
  filter_upwards with a
  rw [shiftedBumpTest_apply]
  have hprod : shiftedBumpProd T (constTuple a) = 0 := by
    unfold shiftedBumpProd
    by_cases ha : 2 ≤ |a 0|
    · apply Finset.prod_eq_zero
        (Finset.mem_univ ((0 : Fin 2), (0 : Fin 4)))
      have hne : ((0 : Fin 2), (0 : Fin 4))
          ≠ ((1 : Fin 2), (0 : Fin 4)) := by decide
      simp only [constTuple, hne, ↓reduceIte, add_zero]
      exact bump1d_eq_zero ha
    · apply Finset.prod_eq_zero
        (Finset.mem_univ ((1 : Fin 2), (0 : Fin 4)))
      simp only [constTuple, ↓reduceIte]
      apply bump1d_eq_zero
      have ha0 : -2 < a 0 := by
        have := not_le.mp ha
        rw [abs_lt] at this
        exact this.1
      rw [abs_of_nonneg (by linarith)]
      linarith
  rw [hprod]
  simp

/-- Kill: clustering fails. The separated value is eventually
`0`, while the factorized target is `(∫ g)² ≥ 256`. -/
theorem pairwiseDiagonalFamily_not_clustering :
    ¬ Tendsto
      (fun T : ℝ =>
        pairwiseDiagonalFamily 2 (shiftedBumpTest T))
      atTop (nhds (pairwiseDiagonalFamily 1 (bumpTest 1)
        * pairwiseDiagonalFamily 1 (bumpTest 1))) := by
  intro hcl
  have hev : (fun T : ℝ =>
        pairwiseDiagonalFamily 2 (shiftedBumpTest T))
      =ᶠ[atTop] fun _ : ℝ => (0 : ℂ) :=
    Filter.eventually_atTop.mpr
      ⟨4, fun T hT =>
        pairwiseDiagonalFamily_shiftedBumpTest_eq_zero_of_ge hT⟩
  have hlim : Tendsto
      (fun T : ℝ =>
        pairwiseDiagonalFamily 2 (shiftedBumpTest T))
      atTop (nhds 0) :=
    Tendsto.congr' hev.symm tendsto_const_nhds
  have heq := tendsto_nhds_unique hcl hlim
  rw [pairwiseDiagonalFamily_bump_one] at heq
  have hreal : (∫ a : Fin 4 → ℝ, diagBump a) ^ 2 = 0 := by
    have h1 : ((∫ a : Fin 4 → ℝ, diagBump a : ℝ) : ℂ)
        * ((∫ a : Fin 4 → ℝ, diagBump a : ℝ) : ℂ)
        = (((∫ a : Fin 4 → ℝ, diagBump a) ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h1] at heq
    exact_mod_cast heq
  have hU := integral_diagBump_ge
  nlinarith [hreal, hU]

theorem pairwiseDiagonalFamily_ne_constantKernel :
    pairwiseDiagonalFamily ≠ constantKernelFamily := by
  intro heq
  apply pairwiseDiagonalFamily_not_clustering
  have h := constantKernel_clustering 1 1 (bumpTest 1)
    (bumpTest 1) shiftedBumpTest
    (fun T z => shiftedBumpTest_factor T z)
  rw [← heq] at h
  exact h

/-! ## Reflection positivity kill -/

theorem integral_shiftedBump1Test_constTuple (T : ℝ) :
    (∫ a : Fin 4 → ℝ, shiftedBump1Test T (constTuple a))
      = ((∫ a : Fin 4 → ℝ, diagBump a : ℝ) : ℂ) := by
  calc (∫ a : Fin 4 → ℝ, shiftedBump1Test T (constTuple a))
      = ∫ a : Fin 4 → ℝ,
          ((diagBump (a + fun c => if c = 0 then T else 0) : ℝ) : ℂ) := by
        apply integral_congr_ae
        filter_upwards with a
        rw [shiftedBump1Test_apply]
        congr 1
    _ = ((∫ a : Fin 4 → ℝ,
          diagBump (a + fun c => if c = 0 then T else 0) : ℝ) : ℂ) :=
        integral_ofReal
    _ = ((∫ a : Fin 4 → ℝ, diagBump a : ℝ) : ℂ) := by
        congr 1
        exact integral_add_right_eq_self diagBump _

/-- Kill: reflection positivity fails. Witness: vacuum degree
`0` with value `1`, and a positive-time one-point function
with diagonal integral `-∫ g ≤ -16`. The double sum is
`1 - 2∫ g ≤ -31 < 0`. -/
theorem pairwiseDiagonalFamily_not_reflectionPositive :
    ¬ ∀ (k : ℕ) (ns : Fin k → ℕ)
      (F : (i : Fin k) → EucTest (ns i)),
      (∀ i, InPositiveTime (F i)) →
      ∀ (G : (i j : Fin k) → EucTest (ns i + ns j)),
      (∀ i j (z : Fin (ns i + ns j) × Fin 4 → ℝ),
        G i j z = (starRingEnd ℂ) (F i (reflFirst z))
          * F j (secondBlock z)) →
      ∃ r : ℝ, 0 ≤ r ∧
        (∑ i, ∑ j, pairwiseDiagonalFamily (ns i + ns j)
          (G i j)) = r := by
  intro hrp
  -- The positive-time witness and its reflected partner.
  set F₁ : EucTest 1 := (-1 : ℂ) • shiftedBump1Test (-3) with hF₁
  set G₁₀ : EucTest 1 := (-1 : ℂ) • shiftedBump1Test 3 with hG₁₀
  set s : Fin 2 × Fin 4 → ℝ := fun p =>
    if p = ((0 : Fin 2), (0 : Fin 4)) then 3
    else if p = ((1 : Fin 2), (0 : Fin 4)) then -3 else 0 with hs
  set Fw : (i : Fin 2) → EucTest (i.val) :=
    Fin.cons (α := fun i => EucTest (i.val)) (bumpTest 0)
      (Fin.cons (α := fun i : Fin 1 => EucTest (i.succ.val))
        F₁ (fun i : Fin 0 => i.elim0)) with hFw
  set Gw : (i j : Fin 2) → EucTest (i.val + j.val) :=
    Fin.cons
      (α := fun i => (j : Fin 2) → EucTest (i.val + j.val))
      (Fin.cons (α := fun j => EucTest ((0 : Fin 2).val + j.val))
        (bumpTest 0)
        (Fin.cons
          (α := fun j : Fin 1 =>
            EucTest ((0 : Fin 2).val + j.succ.val))
          F₁ (fun i : Fin 0 => i.elim0)))
      (Fin.cons
        (α := fun i : Fin 1 =>
          (j : Fin 2) → EucTest (i.succ.val + j.val))
        (Fin.cons
          (α := fun j => EucTest ((1 : Fin 2).val + j.val))
          G₁₀
          (Fin.cons
            (α := fun j : Fin 1 =>
              EucTest ((1 : Fin 2).val + j.succ.val))
            (shiftedProdTest s) (fun i : Fin 0 => i.elim0)))
        (fun i : Fin 0 => i.elim0)) with hGw
  have hfactor11 : ∀ z : Fin 2 × Fin 4 → ℝ,
      shiftedProdTest s z
        = (starRingEnd ℂ) (F₁ (reflFirst (n := 1) (m := 1) z))
          * F₁ (secondBlock (n := 1) (m := 1) z) := by
    intro z
    rw [shiftedProdTest_apply, hF₁]
    simp only [smul_apply, smul_eq_mul, map_mul]
    rw [shiftedBump1Test_apply, shiftedBump1Test_apply,
      Complex.conj_ofReal]
    have hsign : (starRingEnd ℂ) (-1 : ℂ)
        * ((shiftedBump1Prod (-3)
            (reflFirst (n := 1) (m := 1) z) : ℝ) : ℂ)
        * (-1 * ((shiftedBump1Prod (-3)
            (secondBlock (n := 1) (m := 1) z) : ℝ) : ℂ))
        = ((shiftedBump1Prod (-3) (reflFirst (n := 1) (m := 1) z)
            * shiftedBump1Prod (-3)
              (secondBlock (n := 1) (m := 1) z) : ℝ) : ℂ) := by
      simp only [map_neg, map_one]
      push_cast
      ring
    rw [hsign]
    congr 1
    unfold shiftedProdBump shiftedBump1Prod reflFirst
      firstBlock secondBlock
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type,
      Fintype.prod_prod_type, Fin.prod_univ_two,
      Fin.prod_univ_one, Fin.prod_univ_one]
    congr 1
    · apply Finset.prod_congr rfl
      intro c _
      by_cases hc : c = 0
      · subst hc
        simp only [hs, ↓reduceIte]
        have h : bump1d (-z ((0 : Fin 2), (0 : Fin 4)) + -3)
            = bump1d (z ((0 : Fin 2), (0 : Fin 4)) + 3) := by
          have := bump1d_neg
            (z ((0 : Fin 2), (0 : Fin 4)) + 3)
          convert this using 2
          ring
        show bump1d (z ((0 : Fin 2), (0 : Fin 4)) + 3)
            = bump1d (-z ((0 : Fin 2), (0 : Fin 4)) + -3)
        exact h.symm
      · simp [hs, hc]
  obtain ⟨r, hr0, hr⟩ := hrp 2 (fun i => i.val) Fw
    (by
      intro i
      fin_cases i
      · change InPositiveTime (Fw 0)
        simp only [hFw, Fin.cons_zero]
        intro x _ j
        exact j.elim0
      · change InPositiveTime (Fw 1)
        simp only [hFw, Fin.cons_one]
        intro x hx j
        by_contra hle
        push Not at hle
        apply hx
        rw [hF₁]
        have hprod : shiftedBump1Prod (-3) x = 0 := by
          unfold shiftedBump1Prod
          apply Finset.prod_eq_zero
            (Finset.mem_univ (j, (0 : Fin 4)))
          show bump1d (x (j, (0 : Fin 4)) + -3) = 0
          apply bump1d_eq_zero
          rw [abs_of_nonpos (by linarith)]
          linarith
        show (-1 : ℂ)
            * ((shiftedBump1Prod (-3) x : ℝ) : ℂ) = 0
        rw [hprod]
        norm_num)
    Gw
    (by
      intro i j z
      fin_cases i <;> fin_cases j
      · change Gw 0 0 z
          = (starRingEnd ℂ) (Fw 0 (reflFirst z))
            * Fw 0 (secondBlock z)
        simp only [hFw, hGw, Fin.cons_zero]
        simp [bumpTest_apply, bumpProd]
      · change Gw 0 1 z
          = (starRingEnd ℂ) (Fw 0 (reflFirst z))
            * Fw 1 (secondBlock z)
        simp only [hFw, hGw, Fin.cons_zero, Fin.cons_one]
        have hsec : secondBlock (n := 0) (m := 1) z = z := by
          funext p
          simp [secondBlock]
        rw [hsec]
        simp [bumpTest_apply, bumpProd]
      · change Gw 1 0 z
          = (starRingEnd ℂ) (Fw 1 (reflFirst z))
            * Fw 0 (secondBlock z)
        simp only [hFw, hGw, Fin.cons_zero, Fin.cons_one]
        have hF0 : bumpTest 0 (secondBlock (n := 1) (m := 0) z)
            = 1 := by
          rw [bumpTest_apply]
          simp [bumpProd]
        rw [hF0, mul_one, hG₁₀, hF₁]
        simp only [smul_apply, smul_eq_mul]
        rw [map_mul]
        congr 1
        · simp
        · rw [shiftedBump1Test_apply, shiftedBump1Test_apply,
            Complex.conj_ofReal]
          congr 1
          unfold shiftedBump1Prod reflFirst firstBlock
          rw [Fintype.prod_prod_type, Fintype.prod_prod_type,
            Fin.prod_univ_one, Fin.prod_univ_one]
          apply Finset.prod_congr rfl
          intro c _
          by_cases hc : c = 0
          · subst hc
            simp only [↓reduceIte, Fin.castAdd_zero]
            have h : bump1d (-z ((0 : Fin 1), (0 : Fin 4)) + -3)
                = bump1d (z ((0 : Fin 1), (0 : Fin 4)) + 3) := by
              have := bump1d_neg
                (z ((0 : Fin 1), (0 : Fin 4)) + 3)
              convert this using 2
              ring
            exact h.symm
          · simp [hc]
      · change Gw 1 1 z
          = (starRingEnd ℂ) (Fw 1 (reflFirst z))
            * Fw 1 (secondBlock z)
        simp only [hFw, hGw, Fin.cons_zero, Fin.cons_one]
        exact hfactor11 z)
  -- Evaluate the double sum.
  rw [Fin.sum_univ_two] at hr
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hr
  simp only [hGw, Fin.cons_zero, Fin.cons_one] at hr
  have h00 : pairwiseDiagonalFamily (0 + 0) (bumpTest 0) = 1 := by
    show pairwiseDiagonalFamily 0 (bumpTest 0) = 1
    rw [pairwiseDiagonalFamily_vacuum, bumpTest_zero_apply]
  have h01 : pairwiseDiagonalFamily (0 + 1) F₁
      = -((∫ a : Fin 4 → ℝ, diagBump a : ℝ) : ℂ) := by
    show pairwiseDiagonalFamily 1 F₁ = _
    have h := pairwiseDiagonalFamily_succ_apply 0 F₁
    rw [h, hF₁]
    simp only [smul_apply, smul_eq_mul]
    rw [integral_const_mul,
      integral_shiftedBump1Test_constTuple]
    simp
  have h10 : pairwiseDiagonalFamily (1 + 0) G₁₀
      = -((∫ a : Fin 4 → ℝ, diagBump a : ℝ) : ℂ) := by
    show pairwiseDiagonalFamily 1 G₁₀ = _
    have h := pairwiseDiagonalFamily_succ_apply 0 G₁₀
    rw [h, hG₁₀]
    simp only [smul_apply, smul_eq_mul]
    rw [integral_const_mul,
      integral_shiftedBump1Test_constTuple]
    simp
  have h11 : pairwiseDiagonalFamily (1 + 1) (shiftedProdTest s)
      = 0 := by
    have h := pairwiseDiagonalFamily_succ_apply 1
      (shiftedProdTest s)
    rw [h]
    apply integral_eq_zero_of_ae
    filter_upwards with a
    rw [shiftedProdTest_apply]
    have hprod : shiftedProdBump s (constTuple a) = 0 := by
      unfold shiftedProdBump
      by_cases ha : 2 ≤ |a 0 + 3|
      · apply Finset.prod_eq_zero
          (Finset.mem_univ ((0 : Fin 2), (0 : Fin 4)))
        simp [hs, constTuple]
        exact bump1d_eq_zero ha
      · apply Finset.prod_eq_zero
          (Finset.mem_univ ((1 : Fin 2), (0 : Fin 4)))
        have hne : ((1 : Fin 2), (0 : Fin 4))
            ≠ ((0 : Fin 2), (0 : Fin 4)) := by decide
        simp only [hs, constTuple, hne, ↓reduceIte]
        apply bump1d_eq_zero
        have ha0 : a 0 < -1 := by
          have hlt := not_le.mp ha
          rw [abs_lt] at hlt
          linarith [hlt.2]
        rw [abs_of_nonpos (by linarith)]
        linarith
    rw [hprod]
    simp
  simp only [Fin.val_zero, Fin.val_one] at hr
  rw [h00, h01, h10, h11] at hr
  have hU := integral_diagBump_ge
  have hreal : (1 : ℝ) - 2 * (∫ a : Fin 4 → ℝ, diagBump a) = r := by
    have h1 : (1 : ℂ)
        + -((∫ a : Fin 4 → ℝ, diagBump a : ℝ) : ℂ)
        + (-((∫ a : Fin 4 → ℝ, diagBump a : ℝ) : ℂ) + 0)
        = ((1 - 2 * (∫ a : Fin 4 → ℝ, diagBump a) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h1] at hr
    exact_mod_cast hr
  linarith

end ThetLogos
