import ThetLogos.OrthogonalWickDischargeSeatPin

/-!
# Ledger 327 — interacting dynamics beyond the constant kernel
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledger 326 inhabited the OS seat with the deterministic constant
field. The next candidate class is the amplitude kernel
`S n F = m n * ∫ F`: a spatially constant field whose amplitude
has moment sequence `m`. This brick prices that class exactly.

* Covariance and symmetry hold for every moment sequence.
* NonGaussianity is exactly `m 2 ≠ 0 ∧ m 4 ≠ 3 (m 2)^2` on the
  bump witness.
* Clustering at the two-point level forces `m 2 = (m 1)^2`:
  amplitude fluctuation is killed by clustering. An explicit
  fluctuating moment sequence is NonGaussian but does not cluster.
* The surviving deterministic amplitudes `m n = c^n` (real `c`)
  carry a full OS bundle and are NonGaussian for `c ≠ 0`, and
  distinct from the constant kernel for `c ≠ 1`.
* Continuum/scaling face: pointwise limits of amplitude families
  are amplitude families; nonzero limiting amplitude keeps
  NonGaussianity, while amplitude `1/(k+1) → 0` kills it in the
  limit (no uniform Wick gap).

FENCE ON ITS FACE: every family here is still spatially constant.
No spatial dynamics, no mass gap, no continuum QFT/Yang–Mills/Clay
is proved. The proved content is a classification of the
amplitude-only road and its exact obstruction: genuine interacting
dynamics must depend on position, not only on amplitude.
FRONTIER: a position-dependent kernel satisfying the OS axioms,
uniform clustering/Wick gap in a continuum limit, mass-gap seat
for a non-degenerate candidate.
-/
open MeasureTheory Filter Topology
namespace ThetLogos

/-- Amplitude-kernel family: moment sequence `m` times the
constant kernel. -/
noncomputable def amplitudeKernelFamily (m : ℕ → ℂ) :
    (n : ℕ) → SchwingerDist n :=
  fun n => m n • constantKernelFamily n

theorem amplitudeKernelFamily_apply (m : ℕ → ℂ) (n : ℕ)
    (F : EucTest n) :
    amplitudeKernelFamily m n F
      = m n * constantKernelFamily n F := by
  simp [amplitudeKernelFamily]

theorem amplitudeKernelFamily_vacuum {m : ℕ → ℂ} (hm : m 0 = 1)
    (f : EucTest 0) :
    amplitudeKernelFamily m 0 f = f 0 := by
  rw [amplitudeKernelFamily_apply, hm, one_mul,
    constantKernelFamily_vacuum]

theorem amplitudeKernelFamily_covariant (m : ℕ → ℂ) (n : ℕ)
    (R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (hR : IsOrthogonal R)
    (b : Fin 4 → ℝ) (F F' : EucTest n)
    (hF : ∀ x, F' x = F (euclidMotion R b x)) :
    amplitudeKernelFamily m n F' = amplitudeKernelFamily m n F := by
  rw [amplitudeKernelFamily_apply, amplitudeKernelFamily_apply,
    constantKernel_obligations_outright.covariant n R hR b F F' hF]

theorem amplitudeKernelFamily_symmetric (m : ℕ → ℂ) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (F F' : EucTest n)
    (hF : ∀ x, F' x = F (fun p => x (σ p.1, p.2))) :
    amplitudeKernelFamily m n F' = amplitudeKernelFamily m n F := by
  rw [amplitudeKernelFamily_apply, amplitudeKernelFamily_apply,
    constantKernel_obligations_outright.symmetric n σ F F' hF]

/-- Block value of an amplitude kernel on a factorized test
function. -/
theorem amplitudeKernelFamily_block (m : ℕ → ℂ) (a b : ℕ)
    (F : EucTest a) (G : EucTest b) (H : EucTest (a + b))
    (hH : ∀ z, H z = F (firstBlock z) * G (secondBlock z)) :
    amplitudeKernelFamily m (a + b) H
      = m (a + b) * (constantKernelFamily a F
          * constantKernelFamily b G) := by
  rw [amplitudeKernelFamily_apply, constantKernel_block_factor a b F G H hH]

theorem amplitudeKernelFamily_bump_two (m : ℕ → ℂ) :
    amplitudeKernelFamily m 2 (bumpTest 2)
      = m 2 * (constantKernelFamily 1 (bumpTest 1)) ^ 2 := by
  rw [amplitudeKernelFamily_apply]
  congr 1
  exact constantKernel_wick_twoPoint (bumpTest 1) (bumpTest 2)
    bumpTest_twoPoint_factor

theorem amplitudeKernelFamily_bump_four (m : ℕ → ℂ) :
    amplitudeKernelFamily m 4 (bumpTest 4)
      = m 4 * (constantKernelFamily 1 (bumpTest 1)) ^ 4 := by
  rw [amplitudeKernelFamily_apply]
  congr 1
  exact constantKernel_wick_fourPoint (bumpTest 1) (bumpTest 4)
    bumpTest_fourPoint_factor

/-- NonGaussianity of an amplitude kernel from its moments. -/
theorem amplitudeKernelFamily_nonGaussian {m : ℕ → ℂ}
    (h2 : m 2 ≠ 0) (h4 : m 4 ≠ 3 * (m 2) ^ 2) :
    NonGaussian (amplitudeKernelFamily m) := by
  refine ⟨bumpTest 1, bumpTest 2, bumpTest 4,
    bumpTest_twoPoint_factor, bumpTest_fourPoint_factor, ?_, ?_⟩
  · rw [amplitudeKernelFamily_bump_two]
    exact mul_ne_zero h2 (pow_ne_zero 2
      constantKernel_bumpTest_one_ne_zero)
  · rw [amplitudeKernelFamily_bump_four,
      amplitudeKernelFamily_bump_two]
    intro heq
    apply h4
    have hu : (constantKernelFamily 1 (bumpTest 1)) ^ 4 ≠ 0 :=
      pow_ne_zero 4 constantKernel_bumpTest_one_ne_zero
    have h : m 4 * (constantKernelFamily 1 (bumpTest 1)) ^ 4
        = (3 * (m 2) ^ 2)
          * (constantKernelFamily 1 (bumpTest 1)) ^ 4 := by
      linear_combination heq
    exact mul_right_cancel₀ hu h

/-- Vanishing second moment kills NonGaussianity for every
witness, not only the bump. -/
theorem amplitudeKernelFamily_not_nonGaussian_of_m2_zero
    {m : ℕ → ℂ} (hm : m 2 = 0) :
    ¬ NonGaussian (amplitudeKernelFamily m) := by
  rintro ⟨f, F₂, _F₄, h₂, _h₄, hne, _⟩
  apply hne
  have h := amplitudeKernelFamily_block m 1 1 f f F₂ (fun z => by
    rw [h₂ z]
    congr 2 <;> funext p <;>
      have hp : p.1 = 0 := Fin.eq_zero p.1 <;>
      simp [firstBlock, secondBlock, hp])
  rw [h, hm, zero_mul]

/-! ## Separated bump lift: clustering prices fluctuation -/

/-- Two-point bump with the second point's time coordinate
shifted by `T`. -/
noncomputable def shiftedBumpProd (T : ℝ)
    (z : Fin 2 × Fin 4 → ℝ) : ℝ :=
  ∏ p, bump1d (z p + if p = ((1 : Fin 2), (0 : Fin 4)) then T else 0)

theorem shiftedBumpProd_contDiff (T : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (shiftedBumpProd T) := by
  unfold shiftedBumpProd
  apply contDiff_prod
  intro p _
  exact bump1d_contDiff.comp
    ((contDiff_apply ℝ ℝ p).add contDiff_const)

theorem shiftedBumpProd_hasCompactSupport (T : ℝ) :
    HasCompactSupport (shiftedBumpProd T) := by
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
  unfold shiftedBumpProd
  apply Finset.prod_eq_zero (Finset.mem_univ p)
  apply bump1d_eq_zero
  have hshift : |(if p = ((1 : Fin 2), (0 : Fin 4)) then T else 0)|
      ≤ |T| := by
    by_cases h : p = ((1 : Fin 2), (0 : Fin 4)) <;> simp [h]
  rcases not_and_or.mp hp with h | h
  · have hz1 : z p < -(2 + |T|) := not_le.mp h
    have : z p + (if p = ((1 : Fin 2), (0 : Fin 4)) then T else 0)
        < -2 := by
      have hle := (abs_le.mp hshift).2
      linarith
    rw [abs_of_neg (by linarith)]
    linarith
  · have hz1 : 2 + |T| < z p := not_le.mp h
    have : 2 < z p
        + (if p = ((1 : Fin 2), (0 : Fin 4)) then T else 0) := by
      have hle := (abs_le.mp hshift).1
      linarith
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- The separated bump as a Schwartz test function. -/
noncomputable def shiftedBumpTest (T : ℝ) : EucTest 2 :=
  ((shiftedBumpProd_hasCompactSupport T).comp_left
    (g := fun r : ℝ => (r : ℂ)) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (shiftedBumpProd_contDiff T))

theorem shiftedBumpTest_apply (T : ℝ) (z : Fin 2 × Fin 4 → ℝ) :
    shiftedBumpTest T z = (shiftedBumpProd T z : ℂ) := rfl

/-- The separated bump factorizes as first-block bump times
time-shifted second-block bump, in the exact form clustering
quantifies over. -/
theorem shiftedBumpTest_factor (T : ℝ) (z : Fin 2 × Fin 4 → ℝ) :
    shiftedBumpTest T z
      = bumpTest 1 (firstBlock (n := 1) (m := 1) z)
        * bumpTest 1 (fun p => secondBlock (n := 1) (m := 1) z p
            + (if p.2 = 0 then T else 0)) := by
  rw [shiftedBumpTest_apply, bumpTest_apply, bumpTest_apply,
    ← Complex.ofReal_mul]
  congr 1
  unfold shiftedBumpProd bumpProd
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type,
    Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_one,
    Fin.prod_univ_one]
  congr 1
  · apply Finset.prod_congr rfl
    intro c _
    simp [firstBlock]

/-- The constant kernel sees the separated bump as `u²` at every
separation. -/
theorem constantKernel_shiftedBumpTest (T : ℝ) :
    constantKernelFamily 2 (shiftedBumpTest T)
      = (constantKernelFamily 1 (bumpTest 1)) ^ 2 := by
  have h := constantKernel_clustering 1 1 (bumpTest 1) (bumpTest 1)
    shiftedBumpTest (fun T z => shiftedBumpTest_factor T z)
  have hconst : ∀ T : ℝ,
      constantKernelFamily (1 + 1) (shiftedBumpTest T)
        = constantKernelFamily 1 (bumpTest 1)
          * constantKernelFamily 1 (bumpTest 1) := by
    intro T
    simp only [constantKernelFamily_apply]
    calc (∫ z : Fin (1 + 1) × Fin 4 → ℝ, shiftedBumpTest T z)
        = ∫ z : Fin (1 + 1) × Fin 4 → ℝ,
            bumpTest 1 (firstBlock z)
              * bumpTest 1 (fun p => secondBlock z p
                  + (if p.2 = 0 then T else 0)) := by
          apply integral_congr_ae
          filter_upwards with z
          exact shiftedBumpTest_factor T z
      _ = (∫ x, bumpTest 1 x)
            * (∫ y : Fin 1 × Fin 4 → ℝ,
                bumpTest 1 (fun p => y p
                  + (if p.2 = 0 then T else 0))) :=
          integral_block_mul 1 1 (fun x => bumpTest 1 x)
            (fun y => bumpTest 1 (fun p => y p
              + (if p.2 = 0 then T else 0)))
      _ = (∫ x, bumpTest 1 x) * (∫ y, bumpTest 1 y) := by
          congr 1
          exact integral_add_right_eq_self (fun y => bumpTest 1 y) _
  have := hconst T
  simpa [pow_two] using this

/-- Clustering at the two-point level forces the second moment
to factor: amplitude fluctuation is exactly what clustering
forbids. -/
theorem amplitudeKernelFamily_clustering_forces_m2 {m : ℕ → ℂ}
    (hcl : Tendsto
      (fun T : ℝ => amplitudeKernelFamily m 2 (shiftedBumpTest T))
      atTop (nhds (amplitudeKernelFamily m 1 (bumpTest 1)
        * amplitudeKernelFamily m 1 (bumpTest 1)))) :
    m 2 = (m 1) ^ 2 := by
  have hconst : (fun T : ℝ =>
        amplitudeKernelFamily m 2 (shiftedBumpTest T))
      = fun _ => m 2
          * (constantKernelFamily 1 (bumpTest 1)) ^ 2 := by
    funext T
    rw [amplitudeKernelFamily_apply, constantKernel_shiftedBumpTest]
  rw [hconst] at hcl
  have heq := tendsto_nhds_unique hcl tendsto_const_nhds
  rw [amplitudeKernelFamily_apply] at heq
  have hu : (constantKernelFamily 1 (bumpTest 1)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 constantKernel_bumpTest_one_ne_zero
  have h : m 2 * (constantKernelFamily 1 (bumpTest 1)) ^ 2
      = (m 1) ^ 2 * (constantKernelFamily 1 (bumpTest 1)) ^ 2 := by
    linear_combination -heq
  exact mul_right_cancel₀ hu h

/-- Clustering for every separated lift, from multiplicativity
of the moment sequence. -/
theorem amplitudeKernelFamily_clustering_of_multiplicative
    {m : ℕ → ℂ} (hm : ∀ a b, m (a + b) = m a * m b)
    (n k : ℕ) (f : EucTest n) (g : EucTest k)
    (F : ℝ → EucTest (n + k))
    (hF : ∀ (T : ℝ) (z : Fin (n + k) × Fin 4 → ℝ),
      F T z = f (firstBlock z)
        * g (fun p => secondBlock z p
          + (if p.2 = 0 then T else 0))) :
    Tendsto (fun T : ℝ => amplitudeKernelFamily m (n + k) (F T))
      atTop (nhds (amplitudeKernelFamily m n f
        * amplitudeKernelFamily m k g)) := by
  have h := constantKernel_clustering n k f g F hF
  have hmul := h.const_mul (m (n + k))
  have htarget : amplitudeKernelFamily m n f
        * amplitudeKernelFamily m k g
      = m (n + k) * (constantKernelFamily n f
          * constantKernelFamily k g) := by
    rw [amplitudeKernelFamily_apply, amplitudeKernelFamily_apply,
      hm n k]
    ring
  rw [htarget]
  exact Tendsto.congr
    (fun T => (amplitudeKernelFamily_apply m (n + k) (F T)).symm)
    hmul

/-! ## The fluctuating candidate, killed by clustering -/

/-- Fluctuating moments: vacuum and second moment `1`, first and
fourth moments `0`. -/
def fluctMoments : ℕ → ℂ := fun n => if n = 0 ∨ n = 2 then 1 else 0

theorem fluctMoments_nonGaussian :
    NonGaussian (amplitudeKernelFamily fluctMoments) := by
  apply amplitudeKernelFamily_nonGaussian <;> simp [fluctMoments]

/-- Kill: the fluctuating amplitude candidate does not cluster.
NonGaussianity alone does not give an OS inhabitant. -/
theorem fluctMoments_not_clustering :
    ¬ Tendsto
      (fun T : ℝ =>
        amplitudeKernelFamily fluctMoments 2 (shiftedBumpTest T))
      atTop (nhds (amplitudeKernelFamily fluctMoments 1 (bumpTest 1)
        * amplitudeKernelFamily fluctMoments 1 (bumpTest 1))) := by
  intro hcl
  have h := amplitudeKernelFamily_clustering_forces_m2 hcl
  simp [fluctMoments] at h

/-! ## Deterministic amplitudes: full OS bundle -/

/-- Reflection positivity for a real deterministic amplitude. -/
theorem scaledAmplitude_reflectionPositive (c : ℝ) (k : ℕ)
    (ns : Fin k → ℕ) (F : (i : Fin k) → EucTest (ns i))
    (_hF : ∀ i, InPositiveTime (F i))
    (G : (i j : Fin k) → EucTest (ns i + ns j))
    (hG : ∀ i j (z : Fin (ns i + ns j) × Fin 4 → ℝ),
      G i j z = (starRingEnd ℂ) (F i (reflFirst z))
        * F j (secondBlock z)) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∑ i, ∑ j, amplitudeKernelFamily (fun n => (c : ℂ) ^ n)
        (ns i + ns j) (G i j)) = r := by
  refine ⟨Complex.normSq
      (∑ i, (c : ℂ) ^ (ns i)
        * constantKernelFamily (ns i) (F i)),
    Complex.normSq_nonneg _, ?_⟩
  rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [amplitudeKernelFamily_apply,
    constantKernel_reflection_factor (ns i) (ns j) (F i) (F j)
      (G i j) (hG i j), pow_add]
  simp only [map_mul, map_pow, Complex.conj_ofReal]
  ring

/-- A full OS bundle for every real deterministic amplitude.
Fence: spatially constant field of amplitude `c`. -/
theorem exists_osBundle_scaledAmplitude (c : ℝ) :
    ∃ B : OSBundle,
      B.S = amplitudeKernelFamily (fun n => (c : ℂ) ^ n) :=
  ⟨⟨amplitudeKernelFamily (fun n => (c : ℂ) ^ n),
    amplitudeKernelFamily_vacuum (by simp),
    amplitudeKernelFamily_covariant _,
    scaledAmplitude_reflectionPositive c,
    amplitudeKernelFamily_symmetric _,
    amplitudeKernelFamily_clustering_of_multiplicative
      (fun a b => by rw [pow_add])⟩, rfl⟩

theorem scaledAmplitude_nonGaussian {c : ℝ} (hc : c ≠ 0) :
    NonGaussian (amplitudeKernelFamily (fun n => (c : ℂ) ^ n)) := by
  apply amplitudeKernelFamily_nonGaussian
  · exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hc)
  · intro heq
    have hc4 : (c : ℂ) ^ 4 ≠ 0 :=
      pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr hc)
    have h : (1 : ℂ) = 3 := by
      have h2 : (c : ℂ) ^ 4 = 3 * (c : ℂ) ^ 4 := by
        linear_combination heq
      exact mul_left_cancel₀ hc4 (by linear_combination h2)
    norm_num at h

/-- Deterministic amplitude `c ≠ 1` is a genuinely different
family from the ledger-326 constant kernel. -/
theorem scaledAmplitude_ne_constantKernel {c : ℝ} (hc : c ≠ 1) :
    amplitudeKernelFamily (fun n => (c : ℂ) ^ n)
      ≠ constantKernelFamily := by
  intro heq
  have h : amplitudeKernelFamily (fun n => (c : ℂ) ^ n) 1
        (bumpTest 1)
      = constantKernelFamily 1 (bumpTest 1) := by rw [heq]
  rw [amplitudeKernelFamily_apply] at h
  simp only [pow_one] at h
  have hu := constantKernel_bumpTest_one_ne_zero
  have : (c : ℂ) = 1 := by
    have h2 : (c : ℂ) * constantKernelFamily 1 (bumpTest 1)
        = 1 * constantKernelFamily 1 (bumpTest 1) := by
      rw [one_mul]; exact h
    exact mul_right_cancel₀ hu h2
  exact hc (Complex.ofReal_inj.mp (by simpa using this))

/-! ## Continuum/scaling face: limits of amplitude families -/

/-- Pointwise limits of amplitude families are amplitude
families of the limiting moments. -/
theorem amplitudeKernelFamily_tendsto {m : ℕ → ℕ → ℂ} {m' : ℕ → ℂ}
    (hm : ∀ n, Tendsto (fun k => m k n) atTop (nhds (m' n)))
    (n : ℕ) (F : EucTest n) :
    Tendsto (fun k => amplitudeKernelFamily (m k) n F)
      atTop (nhds (amplitudeKernelFamily m' n F)) := by
  simp only [amplitudeKernelFamily_apply]
  exact (hm n).mul tendsto_const_nhds

/-- Nonzero limiting deterministic amplitude keeps
NonGaussianity in the limit. -/
theorem scaledAmplitude_limit_nonGaussian {c : ℕ → ℝ} {c' : ℝ}
    (hc : Tendsto c atTop (nhds c')) (hc' : c' ≠ 0) :
    NonGaussian (amplitudeKernelFamily (fun n => (c' : ℂ) ^ n))
      ∧ ∀ n (F : EucTest n),
        Tendsto
          (fun k => amplitudeKernelFamily
            (fun j => (c k : ℂ) ^ j) n F)
          atTop (nhds (amplitudeKernelFamily
            (fun j => (c' : ℂ) ^ j) n F)) := by
  refine ⟨scaledAmplitude_nonGaussian hc', fun n F => ?_⟩
  apply amplitudeKernelFamily_tendsto _ n F
  intro j
  exact ((Complex.continuous_ofReal.tendsto c').comp hc).pow j

/-- Kill: amplitude `1/(k+1) → 0` is NonGaussian at every stage
but its pointwise limit is not. Without a uniform Wick gap,
NonGaussianity dies in the continuum/scaling limit. -/
theorem scaledAmplitude_one_div_nonGaussian (k : ℕ) :
    NonGaussian (amplitudeKernelFamily
      (fun n => (((1 / ((k : ℝ) + 1)) : ℝ) : ℂ) ^ n)) :=
  scaledAmplitude_nonGaussian (c := 1 / ((k : ℝ) + 1))
    (one_div_ne_zero (by exact_mod_cast Nat.succ_ne_zero k))

theorem scaledAmplitude_limit_zero_not_nonGaussian :
    (∀ k : ℕ, NonGaussian (amplitudeKernelFamily
        (fun n => (((1 / ((k : ℝ) + 1)) : ℝ) : ℂ) ^ n)))
      ∧ ¬ NonGaussian (amplitudeKernelFamily
          (fun n => if n = 0 then 1 else 0))
      ∧ ∀ n (F : EucTest n),
          Tendsto
            (fun k : ℕ => amplitudeKernelFamily
              (fun j => (((1 / ((k : ℝ) + 1)) : ℝ) : ℂ) ^ j) n F)
            atTop (nhds (amplitudeKernelFamily
              (fun j => if j = 0 then 1 else 0) n F)) := by
  have hstage := scaledAmplitude_one_div_nonGaussian
  have hlimit : ¬ NonGaussian (amplitudeKernelFamily
      (fun n => if n = 0 then 1 else 0)) :=
    amplitudeKernelFamily_not_nonGaussian_of_m2_zero (by norm_num)
  refine ⟨hstage, hlimit, fun n F => ?_⟩
  apply amplitudeKernelFamily_tendsto _ n F
  intro j
  by_cases hj : j = 0
  · subst hj
    simp
  · have h1 : Tendsto (fun k : ℕ => (((1 / ((k : ℝ) + 1)) : ℝ) : ℂ))
        atTop (nhds 0) := by
      have hr : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1)))
          atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hr
    have h2 := h1.pow j
    simp [hj] at h2 ⊢
    exact h2

end ThetLogos
