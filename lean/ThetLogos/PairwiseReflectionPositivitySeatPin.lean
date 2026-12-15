import ThetLogos.PairwiseDiagonalKernelSeatPin

/-!
# Ledger 330 — pairwise reflection positivity, priced
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledger 329 bought full Euclidean covariance with the
pairwise-diagonal kernel and paid with reflection positivity
and clustering. This brick prices the obvious repair —
diluting the diagonal kernel with the constant kernel, which
has both properties — and finds the price is exact and
total:

* The mix `S_t = (1-t) • constantKernel + t • pairwiseDiagonal`
  keeps vacuum normalization, permutation symmetry, and full
  Euclidean covariance for every `t`, and is NonGaussian at
  `t = 1/2`, distinct from both endpoints and from the delta
  family. Covariance and NonGaussianity survive dilution.
* Kills: for every `t > 0`, reflection positivity fails and
  clustering fails. The normalized vacuum/positive-time
  witness has double sum exactly `-t`: the constant part
  contributes `1 - t`, the diagonal part contributes the
  vacuum cross terms `-1` and no reflected two-point term,
  because on the diagonal the reflected point and the point
  cannot both have positive time. Dilution does not repair
  positivity; any admixture of the diagonal kernel kills it.
  Likewise the separated two-point value is `(1-t)U²`, not
  the factorized `U²`.
* Positive seat: a pairwise covariance kernel with manifest
  reflection positivity at the finite-point level,
  `C(x,y) = exp(-|x₀-y₀|) · A(x,y)` with `A` the spatial
  bump autocorrelation. `C` is symmetric, translation
  invariant (a function of pairwise differences), its
  reflected finite matrix is positive semidefinite outright
  (a sum of squares over the spatial center), and it decays
  exponentially under time separation. This is the
  free-field covariance shape: exponential in time
  separation, autocorrelation in space.

FENCE ON ITS FACE: the mix is not moments of an interacting
field, and the covariance seat is a two-point kernel, not a
full Schwinger family — no Gaussian Wick lift, no mass gap,
no continuum limit, NOT continuum QFT/Yang–Mills/Clay. What
is proved is the exact price of diluting the diagonal kernel
and a reflection-positive pairwise covariance shape.
FRONTIER: lift the covariance seat to a full Gaussian Wick
Schwinger family with reflection positivity assembled,
uniform clustering in a continuum limit, mass-gap seat
non-degenerate.
-/
open MeasureTheory Filter Topology
namespace ThetLogos

/-! ## The diagonal/constant mix -/

/-- Mix of the constant kernel with the pairwise-diagonal
kernel of ledger 329. -/
noncomputable def pairwiseMixFamily (t : ℝ) :
    (n : ℕ) → SchwingerDist n :=
  fun n => ((1 - t : ℝ) : ℂ) • constantKernelFamily n
    + (t : ℂ) • pairwiseDiagonalFamily n

theorem pairwiseMixFamily_apply (t : ℝ) (n : ℕ)
    (F : EucTest n) :
    pairwiseMixFamily t n F
      = ((1 - t : ℝ) : ℂ) * constantKernelFamily n F
        + (t : ℂ) * pairwiseDiagonalFamily n F := by
  simp [pairwiseMixFamily, smul_eq_mul]

theorem pairwiseMixFamily_zero :
    pairwiseMixFamily 0 = constantKernelFamily := by
  funext n
  ext F
  rw [pairwiseMixFamily_apply]
  simp

theorem pairwiseMixFamily_one :
    pairwiseMixFamily 1 = pairwiseDiagonalFamily := by
  funext n
  ext F
  rw [pairwiseMixFamily_apply]
  simp

theorem pairwiseMixFamily_vacuum (t : ℝ) (f : EucTest 0) :
    pairwiseMixFamily t 0 f = f 0 := by
  rw [pairwiseMixFamily_apply, constantKernelFamily_vacuum,
    pairwiseDiagonalFamily_vacuum]
  push_cast
  ring

theorem pairwiseMixFamily_symmetric (t : ℝ) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (F F' : EucTest n)
    (hF : ∀ x, F' x = F (fun p => x (σ p.1, p.2))) :
    pairwiseMixFamily t n F' = pairwiseMixFamily t n F := by
  rw [pairwiseMixFamily_apply, pairwiseMixFamily_apply,
    constantKernel_obligations_outright.symmetric n σ F F' hF,
    pairwiseDiagonalFamily_symmetric n σ F F' hF]

/-- Full Euclidean covariance survives dilution: both
components are covariant. -/
theorem pairwiseMixFamily_covariant (t : ℝ) (n : ℕ)
    (R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (hR : IsOrthogonal R)
    (b : Fin 4 → ℝ) (F F' : EucTest n)
    (hF : ∀ x, F' x = F (euclidMotion R b x)) :
    pairwiseMixFamily t n F' = pairwiseMixFamily t n F := by
  rw [pairwiseMixFamily_apply, pairwiseMixFamily_apply,
    constantKernel_obligations_outright.covariant n R hR b F F' hF,
    pairwiseDiagonalFamily_covariant n R hR b F F' hF]

/-! ## Bump values: both components see the same one-point
integral `U` -/

/-- The diagonal bump integral equals the one-point bump
integral: both are `(∫ bump1d)^4`. -/
theorem integral_diagBump_eq_integral_bumpProd_one :
    (∫ a : Fin 4 → ℝ, diagBump a)
      = ∫ z : Fin 1 × Fin 4 → ℝ, bumpProd 1 z := by
  have h1 : (∫ a : Fin 4 → ℝ, diagBump a)
      = (∫ s : ℝ, bump1d s) ^ 4 := by
    unfold diagBump
    rw [integral_fintype_prod_volume_eq_pow]
    norm_num [Fintype.card_fin]
  have h2 : (∫ z : Fin 1 × Fin 4 → ℝ, bumpProd 1 z)
      = (∫ s : ℝ, bump1d s) ^ 4 := by
    unfold bumpProd
    rw [integral_fintype_prod_volume_eq_pow]
    norm_num [Fintype.card_prod, Fintype.card_fin]
  rw [h1, h2]

theorem integral_diagBump_sq_le :
    (∫ a : Fin 4 → ℝ, diagBump a ^ 2)
      ≤ ∫ a : Fin 4 → ℝ, diagBump a := by
  apply integral_mono_ae (integrable_diagBump_pow (by norm_num : (2:ℕ) ≠ 0))
    (by simpa using integrable_diagBump_pow (by norm_num : (1:ℕ) ≠ 0))
  filter_upwards with a
  have h0 := diagBump_nonneg a
  have h1 := diagBump_le_one a
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]

theorem integral_diagBump_pow_four_le_sq :
    (∫ a : Fin 4 → ℝ, diagBump a ^ 4)
      ≤ ∫ a : Fin 4 → ℝ, diagBump a ^ 2 := by
  apply integral_mono_ae (integrable_diagBump_pow (by norm_num : (4:ℕ) ≠ 0))
    (integrable_diagBump_pow (by norm_num : (2:ℕ) ≠ 0))
  filter_upwards with a
  have h0 := diagBump_nonneg a
  have h1 := diagBump_le_one a
  nlinarith [sq_nonneg (diagBump a), h0, h1,
    mul_nonneg h0 (sub_nonneg.mpr h1)]

/-- One-point bump value of the mix is `U` for every `t`:
both components agree on it. -/
theorem pairwiseMixFamily_bump_one (t : ℝ) :
    pairwiseMixFamily t 1 (bumpTest 1)
      = ((∫ z : Fin 1 × Fin 4 → ℝ, bumpProd 1 z : ℝ) : ℂ) := by
  rw [pairwiseMixFamily_apply,
    constantKernel_bumpTest_one_eq_ofReal,
    pairwiseDiagonalFamily_bump_one,
    integral_diagBump_eq_integral_bumpProd_one]
  push_cast
  ring

theorem pairwiseMixFamily_bump_two (t : ℝ) :
    pairwiseMixFamily t 2 (bumpTest 2)
      = (((1 - t)
          * (∫ z : Fin 1 × Fin 4 → ℝ, bumpProd 1 z) ^ 2
        + t * (∫ a : Fin 4 → ℝ, diagBump a ^ 2) : ℝ) : ℂ) := by
  rw [pairwiseMixFamily_apply, pairwiseDiagonalFamily_bump_two,
    constantKernel_wick_twoPoint (bumpTest 1) (bumpTest 2)
      bumpTest_twoPoint_factor,
    constantKernel_bumpTest_one_eq_ofReal]
  push_cast
  ring

theorem pairwiseMixFamily_bump_four (t : ℝ) :
    pairwiseMixFamily t 4 (bumpTest 4)
      = (((1 - t)
          * (∫ z : Fin 1 × Fin 4 → ℝ, bumpProd 1 z) ^ 4
        + t * (∫ a : Fin 4 → ℝ, diagBump a ^ 4) : ℝ) : ℂ) := by
  rw [pairwiseMixFamily_apply, pairwiseDiagonalFamily_bump_four,
    constantKernel_wick_fourPoint (bumpTest 1) (bumpTest 4)
      bumpTest_fourPoint_factor,
    constantKernel_bumpTest_one_eq_ofReal]
  push_cast
  ring

/-- NonGaussianity at the half mix, outright on the bump
witness. -/
theorem pairwiseMixFamily_half_nonGaussian :
    NonGaussian (pairwiseMixFamily (1 / 2)) := by
  set U : ℝ := ∫ z : Fin 1 × Fin 4 → ℝ, bumpProd 1 z with hU
  set V : ℝ := ∫ a : Fin 4 → ℝ, diagBump a ^ 2 with hV
  set W : ℝ := ∫ a : Fin 4 → ℝ, diagBump a ^ 4 with hW
  have hU16 : 16 ≤ U := integral_bumpProd_one_ge
  have hV16 : 16 ≤ V := integral_diagBump_sq_ge
  have hVU : V ≤ U := by
    rw [hV, hU, ← integral_diagBump_eq_integral_bumpProd_one]
    exact integral_diagBump_sq_le
  have hWV : W ≤ V := integral_diagBump_pow_four_le_sq
  refine ⟨bumpTest 1, bumpTest 2, bumpTest 4,
    bumpTest_twoPoint_factor, bumpTest_fourPoint_factor, ?_, ?_⟩
  · rw [pairwiseMixFamily_bump_two]
    exact_mod_cast (by positivity :
      (0:ℝ) < (1 - 1 / 2) * U ^ 2 + (1 / 2) * V).ne'
  · rw [pairwiseMixFamily_bump_four, pairwiseMixFamily_bump_two]
    intro heq
    have hreal : (1 - 1 / 2 : ℝ) * U ^ 4 + (1 / 2) * W
        = 3 * ((1 - 1 / 2 : ℝ) * U ^ 2 + (1 / 2) * V) ^ 2 := by
      exact_mod_cast heq
    nlinarith [sq_nonneg U, sq_nonneg (U ^ 2), hU16, hV16,
      hVU, hWV, mul_pos (by linarith : (0:ℝ) < U)
        (by linarith : (0:ℝ) < U)]

theorem pairwiseMixFamily_half_ne_constantKernel :
    pairwiseMixFamily (1 / 2) ≠ constantKernelFamily := by
  intro heq
  have h := congrFun (congrArg DFunLike.coe
    (congrFun heq 2)) (bumpTest 2)
  rw [pairwiseMixFamily_bump_two,
    constantKernel_wick_twoPoint (bumpTest 1) (bumpTest 2)
      bumpTest_twoPoint_factor,
    constantKernel_bumpTest_one_eq_ofReal] at h
  set U : ℝ := ∫ z : Fin 1 × Fin 4 → ℝ, bumpProd 1 z with hU
  set V : ℝ := ∫ a : Fin 4 → ℝ, diagBump a ^ 2 with hV
  have hU16 : 16 ≤ U := integral_bumpProd_one_ge
  have hVU : V ≤ U := by
    rw [hV, hU, ← integral_diagBump_eq_integral_bumpProd_one]
    exact integral_diagBump_sq_le
  have hreal : (1 - 1 / 2 : ℝ) * U ^ 2 + (1 / 2) * V = U ^ 2 := by
    exact_mod_cast h
  nlinarith [hU16, hVU]

theorem pairwiseMixFamily_half_ne_pairwiseDiagonal :
    pairwiseMixFamily (1 / 2) ≠ pairwiseDiagonalFamily := by
  intro heq
  have h := congrFun (congrArg DFunLike.coe
    (congrFun heq 2)) (bumpTest 2)
  rw [pairwiseMixFamily_bump_two,
    pairwiseDiagonalFamily_bump_two] at h
  set U : ℝ := ∫ z : Fin 1 × Fin 4 → ℝ, bumpProd 1 z with hU
  set V : ℝ := ∫ a : Fin 4 → ℝ, diagBump a ^ 2 with hV
  have hU16 : 16 ≤ U := integral_bumpProd_one_ge
  have hVU : V ≤ U := by
    rw [hV, hU, ← integral_diagBump_eq_integral_bumpProd_one]
    exact integral_diagBump_sq_le
  have hreal : (1 - 1 / 2 : ℝ) * U ^ 2 + (1 / 2) * V = V := by
    exact_mod_cast h
  nlinarith [hU16, hVU]

/-! ## Clustering kill: any admixture breaks factorization -/

theorem pairwiseMixFamily_separated_value (t : ℝ) {T : ℝ}
    (hT : 4 ≤ T) :
    pairwiseMixFamily t 2 (shiftedBumpTest T)
      = (((1 - t)
          * (∫ z : Fin 1 × Fin 4 → ℝ, bumpProd 1 z) ^ 2 : ℝ) : ℂ) := by
  rw [pairwiseMixFamily_apply,
    pairwiseDiagonalFamily_shiftedBumpTest_eq_zero_of_ge hT,
    constantKernel_shiftedBumpTest,
    constantKernel_bumpTest_one_eq_ofReal]
  push_cast
  ring

/-- Kill: clustering fails for every `t > 0`. The separated
value is `(1-t)U²`, the factorized target is `U²`. -/
theorem pairwiseMixFamily_not_clustering {t : ℝ} (ht : 0 < t) :
    ¬ Tendsto
      (fun T : ℝ =>
        pairwiseMixFamily t 2 (shiftedBumpTest T))
      atTop (nhds (pairwiseMixFamily t 1 (bumpTest 1)
        * pairwiseMixFamily t 1 (bumpTest 1))) := by
  intro hcl
  have hev : (fun T : ℝ =>
        pairwiseMixFamily t 2 (shiftedBumpTest T))
      =ᶠ[atTop] fun _ : ℝ =>
        (((1 - t)
          * (∫ z : Fin 1 × Fin 4 → ℝ, bumpProd 1 z) ^ 2 : ℝ) : ℂ) :=
    Filter.eventually_atTop.mpr
      ⟨4, fun T hT => pairwiseMixFamily_separated_value t hT⟩
  have hlim : Tendsto
      (fun T : ℝ =>
        pairwiseMixFamily t 2 (shiftedBumpTest T))
      atTop (nhds (((1 - t)
          * (∫ z : Fin 1 × Fin 4 → ℝ, bumpProd 1 z) ^ 2 : ℝ) : ℂ)) :=
    Tendsto.congr' hev.symm tendsto_const_nhds
  have heq := tendsto_nhds_unique hcl hlim
  rw [pairwiseMixFamily_bump_one] at heq
  set U : ℝ := ∫ z : Fin 1 × Fin 4 → ℝ, bumpProd 1 z with hU
  have hU16 : 16 ≤ U := integral_bumpProd_one_ge
  have hreal : U ^ 2 = (1 - t) * U ^ 2 := by
    have h1 : U * U = (1 - t) * U ^ 2 := by
      exact_mod_cast heq
    linear_combination h1
  nlinarith [hU16, ht, mul_pos ht (by positivity : (0:ℝ) < U ^ 2)]

/-! ## Reflection positivity kill: the normalized witness -/

theorem constantKernel_shiftedBump1Test (T : ℝ) :
    constantKernelFamily 1 (shiftedBump1Test T)
      = ((∫ z : Fin 1 × Fin 4 → ℝ, bumpProd 1 z : ℝ) : ℂ) := by
  rw [constantKernelFamily_apply]
  calc (∫ z : Fin 1 × Fin 4 → ℝ, shiftedBump1Test T z)
      = ∫ z : Fin 1 × Fin 4 → ℝ,
          ((bumpProd 1
            (z + fun p => if p.2 = 0 then T else 0) : ℝ) : ℂ) := by
        apply integral_congr_ae
        filter_upwards with z
        rw [shiftedBump1Test_apply]
        congr 1
    _ = ∫ z : Fin 1 × Fin 4 → ℝ, ((bumpProd 1 z : ℝ) : ℂ) :=
        integral_add_right_eq_self
          (fun z => ((bumpProd 1 z : ℝ) : ℂ)) _
    _ = ((∫ z : Fin 1 × Fin 4 → ℝ, bumpProd 1 z : ℝ) : ℂ) :=
        integral_ofReal

theorem pairwiseDiagonal_shiftedBump1Test (T : ℝ) :
    pairwiseDiagonalFamily 1 (shiftedBump1Test T)
      = ((∫ z : Fin 1 × Fin 4 → ℝ, bumpProd 1 z : ℝ) : ℂ) := by
  have h := pairwiseDiagonalFamily_succ_apply 0
    (shiftedBump1Test T)
  rw [h, integral_shiftedBump1Test_constTuple,
    integral_diagBump_eq_integral_bumpProd_one]

/-- Both components of the mix see a scaled shifted bump as
`c • U`. -/
theorem pairwiseMixFamily_scaled_shiftedBump1Test (t : ℝ)
    (c : ℂ) (T : ℝ) :
    pairwiseMixFamily t 1 (c • shiftedBump1Test T)
      = c * ((∫ z : Fin 1 × Fin 4 → ℝ, bumpProd 1 z : ℝ) : ℂ) := by
  rw [pairwiseMixFamily_apply]
  simp only [map_smul, smul_eq_mul,
    constantKernel_shiftedBump1Test,
    pairwiseDiagonal_shiftedBump1Test]
  push_cast
  ring

/-- The diagonal component sees the reflected witness pair as
zero: on the diagonal the two points coincide, so one bump
factor is always off support. -/
theorem pairwiseDiagonal_shiftedProdTest_witness_eq_zero :
    pairwiseDiagonalFamily 2
        (shiftedProdTest (fun p : Fin 2 × Fin 4 =>
          if p = ((0 : Fin 2), (0 : Fin 4)) then 3
          else if p = ((1 : Fin 2), (0 : Fin 4)) then -3 else 0))
      = 0 := by
  set s : Fin 2 × Fin 4 → ℝ := fun p =>
    if p = ((0 : Fin 2), (0 : Fin 4)) then 3
    else if p = ((1 : Fin 2), (0 : Fin 4)) then -3 else 0 with hs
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

/-- Kill: reflection positivity fails for every `t > 0`. The
normalized witness — vacuum plus `-(1/U)` times a
positive-time bump — has double sum exactly `-t`. Dilution
with the constant kernel does not repair positivity. -/
theorem pairwiseMixFamily_not_reflectionPositive {t : ℝ}
    (ht : 0 < t) :
    ¬ ∀ (k : ℕ) (ns : Fin k → ℕ)
      (F : (i : Fin k) → EucTest (ns i)),
      (∀ i, InPositiveTime (F i)) →
      ∀ (G : (i j : Fin k) → EucTest (ns i + ns j)),
      (∀ i j (z : Fin (ns i + ns j) × Fin 4 → ℝ),
        G i j z = (starRingEnd ℂ) (F i (reflFirst z))
          * F j (secondBlock z)) →
      ∃ r : ℝ, 0 ≤ r ∧
        (∑ i, ∑ j, pairwiseMixFamily t (ns i + ns j)
          (G i j)) = r := by
  intro hrp
  set U : ℝ := ∫ z : Fin 1 × Fin 4 → ℝ, bumpProd 1 z with hU
  have hU16 : 16 ≤ U := integral_bumpProd_one_ge
  have hUne : U ≠ 0 := by linarith
  have hUc : ((U : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hUne
  set c : ℂ := ((-U⁻¹ : ℝ) : ℂ) with hc
  have hcne : c ≠ 0 := by
    rw [hc]
    exact_mod_cast neg_ne_zero.mpr (inv_ne_zero hUne)
  have hcconj : (starRingEnd ℂ) c = c := by
    rw [hc, Complex.conj_ofReal]
  have hkey : c * ((U : ℝ) : ℂ) = -1 := by
    rw [hc, ← Complex.ofReal_mul, neg_mul,
      inv_mul_cancel₀ hUne]
    norm_num
  set F₁ : EucTest 1 := c • shiftedBump1Test (-3) with hF₁
  set G₁₀ : EucTest 1 := c • shiftedBump1Test 3 with hG₁₀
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
            ((c * c) • shiftedProdTest s)
            (fun i : Fin 0 => i.elim0)))
        (fun i : Fin 0 => i.elim0)) with hGw
  have hfactor11 : ∀ z : Fin 2 × Fin 4 → ℝ,
      ((c * c) • shiftedProdTest s) z
        = (starRingEnd ℂ) (F₁ (reflFirst (n := 1) (m := 1) z))
          * F₁ (secondBlock (n := 1) (m := 1) z) := by
    intro z
    rw [hF₁]
    simp only [smul_apply, smul_eq_mul, map_mul, hcconj,
      shiftedProdTest_apply, shiftedBump1Test_apply,
      Complex.conj_ofReal]
    have hprod : shiftedProdBump s z
        = shiftedBump1Prod (-3) (reflFirst (n := 1) (m := 1) z)
          * shiftedBump1Prod (-3)
              (secondBlock (n := 1) (m := 1) z) := by
      unfold shiftedProdBump shiftedBump1Prod reflFirst
        firstBlock secondBlock
      rw [Fintype.prod_prod_type, Fintype.prod_prod_type,
        Fintype.prod_prod_type, Fin.prod_univ_two,
        Fin.prod_univ_one, Fin.prod_univ_one]
      congr 1
      apply Finset.prod_congr rfl
      intro c' _
      by_cases hc' : c' = 0
      · subst hc'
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
      · simp [hs, hc']
    rw [hprod]
    push_cast
    ring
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
        show c * ((shiftedBump1Prod (-3) x : ℝ) : ℂ) = 0
        rw [hprod]
        simp)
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
        simp only [smul_apply, smul_eq_mul, map_mul, hcconj]
        congr 1
        rw [shiftedBump1Test_apply, shiftedBump1Test_apply,
          Complex.conj_ofReal]
        congr 1
        unfold shiftedBump1Prod reflFirst firstBlock
        rw [Fintype.prod_prod_type, Fintype.prod_prod_type,
          Fin.prod_univ_one, Fin.prod_univ_one]
        apply Finset.prod_congr rfl
        intro c' _
        by_cases hc' : c' = 0
        · subst hc'
          simp only [↓reduceIte, Fin.castAdd_zero]
          have h : bump1d (-z ((0 : Fin 1), (0 : Fin 4)) + -3)
              = bump1d (z ((0 : Fin 1), (0 : Fin 4)) + 3) := by
            have := bump1d_neg
              (z ((0 : Fin 1), (0 : Fin 4)) + 3)
            convert this using 2
            ring
          exact h.symm
        · simp [hc']
      · change Gw 1 1 z
          = (starRingEnd ℂ) (Fw 1 (reflFirst z))
            * Fw 1 (secondBlock z)
        simp only [hFw, hGw, Fin.cons_zero, Fin.cons_one]
        exact hfactor11 z)
  rw [Fin.sum_univ_two] at hr
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hr
  simp only [hGw, Fin.cons_zero, Fin.cons_one] at hr
  have h00 : pairwiseMixFamily t (0 + 0) (bumpTest 0) = 1 := by
    show pairwiseMixFamily t 0 (bumpTest 0) = 1
    rw [pairwiseMixFamily_vacuum, bumpTest_zero_apply]
  have h01 : pairwiseMixFamily t (0 + 1) F₁ = -1 := by
    show pairwiseMixFamily t 1 F₁ = -1
    rw [hF₁, pairwiseMixFamily_scaled_shiftedBump1Test]
    exact hkey
  have h10 : pairwiseMixFamily t (1 + 0) G₁₀ = -1 := by
    show pairwiseMixFamily t 1 G₁₀ = -1
    rw [hG₁₀, pairwiseMixFamily_scaled_shiftedBump1Test]
    exact hkey
  have h11 : pairwiseMixFamily t (1 + 1)
        ((c * c) • shiftedProdTest s)
      = ((1 - t : ℝ) : ℂ) := by
    show pairwiseMixFamily t 2 ((c * c) • shiftedProdTest s)
      = ((1 - t : ℝ) : ℂ)
    rw [pairwiseMixFamily_apply]
    have hconst : constantKernelFamily 2
          ((c * c) • shiftedProdTest s) = 1 := by
      rw [constantKernel_reflection_factor 1 1 F₁ F₁
        ((c * c) • shiftedProdTest s) hfactor11]
      have hF1val : constantKernelFamily 1 F₁ = -1 := by
        rw [hF₁]
        simp only [map_smul, smul_eq_mul,
          constantKernel_shiftedBump1Test]
        exact hkey
      rw [hF1val]
      simp
    have hdiag : pairwiseDiagonalFamily 2
          ((c * c) • shiftedProdTest s) = 0 := by
      simp only [map_smul, smul_eq_mul, hs,
        pairwiseDiagonal_shiftedProdTest_witness_eq_zero,
        mul_zero]
    rw [hconst, hdiag]
    simp
  simp only [Fin.val_zero, Fin.val_one] at hr
  rw [h00, h01, h10, h11] at hr
  have hreal : (-t : ℝ) = r := by
    have h1 : (1 : ℂ) + -1 + (-1 + ((1 - t : ℝ) : ℂ))
        = ((-t : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h1] at hr
    exact_mod_cast hr
  linarith

/-! ## Positive seat: pairwise covariance kernel with
manifest reflection positivity -/

/-- Spatial bump on `ℝ³`. -/
noncomputable def spatialBump (ξ : Fin 3 → ℝ) : ℝ :=
  ∏ c, bump1d (ξ c)

/-- Spatial part of a spacetime point. -/
def spatialPart (x : Fin 4 → ℝ) : Fin 3 → ℝ :=
  fun c => x c.succ

/-- Time reflection of a spacetime point. -/
def reflPoint (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun c => if c = 0 then -x c else x c

/-- Spatial bump autocorrelation: manifestly positive
semidefinite in space, a function of spatial difference. -/
noncomputable def spatialAutocorr (x y : Fin 4 → ℝ) : ℝ :=
  ∫ a : Fin 3 → ℝ, spatialBump (spatialPart x - a)
    * spatialBump (spatialPart y - a)

/-- Pairwise covariance kernel: exponential in time
separation, autocorrelation in space. The free-field
covariance shape. -/
noncomputable def pairwiseCovKernel (x y : Fin 4 → ℝ) : ℝ :=
  Real.exp (-|x 0 - y 0|) * spatialAutocorr x y

theorem spatialBump_nonneg (ξ : Fin 3 → ℝ) :
    0 ≤ spatialBump ξ :=
  Finset.prod_nonneg fun _c _ => bump1d_nonneg _

theorem spatialBump_eq_one {ξ : Fin 3 → ℝ}
    (hξ : ∀ c, |ξ c| ≤ 1) : spatialBump ξ = 1 :=
  Finset.prod_eq_one fun c _ => bump1d_eq_one (hξ c)

theorem spatialBump_contDiff :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) spatialBump := by
  unfold spatialBump
  apply contDiff_prod
  intro c _
  exact bump1d_contDiff.comp (contDiff_apply ℝ ℝ c)

theorem integrable_spatialBump_mul_shift
    (ξ η : Fin 3 → ℝ) :
    Integrable (fun a : Fin 3 → ℝ =>
      spatialBump (ξ - a) * spatialBump (η - a)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact ((spatialBump_contDiff.continuous.comp
        (continuous_const.sub continuous_id)).mul
      (spatialBump_contDiff.continuous.comp
        (continuous_const.sub continuous_id)))
  · apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.pi Set.univ fun c => Set.Icc (ξ c - 2) (ξ c + 2))
      (isCompact_univ_pi fun _ => isCompact_Icc)
    intro a ha
    simp only [Function.mem_support, ne_eq] at ha
    by_contra hcon
    apply ha
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      true_implies, not_forall] at hcon
    obtain ⟨c, hc⟩ := hcon
    have hfactor : spatialBump (ξ - a) = 0 := by
      unfold spatialBump
      apply Finset.prod_eq_zero (Finset.mem_univ c)
      apply bump1d_eq_zero
      simp only [Pi.sub_apply]
      rcases not_and_or.mp hc with h | h
      · have h1 : a c < ξ c - 2 := not_le.mp h
        rw [abs_of_pos (by linarith)]
        linarith
      · have h1 : ξ c + 2 < a c := not_le.mp h
        rw [abs_of_neg (by linarith)]
        linarith
    rw [hfactor, zero_mul]

theorem spatialPart_reflPoint (x : Fin 4 → ℝ) :
    spatialPart (reflPoint x) = spatialPart x := by
  funext c
  unfold spatialPart reflPoint
  simp

theorem spatialAutocorr_symm (x y : Fin 4 → ℝ) :
    spatialAutocorr x y = spatialAutocorr y x := by
  unfold spatialAutocorr
  apply integral_congr_ae
  filter_upwards with a
  rw [mul_comm]

theorem spatialAutocorr_add_right (x y b : Fin 4 → ℝ) :
    spatialAutocorr (x + b) (y + b) = spatialAutocorr x y := by
  have hsp : ∀ z : Fin 4 → ℝ,
      spatialPart (z + b) = spatialPart z + spatialPart b := by
    intro z
    funext c
    simp [spatialPart, Pi.add_apply]
  unfold spatialAutocorr
  rw [hsp x, hsp y]
  calc (∫ a : Fin 3 → ℝ,
        spatialBump (spatialPart x + spatialPart b - a)
          * spatialBump (spatialPart y + spatialPart b - a))
      = ∫ a : Fin 3 → ℝ,
          spatialBump (spatialPart x - a)
            * spatialBump (spatialPart y - a) := by
        have h : (∫ a : Fin 3 → ℝ,
              spatialBump (spatialPart x - (a + (-spatialPart b)))
                * spatialBump
                    (spatialPart y - (a + (-spatialPart b))))
            = ∫ a : Fin 3 → ℝ,
                spatialBump (spatialPart x - a)
                  * spatialBump (spatialPart y - a) :=
          integral_add_right_eq_self
            (fun a : Fin 3 → ℝ =>
              spatialBump (spatialPart x - a)
                * spatialBump (spatialPart y - a))
            (-spatialPart b)
        rw [← h]
        apply integral_congr_ae
        filter_upwards with a
        congr 2 <;> funext c <;> simp [Pi.add_apply, Pi.sub_apply] <;> ring

theorem pairwiseCovKernel_symm (x y : Fin 4 → ℝ) :
    pairwiseCovKernel x y = pairwiseCovKernel y x := by
  unfold pairwiseCovKernel
  rw [spatialAutocorr_symm, abs_sub_comm]

/-- Translation invariance: the kernel is a function of
pairwise differences. -/
theorem pairwiseCovKernel_add_right (x y b : Fin 4 → ℝ) :
    pairwiseCovKernel (x + b) (y + b)
      = pairwiseCovKernel x y := by
  unfold pairwiseCovKernel
  rw [spatialAutocorr_add_right]
  congr 2
  simp [Pi.add_apply]

theorem pairwiseCovKernel_nonneg (x y : Fin 4 → ℝ) :
    0 ≤ pairwiseCovKernel x y := by
  unfold pairwiseCovKernel spatialAutocorr
  apply mul_nonneg (Real.exp_nonneg _)
  apply integral_nonneg
  intro a
  exact mul_nonneg (spatialBump_nonneg _) (spatialBump_nonneg _)

/-- Reflected kernel formula on positive-time points. -/
theorem pairwiseCovKernel_reflPoint {x y : Fin 4 → ℝ}
    (hx : 0 < x 0) (hy : 0 < y 0) :
    pairwiseCovKernel (reflPoint x) y
      = Real.exp (-(x 0 + y 0)) * spatialAutocorr x y := by
  unfold pairwiseCovKernel spatialAutocorr
  rw [spatialPart_reflPoint]
  congr 1
  have h0 : reflPoint x 0 = -x 0 := by
    unfold reflPoint
    simp
  rw [h0]
  congr 1
  rw [show (-x 0 - y 0) = -(x 0 + y 0) by ring,
    abs_neg, abs_of_pos (by linarith)]

/-- Reflection positivity of the covariance seat, outright:
the reflected finite matrix is a sum of squares over the
spatial center. -/
theorem pairwiseCovKernel_reflected_psd {k : ℕ}
    (p : Fin k → Fin 4 → ℝ) (hp : ∀ i, 0 < p i 0)
    (c : Fin k → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
        * ((pairwiseCovKernel (reflPoint (p i)) (p j) : ℝ) : ℂ))
      = r := by
  set Φ : Fin k → (Fin 3 → ℝ) → ℂ := fun j a =>
    c j * ((Real.exp (-(p j 0))
      * spatialBump (spatialPart (p j) - a) : ℝ) : ℂ) with hΦ
  refine ⟨∫ a : Fin 3 → ℝ,
      Complex.normSq (∑ j, Φ j a),
    integral_nonneg fun a => Complex.normSq_nonneg _, ?_⟩
  have hterm : ∀ i j : Fin k,
      (starRingEnd ℂ) (c i) * c j
          * ((pairwiseCovKernel (reflPoint (p i)) (p j) : ℝ) : ℂ)
        = ∫ a : Fin 3 → ℝ,
            (starRingEnd ℂ) (Φ i a) * Φ j a := by
    intro i j
    rw [pairwiseCovKernel_reflPoint (hp i) (hp j)]
    unfold spatialAutocorr
    have hcast : (((∫ a : Fin 3 → ℝ,
          spatialBump (spatialPart (p i) - a)
            * spatialBump (spatialPart (p j) - a) : ℝ)) : ℂ)
        = ∫ a : Fin 3 → ℝ,
            ((spatialBump (spatialPart (p i) - a)
              * spatialBump (spatialPart (p j) - a) : ℝ) : ℂ) :=
      integral_ofReal.symm
    simp only [Complex.ofReal_mul]
    rw [hcast, ← integral_const_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with a
    rw [hΦ]
    simp only [map_mul, Complex.conj_ofReal]
    push_cast
    rw [show (-(p i 0 + p j 0) : ℂ)
        = (-(p i 0) : ℂ) + (-(p j 0) : ℂ) by push_cast; ring,
      Complex.exp_add]
    ring_nf
  have hint : ∀ i j : Fin k,
      Integrable (fun a : Fin 3 → ℝ =>
        (starRingEnd ℂ) (Φ i a) * Φ j a) := by
    intro i j
    have hbase := (integrable_spatialBump_mul_shift
      (spatialPart (p i)) (spatialPart (p j))).ofReal.const_mul
      ((starRingEnd ℂ) (c i) * c j
        * ((Real.exp (-(p i 0 + p j 0)) : ℝ) : ℂ))
    refine hbase.congr ?_
    filter_upwards with a
    rw [hΦ]
    simp only [map_mul, Complex.conj_ofReal, Pi.mul_apply]
    push_cast
    rw [show (-(p i 0 + p j 0) : ℂ)
        = (-(p i 0) : ℂ) + (-(p j 0) : ℂ) by push_cast; ring,
      Complex.exp_add]
    ring_nf
    norm_cast
  calc (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
        * ((pairwiseCovKernel (reflPoint (p i)) (p j) : ℝ) : ℂ))
      = ∑ i, ∑ j, ∫ a : Fin 3 → ℝ,
          (starRingEnd ℂ) (Φ i a) * Φ j a :=
        Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => hterm i j
    _ = ∫ a : Fin 3 → ℝ, ∑ i, ∑ j,
          (starRingEnd ℂ) (Φ i a) * Φ j a := by
        rw [integral_finsetSum _ (fun i _ =>
          integrable_finsetSum _ fun j _ => hint i j)]
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_finsetSum _ (fun j _ => hint i j)]
    _ = ((∫ a : Fin 3 → ℝ,
          Complex.normSq (∑ j, Φ j a) : ℝ) : ℂ) := by
        have hcast : (((∫ a : Fin 3 → ℝ,
              Complex.normSq (∑ j, Φ j a) : ℝ)) : ℂ)
            = ∫ a : Fin 3 → ℝ,
                ((Complex.normSq (∑ j, Φ j a) : ℝ) : ℂ) :=
          integral_ofReal.symm
        rw [hcast]
        apply integral_congr_ae
        filter_upwards with a
        rw [Complex.normSq_eq_conj_mul_self, map_sum,
          Finset.sum_mul_sum]

/-- Diagonal nondegeneracy: the kernel at coincident points
is at least `8`, the volume of the spatial unit box. -/
theorem pairwiseCovKernel_self_ge (x : Fin 4 → ℝ) :
    8 ≤ pairwiseCovKernel x x := by
  unfold pairwiseCovKernel spatialAutocorr
  have hexp : Real.exp (-|x 0 - x 0|) = 1 := by simp
  rw [hexp, one_mul]
  have hbox : (∫ a in Set.pi Set.univ
        (fun c : Fin 3 =>
          Set.Icc (spatialPart x c - 1) (spatialPart x c + 1)),
        spatialBump (spatialPart x - a)
          * spatialBump (spatialPart x - a))
      = ∏ _c : Fin 3, (2 : ℝ) := by
    rw [setIntegral_congr_fun
      (MeasurableSet.pi Set.countable_univ
        fun _ _ => measurableSet_Icc)
      (fun a ha => show spatialBump (spatialPart x - a)
          * spatialBump (spatialPart x - a) = 1 from by
        have h1 : spatialBump (spatialPart x - a) = 1 :=
          spatialBump_eq_one (fun c => by
            have hc := ha c (Set.mem_univ c)
            simp only [Set.mem_Icc] at hc
            simp only [Pi.sub_apply, abs_le]
            constructor <;> linarith [hc.1, hc.2])
        rw [h1, mul_one])]
    rw [setIntegral_const, smul_eq_mul, mul_one]
    simp only [MeasureTheory.Measure.real,
      MeasureTheory.volume_pi_pi, Real.volume_Icc]
    norm_num [Finset.prod_const, Finset.card_univ]
  have hle : (∫ a in Set.pi Set.univ
        (fun c : Fin 3 =>
          Set.Icc (spatialPart x c - 1) (spatialPart x c + 1)),
        spatialBump (spatialPart x - a)
          * spatialBump (spatialPart x - a))
      ≤ ∫ a : Fin 3 → ℝ, spatialBump (spatialPart x - a)
          * spatialBump (spatialPart x - a) :=
    setIntegral_le_integral
      (integrable_spatialBump_mul_shift _ _)
      (Filter.Eventually.of_forall fun a =>
        mul_nonneg (spatialBump_nonneg _) (spatialBump_nonneg _))
  rw [hbox] at hle
  refine le_trans ?_ hle
  norm_num [Finset.prod_const, Finset.card_univ]

theorem pairwiseCovKernel_timeShift (x y : Fin 4 → ℝ)
    (T : ℝ) :
    pairwiseCovKernel x
        (y + fun c => if c = 0 then T else 0)
      = Real.exp (-|x 0 - (y 0 + T)|) * spatialAutocorr x y := by
  unfold pairwiseCovKernel spatialAutocorr
  have hsp : spatialPart (y + fun c => if c = 0 then T else 0)
      = spatialPart y := by
    funext c
    simp [spatialPart, Pi.add_apply]
  rw [hsp]
  congr 2

/-- Exponential decay under time separation: the covariance
seat clusters at the two-point level. -/
theorem pairwiseCovKernel_tendsto_timeShift
    (x y : Fin 4 → ℝ) :
    Tendsto (fun T : ℝ => pairwiseCovKernel x
        (y + fun c => if c = 0 then T else 0))
      atTop (nhds 0) := by
  have hformula : ∀ T : ℝ, pairwiseCovKernel x
        (y + fun c => if c = 0 then T else 0)
      = Real.exp (-|x 0 - (y 0 + T)|) * spatialAutocorr x y :=
    fun T => pairwiseCovKernel_timeShift x y T
  rw [tendsto_congr' (Filter.Eventually.of_forall hformula)]
  have hbound : ∀ T : ℝ,
      ‖Real.exp (-|x 0 - (y 0 + T)|) * spatialAutocorr x y‖
        ≤ Real.exp (x 0 - y 0) * Real.exp (-T)
          * |spatialAutocorr x y| := by
    intro T
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-|x 0 - (y 0 + T)|)
        ≤ Real.exp (x 0 - y 0) * Real.exp (-T) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h2 : -(x 0 - (y 0 + T)) ≤ |x 0 - (y 0 + T)| :=
        neg_le_abs _
      linarith
    calc Real.exp (-|x 0 - (y 0 + T)|) * |spatialAutocorr x y|
        ≤ (Real.exp (x 0 - y 0) * Real.exp (-T))
            * |spatialAutocorr x y| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = Real.exp (x 0 - y 0) * Real.exp (-T)
            * |spatialAutocorr x y| := by ring
  have hlim : Tendsto (fun T : ℝ =>
        Real.exp (x 0 - y 0) * Real.exp (-T)
          * |spatialAutocorr x y|)
      atTop (nhds 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul
      (Real.exp (x 0 - y 0) * |spatialAutocorr x y|)
    simp only [mul_zero] at h
    exact h.congr fun T => by ring
  exact squeeze_zero_norm hbound hlim

end ThetLogos
