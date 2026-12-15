import ThetLogos.OrthogonalReflectionWickSeatPin

/-!
# Ledger 326 — general orthogonal covariance / Wick lift discharged
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Both seats left named in ledger 325 are discharged outright.
General orthogonal covariance: the diagonal action of an
orthogonal `R` preserves the dot product on the whole tuple
space, hence has `|det| = 1`, hence preserves Haar measure and
the integral. Wick lift: an explicit compactly supported smooth
bump, product over coordinates, is Schwartz, factorizes over
points, and has nonzero one-point integral. With reduced
obligations v2 thereby inhabited outright, the constant kernel
carries full obligations, an OS bundle, and NonGaussianity
unconditionally.

FENCE ON ITS FACE: the constant kernel is the deterministic
constant field. This inhabitant is degenerate — no dynamics, no
mass gap, no continuum limit, NOT interacting continuum
QFT/Yang–Mills/Clay. What is proved is that the OS seat is
inhabited by this candidate; the interacting/continuum road
remains FRONTIER.
-/
open MeasureTheory Filter
namespace ThetLogos

/-- One-dimensional smooth bump: `1` on `[-1,1]`, `0` outside
`(-2,2)`, nonnegative. -/
noncomputable def bump1d (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - t) * Real.smoothTransition (2 + t)

theorem bump1d_nonneg (t : ℝ) : 0 ≤ bump1d t :=
  mul_nonneg (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.nonneg _)

theorem bump1d_eq_one {t : ℝ} (ht : |t| ≤ 1) : bump1d t = 1 := by
  rw [abs_le] at ht
  unfold bump1d
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem bump1d_eq_zero {t : ℝ} (ht : 2 ≤ |t|) : bump1d t = 0 := by
  unfold bump1d
  rcases le_or_gt 2 t with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (x := 2 - t) (by linarith),
      zero_mul]
  · have ht2 : t ≤ -2 := by
      rcases le_or_gt 0 t with h0 | h0
      · rw [abs_of_nonneg h0] at ht; linarith
      · rw [abs_of_neg h0] at ht; linarith
    rw [Real.smoothTransition.zero_of_nonpos (x := 2 + t) (by linarith),
      mul_zero]

theorem bump1d_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) bump1d := by
  unfold bump1d
  fun_prop

/-- Coordinate-product bump on `n` Euclidean points (real). -/
noncomputable def bumpProd (n : ℕ) (z : Fin n × Fin 4 → ℝ) : ℝ :=
  ∏ p, bump1d (z p)

theorem bumpProd_nonneg (n : ℕ) (z : Fin n × Fin 4 → ℝ) :
    0 ≤ bumpProd n z :=
  Finset.prod_nonneg fun _p _ => bump1d_nonneg _

theorem bumpProd_eq_one {n : ℕ} {z : Fin n × Fin 4 → ℝ}
    (hz : ∀ p, |z p| ≤ 1) : bumpProd n z = 1 :=
  Finset.prod_eq_one fun p _ => bump1d_eq_one (hz p)

theorem bumpProd_contDiff (n : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bumpProd n) := by
  unfold bumpProd
  apply contDiff_prod
  intro p _
  exact bump1d_contDiff.comp (contDiff_apply ℝ ℝ p)

theorem bumpProd_hasCompactSupport (n : ℕ) :
    HasCompactSupport (bumpProd n) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (K := Set.pi Set.univ fun _ => Set.Icc (-2 : ℝ) 2)
    (isCompact_univ_pi fun _ => isCompact_Icc)
  intro z hz
  simp only [Function.mem_support, ne_eq] at hz
  by_contra hcon
  apply hz
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies,
      not_forall] at hcon
  obtain ⟨p, hp⟩ := hcon
  unfold bumpProd
  apply Finset.prod_eq_zero (Finset.mem_univ p)
  apply bump1d_eq_zero
  rcases not_and_or.mp hp with h | h
  · rw [abs_of_neg (by linarith : z p < 0)]; linarith [not_le.mp h]
  · rw [abs_of_nonneg (by linarith : 0 ≤ z p)]; linarith [not_le.mp h]

/-- The bump as a Schwartz test function (complex-valued). -/
noncomputable def bumpTest (n : ℕ) : EucTest n :=
  ((bumpProd_hasCompactSupport n).comp_left
    (g := fun r : ℝ => (r : ℂ)) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (bumpProd_contDiff n))

theorem bumpTest_apply (n : ℕ) (z : Fin n × Fin 4 → ℝ) :
    bumpTest n z = (bumpProd n z : ℂ) := rfl

/-- The one-point bump integral is strictly positive: the bump
is `1` on the unit box, nonnegative everywhere. -/
theorem integral_bumpProd_one_pos : 0 < ∫ z : Fin 1 × Fin 4 → ℝ,
    bumpProd 1 z := by
  have hint : Integrable (bumpProd 1) :=
    (bumpProd_contDiff 1).continuous.integrable_of_hasCompactSupport
      (bumpProd_hasCompactSupport 1)
  have hbox : (∫ z in Set.pi Set.univ
        (fun _ : Fin 1 × Fin 4 => Set.Icc (-1 : ℝ) 1), bumpProd 1 z)
      = ∏ _p : Fin 1 × Fin 4, (2 : ℝ) := by
    rw [setIntegral_congr_fun (MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Icc)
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
  refine lt_of_lt_of_le ?_ hle
  positivity

theorem constantKernel_bumpTest_one_ne_zero :
    constantKernelFamily 1 (bumpTest 1) ≠ 0 := by
  rw [constantKernelFamily_apply]
  have h : (∫ z : Fin 1 × Fin 4 → ℝ, bumpTest 1 z)
      = ((∫ z, bumpProd 1 z : ℝ) : ℂ) := by
    calc (∫ z : Fin 1 × Fin 4 → ℝ, bumpTest 1 z)
        = ∫ z : Fin 1 × Fin 4 → ℝ, (bumpProd 1 z : ℂ) := by
          apply integral_congr_ae
          filter_upwards with z
          rw [bumpTest_apply]
      _ = ((∫ z, bumpProd 1 z : ℝ) : ℂ) := integral_ofReal
  rw [h]
  exact_mod_cast integral_bumpProd_one_pos.ne'

/-- Point factorization of the bump: product over points. -/
theorem bumpProd_factor (n : ℕ) (z : Fin n × Fin 4 → ℝ) :
    bumpProd n z
      = ∏ i : Fin n, bumpProd 1 (fun p => z (i, p.2)) := by
  unfold bumpProd
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.prod_prod_type]
  simp

theorem bumpTest_twoPoint_factor (z : Fin 2 × Fin 4 → ℝ) :
    bumpTest 2 z = bumpTest 1 (fun p => z ((0 : Fin 2), p.2))
      * bumpTest 1 (fun p => z ((1 : Fin 2), p.2)) := by
  rw [bumpTest_apply, bumpTest_apply, bumpTest_apply,
    bumpProd_factor 2 z, Fin.prod_univ_two]
  push_cast
  ring

theorem bumpTest_fourPoint_factor (z : Fin 4 × Fin 4 → ℝ) :
    bumpTest 4 z = bumpTest 1 (fun p => z ((0 : Fin 4), p.2))
      * bumpTest 1 (fun p => z ((1 : Fin 4), p.2))
      * bumpTest 1 (fun p => z ((2 : Fin 4), p.2))
      * bumpTest 1 (fun p => z ((3 : Fin 4), p.2)) := by
  rw [bumpTest_apply, bumpTest_apply, bumpTest_apply, bumpTest_apply,
    bumpTest_apply, bumpProd_factor 4 z, Fin.prod_univ_four]
  push_cast
  ring

/-- The Wick lift seat, discharged outright by the bump. -/
theorem wickLiftSeat_outright : WickLiftSeat where
  exists_lift := ⟨bumpTest 1, bumpTest 2, bumpTest 4,
    bumpTest_twoPoint_factor, bumpTest_fourPoint_factor,
    constantKernel_bumpTest_one_ne_zero⟩

/-- Diagonal action of `R` on tuples, as a linear map. -/
def diagLinear {n : ℕ} (R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) :
    (Fin n × Fin 4 → ℝ) →ₗ[ℝ] (Fin n × Fin 4 → ℝ) where
  toFun x p := R (fun c => x (p.1, c)) p.2
  map_add' x y := by
    funext p
    show R (fun c => (x + y) (p.1, c)) p.2
      = R (fun c => x (p.1, c)) p.2 + R (fun c => y (p.1, c)) p.2
    have e : (fun c => (x + y) (p.1, c))
        = (fun c => x (p.1, c)) + (fun c => y (p.1, c)) := by
      funext c; simp [Pi.add_apply]
    rw [e, map_add]
    rfl
  map_smul' a x := by
    funext p
    show R (fun c => (a • x) (p.1, c)) p.2
      = a • R (fun c => x (p.1, c)) p.2
    have e : (fun c => (a • x) (p.1, c))
        = a • (fun c => x (p.1, c)) := by
      funext c; simp [Pi.smul_apply]
    rw [e, map_smul]
    rfl

theorem diagLinear_apply {n : ℕ}
    (R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (x : Fin n × Fin 4 → ℝ)
    (p : Fin n × Fin 4) :
    diagLinear R x p = R (fun c => x (p.1, c)) p.2 := rfl

/-- Orthogonal `R` acts orthogonally on the whole tuple space. -/
theorem diagLinear_preserves_dot {n : ℕ}
    {R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)} (hR : IsOrthogonal R)
    (x y : Fin n × Fin 4 → ℝ) :
    (∑ p, diagLinear R x p * diagLinear R y p) = ∑ p, x p * y p := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  exact hR _ _

/-- A dot-product-preserving linear map on `ι → ℝ` has
`|det| = 1`: its matrix satisfies `AᵀA = 1`. -/
theorem abs_det_eq_one_of_preserves_dot {ι : Type*} [Fintype ι]
    [DecidableEq ι] {L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
    (hL : ∀ x y, (∑ i, L x i * L y i) = ∑ i, x i * y i) :
    |LinearMap.det L| = 1 := by
  set A := LinearMap.toMatrix' L with hA
  have hAA : A.transpose * A = 1 := by
    ext i j
    have h := hL (Pi.single i 1) (Pi.single j 1)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hA,
      LinearMap.toMatrix'_apply, Pi.single_apply] at h ⊢
    by_cases hij : i = j
    · subst hij
      simpa using h
    · have h0 : (∑ x, (if x = i then (1 : ℝ) else 0)
          * if x = j then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        by_cases hx : x = i
        · subst hx; simp [hij]
        · simp [hx]
      rw [h, h0]
      simp [Matrix.one_apply_ne hij]
  have hdet : (LinearMap.det L) ^ 2 = 1 := by
    have h1 : A.det ^ 2 = 1 := by
      have := congrArg Matrix.det hAA
      simpa [Matrix.det_mul, Matrix.det_transpose, sq] using this
    rwa [hA, LinearMap.det_toMatrix'] at h1
  have := sq_eq_one_iff.mp hdet
  rcases this with h | h <;> rw [h] <;> norm_num

theorem abs_det_diagLinear {n : ℕ}
    {R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)} (hR : IsOrthogonal R) :
    |LinearMap.det (diagLinear (n := n) R)| = 1 :=
  abs_det_eq_one_of_preserves_dot (diagLinear_preserves_dot hR)

/-- Pure-orthogonal integral invariance, outright. -/
theorem integral_diagLinear {n : ℕ}
    {R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)} (hR : IsOrthogonal R)
    (Φ : (Fin n × Fin 4 → ℝ) → ℂ) :
    (∫ x, Φ (diagLinear R x)) = ∫ x, Φ x := by
  have hdet := abs_det_diagLinear (n := n) hR
  have hne : LinearMap.det (diagLinear (n := n) R) ≠ 0 := by
    intro h0; rw [h0] at hdet; norm_num at hdet
  have hmap : Measure.map (diagLinear (n := n) R) volume = volume := by
    rw [MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar volume hne]
    have : |(LinearMap.det (diagLinear (n := n) R))⁻¹| = 1 := by
      rw [abs_inv, hdet, inv_one]
    rw [this]
    simp
  have hcont : Continuous (diagLinear (n := n) R) :=
    LinearMap.continuous_of_finiteDimensional _
  let e := ((diagLinear (n := n) R).equivOfDetNeZero hne).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume :=
    ⟨e.measurable, by rw [show ⇑e = diagLinear (n := n) R from rfl]; exact hmap⟩
  exact hmp.integral_comp' Φ

/-- General orthogonal covariance, discharged outright. -/
theorem constantKernel_covariant_outright (n : ℕ)
    (R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (hR : IsOrthogonal R)
    (b : Fin 4 → ℝ) (F F' : EucTest n)
    (hF : ∀ x, F' x = F (euclidMotion R b x)) :
    constantKernelFamily n F' = constantKernelFamily n F := by
  apply constantKernel_covariant_of_pureOrthogonal _ n R hR b F F' hF
  intro m R' hR' Φ
  have heq : (fun x => Φ (euclidMotion R' 0 x))
      = fun x => Φ (diagLinear R' x) := by
    funext x
    congr 1
    funext p
    simp [euclidMotion, diagLinear_apply]
  rw [heq]
  exact integral_diagLinear hR' Φ

/-- Reduced obligations v2, inhabited outright. -/
theorem reduced2_outright : ConstantKernelReduced2Obligations where
  covariant := constantKernel_covariant_outright
  wickLift := wickLiftSeat_outright

/-- Full constant-kernel obligations, unconditional. -/
theorem constantKernel_obligations_outright :
    ConstantKernelObligations :=
  obligations_of_reduced2 reduced2_outright

/-- An OS bundle for the constant kernel, unconditional.
Fence: deterministic constant field candidate. -/
theorem exists_osBundle_constantKernel_outright :
    ∃ B : OSBundle, B.S = constantKernelFamily :=
  exists_osBundle_of_reduced2 reduced2_outright

/-- NonGaussianity of the constant kernel, unconditional.
Fence: deterministic constant field, not interacting dynamics. -/
theorem nonGaussian_constantKernel_outright :
    NonGaussian constantKernelFamily :=
  nonGaussian_of_reduced2 reduced2_outright

/-- Kill: orthogonal covariance does not force `R = id` —
coordinate permutations act nontrivially. -/
theorem orthogonal_not_id :
    ∃ R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ), IsOrthogonal R ∧
      R ≠ LinearMap.id := by
  refine ⟨coordPermLinear (Equiv.swap 0 1),
    isOrthogonal_coordPerm _, ?_⟩
  intro h
  have h1 := LinearMap.congr_fun h (Pi.single 0 1)
  have := congrFun h1 0
  simp [coordPermLinear] at this

/-- Kill: the bump witness is not constant — nonzero integral
does not come from a constant test function. -/
theorem bumpTest_not_constant :
    bumpTest 1 0 ≠ bumpTest 1 (fun _ => 3) := by
  rw [bumpTest_apply, bumpTest_apply]
  have h0 : bumpProd 1 0 = 1 :=
    bumpProd_eq_one fun p => by simp
  have h3 : bumpProd 1 (fun _ => 3) = 0 := by
    unfold bumpProd
    apply Finset.prod_eq_zero (Finset.mem_univ ((0 : Fin 1), (0 : Fin 4)))
    exact bump1d_eq_zero (by norm_num)
  rw [h0, h3]
  norm_num

end ThetLogos
