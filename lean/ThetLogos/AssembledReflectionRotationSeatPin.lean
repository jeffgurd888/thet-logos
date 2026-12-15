import ThetLogos.GaussianWickLiftSeatPin

/-!
# Ledger 332 — assembled reflection positivity / rotation covariance, priced
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledger 331 left two named gaps in the Gaussian Wick family:
reflection positivity of the assembled family, and rotation
covariance (the covariance seat breaks `O(4)`). This brick
prices both, and finds they do not come from the same naive
kernel:

* Assembled reflection positivity in degrees `≤ 1` for the
  ledger-330/331 seat, outright: the vacuum/one-point
  reflected Gram form is `|a|²` plus the reflected
  covariance Gram form of ledger 330, hence nonnegative.
  The reflected two-point Wick kernel is also priced
  exactly: pairings inside the reflected block see the
  unreflected covariance.
* A rotation-covariant radial seat:
  `exp(-|x-y|²)` and `exp(-|x-y|)` are symmetric,
  translation invariant, and invariant under every
  orthogonal motion outright, with diagonal `1` and
  exponential/Gaussian decay under time separation.
* Kill at full volume: the radial Gaussian kernel is NOT
  reflection positive. On the time axis at times `1, 2`
  its reflected matrix is
  `[[exp(-4), exp(-9)], [exp(-9), exp(-16)]]`, and the
  witness coefficients `(1, -exp(7))` give the negative
  value `exp(-4) - exp(-2)`. Rotation covariance bought
  with a Gaussian profile pays with reflection positivity.
  The radial exponential profile, by contrast, is rank-one
  on the reflected time axis, hence positive there.
* The radial seat is distinct from the ledger-330 seat
  (diagonal `1` against `≥ 8`).

FENCE ON ITS FACE: assembled reflection positivity is
proved here only in degrees `≤ 1` (plus the exact reflected
two-point Wick formula), not for the full Wick family; the
radial kernels are two-point kernels, not Schwinger
families; no kernel here is simultaneously rotation
covariant and reflection positive in general position, no
mass gap, no continuum limit, NOT continuum
QFT/Yang–Mills/Clay. FRONTIER: full assembled reflection
positivity for the Wick family, a rotation-covariant
reflection-positive covariance (free-field Bessel kernel
type), uniform clustering continuum limit, mass-gap seat
non-degenerate.
-/
open MeasureTheory Filter Topology
namespace ThetLogos

/-! ## Euclidean squared distance and radial kernels -/

/-- Squared Euclidean distance on `ℝ⁴`. -/
def euclidSqDist (x y : Fin 4 → ℝ) : ℝ :=
  ∑ c, (x c - y c) ^ 2

/-- Spatial squared distance (coordinates `1, 2, 3`). -/
def spatialSqDist (x y : Fin 4 → ℝ) : ℝ :=
  ∑ c : Fin 3, (x c.succ - y c.succ) ^ 2

/-- Rotation-covariant radial Gaussian covariance kernel. -/
noncomputable def radialGaussianKernel (x y : Fin 4 → ℝ) : ℝ :=
  Real.exp (-euclidSqDist x y)

/-- Rotation-covariant radial exponential covariance kernel. -/
noncomputable def radialExpKernel (x y : Fin 4 → ℝ) : ℝ :=
  Real.exp (-Real.sqrt (euclidSqDist x y))

/-- Point on the time axis. -/
def axisPoint (t : ℝ) : Fin 4 → ℝ :=
  fun c => if c = 0 then t else 0

theorem euclidSqDist_nonneg (x y : Fin 4 → ℝ) :
    0 ≤ euclidSqDist x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem euclidSqDist_self (x : Fin 4 → ℝ) :
    euclidSqDist x x = 0 := by
  simp [euclidSqDist]

theorem euclidSqDist_symm (x y : Fin 4 → ℝ) :
    euclidSqDist x y = euclidSqDist y x := by
  unfold euclidSqDist
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem euclidSqDist_add_right (x y b : Fin 4 → ℝ) :
    euclidSqDist (x + b) (y + b) = euclidSqDist x y := by
  unfold euclidSqDist
  apply Finset.sum_congr rfl
  intro c _
  simp [Pi.add_apply]

theorem euclidSqDist_eq (x y : Fin 4 → ℝ) :
    euclidSqDist x y
      = (∑ c, x c * x c) - 2 * (∑ c, x c * y c)
        + ∑ c, y c * y c := by
  unfold euclidSqDist
  rw [Finset.sum_congr rfl (g := fun c =>
    x c * x c - 2 * (x c * y c) + y c * y c)
    (fun c _ => by ring)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]

/-- Orthogonal motions preserve squared distance outright:
this is the rotation-covariance seat. -/
theorem euclidSqDist_orthogonal
    (R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (hR : IsOrthogonal R)
    (x y : Fin 4 → ℝ) :
    euclidSqDist (R x) (R y) = euclidSqDist x y := by
  rw [euclidSqDist_eq, euclidSqDist_eq, hR x x, hR x y, hR y y]

theorem euclidSqDist_motion
    (R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (hR : IsOrthogonal R)
    (b x y : Fin 4 → ℝ) :
    euclidSqDist (fun c => R x c + b c) (fun c => R y c + b c)
      = euclidSqDist x y := by
  have h : (fun c => R x c + b c) = R x + b := rfl
  have h' : (fun c => R y c + b c) = R y + b := rfl
  rw [h, h', euclidSqDist_add_right, euclidSqDist_orthogonal R hR]

theorem euclidSqDist_eq_zero_iff (x y : Fin 4 → ℝ) :
    euclidSqDist x y = 0 ↔ x = y := by
  constructor
  · intro h
    funext c
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg
      (fun c _ => sq_nonneg (x c - y c))).mp h c (Finset.mem_univ c)
    have : x c - y c = 0 := pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp hsum
    linarith
  · intro h
    rw [h, euclidSqDist_self]

theorem euclidSqDist_reflPoint (x y : Fin 4 → ℝ) :
    euclidSqDist (reflPoint x) y
      = (x 0 + y 0) ^ 2 + spatialSqDist x y := by
  unfold euclidSqDist spatialSqDist reflPoint
  rw [Fin.sum_univ_succ]
  simp only [Fin.isValue, Fin.succ_zero_eq_one]
  congr 1
  simp only [Fin.isValue, ↓reduceIte]
  ring

theorem spatialSqDist_axisPoint (s t : ℝ) :
    spatialSqDist (axisPoint s) (axisPoint t) = 0 := by
  unfold spatialSqDist axisPoint
  simp [Fin.succ_ne_zero]

theorem axisPoint_zero_apply (t : ℝ) : axisPoint t 0 = t := by
  simp [axisPoint]

/-! ## Radial Gaussian kernel: covariance outright -/

theorem radialGaussianKernel_pos (x y : Fin 4 → ℝ) :
    0 < radialGaussianKernel x y :=
  Real.exp_pos _

theorem radialGaussianKernel_le_one (x y : Fin 4 → ℝ) :
    radialGaussianKernel x y ≤ 1 := by
  unfold radialGaussianKernel
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  have := euclidSqDist_nonneg x y
  linarith

theorem radialGaussianKernel_self (x : Fin 4 → ℝ) :
    radialGaussianKernel x x = 1 := by
  simp [radialGaussianKernel, euclidSqDist_self]

theorem radialGaussianKernel_symm (x y : Fin 4 → ℝ) :
    radialGaussianKernel x y = radialGaussianKernel y x := by
  unfold radialGaussianKernel
  rw [euclidSqDist_symm]

theorem radialGaussianKernel_add_right (x y b : Fin 4 → ℝ) :
    radialGaussianKernel (x + b) (y + b)
      = radialGaussianKernel x y := by
  unfold radialGaussianKernel
  rw [euclidSqDist_add_right]

theorem radialGaussianKernel_motion
    (R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (hR : IsOrthogonal R)
    (b x y : Fin 4 → ℝ) :
    radialGaussianKernel (fun c => R x c + b c)
        (fun c => R y c + b c)
      = radialGaussianKernel x y := by
  unfold radialGaussianKernel
  rw [euclidSqDist_motion R hR]

theorem radialGaussianKernel_eq_one_iff (x y : Fin 4 → ℝ) :
    radialGaussianKernel x y = 1 ↔ x = y := by
  unfold radialGaussianKernel
  rw [← Real.exp_zero, Real.exp_eq_exp]
  constructor
  · intro h
    exact (euclidSqDist_eq_zero_iff x y).mp (by linarith [h])
  · intro h
    rw [(euclidSqDist_eq_zero_iff x y).mpr h]
    simp

theorem radialGaussianKernel_axisPoint (s t : ℝ) :
    radialGaussianKernel (axisPoint s) (axisPoint t)
      = Real.exp (-(s - t) ^ 2) := by
  unfold radialGaussianKernel euclidSqDist axisPoint
  rw [Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero]

theorem radialGaussianKernel_refl_axisPoint (s t : ℝ) :
    radialGaussianKernel (reflPoint (axisPoint s)) (axisPoint t)
      = Real.exp (-(s + t) ^ 2) := by
  unfold radialGaussianKernel
  rw [euclidSqDist_reflPoint, spatialSqDist_axisPoint,
    axisPoint_zero_apply, axisPoint_zero_apply, add_zero]

theorem radialGaussianKernel_self_timeShift (x : Fin 4 → ℝ)
    (T : ℝ) :
    radialGaussianKernel x
        (x + fun c => if c = 0 then T else 0)
      = Real.exp (-T ^ 2) := by
  unfold radialGaussianKernel euclidSqDist
  rw [Fin.sum_univ_succ]
  simp [Pi.add_apply, Fin.succ_ne_zero]

theorem radialGaussianKernel_tendsto_timeShift
    (x : Fin 4 → ℝ) :
    Tendsto (fun T : ℝ => radialGaussianKernel x
        (x + fun c => if c = 0 then T else 0))
      atTop (nhds 0) := by
  have hformula : ∀ T : ℝ, radialGaussianKernel x
        (x + fun c => if c = 0 then T else 0)
      = Real.exp (-T ^ 2) :=
    fun T => radialGaussianKernel_self_timeShift x T
  rw [tendsto_congr' (Eventually.of_forall hformula)]
  have hbot : Tendsto (fun T : ℝ => -T ^ 2) atTop atBot := by
    have h : Tendsto (fun T : ℝ => T ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)
    simpa only [Pi.neg_def] using tendsto_neg_atBot_iff.mpr h
  exact Real.tendsto_exp_atBot.comp hbot

/-! ## Radial exponential kernel -/

theorem radialExpKernel_pos (x y : Fin 4 → ℝ) :
    0 < radialExpKernel x y :=
  Real.exp_pos _

theorem radialExpKernel_self (x : Fin 4 → ℝ) :
    radialExpKernel x x = 1 := by
  simp [radialExpKernel, euclidSqDist_self]

theorem radialExpKernel_symm (x y : Fin 4 → ℝ) :
    radialExpKernel x y = radialExpKernel y x := by
  unfold radialExpKernel
  rw [euclidSqDist_symm]

theorem radialExpKernel_motion
    (R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (hR : IsOrthogonal R)
    (b x y : Fin 4 → ℝ) :
    radialExpKernel (fun c => R x c + b c)
        (fun c => R y c + b c)
      = radialExpKernel x y := by
  unfold radialExpKernel
  rw [euclidSqDist_motion R hR]

theorem radialExpKernel_refl_axisPoint (s t : ℝ) :
    radialExpKernel (reflPoint (axisPoint s)) (axisPoint t)
      = Real.exp (-|s + t|) := by
  unfold radialExpKernel
  rw [euclidSqDist_reflPoint, spatialSqDist_axisPoint,
    axisPoint_zero_apply, axisPoint_zero_apply, add_zero,
    Real.sqrt_sq_eq_abs]

/-- On the reflected time axis the radial exponential kernel
is rank-one, hence its finite reflected Gram form is a
square: reflection positivity on the axis, outright. -/
theorem radialExpKernel_axis_reflected_psd {k : ℕ}
    (t : Fin k → ℝ) (ht : ∀ i, 0 < t i) (c : Fin k → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
        * ((radialExpKernel (reflPoint (axisPoint (t i)))
            (axisPoint (t j)) : ℝ) : ℂ))
      = r := by
  refine ⟨Complex.normSq
      (∑ j, c j * ((Real.exp (-(t j)) : ℝ) : ℂ)),
    Complex.normSq_nonneg _, ?_⟩
  rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [radialExpKernel_refl_axisPoint,
    abs_of_pos (by linarith [ht i, ht j] : (0:ℝ) < t i + t j)]
  simp only [map_mul, Complex.conj_ofReal]
  push_cast
  rw [show (-(t i + t j) : ℂ) = (-(t i) : ℂ) + (-(t j) : ℂ) by
    push_cast; ring, Complex.exp_add]
  ring

theorem radialGaussianKernel_ne_radialExpKernel :
    radialGaussianKernel ≠ radialExpKernel := by
  intro h
  have hval := congrFun (congrFun h (axisPoint 2)) (axisPoint 0)
  rw [radialGaussianKernel_axisPoint] at hval
  have hexp : radialExpKernel (axisPoint 2) (axisPoint 0)
      = Real.exp (-2) := by
    unfold radialExpKernel euclidSqDist axisPoint
    rw [Fin.sum_univ_succ]
    simp [Fin.succ_ne_zero, Real.sqrt_sq_eq_abs]
  rw [hexp] at hval
  have hreal : (-(2 - 0 : ℝ) ^ 2) = -2 := by
    have := Real.exp_injective hval
    exact this
  norm_num at hreal

theorem radialGaussianKernel_ne_pairwiseCovKernel :
    radialGaussianKernel ≠ pairwiseCovKernel := by
  intro h
  have hval := congrFun (congrFun h 0) 0
  rw [radialGaussianKernel_self] at hval
  have hge := pairwiseCovKernel_self_ge (0 : Fin 4 → ℝ)
  linarith

/-! ## Kill: radial Gaussian reflection positivity fails -/

/-- **Kill.** The rotation-covariant radial Gaussian kernel
is not reflection positive: the two-point reflected matrix
on the time axis at times `1, 2` has a negative quadratic
form. Rotation covariance with a Gaussian profile pays with
reflection positivity. -/
theorem radialGaussianKernel_not_reflectionPositive :
    ¬ ∀ {k : ℕ} (p : Fin k → Fin 4 → ℝ),
      (∀ i, 0 < p i 0) → ∀ c : Fin k → ℂ,
      ∃ r : ℝ, 0 ≤ r ∧
        (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
          * ((radialGaussianKernel (reflPoint (p i)) (p j) : ℝ) : ℂ))
        = r := by
  intro h
  obtain ⟨r, hr, heq⟩ := h (k := 2)
    (fun i => axisPoint (i.val + 1))
    (by intro i; fin_cases i <;> simp [axisPoint])
    ![1, -((Real.exp 7 : ℝ) : ℂ)]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at heq
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] at heq
  have h11 : radialGaussianKernel
        (reflPoint (axisPoint ((0 : Fin 2).val + 1)))
        (axisPoint ((0 : Fin 2).val + 1))
      = Real.exp (-4) := by
    norm_num [radialGaussianKernel_refl_axisPoint]
  have h12 : radialGaussianKernel
        (reflPoint (axisPoint ((0 : Fin 2).val + 1)))
        (axisPoint ((1 : Fin 2).val + 1))
      = Real.exp (-9) := by
    norm_num [radialGaussianKernel_refl_axisPoint]
  have h21 : radialGaussianKernel
        (reflPoint (axisPoint ((1 : Fin 2).val + 1)))
        (axisPoint ((0 : Fin 2).val + 1))
      = Real.exp (-9) := by
    norm_num [radialGaussianKernel_refl_axisPoint]
  have h22 : radialGaussianKernel
        (reflPoint (axisPoint ((1 : Fin 2).val + 1)))
        (axisPoint ((1 : Fin 2).val + 1))
      = Real.exp (-16) := by
    norm_num [radialGaussianKernel_refl_axisPoint]
  rw [h11, h12, h21, h22] at heq
  have hneg : (Real.exp (-4) - Real.exp (-2) : ℝ) < 0 := by
    have hlt : Real.exp (-4 : ℝ) < Real.exp (-2 : ℝ) :=
      Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hform : ((Real.exp (-4) - Real.exp (-2) : ℝ) : ℂ) = r := by
    rw [← heq]
    simp only [map_one, map_neg, Complex.conj_ofReal,
      Complex.ofReal_sub]
    have e1 : Real.exp (7 : ℝ) * Real.exp (-9 : ℝ)
        = Real.exp (-2 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    have e2 : Real.exp (7 : ℝ) ^ 2 * Real.exp (-16 : ℝ)
        = Real.exp (-2 : ℝ) := by
      have hsq : Real.exp (7 : ℝ) ^ 2 = Real.exp (14 : ℝ) := by
        rw [pow_two, ← Real.exp_add]; norm_num
      rw [hsq, ← Real.exp_add]; norm_num
    have e3 : ((Real.exp (7 : ℝ) : ℂ)) ^ 2
        * ((Real.exp (-16 : ℝ) : ℝ) : ℂ)
        = ((Real.exp (-2 : ℝ) : ℝ) : ℂ) := by
      exact_mod_cast e2
    have e4 : ((Real.exp (7 : ℝ) : ℂ))
        * ((Real.exp (-9 : ℝ) : ℝ) : ℂ)
        = ((Real.exp (-2 : ℝ) : ℝ) : ℂ) := by
      exact_mod_cast e1
    linear_combination 2 * e4 - e3
  have hreal : Real.exp (-4) - Real.exp (-2) = r := by
    exact_mod_cast hform
  linarith

/-! ## Assembled reflection positivity, degrees ≤ 1 -/

theorem pairwiseCovKernel_reflPoint_reflPoint (x y : Fin 4 → ℝ) :
    pairwiseCovKernel (reflPoint x) (reflPoint y)
      = pairwiseCovKernel x y := by
  unfold pairwiseCovKernel spatialAutocorr
  rw [spatialPart_reflPoint, spatialPart_reflPoint]
  congr 2
  unfold reflPoint
  simp
  rw [show (-x 0 + y 0) = -(x 0 - y 0) by ring, abs_neg]

/-- Four-point tuple from four spacetime points. -/
def tupleOf4 (a b c d : Fin 4 → ℝ) : Fin 4 × Fin 4 → ℝ :=
  fun p => ![a, b, c, d] p.1 p.2

theorem pointOf_tupleOf4_zero (a b c d : Fin 4 → ℝ) :
    pointOf (tupleOf4 a b c d) 0 = a := rfl

theorem pointOf_tupleOf4_one (a b c d : Fin 4 → ℝ) :
    pointOf (tupleOf4 a b c d) 1 = b := rfl

theorem pointOf_tupleOf4_two (a b c d : Fin 4 → ℝ) :
    pointOf (tupleOf4 a b c d) 2 = c := rfl

theorem pointOf_tupleOf4_three (a b c d : Fin 4 → ℝ) :
    pointOf (tupleOf4 a b c d) 3 = d := rfl

/-- Reflected two-point Wick kernel, priced exactly:
pairings inside the reflected block see the unreflected
covariance; cross pairings see the reflected covariance. -/
theorem gaussianWickKernel_four_reflected
    (x₁ x₂ y₁ y₂ : Fin 4 → ℝ) :
    gaussianWickKernel 4
        (tupleOf4 (reflPoint x₁) (reflPoint x₂) y₁ y₂)
      = pairwiseCovKernel x₁ x₂ * pairwiseCovKernel y₁ y₂
        + pairwiseCovKernel (reflPoint x₁) y₁
            * pairwiseCovKernel (reflPoint x₂) y₂
        + pairwiseCovKernel (reflPoint x₁) y₂
            * pairwiseCovKernel (reflPoint x₂) y₁ := by
  rw [gaussianWickKernel_four, pointOf_tupleOf4_zero,
    pointOf_tupleOf4_one, pointOf_tupleOf4_two,
    pointOf_tupleOf4_three, pairwiseCovKernel_reflPoint_reflPoint]

theorem gaussianWickKernel_four_reflected_self_nonneg
    (x₁ x₂ : Fin 4 → ℝ) :
    0 ≤ gaussianWickKernel 4
        (tupleOf4 (reflPoint x₁) (reflPoint x₂) x₁ x₂) :=
  gaussianWickKernel_nonneg 4 _

/-- **Assembled reflection positivity in degrees `≤ 1`,
outright.** The vacuum/one-point reflected Gram form of
the ledger-331 Wick family is `|a|²` plus the reflected
covariance Gram form of ledger 330 (the vacuum/one-point
cross terms vanish, since the one-point function is zero),
hence a nonnegative real. -/
theorem gaussianWick_assembled_reflectionPositive_le_one
    {k : ℕ} (a : ℂ) (p : Fin k → Fin 4 → ℝ)
    (hp : ∀ i, 0 < p i 0) (c : Fin k → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧
      ((starRingEnd ℂ) a * a
        + ∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
            * ((pairwiseCovKernel (reflPoint (p i)) (p j) : ℝ) : ℂ))
      = r := by
  obtain ⟨r, hr, heq⟩ := pairwiseCovKernel_reflected_psd p hp c
  refine ⟨Complex.normSq a + r, add_nonneg (Complex.normSq_nonneg a) hr, ?_⟩
  rw [heq]
  push_cast
  rw [Complex.normSq_eq_conj_mul_self]

theorem gaussianWick_assembled_reflectionPositive_one
    {k : ℕ} (p : Fin k → Fin 4 → ℝ)
    (hp : ∀ i, 0 < p i 0) (c : Fin k → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
          * ((pairwiseCovKernel (reflPoint (p i)) (p j) : ℝ) : ℂ))
      = r :=
  pairwiseCovKernel_reflected_psd p hp c

end ThetLogos
