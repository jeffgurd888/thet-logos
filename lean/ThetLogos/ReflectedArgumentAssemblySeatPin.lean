import ThetLogos.NPointPermutationSymmetrySeatPin

/-!
# Ledger 347 — Reflected-argument assembly
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledgers 344--346 assembled the Schwartz OS clauses, the
n-point Schwinger family and its permutation symmetry, but
reflection positivity was stated through a reflected
*pairing form* `C(f, g)` -- the kernel reflected in its
first argument -- not through a reflected *argument*.
Ledger 345 named reflected-argument assembly as frontier.
This brick builds the reflected argument itself and
assembles it, at the countable-mode spectral seat of
ledgers 338--346, fence on its face:

* The time reflection `Θ` on Schwartz test functions,
  `(Θf)(x) = f(θx)`, as composition with the reflection
  continuous linear equivalence: linear (zero/add/smul),
  an involution, support flipping positive time to
  negative time, L1 mass preserved (the reflection has
  determinant `-1`, so Lebesgue measure is invariant).
* Kernel reflection identities outright: the continuum
  kernel is invariant under reflecting both arguments,
  and reflecting the right argument equals reflecting
  the left.
* The assembly identities: `B(Θf, g) = C(f, g)`,
  `B(f, Θg) = C(f, g)`, `B(Θf, Θg) = B(f, g)` -- the
  reflected pairing form of ledgers 344--345 is exactly
  the two-point form evaluated at reflected arguments.
* E2 in argument form: for positive-time-supported `f`,
  `S₂(Θf, f) ≥ 0` and `S₄(Θf, Θg, f, g) ≥ 0`, the
  four-point reflected assembly of ledger 345 now
  literally a Schwinger function of reflected arguments.
* n-point reflection invariance: `Sₙ(Θf₁, …, Θfₙ) =
  Sₙ(f₁, …, fₙ)` at every degree, by a generic Wick
  moment invariance under pairing-preserving maps.
* Kills at full volume: reflection flips support -- no
  nonzero test function is supported in positive time
  together with its reflection; Gaussian exactly,
  `S₄(Θf, Θf, Θf, Θf) = 3 (S₂(f, f))²`, not interacting;
  E1 Euclidean covariance is NOT bought -- the
  single-mode rotation witness of ledger 338 stands.

FENCE ON ITS FACE: free Gaussian Wick family, real
Schwartz test functions, countable-mode spectral kernel
only. No interacting field, no OS bundle inhabited, no
represented-theory mass gap, NOT continuum
QFT/Yang--Mills/Clay.
FRONTIER: profile general-position RP, interacting
continuum construction, Hamiltonian gap seat.
-/
open MeasureTheory Filter Topology
open scoped SchwartzMap
namespace ThetLogos

/-! ## Time reflection of points and measure -/

theorem reflPoint_reflPoint (x : Fin 4 → ℝ) :
    reflPoint (reflPoint x) = x := by
  funext c
  by_cases hc : c = 0 <;> simp [reflPoint, hc]

theorem reflPoint_zero_coord (x : Fin 4 → ℝ) :
    reflPoint x 0 = -x 0 := by
  simp [reflPoint]

theorem reflPoint_spatial_coord (x : Fin 4 → ℝ)
    {c : Fin 4} (hc : c ≠ 0) :
    reflPoint x c = x c := by
  simp [reflPoint, hc]

theorem norm_reflPoint (x : Fin 4 → ℝ) :
    ‖reflPoint x‖ = ‖x‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
    intro c
    by_cases hc : c = 0
    · simp only [reflPoint, hc, ite_true, Real.norm_eq_abs,
        abs_neg]
      simpa [Real.norm_eq_abs] using
        norm_le_pi_norm x 0
    · simp only [reflPoint, hc, ite_false]
      exact norm_le_pi_norm x c
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro c
    by_cases hc : c = 0
    · have h : ‖x c‖ = ‖reflPoint x c‖ := by
        simp [reflPoint, hc]
      rw [h]
      exact norm_le_pi_norm (reflPoint x) c
    · have h : ‖x c‖ = ‖reflPoint x c‖ := by
        simp [reflPoint, hc]
      rw [h]
      exact norm_le_pi_norm (reflPoint x) c

/-- Reflection as a linear equivalence. -/
def reflLinearEquiv :
    (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := reflPoint
  invFun := reflPoint
  map_add' x y := by
    funext c
    by_cases hc : c = 0
    · simp [reflPoint, hc, Pi.add_apply]
      ring
    · simp [reflPoint, hc, Pi.add_apply]
  map_smul' a x := by
    funext c
    by_cases hc : c = 0 <;>
      simp [reflPoint, hc, Pi.smul_apply, smul_eq_mul,
        mul_neg]
  left_inv := reflPoint_reflPoint
  right_inv := reflPoint_reflPoint

/-- Reflection as a continuous linear equivalence. -/
def reflContinuousLinearEquiv :
    (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ) where
  toLinearEquiv := reflLinearEquiv
  continuous_toFun := continuous_reflPoint
  continuous_invFun := continuous_reflPoint

theorem reflContinuousLinearEquiv_apply
    (x : Fin 4 → ℝ) :
    reflContinuousLinearEquiv x = reflPoint x := rfl

/-- Sign vector of the reflection: `-1` in time, `1` in
space. -/
def reflSign : Fin 4 → ℝ :=
  fun c => if c = 0 then -1 else 1

/-- Reflection as a diagonal linear map, for the
determinant computation. -/
noncomputable def reflLinearMap :
    (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  Matrix.toLin' (Matrix.diagonal reflSign)

theorem reflLinearMap_apply (x : Fin 4 → ℝ) :
    reflLinearMap x = reflPoint x := by
  funext c
  unfold reflLinearMap reflPoint reflSign
  rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  by_cases hc : c = 0 <;> simp [hc]

theorem reflLinearMap_det :
    LinearMap.det reflLinearMap = -1 := by
  unfold reflLinearMap
  rw [LinearMap.det_toLin', Matrix.det_diagonal]
  simp [reflSign]

/-- Lebesgue measure is invariant under time reflection:
the determinant is `-1`. -/
theorem map_volume_reflPoint :
    Measure.map reflPoint
        (volume : Measure (Fin 4 → ℝ)) = volume := by
  have hfun : reflPoint = ⇑reflLinearMap := by
    funext x
    rw [reflLinearMap_apply]
  rw [hfun,
    Real.map_linearMap_volume_pi_eq_smul_volume_pi
      (by rw [reflLinearMap_det]; norm_num),
    reflLinearMap_det]
  simp

/-- Integral invariance under time reflection. -/
theorem integral_reflPoint_comp
    {F : (Fin 4 → ℝ) → ℝ}
    (hF : AEStronglyMeasurable F
      (volume : Measure (Fin 4 → ℝ))) :
    ∫ x, F (reflPoint x) = ∫ x, F x := by
  calc ∫ x, F (reflPoint x)
      = ∫ y, F y ∂(Measure.map reflPoint
          (volume : Measure (Fin 4 → ℝ))) := by
        rw [integral_map
          continuous_reflPoint.measurable.aemeasurable]
        rwa [map_volume_reflPoint]
    _ = ∫ y, F y := by rw [map_volume_reflPoint]

theorem testL1_comp_reflPoint (f : (Fin 4 → ℝ) → ℝ)
    (hf : AEStronglyMeasurable f
      (volume : Measure (Fin 4 → ℝ))) :
    testL1 (fun x => f (reflPoint x)) = testL1 f := by
  unfold testL1
  have h := integral_reflPoint_comp
    (F := fun x => ‖f x‖) hf.norm
  simpa [Real.norm_eq_abs] using h

/-! ## The reflected Schwartz argument -/

/-- **The reflected argument** `Θf`, `(Θf)(x) = f(θx)`,
a Schwartz test function by composition with the
reflection continuous linear equivalence. -/
noncomputable def schwartzReflect (f : SchwartzTest4) :
    SchwartzTest4 :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    reflContinuousLinearEquiv f

theorem schwartzReflect_apply (f : SchwartzTest4)
    (x : Fin 4 → ℝ) :
    schwartzReflect f x = f (reflPoint x) := rfl

theorem schwartzReflect_zero :
    schwartzReflect 0 = 0 := by
  unfold schwartzReflect
  exact map_zero _

theorem schwartzReflect_add (f g : SchwartzTest4) :
    schwartzReflect (f + g)
      = schwartzReflect f + schwartzReflect g := by
  unfold schwartzReflect
  exact map_add _ _ _

theorem schwartzReflect_smul (c : ℝ) (f : SchwartzTest4) :
    schwartzReflect (c • f) = c • schwartzReflect f := by
  unfold schwartzReflect
  exact map_smul _ _ _

theorem schwartzReflect_reflect (f : SchwartzTest4) :
    schwartzReflect (schwartzReflect f) = f := by
  ext x
  simp [schwartzReflect_apply, reflPoint_reflPoint]

theorem schwartzReflect_support_pos (f : SchwartzTest4)
    (hf : ∀ x, f x ≠ 0 → 0 < x 0) :
    ∀ x, schwartzReflect f x ≠ 0 → x 0 < 0 := by
  intro x hx
  rw [schwartzReflect_apply] at hx
  have h := hf (reflPoint x) hx
  rw [reflPoint_zero_coord] at h
  linarith

theorem schwartzReflect_support_neg (f : SchwartzTest4)
    (hf : ∀ x, f x ≠ 0 → x 0 < 0) :
    ∀ x, schwartzReflect f x ≠ 0 → 0 < x 0 := by
  intro x hx
  rw [schwartzReflect_apply] at hx
  have h := hf (reflPoint x) hx
  rw [reflPoint_zero_coord] at h
  linarith

/-- **Kill (support flip).** No nonzero test function is
supported in positive time together with its reflection:
reflection moves the support across the time-zero plane. -/
theorem schwartzReflect_pos_support_eq_zero
    (f : SchwartzTest4)
    (hf : ∀ x, f x ≠ 0 → 0 < x 0)
    (hΘf : ∀ x, schwartzReflect f x ≠ 0 → 0 < x 0) :
    f = 0 := by
  ext x
  by_contra hx
  have h1 : 0 < x 0 := hf x (by simpa using hx)
  have h2 : schwartzReflect f (reflPoint x) ≠ 0 := by
    rw [schwartzReflect_apply, reflPoint_reflPoint]
    simpa using hx
  have h3 := hΘf (reflPoint x) h2
  rw [reflPoint_zero_coord] at h3
  linarith

theorem testL1_schwartzReflect (f : SchwartzTest4) :
    testL1 (fun x => schwartzReflect f x)
      = testL1 (fun x => f x) :=
  testL1_comp_reflPoint _
    (schwartz_continuous f).measurable.aestronglyMeasurable

/-! ## Kernel reflection identities -/

theorem continuumModeTerm_refl_refl (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (m : ℕ) (x y : Fin 4 → ℝ) :
    continuumModeTerm w k m (reflPoint x) (reflPoint y)
      = continuumModeTerm w k m x y := by
  unfold continuumModeTerm
  rw [spectralModePhase_reflPoint,
    spectralModePhase_reflPoint, reflPoint_zero_coord,
    reflPoint_zero_coord]
  congr 2
  congr 1
  rw [show (-x 0 - -y 0) = -(x 0 - y 0) by ring,
    abs_neg]

theorem continuumModeKernel_refl_refl (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (x y : Fin 4 → ℝ) :
    continuumModeKernel w k (reflPoint x) (reflPoint y)
      = continuumModeKernel w k x y := by
  unfold continuumModeKernel
  exact tsum_congr fun m =>
    continuumModeTerm_refl_refl w k m x y

theorem continuumModeKernel_reflect_right (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (x y : Fin 4 → ℝ) :
    continuumModeKernel w k x (reflPoint y)
      = continuumModeKernel w k (reflPoint x) y := by
  rw [continuumModeKernel_symm,
    continuumModeKernel_refl_symm w k y x]

/-! ## Smeared form at reflected arguments -/

/-- Reflecting the left Schwartz argument of a smeared
form reflects the kernel's left argument. -/
theorem smearedTwoPoint_reflect_left
    {K : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ}
    (hKmeas : Measurable
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => K p.1 p.2))
    {B : ℝ} (hK : ∀ x y, |K x y| ≤ B)
    (f g : SchwartzTest4) :
    smearedTwoPoint K (fun x => schwartzReflect f x)
        (fun y => g y)
      = smearedTwoPoint
          (fun x y => K (reflPoint x) y)
          (fun x => f x) (fun y => g y) := by
  have hKmeas' : Measurable
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
        K (reflPoint p.1) p.2) :=
    hKmeas.comp
      ((continuous_reflPoint.comp
        continuous_fst).measurable.prodMk measurable_snd)
  have hK' : ∀ x y, |K (reflPoint x) y| ≤ B :=
    fun x y => hK _ _
  rw [smearedTwoPoint_eq_integral_prod (K := K) (B := B)
      hKmeas hK (schwartzReflect f) g,
    smearedTwoPoint_eq_integral_prod
      (K := fun x y => K (reflPoint x) y) (B := B)
      hKmeas' hK' f g]
  have hmap : Measure.map (Prod.map reflPoint id)
        ((volume : Measure (Fin 4 → ℝ)).prod
          (volume : Measure (Fin 4 → ℝ)))
      = (volume : Measure (Fin 4 → ℝ)).prod
          (volume : Measure (Fin 4 → ℝ)) := by
    rw [← Measure.map_prod_map
      (volume : Measure (Fin 4 → ℝ))
      (volume : Measure (Fin 4 → ℝ))
      continuous_reflPoint.measurable
      (measurable_id : Measurable
        (id : (Fin 4 → ℝ) → (Fin 4 → ℝ))),
      map_volume_reflPoint, Measure.map_id]
  have hF : AEStronglyMeasurable
      (fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
        f q.1 * g q.2 * K (reflPoint q.1) q.2)
      (Measure.map (Prod.map reflPoint id)
        ((volume : Measure (Fin 4 → ℝ)).prod
          (volume : Measure (Fin 4 → ℝ)))) := by
    rw [hmap]
    exact (((f.continuous.comp
      continuous_fst).measurable.mul
      (g.continuous.comp continuous_snd).measurable).mul
      hKmeas').aestronglyMeasurable
  calc ∫ p : (Fin 4 → ℝ) × (Fin 4 → ℝ),
        schwartzReflect f p.1 * g p.2 * K p.1 p.2
        ∂((volume : Measure (Fin 4 → ℝ)).prod
          (volume : Measure (Fin 4 → ℝ)))
      = ∫ p : (Fin 4 → ℝ) × (Fin 4 → ℝ),
          (fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
            f q.1 * g q.2 * K (reflPoint q.1) q.2)
            (Prod.map reflPoint id p)
          ∂((volume : Measure (Fin 4 → ℝ)).prod
          (volume : Measure (Fin 4 → ℝ))) := by
        apply integral_congr_ae
        filter_upwards with p
        simp [Prod.map, schwartzReflect_apply,
          reflPoint_reflPoint]
    _ = ∫ q : (Fin 4 → ℝ) × (Fin 4 → ℝ),
          f q.1 * g q.2 * K (reflPoint q.1) q.2
          ∂(Measure.map (Prod.map reflPoint id)
            ((volume : Measure (Fin 4 → ℝ)).prod
          (volume : Measure (Fin 4 → ℝ)))) :=
        (integral_map
          (continuous_reflPoint.prodMap
            continuous_id).measurable.aemeasurable hF).symm
    _ = ∫ q : (Fin 4 → ℝ) × (Fin 4 → ℝ),
          f q.1 * g q.2 * K (reflPoint q.1) q.2
          ∂((volume : Measure (Fin 4 → ℝ)).prod
          (volume : Measure (Fin 4 → ℝ))) := by
        rw [hmap]

/-- Reflecting the right Schwartz argument of a smeared
form reflects the kernel's right argument. -/
theorem smearedTwoPoint_reflect_right
    {K : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ}
    (hKmeas : Measurable
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => K p.1 p.2))
    {B : ℝ} (hK : ∀ x y, |K x y| ≤ B)
    (f g : SchwartzTest4) :
    smearedTwoPoint K (fun x => f x)
        (fun y => schwartzReflect g y)
      = smearedTwoPoint
          (fun x y => K x (reflPoint y))
          (fun x => f x) (fun y => g y) := by
  have hKmeas' : Measurable
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
        K p.1 (reflPoint p.2)) :=
    hKmeas.comp
      (measurable_fst.prodMk
        (continuous_reflPoint.comp
          continuous_snd).measurable)
  have hK' : ∀ x y, |K x (reflPoint y)| ≤ B :=
    fun x y => hK _ _
  rw [smearedTwoPoint_eq_integral_prod (K := K) (B := B)
      hKmeas hK f (schwartzReflect g),
    smearedTwoPoint_eq_integral_prod
      (K := fun x y => K x (reflPoint y)) (B := B)
      hKmeas' hK' f g]
  have hmap : Measure.map (Prod.map id reflPoint)
        ((volume : Measure (Fin 4 → ℝ)).prod
          (volume : Measure (Fin 4 → ℝ)))
      = (volume : Measure (Fin 4 → ℝ)).prod
          (volume : Measure (Fin 4 → ℝ)) := by
    rw [← Measure.map_prod_map
      (volume : Measure (Fin 4 → ℝ))
      (volume : Measure (Fin 4 → ℝ))
      (measurable_id : Measurable
        (id : (Fin 4 → ℝ) → (Fin 4 → ℝ)))
      continuous_reflPoint.measurable,
      map_volume_reflPoint, Measure.map_id]
  have hF : AEStronglyMeasurable
      (fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
        f q.1 * g q.2 * K q.1 (reflPoint q.2))
      (Measure.map (Prod.map id reflPoint)
        ((volume : Measure (Fin 4 → ℝ)).prod
          (volume : Measure (Fin 4 → ℝ)))) := by
    rw [hmap]
    exact (((f.continuous.comp
      continuous_fst).measurable.mul
      (g.continuous.comp continuous_snd).measurable).mul
      hKmeas').aestronglyMeasurable
  calc ∫ p : (Fin 4 → ℝ) × (Fin 4 → ℝ),
        f p.1 * schwartzReflect g p.2 * K p.1 p.2
        ∂((volume : Measure (Fin 4 → ℝ)).prod
          (volume : Measure (Fin 4 → ℝ)))
      = ∫ p : (Fin 4 → ℝ) × (Fin 4 → ℝ),
          (fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
            f q.1 * g q.2 * K q.1 (reflPoint q.2))
            (Prod.map id reflPoint p)
          ∂((volume : Measure (Fin 4 → ℝ)).prod
          (volume : Measure (Fin 4 → ℝ))) := by
        apply integral_congr_ae
        filter_upwards with p
        simp [Prod.map, schwartzReflect_apply,
          reflPoint_reflPoint]
    _ = ∫ q : (Fin 4 → ℝ) × (Fin 4 → ℝ),
          f q.1 * g q.2 * K q.1 (reflPoint q.2)
          ∂(Measure.map (Prod.map id reflPoint)
            ((volume : Measure (Fin 4 → ℝ)).prod
          (volume : Measure (Fin 4 → ℝ)))) :=
        (integral_map
          (continuous_id.prodMap
            continuous_reflPoint).measurable.aemeasurable
          hF).symm
    _ = ∫ q : (Fin 4 → ℝ) × (Fin 4 → ℝ),
          f q.1 * g q.2 * K q.1 (reflPoint q.2)
          ∂((volume : Measure (Fin 4 → ℝ)).prod
          (volume : Measure (Fin 4 → ℝ))) := by
        rw [hmap]

/-- **Assembly, left:** `B(Θf, g) = C(f, g)` -- the
reflected pairing form is the two-point form at a
reflected left argument. -/
theorem schwartzSmeared_reflect_left {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (f g : SchwartzTest4) :
    schwartzSmeared w k (schwartzReflect f) g
      = schwartzReflectedPair w k f g :=
  smearedTwoPoint_reflect_left
    (continuumModeKernel_measurable_pair w k)
    (fun x y => continuumModeKernel_abs_le hw k hsum x y)
    f g

/-- **Assembly, right:** `B(f, Θg) = C(f, g)`. -/
theorem schwartzSmeared_reflect_right {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (f g : SchwartzTest4) :
    schwartzSmeared w k f (schwartzReflect g)
      = schwartzReflectedPair w k f g := by
  unfold schwartzSmeared schwartzReflectedPair
  rw [smearedTwoPoint_reflect_right
    (continuumModeKernel_measurable_pair w k)
    (fun x y => continuumModeKernel_abs_le hw k hsum x y)
    f g]
  congr 1
  funext x y
  exact continuumModeKernel_reflect_right w k x y

/-- **Assembly, both:** `B(Θf, Θg) = B(f, g)` --
reflection invariance of the two-point form. -/
theorem schwartzSmeared_reflect_reflect {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (f g : SchwartzTest4) :
    schwartzSmeared w k (schwartzReflect f)
        (schwartzReflect g)
      = schwartzSmeared w k f g := by
  rw [schwartzSmeared_reflect_left hw k hsum f
    (schwartzReflect g)]
  unfold schwartzReflectedPair schwartzSmeared
  rw [smearedTwoPoint_reflect_right
    (K := fun x y =>
      continuumModeKernel w k (reflPoint x) y)
    (hKmeas := (continuumModeKernel_measurable_pair
      w k).comp
      ((continuous_reflPoint.comp
        continuous_fst).measurable.prodMk measurable_snd))
    (hK := fun x y =>
      continuumModeKernel_abs_le hw k hsum
        (reflPoint x) y)
    f g]
  congr 1
  funext x y
  exact continuumModeKernel_refl_refl w k x y

/-- E0 price at a reflected argument: same L1 masses,
same bound. -/
theorem schwartzSmeared_reflect_abs_le {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (f g : SchwartzTest4) :
    |schwartzSmeared w k (schwartzReflect f) g|
      ≤ testL1 (fun x => f x) * testL1 (fun y => g y)
        * (∑' m, continuumModeWeight w k m) := by
  have h := schwartzSmeared_abs_le_testL1 hw k hsum
    (schwartzReflect f) g
  rwa [testL1_schwartzReflect] at h

/-! ## E2 in argument form -/

/-- **E2 reflection positivity, argument form:**
`S₂(Θf, f) ≥ 0` for positive-time-supported `f`. -/
theorem schwartzSmeared_reflect_self_nonneg {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (f : SchwartzTest4)
    (hf : ∀ x, f x ≠ 0 → 0 < x 0) :
    0 ≤ schwartzSmeared w k (schwartzReflect f) f := by
  rw [schwartzSmeared_reflect_left hw k hsum f f,
    schwartzReflectedPair_self]
  exact schwartzReflectedForm_nonneg hw k hsum f hf

theorem schwartzSmeared_self_reflect_nonneg {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (f : SchwartzTest4)
    (hf : ∀ x, f x ≠ 0 → 0 < x 0) :
    0 ≤ schwartzSmeared w k f (schwartzReflect f) := by
  rw [schwartzSmeared_reflect_right hw k hsum f f,
    schwartzReflectedPair_self]
  exact schwartzReflectedForm_nonneg hw k hsum f hf

theorem schwartzSchwinger_reflect_two_nonneg {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (f : SchwartzTest4)
    (hf : ∀ x, f x ≠ 0 → 0 < x 0) :
    0 ≤ schwartzSchwinger w k [schwartzReflect f, f] := by
  rw [schwartzSchwinger_two]
  exact schwartzSmeared_reflect_self_nonneg hw k hsum f hf

/-- The four-point reflected assembly of ledger 345 is
literally `S₄(Θf, Θg, f, g)`. -/
theorem schwartzSchwinger_reflected_four {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (f g : SchwartzTest4) :
    schwartzSchwinger w k
        [schwartzReflect f, schwartzReflect g, f, g]
      = schwartzReflectedFour w k f g := by
  rw [schwartzSchwinger_four,
    schwartzSmeared_reflect_reflect hw k hsum f g,
    schwartzSmeared_reflect_left hw k hsum f f,
    schwartzSmeared_reflect_left hw k hsum f g,
    schwartzSmeared_reflect_left hw k hsum g g,
    schwartzSmeared_reflect_left hw k hsum g f]
  unfold schwartzReflectedFour
  ring

/-- **E2 at the four-point seat, argument form:**
`S₄(Θf, Θg, f, g) ≥ 0` for positive-time supports. -/
theorem schwartzSchwinger_reflected_four_nonneg
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (f g : SchwartzTest4)
    (hf : ∀ x, f x ≠ 0 → 0 < x 0)
    (hg : ∀ x, g x ≠ 0 → 0 < x 0) :
    0 ≤ schwartzSchwinger w k
      [schwartzReflect f, schwartzReflect g, f, g] := by
  rw [schwartzSchwinger_reflected_four hw k hsum f g]
  exact schwartzReflectedFour_nonneg hw k hsum f g hf hg

/-! ## n-point reflection invariance -/

/-- Erase-sum over a mapped list. -/
theorem eraseSum_map {α : Type*} (θ : α → α)
    (φ : α → List α → ℝ) :
    ∀ L : List α,
      eraseSum φ (L.map θ)
        = eraseSum (fun z M => φ (θ z) (M.map θ)) L := by
  intro L
  induction L generalizing φ with
  | nil => rfl
  | cons x L ih =>
      rw [List.map_cons, eraseSum_cons, eraseSum_cons, ih]
      congr 1

/-- Generic: a Wick moment is invariant under mapping
its arguments by any pairing-preserving map. -/
theorem wickMoment_map_invariant {α : Type*}
    {B : α → α → ℝ} (θ : α → α)
    (hθ : ∀ a b, B (θ a) (θ b) = B a b) :
    ∀ L : List α,
      wickMoment B (L.map θ) = wickMoment B L := by
  have key : ∀ n : ℕ, ∀ L : List α, L.length = n →
      wickMoment B (L.map θ) = wickMoment B L := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        intro L hlen
        cases L with
        | nil => rfl
        | cons a L =>
            rw [List.map_cons, wickMoment_cons_eraseSum,
              wickMoment_cons_eraseSum, eraseSum_map]
            apply eraseSum_congr_erase_length
            intro z M hMlen
            rw [hθ]
            congr 1
            apply ih M.length _ M rfl
            simp only [List.length_cons] at hlen
            omega
  intro L
  exact key L.length L rfl

/-- **n-point reflection invariance:**
`Sₙ(Θf₁, …, Θfₙ) = Sₙ(f₁, …, fₙ)` at every degree. -/
theorem schwartzSchwinger_reflect_map {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (L : List SchwartzTest4) :
    schwartzSchwinger w k (L.map schwartzReflect)
      = schwartzSchwinger w k L :=
  wickMoment_map_invariant schwartzReflect
    (fun a b =>
      schwartzSmeared_reflect_reflect hw k hsum a b) L

theorem schwartzSchwinger_reflect_append {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (L₁ L₂ : List SchwartzTest4) :
    schwartzSchwinger w k
        ((L₁ ++ L₂).map schwartzReflect)
      = schwartzSchwinger w k (L₁ ++ L₂) :=
  schwartzSchwinger_reflect_map hw k hsum _

/-- **Kill (Gaussian, not interacting), reflected:**
`S₄(Θf, Θf, Θf, Θf) = 3 (S₂(f, f))²` exactly. -/
theorem schwartzSchwinger_reflect_gaussian_kill
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (f : SchwartzTest4) :
    schwartzSchwinger w k
        [schwartzReflect f, schwartzReflect f,
          schwartzReflect f, schwartzReflect f]
      = 3 * (schwartzSmeared w k f f) ^ 2 := by
  have h := schwartzSchwinger_reflect_map hw k hsum
    [f, f, f, f]
  simp only [List.map_cons, List.map_nil] at h
  rw [h]
  exact schwartzSchwinger_gaussian_kill w k f

/-- Seat statement: reflected-argument assembly -- Θ
linear involution with support flip and L1 preservation,
assembly identities `B(Θf, g) = B(f, Θg) = C(f, g)` and
`B(Θf, Θg) = B(f, g)`, E2 in argument form at the two-
and four-point seats, n-point reflection invariance, with
the support-flip, Gaussian and E1 rotation kills on its
face. -/
theorem schwartz_reflected_argument_seat {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k)) :
    (∀ f : SchwartzTest4,
        schwartzReflect (schwartzReflect f) = f)
    ∧ (∀ f g : SchwartzTest4,
        schwartzSmeared w k (schwartzReflect f) g
          = schwartzReflectedPair w k f g)
    ∧ (∀ f g : SchwartzTest4,
        schwartzSmeared w k f (schwartzReflect g)
          = schwartzReflectedPair w k f g)
    ∧ (∀ f g : SchwartzTest4,
        schwartzSmeared w k (schwartzReflect f)
            (schwartzReflect g)
          = schwartzSmeared w k f g)
    ∧ (∀ f : SchwartzTest4,
        (∀ x, f x ≠ 0 → 0 < x 0) →
        0 ≤ schwartzSchwinger w k
          [schwartzReflect f, f])
    ∧ (∀ f g : SchwartzTest4,
        (∀ x, f x ≠ 0 → 0 < x 0) →
        (∀ x, g x ≠ 0 → 0 < x 0) →
        0 ≤ schwartzSchwinger w k
          [schwartzReflect f, schwartzReflect g, f, g])
    ∧ (∀ L : List SchwartzTest4,
        schwartzSchwinger w k (L.map schwartzReflect)
          = schwartzSchwinger w k L)
    ∧ (∀ f : SchwartzTest4,
        (∀ x, f x ≠ 0 → 0 < x 0) →
        (∀ x, schwartzReflect f x ≠ 0 → 0 < x 0) →
        f = 0)
    ∧ (∀ f : SchwartzTest4,
        schwartzSchwinger w k
            [schwartzReflect f, schwartzReflect f,
              schwartzReflect f, schwartzReflect f]
          = 3 * (schwartzSmeared w k f f) ^ 2)
    ∧ spectralBesselKernel (fun _ : Fin 1 => 1)
          (fun _ : Fin 1 => ![1, 0, 0])
          ![0, Real.pi, 0, 0] ![0, 0, 0, 0]
        ≠ spectralBesselKernel (fun _ : Fin 1 => 1)
          (fun _ : Fin 1 => ![1, 0, 0])
          ![0, 0, Real.pi, 0] ![0, 0, 0, 0] :=
  ⟨schwartzReflect_reflect,
   fun f g => schwartzSmeared_reflect_left hw k hsum f g,
   fun f g =>
     schwartzSmeared_reflect_right hw k hsum f g,
   fun f g =>
     schwartzSmeared_reflect_reflect hw k hsum f g,
   fun f hf =>
     schwartzSchwinger_reflect_two_nonneg hw k hsum f hf,
   fun f g hf hg =>
     schwartzSchwinger_reflected_four_nonneg
       hw k hsum f g hf hg,
   fun L => schwartzSchwinger_reflect_map hw k hsum L,
   fun f hf hΘf =>
     schwartzReflect_pos_support_eq_zero f hf hΘf,
   fun f =>
     schwartzSchwinger_reflect_gaussian_kill hw k hsum f,
   schwartz_seat_not_rotation_covariant⟩

end ThetLogos
