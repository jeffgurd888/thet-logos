import ThetLogos.AssembledReflectionRotationSeatPin

/-!
# Ledger 333 — full assembled RP degrees ≤ 2 / Bessel seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledger 332 left full assembled reflection positivity and a
rotation-covariant reflection-positive covariance. This brick
prices both, exactly, with their fences:

* Assembled reflection positivity in degrees `≤ 2` for the
  ledger-331 Wick family, outright. The reflected covariance
  is a Gram kernel of the spatial feature
  `exp(-p₀) · bump(spatial p - a)`; the two cross pairings of
  a reflected two-point monomial combine, after symmetrizing
  the two spatial centers, into half a squared norm. With
  the vacuum and one-point sectors assembled, the full
  degree-`≤ 2` reflected Gram form is a nonnegative real.
  Neither cross pairing is claimed positive alone.
* A Bessel/Yukawa-type radial seat
  `exp(-|x-y|) / |x-y|` off the diagonal: symmetric,
  invariant under every orthogonal motion outright, and
  reflection positive on the time axis outright, by the
  Laplace representation `exp(-d)/d = ∫₀^∞ exp(-(1+u)d) du`.
* Kill at full volume: the Bessel/Yukawa seat is singular
  on the diagonal — unbounded near coincident points, so
  it is NOT a bounded covariance seat like ledger 330, and
  its diagonal convention is `0`, not a variance. Rotation
  covariance plus axis reflection positivity here pays with
  a diagonal singularity. It is distinct from the radial
  Gaussian, radial exponential, and pairwise seats.

FENCE ON ITS FACE: assembled reflection positivity is
proved here in degrees `≤ 2`, not for arbitrary-degree
monomials or test functions; the Bessel/Yukawa kernel is a
two-point kernel with axis reflection positivity only,
general-position reflection positivity not proved here, no
Wick lift of it, no mass gap, no continuum limit, NOT
continuum QFT/Yang–Mills/Clay. FRONTIER: arbitrary-degree
assembled reflection positivity, general-position
rotation-covariant reflection-positive covariance with a
bounded diagonal, uniform clustering continuum limit,
mass-gap seat non-degenerate.
-/
open MeasureTheory Filter Topology
namespace ThetLogos

/-! ## The reflected spatial feature -/

/-- Spatial feature whose Gram kernel is the reflected
ledger-330 covariance. -/
noncomputable def reflFeature (p : Fin 4 → ℝ) (a : Fin 3 → ℝ) : ℝ :=
  Real.exp (-(p 0)) * spatialBump (spatialPart p - a)

theorem reflFeature_nonneg (p : Fin 4 → ℝ) (a : Fin 3 → ℝ) :
    0 ≤ reflFeature p a :=
  mul_nonneg (Real.exp_nonneg _) (spatialBump_nonneg _)

theorem reflFeature_le (p : Fin 4 → ℝ) (a : Fin 3 → ℝ) :
    reflFeature p a ≤ Real.exp (-(p 0)) := by
  unfold reflFeature
  calc Real.exp (-(p 0)) * spatialBump (spatialPart p - a)
      ≤ Real.exp (-(p 0)) * 1 :=
        mul_le_mul_of_nonneg_left (spatialBump_le_one _)
          (Real.exp_nonneg _)
    _ = Real.exp (-(p 0)) := mul_one _

theorem integrable_reflFeature_mul (p q : Fin 4 → ℝ) :
    Integrable (fun a : Fin 3 → ℝ =>
      reflFeature p a * reflFeature q a) := by
  have h := (integrable_spatialBump_mul_shift
    (spatialPart p) (spatialPart q)).const_mul
    (Real.exp (-(p 0)) * Real.exp (-(q 0)))
  refine h.congr ?_
  filter_upwards with a
  unfold reflFeature
  ring

/-- The reflected covariance is the Gram kernel of the
spatial feature, outright. -/
theorem pairwiseCovKernel_reflPoint_eq_integral_feature
    {p q : Fin 4 → ℝ} (hp : 0 < p 0) (hq : 0 < q 0) :
    pairwiseCovKernel (reflPoint p) q
      = ∫ a : Fin 3 → ℝ, reflFeature p a * reflFeature q a := by
  rw [pairwiseCovKernel_reflPoint hp hq]
  unfold spatialAutocorr reflFeature
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  rw [show (-(p 0 + q 0) : ℝ) = (-(p 0)) + (-(q 0)) by ring,
    Real.exp_add]
  ring

theorem pairwiseCovKernel_reflPoint_self_eq_integral_feature
    {p : Fin 4 → ℝ} (hp : 0 < p 0) :
    pairwiseCovKernel (reflPoint p) p
      = ∫ a : Fin 3 → ℝ, reflFeature p a ^ 2 := by
  rw [pairwiseCovKernel_reflPoint_eq_integral_feature hp hp]
  apply integral_congr_ae
  filter_upwards with a
  ring

theorem pairwiseCovKernel_reflPoint_swap
    {p q : Fin 4 → ℝ} (hp : 0 < p 0) (hq : 0 < q 0) :
    pairwiseCovKernel (reflPoint p) q
      = pairwiseCovKernel (reflPoint q) p := by
  rw [pairwiseCovKernel_reflPoint hp hq,
    pairwiseCovKernel_reflPoint hq hp, spatialAutocorr_symm]
  congr 2
  ring

/-! ## Pair features and the two cross pairings -/

/-- Feature of a two-point monomial at two spatial centers. -/
noncomputable def pairFeature {k : ℕ} (c : Fin k → ℂ)
    (x y : Fin k → Fin 4 → ℝ) (j : Fin k)
    (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℂ :=
  c j * ((reflFeature (x j) z.1 * reflFeature (y j) z.2 : ℝ) : ℂ)

theorem integrable_pairFeature_term {k : ℕ} (c : Fin k → ℂ)
    (x y : Fin k → Fin 4 → ℝ) (i j : Fin k) :
    Integrable (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      (starRingEnd ℂ) (pairFeature c x y i z)
        * pairFeature c x y j z) := by
  have ha : Integrable (fun a : Fin 3 → ℝ =>
      ((reflFeature (x i) a * reflFeature (x j) a : ℝ) : ℂ)) :=
    (integrable_reflFeature_mul (x i) (x j)).ofReal
  have hb : Integrable (fun b : Fin 3 → ℝ =>
      ((reflFeature (y i) b * reflFeature (y j) b : ℝ) : ℂ)) :=
    (integrable_reflFeature_mul (y i) (y j)).ofReal
  have h := (ha.mul_prod hb).const_mul
    ((starRingEnd ℂ) (c i) * c j)
  refine h.congr ?_
  filter_upwards with z
  unfold pairFeature
  simp only [map_mul, Complex.conj_ofReal]
  push_cast
  ring

theorem integral_pairFeature_term {k : ℕ} (c : Fin k → ℂ)
    (x y : Fin k → Fin 4 → ℝ)
    (hx : ∀ i, 0 < x i 0) (hy : ∀ i, 0 < y i 0) (i j : Fin k) :
    (∫ z : (Fin 3 → ℝ) × (Fin 3 → ℝ),
        (starRingEnd ℂ) (pairFeature c x y i z)
          * pairFeature c x y j z)
      = (starRingEnd ℂ) (c i) * c j
        * ((pairwiseCovKernel (reflPoint (x i)) (x j)
            * pairwiseCovKernel (reflPoint (y i)) (y j) : ℝ) : ℂ) := by
  have heq : (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
        (starRingEnd ℂ) (pairFeature c x y i z)
          * pairFeature c x y j z)
      = fun z => ((starRingEnd ℂ) (c i) * c j)
          * (((reflFeature (x i) z.1 * reflFeature (x j) z.1 : ℝ) : ℂ)
            * ((reflFeature (y i) z.2 * reflFeature (y j) z.2 : ℝ) : ℂ)) := by
    funext z
    unfold pairFeature
    simp only [map_mul, Complex.conj_ofReal]
    push_cast
    ring
  rw [heq, integral_const_mul, MeasureTheory.Measure.volume_eq_prod,
    integral_prod_mul
      (fun a : Fin 3 → ℝ =>
        ((reflFeature (x i) a * reflFeature (x j) a : ℝ) : ℂ))
      (fun b : Fin 3 → ℝ =>
        ((reflFeature (y i) b * reflFeature (y j) b : ℝ) : ℂ))]
  have hcast : ∀ p q : Fin 4 → ℝ, 0 < p 0 → 0 < q 0 →
      (∫ a : Fin 3 → ℝ,
          ((reflFeature p a * reflFeature q a : ℝ) : ℂ))
        = ((pairwiseCovKernel (reflPoint p) q : ℝ) : ℂ) := by
    intro p q hp hq
    rw [pairwiseCovKernel_reflPoint_eq_integral_feature hp hq]
    exact integral_ofReal (𝕜 := ℂ)
  rw [hcast (x i) (x j) (hx i) (hx j),
    hcast (y i) (y j) (hy i) (hy j)]
  push_cast
  ring

theorem integrable_pairFeature_term_swap {k : ℕ} (c : Fin k → ℂ)
    (x y : Fin k → Fin 4 → ℝ) (i j : Fin k) :
    Integrable (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      (starRingEnd ℂ) (pairFeature c x y i (z.2, z.1))
        * pairFeature c x y j z) := by
  have ha : Integrable (fun a : Fin 3 → ℝ =>
      ((reflFeature (y i) a * reflFeature (x j) a : ℝ) : ℂ)) :=
    (integrable_reflFeature_mul (y i) (x j)).ofReal
  have hb : Integrable (fun b : Fin 3 → ℝ =>
      ((reflFeature (x i) b * reflFeature (y j) b : ℝ) : ℂ)) :=
    (integrable_reflFeature_mul (x i) (y j)).ofReal
  have h := (ha.mul_prod hb).const_mul
    ((starRingEnd ℂ) (c i) * c j)
  refine h.congr ?_
  filter_upwards with z
  unfold pairFeature
  simp only [map_mul, Complex.conj_ofReal]
  push_cast
  ring

theorem integral_pairFeature_term_swap {k : ℕ} (c : Fin k → ℂ)
    (x y : Fin k → Fin 4 → ℝ)
    (hx : ∀ i, 0 < x i 0) (hy : ∀ i, 0 < y i 0) (i j : Fin k) :
    (∫ z : (Fin 3 → ℝ) × (Fin 3 → ℝ),
        (starRingEnd ℂ) (pairFeature c x y i (z.2, z.1))
          * pairFeature c x y j z)
      = (starRingEnd ℂ) (c i) * c j
        * ((pairwiseCovKernel (reflPoint (x i)) (y j)
            * pairwiseCovKernel (reflPoint (y i)) (x j) : ℝ) : ℂ) := by
  have heq : (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
        (starRingEnd ℂ) (pairFeature c x y i (z.2, z.1))
          * pairFeature c x y j z)
      = fun z => ((starRingEnd ℂ) (c i) * c j)
          * (((reflFeature (y i) z.1 * reflFeature (x j) z.1 : ℝ) : ℂ)
            * ((reflFeature (x i) z.2 * reflFeature (y j) z.2 : ℝ) : ℂ)) := by
    funext z
    unfold pairFeature
    simp only [map_mul, Complex.conj_ofReal]
    push_cast
    ring
  rw [heq, integral_const_mul, MeasureTheory.Measure.volume_eq_prod,
    integral_prod_mul
      (fun a : Fin 3 → ℝ =>
        ((reflFeature (y i) a * reflFeature (x j) a : ℝ) : ℂ))
      (fun b : Fin 3 → ℝ =>
        ((reflFeature (x i) b * reflFeature (y j) b : ℝ) : ℂ))]
  have hcast : ∀ p q : Fin 4 → ℝ, 0 < p 0 → 0 < q 0 →
      (∫ a : Fin 3 → ℝ,
          ((reflFeature p a * reflFeature q a : ℝ) : ℂ))
        = ((pairwiseCovKernel (reflPoint p) q : ℝ) : ℂ) := by
    intro p q hp hq
    rw [pairwiseCovKernel_reflPoint_eq_integral_feature hp hq]
    exact integral_ofReal (𝕜 := ℂ)
  rw [hcast (y i) (x j) (hy i) (hx j),
    hcast (x i) (y j) (hx i) (hy j)]
  push_cast
  ring


theorem integrable_pairFeature_term_conj_swap {k : ℕ} (c : Fin k → ℂ)
    (x y : Fin k → Fin 4 → ℝ) (i j : Fin k) :
    Integrable (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      (starRingEnd ℂ) (pairFeature c x y i z)
        * pairFeature c x y j (z.2, z.1)) := by
  have ha : Integrable (fun a : Fin 3 → ℝ =>
      ((reflFeature (x i) a * reflFeature (y j) a : ℝ) : ℂ)) :=
    (integrable_reflFeature_mul (x i) (y j)).ofReal
  have hb : Integrable (fun b : Fin 3 → ℝ =>
      ((reflFeature (y i) b * reflFeature (x j) b : ℝ) : ℂ)) :=
    (integrable_reflFeature_mul (y i) (x j)).ofReal
  have h := (ha.mul_prod hb).const_mul
    ((starRingEnd ℂ) (c i) * c j)
  refine h.congr ?_
  filter_upwards with z
  unfold pairFeature
  simp only [map_mul, Complex.conj_ofReal]
  push_cast
  ring

/-- The two cross pairings of a reflected two-point monomial
combine into half a squared norm after symmetrizing the two
spatial centers, outright. Neither pairing is claimed
positive alone. -/
theorem pairCross_sum_eq_half_integral_normSq {k : ℕ}
    (c : Fin k → ℂ) (x y : Fin k → Fin 4 → ℝ)
    (hx : ∀ i, 0 < x i 0) (hy : ∀ i, 0 < y i 0) :
    (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
        * ((pairwiseCovKernel (reflPoint (x i)) (x j)
            * pairwiseCovKernel (reflPoint (y i)) (y j) : ℝ) : ℂ))
      + (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
        * ((pairwiseCovKernel (reflPoint (x i)) (y j)
            * pairwiseCovKernel (reflPoint (y i)) (x j) : ℝ) : ℂ))
      = (((1 / 2) * ∫ z : (Fin 3 → ℝ) × (Fin 3 → ℝ),
          Complex.normSq
            ((∑ j, pairFeature c x y j z)
              + ∑ j, pairFeature c x y j (z.2, z.1)) : ℝ) : ℂ) := by
  set B : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℂ :=
    fun z => ∑ j, pairFeature c x y j z with hB
  have hS1 : (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
        * ((pairwiseCovKernel (reflPoint (x i)) (x j)
            * pairwiseCovKernel (reflPoint (y i)) (y j) : ℝ) : ℂ))
      = ∫ z : (Fin 3 → ℝ) × (Fin 3 → ℝ),
          (starRingEnd ℂ) (B z) * B z := by
    rw [hB]
    simp only [map_sum, Finset.sum_mul_sum]
    rw [integral_finsetSum _ (fun i _ =>
      integrable_finsetSum _ fun j _ =>
        integrable_pairFeature_term c x y i j)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ =>
      integrable_pairFeature_term c x y i j)]
    apply Finset.sum_congr rfl
    intro j _
    exact (integral_pairFeature_term c x y hx hy i j).symm
  have hS2 : (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
        * ((pairwiseCovKernel (reflPoint (x i)) (y j)
            * pairwiseCovKernel (reflPoint (y i)) (x j) : ℝ) : ℂ))
      = ∫ z : (Fin 3 → ℝ) × (Fin 3 → ℝ),
          (starRingEnd ℂ) (B (z.2, z.1)) * B z := by
    rw [hB]
    simp only [map_sum, Finset.sum_mul_sum]
    rw [integral_finsetSum _ (fun i _ =>
      integrable_finsetSum _ fun j _ =>
        integrable_pairFeature_term_swap c x y i j)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ =>
      integrable_pairFeature_term_swap c x y i j)]
    apply Finset.sum_congr rfl
    intro j _
    exact (integral_pairFeature_term_swap c x y hx hy i j).symm
  have hint1 : Integrable (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      (starRingEnd ℂ) (B z) * B z) := by
    rw [hB]
    simp only [map_sum, Finset.sum_mul_sum]
    exact integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ =>
        integrable_pairFeature_term c x y i j
  have hint2 : Integrable (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      (starRingEnd ℂ) (B (z.2, z.1)) * B z) := by
    rw [hB]
    simp only [map_sum, Finset.sum_mul_sum]
    exact integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ =>
        integrable_pairFeature_term_swap c x y i j
  have hint3 : Integrable (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      (starRingEnd ℂ) (B z) * B (z.2, z.1)) := by
    rw [hB]
    simp only [map_sum, Finset.sum_mul_sum]
    exact integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ =>
        integrable_pairFeature_term_conj_swap c x y i j
  have hint4 : Integrable (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      (starRingEnd ℂ) (B (z.2, z.1)) * B (z.2, z.1)) := by
    have hswap : Integrable (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
        (fun w => (starRingEnd ℂ) (B w) * B w) z.swap) := by
      rw [MeasureTheory.Measure.volume_eq_prod] at hint1 ⊢
      exact (integrable_swap_iff).mpr hint1
    refine hswap.congr ?_
    filter_upwards with z
    rfl
  have hswap1 : (∫ z : (Fin 3 → ℝ) × (Fin 3 → ℝ),
        (starRingEnd ℂ) (B (z.2, z.1)) * B (z.2, z.1))
      = ∫ z : (Fin 3 → ℝ) × (Fin 3 → ℝ),
          (starRingEnd ℂ) (B z) * B z := by
    have h := integral_prod_swap
      (μ := (volume : Measure (Fin 3 → ℝ)))
      (ν := (volume : Measure (Fin 3 → ℝ)))
      (fun w => (starRingEnd ℂ) (B w) * B w)
    rw [MeasureTheory.Measure.volume_eq_prod]
    exact h
  have hS2real : (starRingEnd ℂ)
        (∫ z : (Fin 3 → ℝ) × (Fin 3 → ℝ),
          (starRingEnd ℂ) (B (z.2, z.1)) * B z)
      = ∫ z : (Fin 3 → ℝ) × (Fin 3 → ℝ),
          (starRingEnd ℂ) (B (z.2, z.1)) * B z := by
    rw [← integral_conj]
    have h := integral_prod_swap
      (μ := (volume : Measure (Fin 3 → ℝ)))
      (ν := (volume : Measure (Fin 3 → ℝ)))
      (fun w => (starRingEnd ℂ) (B w) * B (w.2, w.1))
    rw [MeasureTheory.Measure.volume_eq_prod]
    calc (∫ x : (Fin 3 → ℝ) × (Fin 3 → ℝ),
          (starRingEnd ℂ) ((starRingEnd ℂ) (B (x.2, x.1)) * B x)
            ∂volume.prod volume)
        = ∫ z : (Fin 3 → ℝ) × (Fin 3 → ℝ),
            (starRingEnd ℂ) (B z) * B (z.2, z.1)
            ∂volume.prod volume := by
          apply integral_congr_ae
          filter_upwards with z
          simp only [map_mul, Complex.conj_conj]
          ring
      _ = ∫ z : (Fin 3 → ℝ) × (Fin 3 → ℝ),
            (starRingEnd ℂ) (B z.swap) * B (z.swap.2, z.swap.1)
            ∂volume.prod volume := h.symm
      _ = ∫ z : (Fin 3 → ℝ) × (Fin 3 → ℝ),
            (starRingEnd ℂ) (B (z.2, z.1)) * B z
            ∂volume.prod volume := by
          apply integral_congr_ae
          filter_upwards with z
          simp [Prod.swap]
  have hnorm : (((∫ z : (Fin 3 → ℝ) × (Fin 3 → ℝ),
          Complex.normSq (B z + B (z.2, z.1)) : ℝ)) : ℂ)
      = 2 * ((∫ z : (Fin 3 → ℝ) × (Fin 3 → ℝ),
            (starRingEnd ℂ) (B z) * B z)
          + ∫ z : (Fin 3 → ℝ) × (Fin 3 → ℝ),
            (starRingEnd ℂ) (B (z.2, z.1)) * B z) := by
    rw [← integral_complex_ofReal]
    have hexp : (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
          ((Complex.normSq (B z + B (z.2, z.1)) : ℝ) : ℂ))
        = fun z => ((starRingEnd ℂ) (B z) * B z
            + (starRingEnd ℂ) (B z) * B (z.2, z.1))
          + ((starRingEnd ℂ) (B (z.2, z.1)) * B z
            + (starRingEnd ℂ) (B (z.2, z.1)) * B (z.2, z.1)) := by
      funext z
      rw [Complex.normSq_eq_conj_mul_self]
      simp only [map_add]
      ring
    have hadd := integral_add (hint1.add hint3) (hint2.add hint4)
    have hadd13 := integral_add hint1 hint3
    have hadd24 := integral_add hint2 hint4
    simp only [Pi.add_def] at hadd hadd13 hadd24
    rw [hexp, hadd, hadd13, hadd24, hswap1]
    have hconj : (∫ z : (Fin 3 → ℝ) × (Fin 3 → ℝ),
          (starRingEnd ℂ) (B z) * B (z.2, z.1))
        = ∫ z : (Fin 3 → ℝ) × (Fin 3 → ℝ),
            (starRingEnd ℂ) (B (z.2, z.1)) * B z := by
      rw [← hS2real, ← integral_conj]
      apply integral_congr_ae
      filter_upwards with z
      simp only [map_mul, Complex.conj_conj]
      ring
    rw [hconj]
    ring
  rw [hS1, hS2]
  push_cast
  linear_combination (-1 / 2 : ℂ) * hnorm

/-- The combined cross pairings are positive semidefinite,
outright. -/
theorem pairCross_psd {k : ℕ}
    (c : Fin k → ℂ) (x y : Fin k → Fin 4 → ℝ)
    (hx : ∀ i, 0 < x i 0) (hy : ∀ i, 0 < y i 0) :
    ∃ r : ℝ, 0 ≤ r ∧
      ((∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
          * ((pairwiseCovKernel (reflPoint (x i)) (x j)
              * pairwiseCovKernel (reflPoint (y i)) (y j) : ℝ) : ℂ))
        + (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
          * ((pairwiseCovKernel (reflPoint (x i)) (y j)
              * pairwiseCovKernel (reflPoint (y i)) (x j) : ℝ) : ℂ)))
      = r := by
  refine ⟨(1 / 2) * ∫ z : (Fin 3 → ℝ) × (Fin 3 → ℝ),
      Complex.normSq
        ((∑ j, pairFeature c x y j z)
          + ∑ j, pairFeature c x y j (z.2, z.1)),
    mul_nonneg (by norm_num)
      (integral_nonneg fun z => Complex.normSq_nonneg _),
    pairCross_sum_eq_half_integral_normSq c x y hx hy⟩

/-! ## Assembled reflection positivity, degrees ≤ 2 -/

/-- **Degree-two assembled reflection positivity, outright.**
The reflected Gram form of two-point monomials of the
ledger-331 Wick family is a nonnegative real: a vacuum
contraction square plus the combined cross pairings. -/
theorem gaussianWick_degree_two_reflected_psd {k : ℕ}
    (c : Fin k → ℂ) (x y : Fin k → Fin 4 → ℝ)
    (hx : ∀ i, 0 < x i 0) (hy : ∀ i, 0 < y i 0) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
        * ((gaussianWickKernel 4
            (tupleOf4 (reflPoint (x i)) (reflPoint (y i))
              (x j) (y j)) : ℝ) : ℂ))
      = r := by
  obtain ⟨r, hr, heq⟩ := pairCross_psd c x y hx hy
  refine ⟨Complex.normSq
      (∑ j, c j * ((pairwiseCovKernel (x j) (y j) : ℝ) : ℂ)) + r,
    add_nonneg (Complex.normSq_nonneg _) hr, ?_⟩
  have hexpand : (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
        * ((gaussianWickKernel 4
            (tupleOf4 (reflPoint (x i)) (reflPoint (y i))
              (x j) (y j)) : ℝ) : ℂ))
      = (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
          * ((pairwiseCovKernel (x i) (y i)
              * pairwiseCovKernel (x j) (y j) : ℝ) : ℂ))
        + ((∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
            * ((pairwiseCovKernel (reflPoint (x i)) (x j)
                * pairwiseCovKernel (reflPoint (y i)) (y j) : ℝ) : ℂ))
          + (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
            * ((pairwiseCovKernel (reflPoint (x i)) (y j)
                * pairwiseCovKernel (reflPoint (y i)) (x j) : ℝ) : ℂ))) := by
    simp only [gaussianWickKernel_four_reflected, Complex.ofReal_add,
      mul_add, Finset.sum_add_distrib]
    ring
  have hfirst : (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
        * ((pairwiseCovKernel (x i) (y i)
            * pairwiseCovKernel (x j) (y j) : ℝ) : ℂ))
      = ((Complex.normSq
          (∑ j, c j * ((pairwiseCovKernel (x j) (y j) : ℝ) : ℂ)) : ℝ) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [map_mul, Complex.conj_ofReal]
    push_cast
    ring
  rw [hexpand, hfirst, heq]
  push_cast
  ring

/-- **Assembled reflection positivity in degrees `≤ 2`,
outright.** Vacuum, one-point, and two-point sectors of
the ledger-331 Wick family assembled: the reflected Gram
form, with vacuum/two-point cross terms, is a nonnegative
real. Arbitrary-degree monomials remain frontier. -/
theorem gaussianWick_assembled_reflectionPositive_le_two
    {k l : ℕ} (a : ℂ)
    (p : Fin k → Fin 4 → ℝ) (hp : ∀ i, 0 < p i 0) (d : Fin k → ℂ)
    (x y : Fin l → Fin 4 → ℝ)
    (hx : ∀ i, 0 < x i 0) (hy : ∀ i, 0 < y i 0) (c : Fin l → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧
      ((starRingEnd ℂ) a * a
        + (∑ i, ∑ j, (starRingEnd ℂ) (d i) * d j
            * ((pairwiseCovKernel (reflPoint (p i)) (p j) : ℝ) : ℂ))
        + (∑ j, ((starRingEnd ℂ) a * c j
              * ((pairwiseCovKernel (x j) (y j) : ℝ) : ℂ)
            + (starRingEnd ℂ) (c j) * a
              * ((pairwiseCovKernel (x j) (y j) : ℝ) : ℂ)))
        + (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
            * ((gaussianWickKernel 4
                (tupleOf4 (reflPoint (x i)) (reflPoint (y i))
                  (x j) (y j)) : ℝ) : ℂ)))
      = r := by
  obtain ⟨r₁, hr₁, heq₁⟩ :=
    gaussianWick_assembled_reflectionPositive_one p hp d
  obtain ⟨r₂, hr₂, heq₂⟩ := pairCross_psd c x y hx hy
  refine ⟨Complex.normSq
        (a + ∑ j, c j * ((pairwiseCovKernel (x j) (y j) : ℝ) : ℂ))
      + r₁ + r₂,
    add_nonneg (add_nonneg (Complex.normSq_nonneg _) hr₁) hr₂, ?_⟩
  have hexpand : (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
        * ((gaussianWickKernel 4
            (tupleOf4 (reflPoint (x i)) (reflPoint (y i))
              (x j) (y j)) : ℝ) : ℂ))
      = (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
          * ((pairwiseCovKernel (x i) (y i)
              * pairwiseCovKernel (x j) (y j) : ℝ) : ℂ))
        + ((∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
            * ((pairwiseCovKernel (reflPoint (x i)) (x j)
                * pairwiseCovKernel (reflPoint (y i)) (y j) : ℝ) : ℂ))
          + (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
            * ((pairwiseCovKernel (reflPoint (x i)) (y j)
                * pairwiseCovKernel (reflPoint (y i)) (x j) : ℝ) : ℂ))) := by
    simp only [gaussianWickKernel_four_reflected, Complex.ofReal_add,
      mul_add, Finset.sum_add_distrib]
    ring
  have hnorm : ((Complex.normSq
        (a + ∑ j, c j * ((pairwiseCovKernel (x j) (y j) : ℝ) : ℂ)) : ℝ) : ℂ)
      = (starRingEnd ℂ) a * a
        + (∑ j, ((starRingEnd ℂ) a * c j
              * ((pairwiseCovKernel (x j) (y j) : ℝ) : ℂ)
            + (starRingEnd ℂ) (c j) * a
              * ((pairwiseCovKernel (x j) (y j) : ℝ) : ℂ)))
        + (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
            * ((pairwiseCovKernel (x i) (y i)
                * pairwiseCovKernel (x j) (y j) : ℝ) : ℂ)) := by
    rw [Complex.normSq_eq_conj_mul_self, map_add, map_sum]
    simp only [add_mul, mul_add, Finset.mul_sum,
      Finset.sum_mul, map_mul, Complex.conj_ofReal,
      Finset.sum_add_distrib]
    have hdouble : (∑ j, ∑ i, (starRingEnd ℂ) (c i)
          * ((pairwiseCovKernel (x i) (y i) : ℝ) : ℂ)
          * (c j * ((pairwiseCovKernel (x j) (y j) : ℝ) : ℂ)))
        = ∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
            * ((pairwiseCovKernel (x i) (y i)
                * pairwiseCovKernel (x j) (y j) : ℝ) : ℂ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
    have hs1 : (∑ i, (starRingEnd ℂ) (c i)
          * ((pairwiseCovKernel (x i) (y i) : ℝ) : ℂ) * a)
        = ∑ j, (starRingEnd ℂ) (c j) * a
            * ((pairwiseCovKernel (x j) (y j) : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun j _ => by ring
    have hs2 : (∑ j, (starRingEnd ℂ) a
          * (c j * ((pairwiseCovKernel (x j) (y j) : ℝ) : ℂ)))
        = ∑ j, (starRingEnd ℂ) a * c j
            * ((pairwiseCovKernel (x j) (y j) : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hdouble, hs1, hs2]
    ring
  rw [hexpand, heq₁, heq₂]
  push_cast
  push_cast at hnorm
  linear_combination -hnorm

/-! ## Bessel/Yukawa radial seat -/

/-- Bessel/Yukawa-type radial kernel `exp(-|x-y|)/|x-y|`
off the diagonal, with diagonal convention `0`. The
singularity is priced below, not hidden. -/
noncomputable def besselYukawaKernel (x y : Fin 4 → ℝ) : ℝ :=
  if x = y then 0
  else Real.exp (-Real.sqrt (euclidSqDist x y))
    / Real.sqrt (euclidSqDist x y)

theorem besselYukawaKernel_of_ne {x y : Fin 4 → ℝ} (h : x ≠ y) :
    besselYukawaKernel x y
      = Real.exp (-Real.sqrt (euclidSqDist x y))
        / Real.sqrt (euclidSqDist x y) :=
  if_neg h

theorem besselYukawaKernel_pos_of_ne {x y : Fin 4 → ℝ}
    (h : x ≠ y) : 0 < besselYukawaKernel x y := by
  rw [besselYukawaKernel_of_ne h]
  apply div_pos (Real.exp_pos _)
  apply Real.sqrt_pos.mpr
  have hdist := euclidSqDist_nonneg x y
  rcases eq_or_lt_of_le hdist with h0 | hpos
  · exact absurd ((euclidSqDist_eq_zero_iff x y).mp h0.symm) h
  · exact hpos

theorem besselYukawaKernel_nonneg (x y : Fin 4 → ℝ) :
    0 ≤ besselYukawaKernel x y := by
  by_cases h : x = y
  · rw [h]
    simp [besselYukawaKernel]
  · exact le_of_lt (besselYukawaKernel_pos_of_ne h)

theorem besselYukawaKernel_self (x : Fin 4 → ℝ) :
    besselYukawaKernel x x = 0 := by
  simp [besselYukawaKernel]

theorem besselYukawaKernel_symm (x y : Fin 4 → ℝ) :
    besselYukawaKernel x y = besselYukawaKernel y x := by
  by_cases h : x = y
  · rw [h]
  · rw [besselYukawaKernel_of_ne h,
      besselYukawaKernel_of_ne (Ne.symm h), euclidSqDist_symm]

theorem besselYukawaKernel_motion
    (R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (hR : IsOrthogonal R)
    (b x y : Fin 4 → ℝ) :
    besselYukawaKernel (fun c => R x c + b c)
        (fun c => R y c + b c)
      = besselYukawaKernel x y := by
  by_cases h : x = y
  · rw [h]
    simp [besselYukawaKernel]
  · have hne : (fun c => R x c + b c) ≠ (fun c => R y c + b c) := by
      intro heq
      apply h
      have hdist : euclidSqDist (fun c => R x c + b c)
            (fun c => R y c + b c) = 0 := by
        rw [heq, euclidSqDist_self]
      rw [euclidSqDist_motion R hR] at hdist
      exact (euclidSqDist_eq_zero_iff x y).mp hdist
    rw [besselYukawaKernel_of_ne hne, besselYukawaKernel_of_ne h,
      euclidSqDist_motion R hR]

theorem besselYukawaKernel_axisPoint {s t : ℝ} (h : s ≠ t) :
    besselYukawaKernel (axisPoint s) (axisPoint t)
      = Real.exp (-|s - t|) / |s - t| := by
  have hne : axisPoint s ≠ axisPoint t := by
    intro heq
    apply h
    have := congrFun heq 0
    rwa [axisPoint_zero_apply, axisPoint_zero_apply] at this
  rw [besselYukawaKernel_of_ne hne]
  have hdist : euclidSqDist (axisPoint s) (axisPoint t)
      = (s - t) ^ 2 := by
    unfold euclidSqDist axisPoint
    rw [Fin.sum_univ_succ]
    simp [Fin.succ_ne_zero]
  rw [hdist, Real.sqrt_sq_eq_abs]

theorem besselYukawaKernel_refl_axisPoint {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) :
    besselYukawaKernel (reflPoint (axisPoint s)) (axisPoint t)
      = Real.exp (-(s + t)) / (s + t) := by
  have hne : reflPoint (axisPoint s) ≠ axisPoint t := by
    intro heq
    have h0 := congrFun heq 0
    unfold reflPoint at h0
    simp [axisPoint] at h0
    linarith
  rw [besselYukawaKernel_of_ne hne,
    euclidSqDist_reflPoint, spatialSqDist_axisPoint,
    axisPoint_zero_apply, axisPoint_zero_apply, add_zero,
    Real.sqrt_sq_eq_abs, abs_of_pos (by linarith : (0:ℝ) < s + t)]

/-- Laplace representation of the Bessel/Yukawa profile. -/
theorem besselYukawaProfile_eq_integral {d : ℝ} (hd : 0 < d) :
    Real.exp (-d) / d
      = ∫ u : ℝ in Set.Ioi 0, Real.exp (-(1 + u) * d) := by
  have heq : (fun u : ℝ => Real.exp (-(1 + u) * d))
      = fun u => Real.exp (-d) * Real.exp ((-d) * u) := by
    funext u
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq, integral_const_mul,
    integral_exp_mul_Ioi (by linarith : (-d : ℝ) < 0) 0]
  simp
  field_simp

/-- Reflection positivity of the Bessel/Yukawa seat on the
time axis, outright, by its Laplace representation. -/
theorem besselYukawaKernel_axis_reflected_psd {k : ℕ}
    (t : Fin k → ℝ) (ht : ∀ i, 0 < t i) (c : Fin k → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
        * ((besselYukawaKernel (reflPoint (axisPoint (t i)))
            (axisPoint (t j)) : ℝ) : ℂ))
      = r := by
  set Φ : Fin k → ℝ → ℂ := fun j u =>
    c j * ((Real.exp (-(1 + u) * t j) : ℝ) : ℂ) with hΦ
  refine ⟨∫ u : ℝ in Set.Ioi 0,
      Complex.normSq (∑ j, Φ j u),
    integral_nonneg fun u => Complex.normSq_nonneg _, ?_⟩
  have hterm : ∀ i j : Fin k,
      (starRingEnd ℂ) (c i) * c j
          * ((besselYukawaKernel (reflPoint (axisPoint (t i)))
              (axisPoint (t j)) : ℝ) : ℂ)
        = ∫ u : ℝ in Set.Ioi 0,
            (starRingEnd ℂ) (Φ i u) * Φ j u := by
    intro i j
    rw [besselYukawaKernel_refl_axisPoint (ht i) (ht j),
      besselYukawaProfile_eq_integral (by linarith [ht i, ht j])]
    rw [← integral_complex_ofReal, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    rw [hΦ]
    simp only [map_mul, Complex.conj_ofReal]
    push_cast
    rw [show (-(1 + (u : ℂ)) * ((t i : ℂ) + (t j : ℂ)))
        = (-(1 + (u : ℂ)) * (t i : ℂ))
          + (-(1 + (u : ℂ)) * (t j : ℂ)) by ring,
      Complex.exp_add]
    ring
  have hint : ∀ i j : Fin k,
      IntegrableOn (fun u : ℝ =>
        (starRingEnd ℂ) (Φ i u) * Φ j u) (Set.Ioi 0) := by
    intro i j
    have hreal : IntegrableOn
        (fun u : ℝ => Real.exp (-(1 + u) * (t i + t j)))
        (Set.Ioi 0) := by
      have heq : (fun u : ℝ => Real.exp (-(1 + u) * (t i + t j)))
          = fun u => Real.exp (-(t i + t j))
              * Real.exp ((-(t i + t j)) * u) := by
        funext u
        rw [← Real.exp_add]
        congr 1
        ring
      rw [heq]
      exact (integrableOn_exp_mul_Ioi
        (by linarith [ht i, ht j] : (-(t i + t j) : ℝ) < 0) 0).const_mul _
    have h := (hreal.ofReal).const_mul
      ((starRingEnd ℂ) (c i) * c j)
    refine h.congr ?_
    filter_upwards with u
    rw [hΦ]
    simp only [map_mul, Complex.conj_ofReal]
    norm_cast
    have hexp : Real.exp (-(1 + u) * (t i + t j))
        = Real.exp (-(1 + u) * t i) * Real.exp (-(1 + u) * t j) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    simp only [RCLike.ofReal_mul]
    rw [mul_assoc ((starRingEnd ℂ) (c i)) (c j) _,
      mul_left_comm (c j) _ _, ← mul_assoc]
    rfl
  calc (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
        * ((besselYukawaKernel (reflPoint (axisPoint (t i)))
            (axisPoint (t j)) : ℝ) : ℂ))
      = ∑ i, ∑ j, ∫ u : ℝ in Set.Ioi 0,
            (starRingEnd ℂ) (Φ i u) * Φ j u :=
        Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => hterm i j
    _ = ∫ u : ℝ in Set.Ioi 0, ∑ i, ∑ j,
            (starRingEnd ℂ) (Φ i u) * Φ j u := by
        rw [integral_finsetSum _ (fun i _ =>
          integrable_finsetSum _ fun j _ => hint i j)]
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_finsetSum _ (fun j _ => hint i j)]
    _ = ((∫ u : ℝ in Set.Ioi 0,
            Complex.normSq (∑ j, Φ j u) : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        apply integral_congr_ae
        filter_upwards with u
        rw [Complex.normSq_eq_conj_mul_self, map_sum,
          Finset.sum_mul_sum]

theorem besselYukawaKernel_self_timeShift {T : ℝ} (hT : T ≠ 0)
    (x : Fin 4 → ℝ) :
    besselYukawaKernel x
        (x + fun c => if c = 0 then T else 0)
      = Real.exp (-|T|) / |T| := by
  have hne : x ≠ x + fun c => if c = 0 then T else 0 := by
    intro heq
    apply hT
    have h0 := congrFun heq 0
    simp [Pi.add_apply] at h0
    linarith
  rw [besselYukawaKernel_of_ne hne]
  have hdist : euclidSqDist x
        (x + fun c => if c = 0 then T else 0) = T ^ 2 := by
    unfold euclidSqDist
    rw [Fin.sum_univ_succ]
    simp [Pi.add_apply, Fin.succ_ne_zero]
  rw [hdist, Real.sqrt_sq_eq_abs]

theorem besselYukawaKernel_tendsto_timeShift (x : Fin 4 → ℝ) :
    Tendsto (fun T : ℝ => besselYukawaKernel x
        (x + fun c => if c = 0 then T else 0))
      atTop (nhds 0) := by
  refine squeeze_zero_norm' ?_
    Real.tendsto_exp_neg_atTop_nhds_zero
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  rw [besselYukawaKernel_self_timeShift (by linarith : T ≠ 0) x,
    abs_of_pos (by linarith : (0:ℝ) < T), Real.norm_of_nonneg
      (div_nonneg (Real.exp_nonneg _) (by linarith))]
  calc Real.exp (-T) / T ≤ Real.exp (-T) / 1 :=
        div_le_div_of_nonneg_left (Real.exp_nonneg _)
          (by norm_num) hT
    _ = Real.exp (-T) := div_one _

/-- **Kill.** The Bessel/Yukawa seat is unbounded near the
diagonal: it is not a bounded covariance seat. -/
theorem besselYukawaKernel_not_bounded_near_diagonal :
    ∀ B : ℝ, ∃ t : ℝ, 0 < t ∧
      B < besselYukawaKernel (axisPoint t) (axisPoint 0) := by
  intro B
  obtain ⟨m, hm⟩ := exists_nat_gt (B * Real.exp 1)
  refine ⟨1 / (m + 1 : ℝ), by positivity, ?_⟩
  have hm1 : (0:ℝ) < m + 1 := by positivity
  rw [besselYukawaKernel_axisPoint (by positivity :
      (1 / (m + 1 : ℝ)) ≠ 0)]
  simp only [sub_zero, abs_of_pos (by positivity :
    (0:ℝ) < 1 / (m + 1 : ℝ))]
  have hexp : Real.exp (-1 : ℝ)
      ≤ Real.exp (-(1 / (m + 1 : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have h1 : 1 / (m + 1 : ℝ) ≤ 1 := by
      rw [div_le_one hm1]
      have : (0:ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    linarith
  have hval : (m + 1 : ℝ) * Real.exp (-1 : ℝ)
      ≤ Real.exp (-(1 / (m + 1 : ℝ))) / (1 / (m + 1 : ℝ)) := by
    rw [div_div_eq_mul_div, div_one]
    have hmul := mul_le_mul_of_nonneg_right hexp (le_of_lt hm1)
    convert hmul using 1 <;> ring
  refine lt_of_lt_of_le (b := (m + 1 : ℝ) * Real.exp (-1 : ℝ)) ?_ hval
  rw [Real.exp_neg]
  have hm' : B * Real.exp 1 < m + 1 := by
    have : (m : ℝ) ≤ m + 1 := by linarith [show (0:ℝ) ≤ (m:ℝ) from Nat.cast_nonneg m]
    linarith
  show B < (m + 1 : ℝ) / Real.exp 1
  calc B = (B * Real.exp 1) / Real.exp 1 := by
        field_simp
    _ < (m + 1 : ℝ) / Real.exp 1 :=
        div_lt_div_of_pos_right hm' (Real.exp_pos (1 : ℝ))

theorem besselYukawaKernel_ne_radialGaussianKernel :
    besselYukawaKernel ≠ radialGaussianKernel := by
  intro h
  have hval := congrFun (congrFun h 0) 0
  rw [besselYukawaKernel_self, radialGaussianKernel_self] at hval
  norm_num at hval

theorem besselYukawaKernel_ne_radialExpKernel :
    besselYukawaKernel ≠ radialExpKernel := by
  intro h
  have hval := congrFun (congrFun h 0) 0
  rw [besselYukawaKernel_self, radialExpKernel_self] at hval
  norm_num at hval

theorem besselYukawaKernel_ne_pairwiseCovKernel :
    besselYukawaKernel ≠ pairwiseCovKernel := by
  intro h
  have hval := congrFun (congrFun h 0) 0
  rw [besselYukawaKernel_self] at hval
  have hge := pairwiseCovKernel_self_ge (0 : Fin 4 → ℝ)
  linarith

end ThetLogos
