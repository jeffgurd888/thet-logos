import ThetLogos.RotationCovariantRPBoundedDiagonalSeatPin

/-!
# Ledger 338 — general-position Bessel RP, spectral seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledger 337 priced a trichotomy and named as frontier
general-position reflection positivity of the Bessel seat.
This brick builds the spectral side of that frontier
outright, with its fence on its face:

* The finite-mode spectral Bessel seat
  `∑ₘ (wₘ / 2ωₘ) cos(kₘ·(x⃗−y⃗)) exp(−ωₘ|x₀−y₀|)`,
  `ωₘ = √(|kₘ|²+1)`, `wₘ ≥ 0` — the finite-mode
  truncation of the four-dimensional Bessel covariance
  `K₁(r)/r`, whose spatial Fourier modes are exactly
  `exp(−ω|Δt|)/(2ω)` — is reflection positive in
  general position outright: its reflected Gram form is
  a sum over modes of two squared norms (cosine and sine
  features), for arbitrary finite families of points in
  the open upper half-space and arbitrary complex
  coefficients.
* The same seat is bounded on the diagonal and decays
  exponentially in time separation. It buys the corner
  the trichotomy left open — general-position RP plus
  bounded diagonal plus decay — and pays with rotation
  covariance: a single nonzero mode is not rotation
  covariant, proved by an explicit witness. Finite
  modes break the rotation symmetry the radial profile
  keeps.
* Kills at full volume: the spectral seat is not the
  radial Bessel profile seat (bounded diagonal versus
  the profile's diagonal singularity, ledger 333), and
  no finite mode set is rotation covariant in general.

FENCE ON ITS FACE: this is the finite-mode spectral
seat, not the radial profile `exp(−|x−y|)/|x−y|`;
general-position reflection positivity of that profile
is still not proved here (axis only, ledger 333), the
identification of the mode sum with the radial Bessel
profile `K₁(r)/r` in the continuum mode limit is not
proved here, no interacting field, no mass gap, no
continuum limit, NOT continuum QFT/Yang–Mills/Clay.
FRONTIER: continuum mode limit / radial profile
identification, general-position profile RP,
Källén–Lehmann representation, uniform clustering
continuum limit, mass-gap seat non-degenerate.
-/
open MeasureTheory Filter Topology
namespace ThetLogos

/-! ## Mode frequency and phase -/

/-- Mode frequency `ω = √(|k|² + 1)`, the Bessel
dispersion relation at unit mass. -/
noncomputable def modeOmega (k : Fin 3 → ℝ) : ℝ :=
  Real.sqrt ((∑ c, k c ^ 2) + 1)

theorem modeOmega_pos (k : Fin 3 → ℝ) : 0 < modeOmega k := by
  unfold modeOmega
  apply Real.sqrt_pos.mpr
  have h : 0 ≤ ∑ c, k c ^ 2 :=
    Finset.sum_nonneg fun c _ => sq_nonneg _
  linarith

theorem modeOmega_ge_one (k : Fin 3 → ℝ) : 1 ≤ modeOmega k := by
  unfold modeOmega
  have h : 0 ≤ ∑ c, k c ^ 2 :=
    Finset.sum_nonneg fun c _ => sq_nonneg _
  rw [Real.le_sqrt (by norm_num) (by linarith [h])]
  nlinarith [h]

theorem modeOmega_sq (k : Fin 3 → ℝ) :
    modeOmega k ^ 2 = (∑ c, k c ^ 2) + 1 := by
  unfold modeOmega
  apply Real.sq_sqrt
  have h : 0 ≤ ∑ c, k c ^ 2 :=
    Finset.sum_nonneg fun c _ => sq_nonneg _
  linarith [h]

theorem modeOmega_zero_mode : modeOmega 0 = 1 := by
  unfold modeOmega
  simp

/-- Spatial phase `k·x⃗` of a mode at a spacetime point. -/
noncomputable def spectralModePhase (k : Fin 3 → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ c, k c * spatialPart x c

theorem spectralModePhase_reflPoint (k : Fin 3 → ℝ) (x : Fin 4 → ℝ) :
    spectralModePhase k (reflPoint x) = spectralModePhase k x := by
  unfold spectralModePhase
  rw [spatialPart_reflPoint]

theorem spectralModePhase_sub (k : Fin 3 → ℝ) (x y : Fin 4 → ℝ) :
    spectralModePhase k x - spectralModePhase k y
      = ∑ c, k c * (spatialPart x c - spatialPart y c) := by
  unfold spectralModePhase
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  ring

/-! ## The spectral Bessel kernel -/

/-- Finite-mode spectral Bessel kernel:
`∑ₘ (wₘ/2ωₘ) cos(kₘ·(x⃗−y⃗)) exp(−ωₘ|x₀−y₀|)`. -/
noncomputable def spectralBesselKernel {n : ℕ}
    (w : Fin n → ℝ) (k : Fin n → Fin 3 → ℝ)
    (x y : Fin 4 → ℝ) : ℝ :=
  ∑ m, (w m / (2 * modeOmega (k m)))
    * Real.cos (spectralModePhase (k m) x - spectralModePhase (k m) y)
    * Real.exp (-modeOmega (k m) * |x 0 - y 0|)

theorem spectralBesselKernel_symm {n : ℕ}
    (w : Fin n → ℝ) (k : Fin n → Fin 3 → ℝ)
    (x y : Fin 4 → ℝ) :
    spectralBesselKernel w k x y
      = spectralBesselKernel w k y x := by
  unfold spectralBesselKernel
  apply Finset.sum_congr rfl
  intro m _
  rw [show spectralModePhase (k m) y - spectralModePhase (k m) x
      = -(spectralModePhase (k m) x - spectralModePhase (k m) y) by ring,
    Real.cos_neg,
    show |y 0 - x 0| = |x 0 - y 0| by rw [abs_sub_comm]]

theorem spectralBesselKernel_self {n : ℕ}
    (w : Fin n → ℝ) (k : Fin n → Fin 3 → ℝ)
    (x : Fin 4 → ℝ) :
    spectralBesselKernel w k x x
      = ∑ m, w m / (2 * modeOmega (k m)) := by
  unfold spectralBesselKernel
  apply Finset.sum_congr rfl
  intro m _
  simp

theorem spectralBesselKernel_zero_weights {n : ℕ}
    (k : Fin n → Fin 3 → ℝ) (x y : Fin 4 → ℝ) :
    spectralBesselKernel 0 k x y = 0 := by
  unfold spectralBesselKernel
  simp

theorem spectralBesselKernel_add_weights {n : ℕ}
    (w₁ w₂ : Fin n → ℝ) (k : Fin n → Fin 3 → ℝ)
    (x y : Fin 4 → ℝ) :
    spectralBesselKernel (w₁ + w₂) k x y
      = spectralBesselKernel w₁ k x y
        + spectralBesselKernel w₂ k x y := by
  unfold spectralBesselKernel
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Pi.add_apply]
  ring

theorem spectralBesselKernel_smul_weights {n : ℕ}
    (a : ℝ) (w : Fin n → ℝ) (k : Fin n → Fin 3 → ℝ)
    (x y : Fin 4 → ℝ) :
    spectralBesselKernel (a • w) k x y
      = a * spectralBesselKernel w k x y := by
  unfold spectralBesselKernel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Diagonal bound: the spectral seat is bounded
everywhere by its diagonal weight sum. -/
theorem spectralBesselKernel_abs_le {n : ℕ}
    (w : Fin n → ℝ) (k : Fin n → Fin 3 → ℝ)
    (x y : Fin 4 → ℝ) :
    |spectralBesselKernel w k x y|
      ≤ ∑ m, |w m| / (2 * modeOmega (k m)) := by
  unfold spectralBesselKernel
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  apply Finset.sum_le_sum
  intro m _
  have hω := modeOmega_pos (k m)
  have hcos : |Real.cos (spectralModePhase (k m) x
      - spectralModePhase (k m) y)| ≤ 1 := Real.abs_cos_le_one _
  have hexp : Real.exp (-modeOmega (k m) * |x 0 - y 0|) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ modeOmega (k m) * |x 0 - y 0| :=
      mul_nonneg (le_of_lt hω) (abs_nonneg _)
    linarith
  have hexpnn : 0 ≤ Real.exp (-modeOmega (k m) * |x 0 - y 0|) :=
    Real.exp_nonneg _
  calc |(w m / (2 * modeOmega (k m)))
        * Real.cos (spectralModePhase (k m) x - spectralModePhase (k m) y)
        * Real.exp (-modeOmega (k m) * |x 0 - y 0|)|
      = (|w m| / (2 * modeOmega (k m)))
        * |Real.cos (spectralModePhase (k m) x - spectralModePhase (k m) y)|
        * Real.exp (-modeOmega (k m) * |x 0 - y 0|) := by
        rw [abs_mul, abs_mul, abs_div, abs_of_pos (by positivity :
          (0 : ℝ) < 2 * modeOmega (k m)),
          abs_of_nonneg hexpnn]
    _ ≤ (|w m| / (2 * modeOmega (k m))) * 1 * 1 := by
        apply mul_le_mul _ hexp hexpnn (by positivity)
        apply mul_le_mul_of_nonneg_left hcos
        positivity
    _ = |w m| / (2 * modeOmega (k m)) := by ring

/-- Exponential decay in time separation, at unit rate
or better, since every mode has `ω ≥ 1`. -/
theorem spectralBesselKernel_abs_le_decay {n : ℕ}
    (w : Fin n → ℝ) (k : Fin n → Fin 3 → ℝ)
    (x y : Fin 4 → ℝ) :
    |spectralBesselKernel w k x y|
      ≤ (∑ m, |w m| / (2 * modeOmega (k m)))
        * Real.exp (-|x 0 - y 0|) := by
  unfold spectralBesselKernel
  rw [Finset.sum_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  apply Finset.sum_le_sum
  intro m _
  have hω := modeOmega_pos (k m)
  have hω1 := modeOmega_ge_one (k m)
  have hcos : |Real.cos (spectralModePhase (k m) x
      - spectralModePhase (k m) y)| ≤ 1 := Real.abs_cos_le_one _
  have hexpnn : 0 ≤ Real.exp (-modeOmega (k m) * |x 0 - y 0|) :=
    Real.exp_nonneg _
  have hexple : Real.exp (-modeOmega (k m) * |x 0 - y 0|)
      ≤ Real.exp (-|x 0 - y 0|) := by
    apply Real.exp_le_exp.mpr
    have h : |x 0 - y 0| ≤ modeOmega (k m) * |x 0 - y 0| := by
      nth_rewrite 1 [← one_mul |x 0 - y 0|]
      exact mul_le_mul_of_nonneg_right hω1 (abs_nonneg _)
    linarith
  calc |(w m / (2 * modeOmega (k m)))
        * Real.cos (spectralModePhase (k m) x - spectralModePhase (k m) y)
        * Real.exp (-modeOmega (k m) * |x 0 - y 0|)|
      = (|w m| / (2 * modeOmega (k m)))
        * |Real.cos (spectralModePhase (k m) x - spectralModePhase (k m) y)|
        * Real.exp (-modeOmega (k m) * |x 0 - y 0|) := by
        rw [abs_mul, abs_mul, abs_div, abs_of_pos (by positivity :
          (0 : ℝ) < 2 * modeOmega (k m)),
          abs_of_nonneg hexpnn]
    _ ≤ (|w m| / (2 * modeOmega (k m))) * 1
        * Real.exp (-|x 0 - y 0|) := by
        apply mul_le_mul _ hexple (Real.exp_nonneg _) (by positivity)
        apply mul_le_mul_of_nonneg_left hcos
        positivity
    _ = (|w m| / (2 * modeOmega (k m)))
        * Real.exp (-|x 0 - y 0|) := by ring

theorem spectralBesselKernel_tendsto_axisPoint {n : ℕ}
    (w : Fin n → ℝ) (k : Fin n → Fin 3 → ℝ) :
    Tendsto (fun T : ℝ =>
      spectralBesselKernel w k (axisPoint T) (axisPoint 0))
      atTop (nhds 0) := by
  have hbound : ∀ T : ℝ,
      |spectralBesselKernel w k (axisPoint T) (axisPoint 0)|
        ≤ (∑ m, |w m| / (2 * modeOmega (k m)))
          * Real.exp (-|T|) := by
    intro T
    have h := spectralBesselKernel_abs_le_decay w k
      (axisPoint T) (axisPoint 0)
    rwa [axisPoint_zero_apply, axisPoint_zero_apply,
      sub_zero] at h
  have hlim : Tendsto (fun T : ℝ =>
      (∑ m, |w m| / (2 * modeOmega (k m)))
        * Real.exp (-|T|)) atTop (nhds 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      tendsto_abs_atTop_atTop
    simpa using h.const_mul
      (∑ m, |w m| / (2 * modeOmega (k m)))
  exact squeeze_zero_norm hbound hlim

/-! ## Reflected form: two squared norms per mode -/

/-- Reflected spectral kernel at upper-half-space
points, priced exactly. -/
theorem spectralBesselKernel_refl {n : ℕ}
    (w : Fin n → ℝ) (k : Fin n → Fin 3 → ℝ)
    {x y : Fin 4 → ℝ} (hx : 0 < x 0) (hy : 0 < y 0) :
    spectralBesselKernel w k (reflPoint x) y
      = ∑ m, (w m / (2 * modeOmega (k m)))
        * Real.cos (spectralModePhase (k m) x - spectralModePhase (k m) y)
        * Real.exp (-modeOmega (k m) * (x 0 + y 0)) := by
  unfold spectralBesselKernel
  apply Finset.sum_congr rfl
  intro m _
  rw [spectralModePhase_reflPoint]
  congr 2
  have hrefl : reflPoint x 0 = -x 0 := by
    unfold reflPoint
    simp
  rw [hrefl, show |-x 0 - y 0| = x 0 + y 0 by
    rw [show -x 0 - y 0 = -(x 0 + y 0) by ring, abs_neg,
      abs_of_pos (by linarith)]]

/-- **General-position reflection positivity, outright.**
The reflected Gram form of the spectral Bessel seat is
a sum over modes of two squared norms. -/
theorem spectralBesselKernel_reflected_form {n : ℕ}
    (w : Fin n → ℝ) (k : Fin n → Fin 3 → ℝ)
    {p : ℕ} (x : Fin p → Fin 4 → ℝ)
    (hx : ∀ i, 0 < x i 0) (c : Fin p → ℂ) :
    (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
      * ((spectralBesselKernel w k (reflPoint (x i)) (x j)
          : ℝ) : ℂ))
    = ∑ m, ((w m / (2 * modeOmega (k m)) : ℝ) : ℂ)
        * ((Complex.normSq (∑ j, c j
              * ((Real.cos (spectralModePhase (k m) (x j))
                  * Real.exp (-modeOmega (k m) * x j 0)
                  : ℝ) : ℂ))
            + Complex.normSq (∑ j, c j
              * ((Real.sin (spectralModePhase (k m) (x j))
                  * Real.exp (-modeOmega (k m) * x j 0)
                  : ℝ) : ℂ)) : ℝ) : ℂ) := by
  have hterm : ∀ i j : Fin p, ∀ m : Fin n,
      (starRingEnd ℂ) (c i) * c j
        * (((w m / (2 * modeOmega (k m)))
            * Real.cos (spectralModePhase (k m) (x i)
                - spectralModePhase (k m) (x j))
            * Real.exp (-modeOmega (k m) * (x i 0 + x j 0))
            : ℝ) : ℂ)
      = ((w m / (2 * modeOmega (k m)) : ℝ) : ℂ)
        * ((starRingEnd ℂ) (c i
              * ((Real.cos (spectralModePhase (k m) (x i))
                  * Real.exp (-modeOmega (k m) * x i 0)
                  : ℝ) : ℂ))
            * (c j * ((Real.cos (spectralModePhase (k m) (x j))
                  * Real.exp (-modeOmega (k m) * x j 0)
                  : ℝ) : ℂ))
          + (starRingEnd ℂ) (c i
              * ((Real.sin (spectralModePhase (k m) (x i))
                  * Real.exp (-modeOmega (k m) * x i 0)
                  : ℝ) : ℂ))
            * (c j * ((Real.sin (spectralModePhase (k m) (x j))
                  * Real.exp (-modeOmega (k m) * x j 0)
                  : ℝ) : ℂ))) := by
    intro i j m
    have hreal : (w m / (2 * modeOmega (k m)))
          * Real.cos (spectralModePhase (k m) (x i)
              - spectralModePhase (k m) (x j))
          * Real.exp (-modeOmega (k m) * (x i 0 + x j 0))
        = (w m / (2 * modeOmega (k m)))
          * ((Real.cos (spectralModePhase (k m) (x i))
                * Real.exp (-modeOmega (k m) * x i 0))
              * (Real.cos (spectralModePhase (k m) (x j))
                * Real.exp (-modeOmega (k m) * x j 0))
            + (Real.sin (spectralModePhase (k m) (x i))
                * Real.exp (-modeOmega (k m) * x i 0))
              * (Real.sin (spectralModePhase (k m) (x j))
                * Real.exp (-modeOmega (k m) * x j 0))) := by
      rw [Real.cos_sub]
      have hexp : Real.exp (-modeOmega (k m) * (x i 0 + x j 0))
          = Real.exp (-modeOmega (k m) * x i 0)
            * Real.exp (-modeOmega (k m) * x j 0) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      ring
    rw [hreal]
    simp only [map_mul, Complex.conj_ofReal]
    push_cast
    ring
  calc (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
        * ((spectralBesselKernel w k (reflPoint (x i)) (x j)
            : ℝ) : ℂ))
      = ∑ i, ∑ j, ∑ m, (starRingEnd ℂ) (c i) * c j
          * (((w m / (2 * modeOmega (k m)))
              * Real.cos (spectralModePhase (k m) (x i)
                  - spectralModePhase (k m) (x j))
              * Real.exp (-modeOmega (k m) * (x i 0 + x j 0))
              : ℝ) : ℂ) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [spectralBesselKernel_refl w k (hx i) (hx j)]
        rw [Complex.ofReal_sum, Finset.mul_sum]
    _ = ∑ i, ∑ m, ∑ j, (starRingEnd ℂ) (c i) * c j
          * (((w m / (2 * modeOmega (k m)))
              * Real.cos (spectralModePhase (k m) (x i)
                  - spectralModePhase (k m) (x j))
              * Real.exp (-modeOmega (k m) * (x i 0 + x j 0))
              : ℝ) : ℂ) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
    _ = ∑ m, ∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
          * (((w m / (2 * modeOmega (k m)))
              * Real.cos (spectralModePhase (k m) (x i)
                  - spectralModePhase (k m) (x j))
              * Real.exp (-modeOmega (k m) * (x i 0 + x j 0))
              : ℝ) : ℂ) :=
        Finset.sum_comm
    _ = ∑ m, ((w m / (2 * modeOmega (k m)) : ℝ) : ℂ)
          * ((Complex.normSq (∑ j, c j
                * ((Real.cos (spectralModePhase (k m) (x j))
                    * Real.exp (-modeOmega (k m) * x j 0)
                    : ℝ) : ℂ))
              + Complex.normSq (∑ j, c j
                * ((Real.sin (spectralModePhase (k m) (x j))
                    * Real.exp (-modeOmega (k m) * x j 0)
                    : ℝ) : ℂ)) : ℝ) : ℂ) := by
        apply Finset.sum_congr rfl
        intro m _
        rw [Complex.ofReal_add, mul_add]
        have hnorm : ∀ u : Fin p → ℝ,
            ((Complex.normSq (∑ j, c j * ((u j : ℝ) : ℂ))
              : ℝ) : ℂ)
            = ∑ i, ∑ j, (starRingEnd ℂ) (c i * ((u i : ℝ) : ℂ))
                * (c j * ((u j : ℝ) : ℂ)) := by
          intro u
          rw [Complex.normSq_eq_conj_mul_self, map_sum,
            Finset.sum_mul_sum]
        rw [hnorm, hnorm, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [hterm i j m]
        ring

theorem spectralBesselKernel_reflected_psd {n : ℕ}
    {w : Fin n → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : Fin n → Fin 3 → ℝ)
    {p : ℕ} (x : Fin p → Fin 4 → ℝ)
    (hx : ∀ i, 0 < x i 0) (c : Fin p → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
        * ((spectralBesselKernel w k (reflPoint (x i)) (x j)
            : ℝ) : ℂ))
      = r := by
  refine ⟨∑ m, (w m / (2 * modeOmega (k m)))
      * (Complex.normSq (∑ j, c j
            * ((Real.cos (spectralModePhase (k m) (x j))
                * Real.exp (-modeOmega (k m) * x j 0)
                : ℝ) : ℂ))
          + Complex.normSq (∑ j, c j
            * ((Real.sin (spectralModePhase (k m) (x j))
                * Real.exp (-modeOmega (k m) * x j 0)
                : ℝ) : ℂ))),
    Finset.sum_nonneg fun m _ => mul_nonneg
      (div_nonneg (hw m) (by positivity [modeOmega_pos (k m)]))
      (add_nonneg (Complex.normSq_nonneg _)
        (Complex.normSq_nonneg _)), ?_⟩
  rw [spectralBesselKernel_reflected_form w k x hx c]
  push_cast
  rfl

/-! ## Kills: not rotation covariant, not the profile -/

/-- Single-mode witness points: phase `π` versus phase
`0` after rotating the spatial direction. -/
theorem spectralBesselKernel_single_mode_not_rotation :
    spectralBesselKernel (fun _ : Fin 1 => 1)
        (fun _ : Fin 1 => ![1, 0, 0])
        ![0, Real.pi, 0, 0] ![0, 0, 0, 0]
      ≠ spectralBesselKernel (fun _ : Fin 1 => 1)
        (fun _ : Fin 1 => ![1, 0, 0])
        ![0, 0, Real.pi, 0] ![0, 0, 0, 0] := by
  have hphase1 : spectralModePhase ![1, 0, 0] ![0, Real.pi, 0, 0]
      = Real.pi := by
    unfold spectralModePhase spatialPart
    rw [Fin.sum_univ_three]
    simp
  have hphase2 : spectralModePhase ![1, 0, 0] ![0, 0, Real.pi, 0]
      = 0 := by
    unfold spectralModePhase spatialPart
    rw [Fin.sum_univ_three]
    simp
  have hphase0 : spectralModePhase ![1, 0, 0] ![0, 0, 0, 0] = 0 := by
    unfold spectralModePhase spatialPart
    rw [Fin.sum_univ_three]
    simp
  have hω : 0 < modeOmega ![1, 0, 0] := modeOmega_pos _
  unfold spectralBesselKernel
  rw [Fin.sum_univ_one, Fin.sum_univ_one, hphase1, hphase2,
    hphase0]
  simp only [Matrix.cons_val_zero, sub_zero, Real.cos_pi, Real.cos_zero]
  have hpos : (0 : ℝ)
      < 1 / (2 * modeOmega ![1, 0, 0]) := by positivity
  intro hcon
  have h1 : (1 : ℝ) / (2 * modeOmega ![1, 0, 0])
      * (-1) * Real.exp (-modeOmega ![1, 0, 0] * |(0 : ℝ) - 0|)
      < 0 := by
    simp
    positivity
  have h2 : (0 : ℝ) ≤ 1 / (2 * modeOmega ![1, 0, 0])
      * 1 * Real.exp (-modeOmega ![1, 0, 0] * |(0 : ℝ) - 0|) := by
    positivity
  linarith [h1, h2]

/-- **Kill.** The spectral seat is bounded near the
diagonal; the radial Bessel profile seat is not. They
are different seats, and the difference is priced. -/
theorem spectralBesselKernel_bounded_near_diagonal {n : ℕ}
    (w : Fin n → ℝ) (k : Fin n → Fin 3 → ℝ) :
    ∃ B : ℝ, ∀ x y : Fin 4 → ℝ,
      spectralBesselKernel w k x y ≤ B :=
  ⟨∑ m, |w m| / (2 * modeOmega (k m)), fun x y =>
    le_trans (le_abs_self _)
      (spectralBesselKernel_abs_le w k x y)⟩

theorem spectralBesselKernel_ne_besselYukawaKernel {n : ℕ}
    (w : Fin n → ℝ) (k : Fin n → Fin 3 → ℝ) :
    spectralBesselKernel w k ≠ besselYukawaKernel := by
  intro h
  obtain ⟨B, hB⟩ := spectralBesselKernel_bounded_near_diagonal w k
  obtain ⟨t, _ht, hgt⟩ :=
    besselYukawaKernel_not_bounded_near_diagonal B
  have := hB (axisPoint t) (axisPoint 0)
  rw [h] at this
  linarith

/-! ## The fourth corner, assembled -/

/-- The corner the trichotomy left open, on one face:
general-position RP, bounded diagonal, exponential
decay — bought with rotation covariance, which the
single-mode witness shows is genuinely paid. -/
theorem general_position_bessel_rp_seat {n : ℕ}
    {w : Fin n → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : Fin n → Fin 3 → ℝ) :
    (∀ {p : ℕ} (x : Fin p → Fin 4 → ℝ),
        (∀ i, 0 < x i 0) → ∀ c : Fin p → ℂ,
        ∃ r : ℝ, 0 ≤ r ∧
          (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
            * ((spectralBesselKernel w k (reflPoint (x i))
                (x j) : ℝ) : ℂ))
          = r)
    ∧ (∃ B : ℝ, ∀ x y : Fin 4 → ℝ,
        spectralBesselKernel w k x y ≤ B)
    ∧ Tendsto (fun T : ℝ =>
        spectralBesselKernel w k (axisPoint T) (axisPoint 0))
        atTop (nhds 0)
    ∧ spectralBesselKernel (fun _ : Fin 1 => 1)
          (fun _ : Fin 1 => ![1, 0, 0])
          ![0, Real.pi, 0, 0] ![0, 0, 0, 0]
        ≠ spectralBesselKernel (fun _ : Fin 1 => 1)
          (fun _ : Fin 1 => ![1, 0, 0])
          ![0, 0, Real.pi, 0] ![0, 0, 0, 0] :=
  ⟨fun x hx c => spectralBesselKernel_reflected_psd hw k x hx c,
    spectralBesselKernel_bounded_near_diagonal w k,
    spectralBesselKernel_tendsto_axisPoint w k,
    spectralBesselKernel_single_mode_not_rotation⟩

end ThetLogos
