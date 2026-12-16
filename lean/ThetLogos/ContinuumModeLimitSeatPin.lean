import ThetLogos.GeneralPositionBesselRPSeatPin
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Ledger 339 — continuum mode limit, spectral seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledger 338 built the finite-mode spectral Bessel seat and
named the continuum mode limit as frontier. This brick
takes that limit at the countable-mode seat, fence on its
face:

* For a countable mode family with nonnegative weights
  whose diagonal weights `wₘ/(2ωₘ)` are summable, the
  finite-mode kernels of ledger 338 converge pointwise
  to a limit kernel, uniformly in the spacetime points:
  the error after `N` modes is bounded by the tail of the
  diagonal weight sum, independent of the points.
* The limit kernel keeps every seat property the finite
  modes had: symmetry, bounded diagonal (its diagonal is
  exactly the diagonal weight sum), exponential time
  decay at unit rate or better, and general-position
  reflection positivity outright — a limit of nonnegative
  reflected forms is nonnegative.
* Kills at full volume: summability is not decoration.
  Without it the diagonal partial sums are unbounded —
  constant weights at the zero mode give diagonal `N/2`,
  no bounded continuum limit exists at that seat. And
  with a positive tail the limit strictly exceeds every
  finite partial kernel on the diagonal: no finite mode
  set is the continuum seat.

FENCE ON ITS FACE: this is a countable-mode limit with
summable weights, not the radial Bessel profile
`K₁(r)/r`; identification of the limit with that profile
(a spatial Fourier integral, not a mode sum) is not
proved here, general-position reflection positivity of
the profile is still not proved, no interacting field,
no mass gap, NOT continuum QFT/Yang–Mills/Clay.
FRONTIER: profile identification / Fourier integral
seat, general-position profile RP, Källén–Lehmann
representation, uniform clustering continuum limit,
mass-gap seat non-degenerate.
-/
open MeasureTheory Filter Topology
namespace ThetLogos

/-! ## Countable modes: term, diagonal weight, limit -/

/-- One countable mode's contribution to the spectral
Bessel kernel. -/
noncomputable def continuumModeTerm (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (m : ℕ) (x y : Fin 4 → ℝ) : ℝ :=
  (w m / (2 * modeOmega (k m)))
    * Real.cos (spectralModePhase (k m) x - spectralModePhase (k m) y)
    * Real.exp (-modeOmega (k m) * |x 0 - y 0|)

/-- Diagonal weight of one mode: its contribution on the
diagonal, and the bound for its contribution anywhere. -/
noncomputable def continuumModeWeight (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (m : ℕ) : ℝ :=
  w m / (2 * modeOmega (k m))

/-- The continuum (countable-mode) spectral kernel: the
mode sum as a `tsum`. -/
noncomputable def continuumModeKernel (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (x y : Fin 4 → ℝ) : ℝ :=
  ∑' m, continuumModeTerm w k m x y

theorem continuumModeWeight_nonneg {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ) (m : ℕ) :
    0 ≤ continuumModeWeight w k m :=
  div_nonneg (hw m) (by positivity [modeOmega_pos (k m)])

theorem continuumModeTerm_abs_le {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ) (m : ℕ)
    (x y : Fin 4 → ℝ) :
    |continuumModeTerm w k m x y|
      ≤ continuumModeWeight w k m := by
  unfold continuumModeTerm continuumModeWeight
  have hω := modeOmega_pos (k m)
  have hcos : |Real.cos (spectralModePhase (k m) x
      - spectralModePhase (k m) y)| ≤ 1 := Real.abs_cos_le_one _
  have hexp : Real.exp (-modeOmega (k m) * |x 0 - y 0|) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h : 0 ≤ modeOmega (k m) * |x 0 - y 0| :=
      mul_nonneg (le_of_lt hω) (abs_nonneg _)
    linarith
  have hexpnn : 0 ≤ Real.exp (-modeOmega (k m) * |x 0 - y 0|) :=
    Real.exp_nonneg _
  calc |(w m / (2 * modeOmega (k m)))
        * Real.cos (spectralModePhase (k m) x - spectralModePhase (k m) y)
        * Real.exp (-modeOmega (k m) * |x 0 - y 0|)|
      = (w m / (2 * modeOmega (k m)))
        * |Real.cos (spectralModePhase (k m) x - spectralModePhase (k m) y)|
        * Real.exp (-modeOmega (k m) * |x 0 - y 0|) := by
        rw [abs_mul, abs_mul,
          abs_of_nonneg (div_nonneg (hw m) (by positivity [modeOmega_pos (k m)])),
          abs_of_nonneg hexpnn]
    _ ≤ (w m / (2 * modeOmega (k m))) * 1 * 1 := by
        apply mul_le_mul _ hexp hexpnn (mul_nonneg (div_nonneg (hw m) (by positivity [modeOmega_pos (k m)])) zero_le_one)
        apply mul_le_mul_of_nonneg_left hcos
        exact div_nonneg (hw m) (by positivity [modeOmega_pos (k m)])
    _ = w m / (2 * modeOmega (k m)) := by ring

theorem continuumModeTerm_abs_le_decay {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ) (m : ℕ)
    (x y : Fin 4 → ℝ) :
    |continuumModeTerm w k m x y|
      ≤ continuumModeWeight w k m * Real.exp (-|x 0 - y 0|) := by
  unfold continuumModeTerm continuumModeWeight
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
      = (w m / (2 * modeOmega (k m)))
        * |Real.cos (spectralModePhase (k m) x - spectralModePhase (k m) y)|
        * Real.exp (-modeOmega (k m) * |x 0 - y 0|) := by
        rw [abs_mul, abs_mul,
          abs_of_nonneg (div_nonneg (hw m) (by positivity [modeOmega_pos (k m)])),
          abs_of_nonneg hexpnn]
    _ ≤ (w m / (2 * modeOmega (k m))) * 1
        * Real.exp (-|x 0 - y 0|) := by
        have hcoef : 0 ≤ w m / (2 * modeOmega (k m)) :=
          div_nonneg (hw m) (by positivity [modeOmega_pos (k m)])
        apply mul_le_mul _ hexple (Real.exp_nonneg _)
          (mul_nonneg hcoef (by norm_num))
        exact mul_le_mul_of_nonneg_left hcos hcoef
    _ = (w m / (2 * modeOmega (k m)))
        * Real.exp (-|x 0 - y 0|) := by ring

theorem summable_continuumModeTerm {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (x y : Fin 4 → ℝ) :
    Summable fun m => continuumModeTerm w k m x y :=
  Summable.of_norm_bounded hsum fun m => by
    rw [Real.norm_eq_abs]
    exact continuumModeTerm_abs_le hw k m x y

theorem continuumModeTerm_symm (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (m : ℕ) (x y : Fin 4 → ℝ) :
    continuumModeTerm w k m x y
      = continuumModeTerm w k m y x := by
  unfold continuumModeTerm
  rw [show spectralModePhase (k m) y - spectralModePhase (k m) x
      = -(spectralModePhase (k m) x - spectralModePhase (k m) y) by ring,
    Real.cos_neg,
    show |y 0 - x 0| = |x 0 - y 0| by rw [abs_sub_comm]]

theorem continuumModeTerm_self (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (m : ℕ) (x : Fin 4 → ℝ) :
    continuumModeTerm w k m x x = continuumModeWeight w k m := by
  unfold continuumModeTerm continuumModeWeight
  simp

/-! ## The limit kernel keeps the seat properties -/

theorem continuumModeKernel_symm (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (x y : Fin 4 → ℝ) :
    continuumModeKernel w k x y
      = continuumModeKernel w k y x := by
  unfold continuumModeKernel
  exact tsum_congr fun m => continuumModeTerm_symm w k m x y

theorem continuumModeKernel_self (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (x : Fin 4 → ℝ) :
    continuumModeKernel w k x x
      = ∑' m, continuumModeWeight w k m := by
  unfold continuumModeKernel
  exact tsum_congr fun m => continuumModeTerm_self w k m x

theorem continuumModeKernel_zero_weights
    (k : ℕ → Fin 3 → ℝ) (x y : Fin 4 → ℝ) :
    continuumModeKernel 0 k x y = 0 := by
  unfold continuumModeKernel continuumModeTerm
  simp

theorem continuumModeKernel_abs_le {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (x y : Fin 4 → ℝ) :
    |continuumModeKernel w k x y|
      ≤ ∑' m, continuumModeWeight w k m := by
  unfold continuumModeKernel
  refine le_trans ?_ (Summable.tsum_le_tsum
    (fun m => continuumModeTerm_abs_le hw k m x y)
    (summable_continuumModeTerm hw k hsum x y |>.abs) hsum)
  rw [← Real.norm_eq_abs]
  exact norm_tsum_le_tsum_norm
    ((summable_continuumModeTerm hw k hsum x y).norm)

theorem continuumModeKernel_abs_le_decay {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (x y : Fin 4 → ℝ) :
    |continuumModeKernel w k x y|
      ≤ (∑' m, continuumModeWeight w k m)
        * Real.exp (-|x 0 - y 0|) := by
  have h1 : |continuumModeKernel w k x y|
      ≤ ∑' m, continuumModeWeight w k m
          * Real.exp (-|x 0 - y 0|) := by
    unfold continuumModeKernel
    refine le_trans ?_ (Summable.tsum_le_tsum
      (fun m => continuumModeTerm_abs_le_decay hw k m x y)
      (summable_continuumModeTerm hw k hsum x y |>.abs)
      (hsum.mul_right _))
    rw [← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm
      ((summable_continuumModeTerm hw k hsum x y).norm)
  rwa [tsum_mul_right] at h1

theorem continuumModeKernel_tendsto_axisPoint {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k)) :
    Tendsto (fun T : ℝ =>
      continuumModeKernel w k (axisPoint T) (axisPoint 0))
      atTop (nhds 0) := by
  have hbound : ∀ T : ℝ,
      |continuumModeKernel w k (axisPoint T) (axisPoint 0)|
        ≤ (∑' m, continuumModeWeight w k m)
          * Real.exp (-|T|) := by
    intro T
    have h := continuumModeKernel_abs_le_decay hw k hsum
      (axisPoint T) (axisPoint 0)
    rwa [axisPoint_zero_apply, axisPoint_zero_apply,
      sub_zero] at h
  have hlim : Tendsto (fun T : ℝ =>
      (∑' m, continuumModeWeight w k m)
        * Real.exp (-|T|)) atTop (nhds 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      tendsto_abs_atTop_atTop
    simpa using h.const_mul (∑' m, continuumModeWeight w k m)
  exact squeeze_zero_norm hbound hlim

/-! ## Finite modes converge to the limit, uniformly -/

/-- The first `N` countable modes are exactly the
finite-mode kernel of ledger 338. -/
theorem partialModeKernel_eq_spectral (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (N : ℕ) (x y : Fin 4 → ℝ) :
    (∑ m ∈ Finset.range N, continuumModeTerm w k m x y)
      = spectralBesselKernel (fun m : Fin N => w m)
          (fun m : Fin N => k m) x y := by
  unfold spectralBesselKernel continuumModeTerm
  rw [Fin.sum_univ_eq_sum_range
    (fun m => (w m / (2 * modeOmega (k m)))
      * Real.cos (spectralModePhase (k m) x
          - spectralModePhase (k m) y)
      * Real.exp (-modeOmega (k m) * |x 0 - y 0|)) N]

theorem tendsto_partialModeKernel {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (x y : Fin 4 → ℝ) :
    Tendsto (fun N : ℕ =>
      spectralBesselKernel (fun m : Fin N => w m)
        (fun m : Fin N => k m) x y)
      atTop (nhds (continuumModeKernel w k x y)) := by
  have h := (summable_continuumModeTerm hw k hsum x y).hasSum
  have hlim := h.tendsto_sum_nat
  unfold continuumModeKernel
  refine hlim.congr fun N => ?_
  rw [partialModeKernel_eq_spectral]

/-- Uniform error bound: after `N` modes the error is at
most the tail diagonal weight, at every pair of points.
The convergence is uniform, not merely pointwise. -/
theorem continuumModeKernel_sub_partial_abs_le {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (N : ℕ) (x y : Fin 4 → ℝ) :
    |continuumModeKernel w k x y
      - spectralBesselKernel (fun m : Fin N => w m)
          (fun m : Fin N => k m) x y|
      ≤ ∑' m, continuumModeWeight w k (m + N) := by
  have hterm := summable_continuumModeTerm hw k hsum x y
  have htail : Summable fun m =>
      continuumModeTerm w k (m + N) x y :=
    (summable_nat_add_iff N).mpr hterm
  have hsplit := hterm.sum_add_tsum_nat_add N
  have hdiff : continuumModeKernel w k x y
      - spectralBesselKernel (fun m : Fin N => w m)
          (fun m : Fin N => k m) x y
      = ∑' m, continuumModeTerm w k (m + N) x y := by
    unfold continuumModeKernel
    rw [← partialModeKernel_eq_spectral, ← hsplit]
    ring
  rw [hdiff]
  refine le_trans ?_ (Summable.tsum_le_tsum
    (fun m => continuumModeTerm_abs_le hw k (m + N) x y)
    htail.abs ((summable_nat_add_iff N).mpr hsum))
  rw [← Real.norm_eq_abs]
  exact norm_tsum_le_tsum_norm htail.norm

theorem tendsto_tail_continuumModeWeight {w : ℕ → ℝ}
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k)) :
    Tendsto (fun N : ℕ =>
      ∑' m, continuumModeWeight w k (m + N))
      atTop (nhds 0) := by
  have h := hsum.hasSum.tendsto_sum_nat
  have htsum : Tendsto (fun N : ℕ =>
      (∑ m ∈ Finset.range N, continuumModeWeight w k m)
        + ∑' m, continuumModeWeight w k (m + N))
      atTop (nhds (∑' m, continuumModeWeight w k m)) := by
    refine tendsto_const_nhds.congr fun N => ?_
    exact (hsum.sum_add_tsum_nat_add N).symm
  have := htsum.sub h
  simpa using this

/-! ## Reflection positivity survives the limit -/

/-- **General-position reflection positivity of the
continuum seat, outright.** A limit of nonnegative
reflected forms is nonnegative. -/
theorem continuumModeKernel_reflected_psd {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    {p : ℕ} (x : Fin p → Fin 4 → ℝ)
    (hx : ∀ i, 0 < x i 0) (c : Fin p → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
        * ((continuumModeKernel w k (reflPoint (x i)) (x j)
            : ℝ) : ℂ))
      = r := by
  set A : ℂ := ∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
    * ((continuumModeKernel w k (reflPoint (x i)) (x j)
        : ℝ) : ℂ) with hA
  have hlim : Tendsto (fun N : ℕ =>
      ∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
        * ((spectralBesselKernel (fun m : Fin N => w m)
            (fun m : Fin N => k m) (reflPoint (x i)) (x j)
            : ℝ) : ℂ))
      atTop (nhds A) := by
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    apply Tendsto.const_mul
    exact (Complex.continuous_ofReal.tendsto _).comp
      (tendsto_partialModeKernel hw k hsum _ _)
  have hform : ∀ N : ℕ, ∃ r : ℝ, 0 ≤ r ∧
      (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
        * ((spectralBesselKernel (fun m : Fin N => w m)
            (fun m : Fin N => k m) (reflPoint (x i)) (x j)
            : ℝ) : ℂ)) = r :=
    fun N => spectralBesselKernel_reflected_psd
      (fun m => hw m) _ x hx c
  have him : A.im = 0 := by
    have h := (Complex.continuous_im.tendsto A).comp hlim
    have hev : ∀ N : ℕ,
        (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
          * ((spectralBesselKernel (fun m : Fin N => w m)
              (fun m : Fin N => k m) (reflPoint (x i)) (x j)
              : ℝ) : ℂ)).im = 0 := by
      intro N
      obtain ⟨r, -, hr⟩ := hform N
      rw [hr]
      simp
    have h0 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds A.im) :=
      h.congr fun N => hev N
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  have hre : 0 ≤ A.re := by
    have h := (Complex.continuous_re.tendsto A).comp hlim
    refine ge_of_tendsto h (Filter.Eventually.of_forall fun N => ?_)
    obtain ⟨r, hr0, hr⟩ := hform N
    show 0 ≤ (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
      * ((spectralBesselKernel (fun m : Fin N => w m)
          (fun m : Fin N => k m) (reflPoint (x i)) (x j)
          : ℝ) : ℂ)).re
    rw [hr]
    simpa using hr0
  refine ⟨A.re, hre, ?_⟩
  have hAeq : A = (A.re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [him]
  exact hAeq

/-! ## Kills: summability is load-bearing -/

/-- **Kill.** Without summable diagonal weights the
diagonal partial sums are unbounded: no bounded
continuum limit at that seat. -/
theorem continuumModeWeight_not_summable_unbounded
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hns : ¬ Summable (continuumModeWeight w k)) (B : ℝ) :
    ∃ N : ℕ, B < ∑ m ∈ Finset.range N,
      continuumModeWeight w k m := by
  by_contra hcon
  push Not at hcon
  exact hns (summable_of_sum_range_le
    (fun m => continuumModeWeight_nonneg hw k m) hcon)

/-- **Kill, explicit.** Constant weights at the zero mode:
diagonal weight `1/2` per mode, partial diagonal `N/2`,
not summable. The naive continuum limit diverges on the
diagonal. -/
theorem continuumModeWeight_const_zero_mode (m : ℕ) :
    continuumModeWeight (fun _ => 1) (fun _ => 0) m = 1 / 2 := by
  unfold continuumModeWeight
  rw [modeOmega_zero_mode]
  norm_num

theorem continuumModeWeight_const_not_summable :
    ¬ Summable (continuumModeWeight (fun _ => 1)
        (fun _ => (0 : Fin 3 → ℝ))) := by
  intro h
  have h0 := h.tendsto_atTop_zero
  have heq : continuumModeWeight (fun _ => 1)
        (fun _ => (0 : Fin 3 → ℝ)) = fun _ => (1 / 2 : ℝ) :=
    funext fun m => continuumModeWeight_const_zero_mode m
  rw [heq] at h0
  have : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (nhds 0) := h0
  have huniq := tendsto_nhds_unique this tendsto_const_nhds
  norm_num at huniq

theorem partial_diagonal_const_zero_mode (N : ℕ) :
    (∑ m ∈ Finset.range N,
      continuumModeWeight (fun _ => 1)
        (fun _ => (0 : Fin 3 → ℝ)) m)
      = N / 2 := by
  rw [Finset.sum_congr rfl
    (fun m _ => continuumModeWeight_const_zero_mode m)]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- **Kill.** With a positive tail weight, the continuum
diagonal strictly exceeds every finite partial diagonal:
no finite mode set is the continuum seat. -/
theorem partial_diagonal_lt_continuum {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (N : ℕ) (hpos : ∃ m, N ≤ m ∧ 0 < continuumModeWeight w k m) :
    (∑ m ∈ Finset.range N, continuumModeWeight w k m)
      < ∑' m, continuumModeWeight w k m := by
  obtain ⟨m, hmN, hmpos⟩ := hpos
  have h1 : (∑ i ∈ Finset.range N, continuumModeWeight w k i)
      ≤ ∑ i ∈ Finset.range m, continuumModeWeight w k i :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr hmN)
      (fun i _ _ => continuumModeWeight_nonneg hw k i)
  have h2 : (∑ i ∈ Finset.range m, continuumModeWeight w k i)
      < ∑ i ∈ Finset.range (m + 1), continuumModeWeight w k i := by
    rw [Finset.sum_range_succ]
    linarith [hmpos]
  have h3 : (∑ i ∈ Finset.range (m + 1),
        continuumModeWeight w k i)
      ≤ ∑' i, continuumModeWeight w k i :=
    hsum.sum_le_tsum _ (fun i _ =>
      continuumModeWeight_nonneg hw k i)
  linarith [h1, h2, h3]

/-! ## The continuum seat, assembled -/

/-- The continuum mode limit on one face: uniform
convergence of the finite seats, general-position RP,
bounded diagonal, exponential decay — and the divergence
kill showing summability cannot be dropped. -/
theorem continuum_mode_limit_seat {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k)) :
    (∀ x y : Fin 4 → ℝ, Tendsto (fun N : ℕ =>
        spectralBesselKernel (fun m : Fin N => w m)
          (fun m : Fin N => k m) x y)
        atTop (nhds (continuumModeKernel w k x y)))
    ∧ (∀ {p : ℕ} (x : Fin p → Fin 4 → ℝ),
        (∀ i, 0 < x i 0) → ∀ c : Fin p → ℂ,
        ∃ r : ℝ, 0 ≤ r ∧
          (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
            * ((continuumModeKernel w k (reflPoint (x i))
                (x j) : ℝ) : ℂ))
          = r)
    ∧ (∀ x y : Fin 4 → ℝ,
        |continuumModeKernel w k x y|
          ≤ ∑' m, continuumModeWeight w k m)
    ∧ Tendsto (fun T : ℝ =>
        continuumModeKernel w k (axisPoint T) (axisPoint 0))
        atTop (nhds 0)
    ∧ ¬ Summable (continuumModeWeight (fun _ => 1)
        (fun _ => (0 : Fin 3 → ℝ))) :=
  ⟨fun x y => tendsto_partialModeKernel hw k hsum x y,
    fun x hx c => continuumModeKernel_reflected_psd hw k hsum x hx c,
    fun x y => continuumModeKernel_abs_le hw k hsum x y,
    continuumModeKernel_tendsto_axisPoint hw k hsum,
    continuumModeWeight_const_not_summable⟩

end ThetLogos

