import ThetLogos.GaussianConverseMarginalSeatPin

/-!
# Interacting Gaussian perturbation seat pin
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A finite non-Gaussian perturbation witness at the
one-mode marginal seat, reusing the Gaussian marginal
and its exact moments from
`GaussianConverseMarginalSeatPin` (no duplication):
the convex perturbation

  `μ_{v,p} = p • gaussianMarginal v + (1-p) • δ₀`,
  `0 ≤ p ≤ 1`,

interpolating between the centred Gaussian (`p = 1`)
and the Dirac mass at zero (`p = 0`).  This is a
finite, fully explicit probability measure, and the
point of the brick is exactly where Gaussian (Wick)
factorization breaks under the perturbation:

* **Exact moments.** Every power is integrable and,
  for `n ≥ 1`, the `n`-th moment is `p` times the
  Gaussian moment: `m₂ = p v`, `m₄ = 3 p v²`,
  `m₆ = 15 p v³`, odd moments vanish.  Total mass
  is `1`.
* **Connected four-point is nonzero.** For
  `0 < p < 1` and `v > 0`,
  `m₄ - 3 m₂² = 3 p (1-p) v² > 0`, so the Wick
  identity `m₄ = 3 m₂²` fails; likewise
  `m₆ - 15 m₂³ = 15 p (1-p²) v³ > 0`, so the
  six-point Wick identity fails too.  The rescaled
  identity `p m₄ = 3 m₂²` records the exact size
  of the break, and `m₄ - 3 m₂² ≤ 3 (1-p) v²`
  prices the return to Gaussian as `p → 1`.
* **Kills.** `μ_{v,p}` is not any centred Gaussian
  marginal and not any Dirac mass.  Moreover its
  moments do not fit the truncated quartic-cumulant
  family `quarticSelfMoment b c` for any `(b, c)`
  when additionally `p ≠ 1/2`: matching at orders
  `2, 4` forces `(b, c)`, and order `6` then misses
  by `15 p (1-p) (1-2p) v³ ≠ 0`.  Honest hole,
  named: at `p = 1/2` the moments do match the
  truncated family through order `6`; no claim is
  made there.
* **Endpoints recover.** `p = 1` is exactly the
  Gaussian marginal, `p = 0` is exactly `δ₀`.

FENCE ON ITS FACE: one-mode marginal seat only, and
the perturbation is a convex mixture, NOT an
interacting density `exp(-λ ∫ φ⁴)` against a
Gaussian field measure, NOT Hamiltonian dynamics,
no measure on field configurations, no OS bundle,
NOT continuum QFT / Yang--Mills / Clay.
FRONTIER: genuine interacting (quartic-density)
perturbation of a multi-mode Gaussian, its
cumulant expansion, and any continuum limit.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal

namespace ThetLogos

/-- Finite convex perturbation of the centred Gaussian
marginal of variance `v` toward the Dirac mass at
zero, with Gaussian weight `p`. -/
noncomputable def gaussianPerturbation (v : ℝ≥0) (p : ℝ) :
    Measure ℝ :=
  ENNReal.ofReal p • gaussianMarginal v
    + ENNReal.ofReal (1 - p) • Measure.dirac 0

/-- Every power is integrable under the perturbation. -/
theorem integrable_pow_gaussianPerturbation (v : ℝ≥0)
    (p : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n)
      (gaussianPerturbation v p) := by
  unfold gaussianPerturbation
  exact Integrable.add_measure
    ((integrable_pow_gaussianMarginal v n).smul_measure
      ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure
      ENNReal.ofReal_ne_top)

/-- Total mass one for a genuine convex weight. -/
theorem gaussianPerturbation_measure_univ (v : ℝ≥0)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    gaussianPerturbation v p Set.univ = 1 := by
  unfold gaussianPerturbation
  simp [Measure.add_apply, Measure.smul_apply,
    ← ENNReal.ofReal_add hp0 (by linarith : (0 : ℝ) ≤ 1 - p)]

/-- General moment: for `n ≥ 1` the perturbed moment is
`p` times the Gaussian moment (the Dirac part
contributes `0`). -/
theorem gaussianPerturbation_moment (v : ℝ≥0)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 0 < n) :
    (∫ x : ℝ, x ^ n ∂(gaussianPerturbation v p))
      = p * ∫ x : ℝ, x ^ n ∂(gaussianMarginal v) := by
  unfold gaussianPerturbation
  rw [integral_add_measure
      ((integrable_pow_gaussianMarginal v n).smul_measure
        ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure
        ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    integral_dirac, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 - p)]
  simp [smul_eq_mul, zero_pow hn.ne']

/-- Zeroth moment: mass one. -/
theorem gaussianPerturbation_moment_zero (v : ℝ≥0)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∫ x : ℝ, x ^ 0 ∂(gaussianPerturbation v p)) = 1 := by
  simp only [pow_zero]
  rw [integral_const, Measure.real,
    gaussianPerturbation_measure_univ v hp0 hp1]
  simp

/-- First moment vanishes: still centred. -/
theorem gaussianPerturbation_moment_one (v : ℝ≥0)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∫ x : ℝ, x ^ 1 ∂(gaussianPerturbation v p)) = 0 := by
  rw [gaussianPerturbation_moment v hp0 hp1 (by norm_num),
    gaussianMoment_one, mul_zero]

/-- Second moment: `p v`. -/
theorem gaussianPerturbation_moment_two (v : ℝ≥0)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∫ x : ℝ, x ^ 2 ∂(gaussianPerturbation v p))
      = p * (v : ℝ) := by
  rw [gaussianPerturbation_moment v hp0 hp1 (by norm_num),
    gaussianMoment_two]

/-- Third moment vanishes. -/
theorem gaussianPerturbation_moment_three (v : ℝ≥0)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∫ x : ℝ, x ^ 3 ∂(gaussianPerturbation v p)) = 0 := by
  rw [gaussianPerturbation_moment v hp0 hp1 (by norm_num),
    gaussianMoment_three, mul_zero]

/-- Every odd moment vanishes. -/
theorem gaussianPerturbation_moment_odd (v : ℝ≥0)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : Odd n) :
    (∫ x : ℝ, x ^ n ∂(gaussianPerturbation v p)) = 0 := by
  obtain ⟨k, rfl⟩ := hn
  rw [gaussianPerturbation_moment v hp0 hp1 (by omega),
    gaussianMoment_odd v ⟨k, rfl⟩, mul_zero]

/-- Fourth moment: `3 p v²` — note the single power of
`p`, against `m₂² = p² v²`; that mismatch is the
Wick break. -/
theorem gaussianPerturbation_moment_four (v : ℝ≥0)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∫ x : ℝ, x ^ 4 ∂(gaussianPerturbation v p))
      = 3 * p * (v : ℝ) ^ 2 := by
  rw [gaussianPerturbation_moment v hp0 hp1 (by norm_num),
    gaussianMoment_four]
  ring

/-- Sixth moment: `15 p v³`. -/
theorem gaussianPerturbation_moment_six (v : ℝ≥0)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∫ x : ℝ, x ^ 6 ∂(gaussianPerturbation v p))
      = 15 * p * (v : ℝ) ^ 3 := by
  rw [gaussianPerturbation_moment v hp0 hp1 (by norm_num),
    gaussianMoment_six]
  ring

/-- **Connected four-point, exact:** `m₄ - 3 m₂² =
3 p (1-p) v²`. -/
theorem gaussianPerturbation_connected_four (v : ℝ≥0)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∫ x : ℝ, x ^ 4 ∂(gaussianPerturbation v p))
        - 3 * (∫ x : ℝ, x ^ 2
            ∂(gaussianPerturbation v p)) ^ 2
      = 3 * p * (1 - p) * (v : ℝ) ^ 2 := by
  rw [gaussianPerturbation_moment_four v hp0 hp1,
    gaussianPerturbation_moment_two v hp0 hp1]
  ring

/-- **Connected four-point is strictly positive** in the
interior of the perturbation: Gaussian factorization
genuinely breaks. -/
theorem gaussianPerturbation_connected_four_pos
    {v : ℝ≥0} (hv : 0 < v)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < (∫ x : ℝ, x ^ 4 ∂(gaussianPerturbation v p))
        - 3 * (∫ x : ℝ, x ^ 2
            ∂(gaussianPerturbation v p)) ^ 2 := by
  rw [gaussianPerturbation_connected_four v hp0.le hp1.le]
  have hv' : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  positivity

/-- **Wick kill at order four:** `m₄ ≠ 3 m₂²`. -/
theorem gaussianPerturbation_wick_four_ne
    {v : ℝ≥0} (hv : 0 < v)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∫ x : ℝ, x ^ 4 ∂(gaussianPerturbation v p))
      ≠ 3 * (∫ x : ℝ, x ^ 2
          ∂(gaussianPerturbation v p)) ^ 2 := by
  have h := gaussianPerturbation_connected_four_pos hv hp0 hp1
  intro heq
  rw [heq, sub_self] at h
  exact lt_irrefl 0 h

/-- **Connected six-point, exact:** `m₆ - 15 m₂³ =
15 p (1-p²) v³`. -/
theorem gaussianPerturbation_connected_six (v : ℝ≥0)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∫ x : ℝ, x ^ 6 ∂(gaussianPerturbation v p))
        - 15 * (∫ x : ℝ, x ^ 2
            ∂(gaussianPerturbation v p)) ^ 3
      = 15 * p * (1 - p ^ 2) * (v : ℝ) ^ 3 := by
  rw [gaussianPerturbation_moment_six v hp0 hp1,
    gaussianPerturbation_moment_two v hp0 hp1]
  ring

/-- **Wick kill at order six:** `m₆ ≠ 15 m₂³` in the
interior. -/
theorem gaussianPerturbation_wick_six_ne
    {v : ℝ≥0} (hv : 0 < v)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∫ x : ℝ, x ^ 6 ∂(gaussianPerturbation v p))
      ≠ 15 * (∫ x : ℝ, x ^ 2
          ∂(gaussianPerturbation v p)) ^ 3 := by
  intro heq
  have h := gaussianPerturbation_connected_six v hp0.le hp1.le
  rw [heq, sub_self] at h
  have hv' : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hpos : 0 < 15 * p * (1 - p ^ 2) * (v : ℝ) ^ 3 := by
    apply mul_pos (mul_pos (mul_pos (by norm_num) hp0) _) _
    · nlinarith
    · positivity
  rw [← h] at hpos
  exact lt_irrefl 0 hpos

/-- **Rescaled factorization:** `p m₄ = 3 m₂²` exactly,
so the Wick break is priced entirely by the factor
`p`. -/
theorem gaussianPerturbation_rescaled_wick (v : ℝ≥0)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * (∫ x : ℝ, x ^ 4 ∂(gaussianPerturbation v p))
      = 3 * (∫ x : ℝ, x ^ 2
          ∂(gaussianPerturbation v p)) ^ 2 := by
  rw [gaussianPerturbation_moment_four v hp0 hp1,
    gaussianPerturbation_moment_two v hp0 hp1]
  ring

/-- **Small-perturbation price:** the connected
four-point is at most `3 (1-p) v²`, vanishing as the
Gaussian weight `p → 1`. -/
theorem gaussianPerturbation_connected_four_le (v : ℝ≥0)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∫ x : ℝ, x ^ 4 ∂(gaussianPerturbation v p))
        - 3 * (∫ x : ℝ, x ^ 2
            ∂(gaussianPerturbation v p)) ^ 2
      ≤ 3 * (1 - p) * (v : ℝ) ^ 2 := by
  rw [gaussianPerturbation_connected_four v hp0 hp1]
  have h : (0 : ℝ) ≤ 3 * (1 - p) * (v : ℝ) ^ 2 := by
    positivity
  nlinarith [mul_le_mul_of_nonneg_right hp1 h]

/-- **Gaussian kill:** in the interior the perturbation
is not the centred Gaussian marginal of any variance. -/
theorem gaussianPerturbation_ne_gaussianMarginal
    {v : ℝ≥0} (hv : 0 < v)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (w : ℝ≥0) :
    gaussianPerturbation v p ≠ gaussianMarginal w := by
  intro h
  have h2 := congrArg
    (fun μ : Measure ℝ => ∫ x : ℝ, x ^ 2 ∂μ) h
  have h4 := congrArg
    (fun μ : Measure ℝ => ∫ x : ℝ, x ^ 4 ∂μ) h
  rw [gaussianPerturbation_moment_two v hp0.le hp1.le,
    gaussianMoment_two] at h2
  rw [gaussianPerturbation_moment_four v hp0.le hp1.le,
    gaussianMoment_four] at h4
  have hv' : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hz : p * (1 - p) * (v : ℝ) ^ 2 = 0 := by
    linear_combination h4 / 3 - ((w : ℝ) + p * (v : ℝ)) * h2
  have hpos : 0 < p * (1 - p) * (v : ℝ) ^ 2 := by
    positivity
  rw [hz] at hpos
  exact lt_irrefl 0 hpos

/-- **Dirac kill:** in the interior the perturbation is
not a Dirac mass anywhere (centred, but `m₂ > 0`). -/
theorem gaussianPerturbation_ne_dirac
    {v : ℝ≥0} (hv : 0 < v)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a : ℝ) :
    gaussianPerturbation v p ≠ Measure.dirac a := by
  intro h
  have h1 := congrArg
    (fun μ : Measure ℝ => ∫ x : ℝ, x ^ 1 ∂μ) h
  have h2 := congrArg
    (fun μ : Measure ℝ => ∫ x : ℝ, x ^ 2 ∂μ) h
  rw [gaussianPerturbation_moment_one v hp0.le hp1.le,
    integral_dirac] at h1
  rw [gaussianPerturbation_moment_two v hp0.le hp1.le,
    integral_dirac] at h2
  simp only [pow_one] at h1
  have hv' : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  rw [← h1] at h2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h2
  exact (mul_pos hp0 hv').ne' h2

/-- **Truncated-quartic kill:** for `p ≠ 1/2` in the
interior, no `(b, c)` makes all perturbed moments
equal the truncated quartic-cumulant self moments
`quarticSelfMoment b c`.  (At `p = 1/2` orders
`2, 4, 6` do match; named hole, no claim.) -/
theorem gaussianPerturbation_not_quarticSelfMoment
    {v : ℝ≥0} (hv : 0 < v)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp2 : p ≠ 1 / 2) :
    ¬ ∃ b c : ℝ, ∀ n : ℕ,
      (∫ x : ℝ, x ^ n ∂(gaussianPerturbation v p))
        = quarticSelfMoment b c n := by
  rintro ⟨b, c, h⟩
  have h2 := h 2
  have h4 := h 4
  have h6 := h 6
  rw [gaussianPerturbation_moment_two v hp0.le hp1.le,
    quarticSelfMoment_two] at h2
  rw [gaussianPerturbation_moment_four v hp0.le hp1.le,
    quarticSelfMoment_four] at h4
  rw [gaussianPerturbation_moment_six v hp0.le hp1.le,
    quarticSelfMoment_six] at h6
  have hv' : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  rw [← h2] at h4 h6
  have hc : c = 3 * p * (v : ℝ) ^ 2 - 3 * (p * (v : ℝ)) ^ 2 := by
    linarith [h4]
  rw [hc] at h6
  have hz : 15 * p * (1 - p) * (1 - 2 * p) * (v : ℝ) ^ 3
      = 0 := by
    linear_combination h6
  have hne : 15 * p * (1 - p) * (1 - 2 * p) * (v : ℝ) ^ 3
      ≠ 0 := by
    apply mul_ne_zero _ (pow_ne_zero 3 hv'.ne')
    apply mul_ne_zero _ _
    · apply mul_ne_zero _ _
      · exact mul_ne_zero (by norm_num) hp0.ne'
      · exact sub_ne_zero.mpr (ne_of_gt hp1)
    · intro hcon
      apply hp2
      linarith [sub_eq_zero.mp hcon]
  exact hne hz

/-- Endpoint `p = 1`: exactly the Gaussian marginal. -/
theorem gaussianPerturbation_one (v : ℝ≥0) :
    gaussianPerturbation v 1 = gaussianMarginal v := by
  unfold gaussianPerturbation
  simp

/-- Endpoint `p = 0`: exactly the Dirac mass at zero. -/
theorem gaussianPerturbation_zero (v : ℝ≥0) :
    gaussianPerturbation v 0 = Measure.dirac 0 := by
  unfold gaussianPerturbation
  simp

/-- **Seat bundle:** mass one, exact second/fourth
moments, strictly positive connected four-point,
Wick failure at orders four and six, and the
Gaussian kill — the finite non-Gaussian perturbation
witness in one statement.  NO CLAIM, dials 1/4. -/
theorem interacting_gaussian_perturbation_seat
    {v : ℝ≥0} (hv : 0 < v)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    gaussianPerturbation v p Set.univ = 1
      ∧ (∫ x : ℝ, x ^ 2 ∂(gaussianPerturbation v p))
          = p * (v : ℝ)
      ∧ (∫ x : ℝ, x ^ 4 ∂(gaussianPerturbation v p))
          = 3 * p * (v : ℝ) ^ 2
      ∧ 0 < (∫ x : ℝ, x ^ 4 ∂(gaussianPerturbation v p))
          - 3 * (∫ x : ℝ, x ^ 2
              ∂(gaussianPerturbation v p)) ^ 2
      ∧ (∫ x : ℝ, x ^ 4 ∂(gaussianPerturbation v p))
          ≠ 3 * (∫ x : ℝ, x ^ 2
              ∂(gaussianPerturbation v p)) ^ 2
      ∧ (∫ x : ℝ, x ^ 6 ∂(gaussianPerturbation v p))
          ≠ 15 * (∫ x : ℝ, x ^ 2
              ∂(gaussianPerturbation v p)) ^ 3
      ∧ ∀ w : ℝ≥0,
          gaussianPerturbation v p ≠ gaussianMarginal w :=
  ⟨gaussianPerturbation_measure_univ v hp0.le hp1.le,
    gaussianPerturbation_moment_two v hp0.le hp1.le,
    gaussianPerturbation_moment_four v hp0.le hp1.le,
    gaussianPerturbation_connected_four_pos hv hp0 hp1,
    gaussianPerturbation_wick_four_ne hv hp0 hp1,
    gaussianPerturbation_wick_six_ne hv hp0 hp1,
    fun w =>
      gaussianPerturbation_ne_gaussianMarginal hv hp0 hp1 w⟩

end ThetLogos
