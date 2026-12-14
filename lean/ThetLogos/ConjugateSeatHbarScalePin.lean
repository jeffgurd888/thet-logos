import Mathlib.Tactic
import ThetLogos.FiniteWeylRobertsonPin

/-!
# ConjugateSeatHbarScalePin — conjugate-seat / ħ next-no seat

Ledger 275 census 17,224/905. NO CLAIM, dials 1/4, move 0.
Replaces "no conjugate seat / no ħ" with its exact price at
finite-seat grade. The conjugate seat EXISTS as scaled
self-adjoint generators `a•Z`, `b•X` on the `N = 2` Weyl seat,
with saturated Robertson bound at every scale. The candidate
`ħ := 2|ab|` is then a scale-product DATUM, not a derived
constant: every positive value is realized by some scales on
the same underlying Weyl pair, and the same `ħ` is realized by
different variance pairs. What remains open, on the face: a
dynamical / unit datum fixing the scales (or their product)
from base data — that, and only that, would derive `ħ`.
NOT continuum QFT, NOT Wightman, NOT the Clay mass gap, and
no value of the physical ħ is claimed (K-WEYL-HBAR stands as
a value fence; this brick prices it).
-/
namespace ThetLogos

/-- Scaled clock generator `a • Z` at the `N = 2` Weyl seat.
Scale `a` is retained seat data, not derived. -/
def scaledClock (a : ℝ) (f : ZMod 2 → ℂ) : ZMod 2 → ℂ :=
  (a : ℂ) • weylClock (-1 : ℂ) f

/-- Scaled shift generator `b • X` at the `N = 2` Weyl seat. -/
def scaledShift (b : ℝ) (f : ZMod 2 → ℂ) : ZMod 2 → ℂ :=
  (b : ℂ) • weylShift f

/-- Variance at a state, as in the Robertson pin. -/
noncomputable def weylVariance (A : (ZMod 2 → ℂ) → ZMod 2 → ℂ)
    (ψ : ZMod 2 → ℂ) : ℝ :=
  (weylInner (A ψ) (A ψ)).re - ‖weylInner ψ (A ψ)‖ ^ 2

/-- ħ candidate of a scale pair: twice the scale product.
A definition pricing the datum — no physical value claimed. -/
def hbarOfScales (a b : ℝ) : ℝ := 2 * |a * b|

/-- **Scaled generators are self-adjoint** at every real scale:
the conjugate seat exists as a two-scale family, not one pair. -/
theorem scaled_generators_selfAdjoint (a b : ℝ)
    (f g : ZMod 2 → ℂ) :
    weylInner (scaledClock a f) g = weylInner f (scaledClock a g)
      ∧ weylInner (scaledShift b f) g
        = weylInner f (scaledShift b g) := by
  have hL : ∀ (c : ℝ) (x y : ZMod 2 → ℂ),
      weylInner ((c : ℂ) • x) y = (c : ℂ) * weylInner x y := by
    intro c x y
    simp [weylInner, Finset.mul_sum, mul_assoc]
  have hR : ∀ (c : ℝ) (x y : ZMod 2 → ℂ),
      weylInner x ((c : ℂ) • y) = (c : ℂ) * weylInner x y := by
    intro c x y
    simp only [weylInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨hZ, hX⟩ := weyl_N_two_selfAdjoint f g
  exact ⟨by rw [scaledClock, scaledClock, hL, hR, hZ],
    by rw [scaledShift, scaledShift, hL, hR, hX]⟩

/-- **Expectations vanish at every scale** at the Robertson
state `ψ` (chosen seat data, K-ROB-CHOSEN stands). -/
theorem scaled_expectations_zero (a b : ℝ) :
    weylInner robertsonState (scaledClock a robertsonState) = 0
      ∧ weylInner robertsonState
          (scaledShift b robertsonState) = 0 := by
  have hR : ∀ (c : ℝ) (x y : ZMod 2 → ℂ),
      weylInner x ((c : ℂ) • y) = (c : ℂ) * weylInner x y := by
    intro c x y
    simp only [weylInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨hZ, hX, -⟩ := robertsonState_expectations_variances
  exact ⟨by rw [scaledClock, hR, hZ, mul_zero],
    by rw [scaledShift, hR, hX, mul_zero]⟩

/-- **Variances are the squared scales**: `Var (a•Z) = a²`,
`Var (b•X) = b²` at `ψ`. The seat sees scales, not ħ. -/
theorem scaled_variances (a b : ℝ) :
    weylVariance (scaledClock a) robertsonState = a ^ 2
      ∧ weylVariance (scaledShift b) robertsonState = b ^ 2 := by
  have hL : ∀ (c : ℝ) (x y : ZMod 2 → ℂ),
      weylInner ((c : ℂ) • x) y = (c : ℂ) * weylInner x y := by
    intro c x y
    simp [weylInner, Finset.mul_sum, mul_assoc]
  have hR : ∀ (c : ℝ) (x y : ZMod 2 → ℂ),
      weylInner x ((c : ℂ) • y) = (c : ℂ) * weylInner x y := by
    intro c x y
    simp only [weylInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨-, -, -, hZZ, hXX, -, -⟩ :=
    robertsonState_expectations_variances
  obtain ⟨heZ, heX⟩ := scaled_expectations_zero a b
  constructor
  · unfold weylVariance
    rw [heZ]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero]
    show (weylInner ((a : ℂ) • weylClock (-1 : ℂ) robertsonState)
      ((a : ℂ) • weylClock (-1 : ℂ) robertsonState)).re = a ^ 2
    rw [hL, hR, hZZ]
    simp [pow_two]
  · unfold weylVariance
    rw [heX]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero]
    show (weylInner ((b : ℂ) • weylShift robertsonState)
      ((b : ℂ) • weylShift robertsonState)).re = b ^ 2
    rw [hL, hR, hXX]
    simp [pow_two]

/-- **Commutator expectation scales by the product**:
`⟪ψ, [a•Z, b•X] ψ⟫ = ab · 2i`. Only the product enters. -/
theorem scaled_commutator_expectation (a b : ℝ) :
    weylInner robertsonState
        (fun k => scaledClock a (scaledShift b robertsonState) k
          - scaledShift b (scaledClock a robertsonState) k)
      = ((a * b : ℝ) : ℂ) * (2 * Complex.I) := by
  have hR : ∀ (c : ℝ) (x y : ZMod 2 → ℂ),
      weylInner x ((c : ℂ) • y) = (c : ℂ) * weylInner x y := by
    intro c x y
    simp only [weylInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hcomm : (fun k =>
        scaledClock a (scaledShift b robertsonState) k
          - scaledShift b (scaledClock a robertsonState) k)
      = ((a * b : ℝ) : ℂ) • (fun k =>
          weylClock (-1 : ℂ) (weylShift robertsonState) k
            - weylShift (weylClock (-1 : ℂ) robertsonState) k) := by
    funext k
    simp [scaledClock, scaledShift, weylClock, weylShift,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [hcomm, hR, robertson_saturated_N_two.1]

/-- **Saturated Robertson at every scale**:
`Var (a•Z) · Var (b•X) = (ab)² = (1/4)‖⟪ψ,[a•Z,b•X]ψ⟫‖²`. -/
theorem scaled_robertson_saturated (a b : ℝ) :
    weylVariance (scaledClock a) robertsonState
        * weylVariance (scaledShift b) robertsonState
      = (a * b) ^ 2
    ∧ weylVariance (scaledClock a) robertsonState
        * weylVariance (scaledShift b) robertsonState
      = (1 / 4 : ℝ) * ‖weylInner robertsonState
          (fun k => scaledClock a (scaledShift b robertsonState) k
            - scaledShift b
                (scaledClock a robertsonState) k)‖ ^ 2 := by
  obtain ⟨hvZ, hvX⟩ := scaled_variances a b
  refine ⟨by rw [hvZ, hvX]; ring, ?_⟩
  rw [hvZ, hvX, scaled_commutator_expectation]
  have hnorm : ‖((a * b : ℝ) : ℂ) * (2 * Complex.I)‖ ^ 2
      = 4 * (a * b) ^ 2 := by
    have hn : ‖((a * b : ℝ) : ℂ) * (2 * Complex.I)‖
        = 2 * |a * b| := by
      rw [norm_mul]
      simp
      ring
    rw [hn]
    have hsq : |a * b| ^ 2 = (a * b) ^ 2 := sq_abs _
    nlinarith [hsq]
  rw [hnorm]
  ring

/-- **ħ candidate is the scale product, priced**:
variance product `= (ħ/2)²`, `ħ ≥ 0`, and `ħ > 0` iff both
scales are nonzero. This is the exact seat of ħ here. -/
theorem hbarOfScales_variance_product (a b : ℝ) :
    weylVariance (scaledClock a) robertsonState
        * weylVariance (scaledShift b) robertsonState
      = (hbarOfScales a b / 2) ^ 2
    ∧ 0 ≤ hbarOfScales a b
    ∧ (0 < hbarOfScales a b ↔ a ≠ 0 ∧ b ≠ 0) := by
  refine ⟨?_, by unfold hbarOfScales; positivity, ?_⟩
  · rw [(scaled_robertson_saturated a b).1]
    unfold hbarOfScales
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      sq_abs]
  · unfold hbarOfScales
    constructor
    · intro h
      have hab : a * b ≠ 0 := by
        intro hab
        rw [hab] at h
        simp at h
      exact ⟨left_ne_zero_of_mul hab, right_ne_zero_of_mul hab⟩
    · rintro ⟨ha, hb⟩
      have : 0 < |a * b| :=
        abs_pos.mpr (mul_ne_zero ha hb)
      linarith

/-- **K-HBAR-VALUE-NOT-FORCED** (headline kill): every
positive `h` is realized as `hbarOfScales a b` on the SAME
underlying Weyl pair, with saturated variance product
`(h/2)²`. The finite conjugate seat does not derive a value
of ħ; a scale-fixing datum is genuinely extra. -/
theorem hbar_any_positive_realized (h : ℝ) (hh : 0 < h) :
    ∃ a b : ℝ, hbarOfScales a b = h
      ∧ weylVariance (scaledClock a) robertsonState
          * weylVariance (scaledShift b) robertsonState
        = (h / 2) ^ 2 := by
  refine ⟨h / 2, 1, ?_, ?_⟩
  · unfold hbarOfScales
    rw [mul_one, abs_of_pos (by linarith)]
    ring
  · have h1 := (hbarOfScales_variance_product (h / 2) 1).1
    have h2 : hbarOfScales (h / 2) 1 = h := by
      unfold hbarOfScales
      rw [mul_one, abs_of_pos (by linarith)]
      ring
    rwa [h2] at h1

/-- **Same ħ, different seats; zero scale collapses** (kill):
scales `(1,1)` and `(2,1/2)` give the same ħ candidate with
different clock variances, so ħ does not fix the seat either;
and a zero scale makes variance and commutator vanish —
Robertson vacuous, the failed closure. -/
theorem hbar_same_value_different_seats_and_zero_collapse :
    hbarOfScales 1 1 = hbarOfScales 2 (1 / 2)
    ∧ weylVariance (scaledClock 1) robertsonState
        ≠ weylVariance (scaledClock 2) robertsonState
    ∧ weylVariance (scaledClock 0) robertsonState = 0
    ∧ weylInner robertsonState
        (fun k => scaledClock 0 (scaledShift 1 robertsonState) k
          - scaledShift 1 (scaledClock 0 robertsonState) k)
      = 0 := by
  refine ⟨by norm_num [hbarOfScales], ?_, ?_, ?_⟩
  · rw [(scaled_variances 1 1).1, (scaled_variances 2 1).1]
    norm_num
  · exact (scaled_variances 0 1).1.trans (by norm_num)
  · rw [scaled_commutator_expectation]
    norm_num

/-- **Ceiling card** (definition, no theorem): conjugate seat
exists as scaled self-adjoint generators with saturated
Robertson at every scale; ħ candidate `2|ab|` is a
scale-product datum — every positive value realized, same
value from different seats, zero scale vacuous. Deriving ħ
needs a scale-fixing dynamical/unit datum, still open
(MT-TSTLT-1 / MT-SLACK-1); no physical value claimed.
NO CLAIM; dials 1/4, move 0. -/
def ConjugateSeatHbarScaleCeiling : Prop := True

end ThetLogos
