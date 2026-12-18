import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import ThetLogos.WhaleLaneRealExpPin

/-!
# WhaleLaneExpAddPin — Whale Lane bite W-006: `Real.exp_add`,
# re-proved Door-1 from our own series (Cauchy product)

**NO CLAIM. Dials 1/4, moved 0. Lane file: not imported into the
root, no census change until a parent integration (WHALE-LANE.md
house rules). Zero sorry.**

## The bite

W-002 (`WhaleLaneRealExpPin`) transferred `whaleExp_add` across the
bridge from Mathlib's `Real.exp_add`, and named that lemma on its
face as still-external ground, queued as bite **W-006**: "a Door-1
re-proof from the series is a Cauchy-product argument."

This file is that re-proof. `whaleExp_add_door1` proves
`whaleExp (x + y) = whaleExp x * whaleExp y` from our own power
series alone: the Cauchy product formula
(`Summable.tsum_mul_tsum_eq_tsum_sum_range`, generic tsum API —
the same class of ground W-009 names, not an `exp` fact), the
binomial theorem, and the factorial identity
`n.choose k * k! * (n - k)! = n!`. No `Real.exp` lemma, no
`NormedSpace.exp` lemma, and the W-002 bridge are used anywhere in
the proof.

Still-external ground this proof stands on, named honestly:
generic infinite-sum API (`Summable.tsum_mul_tsum_eq_tsum_sum_range`,
`summable_mul_of_summable_norm`, `Summable.congr`, `tsum_congr` —
the W-009 family), the summability of our own series
(`whaleExp_summable`, itself standing on
`Real.summable_pow_div_factorial`, queued as W-008), and finite
combinatorics (`add_pow`, `Nat.choose_mul_factorial_mul_factorial`).
-/

namespace ThetLogos

/-- **W-006 ground lemma.** The norm series of our exponential
series is summable for every real `z`: its terms are
`|z| ^ n / n!`, the series of `|z|`. Stands on `whaleExp_summable`
(W-008 ground), not on any `Real.exp` fact. -/
theorem whaleExp_summable_norm (z : ℝ) :
    Summable fun n : ℕ => ‖z ^ n / (Nat.factorial n : ℝ)‖ := by
  refine (whaleExp_summable |z|).congr (fun n => ?_)
  rw [norm_div, norm_pow, Real.norm_eq_abs,
    Real.norm_eq_abs ((Nat.factorial n : ℝ)),
    abs_of_nonneg (a := (Nat.factorial n : ℝ)) (Nat.cast_nonneg _)]

/-- **W-006 (Door 1, Cauchy product).** The `n`-th Cauchy term of
the product of our two series is the `n`-th term of the series at
`x + y`: `∑ k ∈ range (n+1), (x^k / k!) * (y^(n-k) / (n-k)!)
= (x + y)^n / n!`, by the binomial theorem and
`n.choose k * k! * (n-k)! = n!`. -/
theorem whaleExp_cauchy_term (x y : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (x ^ k / (Nat.factorial k : ℝ)) *
          (y ^ (n - k) / (Nat.factorial (n - k) : ℝ)))
      = (x + y) ^ n / (Nat.factorial n : ℝ) := by
  have hk0 : ∀ k : ℕ, (Nat.factorial k : ℝ) ≠ 0 :=
    fun k => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (x ^ k / (Nat.factorial k : ℝ)) *
          (y ^ (n - k) / (Nat.factorial (n - k) : ℝ))
        = ((Nat.choose n k : ℝ) * x ^ k * y ^ (n - k)) /
            (Nat.factorial n : ℝ) := by
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hfact : (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) *
        (Nat.factorial (n - k) : ℝ) = (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
    calc (x ^ k / (Nat.factorial k : ℝ)) *
            (y ^ (n - k) / (Nat.factorial (n - k) : ℝ))
        = (x ^ k * y ^ (n - k)) /
            ((Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ)) := by
          rw [div_mul_div_comm]
      _ = ((Nat.choose n k : ℝ) * x ^ k * y ^ (n - k)) /
            (Nat.factorial n : ℝ) := by
          rw [div_eq_div_iff (mul_ne_zero (hk0 k) (hk0 (n - k)))
            (hk0 n), ← hfact]
          ring
  rw [Finset.sum_congr rfl hterm]
  simp_rw [div_eq_mul_inv]
  rw [add_pow, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- **W-006 (Door 1, re-proof in-tree).** `whaleExp (x + y)
= whaleExp x * whaleExp y` for all real `x, y`, proved from our
own power series by the Cauchy product. This discharges the
transfer ground W-002 named as W-006: the proof never touches
`Real.exp_add`, any `Real.exp` lemma, or the bridge
`whaleExp_eq_exp`. -/
theorem whaleExp_add_door1 (x y : ℝ) :
    whaleExp (x + y) = whaleExp x * whaleExp y := by
  have hfg : Summable fun p : ℕ × ℕ =>
      (x ^ p.1 / (Nat.factorial p.1 : ℝ)) *
        (y ^ p.2 / (Nat.factorial p.2 : ℝ)) :=
    summable_mul_of_summable_norm (whaleExp_summable_norm x)
      (whaleExp_summable_norm y)
  have hC := (whaleExp_summable x).tsum_mul_tsum_eq_tsum_sum_range
    (whaleExp_summable y) hfg
  unfold whaleExp
  rw [hC]
  exact tsum_congr fun n => (whaleExp_cauchy_term x y n).symm

end ThetLogos
