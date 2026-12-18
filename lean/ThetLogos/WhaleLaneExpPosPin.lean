import ThetLogos.WhaleLaneExpAddPin

/-!
# WhaleLaneExpPosPin — Whale Lane bite W-007: full-range
# positivity family of `Real.exp`, re-proved Door-1

**NO CLAIM. Dials 1/4, moved 0. Lane file: not imported into the
root, no census change until a parent integration (WHALE-LANE.md
house rules). Zero sorry.**

## The bite

W-002 transferred `whaleExp_pos`, `whaleExp_ne_zero` and
`whaleExp_neg` across the bridge from `Real.exp_pos`,
`Real.exp_ne_zero`, `Real.exp_neg`, and named that family on its
face as still-external ground, queued as bite **W-007**: "full-range
positivity from the series needs the negative half, which the
bridge currently supplies."

This file supplies the negative half from the series. The only
ingredients are Door-1 facts: `whaleExp_zero`, the nonnegative-half
cluster (`one_le_whaleExp_of_nonneg`, `whaleExp_pos_of_nonneg`),
and W-006's Door-1 addition law `whaleExp_add_door1`. From
`whaleExp x * whaleExp (-x) = whaleExp 0 = 1` everything follows:
neither factor is zero; the value at a negative input is the
inverse of a value `≥ 1`, hence positive; and the negation law is
the inverse law read off the same product. No `Real.exp` lemma and
no use of the bridge `whaleExp_eq_exp` anywhere.
-/

namespace ThetLogos

/-- **W-007 ground product.** `whaleExp x * whaleExp (-x) = 1`,
from W-006's Door-1 addition law and `whaleExp_zero`. -/
theorem whaleExp_mul_neg (x : ℝ) : whaleExp x * whaleExp (-x) = 1 := by
  rw [← whaleExp_add_door1, add_neg_cancel, whaleExp_zero]

/-- **W-007 ground product, mirrored order.**
`whaleExp (-x) * whaleExp x = 1`, from W-006's Door-1 addition
law and `whaleExp_zero`. -/
theorem whaleExp_neg_mul (x : ℝ) : whaleExp (-x) * whaleExp x = 1 := by
  rw [← whaleExp_add_door1, neg_add_cancel, whaleExp_zero]

/-- **W-007 (Door 1, re-proof in-tree).** `whaleExp (-x)
= (whaleExp x)⁻¹` for every real `x` — the Door-1 replacement for
the bridge transfer of `Real.exp_neg` in W-002. -/
theorem whaleExp_neg_door1 (x : ℝ) : whaleExp (-x) = (whaleExp x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (whaleExp_neg_mul x)

/-- **W-007 (Door 1, re-proof in-tree).** `whaleExp x ≠ 0` for
every real `x` — the Door-1 replacement for the bridge transfer of
`Real.exp_ne_zero` in W-002: a factor of a product equal to `1`
cannot be `0`. -/
theorem whaleExp_ne_zero_door1 (x : ℝ) : whaleExp x ≠ 0 := by
  intro h
  have hprod := whaleExp_mul_neg x
  rw [h, zero_mul] at hprod
  exact zero_ne_one hprod

/-- **W-007 (Door 1, re-proof in-tree).** `0 < whaleExp x` for
every real `x` — the Door-1 replacement for the bridge transfer of
`Real.exp_pos` in W-002. The nonnegative half is W-002's Door-1
`whaleExp_pos_of_nonneg`; for `x < 0`, `whaleExp x` is the inverse
of `whaleExp (-x) ≥ 1`, hence positive. -/
theorem whaleExp_pos_door1 (x : ℝ) : 0 < whaleExp x := by
  by_cases hx : 0 ≤ x
  · exact whaleExp_pos_of_nonneg hx
  · have h1 : (1 : ℝ) ≤ whaleExp (-x) :=
      one_le_whaleExp_of_nonneg (by linarith)
    have h2 : whaleExp x = (whaleExp (-x))⁻¹ := by
      rw [← whaleExp_neg_door1]
      congr 1
      exact (neg_neg x).symm
    rw [h2]
    exact inv_pos.mpr (lt_of_lt_of_le one_pos h1)

end ThetLogos
