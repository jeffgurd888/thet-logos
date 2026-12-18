import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import ThetLogos.WhaleLaneRealExpPin
import ThetLogos.WhaleLaneExpBridgePin

/-!
# WhaleLaneTsumPin — Whale Lane bite W-009: the generic tsum API
# ground of W-002's Door-1 proofs, re-proved from the definitions

**NO CLAIM. Dials 1/4, moved 0. Lane file: not imported into the
root, no census change until a parent integration (WHALE-LANE.md
house rules). Zero sorry.**

## The bite

W-002's Door-1 cluster (`whaleExp_zero`,
`one_le_whaleExp_of_nonneg`) bottoms out on two generic
infinite-sum facts, named on W-002's face as still-external
ground, queued as bite **W-009**:

* `tsum_eq_single` — a sum whose only nonzero term is at `i`
  equals that term;
* `Summable.le_tsum` — a summable family's sum is at least any
  single term whose siblings are all nonnegative.

This file re-proves both from the definition of `HasSum`
itself — `HasSum f a` is convergence of the finite partial sums
in the unconditional summation filter, whose underlying filter
is `atTop` on `Finset β` — and re-banks the two W-002 use sites
on the in-tree versions. Neither proof cites its target lemma.

## What this file does, exactly

* `whale_tsum_eq_single` (Door 1): if `f b = 0` for all
  `b ≠ i`, then every finite partial sum over a finset
  containing `i` is already `f i` (`Finset.sum_eq_single`), so
  the partial sums are eventually constant, hence converge to
  `f i`; `HasSum.tsum_eq` reads the tsum off the HasSum.
* `whale_summable_le_tsum` (Door 1): if `f` is summable and
  every term except possibly the `i`-th is nonnegative, then
  every finite partial sum over a finset containing `i` is at
  least `f i` (split off the `i`-th term with
  `Finset.add_sum_erase`; the rest is a sum of nonnegative
  terms), and the inequality passes to the limit
  (`le_of_tendsto_of_tendsto` against the constant sequence).
* The two W-002 use sites, re-banked on in-tree ground only:
  `whaleExp_zero_door1` (via `whale_tsum_eq_single` alone) and
  `one_le_whaleExp_of_nonneg_door1` (via
  `whale_summable_le_tsum` and W-008's
  `whaleExp_summable_door1`). With W-008, the whole Door-1
  nonnegative cluster of W-002 now stands on in-tree ground.

## The fence, on its face — what this proof stands on

Named ground, neither of it a target lemma: the definition of
`HasSum` and its summation filter; `HasSum.tsum_eq` and
`Summable.hasSum` (the definition bridges of the API, not the
target facts); finite-sum API (`Finset.sum_eq_single`,
`Finset.add_sum_erase`, `Finset.sum_nonneg`); generic filter
facts (`eventually_atTop`, `Filter.Tendsto.congr'`,
`tendsto_const_nhds`, `le_of_tendsto_of_tendsto`).

## What this file does NOT do — the partial, at full rank

The W-002 module's own proofs are untouched: `whaleExp_zero`
and `one_le_whaleExp_of_nonneg` still cite the original Mathlib
lemmas in that file, exactly as its header declares; this bite
banks the in-tree replacements alongside them, in the pattern
of W-006 / W-007 / W-008. The cited register is unchanged by
this bite (491,190): no closure decrement is claimed — the
whale closure count is unmeasured. The rest of the generic
`tsum` / `Summable` machinery itself (the unconditional
summation filter, the `tsum` choice principle) stays
cited-external infrastructure, as W-002 recorded. Nothing
toward any official statement. NO CLAIM.
-/

open scoped Nat Topology
open Filter

namespace ThetLogos

/-- **W-009 (Door 1, from the HasSum definition).**
`∑' b, f b = f i` when `f b = 0` for every `b ≠ i` — the
in-tree replacement for `tsum_eq_single`. Every finite
partial sum over a finset containing `i` is already `f i`,
so the partial sums are eventually constant and converge to
`f i`. -/
theorem whale_tsum_eq_single {β α : Type*} [AddCommGroup α] [TopologicalSpace α]
    [T2Space α] (f : β → α) (i : β) (hf : ∀ b ≠ i, f b = 0) :
    ∑' b, f b = f i := by
  have hsum : HasSum f (f i) := by
    show Tendsto (fun s : Finset β => ∑ b ∈ s, f b) atTop (𝓝 (f i))
    have hev : (fun s : Finset β => ∑ b ∈ s, f b) =ᶠ[atTop] (fun _ => f i) :=
      eventually_atTop.2 ⟨{i}, fun s hs => by
        have hi : i ∈ s := hs (Finset.mem_singleton_self i)
        refine Finset.sum_eq_single i (fun b _ hb => hf b hb) ?_
        intro hi'
        exact absurd hi hi'⟩
    exact tendsto_const_nhds.congr' hev.symm
  exact hsum.tsum_eq

/-- **W-009 (Door 1, from the HasSum definition).**
`f i ≤ ∑' j, f j` when `f` is summable and every term except
possibly the `i`-th is nonnegative — the in-tree replacement
for `Summable.le_tsum`. Every finite partial sum over a
finset containing `i` is at least `f i`, and the inequality
passes to the limit. -/
theorem whale_summable_le_tsum {β : Type*} {f : β → ℝ} (hf : Summable f) (i : β)
    (h : ∀ j ≠ i, 0 ≤ f j) : f i ≤ ∑' j, f j := by
  classical
  have hT : Tendsto (fun s : Finset β => ∑ j ∈ s, f j) atTop (𝓝 (∑' j, f j)) :=
    hf.hasSum
  have hge : ∀ᶠ s : Finset β in atTop, f i ≤ ∑ j ∈ s, f j := by
    rw [eventually_atTop]
    refine ⟨{i}, fun s hs => ?_⟩
    have hi : i ∈ s := hs (Finset.mem_singleton_self i)
    rw [← Finset.add_sum_erase s f hi]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun j hj => ?_)
    exact h j (Finset.ne_of_mem_erase hj)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hT hge

/-- **W-009 (Door 1, use site re-banked).** `whaleExp 0 = 1`,
proved from our series using only the in-tree
`whale_tsum_eq_single` — the fully in-tree replacement for
W-002's `whaleExp_zero` proof. -/
theorem whaleExp_zero_door1 : whaleExp 0 = 1 := by
  unfold whaleExp
  rw [whale_tsum_eq_single _ 0]
  · simp
  · intro n hn
    rw [zero_pow hn, zero_div]

/-- **W-009 (Door 1, use site re-banked).** For `0 ≤ x`,
`1 ≤ whaleExp x`, proved from our series using only in-tree
ground: W-008's `whaleExp_summable_door1` and the in-tree
`whale_summable_le_tsum` — the fully in-tree replacement for
W-002's `one_le_whaleExp_of_nonneg` proof. -/
theorem one_le_whaleExp_of_nonneg_door1 {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ whaleExp x := by
  have h := whale_summable_le_tsum (whaleExp_summable_door1 x) 0
    (fun j _ => div_nonneg (pow_nonneg hx j) (Nat.cast_nonneg _))
  simpa [whaleExp] using h

end ThetLogos
