import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# WhaleLaneSumEmptyPin — Whale Lane bite W-004: `Finset.sum_empty`,
re-proved in-tree (Door 1)

**NO CLAIM. Dials 1/4, moved 0. Zero sorry. The strict census moves
only at parent integration (WHALE-LANE.md house rules).**

## The bite

Zero's order, 2026-12-17 16:29 EST: "dedicate a lane to eating that
whale one bite at a time until it's consumed into ours." Bite W-001
(`WhaleLaneSumCongrPin`, ledger 428) named `Finset.sum_empty` on its
face as standing ground: W-001's induction proof closes its empty
case with it. This file restates the lemma in our seat as
`whale_sum_empty` and proves it here, by definitional computation, so
our kernel has checked the argument in our tree. The external
original stays cited as the source (Mathlib,
leanprover-community/mathlib4).

The statement is exactly Mathlib's `Finset.sum_empty`: the sum over
the empty finset is `0`, for an arbitrary `AddCommMonoid` target. No
extra hypotheses.

## The fence, on its face — what this proof stands on

This proof does **not** call `Finset.sum_empty`, and it does not
assume the result. It goes through the definition of `Finset.sum`,
one layer down, and stands on exactly these pieces of named ground:

* `Finset.sum_eq_multiset_sum` — the definitional unfolding of
  `Finset.sum` into the multiset layer. That unfolding is the ground
  bite **W-005** (the `Finset.sum` definition bite) seats in-tree;
  this bite names it as its ground rather than papering over it.
* The multiset layer's computation on the empty multiset:
  `(∅ : Finset ι).1 = 0`, `Multiset.map` of `0` is `0`, and
  `Multiset.sum` of `0` is `0` — all definitional (`rfl`) facts about
  the substrate `Finset.sum` is defined over. That substrate is named
  here as ground, not eaten by this bite.

What this file proves: the empty-sum statement itself, in our tree.
What it does not prove: the definition bite itself (that is W-005,
queued and named above), and nothing toward any official statement.
NO CLAIM.
-/

namespace ThetLogos

open Finset

variable {ι α : Type*} [AddCommMonoid α]

/-- **W-004 (Door 1, re-proof in-tree).** The empty sum is `0`.
Proved by unfolding `Finset.sum` to the multiset layer
(`Finset.sum_eq_multiset_sum`, the ground W-005 seats) and computing
on the empty multiset, whose mapped sum is definitionally `0`. The
proof does not call `Finset.sum_empty`. Source of the statement:
Mathlib `Finset.sum_empty`, cited external until this bite is
integrated. -/
theorem whale_sum_empty {f : ι → α} : (∅ : Finset ι).sum f = 0 := by
  rw [Finset.sum_eq_multiset_sum]
  rfl

end ThetLogos
