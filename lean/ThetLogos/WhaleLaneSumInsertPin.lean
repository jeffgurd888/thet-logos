import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# WhaleLaneSumInsertPin — Whale Lane bite W-003: `Finset.sum_insert`,
re-proved in-tree (Door 1)

**NO CLAIM. Dials 1/4, moved 0. Zero sorry. The strict census moves
only at parent integration (WHALE-LANE.md house rules).**

## The bite

Zero's order, 2026-12-17 16:29 EST: "dedicate a lane to eating that
whale one bite at a time until it's consumed into ours." The audit in
`WHALE-LANE.md` counted `Finset.sum_insert` as the second-most-
referenced external *result* in its family (1,236 references), and
bite W-001 (`WhaleLaneSumCongrPin`, ledger 428) named it on its face
as standing ground: W-001's induction proof calls `Finset.sum_insert`
at every insert step. This file restates the lemma in our seat as
`whale_sum_insert` and proves it here, so our kernel has checked the
argument in our tree. The external original stays cited as the source
(Mathlib, leanprover-community/mathlib4).

The statement is exactly Mathlib's `Finset.sum_insert`, including its
`[DecidableEq ι]` instance argument — that instance is part of the
source statement (the `insert` operation on finsets is defined
through it), not an added hypothesis.

## The fence, on its face — what this proof stands on

This proof does **not** call `Finset.sum_insert`, and it does not
assume the result. It goes through the definition of `Finset.sum`,
one layer down, and stands on exactly these pieces of named ground:

* `Finset.sum_eq_multiset_sum` — the definitional unfolding of
  `Finset.sum` into the multiset layer. That unfolding is the ground
  bite **W-005** (the `Finset.sum` definition bite) seats in-tree;
  this bite names it as its ground rather than papering over it.
* `Finset.insert_val_of_notMem` — the characterization of `insert`
  on the underlying multiset when `a ∉ s`: `(insert a s).1 = a ::ₘ s.1`.
  A Data/Finset fact about `insert`, not a fact about `Finset.sum`.
* The multiset layer itself: `Multiset.map_cons` and
  `Multiset.sum_cons`. Multiset is the substrate `Finset.sum` is
  defined over; it is named here as ground, not eaten by this bite.

What this file proves: the insert-splitting statement itself, for an
arbitrary `AddCommMonoid` target, by definitional computation in our
tree. What it does not prove: the definition bite itself (that is
W-005, queued and named above), and nothing toward any official
statement. NO CLAIM.
-/

namespace ThetLogos

open Finset

variable {ι α : Type*} [AddCommMonoid α]

/-- **W-003 (Door 1, re-proof in-tree).** Sum over an insert splits:
if `a ∉ s`, then the sum over `insert a s` is `f a` plus the sum over
`s`. Proved by unfolding `Finset.sum` to the multiset layer
(`Finset.sum_eq_multiset_sum`, the ground W-005 seats), rewriting the
insert on the underlying multiset (`Finset.insert_val_of_notMem`),
and computing with `Multiset.map_cons` / `Multiset.sum_cons`. The
proof does not call `Finset.sum_insert`. Source of the statement:
Mathlib `Finset.sum_insert`, cited external until this bite is
integrated. -/
theorem whale_sum_insert [DecidableEq ι] {s : Finset ι} {f : ι → α} {a : ι}
    (h : a ∉ s) : (insert a s).sum f = f a + s.sum f := by
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum,
    Finset.insert_val_of_notMem h, Multiset.map_cons, Multiset.sum_cons]

end ThetLogos
