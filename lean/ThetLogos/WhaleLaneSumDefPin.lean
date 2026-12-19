import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# WhaleLaneSumDefPin — Whale Lane bite W-005: the `Finset.sum`
definition itself, seated in-tree (Door 1 seat + Door 2 bridge)

**NO CLAIM. Dials 1/4, moved 0. Zero sorry. The strict census moves
only at parent integration (WHALE-LANE.md house rules).**

## The bite

Zero's order, 2026-12-17 16:29 EST: "dedicate a lane to eating that
whale one bite at a time until it's consumed into ours." The lane's
ordering rule 2 is "definitions before theorems that use them," and
bite W-001 (`WhaleLaneSumCongrPin`, ledger 428) named this ground on
its face: its re-proof of `Finset.sum_congr` is "a full bite for the
lemma and a half-eaten one for the definition" — the definition
`Finset.sum` itself stayed external underneath it. Bites W-003
(`whale_sum_insert`) and W-004 (`whale_sum_empty`) then proved their
lemmas by unfolding through this same definition. This bite is the
definition's own: it seats the definition in our tree and proves the
bridge and the characterizing facts from our seat.

Following the lane's definition-bite pattern (bite W-002, `Real.exp`):
a definition is consumed by re-founding its seat and re-proving its
characterizing lemmas. Here:

* **The seat (Door 1).** `whaleSum s f` is defined in our tree, from
  the multiset layer up: the sum of the multiset obtained by mapping
  `f` over the finset's underlying multiset. Nothing is assumed; the
  definition is ours, kernel-checked in our tree.
* **The bridge (Door 2).** `whaleSum_eq_sum`: our seat *is* Mathlib's
  `Finset.sum` — proved, via Mathlib's own definitional unfolding
  `Finset.sum_eq_multiset_sum`, not asserted by resemblance.
* **The characterizations (Door 1, from our seat).** `whaleSum_empty`
  and `whaleSum_insert` — exactly the two API facts W-001's proof
  consumed from the external original — re-proved here from `whaleSum`
  itself, by definitional computation on our seat. After this bite,
  every piece of ground W-001 named has an in-tree replacement proved
  from our own definition.

## The fence, on its face — what this seat stands on

The seat is founded on the **multiset layer**: `Multiset.map`,
`Multiset.sum`, and their cons computations (`Multiset.map_cons`,
`Multiset.sum_cons`), plus `Finset.insert_val_of_notMem` for the
insert characterization. That layer is the substrate `Finset.sum`
itself is defined over in Mathlib — one level *below* the definition
being eaten. It is named here as ground, honestly: this bite consumes
`Finset.sum`, the finset-level definition; it does not consume
`Multiset`, and the record does not pretend otherwise. (If the whale
ever eats the multiset layer, that is a deeper bite for another day.)

What this file proves: the seat, the bridge, and the two
characterizing facts. What it does not prove: anything about the
multiset substrate itself, and nothing toward any official statement.
NO CLAIM.
-/

namespace ThetLogos

open Finset

variable {ι α : Type*} [AddCommMonoid α]

/-- **W-005 seat (Door 1).** Our in-tree finite sum: the sum of the
multiset obtained by mapping `f` over `s`'s underlying multiset. This
is the content of Mathlib's `Finset.sum` definition, re-founded here
as our own definition, standing on the multiset layer named in the
file header. -/
def whaleSum (s : Finset ι) (f : ι → α) : α := (s.1.map f).sum

/-- **W-005 bridge (Door 2, proved correspondence).** Our seat is
Mathlib's `Finset.sum` — proved from Mathlib's definitional unfolding
`Finset.sum_eq_multiset_sum`, whose right-hand side is exactly our
seat's definition. -/
theorem whaleSum_eq_sum (s : Finset ι) (f : ι → α) : whaleSum s f = s.sum f :=
  (Finset.sum_eq_multiset_sum s f).symm

/-- **W-005 characterization (Door 1, from our seat).** The empty sum
over our seat is `0`, by definitional computation: the empty finset's
underlying multiset is `0`, its map is `0`, and the multiset sum of
`0` is `0`. The in-tree replacement for the fact W-001 consumed as
`Finset.sum_empty` (re-proved for `Finset.sum` itself as W-004). -/
theorem whaleSum_empty (f : ι → α) : whaleSum (∅ : Finset ι) f = 0 := rfl

/-- **W-005 characterization (Door 1, from our seat).** Sum over an
insert splits, over our seat: if `a ∉ s`, then `whaleSum (insert a s)
f = f a + whaleSum s f`, by definitional computation through
`Finset.insert_val_of_notMem` and the multiset cons facts. The in-tree
replacement for the fact W-001 consumed as `Finset.sum_insert`
(re-proved for `Finset.sum` itself as W-003). The `[DecidableEq ι]`
instance is part of the source statement's form, as in W-003. -/
theorem whaleSum_insert [DecidableEq ι] {s : Finset ι} {a : ι} (h : a ∉ s)
    (f : ι → α) : whaleSum (insert a s) f = f a + whaleSum s f := by
  show ((insert a s).1.map f).sum = f a + (s.1.map f).sum
  rw [Finset.insert_val_of_notMem h, Multiset.map_cons, Multiset.sum_cons]

end ThetLogos
