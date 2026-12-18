import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# WhaleLaneSumCongrPin — Whale Lane bite W-001: `Finset.sum_congr`,
re-proved in-tree (Door 1)

**NO CLAIM. Dials 1/4, moved 0. Separate lane file: not imported
into the root, not committed, not pushed, no census change.
Zero sorry target. Lane-grade bank only; the strict census moves
only at a parent integration (WHALE-LANE.md house rules).**

## The bite

Zero's order, 2026-12-17 16:29 EST: "dedicate a lane to eating that
whale one bite at a time until it's consumed into ours." The audit in
`WHALE-LANE.md` named bite 1: Mathlib's `Finset.sum_congr` — finite-sum
congruence, pointwise-equal summands on a finset have equal sums — is
the most-referenced external *result* in the tree (3,577 references
across 399 files). This file restates it in our seat as
`whale_sum_congr` and proves it here, by induction on the finset, so
our kernel has checked the argument in our tree. The external original
stays cited as the source (Mathlib, leanprover-community/mathlib4).

## The fence, on its face — what this proof stands on

An honest re-proof names its ground. This proof does **not** call
`Finset.sum_congr`, and it does not assume the result. It stands on
exactly three pieces of still-external ground, each now a queued bite
of its own — this bite consumes the *lemma*, not that ground:

* `Finset.sum_empty` — the empty sum is `0`. Queued as bite **W-004**.
* `Finset.sum_insert` — the sum over `insert a s` (with `a ∉ s`)
  splits as `f a + ∑ x ∈ s, f x`. Queued as bite **W-003**.
* the definition `Finset.sum` itself. Queued as definition bite
  **W-005** (ordering rule 2: definitions are bites too; this lemma's
  re-proof is a full bite for the lemma and a half-eaten one for the
  definition, and the record says so rather than papering over it).

One more piece of ground, named for completeness: the induction
principle `Finset.induction` needs a `DecidableEq ι` instance, which
the proof supplies classically (`Classical.propDecidable`, via the
`classical` tactic) rather than adding it as a hypothesis — so the
statement proved here is exactly Mathlib's statement, with no extra
hypothesis. Classical logic axioms (`propext`, `Classical.choice`,
`Quot.sound`) are the standard ground every Mathlib proof stands on;
the axiom check for this file reports exactly which axioms the
theorems depend on, and `sorryAx` is not among them.

What this file proves: the congruence statement itself, for an
arbitrary `AddCommMonoid` target, by our own induction. What it does
not prove: anything about `Finset.sum` beyond the two API facts above,
and nothing toward any official statement. NO CLAIM.
-/

namespace ThetLogos

open Finset

variable {ι α : Type*} [AddCommMonoid α]

/-- **W-001 core (Door 1, re-proof in-tree).** One finset, two summands
agreeing on it: the sums agree. Proved by induction on the finset; the
only external facts used are `Finset.sum_empty` (W-004) and
`Finset.sum_insert` (W-003), named in the file header. -/
theorem whale_sum_congr_self {s : Finset ι} {f g : ι → α}
    (h : ∀ x ∈ s, f x = g x) :
    s.sum f = s.sum g := by
  classical
  revert h
  induction s using Finset.induction with
  | empty =>
      intro _
      simp only [Finset.sum_empty]
  | insert a s ha ih =>
      intro h
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        h a (Finset.mem_insert_self a s)]
      congr 1
      exact ih (fun x hx => h x (Finset.mem_insert_of_mem hx))

/-- **W-001 (Door 1, re-proof in-tree).** Finite-sum congruence, our
seat, in exactly Mathlib's `Finset.sum_congr` form: if `s₁ = s₂` and
`f` and `g` agree at every point of `s₂`, then the sums agree. The
two-finset form follows from `whale_sum_congr_self` by substitution.
Source of the statement: Mathlib `Finset.sum_congr`, cited external
until this bite is integrated. -/
theorem whale_sum_congr {s₁ s₂ : Finset ι} {f g : ι → α}
    (h₁ : s₁ = s₂) (h₂ : ∀ x ∈ s₂, f x = g x) :
    s₁.sum f = s₂.sum g := by
  subst h₁
  exact whale_sum_congr_self h₂

end ThetLogos
