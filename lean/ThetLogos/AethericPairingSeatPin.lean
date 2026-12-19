import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import ThetLogos.WhaleLaneSumDefPin

/-!
# AethericPairingSeatPin — Aetheric Energy ⇄ ACMD: the
substrate–dynamics pairing, first brick (ledger 449)

**NO CLAIM. Dials 1/4, moved 0. Zero sorry. The strict census moves
only at parent integration.**

## The pairing, as stated

Zero, verbatim, 2026-12-19 13:04 EST: "Aetheric Energy and ACMD form
a substrate–dynamics pairing: aetheric energy is the conserved field
quantity, and Active Cartesian Modular Dynamics is the modular
Cartesian law that updates, redistributes, and converts it." His
order, same message: "scope this and build it." Scope of record:
`seeing-scope-aetheric-energy-acmd-2026-12-19.md`. Sequencing: the
build was queued behind the full fence at ledger 448 (Zero's order
2026-12-19 12:31 EST, "Run the full fence first"); the fence PASSED,
and this brick builds on that cleared tree.

Two roles, one object:

* **Substrate — Aetheric Energy:** a field `E : ι → ℚ` on a finite
  Cartesian cell type `ι` — the thing that is *there*. Its total is
  taken in the tree's own sum: `aeTotal E = whaleSum univ E`
  (W-005, ledger 448), with the proved bridge `aeTotal_eq_sum` to
  `Finset.sum`.
* **Dynamics — ACMD:** one step is a *flow* `F : ι → ι → ℚ`, the
  amount moved from cell `i` to cell `j` in the step. The update is
  the flow form itself:

  `E' i = E i − ∑ j, F i j + ∑ j, F j i`

  The brick's choices, stated on its face (the chair questions are
  Zero's alone and are NOT decided here): any cell-to-cell flow
  (locality is a later, stronger seat); signed `ℚ` (non-negativity
  is a chair ruling); conversion 1:1 (a rate/loss is a chair
  ruling); discrete steps (a continuous parameter is a chair
  ruling).

## What this brick proves

* **Theorem 1 — Conservation, derived, never assumed**
  (`aeTotal_acmdStep`). `aeTotal (acmdStep E F) = aeTotal E`. There
  is no structure and no hypothesis anywhere in this file that
  carries conservation: `E` and `F` are bare functions, and the
  proof is the double-sum swap — every outflow is someone else's
  inflow. Conservation falls out of the *shape* of the update.
* **Theorem 2 — Conversion conserves the joint total**
  (`aeTotal_convert_joint`, with `aeTotal_convert_fst` /
  `aeTotal_convert_snd`). A conversion flow `c` moved from form 1
  to form 2 at each cell moves each component's total by exactly
  `∑ i, c i` in opposite directions; the joint total is invariant.
  And the split genuinely moves (`aeTotal_convert_fst_ne`): if
  `∑ i, c i ≠ 0`, form 1's total is *not* what it was. Conversion
  is free to move the split, never the sum.
* **Theorem 3 — The orbit is exactly the equal-total class**
  (`ae_exists_flow_of_aeTotal_eq`, assembled as
  `ae_orbit_characterization`). One direction is Theorem 1. The
  other is a construction: given `E'` with the same total as `E`,
  pick any cell `a`; the flow that routes every cell's imbalance
  `-(E' i − E i)` into `a` (and nothing anywhere else) steps `E`
  to `E'` — at `a` itself the inflow is `−∑ (E' − E) = 0` by the
  equal-total hypothesis, so `a` keeps exactly its own imbalance.
  Together: **the ACMD orbit of a field is precisely its
  equal-total class.** Redistribution is characterized, not just
  sampled.

`aethericPairing_verdict` assembles all three directions.

## Pre-registered kills — tested, outcomes on the face

* **K-AE1 — Assumed conservation.** If conservation were a
  hypothesis carried in a structure rather than a theorem derived
  from the update's shape, the seat would be empty bookkeeping.
  TESTED, DOES NOT FIRE: there is no structure in this file and no
  hypothesis of conservation anywhere; `aeTotal_acmdStep` is
  proved from the flow form by the double-sum swap alone.
* **K-AE2 — Renaming.** If the brick's content collapsed to
  "Finset.sum is preserved by a relabeling" — W-lane sum facts
  wearing a new name — it would die under the standing renaming
  rule. TESTED, DOES NOT FIRE: the new content is the *pairing* —
  substrate, flow law, conversion with its exact price, and the
  orbit characterization (Theorem 3's reachability direction is a
  construction no sum fact contains). The one W-lane contact is
  the total's foundation on `whaleSum` (W-005's in-tree seat),
  entering only through its proved bridge `whaleSum_eq_sum` —
  citation, the opposite of re-badging.
* **K-AE3 — Conversion leak.** If conversion could not be seated
  without an extra hypothesis letting the joint total move, the
  conversion verb would not seat and the gap would be named.
  TESTED, DOES NOT FIRE: `aeTotal_convert_joint` is proved with
  no hypothesis beyond the two fields and the conversion flow
  themselves, and `aeTotal_convert_fst_ne` prices the split's
  motion exactly.

## The fence, on its face — what this seat stands on

Finite seat only: a finite cell type, rational field values, one
discrete step. The total stands on W-005's `whaleSum` seat and its
bridge; the sum manipulations stand on Mathlib's big-operator API
(`Finset.sum_add_distrib`, `Finset.sum_sub_distrib`,
`Finset.sum_neg_distrib`, `Finset.sum_comm`, `Finset.sum_ite_eq'`),
named here as ground. Not a claim about a physical aether:
"aetheric" is Zero's name for the formal field quantity inside
this pairing. Not the continuum field, not a PDE, not connected
to any official statement. NO CLAIM.
-/

namespace ThetLogos

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The substrate's total**, in the tree's own sum (W-005's
`whaleSum` seat, ledger 448): the aetheric energy of the whole
field. -/
def aeTotal (E : ι → ℚ) : ℚ := whaleSum Finset.univ E

/-- **One ACMD step.** The modular Cartesian law in its flow form:
from the field `E` and a cell-to-cell flow `F` (the amount moved
from cell `i` to cell `j` in the step), the updated field loses
each cell's outflow and gains each cell's inflow. This is a bare
definition — no conservation hypothesis is carried anywhere in
it; conservation is Theorem 1 below, proved from this shape. -/
def acmdStep (E : ι → ℚ) (F : ι → ι → ℚ) : ι → ℚ :=
  fun i => E i - ∑ j, F i j + ∑ j, F j i

/-- **Conversion between two forms of the quantity.** The pair of
fields after the conversion flow `c` has moved amount `c i` from
form 1 to form 2 at each cell, at the brick's stated 1:1 rate
(the rate question is the chair's, not this brick's). -/
def acmdConvert (E₁ E₂ : ι → ℚ) (c : ι → ℚ) : (ι → ℚ) × (ι → ℚ) :=
  (fun i => E₁ i - c i, fun i => E₂ i + c i)

/-- **Bridge.** The substrate's total in the tree's own sum is
Mathlib's `Finset.sum` over all cells — through W-005's proved
bridge `whaleSum_eq_sum`, not by resemblance. -/
theorem aeTotal_eq_sum (E : ι → ℚ) : aeTotal E = ∑ i, E i :=
  whaleSum_eq_sum Finset.univ E

/-- The step, pointwise: the update at a cell is the cell's value
minus its outflow plus its inflow. Definitional. -/
theorem acmdStep_apply (E : ι → ℚ) (F : ι → ι → ℚ) (i : ι) :
    acmdStep E F i = E i - ∑ j, F i j + ∑ j, F j i := rfl

/-- **Theorem 1 — Conservation, derived from the flow form.**
One ACMD step conserves the substrate's total. The proof is the
double-sum swap: summed over all cells, the total inflow
`∑ i, ∑ j, F j i` is the total outflow `∑ i, ∑ j, F i j` with the
summations exchanged (`Finset.sum_comm`) — every outflow is
someone else's inflow, so the two cancel on the nose. Nothing
about conservation is assumed: `E` and `F` are arbitrary, and
the equality falls out of the update's shape alone (K-AE1). -/
theorem aeTotal_acmdStep (E : ι → ℚ) (F : ι → ι → ℚ) :
    aeTotal (acmdStep E F) = aeTotal E := by
  rw [aeTotal_eq_sum, aeTotal_eq_sum]
  show (∑ i, (E i - ∑ j, F i j + ∑ j, F j i)) = ∑ i, E i
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_comm]
  exact sub_add_cancel _ _

/-- The total of a pointwise sum of fields is the sum of the
totals. -/
theorem aeTotal_add (E₁ E₂ : ι → ℚ) :
    aeTotal (fun i => E₁ i + E₂ i) = aeTotal E₁ + aeTotal E₂ := by
  rw [aeTotal_eq_sum, aeTotal_eq_sum, aeTotal_eq_sum]
  exact Finset.sum_add_distrib

/-- Conversion, pointwise: the converted pair's pointwise sum is
the original pair's pointwise sum — at every cell, what form 1
loses form 2 gains, on the nose. -/
theorem acmdConvert_fst_add_snd (E₁ E₂ : ι → ℚ) (c : ι → ℚ) :
    (fun i => (acmdConvert E₁ E₂ c).1 i + (acmdConvert E₁ E₂ c).2 i)
      = fun i => E₁ i + E₂ i := by
  funext i
  show (E₁ i - c i) + (E₂ i + c i) = E₁ i + E₂ i
  ring

/-- Conversion moves form 1's total by exactly the converted
amount, downward. -/
theorem aeTotal_convert_fst (E₁ E₂ : ι → ℚ) (c : ι → ℚ) :
    aeTotal (acmdConvert E₁ E₂ c).1 = aeTotal E₁ - ∑ i, c i := by
  rw [aeTotal_eq_sum, aeTotal_eq_sum]
  show (∑ i, (E₁ i - c i)) = (∑ i, E₁ i) - ∑ i, c i
  rw [Finset.sum_sub_distrib]

/-- Conversion moves form 2's total by exactly the converted
amount, upward. -/
theorem aeTotal_convert_snd (E₁ E₂ : ι → ℚ) (c : ι → ℚ) :
    aeTotal (acmdConvert E₁ E₂ c).2 = aeTotal E₂ + ∑ i, c i := by
  rw [aeTotal_eq_sum, aeTotal_eq_sum]
  show (∑ i, (E₂ i + c i)) = (∑ i, E₂ i) + ∑ i, c i
  exact Finset.sum_add_distrib

/-- **Theorem 2 — Conversion conserves the joint total.** The
two component motions are equal and opposite (`aeTotal_convert_fst`,
`aeTotal_convert_snd`), so the joint total is invariant — with no
hypothesis beyond the fields and the flow themselves (K-AE3). -/
theorem aeTotal_convert_joint (E₁ E₂ : ι → ℚ) (c : ι → ℚ) :
    aeTotal (acmdConvert E₁ E₂ c).1 + aeTotal (acmdConvert E₁ E₂ c).2
      = aeTotal E₁ + aeTotal E₂ := by
  rw [aeTotal_convert_fst, aeTotal_convert_snd]
  abel

/-- The split genuinely moves: if the converted amount is
nonzero in total, form 1's total after conversion is *not* what
it was. Conversion is not a no-op wearing a name (part of the
K-AE3 price, and of K-AE2: the verb does something, exactly
priced). -/
theorem aeTotal_convert_fst_ne (E₁ E₂ : ι → ℚ) (c : ι → ℚ)
    (hc : (∑ i, c i) ≠ 0) :
    aeTotal (acmdConvert E₁ E₂ c).1 ≠ aeTotal E₁ := by
  rw [aeTotal_convert_fst]
  intro hEq
  apply hc
  linarith

/-- **Theorem 3 — Reachability: the equal-total class is
reachable.** If `E'` has the same total as `E`, some ACMD flow
steps `E` to `E'`. The construction routes through any chosen
cell `a`: the flow `F i j = if j = a then -(E' i - E i) else 0`
sends every cell's imbalance into `a` and nothing anywhere else.
At a cell `i ≠ a` the inflow is `0` and the outflow is the
imbalance, so the cell lands on `E' i`. At `a` itself the outflow
is its own imbalance and the inflow is `-∑ j, (E' j - E j)`,
which is `0` by the equal-total hypothesis — so `a` also lands
on `E' a`. (On an empty cell type any two fields are equal and
any flow, e.g. `0`, vacuously steps one to the other.) -/
theorem ae_exists_flow_of_aeTotal_eq (E E' : ι → ℚ)
    (h : aeTotal E' = aeTotal E) :
    ∃ F, acmdStep E F = E' := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, funext fun i => (hι.false i).elim⟩
  · obtain ⟨a⟩ := hι
    have hsum : (∑ i, E' i) = ∑ i, E i := by
      rw [← aeTotal_eq_sum, ← aeTotal_eq_sum]; exact h
    have hin_a : (∑ j, -(E' j - E j)) = 0 := by
      rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, hsum, sub_self, neg_zero]
    refine ⟨fun i j => if j = a then -(E' i - E i) else 0, ?_⟩
    funext i
    show E i - (∑ j, (if j = a then -(E' i - E i) else 0))
        + (∑ j, (if i = a then -(E' j - E j) else 0)) = E' i
    have hout : (∑ j, (if j = a then -(E' i - E i) else 0)) = -(E' i - E i) := by
      simp
    rw [hout]
    by_cases hi : i = a
    · subst hi
      have hin2 : (∑ j, (if i = i then -(E' j - E j) else 0)) = 0 := by
        simpa using hin_a
      rw [hin2]
      ring
    · have hin : (∑ j, (if i = a then -(E' j - E j) else 0)) = 0 := by
        simp [hi]
      rw [hin]
      ring

/-- **The orbit characterization.** A field `E'` is reachable
from `E` by one ACMD step if and only if it has the same total.
Together with Theorem 1 this pins the dynamics exactly: **the
ACMD orbit of a field is precisely its equal-total class.** -/
theorem ae_orbit_characterization (E E' : ι → ℚ) :
    (∃ F, acmdStep E F = E') ↔ aeTotal E' = aeTotal E := by
  constructor
  · rintro ⟨F, rfl⟩
    exact aeTotal_acmdStep E F
  · exact ae_exists_flow_of_aeTotal_eq E E'

/-- **The pairing, assembled.** Conservation of the substrate
under one step of the law; conversion conserving the joint total
while it moves the split; and the orbit of a field characterized
as exactly its equal-total class. The three verbs of the pairing
— updates, redistributes, converts — each seated with its exact
price, and nothing more claimed. -/
theorem aethericPairing_verdict (E E' E₁ E₂ : ι → ℚ) (F : ι → ι → ℚ)
    (c : ι → ℚ) :
    aeTotal (acmdStep E F) = aeTotal E
      ∧ aeTotal (acmdConvert E₁ E₂ c).1 + aeTotal (acmdConvert E₁ E₂ c).2
          = aeTotal E₁ + aeTotal E₂
      ∧ ((∃ F, acmdStep E F = E') ↔ aeTotal E' = aeTotal E) :=
  ⟨aeTotal_acmdStep E F, aeTotal_convert_joint E₁ E₂ c,
    ae_orbit_characterization E E'⟩

end ThetLogos
