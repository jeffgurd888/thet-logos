import Mathlib.Tactic
import ThetLogos.ContinuumCycleBrick1

/-!
# ThetLogos.SnapOrderTestBrick — K-SNAP-ORDER, tested (bench program phase 3, brick B)

Working label only — naming is Zero's hand. Test brick for
the Continuum Cycle line's carried-forward silence, fired
under Zero's bench program ("do all of them", 2026-11-28),
phase 3. Lane-grade bank only; the census of record is not
moved by this brick. NO CLAIM; T5 charter; dials 0/4.

## The kill, quoted verbatim from its registration

**K-SNAP-ORDER** (`ThetLogos.ContinuumCyclePin`,
pre-registered on the pin's face): "a snap on a finite seat
whose forced stage order differs from E → M → C, or which
skips a stage — the cycle's order dies."

`ContinuumCycleBrick1` exhibited one concrete `CycleSnap`
on Fin 3 in the pinned order E → M → C and stated on its
face that the exhibit is NOT a proof that the order is
forced; K-SNAP-ORDER stayed armed. This brick is the test
the exhibit declined to run.

## The exact statement tested

On the exhibit's own seat, `cycleSeatFinThree` (charge
`![1, -1, 2]`, exchange swapping 0 and 2 and fixing 1), with
the exhibit's own stage-E configuration `![0, 2, 1]` (a
charge split, `snap_split`):

- does the condensation stage apply DIRECTLY to the split
  configuration — an E → C passage that **skips the motion
  stage**? Yes: `![1, 3, 1]` is exch-invariant and carries
  the split configuration's charge `0`, so it is a
  `cycleCondensed` of `![0, 2, 1]` itself
  (`snap_skip_condenses`).
- is that skipped-stage endpoint reachable through the
  ordered passage? No: every condensation of the motion
  stage's output `![1, 2, 0]` carries its charge `-1`,
  while `![1, 3, 1]` carries `0`
  (`snap_skip_not_via_motion`). The ordered snap's own
  stage C, `![0, 1, 0]`, indeed carries `-1`.

**Verdict: K-SNAP-ORDER FIRES, in the skip form.** The
stage relations of the seat do not force the E → M → C
order: condensation applies to the split configuration
directly and lands somewhere the ordered passage cannot.
Stated at full rank with its boundary: a `CycleSnap`
instance is ordered BY CONSTRUCTION (the structure bundles
its stages in order, so no instance can itself skip); what
dies here is the claim that the seat's dynamics force that
order — the order is the registration's, not the seat's.
A kill firing is a successful outcome.
-/

namespace ThetLogos

/-- **The skip, checked.** `![1, 3, 1]` is a condensation
of the exhibit's stage-E configuration `![0, 2, 1]`
DIRECTLY, on `cycleSeatFinThree`: it is exch-invariant
(positions 0 and 2 agree, position 1 is fixed by the
exchange) and it carries the split configuration's charge
`0 · 1 + 2 · (-1) + 1 · 2 = 0 = 1 · 1 + 3 · (-1) + 1 · 2`.
No motion stage intervenes. -/
theorem snap_skip_condenses :
    cycleCondensed cycleSeatFinThree ![0, 2, 1] ![1, 3, 1] := by
  constructor
  · funext i
    fin_cases i <;> simp [cycleSeatFinThree]
  · norm_num [nedCharge, cycleSeatFinThree, Fin.sum_univ_three]

/-- **The skipped passage lands off the ordered route.**
`![1, 3, 1]` is NOT a condensation of the motion stage's
output `![1, 2, 0]`: condensation preserves charge, the
motion output carries charge `-1`, and `![1, 3, 1]`
carries `0`. So the E → C passage reaches a condensation
that no E → M → C passage on this seat reaches at its C
stage. -/
theorem snap_skip_not_via_motion :
    ¬ cycleCondensed cycleSeatFinThree ![1, 2, 0] ![1, 3, 1] := by
  intro h
  have hch := h.2
  norm_num [nedCharge, cycleSeatFinThree, Fin.sum_univ_three] at hch

/-- **K-SNAP-ORDER FIRES (skip form).** On
`cycleSeatFinThree`, the exhibit's split configuration
`snap_split : cycleChargeSplit _ ![0, 2, 1]` condenses
directly to `![1, 3, 1]`, skipping the motion stage, and
that endpoint is not a condensation of the motion stage's
output. The E → M → C order is not forced by the seat's
stage relations; it is the `CycleSnap` registration's own
structure. The cycle's forced order dies at the finite
level. -/
theorem snap_order_kill :
    cycleChargeSplit cycleSeatFinThree ![0, 2, 1] ∧
    cycleCondensed cycleSeatFinThree ![0, 2, 1] ![1, 3, 1] ∧
    ¬ cycleCondensed cycleSeatFinThree ![1, 2, 0] ![1, 3, 1] :=
  ⟨snap_split, snap_skip_condenses, snap_skip_not_via_motion⟩

end ThetLogos
