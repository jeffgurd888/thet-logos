import Mathlib.Tactic
import ThetLogos.TSTRealizedExam
import ThetLogos.TSTCollapseNoTime

/-!
# ThetLogos.TSTCollapseReask — Q2′ RE-ASKED at the enriched exam seat

**Classification: T5 — foundational research specification.
NO CLAIM.** This module fires the re-ask as its own named
claim, at the ENRICHED exam seat only. Grade: lane-grade bank
only. Dial effect: NONE. Dials 0/4.

## What is claimed — and only this

B3.3 (`ThetLogos.TSTRealizedExam`) discharged the re-ask
CONDITION: at the exam seat, the three enrichments whose
absence forced **K-Q2-NO-DYNAMICS** are present together as
DERIVED structure — the density realization (Bridge 1), the
generator assignment whose spectrum is read off, not assigned
(Bridge 2), and the one-parameter flow (Bridge 3). This module
now asks the Q2′ question again at that seat, and answers it:

**At the enriched exam seat, a collapse time IS derived.**
With `lam` FORCED as the derived spectrum — `sectorSign
examState`, the eigenvalue function of the assigned generator
`gradingOp examState = pauli3` (B2.2) — the width is the
computed value `W = 2`, the collapse time is
`t* = π / W = π / 2`, and the flow at `t*` realizes the
collapse as the extremal flip of the realized A–B coherence
(`1/2 → -1/2`, B3.3). Every value is computed from the seat's
own fields by the corpus's own machinery; nothing is
inserted. **K-Q2-BUILT-IN does not fire.**

## The fences, on the face

* **(a) Enriched seat only.** This claim is about
  `examState` enriched with `RealizationLaws` +
  `GeneratorLaws` + `FlowLaws`. It asserts nothing about any
  bare B0 seat.
* **(b) K-Q2-NO-DYNAMICS stands forever.** `no_derived_collapse_time`
  (B0's bare seats) is not touched, weakened, or re-derived
  here — it is imported only for `examState`. The kill and
  this claim are consistent: they are about different seats.
  The bare transition type still carries no time.
* **(c) SpectralClock untouched.** The corpus's own π/W
  theorem stands on its own seats; this module uses its
  read-off definitions (`spectralWidth`, `masterTick`) and
  proves nothing about them.
* **(d) Tier and dials.** T5 / FRONTIER · NO CLAIM · dials
  0/4. A completed finite theorem is not a continuum
  theorem, and a verified derivation inside TST's finite
  seats is not a physical theory.

## Kills on the face

* **K-Q2-BUILT-IN** — does not fire: `lam` is forced as the
  spectrum of the assigned generator; `W` and `t*` are
  computed, never inserted.
* **K-BRIDGE3-MISMATCH** — stands fired (B3.3), scoped to
  the projection correspondence; the flip correspondence
  this claim rides on is untouched by it and stands proved.
* **K-Q2-NO-DYNAMICS** — stands (fence (b)).
-/

namespace ThetLogos.TSTCollapseTime

open ThetLogos.ThermalStringB0
open ThetLogos.TSTCollapseTime
open ThetLogos.TSTGenerator
open ThetLogos.TSTDensityRealization
open ThetLogos.TSTFlow

section ReaskSeat

-- The exam carrier is `Fin 2` definitionally; instances by
-- definitional unfolding only (the B1.2 / B2 / B3.3 device).
local instance : Fintype examState.carrier :=
  inferInstanceAs (Fintype (Fin 2))

local instance : DecidableEq examState.carrier :=
  inferInstanceAs (DecidableEq (Fin 2))

local instance : Nonempty examState.carrier :=
  inferInstanceAs (Nonempty (Fin 2))

/-- **The derived collapse time at the enriched exam seat**:
the master tick of the FORCED spectrum — `π / W` read off
`sectorSign examState`, the eigenvalue function of the
assigned generator. No time is defined here; the corpus's
own read-off is applied to derived data. -/
noncomputable def derivedCollapseTime : ℝ :=
  ThetLogos.masterTick (sectorSign examState)

/-- **The re-ask claim, pinned.** At the enriched exam seat:
the three derived enrichments hold together; the spectral
width of the forced spectrum is the computed value `2`; the
derived collapse time is `π / W` and equals `π / 2`; and the
flow at that time negates the realized A–B coherence — the
collapse realized as the extremal flip. A claim about the
enriched seat only (fence (a)); it does not contradict, and
does not touch, `no_derived_collapse_time` at B0's bare
seats. -/
def ReaskClaim : Prop :=
  RealizationLaws examState ∧ GeneratorLaws examState ∧
    FlowLaws examState ∧
  ThetLogos.spectralWidth (sectorSign examState) = 2 ∧
  derivedCollapseTime
      = Real.pi / ThetLogos.spectralWidth (sectorSign examState) ∧
  derivedCollapseTime = Real.pi / 2 ∧
  collapseFlow examState derivedCollapseTime
      (densityOp examState) examState.pointA examState.pointB
    = - (densityOp examState) examState.pointA examState.pointB

/-- The width of the forced spectrum is the computed value
`2` (B3.2's `sectorSign_width` at the exam seat). -/
theorem reask_width :
    ThetLogos.spectralWidth (sectorSign examState) = 2 :=
  sectorSign_width examState

/-- **The derived time, in both its forms**: `t* = π / W`
with `W` the derived width, and `t* = π / 2` at the computed
width (B3.3's `exam_tick_value`). -/
theorem reask_time :
    derivedCollapseTime
        = Real.pi / ThetLogos.spectralWidth (sectorSign examState) ∧
      derivedCollapseTime = Real.pi / 2 :=
  ⟨rfl, exam_tick_value⟩

/-- **The flip at the derived time**: the flow at `t*`
negates the realized A–B coherence — the collapse, realized
at the derived time (B3.2's flip law at the exam seat). -/
theorem reask_flip :
    collapseFlow examState derivedCollapseTime
        (densityOp examState) examState.pointA examState.pointB
      = - (densityOp examState) examState.pointA
          examState.pointB :=
  (flow_laws examState).2.1 (densityOp examState)

/-- **THE RE-ASK, ANSWERED AT THE ENRICHED EXAM SEAT.** The
claim pinned above holds: enrichments derived (B1–B3), width
computed, time derived as `π / W = π / 2`, collapse realized
as the extremal flip at that time. Fences (a)–(d) on the
module's face govern its reading: enriched seat only;
K-Q2-NO-DYNAMICS stands forever at B0's seats; SpectralClock
untouched; T5 / FRONTIER, NO CLAIM, dials 0/4. -/
theorem reask_claim : ReaskClaim :=
  ⟨reask_conditions_met.1, reask_conditions_met.2.1,
    reask_conditions_met.2.2, reask_width, reask_time.1,
    reask_time.2, reask_flip⟩

end ReaskSeat

end ThetLogos.TSTCollapseTime
