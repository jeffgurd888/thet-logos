import Mathlib.Tactic
import ThetLogos.TSTFlowTransport
import ThetLogos.TSTDensityRealizationProofs
import ThetLogos.TSTGeneratorExam

/-!
# ThetLogos.TSTRealizedExam — Bridge 3, Brick B3.3: the exam seat end to end, and the re-ask capstone

**Classification: T5 — foundational research specification.
NO CLAIM.** This module closes the three-bridges line at the
exam seat (`examState`, Fin 2) and delivers its verdicts.
Grade: lane-grade bank only. Dial effect: NONE. Dials 0/4.

## The exam seat, end to end

* `exam_flow_laws` — `FlowLaws examState`: B3.2's transport
  at the exam seat;
* `exam_tick_value` — the tick of the derived exam spectrum
  is `π / 2`, computed (`masterTick` at the proved width
  `2`);
* `exam_endpoint_coherence` — the realized collapse's
  endpoint coherence: the flow at the tick sends the
  realized A–B coherence `1/2` (B1.2) to `-1/2`. The
  collapse, in this corpus's proved shape, is the extremal
  flip of the charge-separated coherence, realized end to
  end: state (B0), density (B1), generator and spectrum
  (B2), flow (B3).

## The projection correspondence: K-BRIDGE3-MISMATCH fires, scoped

* `exam_endpoint_not_dephased` — `EndpointCorrespondence
  examState` is FALSE: at the A–B entry the flow endpoint
  is `-1/2` and the dephase projection is `0`. The
  projection reading of "the dephased endpoint" does NOT
  match the corpus's flow. **K-BRIDGE3-MISMATCH fires,
  scoped to the projection correspondence.** The flip
  correspondence — the corpus's own shape, transported in
  B3.2 — is untouched by this kill and stands proved.

## The re-ask capstone

* `reask_conditions_met` — at the exam seat, all three
  enrichments whose absence forced **K-Q2-NO-DYNAMICS**
  are present together: the density realization laws (B1),
  the generator laws (B2), the flow laws (B3);
* `exam_reask` — with `lam` FORCED as the derived spectrum
  (`sectorSign examState`, the eigenvalue function of the
  assigned generator `pauli3`): `spectralWidth lam = 2`,
  `masterTick lam = π / 2`, and the flow at that tick
  negates the realized A–B coherence. The numbers `2` and
  `π / 2` are the same numbers the Q2′ exam inserted by
  hand; here they are computed at a seat where every piece
  is derived.

This is the scope's re-ask CONDITION, met at the exam seat.
It is not itself a re-ask: no collapse-time claim is made
about B0's original seats, **K-Q2-NO-DYNAMICS stands
forever at its own seats**, and any future re-ask is a
separate claim for the parent to fire or decline. Closing
the bridges moves no dial and makes no continuum or
physical claim.

## Kills on the face

* **K-BRIDGE3-MISMATCH — FIRED by this brick**, scoped to
  the projection correspondence (see above).
* **K-Q2-NO-DYNAMICS** — stands (B0 seats); not re-asked
  here.
* **K-BRIDGE1-FIAT / K-BRIDGE2-ASSIGNED** — did not fire
  (B1.2 / B2.2).
* **K-Q2-BUILT-IN** — does not fire: nothing was inserted
  into any definition on this line; every value above is
  computed from the seat's own fields by the corpus's own
  machinery.
-/

namespace ThetLogos.TSTFlow

open ThetLogos.ThermalStringB0
open ThetLogos.TSTCollapseTime
open ThetLogos.TSTGenerator
open ThetLogos.TSTDensityRealization

section ExamSeat

-- The exam carrier is `Fin 2` definitionally; instances by
-- definitional unfolding only (the B1.2 / B2 device).
local instance : Fintype examState.carrier :=
  inferInstanceAs (Fintype (Fin 2))

local instance : DecidableEq examState.carrier :=
  inferInstanceAs (DecidableEq (Fin 2))

local instance : Nonempty examState.carrier :=
  inferInstanceAs (Nonempty (Fin 2))

/-- The flow laws at the exam seat: B3.2's transport,
instantiated. -/
theorem exam_flow_laws : FlowLaws examState :=
  flow_laws examState

/-- The exam tick, computed: `masterTick` of the derived
exam spectrum is `π / 2` — the corpus's read-off at the
proved width `2`. -/
theorem exam_tick_value :
    ThetLogos.masterTick (sectorSign examState) = Real.pi / 2 := by
  unfold ThetLogos.masterTick
  rw [sectorSign_width]

/-- **The realized endpoint coherence.** The flow at the
master tick sends the exam seat's realized A–B coherence to
`-1/2`: the flip law (B3.2) applied to the realized density
(B1.2's `coherence_entry`, value `1/2`). -/
theorem exam_endpoint_coherence :
    collapseFlow examState
        (ThetLogos.masterTick (sectorSign examState))
        (densityOp examState) examState.pointA examState.pointB
      = - (1 / 2 : ℂ) := by
  rw [(flow_laws examState).2.1 (densityOp examState),
    coherence_entry examState]

/-- **The projection correspondence fails at the exam seat**
— **K-BRIDGE3-MISMATCH, scoped**: were the flow's tick
endpoint equal to the dephase projection, their A–B entries
would agree; the endpoint's is `-1/2`
(`exam_endpoint_coherence`) and the projection's is `0`
(the designated points lie in different sectors, by the
seat's own law). They do not agree. -/
theorem exam_endpoint_not_dephased :
    ¬ EndpointCorrespondence examState := by
  intro h
  unfold EndpointCorrespondence at h
  have hentry := congrFun (congrFun h examState.pointA)
    examState.pointB
  rw [exam_endpoint_coherence] at hentry
  rw [dephase, if_neg examState.sectors_distinct] at hentry
  norm_num at hentry

/-- **The re-ask conditions, met at the exam seat**: the
realization laws (B1), the generator laws (B2) and the flow
laws (B3) hold together — the three enrichments whose
absence forced K-Q2-NO-DYNAMICS, now all present at one
seat. -/
theorem reask_conditions_met :
    RealizationLaws examState ∧ GeneratorLaws examState ∧
      FlowLaws examState :=
  ⟨realization_laws examState, generator_laws examState,
    flow_laws examState⟩

/-- **The re-ask statement at the enriched exam seat**: with
`lam` forced as the derived spectrum, the width is `2`, the
master tick is `π / 2`, and the flow at that tick negates
the realized A–B coherence — every value computed, none
inserted. The scope's re-ask condition, discharged at this
seat; K-Q2-NO-DYNAMICS stands at B0's seats regardless. -/
theorem exam_reask :
    ThetLogos.spectralWidth (sectorSign examState) = 2 ∧
    ThetLogos.masterTick (sectorSign examState)
        = Real.pi / 2 ∧
    collapseFlow examState
        (ThetLogos.masterTick (sectorSign examState))
        (densityOp examState) examState.pointA examState.pointB
      = - (densityOp examState) examState.pointA
          examState.pointB :=
  ⟨sectorSign_width examState, exam_tick_value,
    (flow_laws examState).2.1 (densityOp examState)⟩

end ExamSeat

end ThetLogos.TSTFlow
