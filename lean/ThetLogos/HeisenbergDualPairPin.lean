import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import ThetLogos.TSTDensityRealizationPin
import ThetLogos.TSTDensityRealizationProofs
import ThetLogos.TSTGeneratorPin
import ThetLogos.TSTGeneratorExam
import ThetLogos.TSTFlowPin
import ThetLogos.TSTFlowTransport
import ThetLogos.TstDerivedChargeStatePin

/-!
# ThetLogos.HeisenbergDualPairPin — Seat H-D1: HeisenbergDualPair, the paired object

**Classification: T5 — foundational research specification.
NO CLAIM.** Dial effect: NONE. **Dials 1/4.** Lane grade only.

Scope of record: `seeing-scope-flux-tube-thermal-strings-2026-12-19.md`
§4 Seat H-D1 and §2.1. Prep audit: `HD1-audit.md`; statement skeleton:
`HD1-skeleton.lean.draft` (flux-queue-prep). This module implements
that skeleton exactly, with the chair defaults below named on the face.

**Dependency cited at lane grade:** Q0, Brick 0.5,
`ThetLogos.TstDerivedChargeStatePin`
(`ThetLogos.stateOfChargeSeparation`), copied byte-identical into
this worktree (sha256
`07920bde26d5cbd405800e02398fc86f27b5254717a17b806bd2b53c13239a52`)
because it is not yet integrated in master (ledger 454,
`718a98196d`). It is cited at lane grade only; no integration is
claimed for it or for this brick.

## Chair defaults (Zero unruled; board Part 2 — named on the face)

* **B-6 — DEFAULT ADOPTED, NOT RULED:** the pair below is built to
  the root adjoint pair's (generation ⇄ identity) **GRAMMAR only**.
  The identification of this pair with the root adjoint pair is
  **NOT decided** in this brick (scope §7.12 / chair 12).
* **B-7 — DEFAULT ADOPTED, NOT RULED:** no assignment is made of
  which face carries identity vs generation. The state face is not
  assigned the identity side and the operator face is not assigned
  the generation side (nor the reverse); the assignment is left
  **unmade on the face** (scope §7.13 / chair 13).

## What this brick is — PACKAGING ONLY, on the face

H-D1 alone is **packaging**. It earns nothing by existing. Its only
job is to fix the paired object and the pairing form so that H-D2's
correspondence is a theorem *about something stated in advance*.

The paired object, for a charge-separated state `S`:

* **state face:** `S` itself and its realized density `densityOp S`
  (Bridge 1, `ThetLogos.TSTDensityRealization`);
* **operator face:** `gradingOp S`, its spectrum statement
  `GeneratorLaws S` (Bridge 2, `ThetLogos.TSTGenerator`), and the
  flow `collapseFlow S` (Bridge 3, `ThetLogos.TSTFlow`);
* **pairing:** the expectation/pairing form
  `⟨A⟩_S = Tr(densityOp S · A)` for operators `A` on the carrier,
  stated here as the seat's pairing — **not yet as a theorem of
  duality**.

The two faces are carried together, co-primitive in the seat's
grammar: neither face is presented as the prior thing from which
the other is merely read off. (That is grammar only — see the
must-not-decide list and chair default B-6: whether this pair *is*
the root adjoint pair is not decided here.)

## A definition is not a duality (scope §2.1, fence 1)

At present `gradingOp` is defined *from* a state `S`. If the
"duality" merely packages `S` beside `gradingOp S` and cites the
definition, one face is definable from the other with no proved
content and the costume kill fires. **That is exactly what this
brick does — package — and it says so.** The duality, if there is
one, is H-D2's proved correspondence (computed exam pair, pairing
transport, and recovery in both directions). Nothing in this
module may be cited as a duality result.

## Must NOT decide (scope §4 H-D1, carried verbatim in substance)

This brick does **not** decide:

* that the pair is the root adjoint pair (generation ⇄ identity) —
  chair question, scope §7.12; chair default B-6 above;
* which face carries identity vs generation — chair default B-7
  above;
* any physical complementarity;
* any dynamics beyond the already-landed flow (`collapseFlow`,
  Bridge 3 — cited, not extended).

## Kills on the face

* **K-HEIS-DUAL — ARMED ALREADY HERE; DOES NOT FIRE AS A CLAIM
  HERE, AND NO DUALITY IS CLAIMED.** Fires if either face is
  merely definable from the other with no proved content: packaging
  `S` beside `gradingOp S`, citing the definition of `gradingOp`,
  or proving only a one-way reading. **If the line stops at H-D1,
  the duality claim dies as a relabeling.** This brick arms the
  kill and claims no duality, so it does not present the packaging
  as the killed claim; H-D2 is where the kill is tested.
* **K-Q2-BUILT-IN — STAYS ARMED; DOES NOT FIRE HERE.** (Zero's Q1′
  safeguard): no answer is inserted into the pairing definition.
  The pairing below is the trace of a product of two
  already-landed objects; it carries no parameter, no weight, and
  no chosen value. Audit of this file: `dualPairing` is exactly
  `(densityOp S * A).trace`, with no inserted datum.

## Shape notes (from the prep audit — read before building)

* The faces are **projection definitions, not structure fields**.
  A stored field could disagree with `S`; a projection cannot.
  The structure's only fields are the three law Props
  (`RealizationLaws`, `GeneratorLaws`, `FlowLaws`), carried as
  proof fields and filled — in the constructor — from the landed
  general-seat theorems. Re-proving any of the three inside this
  brick means the build has left the packaging shape.
* Bridge 3's binders are strictly stronger than Bridges 1–2:
  `collapseFlow`/`FlowLaws` need `[DecidableEq ι]` and
  `[Nonempty S.carrier]`. Both are carried explicitly below
  (audit P2). At the Brick 0.5 seat `ι = ℤ`, `DecidableEq ℤ` is an
  instance and `Nonempty` is `⟨S.pointA⟩`-honest.
* The structure is generic in `S` (audit P4); the Brick 0.5
  derived state enters through `ofDerivedState`, not through the
  structure's type.
* Build-time deviation from the skeleton draft, meaning unchanged:
  the skeleton wrote the projection applications as `densityOf P`,
  `dualPairing P A`, etc., but `S` is an explicit section variable,
  so Lean requires it as the first explicit argument
  (`densityOf S P`, `dualPairing S P A`). The statements are the
  skeleton's, with that argument made explicit.
-/

namespace ThetLogos.HeisenbergDualPair

open ThetLogos.ThermalStringB0
open ThetLogos.TSTDensityRealization
open ThetLogos.TSTGenerator
open ThetLogos.TSTFlow

open scoped Matrix

section PairedObject

variable {ι : Type} (S : ChargeSeparatedState ι) [DecidableEq ι]
  [Fintype S.carrier] [DecidableEq S.carrier] [Nonempty S.carrier]

/-- **H-D1 — the paired object (PACKAGING ONLY).** One seat
carrying both faces of the Heisenberg pair at a charge-separated
state `S`, together: the state face's realization laws, the
operator face's generator laws, and the flow laws of the
already-landed collapse flow.

The faces themselves are NOT fields — they are the projections
`densityOf`, `gradingOf`, `flowOf` below, each *defined* to be the
landed bridge object at `S`, so no pair can carry a face that
disagrees with its state. The three fields are exactly the three
landed law statements, as proof fields: this structure asserts
that the pair's two faces and its flow all satisfy the laws the
bridges already pinned — and asserts nothing else. It earns
nothing by existing (see the module face). -/
structure HeisenbergDualPair where
  /-- State face, discharged: Bridge 1's realization laws hold
  at `S` (`densityOp S` positive, trace `1`, A–B coherence `1/2`). -/
  realization_laws : RealizationLaws S
  /-- Operator face, discharged: Bridge 2's generator laws hold
  at `S` (`gradingOp S` Hermitian, diagonal with the pinned
  diagonal, spectrum in `{-1, 0, 1}`). -/
  generator_laws : GeneratorLaws S
  /-- Flow, discharged: Bridge 3's flow laws hold at `S`
  (identity at `0`, extremal flip at the master tick, firstness). -/
  flow_laws : FlowLaws S

/-- **The state face's density, as a projection of the pair:**
`densityOp S` itself (Bridge 1). A definition, not data — the
pair cannot carry any other density. -/
noncomputable def densityOf (_P : HeisenbergDualPair S) :
    Matrix S.carrier S.carrier ℂ :=
  densityOp S

/-- **The operator face's grading, as a projection of the pair:**
`gradingOp S` itself (Bridge 2). A definition, not data. -/
noncomputable def gradingOf (_P : HeisenbergDualPair S) :
    Matrix S.carrier S.carrier ℂ :=
  gradingOp S

/-- **The pair's flow, as a projection:** `collapseFlow S` itself
(Bridge 3), with its exact landed convention — state first, then
time `t : ℝ`, then the operated-on operator. A definition, not
data: no second flow can be inserted into the pair
(K-Q2-BUILT-IN hygiene). -/
noncomputable def flowOf (_P : HeisenbergDualPair S) (t : ℝ) :
    Matrix S.carrier S.carrier ℂ → Matrix S.carrier S.carrier ℂ :=
  collapseFlow S t

/-- **The seat's pairing** — the expectation/pairing form of
scope §4 H-D1, `⟨A⟩_S = Tr(densityOp S · A)`, stated as the
seat's pairing and **not yet as a theorem of duality**.

Rendered in-tree: the scope's `·` is matrix multiplication `*`
on `Matrix S.carrier S.carrier ℂ` (NOT the dot product `⬝ᵥ` of
Bridge 1's positivity law), and the trace is the tree's own
spelling `(M).trace`, i.e. `Matrix.trace M`. Codomain `ℂ`.
No parameter, no weight, no chosen value enters (K-Q2-BUILT-IN
stays armed). -/
noncomputable def dualPairing (P : HeisenbergDualPair S)
    (A : Matrix S.carrier S.carrier ℂ) : ℂ :=
  (densityOf S P * A).trace

/-- The pairing, unfolded — **definitional only**: `dualPairing`
is the trace of the product of the pair's projected density with
`A`, by the definitions above. This is an unfolding of the
packaging, not a theorem of content; H-D2 owns every pairing
fact with content (transport, exam values, recovery). -/
theorem dualPairing_apply (P : HeisenbergDualPair S)
    (A : Matrix S.carrier S.carrier ℂ) :
    dualPairing S P A = (densityOp S * A).trace :=
  rfl

end PairedObject

section DerivedState

variable {V : Type} [Fintype V] [DecidableEq V] (ρ : V → ℝ)
  (hpos : ∃ i, 0 < ρ i) (hneg : ∃ j, ρ j < 0)

local instance : Fintype (ThetLogos.stateOfChargeSeparation ρ hpos hneg).carrier :=
  inferInstanceAs (Fintype V)

local instance : DecidableEq (ThetLogos.stateOfChargeSeparation ρ hpos hneg).carrier :=
  inferInstanceAs (DecidableEq V)

local instance : Nonempty (ThetLogos.stateOfChargeSeparation ρ hpos hneg).carrier :=
  ⟨(ThetLogos.stateOfChargeSeparation ρ hpos hneg).pointA⟩

/-- **The pair at the Brick 0.5 derived state.** For Poisson-seat
data `(ρ, hpos, hneg)`, the pair over
`S := stateOfChargeSeparation ρ hpos hneg`
(`ThetLogos.TstDerivedChargeStatePin`, Q0 — cited at lane grade,
see the module face). The three law fields are filled from the
landed general-seat theorems of the three bridges — cited, never
re-proved (packaging shape).

The `Fintype`/`DecidableEq`/`Nonempty` instances for the derived
state's carrier are supplied by the local `inferInstanceAs`
instances in this section (the skeleton's flagged build-time
detail), since the carrier is `V` itself definitionally but
typeclass search does not see through the structure projection. -/
noncomputable def ofDerivedState :
    HeisenbergDualPair (ThetLogos.stateOfChargeSeparation ρ hpos hneg) where
  realization_laws :=
    ThetLogos.TSTDensityRealization.realization_laws _
  generator_laws :=
    ThetLogos.TSTGenerator.generator_laws _
  flow_laws :=
    ThetLogos.TSTFlow.flow_laws _

/-- The derived-state pair's density face is the landed density
of the derived state — **definitional**, by the projection
definition. Packaging bookkeeping only. -/
theorem densityOf_ofDerivedState :
    densityOf (ThetLogos.stateOfChargeSeparation ρ hpos hneg)
        (ofDerivedState ρ hpos hneg)
      = densityOp (ThetLogos.stateOfChargeSeparation ρ hpos hneg) :=
  rfl

/-- The derived-state pair's grading face is the landed grading
of the derived state — **definitional**, as above. -/
theorem gradingOf_ofDerivedState :
    gradingOf (ThetLogos.stateOfChargeSeparation ρ hpos hneg)
        (ofDerivedState ρ hpos hneg)
      = gradingOp (ThetLogos.stateOfChargeSeparation ρ hpos hneg) :=
  rfl

end DerivedState

end ThetLogos.HeisenbergDualPair
