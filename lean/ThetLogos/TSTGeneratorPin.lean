import Mathlib.Tactic
import ThetLogos.TSTCollapseNoTime
import ThetLogos.TSTVertexSeat

/-!
# ThetLogos.TSTGeneratorPin — Bridge 2, Brick B2.1: the generator-assignment pin

**Classification: T5 — foundational research specification.
NO CLAIM.** This module is a statement pin: it fixes the
generator-assignment rule of Bridge 2 and the exact law
statements the rule must discharge, and nothing more. It
contains definitions only — no theorems, no instances, no
proofs, no physical conclusions. Grade: lane-grade bank only;
**0 strict by design**. Dial effect: NONE. Dials 0/4.

## Where this pin sits

Bridge 1 (closed: `ThetLogos.TSTDensityRealizationPin` +
`ThetLogos.TSTDensityRealizationProofs`) realized a B0
charge-separated state as a density operator ρ on ℂ^carrier.
What Q2′ still lacks — the free field whose absence fired
**K-Q2-NO-DYNAMICS** — is a spectrum: the `TimedCollapse` pin
had to carry `lam : Λ → ℝ` as unconstrained extra data. This
pin is **Bridge 2** (scope:
`~/workspace/your_files/q2-three-bridges-scope-DRAFT-2026-12-01.md`,
§BRIDGE 2): a generator/spectrum assignment from which a width
W is **read off rather than assigned**.

## The assignment rule (lead route: ancestry through Q1′)

Q1′ (census grade) seats a grading on M₂(ℂ): `pauli3`
(`ThetLogos.TSTVertex.pauli3`, `!![1, 0; 0, -1]`) — "the seat's
grading", whose eigenvalues ±1 are forced by the grading's
algebra. The rule pinned here transports that grading to a
general B0 seat: the generator of a charge-separated state `S`
is the **diagonal sign operator of its designated pair** —

* `sectorSign S i` is `+1` at `S.pointA`, `-1` at `S.pointB`,
  `0` at every other carrier point;
* `gradingOp S` is the diagonal operator of that sign function.

Every ingredient is a field of the seat (the carrier and its
two designated points). The rule is stated once, for every
finite seat at once. On the exam seat — carrier exactly
`{pointA, pointB}` — the rule is pinned to coincide with Q1′'s
grading operator itself (`ExamGeneratorClaim`, below): that
coincidence is the ancestry claim, stated as a claim for
Brick B2.2 to prove, not assumed here.

## The scale test (governing, on the face)

The subtle smuggle for this bridge is **scale**: any rule
carrying a free positive scalar re-opens the Q2′ kill (W
scales, the tick scales inversely, non-determination returns).
The rule pinned here carries **no real parameter at all**: the
only numbers in the module are `-1`, `0`, `1` — the eigenvalues
a grading can have, forced by the grading algebra (a grading
squares to the identity on its blocks). `GeneratorLaws` pins
this as a statement: every value of `sectorSign S` is one of
`-1`, `0`, `1`. A future "generator" routed through a coupling
constant, a fitted width, or a per-state choice fails this pin
on its face (**K-BRIDGE2-ASSIGNED** / **K-Q2-BUILT-IN**).

## What is pinned here

* `sectorSign S` — the sign function of the designated pair;
* `gradingOp S` — the assigned generator, `diagonal sectorSign`;
* `GeneratorLaws S` — the three law statements (self-adjointness;
  diagonality with the pinned diagonal; the scale statement),
  as one `Prop`. **Stated only** — proofs are Brick B2.2's
  exam-seat discharge and the general-seat work after it;
* `examLam` — the read-off eigenvalue function of the exam
  seat, `1` at `0`, `-1` at `1` (a definition: the spectrum the
  exam generator is claimed to have);
* `ExamGeneratorClaim` — `gradingOp examState = pauli3`: the
  general rule, on the exam seat, IS Q1′'s grading operator;
* `ExamReadOff` — `spectralWidth examLam = 2 ∧
  masterTick examLam = π / 2`: the width and the tick as
  **computed values** of the corpus's own read-off machinery
  (`ThetLogos.SpectralClock`), stated as a `Prop` for B2.2.

## Kills armed on the face

* **K-BRIDGE2-ASSIGNED** — fires if the assignment is shown to
  smuggle a width, a scale, or a per-state choice: i.e. if the
  laws above cannot be discharged for the rule as pinned, and
  every repair needs an inserted parameter. The bridge then
  fails and Q2′ stays killed at these seats.
* **K-Q2-BUILT-IN** — stays armed (Zero's Q1′ safeguard).
* **K-TST-MATTER** — stays armed (charter §6).

**Exit condition for this pin:** the assignment rule, its law
statements, the scale statement, and the two exam claims are
pinned with unambiguous types; nothing is proved, no spectrum
is asserted to exist, and no width or tick is computed anywhere
in this module.
-/

namespace ThetLogos.TSTGenerator

open ThetLogos.ThermalStringB0
open ThetLogos.TSTCollapseTime

open scoped Matrix

section GeneralSeat

variable {ι : Type} (S : ChargeSeparatedState ι)
  [Fintype S.carrier] [DecidableEq S.carrier]

/-- **The sign function of the designated pair.** `+1` at
`pointA`, `-1` at `pointB`, `0` elsewhere. The values are the
eigenvalues of a grading — no other number can appear, and no
number here is chosen: the pair `(pointA, pointB)` is a field
of the seat, and the signs are the grading's own. -/
noncomputable def sectorSign (i : S.carrier) : ℝ :=
  if i = S.pointA then 1 else if i = S.pointB then -1 else 0

/-- **The assigned generator of the seat:** the diagonal
operator of `sectorSign S`. This is the Bridge 2 assignment
rule — one rule, stated once, a function of the seat's fields
alone (carrier, `pointA`, `pointB`), with no real-valued input
of any kind. -/
noncomputable def gradingOp : Matrix S.carrier S.carrier ℂ :=
  Matrix.diagonal (fun i => (sectorSign S i : ℂ))

/-- **The laws of the assignment, pinned as one `Prop`.**
(a) `gradingOp S` is self-adjoint (Hermitian);
(b) it is diagonal with the pinned diagonal: off-diagonal
entries vanish, and the diagonal entry at `i` is
`(sectorSign S i : ℂ)`;
(c) **the scale statement**: every value of `sectorSign S` is
`-1`, `0`, or `1` — the rule carries no free scale, so no
rescaling of W (and hence of the tick) is possible.

Stated as a `Prop` only. No proof is given in this module. -/
def GeneratorLaws : Prop :=
  (gradingOp S).IsHermitian ∧
  (∀ i j : S.carrier, i ≠ j → gradingOp S i j = 0) ∧
  (∀ i : S.carrier, gradingOp S i i = (sectorSign S i : ℂ)) ∧
  (∀ i : S.carrier, sectorSign S i = 1 ∨ sectorSign S i = -1 ∨
    sectorSign S i = 0)

end GeneralSeat

section ExamSeat

-- The exam carrier is `Fin 2` definitionally; the instances
-- are supplied locally, by definitional unfolding only (the
-- same device as Brick B1.2).
local instance : Fintype examState.carrier :=
  inferInstanceAs (Fintype (Fin 2))

local instance : DecidableEq examState.carrier :=
  inferInstanceAs (DecidableEq (Fin 2))

/-- **The read-off eigenvalue function of the exam seat:**
`1` at `0`, `-1` at `1` — the spectrum the exam generator is
claimed to have, as a bare function for the corpus's read-off
machinery (`spectralWidth`, `masterTick`) to consume. Defined
here so Brick B2.2 computes with a frozen name; whether it IS
the exam generator's spectrum is `ExamGeneratorClaim`'s
content, proved there, not here. -/
noncomputable def examLam : Fin 2 → ℝ :=
  fun i => if i = 0 then 1 else -1

/-- **The ancestry claim, pinned.** The general assignment
rule, restricted to the exam seat, is Q1′'s grading operator
`pauli3` itself. Stated as a `Prop` only — Brick B2.2 proves
or kills it. -/
def ExamGeneratorClaim : Prop :=
  gradingOp examState = ThetLogos.TSTVertex.pauli3

/-- **The read-off claim, pinned.** The width of the exam
spectrum is `2` and its master tick is `π / 2` — as computed
values of `spectralWidth` and `masterTick`, not as inserted
constants. Stated as a `Prop` only. -/
def ExamReadOff : Prop :=
  ThetLogos.spectralWidth examLam = 2 ∧
  ThetLogos.masterTick examLam = Real.pi / 2

end ExamSeat

end ThetLogos.TSTGenerator
