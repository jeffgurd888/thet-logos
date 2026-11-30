import Mathlib.Tactic
import ThetLogos.ThermalStringB0
import ThetLogos.SpectralClock

/-!
# ThetLogos.TSTCollapseTimePin — Q2′: the collapse-time statement pin

**Classification: T5 — foundational research specification.
NO CLAIM.** This module is a statement pin: it fixes the exact
proposition that Q2′ tests, and nothing more. It contains
definitions only — no theorems, no instances, no physical
conclusions. Grade: lane-grade bank only; **0 strict by design**.
Dial effect: NONE. Dials 0/4.

## The question (charter §3, Q2′)

The TST build-out
(`~/workspace/your_files/tst-thermal-string-theory-buildout-2026-11-28.md`)
seats "collapse" as a candidate dephasing-type transition of a
charge-separated state, at the shape of the corpus's one proved
transition of this form: *a coherence across spectral width W
fully dephases at t\* = π/W and no earlier* (master equation 6;
in-tree as `ThetLogos.SpectralClock`, T1 — `spectralWidth`,
`masterTick`, `phaseFlow_masterTick_apply`,
`phaseFlow_masterTick_first`; transported to Hermitian generators
in `ThetLogos.HermitianReduction`).

Q2′ asks: **does that time DERIVE from the TST structure** — from
the seats TST has actually banked (Brick 0, Q1′, the Ring Pin) —
or is π/W merely available in the corpus, on other seats, with
the TST seats contributing nothing that determines it?

## The safeguard (Zero's Q1′ safeguard, governing)

A t\* that appears only because it — or the width W — was
inserted into the definitions is a FAILED derivation, even if a
theorem compiles. Accordingly, in this pin:

* the width and the tick are **read off** an eigenvalue function
  by the corpus's own definitions (`spectralWidth`,
  `masterTick`) — this module defines no width and no tick of
  its own;
* the eigenvalue function itself is carried as what it honestly
  is: **extra data that no TST seat supplies** (see the seat
  inventory below). The pin does not pretend B0 carries it.

## Seat inventory (why the pin has the shape it has)

What a π/W statement needs: a finite nonempty level type, an
eigenvalue function `lam : Λ → ℝ`, a one-parameter flow. What
B0's `Collapse` (D0.3) carries: an initial
`ChargeSeparatedState` (a carrier type, a sector labeling into
`ι`, two designated points), a target type `config`, and a bare
transition function. **No real-valued field, no state-as-operator,
no generator, no spectrum, no time parameter** — and no bridge
from any B0 / Q1′ / Ring seat to an eigenvalue function exists in
the lineage. The minimal extra data any π/W claim must therefore
pass through is pinned below as `TimedCollapse`: a B0 collapse
plus exactly one eigenvalue function. The claim Q2′ tests is
then the sharp one: *some function of the B0 collapse data alone
returns the master tick of every timed enrichment of that
collapse.* If the collapse data underdetermines the tick, no
such function exists, and the derivation claim dies at these
seats — however healthy π/W remains elsewhere in the corpus.

## Kills armed on the face

* **K-Q2-BUILT-IN** — fires if a t\* or a W is found inserted
  upstream of this pin (a width assigned to a B0 seat by fiat, a
  `lam` manufactured from sector labels by an arbitrary
  embedding presented as derived, a tick defined to be π/W).
  Any future "derivation" routed through such an insertion is a
  failed derivation under the safeguard, whatever compiles.
* **K-Q2-NO-DYNAMICS** — fires if the bare transition type is
  shown to carry no time at all: i.e. if the pinned claim below
  is refuted by non-determination (one collapse, enrichments
  with different ticks). That verdict, if reached, is a KILL of
  the derivability claim at the current seats — it does not
  touch the corpus's π/W theorem, which stands on its own seats.
* **K-TST-MATTER** — stays armed (charter §6); nothing here
  touches matter formation. **K-TST-STRING**, **K-TST-VERTEX**
  keep their charter status.

**Exit condition for this pin:** the claim has an unambiguous
type; the enrichment's fields are exactly the data the seat
inventory names as missing; no instance of `DerivesCollapseTime`
is constructed or asserted anywhere in this module.
-/

namespace ThetLogos.TSTCollapseTime

open ThetLogos.ThermalStringB0

/-- **The minimal timed enrichment of a B0 collapse.** A B0
`Collapse ι` (D0.3, untouched) together with an eigenvalue
function `lam : Λ → ℝ` on a finite nonempty level type `Λ`.

This is precisely the data a π/W statement needs and a B0
collapse does not carry: `lam` is an EXTRA field, supplied from
outside the TST seats. Nothing in the B0 data constrains it —
that unconstrainedness is the fact Q2′ examines. -/
structure TimedCollapse (ι : Type) (Λ : Type) [Fintype Λ] [Nonempty Λ] where
  /-- The underlying B0 collapse (D0.3). -/
  collapse : Collapse ι
  /-- The eigenvalue function of the enrichment: domain `Λ`,
  codomain `ℝ`. Extra data — no TST seat supplies it. -/
  lam : Λ → ℝ

/-- The spectral width of a timed collapse — **read off** the
enrichment's eigenvalue function by the corpus's own definition
(`ThetLogos.spectralWidth`). This module assigns no width. -/
noncomputable def TimedCollapse.width {ι Λ : Type} [Fintype Λ] [Nonempty Λ]
    [DecidableEq Λ] (tc : TimedCollapse ι Λ) : ℝ :=
  spectralWidth tc.lam

/-- The candidate collapse time of a timed collapse: the master
tick of its spectrum, `π / width`, by the corpus's own definition
(`ThetLogos.masterTick`). **Read off, never inserted.** -/
noncomputable def TimedCollapse.tick {ι Λ : Type} [Fintype Λ] [Nonempty Λ]
    [DecidableEq Λ] (tc : TimedCollapse ι Λ) : ℝ :=
  masterTick tc.lam

/-- **The pinned Q2′ claim.** A function `timeOf` of the B0
collapse data alone *derives* the collapse time if it returns
the master tick of **every** timed enrichment of **every**
collapse: the time is then a function of the TST seat's own
data, with the enrichment's extra data contributing nothing.

Stated as a `Prop` only. No proof, no refutation, and no
instance is given in this module — the exam is the next brick. -/
def DerivesCollapseTime {ι : Type} (timeOf : Collapse ι → ℝ) : Prop :=
  ∀ (Λ : Type) [Fintype Λ] [Nonempty Λ] [DecidableEq Λ]
    (tc : TimedCollapse ι Λ), timeOf tc.collapse = tc.tick

end ThetLogos.TSTCollapseTime
