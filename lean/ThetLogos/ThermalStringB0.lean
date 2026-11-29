import Mathlib.Tactic

/-!
# ThetLogos.ThermalStringB0 — TST Brick 0: Foundational Definitions (definition lock)

Thermal String Theory (TST) Brick 0, fired by Zero's ruling of
2026-11-28 23:32 EST, preserved verbatim at
`~/workspace/your_files/tst-b0-ruling-2026-11-28.md`; build-out of
record: `~/workspace/your_files/tst-thermal-string-theory-buildout-2026-11-28.md`.
Zero's definitional ruling of 2026-11-28 23:28 EST stands on the
face: **"TST=Framework"**, and "TST supersedes QTST" (2026-11-28
23:27 EST).

**Classification: T5 — foundational research specification.**
**NO CLAIM.** This module is a definition lock: it establishes the
mathematical vocabulary for subsequent finite-model testing and
nothing more. It contains definitions and structures only — no
theorems, no instances, no physical conclusions. Grade:
lane-grade bank only; **0 strict by design** — a definition lock
proves nothing. Dial effect: NONE.

## The string ruling (Step 1 of the ruling)

PROVISIONALLY ACCEPTED — DEFINITIONAL CANDIDATE. The TST string is
a one-dimensional boundary structure whose proposed role is to
maintain, constrain, or encode a thermodynamic charge-separated
state; it provides the structural seat upon which charge separation
and subsequent collapse dynamics can be defined. Zero's signature:
𝒮 = (Σ, ∂Σ, 𝒬). Restrictions carried on the face:

* The string is NOT assumed to be a fundamental vibrating string
  in the conventional string-theory sense.
* Its ability to hold charge separation is a hypothesis, not an
  established property.
* It cannot be assigned electromagnetic field-generating properties
  until Q1′ establishes a valid coupling.

## B0 restrictions (binding, from the ruling)

1. Definitions do not establish physical existence.
2. No electromagnetic coupling may be inserted without derivation
   in Q1′. (This module constructs no coupling value anywhere:
   `FieldObservables.coupling` is an uninterpreted slot of a stated
   type, and no instance of any structure here is built.)
3. No conservation law may be claimed without proof. (None is
   stated in this module.)
4. Finite results must not be promoted to continuum physics.
5. Unresolved claims remain explicitly classified as FRONTIER.

## Kills armed on the face (build-out §6)

* **K-TST-STRING** — armed: fires if no string object is ever
  defined under the name. The provisional candidate below is a
  definition, not a discharge: the kill stays armed until the
  seat earns more than definitional status.
* **K-TST-VERTEX** — armed for Q1′, the first genuine
  prove-or-kill test, under Zero's safeguard: a coupling that
  appears only because the desired answer was built into the
  definitions is a FAILED derivation, even if a theorem compiles.
* **K-TST-MATTER** — armed: H1's fence governs matter formation.

**Exit condition (ruling):** all foundational objects have
unambiguous mathematical types, domains, codomains, and compatible
notation. Every field of every structure below carries an explicit
type; every transition is a function of a stated domain and
codomain. The module is deliberately free of corpus dependencies —
foundational vocabulary only.
-/

namespace ThetLogos.ThermalStringB0

/-- **D0.2 — Charge-Separated State.** A state carrying
distinguishable charge-sector information, represented by a
mathematically specified state or operator.

Encoded as data: a carrier type (the state space), a sector
assignment `sectorOf : carrier → ι` into a charge-sector index
type `ι`, and two designated points whose sectors are distinct —
distinguishability is carried as data, not asserted as a theorem.
This definition does not establish that any physical state is
charge-separated (B0 restriction 1). -/
structure ChargeSeparatedState (ι : Type) where
  /-- The state space. -/
  carrier : Type
  /-- The charge-sector assignment: domain `carrier`, codomain `ι`. -/
  sectorOf : carrier → ι
  /-- First designated point of the carrier. -/
  pointA : carrier
  /-- Second designated point of the carrier. -/
  pointB : carrier
  /-- The two designated points carry distinguishable sectors. -/
  sectors_distinct : sectorOf pointA ≠ sectorOf pointB

/-- **The string signature 𝒮 = (Σ, ∂Σ, 𝒬)** (TST-STRING-01,
provisional definitional candidate).

* `sigma` is Σ, the candidate string structure, carried as its
  point type;
* `boundary` is ∂Σ, the boundary / endpoints of Σ, carried as a
  subset `Set sigma`;
* `chargeData` is 𝒬, the charge-separation data associated with
  the structure: a sector labeling `sigma → ι` of the structure's
  points by the charge-sector index type.

This is a proposed mathematical signature, not yet a physical
model (ruling, Step 1). -/
structure TSTString (ι : Type) where
  /-- Σ — the candidate one-dimensional boundary structure,
  carried as its point type. -/
  sigma : Type
  /-- ∂Σ — boundary / endpoints of Σ. -/
  boundary : Set sigma
  /-- 𝒬 — charge-separation data associated with the structure:
  domain `sigma`, codomain `ι`. -/
  chargeData : sigma → ι

/-- **D0.1 — String.** A candidate one-dimensional boundary
structure associated with a thermodynamic charge-separated state.

Encoded as a seat bundling the string signature `TSTString ι`
with its associated charge-separated state
`ChargeSeparatedState ι` over the same sector index type. The
association is the bundling itself; no property of the string —
in particular, no ability to hold the separation — is asserted
(ruling, Step 1, restriction 2). -/
structure TSTStringSeat (ι : Type) where
  /-- The string, by its signature 𝒮 = (Σ, ∂Σ, 𝒬). -/
  str : TSTString ι
  /-- The associated thermodynamic charge-separated state. -/
  state : ChargeSeparatedState ι

/-- **D0.3 — Collapse.** A proposed dynamical transition from an
initially separated state into a different state configuration.

Encoded as a bare transition type: an initial charge-separated
state, a target configuration type, and a transition function of
domain `ChargeSeparatedState ι` and codomain `config`. No
dynamics, no mechanism, and no claim that any collapse occurs is
included (B0 restrictions 1, 5; Q2′ has not run). -/
structure Collapse (ι : Type) where
  /-- The initially separated state. -/
  initial : ChargeSeparatedState ι
  /-- The target state-configuration space. -/
  config : Type
  /-- The proposed transition: domain `ChargeSeparatedState ι`,
  codomain `config`. -/
  transition : ChargeSeparatedState ι → config

/-- **D0.4 — Adjoint-Pair Vertex.** A candidate interaction
structure constructed from an operator and its adjoint, intended
to describe coupled electric and magnetic field observables.

Encoded as: an operator type `Op`, an adjoint operation
`adjoint : Op → Op` required (as definitional data) to be
involutive, and a designated operator `op`. The adjoint pair of
the vertex is the pair `(op, adjoint op)`. INTENDED only: this
definition assigns the vertex NO field-generating properties
(ruling, Step 1, restriction 3; B0 restriction 2). Whether the
pair genuinely derives a coupled E/B structure is Q1′ — armed,
not run (K-TST-VERTEX). -/
structure AdjointPairVertex (Op : Type) where
  /-- The adjoint operation: domain `Op`, codomain `Op`. -/
  adjoint : Op → Op
  /-- The designated operator of the pair. -/
  op : Op
  /-- Definitional data of an adjoint: it is involutive. -/
  adjoint_adjoint : ∀ x : Op, adjoint (adjoint x) = x

/-- **D0.5 — Field Observables.** Mathematical observables
representing electric and magnetic components, subject to an
explicitly defined representation and coupling.

Encoded as: an observable type `obs`, a representation target
type `rep`, designated electric and magnetic observables, a
representation map `representation : obs → rep`, and a coupling
slot `coupling : obs → obs → rep`. The representation and
coupling exist as typed slots ONLY: no representation and no
coupling value is defined or inserted anywhere in this module
(B0 restriction 2 — a coupling may enter only by derivation in
Q1′). -/
structure FieldObservables where
  /-- The observable type. -/
  obs : Type
  /-- The representation target type. -/
  rep : Type
  /-- The designated electric component observable. -/
  electric : obs
  /-- The designated magnetic component observable. -/
  magnetic : obs
  /-- The representation: domain `obs`, codomain `rep`. -/
  representation : obs → rep
  /-- The coupling slot: domain `obs → obs`, codomain `rep`.
  Uninterpreted — no value is inserted (B0 restriction 2). -/
  coupling : obs → obs → rep

/-- **D0.6 — Matter Production.** A proposed transition into
particle-bearing states. No particle-production mechanism is
assumed by this definition.

Encoded as a bare transition type: a source configuration type,
a particle-bearing state type, and a transition function between
them. No mechanism field exists by design, and no conservation
law is stated (B0 restriction 3). Matter formation remains
FRONTIER and behind H1's fence (K-TST-MATTER). -/
structure MatterProduction where
  /-- The source configuration type. -/
  config : Type
  /-- The particle-bearing state type. -/
  particleBearing : Type
  /-- The proposed transition: domain `config`, codomain
  `particleBearing`. -/
  transition : config → particleBearing

end ThetLogos.ThermalStringB0
