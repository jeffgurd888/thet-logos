/-!
# GHuntPin — G-0, the registration pin of the Dial 2 hunt

Commissioned by Zero, 2026-11-23 18:21 EST: "hunt dial 2."
Source scoping: `dial2-g-hunt-scope-2026-11-23.md` — a
firsthand corpus audit of the three addresses at which a
derived G could live: (1) the spectral action's coefficients,
(2) the Einstein slot in the welds, (3) the coupling-shaped
seats (Poisson weights, the shadow's weights, Newton's seat).

This module is a RECORD PIN (band S, 0 strict BY DESIGN):
definitions + documented statement forms only, NO theorems.
It freezes the audit so the negative cannot drift, soften,
or be quoted selectively later. The proofs live in the
hunt's later bricks (G-1 fires K-GHUNT-INPUT in proved form
at the Poisson and Newton seats; G-2 pins the a₂ coefficient
at citation grade; G-3 is the verdict card).

PRE-REGISTERED DIAL-INELIGIBLE. Dial 2 = 0 on every outcome
of this hunt, including total success at lane grade; the
dial moves only on a proved forced ratio sitting as a
coupling in a gravity seat, graded at a parent integration —
and this audit finds no candidate for that brick in-tree.
NO CLAIM. Working module name only — final naming is
Zero's hand.

## THE WALL — stated on the face, before anything else

G has dimensions: it converts geometry into energy. This
corpus is finite and dimensionless — every object in it is
a pure number, a finite matrix, a function on a finite
seat. **The hunt's honest target is therefore a FORCED
DIMENSIONLESS COUPLING RATIO, never G itself.** A candidate
counts only if (a) it is *proved*, not defined — the number
is forced by theorems, not chosen in a definition; (b) it
sits as a *coupling* — multiplying a source or standing in
a field equation's seat, the place a G would occupy; and
(c) its ancestry contains **no input mass, energy, scale,
or cutoff** — every mass and energy currently in the tree
is an input, and a candidate that secretly routes through
one is not a find (K-GHUNT-SCALE). A forced number that
fails (b) is bookkeeping; a forced number that fails (c)
is a restatement of an input; a forced number that fails
(a) is a definition wearing a costume.

## The audit's verdict (scope, 2026-11-23)

No forced dimensionless ratio in-tree today sits as a
coupling in a Poisson / field-equation seat. The one forced
number at a gravity-*shaped* seat (`160/3`) is a coefficient
in an expansion whose governing formula is an input, and
the corpus has already decided that grade: IMPORTED, not
derived. The one forced number inside the Poisson seat
(the factor 2) is bookkeeping. **The hunt therefore starts
from NONE at every field-equation seat — and its bricks
prove that NONE, seat by seat, instead of asserting it.**

## The three addresses, with their objects named

**Address 1 — the spectral action's coefficients.**
`SpectralActionA2.lean` (proved, census) is the real seat:
`gilkeyA2` is *defined* in Gilkey's stated form, and against
that stated form finite trace algebra *proves*
`seely_dewitt_a2_separated` — `a₂ = (4π)⁻² · [(160/3)·R +
4·Tr₃₂((D_F^(A))²)]`; `a2GravCoeff := 160/3 · (4π)⁻²`;
`a2_grav_coeff_ne_zero` proves it nonzero. The 160/3 is
forced *relative to the stated Gilkey form* — and the
corpus has already graded the seat IMPORTED, not derived
(`GravityPoseDecision.lean`: `poseKill_decision`; registered
as `cpecEinsteinSlotCoeff` / `CpecEinsteinSlot` in
`CpecBridgePost.lean`, decided at wire W2,
`CpecW2ConnesEinsteinDecided`). The import is the Gilkey
universal formula itself. `SpectralAction.lean` is T5
scaffolding (axiomatized placeholders: `scalarCurv :
String`, the a₂ "formula" stated as `True`). The finite
action (`SpectralActionBridge.lean`, T1) expands as
`Tr(p(D_F/Λ)) = 32·c₀ + c₁Λ⁻²·Tr(D_F²) + c₂Λ⁻⁴·Tr(D_F⁴)` —
its coupling-shaped coefficients `c₀, c₁, c₂` and the scale
`Λ` are all chosen inputs. What is missing for this address
to yield a coupling: any in-tree object stating the
matching `f₂·Λ² · a2GravCoeff = 1/(2κ²)`. No `κ` exists in
the tree, and `scalarR` — the curvature the coefficient
multiplies — is an abstract input variable nothing computes.

**Address 2 — the Einstein slot in the welds: FENCED.**
The EPG weld pin (`EinsteinPlanckGibbsWeldPin`, L3
lane-grade) cards the a₂ slot as its far pier and delivers
nothing to it, under its own K-EPG-DERIVE: any derivation
of c, h, G, ℏ, k_B, or any constant of nature from corpus
quantities is void on sight. The named absences (wire W4,
`CpecW4PlanckEinsteinAbsent`, UNSTATABLE): (i) a manifold
factor with a Lorentzian metric; (ii) a stress-energy
operator built from the triple's fields; (iii) the Einstein
equations as a machine-checked relation. The weld's own
forced ratio (the statistics fork) couples two Gibbs
readings at a *thermal* seat; by its own fence it delivers
nothing to the Einstein slot.

**Address 3 — the coupling-shaped seats: EVERY ONE CHOSEN.**
`BridgeLaplacian.lean` (census): there is no scalar coupling
constant in the Poisson machinery at all — `ohm w X i j =
w i j * X i j`; the conductance *is* the weight function
`w`, an arbitrary input carried as a variable through every
theorem, and `laplacianOp w F` inherits it.
`ThermalChargePoisson.lean` (T1, census): general `w`,
charge `g` is data, no coupling constant exists in the file
to derive. `GravityShadowPin.lean` (census S-0 + S-1):
`gravShadowWeight := fun i j => if i = j then 0 else 1` —
unit weights, chosen by definition. `NewtonSeatPin.lean`
(census), the most literally G-shaped seat in the tree
(`U = −G·Σ mᵢmⱼ/dᵢⱼ`): its own fence — "`G` is a bare
positive parameter"; every theorem of the pin holds for all
`G > 0`, so no theorem of the seat can prefer a value
(`sepU`, `pairU`, `totalU` over `ℚ`). The Gibbs family
(`ModularVariance.lean` and kin): `partSum (E : ι → ℝ)
(β : ℝ)`, `modEigen E β` — the energy function `E` and `β`
are inputs; every Gibbs weight routes through an input
energy.

## The forced-ratio inventory (the audit's table)

Forced numbers exist; none is a coupling in a gravity seat.
`160/3` (in `a2GravCoeff`, `SpectralActionA2`): an
Einstein–Hilbert-shaped expansion coefficient — multiplies
an input curvature inside an expansion; graded IMPORTED.
`2` (in `energy_eq_half`, `BridgeLaplacian`): inside the
Poisson seat itself, but a pairing/bookkeeping factor of
the ordered double sum; multiplies no source. `2` (the
statistics fork `U_P − U_F = 2·U_P(2β)`, EPG weld, lane
grade): a thermal seat, not gravity. Fresnel ratios (e.g.
25/81, `AlbedoLossGapPin`): optical/thermal. `1 + √13`
growth (`ThermalExpansionPin`): a finite-dynamics factor,
not a coupling.

## Kill registry (K-GHUNT-*), pre-registered at the scoping

- **K-GHUNT-INPUT** — every coupling-shaped coefficient at
  the audited seats traces to a chosen input (a definition,
  a bare parameter, a chosen weight function, a chosen
  cutoff): the hunt returns NONE at those seats. Expected
  to fire at the Poisson, Newton, shadow, and finite-action
  seats; G-1 fires it in proved form where the seat allows.
- **K-GHUNT-SCALE** — any candidate derived coupling whose
  ancestry routes through an input mass, energy, scale, or
  cutoff is void on sight as a find (it may still be banked
  as a relation *between* inputs, labeled as such).
- **K-GHUNT-IMPORT** — any candidate whose ancestry passes
  through the axiomatized Gilkey form or the stated
  spectral-action expansion is graded IMPORTED, not derived
  (the `a2GravCoeff` standing grade, per GR-POSE).
  Forced-relative-to-an-imported-formula is stated in
  exactly those words wherever it appears.
- **K-GHUNT-DUP** — owned content is cited, never re-proved
  or double-counted: the a₂ separation and nonvanishing,
  the GR-POSE / CPEC decisions and registrations,
  `energy_eq_half`, the EPG fork.

## Fences

NO CLAIM. Dials 0/4. Dial 2 = 0 before this pin and 0
after it. No brick of this hunt states, values, or
approximates G, κ, or any constant of nature. No continuum
statement: no manifold, no metric, no Einstein equations —
W4's absences are named, never papered over. The shadow
line's fences stand untouched; this hunt neither feeds nor
borrows the shadow's seats beyond citing their audited
status. Nothing in this module is a gravity object; the
module proves nothing, by design.
-/

namespace ThetLogos

/-- The seats the hunt's audit graded: the eight
coupling-shaped seats of the scoping's three addresses —
two at the spectral action (Address 1), the welds'
Einstein slot (Address 2), and five at the field-equation
and Gibbs seats (Address 3). -/
inductive GHuntSeat where
  /-- Address 1: `a2GravCoeff` in `SpectralActionA2` — the
  one forced number at a gravity-shaped seat. -/
  | a2Coefficient
  /-- Address 1: the finite spectral action's coefficients
  `c₀, c₁, c₂` and scale `Λ` (`SpectralActionBridge`). -/
  | finiteSpectralAction
  /-- Address 2: the Einstein slot in the EPG weld —
  fenced by K-EPG-DERIVE; its matching objects are absent. -/
  | epgEinsteinSlot
  /-- Address 3: the Poisson seat — the conductance is the
  weight function `w` itself (`BridgeLaplacian`). -/
  | poissonWeights
  /-- Address 3: `ThermalChargePoisson` — general `w`,
  charge `g` is data; no coupling constant exists. -/
  | thermalChargePoisson
  /-- Address 3: the shadow's `gravShadowWeight` — unit
  weights on `Fin 3`. -/
  | gravityShadowWeights
  /-- Address 3: `NewtonSeatPin`'s `G` — the most literally
  G-shaped seat in the tree. -/
  | newtonG
  /-- Address 3: the Gibbs family — `partSum` / `modEigen`
  over an energy function `E` and `β`. -/
  | gibbsEnergies
  /-- Address 3, folded in at the 2026-12-01 parent
  integration: the two-coupling Poisson ratio seat
  (`DialTwoRatioSeatPin`) — the `ThermalChargePoisson`
  seat carrying the source pair `κ₁ • 𝟙 + κ₂ • δₛ` at
  once. Its solvable pairs are exactly the ratio line
  `κ₁ * |V| + κ₂ = 0`: a proved forced ratio
  `κ₁ / κ₂ = −1 / |V|` sitting as couplings in the seat.
  The seat's `δₛ` component carries the ancestry audit's
  one pre-registered ruling on its face (mover-hunt
  pricing §2.2): the atoms of the index set's subset
  lattice are seat structure. If that ruling is overruled
  — Zero's act, not this registry's — the seat's grade
  reverts per the ancestry card (`DialTwoAncestryPin`):
  `δₛ` grades open, and this seat's derived grade falls
  with it. -/
  | ratioSeat
  deriving DecidableEq, Repr

/-- The audit's chosen-vs-forced grade of a seat: whether
the seat's coupling-shaped content is forced by theorems,
and if so at what grade — or whether it is an input, in
one of the seat's own shapes of chosenness. -/
inductive GHuntSeatStatus where
  /-- Forced by proved trace algebra *relative to the
  stated Gilkey form*, and graded IMPORTED, not derived —
  the governing formula is the input (GR-POSE). -/
  | forcedImported
  /-- Every coupling-shaped coefficient at the seat is a
  chosen input (the finite action's `c₀, c₁, c₂, Λ`). -/
  | chosenInputs
  /-- The seat is fenced and its coupling objects are
  absent in-tree (no `κ`; the matching identity
  `f₂·Λ² · a2GravCoeff = 1/(2κ²)` is unstatable here). -/
  | fencedAbsent
  /-- The coupling *is* an arbitrary input function carried
  as a variable through every theorem (the Poisson `w`;
  the thermal-charge seat likewise has no constant). -/
  | chosenWeightFunction
  /-- The coupling values are fixed by a definition's
  choice (the shadow's unit weights). -/
  | chosenByDefinition
  /-- A bare positive parameter: every theorem of the seat
  holds for all its values, so no theorem can prefer one
  (Newton's `G`). -/
  | bareParameter
  /-- The seat's weights route through an input energy
  function and an input `β` (the Gibbs family). -/
  | inputEnergies
  /-- Forced by proved in-tree theorems, with ancestry
  audited input-free: no input mass, scale, or cutoff
  anywhere in the forcing's ancestry (the ratio seat,
  folded in 2026-12-01). Distinct from `forcedImported`:
  nothing here is imported — the governing theorems are
  the corpus's own, kernel-checked in this tree. -/
  | forcedDerived
  deriving DecidableEq, Repr

/-- The frozen grade of each audited seat, exactly as the
scoping's audit found it. A definition, not a theorem:
this is the record, stated once, in machine-checked form. -/
def ghuntSeatStatus : GHuntSeat → GHuntSeatStatus
  | .a2Coefficient => .forcedImported
  | .finiteSpectralAction => .chosenInputs
  | .epgEinsteinSlot => .fencedAbsent
  | .poissonWeights => .chosenWeightFunction
  | .thermalChargePoisson => .chosenWeightFunction
  | .gravityShadowWeights => .chosenByDefinition
  | .newtonG => .bareParameter
  | .gibbsEnergies => .inputEnergies
  | .ratioSeat => .forcedDerived

/-- The forced dimensionless numbers the audit found
in-tree (the scoping's inventory table). Forced numbers
exist; the hunt's question was whether any sits *as a
coupling in a gravity seat*. None does. -/
inductive GHuntForcedRatio where
  /-- `160/3`, in `a2GravCoeff` (`SpectralActionA2`). -/
  | a2Ratio
  /-- `2`, in `energy_eq_half` (`BridgeLaplacian`) — inside
  the Poisson seat itself. -/
  | poissonFactor2
  /-- `2`, in the statistics fork `U_P − U_F = 2·U_P(2β)`
  (EPG weld, lane grade). -/
  | statisticsFork2
  /-- The Fresnel ratios, e.g. `25/81`
  (`AlbedoLossGapPin`). -/
  | fresnelRatios
  /-- `1 + √13`, the growth factor of `ThermalExpansionPin`. -/
  | thermalGrowth
  /-- `−1 / |V|`, the forced ratio of the two-coupling
  Poisson seat (`DialTwoRatioSeatPin`) — at `Fin 3`,
  `−1/3` (`DialTwoAncestryPin`). Folded in at the
  2026-12-01 parent integration. -/
  | poissonCouplingRatio
  deriving DecidableEq, Repr

/-- Why each forced ratio is *not* a coupling in a gravity
seat — the audit's grading of the inventory. -/
inductive GHuntRatioGrade where
  /-- It multiplies an input curvature inside an expansion
  whose governing formula is imported (the `160/3`). -/
  | expansionCoefficientImported
  /-- A pairing factor of the ordered double sum; it
  multiplies no source (the Poisson `2`). -/
  | bookkeepingFactor
  /-- It couples two statistics readings at a thermal
  seat, and by its own fence delivers nothing to the
  Einstein slot (the fork `2`). -/
  | thermalSeatNotGravity
  /-- An optical/thermal ratio, at no field-equation seat
  (the Fresnel ratios). -/
  | opticalThermalNotCoupling
  /-- A growth factor of a finite dynamics, not a coupling
  (the `1 + √13`). -/
  | dynamicsNotCoupling
  /-- It IS the coupling content of a gravity seat, forced
  by in-tree derivation with audited input-free ancestry:
  the ratio seat's `−1 / |V|` is the seat's only visible
  coupling content under its rescaling group, and no
  input mass, scale, or cutoff stands in its ancestry
  (the first ratio in this registry to grade so; folded
  in 2026-12-01, carrying the ancestry card's atom
  ruling on its face — see `GHuntSeat.ratioSeat`). -/
  | couplingInGravitySeatDerived
  deriving DecidableEq, Repr

/-- The frozen grade of each forced ratio, exactly as the
audit graded it. -/
def ghuntRatioGrade : GHuntForcedRatio → GHuntRatioGrade
  | .a2Ratio => .expansionCoefficientImported
  | .poissonFactor2 => .bookkeepingFactor
  | .statisticsFork2 => .thermalSeatNotGravity
  | .fresnelRatios => .opticalThermalNotCoupling
  | .thermalGrowth => .dynamicsNotCoupling
  | .poissonCouplingRatio => .couplingInGravitySeatDerived

/-- The K-GHUNT-* kill registry, pre-registered at the
scoping (2026-11-23). -/
inductive GHuntKill where
  /-- K-GHUNT-INPUT: every coupling-shaped coefficient at
  the audited seats traces to a chosen input. -/
  | input
  /-- K-GHUNT-SCALE: a candidate routing through an input
  mass, energy, scale, or cutoff is void as a find. -/
  | scale
  /-- K-GHUNT-IMPORT: ancestry through the Gilkey form or
  the stated expansion grades IMPORTED, not derived. -/
  | imported
  /-- K-GHUNT-DUP: owned content is cited, never re-proved
  or double-counted. -/
  | dup
  deriving DecidableEq, Repr

/-- The standing status of each registered kill at the
hunt's opening. -/
inductive GHuntKillStatus where
  /-- Priced to fire: the audit's evidence points at it,
  and G-1 fires it in proved form where the seat allows
  (K-GHUNT-INPUT). -/
  | expectedToFire
  /-- Standing, voiding any offending candidate on sight
  (K-GHUNT-SCALE). -/
  | voidOnSight
  /-- Standing as the grade any imported-ancestry
  candidate receives (K-GHUNT-IMPORT). -/
  | standingGrade
  /-- Standing as the hunt's citation discipline
  (K-GHUNT-DUP). -/
  | standingDiscipline
  deriving DecidableEq, Repr

/-- The frozen status of each kill, exactly as the
scoping pre-registered it. -/
def ghuntKillStatus : GHuntKill → GHuntKillStatus
  | .input => .expectedToFire
  | .scale => .voidOnSight
  | .imported => .standingGrade
  | .dup => .standingDiscipline

end ThetLogos
