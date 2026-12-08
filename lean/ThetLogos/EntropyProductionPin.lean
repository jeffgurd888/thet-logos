import Mathlib.Tactic
import ThetLogos.FiniteEntropy

/-!
# ThetLogos.EntropyProductionPin — the Gibbs layer's adopted primitive, pinned (Brick SL-1, lane grade)

Commissioned by Zero, 2026-12-06: the first formalization brick
under the **Second-Law Layer Ruling** (Zero, adopted 2026-12-06
13:33 EST; fired 13:34 EST; ruling file
`~/workspace/your_files/second-law-layer-ruling-2026-12-06.md`).
Lane-grade bank only; the census of record is not moved by
this pin.

**LAYER-SCOPED · STATEMENT PIN, NOT A THEOREM · DIAL-INELIGIBLE ·
NO CLAIM.**

## The ruling this brick stands under

The ruling, in its own clauses: (1) within the thermodynamic
layer — the Gibbs/KMS bridge layer — the second law is that
layer's single primitive; (2) this is FENCED AGAINST the
2026-11-26 root ruling — the root does not move, the adjoint
pair (generation ⇄ identity) remains the corpus's single
primitive, and the second law's primitivity is layer-scoped
only; (3) the OPERATIVE STATEMENT is **entropy production
≥ 0**; (4) entropy non-decrease is a COROLLARY of the
operative statement (where production integrates over an
isolated evolution), never a synonym for it; (5) no other
historical form of the second law is adopted by the ruling,
and none is stated, used as a synonym, or invoked as a
motivation anywhere in this module — the operative statement
below is the module's only second-law content.

## Survey of the layer's vocabulary (what exists, what does not)

Reused, as-is: `FiniteEntropy.entropyW` — the tree's entropy,
weight form (`FiniteEntropy` registers the list/weight form
only; no density-form entropy exists in the tree, and none is
introduced here) — and `FiniteEntropy.IsProbWeight`, the
probability-weight predicate. The Gibbs/KMS apparatus itself
(`KMSBridge.gibbsState`, `KMSBridge.KMSCondition`,
`GibbsSpan.densityFlow`) is the layer this pin governs; it is
cited, not redefined.

What the layer does NOT have: a process notion. The layer's
one built evolution is `GibbsSpan.densityFlow` — closed
unitary flow of a density under its own Hamiltonian — and
`StationaryMovingPin` records on its face that channel
content is unstatable in the layer until MT-1 exists. A
closed unitary flow is not a process notion sufficient to
define production against: production is a statement about
evolutions in general, not about the one flow the layer
happens to build. This brick therefore defines the MINIMAL
abstract process interface the definition needs
(declaration 1) and says so here: the interface is abstract,
endpoint-form, and carries its cumulative entropy flow as
data, because production cannot be formed from endpoint
states alone — an entropy *change* is not an entropy
*production*, and the difference between them is exactly the
flow term. No physical interpretation of the flow datum is
asserted beyond its role in declaration 2's definition.

## Precision of vocabulary

In this module, "entropy production" refers to
`entropyProduction` (declaration 2) and to nothing else.
"Entropy" unqualified refers to `FiniteEntropy.entropyW`.
The sign convention is on declaration 3's face: production =
system entropy change − entropy flow into the system.

## The pre-registered kills, on the face

- **K-SL-ROOT** — fires on any text presenting this pin's
  primitive as the corpus's root primitive, or as displacing
  the adjoint pair: the ruling fences it to the Gibbs/KMS
  layer, and the fence is part of the pin.
- **K-SL-SYNONYM** — fires on any text presenting entropy
  non-decrease (declaration 5's shape) as a synonym,
  restatement, or equivalent form of the operative statement
  (declaration 4): under the ruling it is a corollary,
  downstream via the flow step, and the two pins are
  different statements about different process classes.
- **K-SL-PROOF-LAUNDER** — fires on any citation of
  declaration 4 or declaration 5 as proved content: both are
  statement pins in the frozen-Prop shape (the GTSB-0 /
  Koide / D3-0 convention) — STATEMENT ONLY, not asserted,
  not proved, not enrolled. The one proved declaration in
  this module is declaration 6, a definitional identity.

**Grade if landed:** lane-grade T2 interface definitions +
a T5 frozen operative statement (the layer's adopted
primitive) + a T5 frozen corollary shape + one elementary T1
definitional lemma. **Dials move 0 under every outcome; the
census of record is untouched until a parent integration.**
-/

namespace ThetLogos

/-- **A process of the Gibbs layer, minimal abstract
interface** (declaration 1 of Brick SL-1): a process is
recorded by its endpoint states — probability weights in the
tree's weight form (`FiniteEntropy.IsProbWeight`) — together
with one real datum, `entropyFlow`: the cumulative entropy
flow into the system over the process, carried as interface
data (the layer has no process/channel vocabulary of its
own; see the module header). Path structure beyond the
endpoints and the flow datum is not represented. -/
structure GibbsProcess (ι : Type*) [Fintype ι] where
  /-- The process's initial state, a probability weight. -/
  initial : ι → ℝ
  /-- The process's final state, a probability weight. -/
  final : ι → ℝ
  /-- The cumulative entropy flow into the system over the
  process, as interface data. -/
  entropyFlow : ℝ
  /-- The initial state is a probability weight. -/
  initial_prob : IsProbWeight initial
  /-- The final state is a probability weight. -/
  final_prob : IsProbWeight final

/-- **Entropy production** (declaration 2 of Brick SL-1):
THE production quantity σ of the Second-Law Layer Ruling,
for a process `P` of the Gibbs layer:

`entropyProduction P = entropyW P.final − entropyW P.initial
  − P.entropyFlow`

— the system's entropy change minus the entropy flow into
the system. "Entropy production" in this module refers to
this quantity and nothing else. A definition (T2): it
asserts no sign and no bound. -/
noncomputable def entropyProduction {ι : Type*} [Fintype ι]
    (P : GibbsProcess ι) : ℝ :=
  entropyW P.final - entropyW P.initial - P.entropyFlow

/-- **Isolated process** (declaration 3 of Brick SL-1): a
process whose cumulative entropy flow vanishes — no entropy
flows into or out of the system over the process. -/
def IsIsolatedProcess {ι : Type*} [Fintype ι]
    (P : GibbsProcess ι) : Prop :=
  P.entropyFlow = 0

/-- **The operative statement, pinned** (declaration 4 of
Brick SL-1): **entropy production ≥ 0** — for every process
of the Gibbs layer, `0 ≤ entropyProduction P`.

This is the ADOPTED PRIMITIVE of the thermodynamic
(Gibbs/KMS) layer under the Second-Law Layer Ruling (Zero,
2026-12-06), layer-scoped and fenced against the 2026-11-26
root ruling as the module header records. It stands here as
a statement pin in the frozen-Prop shape (the GTSB-0 /
Koide / D3-0 convention):

STATEMENT ONLY — not asserted, not proved, not enrolled.
Later discharge, if any is ever attempted, is measured
against this text, not a paraphrase. -/
def secondLawLayerPrimitive : Prop :=
  ∀ {ι : Type*} [Fintype ι] (P : GibbsProcess ι),
    0 ≤ entropyProduction P

/-- **The corollary's shape, pinned as a target**
(declaration 5 of Brick SL-1): entropy non-decrease for an
isolated evolution — for every isolated process `P`,
`entropyW P.initial ≤ entropyW P.final`.

Under ruling clause 4 this shape is DOWNSTREAM of the
operative statement (declaration 4): given the operative
statement, an isolated process has production equal to its
entropy change — declaration 6 exhibits exactly that step —
so non-decrease follows. It is pinned here as a TARGET
SHAPE ONLY: NOT proved in this module, and NOT equivalent
to declaration 4 (it quantifies only over isolated
processes and concludes only about endpoint entropies). Any
future derivation of this shape must exhibit the flow step,
per the ruling; presenting it as a synonym or restatement
of the operative statement fires K-SL-SYNONYM. -/
def entropyNondecreaseIsolated : Prop :=
  ∀ {ι : Type*} [Fintype ι] (P : GibbsProcess ι),
    IsIsolatedProcess P → entropyW P.initial ≤ entropyW P.final

/-- **The flow step, exhibited** (declaration 6 of Brick
SL-1): for an isolated process, entropy production IS the
endpoint entropy change — the definitional identity by
which the corollary's shape (declaration 5) hangs from the
operative statement (declaration 4). The one proved
declaration of this brick; it proves neither pin. -/
theorem entropyProduction_of_isolated {ι : Type*} [Fintype ι]
    (P : GibbsProcess ι) (h : IsIsolatedProcess P) :
    entropyProduction P = entropyW P.final - entropyW P.initial := by
  have h0 : P.entropyFlow = 0 := h
  simp only [entropyProduction, h0, sub_zero]

end ThetLogos
