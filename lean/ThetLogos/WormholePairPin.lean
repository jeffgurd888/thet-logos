import Mathlib.Tactic

/-!
# WormholePairPin — the bridged pair, as vocabulary (Layer 1 design pin)

Commissioned by Zero's "yes all" ruling, 2026-12-08 14:33 EST, on the
three-layer verdict of the formalization sketch (adjoint pair → corpus
callosum → equitable Cartesian vortex → periodic-table extrapolation
both ways → black hole / sun → white / black → wormhole from black hole
into a sun). This module is **Layer 1 only**: the abstract pair+bridge
logic. Layer 2 (real Lorentzian geometry) is FRONTIER, unpriced.
Layer 3 (the physical claim about the sky) is EMPIRICAL, permanently
NO CLAIM, and no declaration in any tree enrolls, supports, or refutes
it.

**GRADE CEILING, verbatim on the face: T5 DESIGN PIN · NO CLAIM ·
DIAL-INELIGIBLE · dials 1/4, dials move 0 · EXPLICITLY NOT A GRAVITY
RESULT.** This pin freezes a vocabulary — seat, bridge, pair,
circulation — as data and one pinned statement. It contains no
spacetime, no metric, no Einstein equation, no black hole, no sun. It
does not touch, feed, or cite the Dial 2 gravity seat (gate 1 of 4,
standing exactly as it stood); any presentation of this pin as a
gravity, GR, or astrophysics result fires K-WP-CAP.

**Not VortexAdjointPin.** That module already exists — vortex +
adjoint-pair vocabulary at a finite graph seat, including
`vortexGravityIdentityClaim` and its refutation. This pin is not that:
no graph, no pairing form, no vortex claim, no gravity identity. The
two must never be cited as each other (K-WP-CAP covers the drift).

**Charter.** A seat is a boundary with two flow propositions
(`inward`, `outward`). The black-hole face is `inwardOnly`
(inward ∧ ¬ outward); the sun face is `bothWays` (inward ∧ outward).
A bridge between two seats is a **supplied datum** — the
corpus-callosum point of the seeing: the pair does not give the bridge
for free, so a `WormholePair` carries its `WormholeBridge` as a field
that must be handed in. Circulation is a property of the
pair-with-bridge only: `inwardOnly` and `bothWays` are seat
predicates; `circulates` exists only at the pair.

**Degeneracy disclosure, written in advance (Brick 0 pattern).**
Declarations 6 and 9 are, at Layer 1, *vocabulary facts* —
`circulates` unfolds to field-readback, and the card's second
conjunct is `Iff.rfl`. This pin's content is the frozen vocabulary,
the bridge-as-datum discipline, and the inhabited exhibit — **not**
a theorem with mathematical, let alone physical, depth. This header
says so in those words so no citation of this pin can pretend
otherwise; K-WP-COSTUME is the kill that fires on such a citation,
and on the pin itself if declarations 7–9 land doing no work beyond
restatement.

**Pre-registered kills (scope §7, carried on the face):**
- **K-WP-SMUGGLE** — fires if the both-ways statement cannot be
  stated at Layer 1 without smuggling physical content (a metric, a
  flow field with dynamics, a time parameter, any Layer 2/3 notion).
  The Layer 1 statement is vocabulary over `Prop` fields.
- **K-WP-NAME** — fires if landing any name changes an existing
  statement's meaning (a collision the scope's grep missed). Rename
  at lane grade; never land a name that re-reads an existing
  declaration.
- **K-WP-BRIDGE** — fires if the bridge cannot remain a supplied
  datum: if the brick quietly *derives* the bridge from seat data,
  stipulates it away, or presents a `WormholePair` as connected
  without the `wormhole` field being handed in.
- **K-WP-COSTUME** — fires if the landed pin's content is the
  sketch's prose wearing Lean vocabulary: if declarations 7–9 land
  as pure restatements doing no checkable work.
- **K-WP-CAP** — fires on any statement of this pin beyond its grade
  ceiling: as a gravity result, a GR result, an astrophysics result,
  evidence for or against wormholes, black holes, or stellar
  structure; as feeding, touching, or moving any dial; or quoted
  detached from its face (finite abstract seats, `Prop`-valued flow
  fields, bridge as datum, T5, NO CLAIM).

Imports: `Mathlib.Tactic` only. This pin needs **zero corpus
imports** — the vocabulary couples to no existing seat. That is both
the cheapness and the honesty point: nothing in the corpus is cited,
so nothing in the corpus can be implied to support it.
-/

namespace ThetLogos

/-- **Declaration 1 — a seat.** A boundary and two flow
propositions. One-way-ness belongs to the *faces* (declarations
2–3), not the seat: the sun seat is both-ways, so the seat itself is
named for neither direction. -/
structure WormholeSeat (α : Type*) where
  boundary : Set α
  inward : Prop
  outward : Prop

/-- **Declaration 2 — the black-hole face.** The seat crosses
inward and does not cross outward: `s.inward ∧ ¬ s.outward`. A seat
predicate; it says nothing about any pair. -/
def WormholeSeat.inwardOnly (s : WormholeSeat α) : Prop :=
  s.inward ∧ ¬ s.outward

/-- **Declaration 3 — the sun face.** The seat crosses both ways:
`s.inward ∧ s.outward`. A seat predicate; it says nothing about any
pair. -/
def WormholeSeat.bothWays (s : WormholeSeat α) : Prop :=
  s.inward ∧ s.outward

/-- **Declaration 4 — the bridge, as a supplied datum.** A throat
set meeting each seat's boundary. The bridge is *handed in*, never
derived from the seats: the pair does not give the bridge for free
(K-WP-BRIDGE guards this discipline). -/
structure WormholeBridge (α : Type*) (s t : WormholeSeat α) where
  throat : Set α
  joins_left : (throat ∩ s.boundary).Nonempty
  joins_right : (throat ∩ t.boundary).Nonempty

/-- **Declaration 5 — the bridged pair as one system.** A sink seat,
a sun seat, and the bridge between them, carried as a field of the
pair itself: being one body is part of what a `WormholePair` *is*. -/
structure WormholePair (α : Type*) where
  sink : WormholeSeat α
  sun : WormholeSeat α
  wormhole : WormholeBridge α sink sun

/-- **Declaration 6 — the both-ways statement pin.** The bridged
system runs both ways: the sink crosses inward only, the sun crosses
both ways, and the two are one body because the bridge datum
(declaration 5's `wormhole` field) is part of what a `WormholePair`
is. Circulation is a property of the pair-with-bridge, statable of
neither seat alone.

Degeneracy disclosure (see the header): this unfolds to
field-readback. It is a vocabulary fact, frozen so no future text
can drift its meaning — not a theorem with depth. -/
def WormholePair.circulates (P : WormholePair α) : Prop :=
  P.sink.inwardOnly ∧ P.sun.bothWays

/-- **Declaration 7 — the finite exhibit.** A concrete
`WormholePair (Fin 2)`: the sink seat has boundary `{0}`, inward
`True`, outward `False`; the sun seat has boundary `{1}`, inward
`True`, outward `True`; the throat is the whole of `Fin 2`, meeting
each boundary at an explicit witness. This is the pin's one piece of
checkable content beyond vocabulary: the definitions are
*inhabited*, at a seat anyone can inspect. -/
def wormholePairExhibit : WormholePair (Fin 2) where
  sink :=
    { boundary := {0}
      inward := True
      outward := False }
  sun :=
    { boundary := {1}
      inward := True
      outward := True }
  wormhole :=
    { throat := Set.univ
      joins_left := ⟨0, by simp⟩
      joins_right := ⟨1, by simp⟩ }

/-- **Declaration 8 — the exhibit circulates.** Definitional
unfolding plus the exhibit's own fields; no search, no cited
theorem. -/
theorem wormholePairExhibit_circulates :
    wormholePairExhibit.circulates :=
  ⟨⟨trivial, not_false⟩, trivial, trivial⟩

/-- **Declaration 9 — the folded card.** The single citable object,
in the house pattern: the exhibit circulates ∧ circulation unfolds
to its seat-face conjunction at every pair (declaration 6 read back
as a theorem, so no future text can drift the def's meaning).

Degeneracy disclosure (see the header): the second conjunct is
`Iff.rfl`. The card's work is pinning, not proving. -/
theorem wormhole_pair_card :
    wormholePairExhibit.circulates
      ∧ (∀ (α : Type*) (P : WormholePair α),
          P.circulates ↔ P.sink.inwardOnly ∧ P.sun.bothWays) :=
  ⟨wormholePairExhibit_circulates, fun α P => Iff.rfl⟩

end ThetLogos
