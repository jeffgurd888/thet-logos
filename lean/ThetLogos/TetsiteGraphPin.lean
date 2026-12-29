import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import ThetLogos.TetsiteConfigurationPin

/-!
# ThetLogos.TetsiteGraphPin — Digital Physics: THE GRAPH DEFINITIONS BRICK

**Scoped under the chairs-sitting scope of record
`~/workspace/goals/thet-logos-continued-development-and-release/hidden_files/chairs-sitting-scope-2026-12-28.md`,
item B5, commissioned by Zero, 2026-12-28 04:36 EST ("recommend the chairs
and scope it"), and built on the Step 1 state brick
(`ThetLogos.TetsiteConfigurationPin`).**

## Status of the chairs — READ FIRST

The three definitions in this brick were built as **scoped proposals**
and were **RULED by Zero on 2026-12-28 (22:53 EST), all three as
recommended**, with two scope-preserving clarifications recorded
verbatim in the rulings file: (i) an island is a *nonempty*
reachability component, the islands partition the whole, and the
empty configuration has no islands; (ii) any later physical cap on
degree must arrive as a theorem or measurement at its own tier, and
the fold-then-cool process may *use* the DP-C3 operation but may not
redefine it. The rulings stand on the objects exactly as stated in
this module; the module records the objects, the rulings live in the
rulings file.

## What this brick is

Three definition groups on a `TetsiteConfiguration`'s declared adjacency
(a `SimpleGraph` on the index type, Ruling 1 — primitive, symmetric,
irreflexive, declared):

- **DP-C1 — connectivity.** `ConnectedConfig` (every site reaches every
  site, over a nonempty index type) and its complement class
  `IslandedConfig`; the *island decomposition*: every configuration's
  index type splits into reachability components (`componentSet`), any
  two of which are equal or disjoint, each internally connected, with
  the component of a site the *unique* component containing it.
- **DP-C2 — degree.** `TetsiteConfiguration.degree`: the number of
  neighbours of a site, carried as data. **No bound on degree is stated
  or imposed anywhere** — a cap would be a physical constant in disguise
  (Barrier 04 discipline); the only finiteness is the configuration's
  own `Fintype ι`, inherited, not chosen. Basic lemmas: degree zero iff
  isolated, degree positive iff a neighbour exists, agreement with
  Mathlib's `SimpleGraph.degree`, and the handshaking count.
- **DP-C3 — adjacency-change.** A *declared operation* on configurations:
  `toggleGraph` flips one link of a simple graph; `flipLink` lifts it to
  configurations; `flipSeq` applies a list of certified flips
  (`FlipStep`, each carrying its `a ≠ b` certificate). Preservation is
  proved: symmetry and irreflexivity survive every flip and every
  sequence of flips — the operation is safe by construction, because its
  output is a `SimpleGraph` whose defining fields are exactly Ruling 1's
  two properties.

## Design readings, disclosed on the face

1. **Degree is a filter count, not `neighborFinset`.** `degree` counts
   `Finset.univ.filter (fun j => C.adj.Adj i j)` over the configuration's
   finite index type, so it consumes exactly the finiteness the
   configuration already carries (`C.finite`) and no further instance.
   The bridge theorem `degree_eq_adj_degree` proves this count *equals*
   Mathlib's `SimpleGraph.degree` under the canonical neighbour-set
   fintype — the definition is the standard neighbour count, stated in
   the form this structure can carry.
2. **Handshaking is stated in ordered-pair form.** The sum of degrees
   equals the number of *ordered* adjacent pairs `(i, j)` — each
   undirected link counted once from each end. This is the classical
   handshaking count (`2 × #edges`); the ordered form is what is proved
   here, because it needs no edge-finset machinery beyond `C.finite`.
   No edge count is defined or claimed in this brick.
3. **The empty configuration is islanded, by the stated convention.**
   `ConnectedConfig` requires `Nonempty C.ι` (a zero-site state has no
   connectivity to speak of), so `IslandedConfig` — defined as its
   negation — holds of the empty configuration. Zero's 2026-12-28
   ruling adopts the convention as stated, and adds: the empty
   configuration has no islands (its `components` are the empty
   range), and every island is nonempty, as `mem_componentSet_self`
   already proves. The decomposition theorems do not depend on the
   convention.
4. **A flip certificate is data.** `FlipStep C` is the subtype of pairs
   `p : C.ι × C.ι` with `p.1 ≠ p.2`. A flip of a site against itself is
   not a suppressed side condition — it is *inexpressible* in a flip
   sequence, the same shape as C-2's proof-field discipline in Step 1.

## Pre-named kills, standing over this brick (scope B5)

- **K-DP-GEOMETRY** — no distance, coordinate, embedding, or metric
  notion enters through any definition here. Components are
  reachability classes of the declared adjacency and nothing else;
  degree is a count, not a length.
- **K-DP-DYNAMICS-SMUGGLE** — DP-C3 defines an *operation on states*
  only. There is no transition law, no time, no update rule, no claim
  that any configuration ever *becomes* another. The fold-then-cool
  process brick is a separate future brick; it will *consume*
  `flipSeq`, and any text describing `flipSeq` itself as dynamics
  before that brick lands fires this kill.
- **K-DP-AXIOM** — no new axioms are introduced by this module, under
  any circumstances.

## What this brick does NOT do

No dynamics (above), no conservation statement, no readout, no energy,
no β, no continuum statement, no interaction, no physical claim. It does not amend Ruling 1 — adjacency remains
primitive, symmetric, irreflexive, declared. (The DP chairs were ruled
on these objects by Zero on 2026-12-28; see the status note at the
head of this module.)

**Grade: finite definitions + bookkeeping theorems, built as chair
proposals and RULED as stated on 2026-12-28. NO CLAIM.
DIAL-INELIGIBLE. Dials 1/4, moved 0.**
-/

open Classical

namespace ThetLogos

/-! ## DP-C1 — Connectivity and the island decomposition (RULED 2026-12-28) -/

/-- **DP-C1, proposed definition — connected configuration.** Every site
reaches every site along the declared adjacency, and the configuration
has at least one site. (The nonemptiness clause is a disclosed
convention; see the module header, design reading 3.) -/
def ConnectedConfig {Ω : Type u} [ThetDomain Ω] [Fintype Ω]
    (C : TetsiteConfiguration Ω) : Prop :=
  Nonempty C.ι ∧ ∀ i j : C.ι, C.adj.Reachable i j

/-- **DP-C1, proposed definition — islanded configuration.** The
complementary class: a configuration that is not connected. Under the
stated convention the empty configuration is islanded. -/
def IslandedConfig {Ω : Type u} [ThetDomain Ω] [Fintype Ω]
    (C : TetsiteConfiguration Ω) : Prop :=
  ¬ ConnectedConfig C

/-- An unreachable pair of sites makes a configuration islanded: the
complementary class has the expected content, not just a negation. -/
theorem islandedConfig_of_not_reachable {Ω : Type u} [ThetDomain Ω]
    [Fintype Ω] (C : TetsiteConfiguration Ω)
    (h : ∃ i j, ¬ C.adj.Reachable i j) : IslandedConfig C := by
  obtain ⟨i, j, hij⟩ := h
  show ¬ ConnectedConfig C
  intro hconn
  exact hij (hconn.2 i j)

/-- **The island of a site**: its reachability component — the set of
sites reachable from it along the declared adjacency. Purely a
reachability class (K-DP-GEOMETRY): no distance is measured, no
coordinate assigned. -/
def componentSet {Ω : Type u} [ThetDomain Ω] [Fintype Ω]
    (C : TetsiteConfiguration Ω) (i : C.ι) : Set C.ι :=
  {j | C.adj.Reachable i j}

/-- A site lies in its own island (reachability is reflexive: the
empty walk). -/
theorem mem_componentSet_self {Ω : Type u} [ThetDomain Ω] [Fintype Ω]
    (C : TetsiteConfiguration Ω) (i : C.ι) : i ∈ componentSet C i :=
  ⟨SimpleGraph.Walk.nil⟩

/-- Two sites have the same island iff each reaches the other — stated
in its one-direction form: the islands agree iff the first site
reaches the second (reachability is symmetric, so the one direction
carries both). -/
theorem componentSet_eq_iff {Ω : Type u} [ThetDomain Ω] [Fintype Ω]
    (C : TetsiteConfiguration Ω) {i j : C.ι} :
    componentSet C i = componentSet C j ↔ C.adj.Reachable i j := by
  constructor
  · intro h
    have hj : j ∈ componentSet C i := by
      rw [h]
      exact mem_componentSet_self C j
    exact hj
  · intro hij
    ext k
    constructor
    · intro hik
      have hik' : C.adj.Reachable i k := hik
      exact hij.symm.trans hik'
    · intro hjk
      have hjk' : C.adj.Reachable j k := hjk
      exact hij.trans hjk'

/-- **The components of a configuration**: the set of its islands, as
the range of `componentSet`. -/
def components {Ω : Type u} [ThetDomain Ω] [Fintype Ω]
    (C : TetsiteConfiguration Ω) : Set (Set C.ι) :=
  Set.range (componentSet C)

/-- **Covering**: every site's island is a component, and the site lies
in it — no site is left outside the decomposition. -/
theorem componentSet_mem_components {Ω : Type u} [ThetDomain Ω]
    [Fintype Ω] (C : TetsiteConfiguration Ω) (i : C.ι) :
    componentSet C i ∈ components C ∧ i ∈ componentSet C i :=
  ⟨⟨i, rfl⟩, mem_componentSet_self C i⟩

/-- **Uniqueness of the decomposition**: any component containing a
site *is* that site's island. Together with covering and disjointness
below, this is the island decomposition: the components partition the
index type, and the partition is canonical — it is reachability's, not
a choice. -/
theorem componentSet_eq_of_mem_components {Ω : Type u} [ThetDomain Ω]
    [Fintype Ω] (C : TetsiteConfiguration Ω) {s : Set C.ι}
    (hs : s ∈ components C) {i : C.ι} (hi : i ∈ s) :
    s = componentSet C i := by
  obtain ⟨k, rfl⟩ := hs
  have hik : C.adj.Reachable k i := hi
  exact (componentSet_eq_iff C).mpr hik

/-- **Disjointness**: two islands are equal or disjoint — the
partition property of the decomposition. -/
theorem componentSet_disjoint_or_eq {Ω : Type u} [ThetDomain Ω]
    [Fintype Ω] (C : TetsiteConfiguration Ω) (i j : C.ι) :
    componentSet C i = componentSet C j ∨
      Disjoint (componentSet C i) (componentSet C j) := by
  by_cases hij : C.adj.Reachable i j
  · exact Or.inl ((componentSet_eq_iff C).mpr hij)
  · refine Or.inr ?_
    rw [Set.disjoint_left]
    intro k hik hjk
    apply hij
    have hik' : C.adj.Reachable i k := hik
    have hjk' : C.adj.Reachable j k := hjk
    exact hik'.trans hjk'.symm

/-- **Each island is internally connected**: any two sites in one
island reach each other (through the island's root, by symmetry and
transitivity of reachability). An island is a connected piece, not an
arbitrary lump. -/
theorem componentSet_internally_connected {Ω : Type u} [ThetDomain Ω]
    [Fintype Ω] (C : TetsiteConfiguration Ω) {k i j : C.ι}
    (hi : i ∈ componentSet C k) (hj : j ∈ componentSet C k) :
    C.adj.Reachable i j := by
  have hi' : C.adj.Reachable k i := hi
  have hj' : C.adj.Reachable k j := hj
  exact hi'.symm.trans hj'

/-- **The chair-legible form of DP-C1**: a configuration is connected
iff it has sites and every site's island is everything — the
decomposition collapses to one island exactly in the connected case. -/
theorem connectedConfig_iff_componentSet_univ {Ω : Type u}
    [ThetDomain Ω] [Fintype Ω] (C : TetsiteConfiguration Ω) :
    ConnectedConfig C ↔
      Nonempty C.ι ∧ ∀ i, componentSet C i = Set.univ := by
  constructor
  · rintro ⟨hne, hreach⟩
    refine ⟨hne, fun i => ?_⟩
    ext j
    have hj : j ∈ componentSet C i := hreach i j
    simp [hj]
  · rintro ⟨hne, hcomp⟩
    refine ⟨hne, fun i j => ?_⟩
    have hj : j ∈ componentSet C i := by
      rw [hcomp i]
      exact Set.mem_univ j
    exact hj

/-! ## DP-C2 — Degree (RULED 2026-12-28) -/

/-- **DP-C2, proposed definition — the degree of a site**: the number
of its neighbours in the configuration's declared adjacency, counted
over the finite index type. Carried as data; **no bound is stated or
imposed** (see the module header, design reading 1, for why the count
is a filter over `Finset.univ` rather than `neighborFinset`). -/
noncomputable def TetsiteConfiguration.degree {Ω : Type u}
    [ThetDomain Ω] [Fintype Ω] (C : TetsiteConfiguration Ω) (i : C.ι) :
    ℕ :=
  letI := C.finite
  (Finset.univ.filter (fun j => C.adj.Adj i j)).card

/-- Degree zero iff the site is isolated — no neighbours at all. -/
theorem TetsiteConfiguration.degree_eq_zero_iff {Ω : Type u}
    [ThetDomain Ω] [Fintype Ω] (C : TetsiteConfiguration Ω) (i : C.ι) :
    C.degree i = 0 ↔ ∀ j, ¬ C.adj.Adj i j := by
  letI := C.finite
  simp [TetsiteConfiguration.degree, Finset.filter_eq_empty_iff]

/-- Degree positive iff the site has a neighbour. -/
theorem TetsiteConfiguration.degree_pos_iff {Ω : Type u} [ThetDomain Ω]
    [Fintype Ω] (C : TetsiteConfiguration Ω) (i : C.ι) :
    0 < C.degree i ↔ ∃ j, C.adj.Adj i j := by
  letI := C.finite
  simp [TetsiteConfiguration.degree, Finset.card_pos, Finset.Nonempty]

/-- **The bridge to Mathlib's degree**: the proposed `degree` equals
`SimpleGraph.degree` of the configuration's adjacency, under the
canonical fintype on the neighbour set. The proposal is the standard
neighbour count, not a new notion wearing its name. -/
theorem TetsiteConfiguration.degree_eq_adj_degree {Ω : Type u}
    [ThetDomain Ω] [Fintype Ω] (C : TetsiteConfiguration Ω) (i : C.ι) :
    C.degree i =
      (letI := C.finite
       letI : Fintype (C.adj.neighborSet i) := (Set.toFinite _).fintype
       C.adj.degree i) := by
  classical
  letI := C.finite
  letI : Fintype (C.adj.neighborSet i) := (Set.toFinite _).fintype
  have hdeg : C.degree i =
      (Finset.univ.filter (fun j => C.adj.Adj i j)).card := rfl
  rw [hdeg, SimpleGraph.degree, SimpleGraph.neighborFinset,
    Set.toFinset_card, Fintype.card_subtype]
  simp only [SimpleGraph.mem_neighborSet]

/-- **Handshaking, ordered-pair form**: the sum of the degrees over
all sites equals the number of ordered adjacent pairs — every link
counted once from each of its two ends. This is the classical
handshaking count; see the module header, design reading 2. -/
theorem TetsiteConfiguration.sum_degrees_eq_card_ordered_adj
    {Ω : Type u} [ThetDomain Ω] [Fintype Ω]
    (C : TetsiteConfiguration Ω) :
    (letI := C.finite; ∑ i, C.degree i) =
      (letI := C.finite;
        (Finset.univ.filter (fun p : C.ι × C.ι => C.adj.Adj p.1 p.2)).card) := by
  classical
  letI := C.finite
  rw [Finset.card_filter]
  simp_rw [TetsiteConfiguration.degree, Finset.card_filter]
  rw [← Finset.sum_product']
  simp [Finset.univ_product_univ]

/-! ## DP-C3 — Adjacency-change as a declared operation (RULED 2026-12-28)

An operation on states only (K-DP-DYNAMICS-SMUGGLE): nothing here says
any configuration ever becomes another. -/

/-- **Toggle one link of a simple graph**: the graph whose adjacency
agrees with `G` everywhere except at the unordered pair `{a, b}`, where
it is negated. Defined by the XOR of "was adjacent" with "is the
toggled pair" — a propositional definition, no decidability, no
geometry (K-DP-GEOMETRY). Symmetry and irreflexivity are *proved into
the construction*: the output is a `SimpleGraph`, so Ruling 1's two
properties hold of it by the type. -/
def toggleGraph {V : Type u} (G : SimpleGraph V) {a b : V} (h : a ≠ b) :
    SimpleGraph V where
  Adj i j := (G.Adj i j ∧ ¬ ((i = a ∧ j = b) ∨ (i = b ∧ j = a))) ∨
    (¬ G.Adj i j ∧ ((i = a ∧ j = b) ∨ (i = b ∧ j = a)))
  symm := ⟨fun i j hij => by
    have hswap : ((j = a ∧ i = b) ∨ (j = b ∧ i = a)) ↔
        ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) := by
      constructor <;> rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    rcases hij with ⟨hadj, hc⟩ | ⟨hnadj, hc⟩
    · exact Or.inl ⟨hadj.symm, fun hh => hc (hswap.mp hh)⟩
    · exact Or.inr ⟨fun hh => hnadj hh.symm, hswap.mpr hc⟩⟩
  loopless := ⟨fun i hi => by
    have hc : ¬ ((i = a ∧ i = b) ∨ (i = b ∧ i = a)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h (h1.symm.trans h2)
      · exact h (h2.symm.trans h1)
    rcases hi with ⟨hadj, -⟩ | ⟨-, hc'⟩
    · exact G.loopless.irrefl i hadj
    · exact hc hc'⟩

/-- **The flip flips**: at the toggled pair itself, adjacency is
exactly negated. -/
theorem toggleGraph_adj_ab {V : Type u} (G : SimpleGraph V) {a b : V}
    (h : a ≠ b) : (toggleGraph G h).Adj a b ↔ ¬ G.Adj a b := by
  have hc : (a = a ∧ b = b) ∨ (a = b ∧ b = a) := Or.inl ⟨rfl, rfl⟩
  constructor
  · rintro (⟨-, hnc⟩ | ⟨hnadj, -⟩)
    · exact absurd hc hnc
    · exact hnadj
  · intro hnadj
    exact Or.inr ⟨hnadj, hc⟩

/-- **The flip is local**: away from the toggled pair, adjacency is
unchanged. -/
theorem toggleGraph_adj_of_ne {V : Type u} (G : SimpleGraph V)
    {a b : V} (h : a ≠ b) {i j : V}
    (hc : ¬ ((i = a ∧ j = b) ∨ (i = b ∧ j = a))) :
    (toggleGraph G h).Adj i j ↔ G.Adj i j := by
  constructor
  · rintro (⟨hadj, -⟩ | ⟨-, hc'⟩)
    · exact hadj
    · exact absurd hc' hc
  · intro hadj
    exact Or.inl ⟨hadj, hc⟩

/-- **Toggling twice restores the graph**: the flip is an involution
on graphs. -/
theorem toggleGraph_involutive {V : Type u} (G : SimpleGraph V)
    {a b : V} (h : a ≠ b) : toggleGraph (toggleGraph G h) h = G := by
  ext i j
  simp only [toggleGraph]
  tauto

/-- **DP-C3, proposed operation — flip one link of a configuration**:
the configuration with the same sites over the same index type, and
the toggled adjacency. Sites, index type, and finiteness are untouched
by construction. -/
def TetsiteConfiguration.flipLink {Ω : Type u} [ThetDomain Ω]
    [Fintype Ω] (C : TetsiteConfiguration Ω) {a b : C.ι} (h : a ≠ b) :
    TetsiteConfiguration Ω where
  ι := C.ι
  finite := C.finite
  site := C.site
  adj := toggleGraph C.adj h

/-- The flipped configuration's adjacency is the toggled graph, by
definition. -/
theorem TetsiteConfiguration.flipLink_adj {Ω : Type u} [ThetDomain Ω]
    [Fintype Ω] (C : TetsiteConfiguration Ω) {a b : C.ι} (h : a ≠ b) :
    (C.flipLink h).adj = toggleGraph C.adj h :=
  rfl

/-- At the flipped link, the configuration's adjacency is negated. -/
theorem TetsiteConfiguration.flipLink_adj_ab {Ω : Type u} [ThetDomain Ω]
    [Fintype Ω] (C : TetsiteConfiguration Ω) {a b : C.ι} (h : a ≠ b) :
    (C.flipLink h).adj.Adj a b ↔ ¬ C.adj.Adj a b :=
  toggleGraph_adj_ab C.adj h

/-- **Preservation, symmetry**: after a flip, adjacency is still
symmetric — Ruling 1's first property survives the operation. (The
content is the construction: the output adjacency is a
`SimpleGraph`'s, and this theorem is its projection, in the Step 1
style.) -/
theorem TetsiteConfiguration.flipLink_adj_symm {Ω : Type u}
    [ThetDomain Ω] [Fintype Ω] (C : TetsiteConfiguration Ω) {a b : C.ι}
    (h : a ≠ b) {i j : C.ι} (hij : (C.flipLink h).adj.Adj i j) :
    (C.flipLink h).adj.Adj j i :=
  hij.symm

/-- **Preservation, irreflexivity**: after a flip, no site is its own
neighbour — Ruling 1's second property survives the operation. -/
theorem TetsiteConfiguration.flipLink_adj_irrefl {Ω : Type u}
    [ThetDomain Ω] [Fintype Ω] (C : TetsiteConfiguration Ω) {a b : C.ι}
    (h : a ≠ b) (i : C.ι) : ¬ (C.flipLink h).adj.Adj i i :=
  (C.flipLink h).adj.loopless.irrefl i

/-- **A certified flip step**: a pair of sites of the configuration,
carrying its own proof that the two are distinct. A self-flip is
inexpressible as a step (design reading 4). -/
def FlipStep {Ω : Type u} [ThetDomain Ω] [Fintype Ω]
    (C : TetsiteConfiguration Ω) : Type :=
  { p : C.ι × C.ι // p.1 ≠ p.2 }

/-- Apply a list of certified flips to a graph, in order. (The graph
is the recursion's carrier because it is the only thing that changes;
the index type is fixed throughout.) -/
def applyFlips {V : Type u} (G : SimpleGraph V) :
    List { p : V × V // p.1 ≠ p.2 } → SimpleGraph V
  | [] => G
  | s :: rest => applyFlips (toggleGraph G s.2) rest

/-- **DP-C3, proposed operation — a sequence of flips**: the
configuration with the same sites over the same index type, and the
adjacency after applying the flips in list order. An operation on
states, nothing more (K-DP-DYNAMICS-SMUGGLE). -/
def TetsiteConfiguration.flipSeq {Ω : Type u} [ThetDomain Ω]
    [Fintype Ω] (C : TetsiteConfiguration Ω) (l : List (FlipStep C)) :
    TetsiteConfiguration Ω where
  ι := C.ι
  finite := C.finite
  site := C.site
  adj := applyFlips C.adj l

/-- The empty sequence changes nothing. -/
theorem TetsiteConfiguration.flipSeq_nil {Ω : Type u} [ThetDomain Ω]
    [Fintype Ω] (C : TetsiteConfiguration Ω) : C.flipSeq [] = C :=
  rfl

/-- **Preservation under sequences**: after any sequence of certified
flips, adjacency is still symmetric and still irreflexive — Ruling 1
survives the whole operation, not just one step. -/
theorem TetsiteConfiguration.flipSeq_adj_symm_irrefl {Ω : Type u}
    [ThetDomain Ω] [Fintype Ω] (C : TetsiteConfiguration Ω) :
    (∀ (l : List (FlipStep C)) {i j : C.ι},
      (C.flipSeq l).adj.Adj i j → (C.flipSeq l).adj.Adj j i) ∧
    (∀ (l : List (FlipStep C)) (i : C.ι),
      ¬ (C.flipSeq l).adj.Adj i i) :=
  ⟨fun _ _ _ hij => hij.symm,
   fun l i hi => (C.flipSeq l).adj.loopless.irrefl i hi⟩

end ThetLogos
