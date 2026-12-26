import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Basic
import ThetLogos.TetPrimitivePin
import ThetLogos.PerfectPrimitivePP2Pin
import ThetLogos.TstChargeSeparatedStringPin
import ThetLogos.FiniteEntropy

/-!
# ThetLogos.TetsiteConfigurationPin — Digital Physics Step 1: THE STATE BRICK

**Fired by Zero, 2026-12-25 00:59 EST ("Fire the Step 1 build"), under the
scope of record
`~/workspace/goals/thet-logos-continued-development-and-release/hidden_files/digital-physics-step1-scope-2026-12-25.md`
and the build charter
`~/workspace/your_files/digital-physics-tetsite-build-charter-2026-12-25.md`.
Working label (final naming is Zero's hand, per the string pins' standing
fence).**

## What this brick is

The *state* vocabulary of the digital-physics build, and nothing else:

- a `Tetsite` — one Tet seat carrying an adjoint pair, a sign split, and a
  thermal weight (Ruling 0, Zero, 2026-12-24 22:51 EST: "a site is exactly
  one Tet seat carrying an adjoint pair, a sign split, and a thermal
  weight");
- a `TetsiteConfiguration` — finitely many Tetsites together with an
  explicitly declared adjacency relation satisfying Ruling 1 (Zero,
  2026-12-25 00:51 EST: adjacency is primitive, symmetric, irreflexive,
  declared as part of the configuration, never derived from the carriers,
  implying no geometry, distance, coordinates, background space, or global
  clock).

The brick proves only bookkeeping: configurations exist (empty, singleton,
and one worked exhibition at the Bool seat), adjacency is symmetric and
irreflexive *by construction* (it is a Mathlib `SimpleGraph` field, whose
defining fields are exactly Ruling 1's two properties), and "site-local"
is given a formal definition whose compiled fence is `Tetsite.ext` — a
Tetsite has exactly four carriers and no fifth field exists to disagree
on.

## The chairs, as ruled (Zero, 2026-12-25 00:59 EST)

- **C-1 (uniform Ω):** one domain per configuration; every site is a
  `Tetsite Ω` over the configuration's single `Ω`.
- **C-2 (pair seat, option (a)):** the pair carrier is `ThetPair` **plus**
  the proof field `IsAdjointThetPair pair`. A bare `ThetPair` is NOT
  carried: `PerfectPrimitivePP2Pin.bare_thetPair_not_adjoint` is the
  standing in-tree refutation (K-STEP1-BARE-PAIR).
- **C-3 (default, unruled):** both-signs attainment is NOT required of a
  site. The carrier is the split itself — a local charge function with
  its `chargeSign` partition at the state's own zero — not the
  attained-witness state `ChargeSeparatedState`, which would smuggle a
  both-signs requirement into every Tetsite.
- **C-4 (weight shape, option (i)):** the thermal weight is a normalized
  probability weight in the tree's own weight form
  (`FiniteEntropy.IsProbWeight`), carried as data plus its proof field.

## Two design readings, disclosed on the face

1. **The local carrier is `Ω`.** Both the sign split and the thermal
   weight live over "the site's local carrier" (scope §2.3/§2.4); the
   only carrier a Tetsite has is its seat's domain, so the charge
   function and the weight are functions on `Ω`, and `Tetsite` carries a
   `[Fintype Ω]` parameter so `IsProbWeight` is defined. Every seat the
   corpus exhibits (Bool, the finite matrix carriers) is finite; the
   digital-physics build is finite by charter. No carrier beyond `Ω` is
   introduced — a separate local-carrier field would be a fifth
   ingredient at the site (K-STEP1-FIFTH).
2. **`SiteLocal` assembly is uniform in the site.** Scope §3 sketches a
   pointwise family `∀ i, Tetsite Ω → β`; the inventory's own theorem
   (§5.8 — a site-local datum's value at a site depends only on that
   site) is *false* for an index-indexed family (the family could read
   the index), so `SiteLocal` is defined with a single assembly function
   `f : Tetsite Ω → β` applied site by site. That is the strongest form
   under which the scoped theorem is true, and it is the form banked
   here; the deviation from the §3 sketch is this sentence, on the face.

## Pre-named kills, standing over this brick (scope §6)

- **K-STEP1-FIFTH** — any fifth field in `Tetsite`, or any configuration
  field beyond sites + declared adjacency, kills the design.
  `Tetsite.ext` is the standing compiled watch.
- **K-STEP1-DERIVED-ADJ** — adjacency is a `SimpleGraph ι` field, declared
  data independent of the carriers; nothing in this module computes it
  from carriers.
- **K-STEP1-THRESHOLD** — no chosen threshold, cutoff, or tuned constant
  anywhere: the split is `chargeSign`, at the state's own zero; the
  weight is normalized by its defining property, not by a constant.
- **K-STEP1-GLOBAL** — no global frame, coordinate system, lattice,
  background space, or clock field anywhere in the brick.
- **K-STEP1-BARE-PAIR** — see C-2 above.
- **K-STEP1-VACUOUS** — the exhibition (`tetsiteBool`, §"The exhibition")
  is load-bearing: it proves `Nonempty (Tetsite Bool)` by construction,
  consuming no new axioms. **No new axioms are introduced by this
  module, for any carrier, under any circumstances.**

## Open chairs carried, not decided (scope §7)

Connectivity (nothing imposed, nothing forbidden), degree bounds (none
declared; finiteness of degree is a consequence of `Fintype ι`, not an
imposed bound), and adjacency change under update (this brick has no
updates at all; the structure neither freezes `adj` nor transitions it)
are all carried open exactly as scoped.

## What this brick does NOT do (scope §9)

No update rule, no conservation statement, no time, no persistence, no
readout, no continuum statement, no interaction, no physical claim.

**Grade: finite definitions + bookkeeping theorems. NO CLAIM.
DIAL-INELIGIBLE (a state vocabulary moves no dial). Dials 1/4, moved 0.**
-/

namespace ThetLogos

/-- **The Tetsite** (Ruling 0): one Tet seat carrying an adjoint pair, a
sign split, and a thermal weight — exactly four carriers, no fifth field
(K-STEP1-FIFTH; `Tetsite.ext` below is the compiled watch).

The carriers, as ruled (Zero, 2026-12-25 00:59 EST):
- `seat` — the Tet seat itself, `TetSeat Ω` (C-1: the domain `Ω` is the
  configuration's one domain);
- `pair` + `pair_adjoint` — the primitive pair `ThetPair` carrying its
  adjointness as a proof field (C-2 option (a); a bare pair is refuted
  in-tree by `bare_thetPair_not_adjoint`);
- `charge` — the sign split's carrier: a local charge function on the
  site's local carrier `Ω`; the split itself is its `chargeSign`
  partition (`Tetsite.signSplit`), taken at the state's own zero, no
  threshold (K-STEP1-THRESHOLD), and with no both-signs-attainment
  requirement (C-3 default);
- `weight` + `weight_prob` — the thermal weight: a normalized
  probability weight over `Ω` in the tree's weight form (C-4 option
  (i)), the property carried as a proof field. -/
structure Tetsite (Ω : Type u) [ThetDomain Ω] [Fintype Ω] where
  /-- The Tet seat: the local structural identity. -/
  seat : TetSeat Ω
  /-- The paired algebraic structure: the primitive pair. -/
  pair : ThetPair
  /-- Adjointness of the pair, carried as data (proof field): the pair
  is an *adjoint* pair, not a bare one. -/
  pair_adjoint : IsAdjointThetPair pair
  /-- The local charge function on the site's carrier; its `chargeSign`
  partition is the site's sign split. -/
  charge : Ω → ℝ
  /-- The local thermal structure: a weight function on the site's
  carrier. -/
  weight : Ω → ℝ
  /-- The weight is a normalized probability weight (C-4 (i)). -/
  weight_prob : IsProbWeight weight

/-- **The sign split of a Tetsite**: the `chargeSign` partition of its
local charge function — `1` where the charge is positive, `-1` where
negative, `0` at the site's own zero. Derived from the `charge` carrier;
no threshold is chosen anywhere in it. -/
noncomputable def Tetsite.signSplit {Ω : Type u} [ThetDomain Ω] [Fintype Ω]
    (t : Tetsite Ω) : Ω → ℤ :=
  chargeSign t.charge

/-- **Extensionality — the fence-generator in compiled form** (Ruling 0,
consequence 5): two Tetsites agreeing on the four carriers are equal.
The structure has no fifth field for a construction to secretly read;
the two proof fields (`pair_adjoint`, `weight_prob`) are propositions
and are discharged by proof irrelevance. -/
theorem Tetsite.ext {Ω : Type u} [ThetDomain Ω] [Fintype Ω]
    {a b : Tetsite Ω}
    (hseat : a.seat = b.seat) (hpair : a.pair = b.pair)
    (hcharge : a.charge = b.charge) (hweight : a.weight = b.weight) :
    a = b := by
  cases a
  cases b
  simp_all

/-- **A configuration of Tetsites** (Step 1's state): a finite labeled
family of Tetsites over one domain `Ω` (C-1), together with the
adjacency relation declared as part of the configuration (Ruling 1).

Adjacency is a `SimpleGraph ι` field: declared data, independent of the
carriers (K-STEP1-DERIVED-ADJ), carrying no geometry, distance,
coordinates, background, or clock (K-STEP1-GLOBAL). Its symmetry and
irreflexivity are `SimpleGraph`'s own defining fields — Ruling 1's two
declared properties hold *by construction* (see `adj_symm` / `adj_irrefl`
below). Sites are a labeled family, not a `Finset` of sites: `Tetsite`
contains functions and proof fields and has no `DecidableEq` (scope
D-1). -/
structure TetsiteConfiguration (Ω : Type u) [ThetDomain Ω] [Fintype Ω] where
  /-- The site index type: the configuration's labels. -/
  ι : Type
  /-- Finiteness of the index type, carried as data: a configuration
  has finitely many Tetsites (the charter's finiteness). -/
  finite : Fintype ι
  /-- The sites themselves, as a labeled finite family. -/
  site : ι → Tetsite Ω
  /-- The declared adjacency relation (Ruling 1): a simple graph on the
  index type — symmetric and irreflexive by construction. -/
  adj : SimpleGraph ι

/-- **Site-locality** (the charter's fence-generator, consequence 5,
given its Step-1 form): a datum `d` on a configuration is site-local
iff it is assembled from a *single* function of one Tetsite, applied
site by site — no cross-site input, no index input. (Uniform assembly;
see the module header, design reading 2.) Cross-site data is a
different, unnamed-here species; anything stronger is Step 2+
territory and is not claimed here. -/
def SiteLocal {Ω : Type u} [ThetDomain Ω] [Fintype Ω] {β : Type v}
    (C : TetsiteConfiguration Ω) (d : C.ι → β) : Prop :=
  ∃ f : Tetsite Ω → β, ∀ i, d i = f (C.site i)

/-- **The assembling direction:** any datum assembled pointwise from a
single function of a Tetsite is site-local, by definition. -/
theorem siteLocal_of_pointwise {Ω : Type u} [ThetDomain Ω] [Fintype Ω]
    {β : Type v} (C : TetsiteConfiguration Ω) (f : Tetsite Ω → β) :
    SiteLocal C (fun i => f (C.site i)) :=
  ⟨f, fun _ => rfl⟩

/-- **The fence's content:** a site-local datum's value at a site
depends only on that site — two indices carrying the *same* Tetsite
receive the same value from every site-local datum. -/
theorem siteLocal_apply_eq {Ω : Type u} [ThetDomain Ω] [Fintype Ω]
    {β : Type v} {C : TetsiteConfiguration Ω} {d : C.ι → β}
    (h : SiteLocal C d) {i j : C.ι} (hij : C.site i = C.site j) :
    d i = d j := by
  obtain ⟨f, hf⟩ := h
  rw [hf i, hf j, hij]

/-- The same fence read through the four carriers: if two sites agree
on all four carriers, they are the same Tetsite (`Tetsite.ext`), so
every site-local datum agrees on them. This is Ruling 0's consequence
5 as a theorem: nothing site-local can read a fifth ingredient, because
there is none. -/
theorem siteLocal_apply_eq_of_carriers {Ω : Type u} [ThetDomain Ω]
    [Fintype Ω] {β : Type v} {C : TetsiteConfiguration Ω}
    {d : C.ι → β} (h : SiteLocal C d) {i j : C.ι}
    (hseat : (C.site i).seat = (C.site j).seat)
    (hpair : (C.site i).pair = (C.site j).pair)
    (hcharge : (C.site i).charge = (C.site j).charge)
    (hweight : (C.site i).weight = (C.site j).weight) :
    d i = d j :=
  siteLocal_apply_eq h (Tetsite.ext hseat hpair hcharge hweight)

/-- **Adjacency is symmetric, by construction** (Ruling 1): the
projection of the configuration's `SimpleGraph` symmetry field. -/
theorem TetsiteConfiguration.adj_symm {Ω : Type u} [ThetDomain Ω]
    [Fintype Ω] (C : TetsiteConfiguration Ω) {i j : C.ι}
    (h : C.adj.Adj i j) : C.adj.Adj j i :=
  h.symm

/-- **Adjacency is irreflexive, by construction** (Ruling 1): no site
is its own neighbor — the projection of the configuration's
`SimpleGraph` looplessness. -/
theorem TetsiteConfiguration.adj_irrefl {Ω : Type u} [ThetDomain Ω]
    [Fintype Ω] (C : TetsiteConfiguration Ω) (i : C.ι) :
    ¬ C.adj.Adj i i :=
  C.adj.loopless.irrefl i

/-- **The empty configuration**: no sites, no adjacency. It exists over
any domain, with no Tetsite needed — the definitions do not
accidentally require a site. -/
def TetsiteConfiguration.empty (Ω : Type u) [ThetDomain Ω] [Fintype Ω] :
    TetsiteConfiguration Ω where
  ι := Fin 0
  finite := Fin.fintype 0
  site := fun i => i.elim0
  adj := ⊥

/-- **The empty configuration exists** (sanity): the state vocabulary
has a lawful zero-site state. -/
theorem tetsiteConfiguration_empty_exists (Ω : Type u) [ThetDomain Ω]
    [Fintype Ω] : Nonempty (TetsiteConfiguration Ω) :=
  ⟨TetsiteConfiguration.empty Ω⟩

/-- **The singleton configuration**: one Tetsite, and no adjacency —
on a one-element index type the only simple graph is `⊥`, by
irreflexivity alone (see `singleton_adj_eq_bot`). -/
def TetsiteConfiguration.singleton {Ω : Type u} [ThetDomain Ω]
    [Fintype Ω] (t : Tetsite Ω) : TetsiteConfiguration Ω where
  ι := Fin 1
  finite := Fin.fintype 1
  site := fun _ => t
  adj := ⊥

/-- **A lone Tetsite has no neighbors**: the singleton configuration's
adjacency is `⊥`. Stated as the configuration's own fact; its content
is Ruling 1's irreflexivity — a single site cannot be adjacent to
itself, and there is no other site. -/
theorem TetsiteConfiguration.singleton_adj_eq_bot {Ω : Type u}
    [ThetDomain Ω] [Fintype Ω] (t : Tetsite Ω) :
    (TetsiteConfiguration.singleton t).adj = ⊥ :=
  rfl

/-- **The singleton configuration exists** (sanity), given one
Tetsite. -/
theorem tetsiteConfiguration_singleton_exists {Ω : Type u}
    [ThetDomain Ω] [Fintype Ω] (t : Tetsite Ω) :
    Nonempty (TetsiteConfiguration Ω) :=
  ⟨TetsiteConfiguration.singleton t⟩

/-- **Conditional existence, in its honest form** (the
`tetSeat_empty_interaction` honesty): over any domain where a Tetsite
exists, configurations of every finite cardinality exist — the constant
family at the exhibited Tetsite, with empty adjacency. Existence is
conditional on the domain, never asserted absolutely: inhabitation is
per-instance in this corpus. -/
theorem tetsiteConfiguration_of_nonempty {Ω : Type u} [ThetDomain Ω]
    [Fintype Ω] (h : Nonempty (Tetsite Ω)) (ι : Type) [Fintype ι] :
    Nonempty (TetsiteConfiguration Ω) :=
  ⟨{ ι := ι
     finite := inferInstance
     site := fun _ => Classical.choice h
     adj := ⊥ }⟩

/-! ## The exhibition (load-bearing — K-STEP1-VACUOUS)

One fully explicit Tetsite at the named Bool seat, proving the
vocabulary is inhabited by construction and consuming no axioms
beyond the standard three. Without this, the brick would be an
uninhabited vocabulary and would die by its own kill. -/

/-- **The exhibited Tetsite at the Bool seat.** Seat: the Bool
witness's seat (`tetSeat_bool_inhabited`'s content, through
`TetSeat.ofWitness`). Pair: `scalarThetPair 1` with its proved
adjointness. Charge: `+1` at `true`, `-1` at `false` (both signs
attained here — an exhibition choice, not a requirement; C-3).
Weight: the uniform weight `1/2` on the two-element carrier, a
probability weight by `Finset.sum` over `Bool`. -/
noncomputable def tetsiteBool : Tetsite Bool where
  seat := TetSeat.ofWitness boolTethWitness
  pair := scalarThetPair 1
  pair_adjoint := scalarThetPair_adjoint 1
  charge := fun b => if b then 1 else -1
  weight := fun _ => 1 / 2
  weight_prob := by
    constructor
    · intro _
      norm_num
    · simp

/-- **The vocabulary is inhabited**: a Tetsite exists at the Bool
seat, by exhibition. This is the brick's K-STEP1-VACUOUS watch,
discharged. -/
theorem tetsite_bool_inhabited : Nonempty (Tetsite Bool) :=
  ⟨tetsiteBool⟩

end ThetLogos
