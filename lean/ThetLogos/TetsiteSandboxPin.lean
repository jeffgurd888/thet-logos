/-
# TetsiteSandboxPin — the digital physics SANDBOX: the composition layer

**Scope: ~/workspace/goals/thet-logos-continued-development-and-release/
hidden_files/digital-physics-sandbox-scope-2026-12-25.md (the sandbox
scope). Chairs ruled by Zero 2026-12-25 11:30 EST: S-C1 = declared
correspondence (branch (a)); S-C2 = YES, indistinguishability is
REQUIRED. NO CLAIM. Dial-ineligible (a composition of state vocabulary
is not a dial event). Dials 1/4, moved 0.**

WORKING LABEL: the module name `TetsiteSandboxPin` is the scope's
working label (S-D1) — final naming is Zero's hand.

WHAT THIS BRICK IS: a Lean composition layer exhibiting ONE complete
miniature — the first place every digital-physics piece stands in one
room. It builds nothing new underneath: the configuration is Step 1's
(`TetsiteConfigurationPin`), the wound state is the wound brick's
(`WoundStringPin`), the Gibbs data is the Thermal Gibbs landscape's
(`FiniteEntropy`, `GibbsGenerationHingeSeatPin`,
`GibbsStateEntropyPin`). Its novelty, if any, is the composition and
nothing else (Composition Rule).

THE MINIATURE: carrier seat `Ω = Bool` (Step 1's exhibited
`tetsiteBool` seat); sites `ι = Fin 4`, every site the exhibited
`tetsiteBool` (four identical atoms — whatever is proved is about
arrangement and access, not per-site variety; GAP-4); adjacency one
DECLARED `SimpleGraph (Fin 4)`, the 4-cycle (Ruling 1: declared,
symmetric, irreflexive by construction, never derived); reader = site
`0`; accessible region = its closed neighbourhood `{0, 1, 3}` — three
of the four sites; site `2` is the outside the reader cannot see,
which is what makes the indistinguishability theorem non-vacuous at
this seat.

GAP-1, NAMED ON THE FACE (S-C1, ruled branch (a)): the wound string
stands in the miniature by DECLARED CORRESPONDENCE. The miniature's
configuration and the exhibited `w = 1` wound state share the declared
`Fin 4` seat, and this module proves facts about the pair
(configuration, wound state) AS A PAIR. Nothing here proves — and no
text here may claim — that the wound ring's sites ARE the
configuration's sites, or that the ring's adjacency is the
configuration's declared adjacency. The correspondence is declared,
NOT proved. A proved weld (a wound state OF a configuration, as a
theorem about configurations) remains a separate, unbuilt brick.
GAP-1 stays a named gap, bridged by declaration only.

THE READOUT, AS CARRIED HERE: the readout scope
(`holography-readout-scope-2026-12-25.md`, chairs ruled by Zero
2026-12-25 11:30 EST) fixed the readout's shape — H-1 reader a
designated sub-family of sites (here the singleton reader, site `0`),
H-2 the accessible region is the closed neighbourhood (A-2), H-3 the
readout is the SPECTRAL readout (D-2): per-site sign splits and
probability weights, with `entropyW` summaries, over the accessible
region, assembled from the landscape's own forms — not from a new
entropy and not from a global weight. The readout BRICK
(`TetsiteReadoutPin`) is a separate lane's module, in flight in
parallel; per the sandbox scope this module does NOT import it and
carries the readout content at this seat in the chartered shape
above. The sandbox's headline theorem (S-C2, REQUIRED) is proved
here at the miniature: **a reader at site `0` cannot distinguish
configurations differing only at the unseen site `2`** — their
spectral readouts over the accessible region are equal
(`sandbox_indistinguishable`), with the two configurations proved
distinct (`sandboxMiniature_ne_variant` at the exhibited alternative
site). A sandbox without that theorem would be a diorama
(K-SANDBOX-COSTUME).

PRE-NAMED KILLS, STANDING OVER THIS BRICK (scope §6):
- K-SANDBOX-DYNAMICS — no step function, transition, update rule,
  process, trajectory, or time-indexed family of configurations
  anywhere in this module, in statement or in disguise. Statics
  only. (`EntropyProductionPin`'s process layer is audited and
  FENCED OFF by the scope: a `GibbsProcess` is a process; it is not
  imported and not used here.)
- K-SANDBOX-COSTUME — the miniature is exhibited with proved
  properties: the configuration's site/adjacency facts, the wound
  state's winding value `w = 1` proved at the seat, the readout
  computed, and experiment-shape 4 (indistinguishability) proved.
  Nothing here is merely named or mentioned.
- K-SANDBOX-WELD — juxtaposition is never presented as
  identification: pair-facts are citable as pair-facts only; "the
  configuration's wound string" as an established object is not
  claimed anywhere in this module (see GAP-1 above).
- K-SANDBOX-GAPFILL — no part is invented here: no private entropy
  (the landscape's `entropyW` is the only entropy), no private
  restriction machinery, no private readout shape (the readout is
  the readout scope's chartered D-2 shape, §above). The landscape's
  `AqftKmsGibbs` correspondence is audited and DELIBERATELY UNUSED
  (scope §3.4): operator-algebra machinery the miniature's finite
  classical seats need none of.

INHERITED, UNCHANGED AND ARMED: K-STEP1-FIFTH / -DERIVED-ADJ /
-THRESHOLD / -GLOBAL / -BARE-PAIR / -VACUOUS (the configuration is
Step 1's); K-WIND-GEOMETRY / -TRIVIAL / -RENAMING / -JOIN / -COOL
(the wound state enters under its brick's fences — in particular no
fold/cool order is stated); K-TST-STRING (not discharged by anything
here); K-TST-MATTER (a wound state in a sandbox is not matter; the
miniature is not a physical system and no text may call it one).

WHAT THIS BRICK DOES NOT DO: no dynamics, no clock, no persistence
claim, no experience/consciousness content, no continuum statement,
no physical claim. NO CLAIM. Built at lane grade 2026-12-25; the
sandbox integrates LAST of the current queue, at a parent
integration, on Zero's fire word.
-/

import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Basic
import ThetLogos.TetsiteConfigurationPin
import ThetLogos.WoundStringPin
import ThetLogos.FiniteEntropy
import ThetLogos.GibbsGenerationHingeSeatPin
import ThetLogos.GibbsStateEntropyPin

namespace ThetLogos

/-! ## §1 — the declared adjacency: the 4-cycle on `Fin 4`

Declared as data (Ruling 1): `i` and `j` are adjacent iff one is the
ring successor of the other. Symmetry and irreflexivity are the
definition's own shape, exactly as `SimpleGraph` requires. -/

/-- **The declared 4-cycle** on `Fin 4`: the miniature's adjacency,
declared as data — never derived from any carrier
(K-STEP1-DERIVED-ADJ). -/
def sandboxCycleGraph : SimpleGraph (Fin 4) where
  Adj i j := (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val
  symm := ⟨fun i j h => h.symm⟩
  loopless := ⟨fun i h => by
    rcases h with h | h <;> have hi := i.isLt <;> omega⟩

/-- The cycle's adjacency is decidable (its defining relation is a
disjunction of natural-number equalities) — recorded so the
landscape's neighbourhood forms (`neighborSet`) apply. -/
instance sandboxCycleGraph_decidableAdj : DecidableRel sandboxCycleGraph.Adj :=
  fun i j => inferInstanceAs
    (Decidable (((i.val + 1) % 4 = j.val) ∨ ((j.val + 1) % 4 = i.val)))

/-- Site `0` is adjacent to site `1` (its ring successor). -/
theorem sandboxCycleGraph_adj_0_1 : sandboxCycleGraph.Adj 0 1 :=
  Or.inl rfl

/-- Site `0` is adjacent to site `3` (its ring predecessor). -/
theorem sandboxCycleGraph_adj_0_3 : sandboxCycleGraph.Adj 0 3 :=
  Or.inr rfl

/-- Site `0` is NOT adjacent to site `2`: the opposite site of the
ring is exactly the one the reader at `0` cannot reach. -/
theorem sandboxCycleGraph_not_adj_0_2 : ¬ sandboxCycleGraph.Adj 0 2 := by
  intro h
  rcases h with h | h
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-! ## §2 — the miniature configuration (experiment-shape 1) -/

/-- **The sandbox miniature**: four identical exhibited atoms
(`tetsiteBool` at every site) on the index type `Fin 4`, with the
declared 4-cycle as adjacency. The sandbox's one exhibited
configuration (scope §2, S-D2). -/
noncomputable def sandboxMiniature : TetsiteConfiguration Bool where
  ι := Fin 4
  finite := Fin.fintype 4
  site := fun _ => tetsiteBool
  adj := sandboxCycleGraph

/-- The miniature's index type is `Fin 4` — four sites. -/
theorem sandboxMiniature_index : sandboxMiniature.ι = Fin 4 :=
  rfl

/-- Every site of the miniature is the exhibited Bool atom
(GAP-4: identical sites are this miniature's design, not an
oversight). -/
theorem sandboxMiniature_site (i : Fin 4) :
    sandboxMiniature.site i = tetsiteBool :=
  rfl

/-- The miniature's declared adjacency is the 4-cycle. -/
theorem sandboxMiniature_adj : sandboxMiniature.adj = sandboxCycleGraph :=
  rfl

/-- The reader at site `0` reaches site `1` in the miniature. -/
theorem sandboxMiniature_adj_0_1 :
    sandboxMiniature.adj.Adj (0 : Fin 4) (1 : Fin 4) :=
  sandboxCycleGraph_adj_0_1

/-- The reader at site `0` does NOT reach site `2` in the
miniature — site `2` is outside its accessible region. -/
theorem sandboxMiniature_not_adj_0_2 :
    ¬ sandboxMiniature.adj.Adj (0 : Fin 4) (2 : Fin 4) :=
  sandboxCycleGraph_not_adj_0_2

/-! ## §3 — the wound string, by DECLARED correspondence (S-C1 (a))

GAP-1 stands as named in the header: the wound state below is the
wound brick's exhibited `w = 1` state on the ring seat `Fin 4`,
placed beside the miniature over the shared declared index type.
The pair-facts proved here are pair-facts. No identification of the
wound ring's sites with the configuration's sites is proved or
claimed (K-SANDBOX-WELD). -/

/-- **The miniature's wound state, by declared correspondence**
(S-C1 branch (a)): the wound brick's exhibited `w = +1` wound state
at the seat's own turn `M = 4` on the ring of 4 links — the same
`Fin 4` index the miniature declares. A `WoundState` of the ring
seat, NOT a wound state of the configuration: the correspondence
between the two seats is the declaration recorded here and in the
header, nothing more (GAP-1). -/
def sandboxMiniature_wound : WoundStringPin.WoundState (n := 4) 4 1 :=
  WoundStringPin.woundState_one (by norm_num)

/-- The wound state's pattern is the wound brick's constant
up-ramp, read on the ring. -/
theorem sandboxMiniature_wound_pattern :
    sandboxMiniature_wound.pattern = WoundStringPin.upPattern :=
  rfl

/-- **The wound state's winding value at the seat is `w = 1`,
proved** (not merely named — K-SANDBOX-COSTUME): the proof field
the wound brick's `PhaseWinding` discipline carries. -/
theorem sandboxMiniature_wound_value :
    WoundStringPin.ringWinding sandboxMiniature_wound.pattern 4 = 1 :=
  sandboxMiniature_wound.winding_eq

/-! ## §4 — the reader and its accessible region (H-1, H-2)

The reader is the designated site `0` of the miniature (the
readout scope's H-1, at the singleton reader). Its accessible
region (H-2, branch A-2) is its closed neighbourhood in the
declared adjacency: itself plus its two ring neighbours — three
of the four sites. -/

/-- **The reader's accessible region**: the closed neighbourhood
of site `0` in the declared 4-cycle, as a `Finset (Fin 4)` —
sites `{0, 1, 3}`. Site `2` is the outside. -/
def sandboxReaderRegion : Finset (Fin 4) :=
  {0, 1, 3}

/-- The accessible region has exactly 3 of the 4 sites. -/
theorem sandboxReaderRegion_card : sandboxReaderRegion.card = 3 :=
  by decide

/-- The accessible region IS the closed neighbourhood of the
reader: the reader itself together with its declared neighbours
(`neighborSet`, carried to a `Finset` by `Set.toFinite` — the
pattern `TetsiteReadoutPin` uses for its accessible region), no
more and no less. -/
theorem sandboxReaderRegion_eq_closedNeighborhood :
    sandboxReaderRegion
      = insert 0 (Set.toFinite (sandboxCycleGraph.neighborSet 0)).toFinset := by
  ext i
  simp only [Finset.mem_insert, Set.Finite.mem_toFinset,
    SimpleGraph.mem_neighborSet]
  fin_cases i
  · exact ⟨fun _ => Or.inl rfl, fun _ => by decide⟩
  · exact ⟨fun _ => Or.inr sandboxCycleGraph_adj_0_1,
      fun _ => by decide⟩
  · refine ⟨fun h => absurd h (by decide), fun h => ?_⟩
    rcases h with h | h
    · exact absurd h (by decide)
    · exact absurd h sandboxCycleGraph_not_adj_0_2
  · exact ⟨fun _ => Or.inr sandboxCycleGraph_adj_0_3,
      fun _ => by decide⟩

/-- Membership in the accessible region, characterized: a site is
accessible iff it is the reader or a declared neighbour of the
reader. -/
theorem sandboxReaderRegion_mem_iff (i : Fin 4) :
    i ∈ sandboxReaderRegion ↔ i = 0 ∨ sandboxCycleGraph.Adj 0 i := by
  rw [sandboxReaderRegion_eq_closedNeighborhood, Finset.mem_insert,
    Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet]

/-- Site `2` is outside the accessible region — the non-vacuity
witness for the indistinguishability theorem: the miniature
extends beyond what the reader can see. -/
theorem sandbox_two_not_mem_region : (2 : Fin 4) ∉ sandboxReaderRegion :=
  by decide

/-! ## §5 — the spectral readout at this seat (H-3, D-2)

The readout presents, for each accessible site, the site's spectral
face: its sign split and its probability weight (the site's own
carriers, Step 1's forms), with the landscape's `entropyW` of the
weight as its Gibbs summary. Assembled only from toolbox forms
(K-SANDBOX-GAPFILL): the split is `Tetsite.signSplit`, the weight
is the Tetsite's C-4 weight, the entropy is `FiniteEntropy.entropyW`.
The readout is a function of the restriction to the accessible
region — its domain is the region's subtype, so a readout value
cannot even be formed at an outside site. -/

/-- **The spectral face of a site** (H-3 / D-2): the site's sign
split, its probability weight, and the `entropyW` Gibbs summary of
that weight. A face, not the thing: the seat and the pair are not
in it (the readout scope's inside-region loss, §6 (c1) of that
scope, is this definition's shape). -/
noncomputable def sandboxFace (t : Tetsite Bool) :
    (Bool → ℤ) × (Bool → ℝ) × ℝ :=
  (t.signSplit, t.weight, entropyW t.weight)

/-- **The spectral readout of a site family at the miniature's
seat**: the family of spectral faces over the reader's accessible
region. Stated over site families `Fin 4 → Tetsite Bool` so that
two configurations at this seat are compared by their readouts
directly (experiment-shapes 3 and 4). -/
noncomputable def sandboxReadout (site : Fin 4 → Tetsite Bool) :
    {i : Fin 4 // i ∈ sandboxReaderRegion}
      → (Bool → ℤ) × (Bool → ℝ) × ℝ :=
  fun i => sandboxFace (site i.1)

/-- **The readout's Gibbs content at a site is a probability
weight's entropy**: every face the miniature's readout presents
has nonnegative `entropyW` summary, by the landscape's own bound
(`entropyW_nonneg`) applied to the site's C-4 weight. -/
theorem sandboxFace_entropy_nonneg (t : Tetsite Bool) :
    0 ≤ (sandboxFace t).2.2 :=
  entropyW_nonneg t.weight_prob

/-- **The miniature's per-site Gibbs summary, computed**: the
exhibited atom's weight is the uniform weight on `Bool`, a
maximally mixed weight, so its entropy is exactly `log 2` — the
landscape's saturation form (`entropyW_eq_log_card_iff`), not a
new entropy (K-SANDBOX-GAPFILL). -/
theorem sandboxMiniature_site_entropy :
    entropyW tetsiteBool.weight = Real.log 2 := by
  have h := (entropyW_eq_log_card_iff tetsiteBool.weight_prob).mpr
    (fun i => by simp [tetsiteBool])
  simpa using h

/-- **The readout's total presented entropy at the miniature,
computed**: summing the per-site Gibbs summaries over the
accessible region gives exactly `3 * log 2` — three sites'
worth, not four. The region, not the configuration, bounds what
the readout presents. -/
theorem sandboxMiniature_region_entropy :
    ∑ i ∈ sandboxReaderRegion,
        entropyW (sandboxMiniature.site i).weight
      = 3 * Real.log 2 := by
  calc ∑ i ∈ sandboxReaderRegion,
          entropyW (sandboxMiniature.site i).weight
      = ∑ _i ∈ sandboxReaderRegion, Real.log 2 :=
        Finset.sum_congr rfl
          (fun i _ => sandboxMiniature_site_entropy)
    _ = 3 * Real.log 2 := by
        rw [Finset.sum_const, sandboxReaderRegion_card, nsmul_eq_mul]
        norm_num

/-! ## §6 — the Gibbs landscape at the miniature's seat

The miniature's region-level Gibbs data is the landscape's
furnished distribution on the miniature's own index type: the
hinge seat's `gghP` on `Fin 4` (`GibbsGenerationHingeSeatPin`),
with the entropy-from-energies bridge (`GibbsStateEntropyPin`'s
`gibbsStateEntropy_eq`) stated at the hinge energies. Statics
only: no process layer is touched (K-SANDBOX-DYNAMICS). -/

/-- The hinge distribution over the miniature's sites is a
probability weight, for every positive `q` — the landscape's
`gghP_sum` and `gghP_pos` in the tree's own weight form
(`IsProbWeight`). -/
theorem sandbox_gghP_isProbWeight (q : ℝ) (hq : 0 < q) :
    IsProbWeight (gghP q) :=
  ⟨fun i => (gghP_pos q hq i).le, gghP_sum q hq⟩

/-- At `q = 1` the hinge distribution is the uniform weight
`1/4` on the four sites: every hinge weight is `1 ^ gghE i = 1`
and the partition function is `(1 + 1)^2 = 4`. -/
theorem sandbox_gghP_one : gghP 1 = fun _ => 1 / 4 := by
  funext i
  have hw : gghW 1 i = 1 := by simp [gghW]
  rw [gghP, hw, gghZ_eq]
  norm_num

/-- **The region Gibbs entropy at `q = 1`, computed**: the
`entropyW` of the hinge distribution at `q = 1` is exactly
`log 4` — the uniform distribution on four sites saturates the
landscape's Gibbs bound. A computed value of the landscape's own
form, exhibited at the miniature's seat. -/
theorem sandbox_gghEntropy_one : entropyW (gghP 1) = Real.log 4 := by
  rw [sandbox_gghP_one]
  have hsum : ∑ _i : Fin 4, (1 / 4 : ℝ) * Real.log (1 / 4)
      = Real.log (1 / 4) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
    ring
  have hent : entropyW (fun _ : Fin 4 => (1 / 4 : ℝ))
      = -∑ _i : Fin 4, (1 / 4 : ℝ) * Real.log (1 / 4) := rfl
  rw [hent, hsum, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num,
    Real.log_inv]
  ring

/-- **Entropy from energies at the hinge seat**: the entropy of
the operator Gibbs state at the diagonal seat over the hinge
energies `gghE`, in the landscape's β-form — `GibbsStateEntropyPin`'s
bridge (`gibbsStateEntropy_eq`) instantiated at the miniature's
own energies. The sandbox states the bridge at its seat; it
builds none of it (K-SANDBOX-GAPFILL). -/
theorem sandbox_gibbsStateEntropy_hinge (β : ℝ) :
    gibbsStateEntropy (fun i => (gghE i : ℝ)) β
      = β * ModularVariance.meanEnergy (fun i => (gghE i : ℝ)) β
        + Real.log (ModularVariance.partSum (fun i => (gghE i : ℝ)) β) :=
  gibbsStateEntropy_eq _ _

/-! ## §7 — indistinguishability: the headline (S-C2, REQUIRED)

Experiment-shape 4. The general form first: any two site families
at this seat whose spectral faces agree on the accessible region
have EQUAL readouts — the readout is a function of the region's
faces, so nothing outside the region, and nothing inside a face's
blind spot, can reach it. Then the headline at the miniature: the
miniature and a variant differing only at the unseen site `2`
have equal readouts, and the two configurations are genuinely
distinct. The reader cannot distinguish them. This theorem is
the brick's reason to exist; without it the sandbox does not
count as landed (S-C2). -/

/-- **Indistinguishability, general form**: if two site families
agree on spectral faces throughout the accessible region, their
spectral readouts are equal — no matter how they differ outside
the region. The compiled form of "the reader cannot read outside
its region." -/
theorem sandboxReadout_eq_of_agree_on_region
    {s s' : Fin 4 → Tetsite Bool}
    (h : ∀ i ∈ sandboxReaderRegion,
      sandboxFace (s i) = sandboxFace (s' i)) :
    sandboxReadout s = sandboxReadout s' :=
  funext fun ⟨i, hi⟩ => h i hi

/-- **An exhibited alternative atom**: a Tetsite at the Bool seat
differing from the exhibited atom only in its charge carrier
(`+2` at `true` where the atom has `+1`) — same seat, same pair,
same weight. The outside-site variant's differing site. -/
noncomputable def sandboxAltSite : Tetsite Bool where
  seat := tetsiteBool.seat
  pair := tetsiteBool.pair
  pair_adjoint := tetsiteBool.pair_adjoint
  charge := fun b => if b then 2 else -1
  weight := tetsiteBool.weight
  weight_prob := tetsiteBool.weight_prob

/-- The alternative atom is genuinely a different Tetsite: its
charge at `true` is `2 ≠ 1`. -/
theorem sandboxAltSite_ne : sandboxAltSite ≠ tetsiteBool := by
  intro h
  have h2 := congrFun (congrArg Tetsite.charge h) true
  have h3 : (2 : ℝ) = 1 := h2
  norm_num at h3

/-- **A variant configuration**: the miniature with site `2` —
the site outside the reader's accessible region — replaced by an
arbitrary Tetsite `t`; every other site and the declared
adjacency unchanged. (A second exhibited configuration, not a
transition: no step, no process — K-SANDBOX-DYNAMICS. Two states
are exhibited and compared; nothing moves.) -/
noncomputable def sandboxVariant (t : Tetsite Bool) : TetsiteConfiguration Bool where
  ι := Fin 4
  finite := Fin.fintype 4
  site := Function.update (fun _ => tetsiteBool) 2 t
  adj := sandboxCycleGraph

/-- The variant agrees with the miniature at every accessible
site: accessible sites are not site `2`, and the variant differs
from the miniature only at site `2`. -/
theorem sandboxVariant_site_eq_of_mem {t : Tetsite Bool}
    {i : Fin 4} (hi : i ∈ sandboxReaderRegion) :
    (sandboxVariant t).site i = sandboxMiniature.site i := by
  have hi2 : i ≠ 2 := by
    intro hcon
    rw [hcon] at hi
    exact sandbox_two_not_mem_region hi
  show (Function.update (fun _ : Fin 4 => tetsiteBool) (2 : Fin 4) t) i
      = tetsiteBool
  rw [Function.update_apply, if_neg hi2]

/-- **The variant's readout equals the miniature's readout**, for
EVERY choice of the unseen site's Tetsite: the reader at site `0`
cannot distinguish the miniature from any configuration differing
only at site `2`. -/
theorem sandboxMiniature_readout_eq_variant (t : Tetsite Bool) :
    sandboxReadout sandboxMiniature.site
      = sandboxReadout (sandboxVariant t).site := by
  apply sandboxReadout_eq_of_agree_on_region
  intro i hi
  rw [sandboxVariant_site_eq_of_mem hi]

/-- The variant at the alternative atom is a genuinely DIFFERENT
configuration from the miniature: they differ at site `2`. The
indistinguishability below is not the equality of a configuration
with itself. -/
theorem sandboxMiniature_ne_variant :
    sandboxMiniature ≠ sandboxVariant sandboxAltSite := by
  intro h
  change (⟨Fin 4, Fin.fintype 4, (fun _ => tetsiteBool),
      sandboxCycleGraph⟩ : TetsiteConfiguration Bool)
    = ⟨Fin 4, Fin.fintype 4,
        Function.update (fun _ => tetsiteBool) (2 : Fin 4) sandboxAltSite,
        sandboxCycleGraph⟩ at h
  injection h with _ _ hsite _
  have h2 : tetsiteBool = sandboxAltSite := by
    have h3 := congrFun hsite (2 : Fin 4)
    rwa [Function.update_self] at h3
  exact sandboxAltSite_ne h2.symm

/-- **THE HEADLINE (S-C2)**: the miniature and the variant
differing only at the unseen site `2` are distinct
configurations with EQUAL spectral readouts at the reader
(site `0`, accessible region `{0, 1, 3}`). The reader cannot
distinguish configurations differing outside its accessible
region — proved, at this seat, as a finite checkable fact.
This is the sandbox's signature experiment and its landing
condition. -/
theorem sandbox_indistinguishable :
    sandboxMiniature ≠ sandboxVariant sandboxAltSite
      ∧ sandboxReadout sandboxMiniature.site
        = sandboxReadout (sandboxVariant sandboxAltSite).site :=
  ⟨sandboxMiniature_ne_variant,
    sandboxMiniature_readout_eq_variant sandboxAltSite⟩

end ThetLogos
