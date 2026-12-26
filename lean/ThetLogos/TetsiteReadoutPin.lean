import ThetLogos.TetsiteConfigurationPin
import ThetLogos.FiniteEntropy

/-!
# ThetLogos.TetsiteReadoutPin — Digital Physics Step 5 (statics): THE READOUT BRICK

**Scope of record:
`~/workspace/goals/thet-logos-continued-development-and-release/hidden_files/holography-readout-scope-2026-12-25.md`
(the readout-statics scope, fired by Zero 2026-12-25 01:42 EST; chairs
H-1–H-4 ruled by Zero 2026-12-25 11:30 EST, "Rule the readout chairs as
recommended"). WORKING LABEL: the module name `TetsiteReadoutPin` is a
working label only — final naming is Zero's hand, per the string pins'
standing fence.**

## What this brick is — READOUT STATICS only (scope §0)

At one fixed configuration, a designated part of the configuration (the
reader) and the data in principle accessible to it (the readout). This
brick contains:

- **No dynamics** — no update, no process, no reading-over-time
  (Steps 2–3 are unbuilt; statics has no flow, hence no KMS statement,
  no entropy production, no second law — scope §8.4).
- **No experience** — nothing about what a reader perceives, feels, or
  is aware of. The brick defines *data accessibility*, a property of
  finite functions on finite types (K-READOUT-EXPERIENCE).
- **No consciousness** — unseated, T5, untouched by this brick.
- **No physical claim** — nothing asserts that any physical system is a
  Tetsite configuration or that any physical holography holds.

What remains is the holographic core, and it is theorem-shaped: **an
inside reader's data is a strict compression of the configuration —
provably local, provably indistinguishable across configurations that
differ outside the reader's reach, and provably lossy** (scope §0, §7).

## The chairs, as ruled (Zero, 2026-12-25 11:30 EST)

- **H-1 = R-1 (the reader):** a designated sub-family
  `S : Finset C.ι` of the configuration's own sites. The reader *is*
  those Tetsites — same material, same configuration, same adjacency
  (scope §4, material clause). The reader is designated data, never
  computed from carrier data (K-READOUT-DERIVED-READER).
- **H-2 = A-2 (the accessible region):** the closed neighborhood —
  reader plus its declared neighbors under `C.adj` — with the interface
  carried as a named readout component (`interfacePairs`, §"The
  interface" below). Adjacency does real work here; it is the only
  cross-site structure Step 1 provides.
- **H-3 = D-2 (the spectral readout):** per accessible site, the site's
  Gibbs face — its sign split (`Tetsite.signSplit`, the charge's
  `chargeSign` partition at the state's own zero) and its probability
  weight (`IsProbWeight` by C-4) — with `entropyW` summaries
  (`readoutEntropy`). The seats and the pairs are NOT presented, even
  inside the region: that invisibility is the second layer of loss
  (§7c1(ii)), proved below, not a defect.
- **H-4 = §6.3 meaning 2 ("2D"):** "2D" is seated ONLY as interface
  factorization — the readable content is organized around the cut
  between the accessible region and the rest, carried as the named
  component `interfacePairs` plus its agreement theorem. Literal
  dimension, geometry, coordinates, or an embedded surface are
  UNSEATED (K-READOUT-DIMENSION; Ruling 1's no-geometry clause). The
  interface component records the crossing pairs themselves (accessible
  end first); an outside site contributes *that it is touched*, never
  its seat or pair.

## Desk decisions (scope §10)

- **E-1:** the readout is a function, not a structure —
  indistinguishability is equality of values.
- **E-2:** the reader is a separate argument over `C`, never a field of
  `TetsiteConfiguration`: Step 1 is landed vocabulary and configurations
  do not grow fields retroactively.
- **E-3:** exhibitions at the Bool seat, reusing `tetsiteBool` and
  `scalarThetPair` variants.
- **E-4:** this module imports `TetsiteConfigurationPin` and
  `FiniteEntropy` only. It does NOT import
  `SphericalEntropyRenderSeatPin` (lane-grade precedent — its
  factorization shape is cited as precedent, never presented as this
  brick's result; K-READOUT-RELABEL) nor the winding/DLR seats.
- **E-5:** the interface component is a `Finset (C.ι × C.ι)` of crossing
  pairs, accessible end first, in the tree's own boundary idiom.

## The gap, stated not filled (scope §6.1 finding D-3, §13.3)

**There is no global-Gibbs readout at this seat.** A
`TetsiteConfiguration` carries no energy function on its sites or
configurations and no β, so no Gibbs law over configurations
(`ModularVariance.gibbsProb`-shaped) and no marginal of a global
configuration weight (`SiteEntropyMap`-shaped) can be formed from Step 1
materials. The readout this brick builds is the *per-site* Gibbs face —
the weights the sites already carry (C-4). Inventing an energy or a β
for configurations would be a new chair (Step 2 territory), not a
readout-statics definition. **K-READOUT-GLOBAL-WEIGHT stands guard over
exactly this:** no definition in this module consumes a global weight,
a global energy, a β, or a total over the whole configuration as a
value. (Theorems may *compare* the readout against global quantities —
that is what the loss theorems do; the definition/theorem asymmetry of
scope §4, clause 3.)

## Pre-named kills, standing over this brick (scope §9)

- **K-READOUT-COSTUME** — a "reading" definition with no
  indistinguishability theorem kills the brick.
  `spectralReadout_eq_of_agree_on_region` below is the standing watch:
  it is proved for the shipped definition.
- **K-READOUT-OMNISCIENCE** — if the readout determined the whole
  configuration, inside-ness would be fake. The standing compiled watch
  is the pair of loss exhibitions (`loss_outside_region`,
  `loss_inside_region_carriers`): the readout map is many-to-one with
  named witnesses, in both layers.
- **K-READOUT-GLOBAL-WEIGHT** — see the gap paragraph above.
- **K-READOUT-DIMENSION** — "2D" as literal dimension/geometry kills
  it; "2D" lives only as H-4's interface factorization and as the
  program's name.
- **K-READOUT-EXPERIENCE** — any statement, in code or comment, about
  what a reader experiences, perceives, knows, or is conscious of kills
  the offending statement. Data accessibility only.
- **K-READOUT-DERIVED-READER** — the reader is designated data (H-1);
  no region in this module is computed from carrier data.
- **K-READOUT-RELABEL** — the render seat's theorems and the winding
  seat's W-8 are precedent, cited as precedent; every theorem below is
  proved at this brick's seat.

**No new axioms are introduced by this module, under any
circumstances** (the Step 1 fence, inherited verbatim).

**Grade: finite definitions + finite theorems. NO CLAIM.
DIAL-INELIGIBLE (a readout vocabulary moves no dial). Dials 1/4,
moved 0.**
-/

namespace ThetLogos

variable {Ω : Type*} [ThetDomain Ω] [Fintype Ω]

/-! ## The accessible region (H-2 = A-2: the closed neighborhood) -/

/-- **The accessible region of a reader** (H-2, ruled A-2): the closed
neighborhood of the designated reader `S` — the reader's own sites
together with every site adjacent to one of them under the
configuration's declared adjacency `C.adj`. One adjacency step, no
more: in a build with no interaction brick, in-principle accessibility
reaches exactly the sites the reader is declared adjacent to (scope
§5). The region is designated-data-driven only — `S` and `C.adj` are
both declared data of the configuration-with-reader; nothing here is
computed from carrier data (K-READOUT-DERIVED-READER). -/
noncomputable def accessibleRegion (C : TetsiteConfiguration Ω)
    (S : Finset C.ι) : Finset C.ι :=
  letI := C.finite
  (Set.toFinite ((S : Set C.ι) ∪ ⋃ i ∈ (S : Set C.ι),
    C.adj.neighborSet i)).toFinset

/-- Membership in the accessible region, on its face: a site is
accessible iff it is one of the reader's sites or is adjacent to one of
them. -/
theorem mem_accessibleRegion {C : TetsiteConfiguration Ω}
    {S : Finset C.ι} {j : C.ι} :
    j ∈ accessibleRegion C S ↔ j ∈ S ∨ ∃ i ∈ S, C.adj.Adj i j := by
  letI := C.finite
  simp [accessibleRegion, Set.Finite.mem_toFinset,
    SimpleGraph.mem_neighborSet]

/-- **The reader is inside its own accessible region** (the material
clause, scope §4.1, as a theorem): `S ⊆ accessibleRegion C S`. -/
theorem reader_subset_accessibleRegion (C : TetsiteConfiguration Ω)
    (S : Finset C.ι) : S ⊆ accessibleRegion C S :=
  fun j hj => (mem_accessibleRegion).mpr (Or.inl hj)

/-- Every declared neighbor of the reader is accessible: adjacency does
real work in the region's definition (H-2). -/
theorem neighbor_mem_accessibleRegion {C : TetsiteConfiguration Ω}
    {S : Finset C.ι} {i j : C.ι} (hi : i ∈ S) (h : C.adj.Adj i j) :
    j ∈ accessibleRegion C S :=
  (mem_accessibleRegion).mpr (Or.inr ⟨i, hi, h⟩)

/-- **Empty reader, empty region** (degenerate case, stated honestly —
scope §7): with no reader sites there are no neighbors of reader sites,
so the accessible region is empty and the readout is empty. Sanity,
not content. -/
theorem accessibleRegion_empty (C : TetsiteConfiguration Ω) :
    accessibleRegion C ∅ = ∅ := by
  ext j
  simp [mem_accessibleRegion]

/-- **Full reader, full region** (degenerate case, scope §7): when the
reader is every site, the accessible region is everything and loss
layer (i) vanishes — only the spectral loss (ii) remains. Holography at
this seat is a proper-part phenomenon; the brick says so on its face. -/
theorem accessibleRegion_univ (C : TetsiteConfiguration Ω)
    [Fintype C.ι] :
    accessibleRegion C (Finset.univ : Finset C.ι) = Finset.univ :=
  Finset.eq_univ_of_forall (fun j =>
    (mem_accessibleRegion).mpr (Or.inl (Finset.mem_univ j)))

/-- With no adjacency at all, the accessible region is exactly the
reader: the neighborhood contributes nothing when nothing is declared
adjacent. -/
theorem accessibleRegion_eq_of_adj_bot {C : TetsiteConfiguration Ω}
    (h : C.adj = ⊥) (S : Finset C.ι) : accessibleRegion C S = S := by
  ext j
  rw [mem_accessibleRegion]
  constructor
  · rintro (hj | ⟨i, -, hadj⟩)
    · exact hj
    · rw [h] at hadj
      exact absurd hadj (by simp)
  · exact Or.inl

/-! ## The spectral face and the readout (H-3 = D-2) -/

/-- **The spectral face of a Tetsite** (H-3, ruled D-2): the pair of
the site's sign split — the `chargeSign` partition of its charge, at the
state's own zero, no threshold — and its thermal weight, a probability
weight by C-4. This is the site's Gibbs face: what of the site is
Gibbs-carried and name-faithful (scope §6.2). The seat and the pair are
NOT part of the face; §"Loss" below proves they are invisible to it. -/
noncomputable def spectralFace (t : Tetsite Ω) : (Ω → ℤ) × (Ω → ℝ) :=
  (t.signSplit, t.weight)

/-- The face's weight component is the site's weight, by definition —
the face's Gibbs summary is therefore `entropyW t.weight`
(`FiniteEntropy`'s landed entropy, no new machinery). -/
theorem spectralFace_weight (t : Tetsite Ω) :
    (spectralFace t).2 = t.weight :=
  rfl

/-- **The face reads charge and weight only:** two Tetsites agreeing on
charge and weight have the same spectral face, whatever their seats and
pairs. This is the pointwise seed of loss layer (ii). -/
theorem spectralFace_eq_of_charge_weight {a b : Tetsite Ω}
    (hcharge : a.charge = b.charge) (hweight : a.weight = b.weight) :
    spectralFace a = spectralFace b := by
  unfold spectralFace Tetsite.signSplit
  rw [hcharge, hweight]

/-- **The spectral readout** (E-1: a function, not a structure): the
family of spectral faces over the accessible region. It is assembled
from the restriction of `C` to `accessibleRegion C S` alone — its
domain is the region's subtype and its values are the region's faces —
which is what makes the factorization and indistinguishability theorems
below provable for it (K-READOUT-COSTUME's watch). The definition
consumes no global data of `C`: no global weight, no energy, no β, no
total (K-READOUT-GLOBAL-WEIGHT). -/
noncomputable def spectralReadout (C : TetsiteConfiguration Ω)
    (S : Finset C.ι) : ↥(accessibleRegion C S) → (Ω → ℤ) × (Ω → ℝ) :=
  fun i => spectralFace (C.site i.1)

/-- The readout at an accessible site is that site's spectral face, by
definition. -/
theorem spectralReadout_apply (C : TetsiteConfiguration Ω)
    (S : Finset C.ι) (i : ↥(accessibleRegion C S)) :
    spectralReadout C S i = spectralFace (C.site i.1) :=
  rfl

/-! ## The interface (H-4 = §6.3 meaning 2: "2D" as factorization) -/

/-- **The interface pairs** (H-4's named component; E-5): the crossing
pairs of the cut between the accessible region and the rest — ordered
pairs `(i, j)` with `i` accessible, `j` not accessible, and
`C.adj.Adj i j` declared. Accessible end first, in the tree's own
boundary idiom. This Finset is the finite seat's "surface": the record
of where the reader's region ends. It is a set of adjacency facts, not
a geometric object — no dimension, coordinates, or embedding are
asserted or implied (K-READOUT-DIMENSION). -/
noncomputable def interfacePairs (C : TetsiteConfiguration Ω)
    (S : Finset C.ι) : Finset (C.ι × C.ι) :=
  letI := C.finite
  (Set.toFinite {p : C.ι × C.ι | p.1 ∈ accessibleRegion C S
    ∧ p.2 ∉ accessibleRegion C S ∧ C.adj.Adj p.1 p.2}).toFinset

/-- Membership in the interface, on its face: a pair crosses iff its
first end is accessible, its second end is not, and the two are
declared adjacent. -/
theorem mem_interfacePairs {C : TetsiteConfiguration Ω}
    {S : Finset C.ι} {p : C.ι × C.ι} :
    p ∈ interfacePairs C S ↔ p.1 ∈ accessibleRegion C S
      ∧ p.2 ∉ accessibleRegion C S ∧ C.adj.Adj p.1 p.2 := by
  letI := C.finite
  simp [interfacePairs, Set.Finite.mem_toFinset]

/-! ## Locality and indistinguishability (scope §7a, §7b)

Configurations carry their own index types, so agreement across two
configurations is stated along an equivalence `e : C.ι ≃ C'.ι` of the
index types — the finite seat's honest form of "the same region, in
another configuration". -/

/-- **Region transport:** along an adjacency-preserving equivalence
that carries the reader to the reader, accessibility is preserved in
both directions. -/
theorem mem_accessibleRegion_map_iff {C C' : TetsiteConfiguration Ω}
    (e : C.ι ≃ C'.ι) {S : Finset C.ι} {S' : Finset C'.ι}
    (hadj : ∀ i j, C.adj.Adj i j ↔ C'.adj.Adj (e i) (e j))
    (hS : ∀ i, i ∈ S ↔ e i ∈ S') (i : C.ι) :
    i ∈ accessibleRegion C S ↔ e i ∈ accessibleRegion C' S' := by
  rw [mem_accessibleRegion, mem_accessibleRegion]
  constructor
  · rintro (hi | ⟨k, hk, hadjki⟩)
    · exact Or.inl ((hS i).mp hi)
    · exact Or.inr ⟨e k, (hS k).mp hk, (hadj k i).mp hadjki⟩
  · rintro (hi | ⟨k', hk', hadjk'i⟩)
    · exact Or.inl ((hS i).mpr hi)
    · obtain ⟨k, rfl⟩ : ∃ k, e k = k' := ⟨e.symm k', e.apply_symm_apply k'⟩
      exact Or.inr ⟨k, (hS k).mpr hk', (hadj k i).mpr hadjk'i⟩

/-- **(a) Locality / factorization** (scope §7a): if two
configurations-with-reader agree on the accessible region — the same
sites there, carried along `e`, with the same induced adjacency and the
same reader — then their spectral readouts agree at every accessible
site. The readout factors through the restriction to the region: the
compiled form of "the reader cannot read outside its region"
(inside-ness clause 2, scope §4). -/
theorem spectralReadout_factors {C C' : TetsiteConfiguration Ω}
    (e : C.ι ≃ C'.ι) {S : Finset C.ι} {S' : Finset C'.ι}
    (hadj : ∀ i j, C.adj.Adj i j ↔ C'.adj.Adj (e i) (e j))
    (hS : ∀ i, i ∈ S ↔ e i ∈ S')
    (hsite : ∀ i ∈ accessibleRegion C S, C'.site (e i) = C.site i)
    (i : ↥(accessibleRegion C S)) :
    spectralReadout C' S' ⟨e i.1,
        (mem_accessibleRegion_map_iff e hadj hS i.1).mp i.2⟩
      = spectralReadout C S i := by
  rw [spectralReadout_apply, spectralReadout_apply, hsite i.1 i.2]

/-- **(b) Spectral indistinguishability — the holographic core**
(scope §7b): agreement is needed only on the *spectral faces* of the
accessible region, not on the region's full data. If two configurations
agree, along `e`, on adjacency, on the reader, and on the spectral face
of every accessible site, then their readouts agree at every
accessible site — **the inside reader cannot distinguish them**, no
matter how they differ elsewhere: outside the region arbitrarily, and
inside the region in seat or pair. Stronger than (a), whose hypothesis
is full site agreement; this is the forward direction read at the
spectral level, in the Gibbs dialect (sign splits and probability
weights, hence per-site entropies). Its converse is FALSE and is fenced
in scope §8: readout agreement implies neither bulk agreement nor
full agreement inside the region — the loss exhibitions below are the
standing witnesses. -/
theorem spectralReadout_eq_of_agree_on_region
    {C C' : TetsiteConfiguration Ω}
    (e : C.ι ≃ C'.ι) {S : Finset C.ι} {S' : Finset C'.ι}
    (hadj : ∀ i j, C.adj.Adj i j ↔ C'.adj.Adj (e i) (e j))
    (hS : ∀ i, i ∈ S ↔ e i ∈ S')
    (hface : ∀ i ∈ accessibleRegion C S,
      spectralFace (C'.site (e i)) = spectralFace (C.site i))
    (i : ↥(accessibleRegion C S)) :
    spectralReadout C' S' ⟨e i.1,
        (mem_accessibleRegion_map_iff e hadj hS i.1).mp i.2⟩
      = spectralReadout C S i := by
  rw [spectralReadout_apply, spectralReadout_apply]
  exact hface i.1 i.2

/-- **Gibbs corollary of (b):** under the hypotheses of
`spectralReadout_eq_of_agree_on_region`, the per-site Gibbs entropies
of the accessible region also agree — the entropy is a function of the
weight, and the weight is a component of the face. -/
theorem entropyW_eq_of_agree_on_region
    {C C' : TetsiteConfiguration Ω}
    (e : C.ι ≃ C'.ι) {S : Finset C.ι} {S' : Finset C'.ι}
    (hadj : ∀ i j, C.adj.Adj i j ↔ C'.adj.Adj (e i) (e j))
    (hS : ∀ i, i ∈ S ↔ e i ∈ S')
    (hface : ∀ i ∈ accessibleRegion C S,
      spectralFace (C'.site (e i)) = spectralFace (C.site i))
    {i : C.ι} (hi : i ∈ accessibleRegion C S) :
    entropyW (C'.site (e i)).weight = entropyW (C.site i).weight := by
  have h := hface i hi
  rw [← spectralFace_weight, ← spectralFace_weight, h]

/-- **Interface agreement:** under the same transport hypotheses, the
interface is carried along `e` pair by pair — the cut, and where it
lies, is part of what the two configurations agree on (H-4's theorem
shape: the factorization is organized around the interface). -/
theorem interfacePairs_map_mem {C C' : TetsiteConfiguration Ω}
    (e : C.ι ≃ C'.ι) {S : Finset C.ι} {S' : Finset C'.ι}
    (hadj : ∀ i j, C.adj.Adj i j ↔ C'.adj.Adj (e i) (e j))
    (hS : ∀ i, i ∈ S ↔ e i ∈ S')
    {p : C.ι × C.ι} (hp : p ∈ interfacePairs C S) :
    (e p.1, e p.2) ∈ interfacePairs C' S' := by
  rw [mem_interfacePairs] at hp ⊢
  refine ⟨(mem_accessibleRegion_map_iff e hadj hS p.1).mp hp.1,
    fun hmem => hp.2.1 ((mem_accessibleRegion_map_iff e hadj hS p.2).mpr hmem),
    (hadj p.1 p.2).mp hp.2.2⟩

/-! ## The entropy bound (scope §7c2: the quantitative loss) -/

/-- **The readout's presented Gibbs entropy:** the sum of the per-site
entropies over the accessible region. A *derived summary* of the
readout (the weights are the readout's components; `entropyW` is the
landscape's landed summary of a weight) — a theorem-level quantity, not
part of the readout's definition. -/
noncomputable def readoutEntropy (C : TetsiteConfiguration Ω)
    (S : Finset C.ι) : ℝ :=
  ∑ i ∈ accessibleRegion C S, entropyW (C.site i).weight

/-- The presented entropy is nonnegative: a sum of entropies of
probability weights (`entropyW_nonneg`). -/
theorem readoutEntropy_nonneg (C : TetsiteConfiguration Ω)
    (S : Finset C.ι) : 0 ≤ readoutEntropy C S :=
  Finset.sum_nonneg (fun i _ => entropyW_nonneg (C.site i).weight_prob)

/-- **(c2) The entropy bound — the finite area-law shape** (scope
§7c2): the readout's presented Gibbs content is bounded by the region,
never by the configuration:
`∑ i ∈ A, entropyW (site i).weight ≤ (card A) • log (card Ω)`,
from `entropyW_le_log_card` per site. The readout's information scales
with the accessible region — the same shape the render seat's K3 was
answered by, now in the configuration vocabulary, proved at this seat
(K-READOUT-RELABEL: proved here, not borrowed). -/
theorem readoutEntropy_le (C : TetsiteConfiguration Ω)
    (S : Finset C.ι) :
    readoutEntropy C S
      ≤ (accessibleRegion C S).card • Real.log (Fintype.card Ω : ℝ) := by
  unfold readoutEntropy
  rw [← Finset.sum_const]
  exact Finset.sum_le_sum (fun i _ =>
    entropyW_le_log_card (C.site i).weight_prob)

/-- **(c2, strict form) The named deficit:** if some site outside the
accessible region has positive entropy, the readout's presented
entropy is *strictly* less than the whole configuration's total site
entropy — the whole exceeds the readout by the outside sites'
contribution, a named, computable deficit. This is a comparison
theorem, not a definition: the total appears here, in a theorem, never
in the readout's definition (scope §4, clause 3). -/
theorem readoutEntropy_lt_total_of_outside_pos
    (C : TetsiteConfiguration Ω) [Fintype C.ι] (S : Finset C.ι)
    {j : C.ι} (hj : j ∉ accessibleRegion C S)
    (hpos : 0 < entropyW (C.site j).weight) :
    readoutEntropy C S
      < ∑ i, entropyW (C.site i).weight := by
  letI := Classical.decEq C.ι
  have hnonneg : ∀ i, 0 ≤ entropyW (C.site i).weight :=
    fun i => entropyW_nonneg (C.site i).weight_prob
  have hsplit := Finset.sum_add_sum_compl (accessibleRegion C S)
    (fun i => entropyW (C.site i).weight)
  have hle : entropyW (C.site j).weight
      ≤ ∑ i ∈ (accessibleRegion C S)ᶜ, entropyW (C.site i).weight :=
    Finset.single_le_sum (fun i _ => hnonneg i)
      (Finset.mem_compl.mpr hj)
  unfold readoutEntropy
  linarith

/-- Empty reader, zero presented entropy (degenerate case): the empty
readout presents nothing. -/
theorem readoutEntropy_empty (C : TetsiteConfiguration Ω) :
    readoutEntropy C ∅ = 0 := by
  unfold readoutEntropy
  rw [accessibleRegion_empty]
  simp

/-! ## Loss, by exhibition (scope §7c1: the primary loss theorem)

Two layers, each exhibited at the Bool seat (E-3), not merely asserted:
(i) outside the region, everything is lost; (ii) inside the region, the
structural carriers (seat, pair) are lost. Together they are the
standing compiled watch against K-READOUT-OMNISCIENCE: the readout map
is many-to-one, with named witnesses. -/

/-- **Exhibition variant, flat charge:** `tetsiteBool` with its charge
replaced by the zero charge — a genuinely different Tetsite (its sign
split is everywhere `0`, where `tetsiteBool` attains both signs),
carrying the same weight. -/
noncomputable def tetsiteBoolFlatCharge : Tetsite Bool :=
  { tetsiteBool with charge := fun _ => 0 }

/-- The flat-charge variant really is a different Tetsite from
`tetsiteBool`: their charges differ at `true`. -/
theorem tetsiteBoolFlatCharge_ne : tetsiteBoolFlatCharge ≠ tetsiteBool := by
  intro h
  have h1 := congrArg (fun t : Tetsite Bool => t.charge true) h
  simp [tetsiteBoolFlatCharge, tetsiteBool] at h1

/-- **Exhibition variant, second pair:** `tetsiteBool` with its pair
replaced by `scalarThetPair 2` — same seat, same charge, same weight;
only the pair (a structural carrier, invisible to the spectral face)
differs. -/
noncomputable def tetsiteBoolPair2 : Tetsite Bool :=
  { tetsiteBool with
    pair := scalarThetPair 2
    pair_adjoint := scalarThetPair_adjoint 2 }

/-- The pair variant really is a different Tetsite from `tetsiteBool`:
their pairs differ (`scalarThetPair 1 ≠ scalarThetPair 2`, by the
pairs' `theta` at `1` — the PP-1 argument, reproved here at this seat). -/
theorem tetsiteBoolPair2_ne : tetsiteBoolPair2 ≠ tetsiteBool := by
  intro h
  have h1 := congrArg (fun t : Tetsite Bool => t.pair.theta 1) h
  simp [tetsiteBoolPair2, tetsiteBool, scalarThetPair] at h1

/-- …yet the pair variant has *exactly* the spectral face of
`tetsiteBool`: charge and weight are unchanged, and the face reads
charge and weight only. -/
theorem spectralFace_tetsiteBoolPair2 :
    spectralFace tetsiteBoolPair2 = spectralFace tetsiteBool :=
  spectralFace_eq_of_charge_weight rfl rfl

/-- **The base exhibition configuration** (Bool seat, two sites, no
adjacency, both sites `tetsiteBool`). -/
noncomputable def readoutExhibitBase : TetsiteConfiguration Bool where
  ι := Fin 2
  finite := Fin.fintype 2
  site := fun _ => tetsiteBool
  adj := ⊥

/-- **The outside-varied exhibition configuration:** identical to the
base except at site `1`, which carries the flat-charge variant. -/
noncomputable def readoutExhibitOutside : TetsiteConfiguration Bool where
  ι := Fin 2
  finite := Fin.fintype 2
  site := fun i => if i = 0 then tetsiteBool else tetsiteBoolFlatCharge
  adj := ⊥

/-- **The inside-varied exhibition configuration** (Bool seat, one
site): the single site carries the pair variant. -/
noncomputable def readoutExhibitPair : TetsiteConfiguration Bool where
  ι := Fin 1
  finite := Fin.fintype 1
  site := fun _ => tetsiteBoolPair2
  adj := ⊥

/-- **The base one-site exhibition configuration:** the single site
carries `tetsiteBool` itself. -/
noncomputable def readoutExhibitBaseOne : TetsiteConfiguration Bool where
  ι := Fin 1
  finite := Fin.fintype 1
  site := fun _ => tetsiteBool
  adj := ⊥

/-- **(c1)(i) LOSS, OUTSIDE THE REGION — exhibited.** With reader
`{0}` and no adjacency, the accessible region is `{0}` in both
configurations; the two configurations are *different* (they differ at
site `1`, outside the region), yet their accessible regions are equal
and their spectral faces agree at every accessible site — by
`spectralReadout_eq_of_agree_on_region` their readouts are
indistinguishable. Outside the region, everything is lost. -/
theorem loss_outside_region :
    readoutExhibitOutside ≠ readoutExhibitBase
      ∧ accessibleRegion readoutExhibitOutside
            ({(0 : Fin 2)} : Finset (Fin 2))
          = accessibleRegion readoutExhibitBase
            ({(0 : Fin 2)} : Finset (Fin 2))
      ∧ ∀ i ∈ accessibleRegion readoutExhibitBase
            ({(0 : Fin 2)} : Finset (Fin 2)),
          spectralFace (readoutExhibitOutside.site i)
            = spectralFace (readoutExhibitBase.site i) := by
  have hA_out : accessibleRegion readoutExhibitOutside
        ({(0 : Fin 2)} : Finset (Fin 2))
      = ({(0 : Fin 2)} : Finset (Fin 2)) :=
    accessibleRegion_eq_of_adj_bot rfl _
  have hA_base : accessibleRegion readoutExhibitBase
        ({(0 : Fin 2)} : Finset (Fin 2))
      = ({(0 : Fin 2)} : Finset (Fin 2)) :=
    accessibleRegion_eq_of_adj_bot rfl _
  refine ⟨?_, by rw [hA_out, hA_base], ?_⟩
  · intro h
    change (⟨Fin 2, Fin.fintype 2,
        (fun i => if i = 0 then tetsiteBool else tetsiteBoolFlatCharge),
        ⊥⟩ : TetsiteConfiguration Bool)
      = ⟨Fin 2, Fin.fintype 2, (fun _ => tetsiteBool), ⊥⟩ at h
    injection h with _ _ hsite _
    have h2 : (if (1 : Fin 2) = 0 then tetsiteBool
        else tetsiteBoolFlatCharge) = tetsiteBool :=
      congrFun hsite (1 : Fin 2)
    rw [if_neg (by decide : (1 : Fin 2) ≠ 0)] at h2
    exact tetsiteBoolFlatCharge_ne h2
  · intro i hi
    rw [hA_base] at hi
    have hi0 : i = (0 : Fin 2) := Finset.mem_singleton.mp hi
    rw [hi0]
    show spectralFace (readoutExhibitOutside.site (0 : Fin 2))
      = spectralFace (readoutExhibitBase.site (0 : Fin 2))
    rfl

/-- **(c1)(ii) LOSS, INSIDE THE REGION — exhibited.** With reader
`{0}` on a one-site configuration, the site is *inside* the accessible
region in both configurations; the configurations are *different*
(their pairs differ), yet their accessible regions are equal and their
spectral faces agree at the accessible site — by
`spectralReadout_eq_of_agree_on_region` their readouts are
indistinguishable. Inside the region, the structural carriers are
lost: the display is a face, not the thing. -/
theorem loss_inside_region_carriers :
    readoutExhibitPair ≠ readoutExhibitBaseOne
      ∧ accessibleRegion readoutExhibitPair
            ({(0 : Fin 1)} : Finset (Fin 1))
          = accessibleRegion readoutExhibitBaseOne
            ({(0 : Fin 1)} : Finset (Fin 1))
      ∧ ∀ i ∈ accessibleRegion readoutExhibitBaseOne
            ({(0 : Fin 1)} : Finset (Fin 1)),
          spectralFace (readoutExhibitPair.site i)
            = spectralFace (readoutExhibitBaseOne.site i) := by
  have hA_pair : accessibleRegion readoutExhibitPair
        ({(0 : Fin 1)} : Finset (Fin 1))
      = ({(0 : Fin 1)} : Finset (Fin 1)) :=
    accessibleRegion_eq_of_adj_bot rfl _
  have hA_base : accessibleRegion readoutExhibitBaseOne
        ({(0 : Fin 1)} : Finset (Fin 1))
      = ({(0 : Fin 1)} : Finset (Fin 1)) :=
    accessibleRegion_eq_of_adj_bot rfl _
  refine ⟨?_, by rw [hA_pair, hA_base], ?_⟩
  · intro h
    change (⟨Fin 1, Fin.fintype 1, (fun _ => tetsiteBoolPair2),
        ⊥⟩ : TetsiteConfiguration Bool)
      = ⟨Fin 1, Fin.fintype 1, (fun _ => tetsiteBool), ⊥⟩ at h
    injection h with _ _ hsite _
    have h2 : tetsiteBoolPair2 = tetsiteBool :=
      congrFun hsite (0 : Fin 1)
    exact tetsiteBoolPair2_ne h2
  · intro i hi
    rw [hA_base] at hi
    have hi0 : i = (0 : Fin 1) := Finset.mem_singleton.mp hi
    rw [hi0]
    show spectralFace (readoutExhibitPair.site (0 : Fin 1))
      = spectralFace (readoutExhibitBaseOne.site (0 : Fin 1))
    exact spectralFace_tetsiteBoolPair2

end ThetLogos
