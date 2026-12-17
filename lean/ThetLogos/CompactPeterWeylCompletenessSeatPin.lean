import ThetLogos.PeterWeylGroupingSeatPin
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.ZMod

/-!
# CompactPeterWeylCompletenessSeatPin — abstract compact
Peter–Weyl completeness hypotheses: grouping, extraction,
and the L2 density shadow, with the finite-only kills

**NO CLAIM. Dials 1/4, moved 0. Separate lane file: not imported
into the root, not committed, not pushed, no census change.
Zero sorry target.**

## The seat, stated exactly

`PeterWeylGroupingSeatPin` pins grouping and extraction for a
**finite** group. This file states the **abstract compact-group
hypotheses** that seat points at, and proves exactly what
follows from them — no more. The data, all hypotheses on the
face of the theorems, are:

* a compact topological group `G` (compactness is part of the
  seat; the arguments consume continuity / unitarity /
  summability, exactly as in `CompactCharacterExpansionSeatPin`);
* a family `φ : ι → G → ℂ` of continuous one-dimensional
  unitary characters (`IsUnitaryChar`, hence `‖φ i g‖ = 1`);
* a grouping: a labelling `lab : ι → L`, a section
  `rep : L → ι` (`lab (rep l) = l`), and **constancy on
  fibres** (`lab i = lab j → φ i = φ j`);
* **summable completeness** (`SummableComplete φ`): every
  continuous class function on `G` admits a summable
  complex-coefficient expansion in the family. This is a
  *hypothesis on the family*, stated and transported — no
  Peter–Weyl completeness theorem for any concrete compact
  group or family is proved or claimed;
* for extraction, an abstract pairing `P : (G → ℂ) → (G → ℂ)
  → ℂ` (the would-be `L²(G, Haar)` pairing; no Haar measure
  is constructed) which is finite-sum linear in its first
  slot and orthonormal on the grouped family.

## What is proved

* The grouped feature `groupedFeature φ rep l = φ (rep l)`
  does not depend on the section, under constancy.
* **Finite grouping**: a finite expansion over any finset
  `s` is exactly its grouped expansion over `s.image lab`,
  with coefficients totalled over fibres
  (`groupedCoeffFin`).
* **L2 density shadow**: summable completeness implies
  `L2DensityShadow φ` — every continuous class function is
  approximated, uniformly in `g` (hence in any normalized
  `L²` norm dominated by the sup bound; no Haar integral is
  constructed here), by *finite* expansions in the family.
  Density is grouping-invariant: the family is dense iff
  its grouping is, and in particular summable completeness
  of the original family gives density of the grouped
  family — the grouped Peter–Weyl shadow.
* **Grouped extraction**: pairing a finite grouped expansion
  against a grouped feature recovers exactly its coefficient
  (for labels in the support; `0` outside), and grouped
  coefficients of a finite expansion are unique on the
  support. Grouped orthonormality follows from original
  orthonormality, via injectivity of the section.

## Kills, on the face

* **Finite-only kill (density)**: the trivial feature alone
  (`Unit → Multiplicative (ZMod 2) → ℂ`, constant `1`) has
  no density shadow: the sign character is a continuous
  class function at uniform distance `≥ 1/2` from every
  constant expansion. A finite subfamily — however well it
  behaves on its own span — does not cover the class
  functions of a compact group.
* **Finite-only kill (completeness)**: the same trivial
  family is not summably complete: the sign character
  admits no summable expansion in it. Together with
  `kill_constant_family_not_expansionComplete` (the finite
  seat's version), finite-only data fail completeness in
  both the finite and the compact formulations.
* **Duplicate kill** (imported, restated): two distinct
  labels carrying the same character have pairing `1 ≠ 0`;
  unmerged duplicates break grouped orthonormality, hence
  extraction — grouping must merge them first.

## Fence

Abstract hypothesis seat only: completeness, orthonormality
of the pairing, and the pairing itself are assumed, not
constructed. Nothing here proves Peter–Weyl for a general
compact group, constructs Haar measure or an `L²` space,
treats matrix coefficients of higher-dimensional
representations (the features are one-dimensional
characters), or is a continuum Yang–Mills,
Osterwalder–Schrader, or mass-gap statement. Those remain
FRONTIER.
-/

namespace ThetLogos

open Finset Filter Topology

section GroupingCompact

variable {G ι L : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [DecidableEq ι]
  [DecidableEq L]

/-- The grouped feature: the feature of the chosen
representative of the label `l`. Well-defined under
constancy on fibres (`groupedFeature_independent`). -/
def groupedFeature (φ : ι → G → ℂ) (rep : L → ι) (l : L) :
    G → ℂ :=
  φ (rep l)

/-- The grouped coefficient over a finite support: the total
coefficient of all indices in `s` carrying the label `l`. -/
def groupedCoeffFin (s : Finset ι) (lab : ι → L) (c : ι → ℂ)
    (l : L) : ℂ :=
  ∑ i ∈ s.filter (fun i => lab i = l), c i

/-- A section is injective: representatives of distinct
labels are distinct indices. -/
theorem compactRep_injective (lab : ι → L) (rep : L → ι)
    (hrep : ∀ l, lab (rep l) = l) :
    Function.Injective rep := by
  intro l m h
  calc l = lab (rep l) := (hrep l).symm
    _ = lab (rep m) := congrArg lab h
    _ = m := hrep m

/-- **The grouped feature does not depend on the section**,
under constancy of the features on fibres. -/
theorem groupedFeature_independent (φ : ι → G → ℂ)
    (lab : ι → L)
    (hconst : ∀ i j, lab i = lab j → φ i = φ j)
    (rep rep' : L → ι) (hrep : ∀ l, lab (rep l) = l)
    (hrep' : ∀ l, lab (rep' l) = l) (l : L) :
    groupedFeature φ rep l = groupedFeature φ rep' l :=
  hconst _ _ (by rw [hrep l, hrep' l])

/-- **Fibre finite expansion.** Over one fibre of a finite
support, all features agree with the representative's, so
the fibre contributes exactly the grouped coefficient times
the grouped feature. -/
theorem fibre_finite_expansion (φ : ι → G → ℂ) (lab : ι → L)
    (hconst : ∀ i j, lab i = lab j → φ i = φ j)
    (rep : L → ι) (hrep : ∀ l, lab (rep l) = l)
    (s : Finset ι) (c : ι → ℂ) (l : L) (g : G) :
    (∑ i ∈ s.filter (fun i => lab i = l), c i * φ i g)
      = groupedCoeffFin s lab c l
          * groupedFeature φ rep l g := by
  unfold groupedCoeffFin groupedFeature
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hlab : lab i = lab (rep l) := by
    have hi' : lab i = l := (Finset.mem_filter.mp hi).2
    rw [hi', hrep l]
  rw [hconst i (rep l) hlab]

/-- **Finite grouping.** A finite expansion over any finset
is exactly its grouped expansion: same function, coefficients
totalled over fibres, one feature per label in the image. -/
theorem finite_expansion_eq_grouped (φ : ι → G → ℂ)
    (lab : ι → L)
    (hconst : ∀ i j, lab i = lab j → φ i = φ j)
    (rep : L → ι) (hrep : ∀ l, lab (rep l) = l)
    (s : Finset ι) (c : ι → ℂ) (g : G) :
    (∑ i ∈ s, c i * φ i g)
      = ∑ l ∈ s.image lab,
          groupedCoeffFin s lab c l
            * groupedFeature φ rep l g := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := lab) (s := s) (t := s.image lab)
    (fun i hi => Finset.mem_image_of_mem lab hi)
    (fun i => c i * φ i g)]
  apply Finset.sum_congr rfl
  intro l _
  exact fibre_finite_expansion φ lab hconst rep hrep s c l g

end GroupingCompact

section CompletenessDensity

variable {G ι L : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [DecidableEq ι]
  [DecidableEq L]

/-- **Summable completeness** of a feature family on a
compact group: every continuous class function admits a
summable complex-coefficient expansion in the features.
A hypothesis on the family, not a theorem about any
concrete family (see the kills). -/
def SummableComplete (φ : ι → G → ℂ) : Prop :=
  ∀ f : G → ℂ, Continuous f
    → (∀ a g : G, f (a * g * a⁻¹) = f g)
    → ∃ c : ι → ℂ, Summable c
        ∧ ∀ g : G, f g = ∑' i, c i * φ i g

/-- **L2 density shadow** of a feature family: every
continuous class function is approximated by finite
expansions in the family, with an error bound uniform in
`g` — hence bounding any normalized `L²` norm dominated
by the sup bound. No Haar integral is constructed; this
is the density *shadow* the Peter–Weyl route consumes. -/
def L2DensityShadow (φ : ι → G → ℂ) : Prop :=
  ∀ f : G → ℂ, Continuous f
    → (∀ a g : G, f (a * g * a⁻¹) = f g)
    → ∀ ε : ℝ, 0 < ε
    → ∃ (s : Finset ι) (c : ι → ℂ),
        ∀ g : G, ‖f g - ∑ i ∈ s, c i * φ i g‖ < ε

/-- Unitarity in norm form: a unitary character has
norm `1` everywhere. -/
theorem unitaryChar_norm (φ : ι → G → ℂ)
    (hchar : ∀ i, IsUnitaryChar (φ i)) (i : ι) (g : G) :
    ‖φ i g‖ = 1 := by
  have h := (hchar i).mul_conj g
  have hnorm : ‖φ i g‖ ^ 2 = 1 := by
    have h2 := congrArg Norm.norm h
    simp only [norm_mul, Complex.norm_conj, norm_one] at h2
    rw [← h2, sq]
  rcases sq_eq_one_iff.mp hnorm with h1 | h1
  · exact h1
  · have := norm_nonneg (φ i g)
    linarith

/-- Summability of the expansion terms at every point,
from summability of the coefficients and unitarity. -/
theorem summable_expansion_term (φ : ι → G → ℂ)
    (hchar : ∀ i, IsUnitaryChar (φ i))
    {c : ι → ℂ} (hc : Summable c) (g : G) :
    Summable fun i => c i * φ i g := by
  apply Summable.of_norm_bounded hc.norm
  intro i
  rw [norm_mul, unitaryChar_norm φ hchar i g, mul_one]

/-- **Summable completeness implies the L2 density
shadow.** The finite partial sums of a summable expansion
approximate uniformly: the tail is bounded by the tail of
the summable real series `‖c i‖`, since every feature has
norm `1`. -/
theorem density_of_summableComplete (φ : ι → G → ℂ)
    (hchar : ∀ i, IsUnitaryChar (φ i))
    (hcomp : SummableComplete φ) :
    L2DensityShadow φ := by
  intro f hfcont hfclass ε hε
  obtain ⟨c, hc, hf⟩ := hcomp f hfcont hfclass
  have hA : Summable fun i => ‖c i‖ := summable_norm_iff.mpr hc
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hA
    (ε / 2) (half_pos hε)
  refine ⟨s, c, fun g => ?_⟩
  have hsumg := summable_expansion_term φ hchar hc g
  have hcompl := hsumg.sum_add_tsum_subtype_compl s
  have hdiff : f g - ∑ i ∈ s, c i * φ i g
      = ∑' b : {i // i ∉ s}, c b.1 * φ b.1 g := by
    rw [hf g, ← hcompl]
    simp [add_sub_cancel_left]
  have hnormcompl : ‖∑' b : {i // i ∉ s}, c b.1 * φ b.1 g‖
      ≤ ∑' b : {i // i ∉ s}, ‖c b.1‖ := by
    calc ‖∑' b : {i // i ∉ s}, c b.1 * φ b.1 g‖
        ≤ ∑' b : {i // i ∉ s}, ‖c b.1 * φ b.1 g‖ :=
          norm_tsum_le_tsum_norm (summable_norm_iff.mpr (hsumg.subtype _))
      _ = ∑' b : {i // i ∉ s}, ‖c b.1‖ := by
          apply tsum_congr
          intro b
          rw [norm_mul, unitaryChar_norm φ hchar b.1 g, mul_one]
  have htailA : ∑' b : {i // i ∉ s}, ‖c b.1‖ ≤ ε / 2 := by
    apply Summable.tsum_le_of_sum_le (hA.subtype _)
    intro u
    simp only [Function.comp_apply]
    have hdisj : Disjoint (u.image Subtype.val) s := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hi1
      exact b.2 (hb ▸ hi2)
    have hlt := hs (u.image Subtype.val) hdisj
    rw [Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg
        fun _ _ => norm_nonneg _)] at hlt
    have himage : (∑ b ∈ u, ‖c b.1‖)
        = ∑ i ∈ u.image Subtype.val, ‖c i‖ := by
      rw [Finset.sum_image]
      intro x _ y _ h
      exact Subtype.ext h
    rw [himage]
    exact hlt.le
  rw [hdiff]
  calc ‖∑' b : {i // i ∉ s}, c b.1 * φ b.1 g‖
      ≤ ∑' b : {i // i ∉ s}, ‖c b.1‖ := hnormcompl
    _ ≤ ε / 2 := htailA
    _ < ε := half_lt_self hε

/-- **Density transports forward under grouping**: a dense
family groups to a dense grouped family — the finite
grouped expansion over `s.image lab` is the original finite
expansion, pointwise. -/
theorem density_grouped_of_density (φ : ι → G → ℂ)
    (lab : ι → L)
    (hconst : ∀ i j, lab i = lab j → φ i = φ j)
    (rep : L → ι) (hrep : ∀ l, lab (rep l) = l)
    (hdense : L2DensityShadow φ) :
    L2DensityShadow (groupedFeature φ rep) := by
  intro f hfcont hfclass ε hε
  obtain ⟨s, c, hc⟩ := hdense f hfcont hfclass ε hε
  refine ⟨s.image lab, groupedCoeffFin s lab c, fun g => ?_⟩
  have heq : (∑ l ∈ s.image lab,
        groupedCoeffFin s lab c l * groupedFeature φ rep l g)
      = ∑ i ∈ s, c i * φ i g :=
    (finite_expansion_eq_grouped φ lab hconst rep hrep s c g).symm
  rw [heq]
  exact hc g

/-- The lifted coefficient of a grouped finite expansion:
the coefficient of the representative, spread over indices. -/
def liftedCoeff (rep : L → ι) (t : Finset L) (d : L → ℂ)
    (i : ι) : ℂ :=
  ∑ l ∈ t.filter (fun l => rep l = i), d l

theorem liftedCoeff_rep (rep : L → ι)
    (hinj : Function.Injective rep)
    (t : Finset L) (d : L → ℂ) {l : L} (hl : l ∈ t) :
    liftedCoeff rep t d (rep l) = d l := by
  unfold liftedCoeff
  have hfilter : t.filter (fun l' => rep l' = rep l) = {l} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hxx⟩
      exact hinj hxx
    · intro hxx
      rw [hxx]
      exact ⟨hl, rfl⟩
  rw [hfilter, Finset.sum_singleton]

/-- **Density transports backward under grouping**: if the
grouped family is dense, so is the original — support a
grouped expansion on the representatives. -/
theorem density_of_density_grouped (φ : ι → G → ℂ)
    (lab : ι → L)
    (rep : L → ι) (hrep : ∀ l, lab (rep l) = l)
    (hdense : L2DensityShadow (groupedFeature φ rep)) :
    L2DensityShadow φ := by
  intro f hfcont hfclass ε hε
  obtain ⟨t, d, hd⟩ := hdense f hfcont hfclass ε hε
  have hinj := compactRep_injective lab rep hrep
  refine ⟨t.image rep, liftedCoeff rep t d, fun g => ?_⟩
  have heq : (∑ i ∈ t.image rep,
        liftedCoeff rep t d i * φ i g)
      = ∑ l ∈ t, d l * groupedFeature φ rep l g := by
    rw [Finset.sum_image (fun x _ y _ h => hinj h)]
    apply Finset.sum_congr rfl
    intro l hl
    rw [liftedCoeff_rep rep hinj t d hl]
    rfl
  rw [heq]
  exact hd g

/-- **The L2 density shadow is grouping-invariant**: the
original family is dense iff its grouping is. -/
theorem density_iff_grouped (φ : ι → G → ℂ) (lab : ι → L)
    (hconst : ∀ i j, lab i = lab j → φ i = φ j)
    (rep : L → ι) (hrep : ∀ l, lab (rep l) = l) :
    L2DensityShadow φ
      ↔ L2DensityShadow (groupedFeature φ rep) :=
  ⟨density_grouped_of_density φ lab hconst rep hrep,
    density_of_density_grouped φ lab rep hrep⟩

/-- **Grouped Peter–Weyl density shadow**: summable
completeness of the original family gives density of the
grouped family. Completeness is the hypothesis; density of
the grouped features is what follows. -/
theorem grouped_density_of_summableComplete
    (φ : ι → G → ℂ) (lab : ι → L)
    (hchar : ∀ i, IsUnitaryChar (φ i))
    (hconst : ∀ i j, lab i = lab j → φ i = φ j)
    (rep : L → ι) (hrep : ∀ l, lab (rep l) = l)
    (hcomp : SummableComplete φ) :
    L2DensityShadow (groupedFeature φ rep) :=
  density_grouped_of_density φ lab hconst rep hrep
    (density_of_summableComplete φ hchar hcomp)

end CompletenessDensity

section Extraction

variable {G ι L : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [DecidableEq ι]
  [DecidableEq L]
  (P : (G → ℂ) → (G → ℂ) → ℂ)

/-- **Grouped coefficient extraction.** Pairing a finite
grouped expansion against a grouped feature recovers
exactly the grouped coefficient: the coefficient itself
for labels in the support, `0` outside. The pairing is
assumed finite-sum linear in its first slot and the
grouped family orthonormal for it — the two hypotheses
extraction consumes, on the face. -/
theorem compact_grouped_coeff_extraction
    (φ : ι → G → ℂ) (rep : L → ι)
    (hPsum : ∀ (t : Finset L) (c : L → ℂ) (ψ : G → ℂ),
      P (fun g => ∑ l ∈ t, c l * groupedFeature φ rep l g) ψ
        = ∑ l ∈ t, c l * P (groupedFeature φ rep l) ψ)
    (horth : ∀ l m, P (groupedFeature φ rep l)
        (groupedFeature φ rep m) = if l = m then 1 else 0)
    (t : Finset L) (c : L → ℂ) (j : L) :
    P (fun g => ∑ l ∈ t, c l * groupedFeature φ rep l g)
        (groupedFeature φ rep j)
      = if j ∈ t then c j else 0 := by
  rw [hPsum]
  have hterm : ∀ l ∈ t, c l * P (groupedFeature φ rep l)
        (groupedFeature φ rep j)
      = if j = l then c l else 0 := by
    intro l _
    rw [horth]
    by_cases h : l = j
    · subst h
      simp
    · have hjl : ¬ j = l := fun e => h e.symm
      simp [h, hjl]
  rw [Finset.sum_congr rfl hterm]
  exact Finset.sum_ite_eq t j c

/-- Grouped coefficients of a finite grouped expansion are
unique on the support, by extraction. -/
theorem compact_grouped_coeff_unique
    (φ : ι → G → ℂ) (rep : L → ι)
    (hPsum : ∀ (t : Finset L) (c : L → ℂ) (ψ : G → ℂ),
      P (fun g => ∑ l ∈ t, c l * groupedFeature φ rep l g) ψ
        = ∑ l ∈ t, c l * P (groupedFeature φ rep l) ψ)
    (horth : ∀ l m, P (groupedFeature φ rep l)
        (groupedFeature φ rep m) = if l = m then 1 else 0)
    (t : Finset L) (c d : L → ℂ)
    (h : (fun g => ∑ l ∈ t, c l * groupedFeature φ rep l g)
        = fun g => ∑ l ∈ t, d l * groupedFeature φ rep l g)
    {j : L} (hj : j ∈ t) :
    c j = d j := by
  have h1 := compact_grouped_coeff_extraction P φ rep hPsum
    horth t c j
  have h2 := compact_grouped_coeff_extraction P φ rep hPsum
    horth t d j
  rw [h, if_pos hj] at h1
  rw [if_pos hj] at h2
  rw [← h1, ← h2]

/-- **Grouped orthonormality from original
orthonormality**: merging an orthonormal family along a
labelling keeps pairwise orthonormality of the grouped
family, since a section is injective. -/
theorem compact_grouped_orthonormal_of_original
    (φ : ι → G → ℂ) (lab : ι → L)
    (rep : L → ι) (hrep : ∀ l, lab (rep l) = l)
    (horth : ∀ i j, P (φ i) (φ j) = if i = j then 1 else 0)
    (l m : L) :
    P (groupedFeature φ rep l) (groupedFeature φ rep m)
      = if l = m then 1 else 0 := by
  have hinj := compactRep_injective lab rep hrep
  unfold groupedFeature
  rw [horth]
  by_cases h : l = m
  · subst h
    rw [if_pos rfl, if_pos rfl]
  · rw [if_neg h, if_neg (fun heq => h (hinj heq))]

end Extraction

section Kills

/-- **Kill: finite-only data have no density shadow.**
The trivial feature alone on `Multiplicative (ZMod 2)`:
every finite expansion in it is a constant function, and
the sign character — a continuous class function — stays
at uniform distance at least `1/2` from every constant.
A finite subfamily does not cover the class functions. -/
theorem kill_finite_only_no_density_shadow :
    ¬ L2DensityShadow
        (fun _ : Unit => fun _ : Multiplicative (ZMod 2) =>
          (1 : ℂ)) := by
  intro hdense
  obtain ⟨s, c, hc⟩ := hdense wilsonSignChar
    continuous_of_discreteTopology
    (fun a g => wilsonSignChar_isUnitaryChar.conj a g)
    (1 / 2) (by norm_num)
  set v : ℂ := ∑ i ∈ s, c i * (1 : ℂ) with hv
  have hsum : ∀ g : Multiplicative (ZMod 2),
      (∑ i ∈ s, c i
        * (fun _ : Unit => fun _ : Multiplicative (ZMod 2) =>
            (1 : ℂ)) i g) = v := by
    intro g
    simp [hv]
  have hw1 : wilsonSignChar (1 : Multiplicative (ZMod 2))
      = 1 := by simp [wilsonSignChar]
  have hw2 : wilsonSignChar (Multiplicative.ofAdd 1) = -1 := by
    simp [wilsonSignChar,
      show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide]
  have h1 : ‖(1 : ℂ) - v‖ < 1 / 2 := by
    have h := hc 1
    rw [hsum 1, hw1] at h
    exact h
  have h2 : ‖(-1 : ℂ) - v‖ < 1 / 2 := by
    have h := hc (Multiplicative.ofAdd 1)
    rw [hsum (Multiplicative.ofAdd 1), hw2] at h
    exact h
  have hkey : (2 : ℝ) ≤ ‖(1 : ℂ) - v‖ + ‖(-1 : ℂ) - v‖ := by
    have hsub : ((1 : ℂ) - v) - ((-1 : ℂ) - v) = 2 := by ring
    calc (2 : ℝ) = ‖(2 : ℂ)‖ := by norm_num
      _ = ‖((1 : ℂ) - v) - ((-1 : ℂ) - v)‖ := by rw [hsub]
      _ ≤ ‖(1 : ℂ) - v‖ + ‖(-1 : ℂ) - v‖ := norm_sub_le _ _
  linarith

/-- **Kill: finite-only data are not summably complete.**
The sign character admits no summable expansion in the
trivial feature alone: any such expansion is the constant
`c ()`, which cannot equal both `1` and `-1`. -/
theorem kill_finite_only_not_summableComplete :
    ¬ SummableComplete
        (fun _ : Unit => fun _ : Multiplicative (ZMod 2) =>
          (1 : ℂ)) := by
  intro hcomp
  obtain ⟨c, _, hc⟩ := hcomp wilsonSignChar
    continuous_of_discreteTopology
    (fun a g => wilsonSignChar_isUnitaryChar.conj a g)
  have h1 := hc 1
  have h2 := hc (Multiplicative.ofAdd 1)
  simp [wilsonSignChar,
    show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide]
    at h1 h2
  rw [← h1] at h2
  norm_num at h2

/-- The finite-only kills, bundled with the finite seat's
completeness kill: the trivial family fails completeness
in the finite formulation (`ExpansionComplete`), in the
summable compact formulation, and has no density shadow. -/
theorem kill_finite_only_bundle :
    ¬ ExpansionComplete
        (fun _ : Fin 1 => fun _ : Multiplicative (ZMod 2) =>
          (1 : ℂ))
      ∧ ¬ SummableComplete
          (fun _ : Unit => fun _ : Multiplicative (ZMod 2) =>
            (1 : ℂ))
      ∧ ¬ L2DensityShadow
          (fun _ : Unit => fun _ : Multiplicative (ZMod 2) =>
            (1 : ℂ)) :=
  ⟨kill_constant_family_not_expansionComplete,
    kill_finite_only_not_summableComplete,
    kill_finite_only_no_density_shadow⟩

/-- **Kill: duplicates cannot be kept apart** (restated
from the finite grouping seat). Two distinct labels
carrying the same constant character have pairing `1`,
not the `0` grouped orthonormality requires: duplicates
must be merged before extraction. -/
theorem kill_duplicate_labels_break_grouped_orthonormality :
    charPairing (fun _ : Unit => (1 : ℂ))
        (fun _ : Unit => (1 : ℂ)) = 1
      ∧ (if (0 : Fin 2) = 1 then (1 : ℂ) else 0) = 0 :=
  kill_duplicate_labels_not_orthogonal

end Kills

end ThetLogos
