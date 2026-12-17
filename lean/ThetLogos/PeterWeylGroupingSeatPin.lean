import ThetLogos.WilsonCharacterExpansionSeatPin

/-!
# PeterWeylGroupingSeatPin — finite-group irreducible grouping:
coefficient extraction from a character expansion, grouped
completeness, and the reducible / duplicate kills

**NO CLAIM. Dials 1/4, moved 0. Separate lane file: not imported
into the root, not committed, not pushed, no census change.
Zero sorry target.**

## The seat, stated exactly

`PeterWeylCharacterSeatPin` pins character orthogonality and
coefficient extraction for a finite family of characters of a
**finite** group, indexed by `ι`. This file pins the next step:
**grouping**. A labelling `lab : ι → L` groups the indices, a
section `rep : L → ι` (`lab (rep l) = l`) picks a representative
of each group, and the grouping hypothesis is

* **constancy on fibres**: indices with the same label carry
  the *same* character (`lab i = lab j → χ i = χ j`).

Under constancy, the grouped character `χ (rep l)` does not
depend on the choice of section, the grouped coefficient
`groupedCoeff lab c l = ∑ i ∈ lab ⁻¹' {l}, c i` is the total
coefficient of the group, and the original expansion is exactly
the grouped expansion. If the grouped characters are pairwise
orthonormal for `charPairing` — which follows either from
orthonormality of the original family, or, for irreducible
representations, from irreducibility plus separation of
distinct labels by non-equivalence — then pairing the expansion
against a grouped character **extracts the grouped coefficient**
exactly, grouped coefficients are unique, and a Parseval
identity holds for real grouped coefficients.

**Finite completeness** is the spanning predicate
`ExpansionComplete χ`: every function `G → ℂ` admits a finite
expansion in the family. Grouping preserves completeness in
both directions: the original family is complete iff the
grouped family is. Completeness here is a *hypothesis on the
family*, stated and transported — no Peter–Weyl completeness
theorem for any concrete family is proved or claimed.

## Kills, on the face

* **Reducible kill**: the trivial representation on `ℂ × ℂ`
  has self-pairing `4 ≠ 1`; grouping a reducible character as
  if it were a single irreducible breaks the orthonormality
  that extraction consumes.
* **Duplicate kill**: two distinct labels carrying the same
  constant character have pairing `1 ≠ 0`; if duplicates are
  not merged into one group, grouped orthonormality fails and
  coefficients are not determined by the labels.
* **Constancy kill**: if characters are not constant on a
  fibre, grouping is false already as an identity of functions
  (on the trivial group, coefficients `(1, 1)` on characters
  `(1, -1)` expand to `0`, while the grouped expansion is `2`).
* **Completeness kill**: the constant family alone on
  `Multiplicative (ZMod 2)` does not span: the sign character
  admits no expansion in it, so an incomplete family cannot
  represent every class function, whatever extraction does on
  its own span.

## Fence

Finite group, finite families, finite sums only. Grouping is
proved for characters constant on fibres; irreducibility enters
only through the orthonormality it supplies via
`charPairing_irreducible`. This is not Peter–Weyl for a general
compact group, not a completeness theorem for irreducible
characters of any specific group, and nothing here is a
continuum Yang–Mills, Osterwalder–Schrader, or mass-gap
statement. Those remain FRONTIER.
-/

namespace ThetLogos

open Finset

section Grouping

variable {G ι L : Type*} [Group G] [Fintype G] [Fintype ι]
  [Fintype L] [DecidableEq ι] [DecidableEq L]

/-- The grouped coefficient: the total coefficient of all
indices carrying the label `l`. -/
def groupedCoeff (lab : ι → L) (c : ι → ℂ) (l : L) : ℂ :=
  ∑ i ∈ Finset.univ.filter (fun i => lab i = l), c i

/-- The grouped character: the character of the chosen
representative of the label `l`. Well-defined under constancy
on fibres (`groupedChar_independent` below). -/
def groupedChar (χ : ι → G → ℂ) (rep : L → ι) (l : L) : G → ℂ :=
  χ (rep l)

/-- A section is injective: representatives of distinct labels
are distinct indices. -/
theorem rep_injective_of_section (lab : ι → L) (rep : L → ι)
    (hrep : ∀ l, lab (rep l) = l) :
    Function.Injective rep := by
  intro l m h
  calc l = lab (rep l) := (hrep l).symm
    _ = lab (rep m) := congrArg lab h
    _ = m := hrep m

/-- **The grouped character does not depend on the section.**
Any two sections give the same grouped character, under
constancy of the characters on fibres. -/
theorem groupedChar_independent (χ : ι → G → ℂ) (lab : ι → L)
    (hconst : ∀ i j, lab i = lab j → χ i = χ j)
    (rep rep' : L → ι) (hrep : ∀ l, lab (rep l) = l)
    (hrep' : ∀ l, lab (rep' l) = l) (l : L) :
    groupedChar χ rep l = groupedChar χ rep' l :=
  hconst _ _ (by rw [hrep l, hrep' l])

/-- **Fibre expansion.** Over one fibre, all characters agree
with the representative's, so the fibre contributes exactly
the grouped coefficient times the grouped character. -/
theorem fibre_expansion (χ : ι → G → ℂ) (lab : ι → L)
    (hconst : ∀ i j, lab i = lab j → χ i = χ j)
    (rep : L → ι) (hrep : ∀ l, lab (rep l) = l)
    (c : ι → ℂ) (l : L) (g : G) :
    (∑ i ∈ Finset.univ.filter (fun i => lab i = l), c i * χ i g)
      = groupedCoeff lab c l * groupedChar χ rep l g := by
  unfold groupedCoeff groupedChar
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hlab : lab i = lab (rep l) := by
    have hi' : lab i = l := (Finset.mem_filter.mp hi).2
    rw [hi', hrep l]
  rw [hconst i (rep l) hlab]

/-- **Grouping the expansion.** A finite character expansion is
exactly its grouped expansion: same function, coefficients
totalled over fibres, one character per label. -/
theorem expansion_eq_grouped (χ : ι → G → ℂ) (lab : ι → L)
    (hconst : ∀ i j, lab i = lab j → χ i = χ j)
    (rep : L → ι) (hrep : ∀ l, lab (rep l) = l)
    (c : ι → ℂ) (g : G) :
    (∑ i, c i * χ i g)
      = ∑ l, groupedCoeff lab c l * groupedChar χ rep l g := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := lab) (s := (Finset.univ : Finset ι))
    (t := (Finset.univ : Finset L))
    (fun i _ => Finset.mem_univ (lab i))
    (fun i => c i * χ i g)]
  apply Finset.sum_congr rfl
  intro l _
  exact fibre_expansion χ lab hconst rep hrep c l g

/-- **Grouped orthonormality from original orthonormality.**
Merging duplicates of an orthonormal family — distinct labels
carrying distinct members — keeps pairwise orthonormality. -/
theorem grouped_orthonormal (χ : ι → G → ℂ) (lab : ι → L)
    (rep : L → ι) (hrep : ∀ l, lab (rep l) = l)
    (horth : ∀ i j, charPairing (χ i) (χ j)
      = if i = j then 1 else 0) (l m : L) :
    charPairing (groupedChar χ rep l) (groupedChar χ rep m)
      = if l = m then 1 else 0 := by
  have hinj := rep_injective_of_section lab rep hrep
  unfold groupedChar
  rw [horth]
  by_cases h : l = m
  · subst h
    rw [if_pos rfl, if_pos rfl]
  · rw [if_neg h, if_neg (fun heq => h (hinj heq))]

/-- **Grouped coefficient extraction.** Pairing a character
expansion against a grouped character recovers exactly the
grouped coefficient — the total coefficient of that label.
This is the step that turns grouped orthonormality into
grouped coefficients. -/
theorem grouped_coeff_eq_pairing (χ : ι → G → ℂ) (lab : ι → L)
    (hconst : ∀ i j, lab i = lab j → χ i = χ j)
    (rep : L → ι) (hrep : ∀ l, lab (rep l) = l)
    (hgrouporth : ∀ l m,
      charPairing (groupedChar χ rep l) (groupedChar χ rep m)
        = if l = m then 1 else 0)
    (c : ι → ℂ) (j : L) :
    charPairing (fun g => ∑ i, c i * χ i g) (groupedChar χ rep j)
      = groupedCoeff lab c j := by
  have hfun : (fun g => ∑ i, c i * χ i g)
      = fun g => ∑ l, groupedCoeff lab c l
          * groupedChar χ rep l g :=
    funext fun g => expansion_eq_grouped χ lab hconst rep hrep c g
  rw [hfun]
  exact charExpansion_coeff_eq_pairing _ _ hgrouporth j

/-- Grouped coefficients in an orthonormal grouped expansion
are unique. -/
theorem grouped_coeff_unique (χ : ι → G → ℂ) (lab : ι → L)
    (rep : L → ι)
    (hgrouporth : ∀ l m,
      charPairing (groupedChar χ rep l) (groupedChar χ rep m)
        = if l = m then 1 else 0)
    (d e : L → ℂ)
    (h : (fun g => ∑ l, d l * groupedChar χ rep l g)
        = fun g => ∑ l, e l * groupedChar χ rep l g) :
    d = e :=
  charExpansion_coeff_unique _ _ _ hgrouporth h

/-- Parseval shadow for grouped expansions with real
coefficients: the self-pairing is the sum of squares of the
grouped coefficients, as a nonnegative real cast. -/
theorem grouped_self_pairing_real (χ : ι → G → ℂ) (rep : L → ι)
    (hgrouporth : ∀ l m,
      charPairing (groupedChar χ rep l) (groupedChar χ rep m)
        = if l = m then 1 else 0)
    (d : L → ℝ) :
    charPairing (fun g => ∑ l, (d l : ℂ) * groupedChar χ rep l g)
        (fun g => ∑ l, (d l : ℂ) * groupedChar χ rep l g)
      = ((∑ l, (d l) ^ 2 : ℝ) : ℂ) :=
  charExpansion_self_pairing_real _ _ hgrouporth

/-! ## Finite completeness, and its transport under grouping -/

/-- **Finite completeness** of a character family: every
function on the finite group admits a finite expansion in the
family. A hypothesis on the family, not a theorem about any
concrete family (see the completeness kill). -/
def ExpansionComplete (χ : ι → G → ℂ) : Prop :=
  ∀ f : G → ℂ, ∃ c : ι → ℂ, f = fun g => ∑ i, c i * χ i g

/-- **Completeness transports forward under grouping**: a
complete family groups to a complete grouped family. -/
theorem complete_grouped_of_complete (χ : ι → G → ℂ)
    (lab : ι → L)
    (hconst : ∀ i j, lab i = lab j → χ i = χ j)
    (rep : L → ι) (hrep : ∀ l, lab (rep l) = l)
    (hcomp : ExpansionComplete χ) :
    ExpansionComplete (groupedChar χ rep) := by
  intro f
  obtain ⟨c, hc⟩ := hcomp f
  refine ⟨groupedCoeff lab c, ?_⟩
  rw [hc]
  funext g
  exact expansion_eq_grouped χ lab hconst rep hrep c g

/-- The grouped coefficient of the representative-supported
coefficients recovers the grouped value: in each fibre exactly
one index — the representative — contributes. -/
theorem groupedCoeff_rep_supported (lab : ι → L)
    (rep : L → ι) (hrep : ∀ l, lab (rep l) = l)
    (d : L → ℂ) (l : L) :
    groupedCoeff lab
        (fun i => if i = rep (lab i) then d (lab i) else 0) l
      = d l := by
  unfold groupedCoeff
  rw [Finset.sum_eq_single (rep l)]
  · rw [hrep l, if_pos rfl]
  · intro i hi hne
    have hlab : lab i = l := (Finset.mem_filter.mp hi).2
    apply if_neg
    intro heq
    apply hne
    exact heq.trans (congrArg rep hlab)
  · intro hmem
    exfalso
    apply hmem
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hrep l⟩

/-- **Completeness transports backward under grouping**: if the
grouped family is complete, so is the original — support a
grouped expansion on the representatives. -/
theorem complete_of_complete_grouped (χ : ι → G → ℂ)
    (lab : ι → L)
    (hconst : ∀ i j, lab i = lab j → χ i = χ j)
    (rep : L → ι) (hrep : ∀ l, lab (rep l) = l)
    (hcomp : ExpansionComplete (groupedChar χ rep)) :
    ExpansionComplete χ := by
  intro f
  obtain ⟨d, hd⟩ := hcomp f
  refine ⟨fun i => if i = rep (lab i) then d (lab i) else 0, ?_⟩
  rw [hd]
  funext g
  rw [expansion_eq_grouped χ lab hconst rep hrep _ g]
  apply Finset.sum_congr rfl
  intro l _
  rw [groupedCoeff_rep_supported lab rep hrep d l]

/-- **Finite completeness is grouping-invariant**: the original
family is complete iff its grouping is. -/
theorem complete_iff_grouped (χ : ι → G → ℂ) (lab : ι → L)
    (hconst : ∀ i j, lab i = lab j → χ i = χ j)
    (rep : L → ι) (hrep : ∀ l, lab (rep l) = l) :
    ExpansionComplete χ ↔ ExpansionComplete (groupedChar χ rep) :=
  ⟨complete_grouped_of_complete χ lab hconst rep hrep,
    complete_of_complete_grouped χ lab hconst rep hrep⟩

end Grouping

section IrreducibleGrouping

variable {G ι L V : Type*} [Group G] [Fintype G] [Fintype ι]
  [Fintype L] [DecidableEq ι] [DecidableEq L]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- **Grouped orthonormality from irreducibility.** For a family
of irreducible representations grouped by a labelling, with a
section `rep`, if distinct labels are separated by
non-equivalence of the representatives, the grouped characters
are pairwise orthonormal. Irreducibility supplies the
self-pairing `1` and the cross-pairing `0` via
`charPairing_irreducible`; the separation hypothesis is exactly
the statement that distinct groups are distinct irreducibles. -/
theorem grouped_orthonormal_of_irreducible
    (ρ : ι → Representation ℂ G V) (lab : ι → L)
    (rep : L → ι) (hrep : ∀ l, lab (rep l) = l)
    (hirr : ∀ i, (ρ i).IsIrreducible)
    (hsep : ∀ l m, l ≠ m →
      ¬ Nonempty (Representation.Equiv (ρ (rep m)) (ρ (rep l))))
    (l m : L) :
    charPairing (groupedChar (fun i => (ρ i).character) rep l)
        (groupedChar (fun i => (ρ i).character) rep m)
      = if l = m then 1 else 0 := by
  haveI : (ρ (rep l)).IsIrreducible := hirr (rep l)
  haveI : (ρ (rep m)).IsIrreducible := hirr (rep m)
  unfold groupedChar
  rw [charPairing_irreducible]
  by_cases h : l = m
  · subst h
    rw [if_pos ⟨Representation.Equiv.refl _⟩, if_pos rfl]
  · rw [if_neg (hsep l m h), if_neg h]

/-- **Irreducible grouping coefficient extraction.** For an
expansion in the characters of irreducible representations,
pairing against the grouped character of a label recovers the
grouped coefficient of that label, under constancy on fibres
and separation of distinct labels. -/
theorem grouped_coeff_eq_pairing_of_irreducible
    (ρ : ι → Representation ℂ G V) (lab : ι → L)
    (hconst : ∀ i j, lab i = lab j →
      (ρ i).character = (ρ j).character)
    (rep : L → ι) (hrep : ∀ l, lab (rep l) = l)
    (hirr : ∀ i, (ρ i).IsIrreducible)
    (hsep : ∀ l m, l ≠ m →
      ¬ Nonempty (Representation.Equiv (ρ (rep m)) (ρ (rep l))))
    (c : ι → ℂ) (j : L) :
    charPairing (fun g => ∑ i, c i * (ρ i).character g)
        (groupedChar (fun i => (ρ i).character) rep j)
      = groupedCoeff lab c j :=
  grouped_coeff_eq_pairing _ lab hconst rep hrep
    (fun l m => grouped_orthonormal_of_irreducible ρ lab rep hrep
      hirr hsep l m) c j

end IrreducibleGrouping

section Kills

/-- **Kill: a reducible character cannot be grouped as an
irreducible.** The trivial representation on `ℂ × ℂ` has
constant character `2` and self-pairing `4 ≠ 1`, so the
orthonormality that grouped extraction consumes fails for it. -/
theorem kill_reducible_grouped_as_irreducible :
    charPairing
        (Representation.trivial ℂ (Multiplicative (ZMod 2))
          (ℂ × ℂ)).character
        (Representation.trivial ℂ (Multiplicative (ZMod 2))
          (ℂ × ℂ)).character = 4
      ∧ ¬ charPairing
          (Representation.trivial ℂ (Multiplicative (ZMod 2))
            (ℂ × ℂ)).character
          (Representation.trivial ℂ (Multiplicative (ZMod 2))
            (ℂ × ℂ)).character = 1 := by
  refine ⟨kill_reducible_character_not_orthonormal, ?_⟩
  rw [kill_reducible_character_not_orthonormal]
  norm_num

/-- **Kill: duplicate labels cannot be kept apart.** Two
distinct labels carrying the same constant character on the
trivial group have pairing `1`, not the `0` that grouped
orthonormality would require for distinct labels: duplicates
must be merged into one group before extraction. -/
theorem kill_duplicate_labels_not_orthogonal :
    charPairing (fun _ : Unit => (1 : ℂ)) (fun _ : Unit => (1 : ℂ))
        = 1
      ∧ (if (0 : Fin 2) = 1 then (1 : ℂ) else 0) = 0 := by
  constructor
  · simp [charPairing]
  · norm_num

/-- **Kill: constancy on fibres cannot be dropped.** On the
trivial group, characters `1` and `-1` under one label with
coefficients `(1, 1)`: the original expansion is `0`, the
grouped expansion is `2`. Without constancy, grouping is false
already as an identity of functions. -/
theorem kill_grouping_without_constancy :
    (∑ i : Fin 2, (1 : ℂ)
        * (fun j : Fin 2 => fun _ : Unit =>
            if j = 0 then (1 : ℂ) else -1) i ())
        = 0
      ∧ (∑ l : Unit, groupedCoeff (fun _ : Fin 2 => ())
            (fun _ : Fin 2 => (1 : ℂ)) l
          * groupedChar
              (fun j : Fin 2 => fun _ : Unit =>
                if j = 0 then (1 : ℂ) else -1)
              (fun _ : Unit => (0 : Fin 2)) l ())
        = 2 := by
  constructor
  · simp [Fin.sum_univ_two]
  · simp [groupedCoeff, groupedChar, Fin.sum_univ_two]

/-- **Kill: an incomplete family does not span.** The sign
character of `Multiplicative (ZMod 2)` admits no expansion in
the constant character alone, so the constant family is not
complete: extraction on a span is not coverage of all class
functions. -/
theorem kill_constant_family_not_complete :
    ¬ ∃ c : Fin 1 → ℂ, wilsonSignChar
        = fun g => ∑ i : Fin 1, c i
            * (fun _ : Fin 1 => fun _ : Multiplicative (ZMod 2) =>
                (1 : ℂ)) i g := by
  rintro ⟨c, hc⟩
  have h1 := congrFun hc 1
  have h2 := congrFun hc (Multiplicative.ofAdd 1)
  simp only [Fin.sum_univ_one, mul_one] at h1 h2
  simp [wilsonSignChar,
    show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide] at h1 h2
  rw [← h1] at h2
  norm_num at h2

/-- The completeness kill, in the `ExpansionComplete` language:
the constant family on `Multiplicative (ZMod 2)` is not
complete. -/
theorem kill_constant_family_not_expansionComplete :
    ¬ ExpansionComplete
        (fun _ : Fin 1 => fun _ : Multiplicative (ZMod 2) =>
          (1 : ℂ)) := by
  intro hcomp
  exact kill_constant_family_not_complete (hcomp wilsonSignChar)

end Kills

end ThetLogos
