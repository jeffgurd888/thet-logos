import ThetLogos.SilverHalideEmulsionSeatPin
import Mathlib.Data.Finset.Basic

/-!
# SilverHalideAccretionPin — H-2 of the silver halide emulsion line

Lane grade only — built in an isolated worktree, not integrated, not in
the census. NO CLAIM. Dials 1/4, moved 0.

H-2 of the silver halide emulsion line; governing scope:
`silver-halide-emulsion-scope-2026-12-23.md` §2 (the accretion
position, argued in full), §3 (H-2), §5 (pre-registered kills),
§6 chair H-C2(a) (new operation; rope accretion cited as analogy
only), §9 fences.

## The accretion position

The exposure step is a NEW operation, defined fresh on counts —
ungated counter accumulation: one quantum arrives at one site and
that site's count increases by one; every other site is unchanged.
It is NOT 477's merged-locus accretion and NOT a restriction of it:
there is no template, no signature, no gate, no locus. The one
honest bridge: the developed-set step identity proved here
(`developedSet_expose_eq`) has merged-locus accretion's SHAPE — a
write lands; the recorded region grows by exactly what was written —
as a theorem about a different operation. The shape is shared; the
operation is not.

Counts are in `ℕ`, uncapped (chair H-C8(a)): exposure accumulates
without a ceiling, as arrivals do.

## Kills at this brick

* K-HALIDE-COPY-SMUGGLE DOES NOT FIRE: every proof in this module
  runs on the exposure step's own definition. No rope-life module is
  imported, and no copying object (`Induction`, `CopyOf`, or the
  merged-locus theorems) is used anywhere in definitions or proofs.
* K-HALIDE-THRESHOLD-TRIVIAL DOES NOT FIRE: the crossing
  characterization (`developed_expose_iff`) names exactly the count
  `ν - 1`; developability is decided by the count alone.
* K-HALIDE-VALUE DOES NOT FIRE: no value is assigned to `ν`; `ν` is
  seat data, carried from H-1.
* K-HALIDE-EXAM-SWAP NOT APPLICABLE: there is no exam at this brick.
* K-TST-STRING STAYS ARMED; K-TST-MATTER STAYS ARMED.

## Finite grade only

Finite sites, natural-number counts, finite exposure sequences.
Nothing physical is claimed.
-/

namespace ThetLogos.SilverHalideAccretionPin

open ThetLogos.SilverHalideEmulsionSeatPin

variable {n : ℕ}

/-- The exposure step: one quantum arrives at site `s`; its count
increases by one and every other site's count is unchanged. A new
operation, defined fresh on counts — ungated counter accumulation. -/
def expose (S : EmulsionSeat n) (c : Fin n → ℕ) (s : Fin n) : Fin n → ℕ :=
  fun t => if t = s then c t + 1 else c t

/-- A finite exposure sequence: the exposure steps of the list's
sites, applied in order to the initial configuration. -/
def exposeSeq (S : EmulsionSeat n) (c : Fin n → ℕ) (l : List (Fin n)) : Fin n → ℕ :=
  l.foldl (expose S) c

/-- The number of arrivals at site `s` in an exposure sequence: the
occurrences of `s` in the list. -/
def arrivals (l : List (Fin n)) (s : Fin n) : ℕ :=
  (l.filter (fun t => t = s)).length

variable {S : EmulsionSeat n} {c : Fin n → ℕ} {s t : Fin n} {l : List (Fin n)}

/-- The exposed site's count increases by exactly one. -/
theorem expose_self : expose S c s s = c s + 1 := by
  simp [expose]

/-- Every site other than the exposed site keeps its count — the
frame law for one step. -/
theorem expose_other (h : t ≠ s) : expose S c s t = c t := by
  simp [expose, h]

/-- No count ever decreases under one exposure step. -/
theorem le_expose : c t ≤ expose S c s t := by
  by_cases h : t = s
  · subst h
    rw [expose_self]
    omega
  · rw [expose_other h]

/-- The empty exposure sequence changes nothing. -/
theorem exposeSeq_nil : exposeSeq S c [] = c :=
  rfl

/-- An exposure sequence steps its head first, then the tail. -/
theorem exposeSeq_cons : exposeSeq S c (s :: l) = exposeSeq S (expose S c s) l :=
  rfl

/-- No count ever decreases under an exposure sequence. -/
theorem le_exposeSeq : c t ≤ exposeSeq S c l t := by
  induction l generalizing c with
  | nil => rw [exposeSeq_nil]
  | cons a l ih =>
    rw [exposeSeq_cons]
    exact le_trans le_expose ih

/-- The count-after-sequence law: a site's count after a sequence is
its initial count plus the number of arrivals at that site in the
sequence. Arrivals are the only source of count. -/
theorem exposeSeq_count : exposeSeq S c l t = c t + arrivals l t := by
  induction l generalizing c with
  | nil => simp [exposeSeq_nil, arrivals]
  | cons a l ih =>
    have harr : arrivals (a :: l) t =
        if a = t then arrivals l t + 1 else arrivals l t := by
      by_cases h : a = t
      · subst h
        simp [arrivals]
      · simp [arrivals, h]
    rw [exposeSeq_cons, ih, harr]
    by_cases h : a = t
    · subst h
      rw [expose_self, if_pos rfl]
      omega
    · rw [expose_other (fun ht : t = a => h ht.symm), if_neg h]

/-- Developability is permanent under one exposure step: once
developed, always developed, under exposure alone. -/
theorem developed_expose_of_developed :
    Developed S c t → Developed S (expose S c s) t := by
  intro h
  rw [developed_iff] at h ⊢
  exact le_trans h le_expose

/-- The developed set grows monotonically under one exposure step. -/
theorem developedSet_expose_mono :
    developedSet S c ⊆ developedSet S (expose S c s) :=
  developedSet_mono (fun _ => le_expose)

/-- The developed set grows monotonically under an exposure
sequence. -/
theorem developedSet_exposeSeq_mono :
    developedSet S c ⊆ developedSet S (exposeSeq S c l) :=
  developedSet_mono (fun _ => le_exposeSeq)

/-- The threshold-crossing characterization: a site is developed
after a step at `s` iff it was developed before, or it is `s` and
its count was exactly `ν - 1`. -/
theorem developed_expose_iff :
    Developed S (expose S c s) t ↔
      Developed S c t ∨ (t = s ∧ c s = S.nu - 1) := by
  constructor
  · intro h
    rw [developed_iff] at h
    by_cases ht : s = t
    · subst ht
      rw [expose_self] at h
      by_cases hc : S.nu ≤ c s
      · exact Or.inl (by rw [developed_iff]; exact hc)
      · have hpos := S.nu_pos
        exact Or.inr ⟨rfl, by omega⟩
    · rw [expose_other (fun hts : t = s => ht hts.symm)] at h
      exact Or.inl (by rw [developed_iff]; exact h)
  · intro h
    cases h with
    | inl h => exact developed_expose_of_developed h
    | inr h =>
      obtain ⟨rfl, hc⟩ := h
      rw [developed_iff, expose_self]
      have hpos := S.nu_pos
      omega

/-- The developed-set step identity: the developed set after one
exposure step is exactly the old developed set union the crossed
site, when the step crosses the threshold there, and is unchanged
otherwise — merged-locus accretion's shape, proved fresh for this
operation. -/
theorem developedSet_expose_eq :
    developedSet S (expose S c s) =
      developedSet S c ∪ (if c s = S.nu - 1 then {s} else ∅) := by
  ext x
  simp only [mem_developedSet, Finset.mem_union]
  have hiff : S.nu ≤ expose S c s x ↔
      S.nu ≤ c x ∨ (x = s ∧ c s = S.nu - 1) :=
    developed_expose_iff
  rw [hiff]
  by_cases hc : c s = S.nu - 1
  · rw [if_pos hc]
    simp only [Finset.mem_singleton]
    constructor
    · rintro (h | ⟨rfl, -⟩)
      · exact Or.inl h
      · exact Or.inr rfl
    · rintro (h | rfl)
      · exact Or.inl h
      · exact Or.inr ⟨rfl, hc⟩
  · rw [if_neg hc]
    simp only [Finset.notMem_empty, or_false]
    constructor
    · rintro (h | ⟨-, hcs⟩)
      · exact h
      · exact absurd hcs hc
    · intro h
      exact Or.inl h

/-- Developability is permanent under an exposure sequence. -/
theorem developed_exposeSeq_of_developed :
    Developed S c t → Developed S (exposeSeq S c l) t := by
  intro h
  rw [developed_iff] at h ⊢
  exact le_trans h le_exposeSeq

/-- A site with no arrivals in a sequence keeps its count exactly. -/
theorem exposeSeq_eq_of_arrivals_zero (h : arrivals l t = 0) :
    exposeSeq S c l t = c t := by
  rw [exposeSeq_count, h, add_zero]

/-- Membership in the developed set after a sequence, characterized:
a site is developed after the sequence iff it was developed before,
or it was sub-threshold before and the sequence's arrivals at it
carried it across the threshold. -/
theorem mem_developedSet_exposeSeq :
    t ∈ developedSet S (exposeSeq S c l) ↔
      t ∈ developedSet S c ∨ (c t < S.nu ∧ S.nu ≤ c t + arrivals l t) := by
  rw [mem_developedSet, mem_developedSet, exposeSeq_count]
  constructor
  · intro h
    by_cases hc : S.nu ≤ c t
    · exact Or.inl hc
    · exact Or.inr ⟨Nat.lt_of_not_ge hc, h⟩
  · intro h
    cases h with
    | inl h => omega
    | inr h => exact h.2

end ThetLogos.SilverHalideAccretionPin
