/-
# RopeKnotLocusPin — the knot as finite data (Seat R-2)

**Lane grade only — built in an isolated worktree, not integrated, not in
the census. NO CLAIM. Dials 1/4, moved 0.**

**Scope: ~/workspace/proactivity/rope-life-seat-scope-2026-12-21.md
§2 (the knot as the line builds it), §4, brick R-2 (the knot as finite
data: loci, maximality, signatures), §5 (K-ROPE-LOCUS-SPLIT).**

**Adopted-definition citation:
~/workspace/proactivity/rope-life-copying-operation-DRAFT-2026-12-21.md
§2 (the adopted definition of a knot locus: concentration, boundary
contrast, maximality — the definition at that draft was ADOPTED as the
fixed meaning by Zero's B-20 ruling of 2026-12-21, with Q1–Q8 settled
and K-L1…K-L5 standing).**

**Dependency: R-1 `RopeLifeCarrierPin` (ledger 473) — the carrier this
brick's loci live on: `LinkState` with its fields `.defect` / `.twist`,
and R-1's `OutBand` / `outBand_of_threshold`, consumed by
`knotLocus_link_outBand` below.**

THE KNOT AS FINITE DATA (definition §2, fixed): a knot locus is a
maximal interval of links, given here by its start `a` and its length
`m`, such that:
  - the interval is interior: it touches neither end of the line
    (`0 < a` and `a + m < n`), so a flanking link stands inside the
    line on each side;
  - concentration: every link of the interval is at or above the
    threshold, `θ ≤ |τᵢ|`;
  - boundary contrast: both flanking links — the link `a - 1` on the
    left and the link `a + m` on the right — are strictly below the
    threshold, `|τ| < θ`.
Maximality is not extra data: it is exactly what the two strict flank
conditions say — the interval cannot be extended by one link on either
side without breaking concentration — and this brick proves it
(`knotLocus_maximal`). Knot length is threshold-delimited (Q5): `m` is
whatever the crossings delimit, never a fixed parameter imposed here.

THE SIGNATURE AS THE TEMPLATE (definition §2; Q2, Q5): the signature
of a locus is the `(η, τ)` word along the locus — `signature`, the
`LinkState` values at the locus's links read in the line's
orientation (increasing index, no mirroring, Q2) — and
`signatureList`, the same word as a list. The signature is all of a
knot that copying is allowed to know; this brick proves its length is
the locus length (`signature_length`), its `j`-th entry is the link
state at `a + j` (`signatureList_get`), and it depends only on the
configuration restricted to the locus (`signature_eq_of_agree`).

WHAT THIS BRICK PROVES:
  1. the locus predicate's constructor and projections
     (`isKnotLocus_of`, `knotLocus_bounds`, `knotLocus_conc`,
     `knotLocus_flank_left`, `knotLocus_flank_right`);
  2. maximality (`knotLocus_maximal`): no strictly larger interval
     containing a locus can itself satisfy concentration — any
     interval starting earlier is stopped by the locus's left flank,
     any interval ending later by its right flank;
  3. uniqueness (`knotLocus_unique`): two loci of one configuration
     sharing a single link are the same locus — same start, same
     length;
  4. disjointness (`knotLocus_disjoint`): distinct loci of one
     configuration share no link;
  5. every link of a locus is out-of-band whenever `β < θ`
     (`knotLocus_link_outBand`, via R-1's `outBand_of_threshold`) —
     the carrier-level shadow of the definition's protection remark;
  6. the signature algebra named above, and the flank exclusion
     (`flank_not_mem`): neither flanking link lies in the locus.

PRE-REGISTERED KILL — **K-ROPE-LOCUS-SPLIT ARMED at this brick**
(scope §5): if maximality fails — if one concentration can be read as
two overlapping loci, or a locus's identity depends on a choice the
configuration does not determine — then "the knot" is not finite data
and every later brick's template is ambiguous; the brick reports the
kill, not a convention patched over it. **DISPOSITION AT THIS BRICK,
as the proofs establish it: DOES NOT FIRE.** Maximality
(`knotLocus_maximal`), uniqueness (`knotLocus_unique`), and
disjointness (`knotLocus_disjoint`) are proved above: a configuration's
knot loci are pairwise disjoint and the locus containing a given link
is determined by the configuration — the knot IS finite data,
determined by the configuration, and the signature extracted from a
locus is a definite template for the bricks that follow.
**No kill of K-L1…K-L5 is tested at this brick** (scope §4 R-2: none
of K-L1…K-L5 tests here); those guards stand as registered at R-1 and
priced at their own bricks, untouched by anything proved here.

FENCES ON THE FACE:
- B-15 — open line only: loci are intervals of the finite open line
  of R-1's carrier; no closed, wrapped, or cyclic variant of the
  carrier or of a locus is defined or used here.
- B-16 — no folds: nothing in this brick defines, uses, or simulates
  a fold; a locus is an interval of links, full stop.
- No physical claim: this seat is finite combinatorics on a finite
  line of integers and defect values. It claims nothing about any
  physical system — rope, string, molecule, organism — performing,
  resembling, or being alive by any operation on it; "knot" here is
  exactly the definition's §2 threshold-delimited twist
  concentration, and no identity of knots with matter is stated or
  tested.
- NO CLAIM, dials 1/4 moved 0. **K-TST-STRING stays armed and
  untouched** — nothing here is a TST string, and this brick neither
  discharges nor engages that kill.
-/

import Mathlib.Tactic
import ThetLogos.RopeLifeCarrierPin

open ThetLogos.RopeLifeCarrierPin

namespace ThetLogos.RopeKnotLocusPin

variable {k n : ℕ}

/-- Membership in the interval of links starting at `a` of length
`m`: link `i` lies in the interval when `a ≤ i < a + m` on values. -/
def InInterval (a m : ℕ) (i : Fin n) : Prop := a ≤ i.val ∧ i.val < a + m

/-- A knot locus (definition §2): the interval `[a, a + m)` is a knot
locus in configuration `c` at threshold `θ` when it is nonempty and
interior (touching neither end of the line), every link of it is at
or above `θ` (concentration), and both flanking links — `a - 1` on
the left, `a + m` on the right — are strictly below `θ` (boundary
contrast). The strict flanks are the maximality: the interval is
exactly as long as the threshold crossings delimit (Q5). -/
def IsKnotLocus (c : Fin n → LinkState k) (θ : ℤ) (a m : ℕ) : Prop :=
  0 < m ∧ 0 < a ∧ a + m < n ∧
  (∀ i : Fin n, InInterval a m i → θ ≤ |(c i).twist|) ∧
  (∀ i : Fin n, i.val = a - 1 → |(c i).twist| < θ) ∧
  (∀ i : Fin n, i.val = a + m → |(c i).twist| < θ)

/-- The signature of the locus `[a, a + m)`: the `(η, τ)` word along
the locus, read in the line's orientation (Q2) — the template. -/
def signature (c : Fin n → LinkState k) (a m : ℕ) (h : a + m ≤ n) :
    Fin m → LinkState k :=
  fun j => c ⟨a + j.val, by have hj := j.isLt; omega⟩

/-- The signature as a list: the same word, in the same orientation. -/
def signatureList (c : Fin n → LinkState k) (a m : ℕ) (h : a + m ≤ n) :
    List (LinkState k) :=
  List.ofFn (signature c a m h)

/-- Constructor for the locus predicate, from its six components. -/
theorem isKnotLocus_of {c : Fin n → LinkState k} {θ : ℤ} {a m : ℕ}
    (hm : 0 < m) (ha : 0 < a) (hend : a + m < n)
    (hconc : ∀ i : Fin n, InInterval a m i → θ ≤ |(c i).twist|)
    (hfl : ∀ i : Fin n, i.val = a - 1 → |(c i).twist| < θ)
    (hfr : ∀ i : Fin n, i.val = a + m → |(c i).twist| < θ) :
    IsKnotLocus c θ a m :=
  ⟨hm, ha, hend, hconc, hfl, hfr⟩

/-- A locus is nonempty, starts strictly inside the line, and ends
strictly inside the line: it touches neither end. -/
theorem knotLocus_bounds {c : Fin n → LinkState k} {θ : ℤ} {a m : ℕ}
    (h : IsKnotLocus c θ a m) : 0 < m ∧ 0 < a ∧ a + m < n :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Concentration: every link of a locus is at or above `θ`. -/
theorem knotLocus_conc {c : Fin n → LinkState k} {θ : ℤ} {a m : ℕ}
    (h : IsKnotLocus c θ a m) :
    ∀ i : Fin n, InInterval a m i → θ ≤ |(c i).twist| :=
  h.2.2.2.1

/-- Boundary contrast, left: the link flanking a locus on the left is
strictly below `θ`. -/
theorem knotLocus_flank_left {c : Fin n → LinkState k} {θ : ℤ} {a m : ℕ}
    (h : IsKnotLocus c θ a m) :
    ∀ i : Fin n, i.val = a - 1 → |(c i).twist| < θ :=
  h.2.2.2.2.1

/-- Boundary contrast, right: the link flanking a locus on the right
is strictly below `θ`. -/
theorem knotLocus_flank_right {c : Fin n → LinkState k} {θ : ℤ} {a m : ℕ}
    (h : IsKnotLocus c θ a m) :
    ∀ i : Fin n, i.val = a + m → |(c i).twist| < θ :=
  h.2.2.2.2.2

/-- Maximality: an interval that contains a locus, starts no later,
ends no earlier, and itself satisfies concentration IS the locus.
Starting earlier puts the locus's left flank inside the bigger
interval, where concentration contradicts the flank; ending later
does the same at the right flank. -/
theorem knotLocus_maximal {c : Fin n → LinkState k} {θ : ℤ}
    {a m a' m' : ℕ} (h : IsKnotLocus c θ a m) (hle1 : a' ≤ a)
    (hle2 : a + m ≤ a' + m')
    (hconc' : ∀ i : Fin n, InInterval a' m' i → θ ≤ |(c i).twist|) :
    a' = a ∧ m' = m := by
  obtain ⟨hm, ha, hend, hconc, hfl, hfr⟩ := h
  have ha' : a' = a := by
    by_contra hne
    have hlt : a' < a := lt_of_le_of_ne hle1 hne
    have hf : a - 1 < n := by omega
    have hmem : InInterval a' m' ⟨a - 1, hf⟩ := by
      show a' ≤ a - 1 ∧ a - 1 < a' + m'
      exact ⟨by omega, by omega⟩
    have h1 := hconc' ⟨a - 1, hf⟩ hmem
    have h2 := hfl ⟨a - 1, hf⟩ rfl
    exact absurd h2 (not_lt_of_ge h1)
  have hm' : m' = m := by
    by_contra hne
    have hle : m ≤ m' := by omega
    have hlt : m < m' := lt_of_le_of_ne hle (fun hh => hne hh.symm)
    have hmem : InInterval a' m' ⟨a + m, hend⟩ := by
      show a' ≤ a + m ∧ a + m < a' + m'
      exact ⟨by omega, by omega⟩
    have h1 := hconc' ⟨a + m, hend⟩ hmem
    have h2 := hfr ⟨a + m, hend⟩ rfl
    exact absurd h2 (not_lt_of_ge h1)
  exact ⟨ha', hm'⟩

/-- Uniqueness: two loci of one configuration sharing a single link
are the same locus — same start, same length. The locus containing a
link is determined by the configuration. -/
theorem knotLocus_unique {c : Fin n → LinkState k} {θ : ℤ}
    {a m a' m' : ℕ} (h : IsKnotLocus c θ a m) (h' : IsKnotLocus c θ a' m')
    {i : Fin n} (hi : InInterval a m i) (hi' : InInterval a' m' i) :
    a = a' ∧ m = m' := by
  obtain ⟨hm, ha, hend, hconc, hfl, hfr⟩ := h
  obtain ⟨hm', ha', hend', hconc', hfl', hfr'⟩ := h'
  obtain ⟨hi1, hi2⟩ := hi
  obtain ⟨hi'1, hi'2⟩ := hi'
  have haa : a = a' := by
    rcases lt_trichotomy a a' with hlt | heq | hgt
    · -- the second locus's left flank `a' - 1` lies in the first locus
      exfalso
      have hf : a' - 1 < n := by omega
      have hmem : InInterval a m ⟨a' - 1, hf⟩ := by
        show a ≤ a' - 1 ∧ a' - 1 < a + m
        exact ⟨by omega, by omega⟩
      have h1 := hconc ⟨a' - 1, hf⟩ hmem
      have h2 := hfl' ⟨a' - 1, hf⟩ rfl
      exact absurd h2 (not_lt_of_ge h1)
    · exact heq
    · -- symmetric: the first locus's left flank lies in the second
      exfalso
      have hf : a - 1 < n := by omega
      have hmem : InInterval a' m' ⟨a - 1, hf⟩ := by
        show a' ≤ a - 1 ∧ a - 1 < a' + m'
        exact ⟨by omega, by omega⟩
      have h1 := hconc' ⟨a - 1, hf⟩ hmem
      have h2 := hfl ⟨a - 1, hf⟩ rfl
      exact absurd h2 (not_lt_of_ge h1)
  have hmm : m = m' := by
    rcases lt_trichotomy m m' with hlt | heq | hgt
    · -- the first locus's right flank `a + m` lies in the second locus
      exfalso
      have hmem : InInterval a' m' ⟨a + m, hend⟩ := by
        show a' ≤ a + m ∧ a + m < a' + m'
        exact ⟨by omega, by omega⟩
      have h1 := hconc' ⟨a + m, hend⟩ hmem
      have h2 := hfr ⟨a + m, hend⟩ rfl
      exact absurd h2 (not_lt_of_ge h1)
    · exact heq
    · -- symmetric: the second locus's right flank lies in the first
      exfalso
      have hmem : InInterval a m ⟨a' + m', hend'⟩ := by
        show a ≤ a' + m' ∧ a' + m' < a + m
        exact ⟨by omega, by omega⟩
      have h1 := hconc ⟨a' + m', hend'⟩ hmem
      have h2 := hfr' ⟨a' + m', hend'⟩ rfl
      exact absurd h2 (not_lt_of_ge h1)
  exact ⟨haa, hmm⟩

/-- Disjointness: distinct loci of one configuration share no link —
a configuration's knot loci are pairwise disjoint. -/
theorem knotLocus_disjoint {c : Fin n → LinkState k} {θ : ℤ}
    {a m a' m' : ℕ} (h : IsKnotLocus c θ a m) (h' : IsKnotLocus c θ a' m')
    (hne : a ≠ a' ∨ m ≠ m') (i : Fin n) :
    ¬ (InInterval a m i ∧ InInterval a' m' i) := by
  rintro ⟨hi, hi'⟩
  obtain ⟨h1, h2⟩ := knotLocus_unique h h' hi hi'
  rcases hne with hne | hne
  · exact hne h1
  · exact hne h2

/-- Every link of a locus is out-of-band whenever the threshold is
strictly above the band width (R-1's `outBand_of_threshold` applied
to the locus's concentration). -/
theorem knotLocus_link_outBand {c : Fin n → LinkState k} {β θ : ℤ}
    (hβθ : β < θ) {a m : ℕ} (h : IsKnotLocus c θ a m) :
    ∀ i : Fin n, InInterval a m i → OutBand β (c i) :=
  fun i hi => outBand_of_threshold hβθ (c i) (knotLocus_conc h i hi)

/-- The signature's length is the locus length. -/
theorem signature_length {c : Fin n → LinkState k} {a m : ℕ}
    (h : a + m ≤ n) : (signatureList c a m h).length = m := by
  simp [signatureList]

/-- The `j`-th entry of the signature list is the link state at
`a + j`: the signature reads the locus's links in order. -/
theorem signatureList_get {c : Fin n → LinkState k} {a m : ℕ}
    (h : a + m ≤ n) {j : ℕ} (hj : j < m) :
    (signatureList c a m h).get ⟨j, by rw [signature_length h]; exact hj⟩ =
      c ⟨a + j, by omega⟩ := by
  simp [signatureList, signature]

/-- The signature depends only on the configuration restricted to
the locus: configurations agreeing on the locus have the same
signature there. -/
theorem signature_eq_of_agree {c c' : Fin n → LinkState k} {a m : ℕ}
    (h : a + m ≤ n)
    (hagree : ∀ i : Fin n, InInterval a m i → c i = c' i) :
    signature c a m h = signature c' a m h := by
  funext j
  have hj := j.isLt
  have hf : a + j.val < n := by omega
  have hmem : InInterval a m ⟨a + j.val, hf⟩ := by
    show a ≤ a + j.val ∧ a + j.val < a + m
    exact ⟨Nat.le_add_right a j.val, by omega⟩
  exact hagree ⟨a + j.val, hf⟩ hmem

/-- Neither flanking link of a locus lies in the locus itself. -/
theorem flank_not_mem {c : Fin n → LinkState k} {θ : ℤ} {a m : ℕ}
    (h : IsKnotLocus c θ a m) {i : Fin n}
    (hi : i.val = a - 1 ∨ i.val = a + m) : ¬ InInterval a m i := by
  obtain ⟨hm, ha, hend, -, -, -⟩ := h
  rintro ⟨h1, h2⟩
  rcases hi with hi | hi <;> omega

end ThetLogos.RopeKnotLocusPin
