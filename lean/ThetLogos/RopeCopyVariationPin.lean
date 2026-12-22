/-
# RopeCopyVariationPin — templating: copy-of, variation, heredity (Seat R-4)

**Lane grade only — built in an isolated worktree, not integrated, not in
the census. NO CLAIM. Dials 1/4, moved 0.**

**Scope: ~/workspace/proactivity/rope-life-seat-scope-2026-12-21.md
§3 (copy-of is a defined relation with teeth; heredity is a
construction), §4, brick R-4 (templating: the copy-of relation,
bounded variation, heredity), §5 (K-L2(a), K-L4, K-ROPE-MIRROR).**

**Adopted-definition citation:
~/workspace/proactivity/rope-life-copying-operation-DRAFT-2026-12-21.md
§3.4 (copy-of: same length; at most ν differing positions; per-position
twist deviation ≤ δ = β; defect values at varied positions
unrestricted, Q6; and §3.4.3 — the written word, in place on the
target, must satisfy §2's knot conditions, boundary contrast against
BOTH flanks after the write) and §3.5 (heredity: the rule places no
mark on copies) — the definition at that draft was ADOPTED as the
fixed meaning by Zero's B-20 ruling of 2026-12-21, with Q1–Q8 settled
and K-L1…K-L5 standing. THIS BRICK DOES NOT AMEND THE DEFINITION: the
kill recorded below is the definition's own pre-registered check
firing on the definition as adopted.**

**Dependencies: R-1 `RopeLifeCarrierPin` (ledger 473), R-2
`RopeKnotLocusPin` (ledger 474), R-3 `RopeCopyGatePin` (ledger 476) —
the gate, the step relation `Step` / `StepWith`, the write, and the
frame theorem, consumed below.**

## K-L4 FIRES AT THIS BRICK — THE HEADLINE, STATED FIRST

The full induction relation of the adopted definition — a firing step
whose written word is a copy of the template signature AND whose
product stands as a knot locus in place (§3.4.3) — is **UNINHABITED**,
and this brick proves it. The obstruction is gate-independent and
needs no hypothesis beyond the locus facts themselves
(`stepWith_product_not_knot`): Q3 makes the target `J` adjacent to
the template `I`, so `J`'s inner flank link IS `I`'s edge link. That
link is at or above threshold `θ` in the pre-step configuration
(template concentration), and no step changes it (the frame theorem:
a step changes exactly its target, and the inner flank is not in the
target). But §2's boundary contrast for the product locus at `J`
demands that same link, read in the post-step configuration, be
strictly below `θ`. Contradiction — on either side, left-adjacent or
right-adjacent. **No adjacent write's product is ever a §2 locus in
the post-step configuration.** Therefore no copy can serve as a
template, no two-generation chain exists (`no_two_generation`), and
heredity fails: **the operation as defined is a printing, not a
copying — the definition's own words for the K-L4 outcome.** This is
exactly the outcome the scope pre-registered at §4 R-4: "if product
knot-hood or blindness fails — if the write systematically destroys
boundary contrast… heredity is impossible and the kill fires at this
brick, not the exam." **R-5 (the exam) DOES NOT BUILD**: its seat
requires a two-generation chain, and `no_two_generation` proves no
such chain exists in any configuration. The rope-life line closes at
this brick.

THE TRUE POSITIVE BESIDE THE KILL (`merged_locus_right`,
`merged_locus_left`): the write is not nothing. When the written word
is concentrated, the post-step configuration carries ONE knot locus
spanning template and target together — the locus of length `2 * m`
starting at the template (right-adjacent) or at the target
(left-adjacent), with the outer flank sub-threshold. The write does
not create a second knot; it EXTENDS the template's locus by exactly
the written interval. The copy merges into the original; there is
one longer knot, not two.

BLINDNESS HOLDS (`locus_serves_as_template`): any knot locus of any
configuration is a template for a step, for an arbitrary written
word — the rule reads the same predicate for copies and originals,
and `LinkState` carries no field that could mark a copy. **K-L4 does
NOT fire through bookkeeping; it fires through boundary contrast
alone.**

WHAT THIS BRICK PROVES:
  1. the copy-of relation and its two projections
     (`copyOf_card_le`, `copyOf_deviation_le`), reflexivity
     (`copyOf_refl`);
  2. the exact case (`copyOf_exact`): `CopyOf 0 β s w ↔ w = s` —
     **the sterile special case of §3.4, named as such**: ν = 0
     exhibits templating and persistence but no variation;
  3. discrimination (`copyOf_discrim`): at `ν < m` the template
     genuinely determines the copy — concentrated words exist that
     are NOT copies of a given concentrated template, excluded by
     the position count alone;
  4. blindness (`locus_serves_as_template`), as above;
  5. **the obstruction** (`stepWith_product_not_knot`,
     `product_not_knot`), **no induction** (`no_induction`), and
     **no two-generation chain** (`no_two_generation`) — K-L4's
     fire, in theorem form;
  6. the merged locus (`merged_locus_right`, `merged_locus_left`):
     the write extends the template's locus, it does not duplicate
     it;
  7. the mirror witness (`mirror_not_copy`): a reversed word is a
     different word, not a copy — orientation is preserved (Q2);
  8. the blind gate (`BlindGate`, K-L3's torsion-blind variant,
     "the target contains no knot") and its two comparisons:
     `blindGate_of_gate` (where the true gate passes and `β < θ`,
     the blind gate passes too — it is weaker there) and
     `blindGate_separates` (one concrete configuration on which the
     blind rule fires at the write layer and the gated rule refuses,
     same template, target, and word).

PRE-REGISTERED KILLS — DISPOSITIONS AT THIS BRICK:
- **K-L4 — Copies are sterile (no heredity): FIRES.** The induction
  relation of the adopted definition (§3.1 + §3.2 + §3.4) is
  uninhabited: no step's product is ever a knot locus
  (`stepWith_product_not_knot`, `product_not_knot`), so no copy can
  serve as a template and no two-generation chain exists
  (`no_two_generation`, `no_induction`). Heredity fails and the
  operation as defined is a printing, not a copying. **This closes
  the rope-life line: R-5 DOES NOT BUILD**, because its seat requires
  the two-generation chain `no_two_generation` proves cannot exist.
- **K-L2(a) — The template does not determine the copy: DOES NOT
  FIRE.** `δ = β` is finite by the shape of `CopyOf` itself (the
  per-position deviation is bounded by the named parameter `β`), and
  `ν < m` is the seat discipline: the discrimination witness
  (`copyOf_discrim`) shows it bites — at `ν < m` there are
  concentrated words that are not copies of a concentrated template,
  excluded by the differing-position count alone, so the template
  genuinely determines the copy.
- **K-ROPE-MIRROR — DOES NOT FIRE.** `mirror_not_copy` exhibits
  concrete words at `m = 3`, `ν = 1` whose reversal differs from the
  template at 2 positions `> ν`: the copy-of relation does not admit
  the mirrored word as a copy. Orientation is preserved by the
  relation itself (Q2), not by a remark about it.
- **K-L3 — Torsion does not govern: ENTANGLED, recorded exactly.**
  At the write layer the gate is LOAD-BEARING: `blindGate_separates`
  exhibits one concrete configuration on which the blind rule fires
  and the gated rule refuses (same template, target, word), and
  `blindGate_of_gate` shows the blind gate is weaker wherever the
  true gate passes. At the full Induction level, both rules' firing
  sets are empty BY THE OBSTRUCTION — and the obstruction
  (`stepWith_product_not_knot`) is gate-independent, proved for an
  arbitrary gate predicate `G`. K-L3's letter — same firing set and
  same reachable copies for the full rule — is therefore vacuously
  satisfied as a consequence of K-L4's fire, NOT independently
  discharged and NOT an independent fire. Recorded as ENTANGLED on
  this face.
- **K-L1 — NOT TESTED HERE.** `θ > β` is a standing hypothesis of the
  seat, carried as a hypothesis where needed (theorems 14–15 below),
  never proved or violated in this brick.
- **K-L5, K-L2(b) — ALREADY DISCHARGED AT R-3** (protection and
  read-set locality, as theorems of `RopeCopyGatePin`). Inherited,
  not re-tested here.
- **K-ROPE-CLOSED-LINE — DOES NOT FIRE.** No cyclic carrier appears
  anywhere in this brick: every configuration is a function
  `Fin n → LinkState k` on R-1's open line (B-15).

FENCES ON THE FACE:
- B-15 — open rope only; B-16 — no folds; B-18 — no gravity. None is
  defined, used, or simulated here.
- **NO physical life claim.** The kill is a fact about this finite
  definition, stated exactly so: a finite combinatorial statement
  about intervals, thresholds, and a frame theorem. It claims nothing
  about any physical system — rope, string, molecule, organism.
- **NO knot = matter identity.** "Knot" is exactly the definition's
  §2 threshold-delimited twist concentration.
- **NO selection mechanism is introduced.** Nothing here prefers one
  lineage over another; there is no lineage, because there is no
  second generation.
- **The definition is NOT amended by this brick.** The kill is the
  definition's own pre-registered check firing on the definition as
  adopted. Zero may revisit the DEFINITION — that is his chair, above
  this line; the brick records, it does not repair.
- T5 / NO CLAIM; dials 1/4, moved 0. **K-TST-STRING stays armed,
  untouched.**
-/

import Mathlib.Tactic
import ThetLogos.RopeCopyGatePin

open ThetLogos.RopeLifeCarrierPin ThetLogos.RopeKnotLocusPin
  ThetLogos.RopeCopyGatePin

namespace ThetLogos.RopeCopyVariationPin

variable {k n m : ℕ}

/-- Copy-of (definition §3.4): the word `w` is a copy of the template
word `s` under allowance `ν` and per-position bound `δ = β` (Q4, as
ruled) when the differing positions `{j | w j ≠ s j}` number at most
`ν`, and at each differing position the twist deviation is at most
`β`. Same length is by construction (both words are
`Fin m → LinkState k`). NO condition on defect values at varied
positions (Q6 as adopted: any defect value allowed). -/
def CopyOf (ν : ℕ) (β : ℤ) (s w : Fin m → LinkState k) : Prop :=
  (Finset.univ.filter (fun j => w j ≠ s j)).card ≤ ν ∧
    ∀ j, w j ≠ s j → |(w j).twist - (s j).twist| ≤ β

/-- The full copying event of definition §3.4 — an **induction**: a
firing step (`Step`: template locus, adjacency, the definition's
gate, the write) whose written word is a copy of the template's
signature under `(ν, δ = β)`, AND whose written word stands as a knot
locus in place in the post-step configuration (§3.4.3, boundary
contrast against both flanks after the write included, via R-2's
`IsKnotLocus`). The bound `h : a + m ≤ n` the signature needs is
existentially quantified here; it is derivable from the step's locus
(`knotLocus_bounds` gives `a + m < n`), and the signature's value
does not depend on the proof. **This relation is uninhabited —
`no_induction` below; that is K-L4's fire.** -/
def Induction (c c' : Fin n → LinkState k) (θ β : ℤ) (η₀ : DefectVal k)
    (ν : ℕ) (a m a' : ℕ) : Prop :=
  ∃ w : Fin m → LinkState k, ∃ _h : a + m ≤ n,
    Step c c' θ β η₀ a m a' w ∧
      CopyOf ν β (signature c a m _h) w ∧ IsKnotLocus c' θ a' m

/-- The torsion-blind variant gate of K-L3's check, in the
definition's own example form ("the target contains no knot"): the
blind gate passes at a target when no knot locus of the
configuration overlaps the target interval. It reads no twist value
at the target — only locus-hood, which is exactly the blindness
K-L3's check is about. -/
def BlindGate (θ : ℤ) (c : Fin n → LinkState k) (a' m : ℕ) : Prop :=
  ∀ a'' m'' : ℕ, IsKnotLocus c θ a'' m'' → ∀ i : Fin n,
    InInterval a'' m'' i → ¬ InInterval a' m i

/-- Projection: a copy's differing positions number at most `ν`. -/
theorem copyOf_card_le {ν : ℕ} {β : ℤ} {s w : Fin m → LinkState k}
    (h : CopyOf ν β s w) :
    (Finset.univ.filter (fun j => w j ≠ s j)).card ≤ ν :=
  h.1

/-- Projection: at each differing position of a copy, the twist
deviation is at most `β` (`δ = β`, Q4). -/
theorem copyOf_deviation_le {ν : ℕ} {β : ℤ} {s w : Fin m → LinkState k}
    (h : CopyOf ν β s w) :
    ∀ j, w j ≠ s j → |(w j).twist - (s j).twist| ≤ β :=
  h.2

/-- Every word is a copy of itself: zero differing positions. -/
theorem copyOf_refl (ν : ℕ) (β : ℤ) (s : Fin m → LinkState k) :
    CopyOf ν β s s := by
  constructor
  · have hempty : Finset.univ.filter (fun j => s j ≠ s j) = (∅ : Finset (Fin m)) := by
      ext j
      simp
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le ν
  · intro j hj
    exact absurd rfl hj

/-- **The exact case — the sterile special case of §3.4, named as
such.** At `ν = 0`, copy-of collapses to equality of words: the copy
is the template verbatim. This exhibits templating and persistence
but NO variation; a life seat whose copying cannot vary wears the
definition's name without its third leg (Q4). -/
theorem copyOf_exact {β : ℤ} {s w : Fin m → LinkState k} :
    CopyOf 0 β s w ↔ w = s := by
  constructor
  · intro h
    have hcard : (Finset.univ.filter (fun j => w j ≠ s j)).card = 0 :=
      Nat.eq_zero_of_le_zero h.1
    rw [Finset.card_eq_zero] at hcard
    funext j
    by_contra hne
    have hmem : j ∈ Finset.univ.filter (fun j => w j ≠ s j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
    rw [hcard] at hmem
    exact Finset.notMem_empty j hmem
  · intro h
    rw [h]
    exact copyOf_refl 0 β s

/-- **Discrimination — K-L2(a) does not fire.** At `ν < m`, the
template genuinely determines the copy: there are words `s`, `w`,
both concentrated at level `θ` at every position, with `w` NOT a
copy of `s` under `(ν, β)` — excluded by the differing-position
count alone (the deviation at each differing position is `0`; the
defect, not the twist, is what differs, and Q6 leaves defect values
at varied positions free, so only the count `ν` can exclude it — and
it does). -/
theorem copyOf_discrim {θ β : ℤ} (hk : 0 < k) {ν : ℕ}
    (hm : 1 ≤ m) (hν : ν < m) :
    ∃ s w : Fin m → LinkState k,
      (∀ j, θ ≤ |(s j).twist|) ∧ (∀ j, θ ≤ |(w j).twist|) ∧
        ¬ CopyOf ν β s w := by
  obtain ⟨η₁, hη₁⟩ := exists_non_neutral hk
  refine ⟨fun _ => ⟨neutralVal k, θ⟩,
    fun j => if j.val < ν + 1 then ⟨η₁, θ⟩ else ⟨neutralVal k, θ⟩,
    fun _ => le_abs_self θ,
    fun j => by
      show θ ≤ |((if j.val < ν + 1 then (⟨η₁, θ⟩ : LinkState k)
        else ⟨neutralVal k, θ⟩)).twist|
      split <;> exact le_abs_self θ, ?_⟩
  intro hcopy
  have hcard := copyOf_card_le hcopy
  -- the set of the first `ν + 1` positions sits inside the filter
  have hsub : (Finset.univ.image
      (fun j : Fin (ν + 1) => (⟨j.val, lt_of_lt_of_le j.isLt hν⟩ : Fin m)))
        ⊆ Finset.univ.filter
          (fun j : Fin m => (if j.val < ν + 1 then (⟨η₁, θ⟩ : LinkState k)
            else ⟨neutralVal k, θ⟩) ≠ ⟨neutralVal k, θ⟩) := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨j, rfl⟩ := hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hj : j.val < ν + 1 := j.isLt
    rw [if_pos hj]
    intro hcon
    rw [LinkState.mk.injEq] at hcon
    exact hη₁ hcon.1
  have hle : ν + 1 ≤ (Finset.univ.filter
      (fun j : Fin m => (if j.val < ν + 1 then (⟨η₁, θ⟩ : LinkState k)
        else ⟨neutralVal k, θ⟩) ≠ ⟨neutralVal k, θ⟩)).card := by
    calc ν + 1 = (Finset.univ.image
            (fun j : Fin (ν + 1) => (⟨j.val, lt_of_lt_of_le j.isLt hν⟩ : Fin m))).card := by
          rw [Finset.card_image_of_injective]
          · simp
          · intro a b hab
            simp only [Fin.mk.injEq] at hab
            exact Fin.ext hab
      _ ≤ _ := Finset.card_le_card hsub
  omega

/-- **Blindness.** Any knot locus of any configuration is a template
for a step: locus-hood, adjacency, and the gate at an adjacent target
give a firing step, for an ARBITRARY written word. The rule reads the
same predicate for copies and originals; `LinkState` carries no
field that could mark a copy. **Blindness holds — K-L4 does NOT fire
through bookkeeping; it fires through boundary contrast alone.** -/
theorem locus_serves_as_template {c : Fin n → LinkState k} {θ β : ℤ}
    {η₀ : DefectVal k} {a m a' : ℕ} {w : Fin m → LinkState k}
    (hloc : IsKnotLocus c θ a m) (hadj : Adjacent a m a')
    (hgate : Gate c β η₀ a' m) :
    Step c (write c a' m w) θ β η₀ a m a' w :=
  ⟨hloc, hadj, hgate, rfl⟩

/-- **THE OBSTRUCTION — gate-independent.** For an ARBITRARY gate
predicate `G`, no step's product is ever a knot locus in the
post-step configuration. Proof: case on adjacency. Right-adjacent
(`a + m = a'`): the product locus's left flank is position
`a' - 1 = a + m - 1`, the template's last link; it is not in the
target interval, so the frame theorem gives `c'` = `c` there, and
template concentration gives `θ ≤ |τ|` — while the product locus's
left-flank condition demands `|τ| < θ`. Left-adjacent
(`a' + m = a`): symmetric at the right flank, position `a' + m = a`,
the template's first link. NO `β < θ` hypothesis is needed: the
obstruction is pure frame + concentration. **This is the mechanism
of K-L4's fire.** -/
theorem stepWith_product_not_knot
    {G : (Fin n → LinkState k) → ℕ → ℕ → Prop}
    {c c' : Fin n → LinkState k} {θ : ℤ} {a m a' : ℕ}
    {w : Fin m → LinkState k} (h : StepWith G c c' θ a m a' w) :
    ¬ IsKnotLocus c' θ a' m := by
  intro hprod
  obtain ⟨hm, ha, hend⟩ := knotLocus_bounds h.1
  rcases h.2.1 with hadj | hadj
  · -- left-adjacent: `a' + m = a`; the product's right flank is the
    -- template's first link
    have hi : a' + m < n := by omega
    set i : Fin n := ⟨a' + m, hi⟩ with hi_def
    have hflank : |(c' i).twist| < θ := knotLocus_flank_right hprod i rfl
    have hframe : c' i = c i := by
      apply stepWith_frame h
      show ¬ InInterval a' m i
      simp only [InInterval, hi_def]
      omega
    have hconc : θ ≤ |(c i).twist| := by
      apply knotLocus_conc h.1
      show InInterval a m i
      simp only [InInterval, hi_def]
      omega
    rw [hframe] at hflank
    exact absurd hflank (not_lt_of_ge hconc)
  · -- right-adjacent: `a + m = a'`; the product's left flank is the
    -- template's last link
    have hend' : a' + m < n := (knotLocus_bounds hprod).2.2
    have hi : a' - 1 < n := by omega
    set i : Fin n := ⟨a' - 1, hi⟩ with hi_def
    have hflank : |(c' i).twist| < θ := knotLocus_flank_left hprod i rfl
    have hframe : c' i = c i := by
      apply stepWith_frame h
      show ¬ InInterval a' m i
      simp only [InInterval, hi_def]
      omega
    have hconc : θ ≤ |(c i).twist| := by
      apply knotLocus_conc h.1
      show InInterval a m i
      simp only [InInterval, hi_def]
      omega
    rw [hframe] at hflank
    exact absurd hflank (not_lt_of_ge hconc)

/-- The obstruction at the definition's own gate: no firing step's
product is a knot locus in the post-step configuration. -/
theorem product_not_knot {c c' : Fin n → LinkState k} {θ β : ℤ}
    {η₀ : DefectVal k} {a m a' : ℕ} {w : Fin m → LinkState k}
    (h : Step c c' θ β η₀ a m a' w) : ¬ IsKnotLocus c' θ a' m :=
  stepWith_product_not_knot h

/-- **No induction exists — K-L4's fire, first form.** The full
copying event of §3.4 (step + copy-of-the-signature + product
knot-hood in place) is uninhabited, in every configuration, at every
parameter choice. -/
theorem no_induction :
    ¬ ∃ (c c' : Fin n → LinkState k) (θ β : ℤ) (η₀ : DefectVal k)
      (ν a m a' : ℕ), Induction c c' θ β η₀ ν a m a' := by
  rintro ⟨c, c', θ, β, η₀, ν, a, m, a', w, _h, hstep, -, hprod⟩
  exact product_not_knot hstep hprod

/-- **No two-generation chain — K-L4's pre-registered check form.**
A chain of two successive inductions cannot exist in any
configuration — a fortiori, since not even one induction can. No
copy can serve as a template; heredity fails. -/
theorem no_two_generation :
    ¬ ∃ (c c' c'' : Fin n → LinkState k) (θ β : ℤ) (η₀ : DefectVal k)
      (ν ν' a m a' a'' m' : ℕ),
      Induction c c' θ β η₀ ν a m a' ∧
        Induction c' c'' θ β η₀ ν' a' m' a'' := by
  rintro ⟨c, c', -, θ, β, η₀, ν, -, a, m, a', -, -, ⟨w, _h, hstep, -, hprod⟩, -⟩
  exact product_not_knot hstep hprod

/-- **The merged locus, right-adjacent — the true positive beside
the kill.** A right-adjacent step whose written word is concentrated,
with the outer flank at `a' + m` sub-threshold in the post-step
configuration, makes `[a, a + 2 * m)` a knot locus of `c'`: the write
EXTENDS the template's locus by exactly the written interval. There
is one longer knot, not two. -/
theorem merged_locus_right {c c' : Fin n → LinkState k} {θ β : ℤ}
    {η₀ : DefectVal k} {a m a' : ℕ} {w : Fin m → LinkState k}
    (hstep : Step c c' θ β η₀ a m a' w) (hright : a + m = a')
    (hconc_w : ∀ j, θ ≤ |(w j).twist|)
    {hfin : a' + m < n}
    (hflank : |(c' ⟨a' + m, hfin⟩).twist| < θ) :
    IsKnotLocus c' θ a (2 * m) := by
  obtain ⟨hm, ha, -⟩ := knotLocus_bounds hstep.1
  have hend : a + 2 * m < n := by omega
  refine isKnotLocus_of (by omega) ha hend ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi1, hi2⟩ := hi
    by_cases hcase : i.val < a + m
    · have hframe : c' i = c i := by
        apply stepWith_frame hstep
        show ¬ InInterval a' m i
        simp only [InInterval]
        omega
      rw [hframe]
      exact knotLocus_conc hstep.1 i ⟨hi1, hcase⟩
    · have hmem : InInterval a' m i := ⟨by omega, by omega⟩
      have htarget := stepWith_target hstep i hmem
      rw [htarget]
      exact hconc_w _
  · intro i hi
    have hframe : c' i = c i := by
      apply stepWith_frame hstep
      show ¬ InInterval a' m i
      simp only [InInterval]
      omega
    rw [hframe]
    exact knotLocus_flank_left hstep.1 i hi
  · intro i hi
    have hval : i.val = a' + m := by omega
    have hieq : i = ⟨a' + m, hfin⟩ := Fin.ext hval
    rw [hieq]
    exact hflank

/-- **The merged locus, left-adjacent — the mirror of
`merged_locus_right`.** A left-adjacent step whose written word is
concentrated, with the outer flank at `a' - 1` sub-threshold in the
post-step configuration, makes `[a', a' + 2 * m)` a knot locus of
`c'`: the written interval extends the template's locus on the left.
One longer knot, not two. -/
theorem merged_locus_left {c c' : Fin n → LinkState k} {θ β : ℤ}
    {η₀ : DefectVal k} {a m a' : ℕ} {w : Fin m → LinkState k}
    (hstep : Step c c' θ β η₀ a m a' w) (hleft : a' + m = a)
    (hconc_w : ∀ j, θ ≤ |(w j).twist|) (ha' : 0 < a')
    {hfin : a' - 1 < n}
    (hflank : |(c' ⟨a' - 1, hfin⟩).twist| < θ) :
    IsKnotLocus c' θ a' (2 * m) := by
  obtain ⟨hm, -, hend⟩ := knotLocus_bounds hstep.1
  have hend2 : a' + 2 * m < n := by omega
  refine isKnotLocus_of (by omega) ha' hend2 ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi1, hi2⟩ := hi
    by_cases hcase : i.val < a' + m
    · have hmem : InInterval a' m i := ⟨hi1, hcase⟩
      have htarget := stepWith_target hstep i hmem
      rw [htarget]
      exact hconc_w _
    · have hframe : c' i = c i := by
        apply stepWith_frame hstep
        show ¬ InInterval a' m i
        simp only [InInterval]
        omega
      rw [hframe]
      exact knotLocus_conc hstep.1 i ⟨by omega, by omega⟩
  · intro i hi
    have hval : i.val = a' - 1 := hi
    have hieq : i = ⟨a' - 1, hfin⟩ := Fin.ext hval
    rw [hieq]
    exact hflank
  · intro i hi
    have hframe : c' i = c i := by
      apply stepWith_frame hstep
      show ¬ InInterval a' m i
      simp only [InInterval]
      omega
    rw [hframe]
    have hval : i.val = a + m := by omega
    exact knotLocus_flank_right hstep.1 i hval

/-- **The mirror witness — K-ROPE-MIRROR does not fire.** At
`m = 3`, `ν = 1`, `0 < k`: the word `s` carrying a non-neutral defect
at position `0` and the neutral defect at positions `1, 2` (twist
constant `θ` throughout) has its reversal differing from `s` at
positions `0` and `2` — 2 differing positions `> ν = 1` — so the
reversal is NOT a copy of `s`. Orientation is preserved by the
copy-of relation (Q2); a mirrored word is a different word, not a
copy. -/
theorem mirror_not_copy {θ β : ℤ} (hk : 0 < k) :
    ∃ s : Fin 3 → LinkState k,
      ¬ CopyOf 1 β s (fun j => s ⟨2 - j.val, by have hj := j.isLt; omega⟩) := by
  -- abstract step: two differing positions already exceed `ν = 1`
  have key : ∀ (s w : Fin 3 → LinkState k),
      w ⟨0, by norm_num⟩ ≠ s ⟨0, by norm_num⟩ →
      w ⟨2, by norm_num⟩ ≠ s ⟨2, by norm_num⟩ → ¬ CopyOf 1 β s w := by
    intro s w hd0 hd2 hcopy
    have hcard := copyOf_card_le hcopy
    have hpair : (({⟨0, by norm_num⟩, ⟨2, by norm_num⟩} : Finset (Fin 3))).card = 2 :=
      Finset.card_pair (by decide)
    have hsub : ({⟨0, by norm_num⟩, ⟨2, by norm_num⟩} : Finset (Fin 3)) ⊆
        Finset.univ.filter (fun j => w j ≠ s j) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd0⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd2⟩
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨η₁, hη₁⟩ := exists_non_neutral hk
  refine ⟨fun j => ⟨if j.val = 0 then η₁ else neutralVal k, θ⟩, ?_⟩
  apply key
  · show (⟨neutralVal k, θ⟩ : LinkState k) ≠ ⟨η₁, θ⟩
    intro hcon
    rw [LinkState.mk.injEq] at hcon
    exact hη₁ hcon.1.symm
  · show (⟨η₁, θ⟩ : LinkState k) ≠ ⟨neutralVal k, θ⟩
    intro hcon
    rw [LinkState.mk.injEq] at hcon
    exact hη₁ hcon.1

/-- Where the true gate passes, the blind gate passes too: under
`β < θ`, R-3's `target_disjoint_of_gate` says no knot locus shares a
link with a gated target, which is exactly the blind gate's
condition. The blind gate is weaker there. -/
theorem blindGate_of_gate {c : Fin n → LinkState k} {β θ : ℤ}
    {η₀ : DefectVal k} {a' m : ℕ} (hβθ : β < θ)
    (hgate : Gate c β η₀ a' m) : BlindGate θ c a' m := by
  intro a'' m'' hloc i hi htarget
  exact target_disjoint_of_gate hβθ hgate hloc i ⟨htarget, hi⟩

/-- **The blind gate separates at the write layer — K-L3's substance,
with its disposition recorded as ENTANGLED on this module's face.**
One concrete configuration (`n = 6`, `k = 1`, `β = 1`, `θ = 3`,
`η₀ = neutralVal 1`, all defects neutral; twists by position
`[0, 3, 3, 2, 2, 0]`): the template locus `[1, 3)` is a knot locus
(positions `1, 2` at `τ = 3 = θ`; flanks `0` and `2 < 3`); the
right-adjacent target `[3, 5)` sits at `τ = 2` — out-of-band
(`β = 1 < 2`), so the true gate REFUSES — but sub-threshold
(`2 < 3`), so no knot locus overlaps it and the blind gate PASSES.
Same template, same target, same word: the blind rule fires at the
write layer where the gated rule refuses. The gate is load-bearing
at the write layer; at the full Induction level both rules are empty
by the gate-independent obstruction, so K-L3's letter is vacuously
satisfied as a consequence of K-L4's fire — ENTANGLED, not
independently discharged, not an independent fire. -/
theorem blindGate_separates :
    ∃ (c c' : Fin 6 → LinkState 1) (w : Fin 2 → LinkState 1),
      StepWith (BlindGate (3 : ℤ)) c c' 3 1 2 3 w ∧
        ¬ StepWith (fun c a' m => Gate c 1 (neutralVal 1) a' m)
          c c' 3 1 2 3 w := by
  classical
  refine ⟨fun i => ⟨neutralVal 1,
      if i.val = 1 then 3 else if i.val = 2 then 3
      else if i.val = 3 then 2 else if i.val = 4 then 2 else 0⟩,
    write (fun i => ⟨neutralVal 1,
      if i.val = 1 then 3 else if i.val = 2 then 3
      else if i.val = 3 then 2 else if i.val = 4 then 2 else 0⟩) 3 2
      (fun _ => ⟨neutralVal 1, 3⟩),
    fun _ => ⟨neutralVal 1, 3⟩, ?_, ?_⟩
  · -- the blind step fires: template locus + adjacency + blind gate
    have htw : ∀ i : Fin 6, ((fun i => (⟨neutralVal 1,
        if i.val = 1 then (3 : ℤ) else if i.val = 2 then 3
        else if i.val = 3 then 2 else if i.val = 4 then 2 else 0⟩ : LinkState 1)) i).twist
        = if i.val = 1 then 3 else if i.val = 2 then 3
          else if i.val = 3 then 2 else if i.val = 4 then 2 else 0 :=
      fun i => rfl
    have hloc : IsKnotLocus (fun i : Fin 6 => (⟨neutralVal 1,
        if i.val = 1 then (3 : ℤ) else if i.val = 2 then 3
        else if i.val = 3 then 2 else if i.val = 4 then 2 else 0⟩ : LinkState 1)) 3 1 2 := by
      refine isKnotLocus_of (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_
      · intro i hi
        have hcase : i.val = 1 ∨ i.val = 2 := by
          obtain ⟨h1, h2⟩ := hi; omega
        rw [htw i]
        rcases hcase with h | h
        · rw [if_pos h]; norm_num
        · rw [if_neg (by omega), if_pos h]; norm_num
      · intro i hi
        rw [htw i, if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega)]
        norm_num
      · intro i hi
        rw [htw i, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        norm_num
    have hblind : BlindGate (3 : ℤ) (fun i : Fin 6 => (⟨neutralVal 1,
        if i.val = 1 then (3 : ℤ) else if i.val = 2 then 3
        else if i.val = 3 then 2 else if i.val = 4 then 2 else 0⟩ : LinkState 1)) 3 2 := by
      intro a'' m'' hloc' i hi htarget
      have hconc := knotLocus_conc hloc' i hi
      have hcase : i.val = 3 ∨ i.val = 4 := by
        obtain ⟨h1, h2⟩ := htarget; omega
      rw [htw i] at hconc
      rcases hcase with h | h
      · rw [if_neg (by omega), if_neg (by omega), if_pos h] at hconc
        norm_num at hconc
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos h] at hconc
        norm_num at hconc
    exact ⟨hloc, Or.inr (by norm_num), hblind, rfl⟩
  · -- the gated step refuses: position 3 is out-of-band
    intro hstep
    have hg := hstep.2.2.1
    have h3 := (hg ⟨3, by norm_num⟩ (by
      show (3 : ℕ) ≤ 3 ∧ (3 : ℕ) < 3 + 2
      exact ⟨by norm_num, by norm_num⟩)).1
    have htw3 : ((fun i : Fin 6 => (⟨neutralVal 1,
        if i.val = 1 then (3 : ℤ) else if i.val = 2 then 3
        else if i.val = 3 then 2 else if i.val = 4 then 2 else 0⟩ : LinkState 1))
        ⟨3, by norm_num⟩).twist = 2 := by
      show (if (3 : ℕ) = 1 then (3 : ℤ) else if (3 : ℕ) = 2 then 3
        else if (3 : ℕ) = 3 then 2 else if (3 : ℕ) = 4 then 2 else 0) = 2
      norm_num
    rw [htw3] at h3
    norm_num at h3

end ThetLogos.RopeCopyVariationPin
