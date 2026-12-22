/-
# RopeCopyGatePin — the gate and the induction step (Seat R-3)

**Lane grade only — built in an isolated worktree, not integrated, not in
the census. NO CLAIM. Dials 1/4, moved 0.**

**Scope: ~/workspace/proactivity/rope-life-seat-scope-2026-12-21.md
§3 (the operation, as build targets), §4, brick R-3 (the gate and the
induction step: permission, frame, protection), §5 (K-L5, K-L2(b),
K-ROPE-CLOSED-LINE).**

**Adopted-definition citation:
~/workspace/proactivity/rope-life-copying-operation-DRAFT-2026-12-21.md
§3.1 (the step), §3.2 (the gate), §3.3 (the read/write budget) — the
definition at that draft was ADOPTED as the fixed meaning by Zero's
B-20 ruling of 2026-12-21, with Q1–Q8 settled and K-L1…K-L5 standing.**

**Dependencies: R-1 `RopeLifeCarrierPin` (ledger 473) — the carrier,
`LinkState` (`.defect` / `.twist`), `InBand`; R-2 `RopeKnotLocusPin`
(ledger 474) — `InInterval`, `IsKnotLocus`, and its concentration and
flank lemmas, consumed below.**

THE GATE IS TORSION'S DECISION (definition §3.2): a step fires at a
target locus only when every link of the target is **in-band**
(`|τ| ≤ β`, inside the backlash play) **and defect-neutral**
(`η = η₀`) — `Gate` below is exactly that predicate, linkwise on the
target, and **nothing else fires a step**: not length, not slack, not
total twist, not any global property of the configuration, not an
oracle. The template side of a step is likewise torsion's: the
template locus must be a knot locus of the pre-step configuration
(R-2's `IsKnotLocus`, a threshold reading of the twist distribution).

THE STEP IS A RELATION, NOT A FUNCTION (definition §3.1): `Step`
relates a pre-step configuration `c`, a template locus `[a, a + m)`,
a target locus `[a', a' + m)`, a written word `w`, and the post-step
configuration `c'`. The target is **adjacent only** (Q3: `Adjacent` —
the target shares exactly one boundary with the template, on either
side), of **equal length by construction** (both loci have the same
length parameter `m`, and the written word has type `Fin m →
LinkState k`), and iteration is **one step at a time**, each step
re-checking its own gate; distance arises only by iterated adjacent
steps. The write itself (`write`) replaces the configuration exactly
on the target interval and leaves every other link as it was.

TWO-LAYER DESIGN, STATED PLAINLY: the step is built in two layers.
`StepWith G` is the write layer, parameterised by an arbitrary gate
predicate `G`: template locus + adjacency + `G` at the target + `c'`
is the write of the word `w` on the target. `Step` is `StepWith` at
the definition's gate (in-band ∧ defect-neutral). This brick's step
quantifies over an **arbitrary written word `w`**, exactly as the
scope's R-3 prices it: the **copy-of relation and the product
knot-hood condition of definition §3.4 are R-4's brick, NOT this
one** — nothing here says the written word is a copy of the template
signature, and nothing here requires the written word to stand as a
knot in place. Disjointness of the target from every knot locus is
**not a hypothesis of the step**: it is PROVED
(`target_disjoint_of_gate`) from the gate plus `β < θ`.

PROTECTION AS A THEOREM: the definition (§2) notes the gate
structurally forbids writing on any knot. This brick proves it.
`target_disjoint_of_gate`: under `β < θ`, a gated target shares no
link with any knot locus — every target link is in-band, every knot
link is at or above `θ`, and `β < θ` separates them.
`step_protects`: for any firing step, the post-step configuration
agrees with the pre-step configuration on **every** knot locus of the
pre-step configuration, the template included. **This is K-L5's
check, discharged at this brick as a theorem** (see the kill
dispositions below). Its structural corollary is `no_knot_link_is_target`
and, for the template itself, `step_target_disjoint_template`: no
knot locus, and no link of one, can ever be a target.

GATE LOCALITY — THE READ-SET OF §3.3 MADE EXACT: the rule may read
the template locus, the target, and the flanks (§3.3); it may not
read length, slack, total twist, or anything requiring a scan beyond
that read-set. This brick makes the read-set exact in theorem form:
`gate_local` (the gate at a target depends only on the configuration
restricted to the target), `knotLocus_local` (locus-hood depends only
on the configuration restricted to the locus and its two flanks), and
`step_local` (whether the step with a given written word fires
depends only on the configuration restricted to the template locus
and its flanks, the target, and the target's flanks). **`step_local`
is K-L2(b)'s test surface** (see below).

WHAT THIS BRICK PROVES:
  1. the write is the identity off the target (`write_of_not_mem`)
     and is the written word on the target (`write_of_mem`);
  2. the frame theorem at the write layer (`stepWith_frame`,
     `stepWith_target`): a step changes exactly the target locus and
     nothing else;
  3. the step's own components project (`step_template`,
     `step_gate`);
  4. protection (`target_disjoint_of_gate`, `step_protects`,
     `no_knot_link_is_target`, `step_target_disjoint_template`) —
     K-L5's check, discharged;
  5. locality (`gate_local`, `knotLocus_local`, `step_local`) —
     K-L2(b)'s test surface, discharged;
  6. the gate's two conjuncts project linkwise (`inBand_of_gate`,
     `defect_eq_of_gate`).

PRE-REGISTERED KILLS — DISPOSITIONS AT THIS BRICK:
- **K-L5 — Copying erases the copier: DOES NOT FIRE, discharged as a
  theorem.** `step_protects` is exactly its check: for any firing
  step, the post-step configuration agrees with the pre-step
  configuration on the template locus and on every knot locus of the
  pre-step configuration. The mechanism is on the face:
  `target_disjoint_of_gate` (gate + `β < θ` ⇒ target disjoint from
  every knot locus) composed with the frame theorem (a step changes
  only its target).
- **K-L2(b) — output depends on data outside the permitted read-set:
  DOES NOT FIRE, discharged as a theorem.** `step_local` is its test
  surface: two configurations agreeing on the §3.3 read-set
  (template locus and its flanks, target, target's flanks) stand in
  the step relation, with the same written word, together or not at
  all — the step's firing reads nothing outside that set. (K-L2(a),
  the variation-allowance clause, is R-4's/R-5's surface, untouched
  here: this brick states no variation bound, because it states no
  copy-of relation.)
- **K-ROPE-CLOSED-LINE — ARMED here and everywhere below** (scope
  §5): any closed, wrapped, or cyclic variant of the carrier — any
  statement whose configurations live on a cycle — appearing in any
  brick of this line fires it. **It does not fire here:** every
  configuration in every statement of this brick is a function
  `Fin n → LinkState k` on R-1's open line; no closed, wrapped, or
  cyclic carrier appears anywhere in this brick. B-15's fence in
  guard form, standing.

FENCES ON THE FACE:
- B-15 — open rope only: the carrier is R-1's finite open line; no
  closed rope, no cycle carrier, no closure invariant is defined or
  used here.
- B-16 — fold ≠ twist, and no folds: nothing in this brick defines,
  uses, or simulates a fold; "reconnection" in this line names
  exactly the recomputation of the local torsion readings from the
  post-write distribution, and nothing else — no cutting, no
  splicing, no re-indexing.
- B-18 — no gravity: gravity is neither read nor written by the
  step; it appears in no datum, gate, or readout of this brick.
- B-19 — the four actors stay picture-only: no coupling carrier is
  named or built; heat, cold, gravity, and electricity/magnetism do
  not act in this line; there is no temperature anywhere in the
  step (Q8).
- **Unpaid induction (Q1): no budget, no conservation is stated or
  implied anywhere in this brick.** A step is not balanced by any
  opposite adjustment; total twist is R-1's readout, and this brick
  states nothing about it — torsion governs the operation's
  permission (the gate), form (the threshold and the alphabet), and
  protection (the theorems above), and supplies no cost.
- No physical claim: this seat is a finite combinatorial rewrite
  relation on a finite line of integers and defect values. It claims
  nothing about any physical system — rope, string, molecule,
  organism — performing it, resembling it, or being alive by it;
  "knot" here is exactly the definition's §2 threshold-delimited
  twist concentration, and no identity of knots with matter is
  stated or tested.
- NO CLAIM, dials 1/4 moved 0. **K-TST-STRING stays armed and
  untouched** — nothing here is a TST string, and this brick neither
  discharges nor engages that kill.
-/

import Mathlib.Tactic
import ThetLogos.RopeLifeCarrierPin
import ThetLogos.RopeKnotLocusPin

open ThetLogos.RopeLifeCarrierPin ThetLogos.RopeKnotLocusPin

namespace ThetLogos.RopeCopyGatePin

variable {k n : ℕ}

/-- The gate (definition §3.2): the target locus `[a', a' + m)`
passes the gate at band width `β` and neutral value `η₀` when every
link of the target is in-band (`|τ| ≤ β`) and defect-neutral
(`η = η₀`). A predicate on the target locus alone — nothing else
fires a step. -/
def Gate (c : Fin n → LinkState k) (β : ℤ) (η₀ : DefectVal k)
    (a' m : ℕ) : Prop :=
  ∀ i : Fin n, InInterval a' m i → |(c i).twist| ≤ β ∧ (c i).defect = η₀

/-- Adjacency of loci (definition §3.1, Q3): the target `[a', a' + m)`
is adjacent to the template `[a, a + m)` when it shares exactly one
boundary with it, on either side — it ends where the template begins,
or it begins where the template ends. -/
def Adjacent (a m a' : ℕ) : Prop := a' + m = a ∨ a + m = a'

/-- Decidability of interval membership, needed by `write`'s
conditional: `InInterval` is a plain definition (R-2), so instance
search does not unfold it unaided. -/
instance decidableInInterval (a m : ℕ) (i : Fin n) :
    Decidable (InInterval a m i) := by
  unfold InInterval
  infer_instance

/-- The write: the configuration that agrees with `c` everywhere off
the target interval `[a', a' + m)` and carries the word `w` on the
target, in the line's orientation (the target's `j`-th link takes
`w j`). -/
def write (c : Fin n → LinkState k) (a' m : ℕ)
    (w : Fin m → LinkState k) : Fin n → LinkState k :=
  fun i => if h : InInterval a' m i then
    w ⟨i.val - a', by have h1 := h.1; have h2 := h.2; omega⟩
  else c i

/-- The write layer of the step, parameterised by a gate predicate
`G`: the template `[a, a + m)` is a knot locus of `c` at threshold
`θ`, the target `[a', a' + m)` is adjacent to it, `G` holds at the
target, and `c'` is exactly the write of the word `w` on the target.
The written word is arbitrary at this layer — the copy-of relation
is R-4's brick, not this one. -/
def StepWith (G : (Fin n → LinkState k) → ℕ → ℕ → Prop)
    (c c' : Fin n → LinkState k) (θ : ℤ) (a m a' : ℕ)
    (w : Fin m → LinkState k) : Prop :=
  IsKnotLocus c θ a m ∧ Adjacent a m a' ∧ G c a' m ∧ c' = write c a' m w

/-- The induction step (definition §3.1): `StepWith` at the
definition's gate — in-band ∧ defect-neutral at the target, and
nothing else fires a step (§3.2). A relation, not a function: one
step at a time, adjacent only (Q3), equal length by construction. -/
def Step (c c' : Fin n → LinkState k) (θ β : ℤ) (η₀ : DefectVal k)
    (a m a' : ℕ) (w : Fin m → LinkState k) : Prop :=
  StepWith (fun c a' m => Gate c β η₀ a' m) c c' θ a m a' w

/-- The write is the identity off the target. -/
theorem write_of_not_mem {c : Fin n → LinkState k} {a' m : ℕ}
    {w : Fin m → LinkState k} {i : Fin n} (hi : ¬ InInterval a' m i) :
    write c a' m w i = c i := by
  unfold write
  split
  · exact absurd ‹InInterval a' m i› hi
  · rfl

/-- The write carries the written word on the target, in the line's
orientation. -/
theorem write_of_mem {c : Fin n → LinkState k} {a' m : ℕ}
    {w : Fin m → LinkState k} {i : Fin n} (hi : InInterval a' m i) :
    write c a' m w i =
      w ⟨i.val - a', by have h1 := hi.1; have h2 := hi.2; omega⟩ := by
  unfold write
  split
  · rfl
  · exact absurd hi ‹¬ InInterval a' m i›

/-- Frame, at the write layer: a step changes nothing off its
target. -/
theorem stepWith_frame {G : (Fin n → LinkState k) → ℕ → ℕ → Prop}
    {c c' : Fin n → LinkState k} {θ : ℤ} {a m a' : ℕ}
    {w : Fin m → LinkState k} (h : StepWith G c c' θ a m a' w) :
    ∀ i : Fin n, ¬ InInterval a' m i → c' i = c i := by
  intro i hi
  rw [h.2.2.2]
  exact write_of_not_mem hi

/-- Target, at the write layer: a step writes exactly the written
word on its target. -/
theorem stepWith_target {G : (Fin n → LinkState k) → ℕ → ℕ → Prop}
    {c c' : Fin n → LinkState k} {θ : ℤ} {a m a' : ℕ}
    {w : Fin m → LinkState k} (h : StepWith G c c' θ a m a' w) :
    ∀ (i : Fin n) (hi : InInterval a' m i),
      c' i = w ⟨i.val - a', by have h1 := hi.1; have h2 := hi.2; omega⟩ := by
  intro i hi
  rw [h.2.2.2]
  exact write_of_mem hi

/-- The step's template is a knot locus of the pre-step
configuration. -/
theorem step_template {c c' : Fin n → LinkState k} {θ β : ℤ}
    {η₀ : DefectVal k} {a m a' : ℕ} {w : Fin m → LinkState k}
    (h : Step c c' θ β η₀ a m a' w) : IsKnotLocus c θ a m :=
  h.1

/-- The step's gate holds at its target. -/
theorem step_gate {c c' : Fin n → LinkState k} {θ β : ℤ}
    {η₀ : DefectVal k} {a m a' : ℕ} {w : Fin m → LinkState k}
    (h : Step c c' θ β η₀ a m a' w) : Gate c β η₀ a' m :=
  h.2.2.1

/-- Disjointness is proved, not hypothesised: under `β < θ`, a gated
target shares no link with any knot locus. Every target link is
in-band (the gate), every knot link is at or above `θ`
(concentration), and `β < θ` separates the two. -/
theorem target_disjoint_of_gate {c : Fin n → LinkState k} {β θ : ℤ}
    (hβθ : β < θ) {η₀ : DefectVal k} {a' m a'' m'' : ℕ}
    (hgate : Gate c β η₀ a' m) (hloc : IsKnotLocus c θ a'' m'') :
    ∀ i : Fin n, ¬ (InInterval a' m i ∧ InInterval a'' m'' i) := by
  intro i hi
  have hband : |(c i).twist| ≤ β := (hgate i hi.1).1
  have hconc : θ ≤ |(c i).twist| := knotLocus_conc hloc i hi.2
  omega

/-- **Protection — K-L5's check, discharged as a theorem.** For any
firing step, the post-step configuration agrees with the pre-step
configuration on every knot locus of the pre-step configuration,
the template included: no firing step alters or destroys the
template knot or any bystander knot. -/
theorem step_protects {c c' : Fin n → LinkState k} {θ β : ℤ}
    (hβθ : β < θ) {η₀ : DefectVal k} {a m a' : ℕ}
    {w : Fin m → LinkState k} (h : Step c c' θ β η₀ a m a' w) :
    ∀ a'' m'' : ℕ, IsKnotLocus c θ a'' m'' → ∀ i : Fin n,
      InInterval a'' m'' i → c' i = c i := by
  intro a'' m'' hloc i hi
  have hnot : ¬ InInterval a' m i :=
    fun hmem => target_disjoint_of_gate hβθ (step_gate h) hloc i ⟨hmem, hi⟩
  exact stepWith_frame h i hnot

/-- The gate's structural corollary: no link of any knot locus of
the pre-step configuration lies in a firing step's target. -/
theorem no_knot_link_is_target {c c' : Fin n → LinkState k}
    {θ β : ℤ} (hβθ : β < θ) {η₀ : DefectVal k} {a m a' : ℕ}
    {w : Fin m → LinkState k} (h : Step c c' θ β η₀ a m a' w) :
    ∀ i : Fin n, (∃ a'' m'' : ℕ, IsKnotLocus c θ a'' m'' ∧
      InInterval a'' m'' i) → ¬ InInterval a' m i := by
  intro i hex hmem
  obtain ⟨a'', m'', hloc, hi⟩ := hex
  exact target_disjoint_of_gate hβθ (step_gate h) hloc i ⟨hmem, hi⟩

/-- A firing step's target is disjoint from its own template locus. -/
theorem step_target_disjoint_template {c c' : Fin n → LinkState k}
    {θ β : ℤ} (hβθ : β < θ) {η₀ : DefectVal k} {a m a' : ℕ}
    {w : Fin m → LinkState k} (h : Step c c' θ β η₀ a m a' w) :
    ∀ i : Fin n, ¬ (InInterval a' m i ∧ InInterval a m i) :=
  target_disjoint_of_gate hβθ (step_gate h) (step_template h)

/-- Gate locality: the gate at a target depends only on the
configuration restricted to the target. -/
theorem gate_local {c₁ c₂ : Fin n → LinkState k} {β : ℤ}
    {η₀ : DefectVal k} {a' m : ℕ}
    (hagree : ∀ i : Fin n, InInterval a' m i → c₁ i = c₂ i) :
    Gate c₁ β η₀ a' m ↔ Gate c₂ β η₀ a' m := by
  constructor
  · intro hg i hi
    have e : c₁ i = c₂ i := hagree i hi
    rw [← e]
    exact hg i hi
  · intro hg i hi
    have e : c₂ i = c₁ i := (hagree i hi).symm
    rw [← e]
    exact hg i hi

/-- Locus locality: knot-locus-hood depends only on the
configuration restricted to the locus and its two flanking links —
the locus part of the §3.3 read-set. -/
theorem knotLocus_local {c₁ c₂ : Fin n → LinkState k} {θ : ℤ}
    {a m : ℕ}
    (hagree : ∀ i : Fin n, InInterval a m i ∨ i.val = a - 1 ∨
      i.val = a + m → c₁ i = c₂ i) :
    IsKnotLocus c₁ θ a m ↔ IsKnotLocus c₂ θ a m := by
  have key : ∀ {x y : Fin n → LinkState k},
      (∀ i : Fin n, InInterval a m i ∨ i.val = a - 1 ∨ i.val = a + m →
        x i = y i) → IsKnotLocus x θ a m → IsKnotLocus y θ a m := by
    intro x y hxy hx
    refine ⟨hx.1, hx.2.1, hx.2.2.1, ?_, ?_, ?_⟩
    · intro i hi
      have e : x i = y i := hxy i (Or.inl hi)
      rw [← e]
      exact knotLocus_conc hx i hi
    · intro i hi
      have e : x i = y i := hxy i (Or.inr (Or.inl hi))
      rw [← e]
      exact knotLocus_flank_left hx i hi
    · intro i hi
      have e : x i = y i := hxy i (Or.inr (Or.inr hi))
      rw [← e]
      exact knotLocus_flank_right hx i hi
  constructor
  · exact key hagree
  · exact key (fun i hi => (hagree i hi).symm)

/-- **Step locality — K-L2(b)'s test surface.** Whether the step
with a given written word fires depends only on the configuration
restricted to the §3.3 read-set: the template locus and its flanks,
the target, and the target's flanks. Two configurations agreeing
there stand in the step relation, with the same written word,
together or not at all. -/
theorem step_local {c₁ c₂ : Fin n → LinkState k} {θ β : ℤ}
    {η₀ : DefectVal k} {a m a' : ℕ} {w : Fin m → LinkState k}
    (hagree : ∀ i : Fin n, InInterval a m i ∨ InInterval a' m i ∨
      i.val = a - 1 ∨ i.val = a + m ∨ i.val = a' - 1 ∨
      i.val = a' + m → c₁ i = c₂ i) :
    Step c₁ (write c₁ a' m w) θ β η₀ a m a' w ↔
      Step c₂ (write c₂ a' m w) θ β η₀ a m a' w := by
  have hagreeK : ∀ i : Fin n, InInterval a m i ∨ i.val = a - 1 ∨
      i.val = a + m → c₁ i = c₂ i := by
    intro i hi
    rcases hi with h | h | h
    · exact hagree i (Or.inl h)
    · exact hagree i (Or.inr (Or.inr (Or.inl h)))
    · exact hagree i (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hagreeG : ∀ i : Fin n, InInterval a' m i → c₁ i = c₂ i :=
    fun i hi => hagree i (Or.inr (Or.inl hi))
  constructor
  · intro h
    obtain ⟨hk, hadj, hg, -⟩ := h
    exact ⟨(knotLocus_local hagreeK).mp hk, hadj,
      (gate_local hagreeG).mp hg, rfl⟩
  · intro h
    obtain ⟨hk, hadj, hg, -⟩ := h
    exact ⟨(knotLocus_local hagreeK).mpr hk, hadj,
      (gate_local hagreeG).mpr hg, rfl⟩

/-- The gate's in-band conjunct, linkwise: every link of a gated
target is in-band. -/
theorem inBand_of_gate {c : Fin n → LinkState k} {β : ℤ}
    {η₀ : DefectVal k} {a' m : ℕ} (hgate : Gate c β η₀ a' m)
    {i : Fin n} (hi : InInterval a' m i) : InBand β (c i) :=
  (hgate i hi).1

/-- The gate's defect-neutral conjunct, linkwise: every link of a
gated target carries the neutral defect value. -/
theorem defect_eq_of_gate {c : Fin n → LinkState k} {β : ℤ}
    {η₀ : DefectVal k} {a' m : ℕ} (hgate : Gate c β η₀ a' m)
    {i : Fin n} (hi : InInterval a' m i) : (c i).defect = η₀ :=
  (hgate i hi).2

end ThetLogos.RopeCopyGatePin
