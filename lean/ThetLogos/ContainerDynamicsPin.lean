/-
# ContainerDynamicsPin — the container is a dynamics

**Lane grade only — built in an isolated worktree, not integrated, not
in the census. NO CLAIM. Dials 1/4, moved 0.**

**Origin: Zero's seeings of 2026-12-23 00:46 and 00:57 EST, verbatim:
"times arrow and heats arrows are the same out!"; "the container is
the dynamics of the identity over thermal entropy of time" — quoted
here as this line's mandate (T5), NOT as evidence. The governing
scope is `container-chain-scope-2026-12-23.md` (§4 IN FULL — the
entropy fence, this brick's load-bearing wall; §5 brick C-4; §7 the
kills; §11 the fences), fired by Zero 2026-12-23 01:01 EST:
"build it", under the scope's chair defaults — in particular
CH-2(a): the counting readout; CH-4(a): the identity moves. This
brick is C-4 of the Container Chain line: it builds on C-1's seat
(`ThetLogos.IdentityContainerSeatPin`, ledger 483) and C-3's change
locus (`ThetLogos.BoundaryInformationPin`, ledger 485: `diffSet`,
`diffSet_eq_empty_iff`). Ledger 466's `carryOver` is the in-tree
precedent for this brick's pattern — a thermal readout carried
*beside* a dynamics, as a readout and never as a step — cited as
precedent for the pattern only; its objects are not imported.**

## §4 — THE ENTROPY FENCE, PRINTED IN FULL ON THIS BRICK'S FACE

**This fence is a TYPE-LEVEL fence in this design.** The step law is
a field of the `Dynamics` structure whose type mentions only seat
states; the readout is a separate field; the derived readout is
defined from the trajectory alone. The dependency runs
trajectory → readout, never readout → trajectory — by construction
of the types, not by promise.

* **B-42 stands:** bench time is step count. The dynamics' index is
  a natural number `k`, the step count, and nothing else. Nothing in
  this brick defines, redefines, or renames time.
* **The bookkeeper discipline stands:** the second law is spoken
  Gibbs/KMS only, and entropy is bookkeeper, not author — entropy
  keeps the accounts of a dynamics; it does not drive, cause,
  force, or select any step. No theorem in this brick runs the
  readout backward into causation. Second-law language: none
  beyond this bookkeeper discipline, and this sentence says so.
* **The step law never mentions the readout.** `Dynamics.step`'s
  type is `(IdentityDatum S × Config S) → (IdentityDatum S ×
  Config S)` — seat states in, seat states out. It *cannot* mention
  `readout`: the field's type is closed over seat states before the
  readout field exists in the structure. The derived readout
  (`derivedReadout`) is defined from the trajectory (`traj`) alone.
* **Co-parameterization is the seated content of the arrows
  equation.** The trajectory is a function of the one index `k`;
  the seat's entropy readout is a function of the same `k`; there
  is one parameterization, and both readouts hang off it. That is
  the finite, provable shadow of *"times arrow and heats arrows
  are the same out!"* — seated as a statement about indices and
  readouts, labeled a **SHADOW** (B-22). **No theorem in this brick
  states that time is entropy, that entropy is time, or that
  either quantity equals the other.**
* **The word for `derivedReadout` in all prose is *the seat's
  entropy readout, a counting analogue*** — never "the entropy"
  plain (K-TST-MATTER discipline: it is a count of boundary
  changes). It has the bookkeeper's shape (monotone,
  trajectory-derived, never driving) and none of thermal entropy's
  substance (no energy, no temperature, no Gibbs weight).
* **Monotonicity, the contrast this brick is built around:**
  monotonicity is a **HYPOTHESIS** for a carried readout (the
  structure's `mono` field, stated on the structure's face) and a
  **THEOREM** for the derived one (`derivedReadout_mono`, a
  counting argument).

WHAT THIS BRICK PROVES, about C-1's finite container seat:

* **THE TRAJECTORY LAWS** (`traj_zero`, `traj_succ`, `idAt_zero`):
  the trajectory is the step law's iteration from the seed,
  indexed by step count only.
* **THE LEDGER BALANCES EXACTLY** (`changeInd_eq_one_iff`,
  `changeInd_eq_zero_iff`, `derivedReadout_succ`): the per-step
  ledger entry `changeInd D j` is 1 iff the identity changed at
  step `j` and 0 iff it did not — read off C-3's change locus at
  successive steps — and the seat's entropy readout, a counting
  analogue, accumulates exactly those entries.
* **THE DERIVED READOUT IS MONOTONE** (`derivedReadout_mono`):
  proved, not assumed — each step adds 0 or 1, so the accumulated
  count never decreases. And it is bounded by the step count
  itself (`derivedReadout_le`): the ledger never exceeds the
  number of steps taken.
* **CONTAINMENT IS PRESERVED ALONG THE TRAJECTORY**
  (`contained_traj`): if the seed is contained and the step law
  preserves containment state-by-state, then at every step the
  contained datum is contained by that step's identity datum —
  the container moves, and at every step it still contains. This
  is a real induction, not a structure field: containment is NOT
  built into the state, precisely so this is a theorem.
* **THE CO-PARAMETERIZATION CONTENT** (`derivedReadout_congr`):
  the derived readout is a function of the identity's motion
  alone — two dynamics with the same identity trajectory (the
  same parameterization by the single step index) carry the same
  ledger. This is the seat's arrows SHADOW (§4): one index, two
  readouts; no identity of quantities is stated anywhere.
* **THE STASIS LAW** (`derivedReadout_eq_zero_of_idAt_const`): a
  trajectory whose identity datum never changes accumulates
  nothing — no motion, no accumulation; the readout cannot
  manufacture entropy for a container that does not move.

**K-CHAIN-ENTROPY-AUTHOR does not fire: the step law's TYPE cannot
mention the readout (its type is closed over seat states); the
derived readout is defined from the trajectory alone; no theorem
runs entropy backward into causation; B-42 is untouched — the only
index anywhere in this brick is the step count `k : ℕ`; and there
is no second-law language beyond the bookkeeper discipline stated
above. K-CONTAINER-COSTUME does not fire: monotonicity of the
derived readout is proved, not assumed; containment preservation
is an induction, not a field; the ledger laws are exact iff
statements, not restatements. K-CHAIN-BY-WORD does not fire:
nothing here asserts the chain; the chain is C-5's exam to earn.
K-CHAIN-TET does not fire: the identity datum is a finite function
on a finite boundary set; it is NOT Tet, not the root pair's
identity face, and nothing here names it so. K-TST-STRING stays
ARMED; K-TST-MATTER stays ARMED (the readout is a count of
boundary changes; nothing is named a mass, a temperature, or "the
entropy" plain). NO CLAIM. Dials 1/4, moved 0.**

SHADOW LANGUAGE (B-22): "container", "dynamics" and "entropy
readout" name this seat's finite objects only — a step law on a
finite seat's states, its iteration, and a count of boundary
changes along it — never a physical container, a physical
dynamics, or thermal entropy itself. FENCES (§11): finite grade
only; no values (no parameter here is a physical constant or a
measured anything, K-FT-VALUE stands); landed law is not amended.
-/

import Mathlib.Tactic
import ThetLogos.IdentityContainerSeatPin
import ThetLogos.BoundaryInformationPin

namespace ThetLogos.ContainerDynamicsPin

open ThetLogos.IdentityContainerSeatPin
open ThetLogos.BoundaryInformationPin

variable {S : ContainerSeat}

/-! ## §0 — the dynamics: step law, seed, and carried readout as data -/

/-- The container dynamics at a seat: a **step law carried as
data** — a named transition on seat states (an identity datum
paired with a contained datum) — a **seed** state, and the
entropy readout **carried as data** beside the dynamics, with
monotonicity as a stated hypothesis on the structure's face
(scope §4).

THE FENCE, IN THE TYPES: `step`'s type mentions only seat states —
`(IdentityDatum S × Config S) → (IdentityDatum S × Config S)`. It
cannot mention `readout`: entropy never selects, gates, weights,
or forces a step (K-CHAIN-ENTROPY-AUTHOR's firing condition,
excluded by construction). -/
structure Dynamics (S : ContainerSeat) where
  step : (IdentityDatum S × Config S) → (IdentityDatum S × Config S)
  seed : IdentityDatum S × Config S
  readout : ℕ → ℕ
  mono : Monotone readout

variable {D D₁ D₂ : Dynamics S} {k j : ℕ}

/-- The trajectory: the step law's iteration from the seed,
indexed by step count ONLY (B-42 — the only index is `k : ℕ`;
nothing here defines or renames time). -/
def traj (D : Dynamics S) : ℕ → IdentityDatum S × Config S :=
  fun k => D.step^[k] D.seed

/-- The identity datum at step `k`: the first component of the
trajectory's state at that step. (The contained datum at step `k`
is `(traj D k).2`, used inline; there is no separate def.) -/
def idAt (D : Dynamics S) (k : ℕ) : IdentityDatum S :=
  (traj D k).1

/-! ## §1 — the trajectory laws -/

/-- The trajectory at step 0 is the seed. -/
theorem traj_zero : traj D 0 = D.seed :=
  Function.iterate_zero_apply D.step D.seed

/-- The trajectory at step `k+1` is one step from the trajectory
at step `k`. -/
theorem traj_succ : traj D (k + 1) = D.step (traj D k) :=
  Function.iterate_succ_apply' D.step k D.seed

/-- The identity datum at step 0 is the seed's identity datum. -/
theorem idAt_zero : idAt D 0 = D.seed.1 := by
  rw [idAt, traj_zero]

/-! ## §2 — the ledger: per-step entries and the derived readout -/

/-- The per-step ledger entry: 1 iff the identity changed at step
`j`, read off C-3's change locus (`diffSet`) at successive steps —
1 iff the set of boundary sites where the identity data at steps
`j+1` and `j` differ is nonempty. The `if` is on a Nat-card
equality, so it is decidable with no classical choice. -/
def changeInd [DecidableEq S.A] (D : Dynamics S) (j : ℕ) : ℕ :=
  if (diffSet (idAt D (j + 1)) (idAt D j)).card = 0 then 0 else 1

/-- **THE DERIVED READOUT** — *the seat's entropy readout, a
counting analogue*: the accumulated boundary-change count,
`∑ j < k, changeInd D j`, defined from the trajectory alone. The
dependency runs trajectory → readout, never readout → trajectory
(§4). It is a count of boundary changes — never "the entropy"
plain. -/
def derivedReadout [DecidableEq S.A] (D : Dynamics S) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, changeInd D j

/-- The derived readout at step 0 is 0: no steps taken, nothing
accumulated. -/
theorem derivedReadout_zero [DecidableEq S.A] :
    derivedReadout D 0 = 0 := by
  simp [derivedReadout]

/-- The derived readout's step law: at each step it grows by
exactly that step's ledger entry. -/
theorem derivedReadout_succ [DecidableEq S.A] :
    derivedReadout D (k + 1) = derivedReadout D k + changeInd D k :=
  Finset.sum_range_succ _ _

/-- **THE LEDGER BALANCES EXACTLY, the 1-side**: the entry at step
`j` is 1 iff the identity changed at that step — via C-3's
`diffSet_eq_empty_iff` and `Finset.card_eq_zero`. -/
theorem changeInd_eq_one_iff [DecidableEq S.A] :
    changeInd D j = 1 ↔ idAt D (j + 1) ≠ idAt D j := by
  unfold changeInd
  split_ifs with h
  · constructor
    · intro h01
      exact absurd h01 (by decide)
    · intro hne
      exact absurd
        (diffSet_eq_empty_iff.mp (Finset.card_eq_zero.mp h)) hne
  · constructor
    · intro _ heq
      exact h (Finset.card_eq_zero.mpr
        (diffSet_eq_empty_iff.mpr heq))
    · intro _
      rfl

/-- **THE LEDGER BALANCES EXACTLY, the 0-side**: the entry at step
`j` is 0 iff the identity did not change at that step. -/
theorem changeInd_eq_zero_iff [DecidableEq S.A] :
    changeInd D j = 0 ↔ idAt D (j + 1) = idAt D j := by
  unfold changeInd
  split_ifs with h
  · constructor
    · intro _
      exact diffSet_eq_empty_iff.mp (Finset.card_eq_zero.mp h)
    · intro _
      rfl
  · constructor
    · intro h10
      exact absurd h10 (by decide)
    · intro heq
      exact absurd (Finset.card_eq_zero.mpr
        (diffSet_eq_empty_iff.mpr heq)) h

/-- **THE DERIVED READOUT IS MONOTONE** — a THEOREM here, where
monotonicity is a HYPOTHESIS (the `mono` field) for a carried
readout: a counting argument — each step adds 0 or 1, so the
accumulated count of boundary changes never decreases. -/
theorem derivedReadout_mono [DecidableEq S.A] :
    Monotone (derivedReadout D) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [derivedReadout_succ]
  exact Nat.le_add_right _ _

/-- The ledger never exceeds the step count: after `k` steps, the
accumulated boundary-change count is at most `k` — the bookkeeping
bound. (`changeInd ≤ 1` is a tactic-local have: each entry is 0 or
1 by its defining `if`.) -/
theorem derivedReadout_le [DecidableEq S.A] :
    derivedReadout D k ≤ k := by
  have changeInd_le_one : ∀ j, changeInd D j ≤ 1 := by
    intro j
    unfold changeInd
    split <;> omega
  induction k with
  | zero => rw [derivedReadout_zero]
  | succ n ih =>
    rw [derivedReadout_succ]
    have h1 := changeInd_le_one n
    omega

/-! ## §3 — containment along the trajectory -/

/-- **CONTAINMENT IS PRESERVED ALONG THE TRAJECTORY**: if the
seed's contained datum is contained by the seed's identity datum,
and the step law preserves containment state-by-state, then at
every step the contained datum is contained by that step's
identity datum — the container moves, and at every step it still
contains. A real induction, not a structure field: containment is
NOT built into the state, precisely so this is a theorem. -/
theorem contained_traj :
    ContainedBy S D.seed.2 D.seed.1
      → (∀ st, ContainedBy S st.2 st.1
          → ContainedBy S (D.step st).2 (D.step st).1)
      → ∀ k, ContainedBy S (traj D k).2 (traj D k).1 := by
  intro hseed hstep k
  induction k with
  | zero => rwa [traj_zero]
  | succ n ih =>
    rw [traj_succ]
    exact hstep _ ih

/-! ## §4 — co-parameterization and stasis -/

/-- **THE CO-PARAMETERIZATION CONTENT**: the derived readout is a
function of the identity's motion alone — two dynamics with the
same identity trajectory, the same parameterization by the single
step index, carry the same ledger. This is the seat's arrows
SHADOW (§4): one index, two readouts; no identity of quantities
is stated anywhere — no theorem here states that time is entropy
or entropy is time. -/
theorem derivedReadout_congr [DecidableEq S.A] :
    (∀ k, idAt D₁ k = idAt D₂ k)
      → ∀ k, derivedReadout D₁ k = derivedReadout D₂ k := by
  intro h k
  have hchange : ∀ j, changeInd D₁ j = changeInd D₂ j := by
    intro j
    unfold changeInd
    rw [h (j + 1), h j]
  induction k with
  | zero => rw [derivedReadout_zero, derivedReadout_zero]
  | succ n ih =>
    rw [derivedReadout_succ, derivedReadout_succ, ih, hchange n]

/-- **THE STASIS LAW**: a trajectory whose identity datum never
changes accumulates nothing — the seat's entropy readout, a
counting analogue, is 0 at every step. No motion, no accumulation;
the readout cannot manufacture entropy for a container that does
not move. -/
theorem derivedReadout_eq_zero_of_idAt_const [DecidableEq S.A] :
    (∀ k, idAt D (k + 1) = idAt D k)
      → ∀ k, derivedReadout D k = 0 := by
  intro h k
  induction k with
  | zero => exact derivedReadout_zero
  | succ n ih =>
    rw [derivedReadout_succ, ih,
      changeInd_eq_zero_iff.mpr (h n)]

end ThetLogos.ContainerDynamicsPin
