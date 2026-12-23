import Mathlib.Tactic

/-!
# KnotGroundSeatPin — KG-1 of the knot-and-ground line: the seat

**Lane grade only — built in an isolated worktree, not integrated, not in
the census. NO CLAIM. Dials 1/4, moved 0.**

**THE STANDING GUARD, NAMED FIRST: K-TST-MATTER IS ARMED, and it guards
exactly this door.** The outward sentence "the grounded knot is matter" —
and every synonym or paraphrase of it — is FORBIDDEN IN ADVANCE in any
commit, report, or post, under every outcome of this line. The seeing's
matter question is NOT answered by this brick, in either direction.

**Origin:** Zero's seeing sequence, 2026-12-23 13:34–13:35 EST, verbatim:
"what if the bossinic knot of | triggered connection to the next level
of 9" → "a string with a knot that finds ground would be matter?" —
quoted here as the line's MOTIVATION (T5), NOT as evidence. The word
"bossinic" is Zero's, held verbatim in the scope's motivation only; no
declaration in this module carries it or any expansion of it, and the
motivation's "9" is assigned nothing (K-KNOT-VALUE). Firing: Zero,
2026-12-23 13:36 EST, verbatim: "build it".

**Governing scope:** `~/workspace/proactivity/knot-and-ground-scope-
2026-12-23.md` §2 (the standing guard), §4 (the seat), §5 (brick KG-1),
§7 (pre-registered kills), §8 chairs KG-C1(a), KG-C2(a), KG-C3(a),
KG-C4(a), KG-C5(a), KG-C6(a), §11 (fences).

## The seat

Sites are `Fin m` at a seat `S : KnotGroundSeat m` whose field
`m_pos : 0 < m` excludes the empty site line by hypothesis, not by
silence. The seat's **ground** is site `0` — the carrier's own origin,
named `ground S` (chair KG-C4(a)). A **string** is a path
`p : Fin (n + 1) → Fin m`. The **knot datum** (`HasKnot`) is a
*non-adjacent return*: positions `i, j` with `i.val + 2 ≤ j.val` and
`p i = p j` — the string meeting its own body (chair KG-C3(a); a pause
`p i = p (i+1)` is a staying, not a meeting, and does not count). The
**ground datum** (`FindsGround`) is a position at the ground site. The
**pull** is one settling step of a site toward ground — truncated
subtraction, `⟨s.val - 1, _⟩` — admitted as arithmetic on the carrier
before any readout exists (chair KG-C5(a)); `step` applies it at every
position and `iter` iterates it.

## Finite grade only

**This seat is finite data only** — a path over `Fin m`, a return
datum, a named ground site, an arithmetic step. The "knot" here is
self-contact data (a non-adjacent return), **NOT a knot invariant, not
knot type, not topology**. No continuum string is imported, defined, or
suggested; the pull is not a thermal or physical map; nothing physical
is claimed.

## The knot-collision

This line's knot — a path's non-adjacent return to a site — is a
different object from `RopeKnotLocusPin`'s knot locus: a maximal
interval of links at/above a twist threshold with both flanks strictly
below, inside the adopted B-20 copying definition. That object has no
path, no return, and no ground; this one has no threshold and no
copying. The two are named wherever they could meet. No rope-life
module is imported here, and no copying object is used anywhere in
this module (K-KNOT-DEPENDENCY).

## Kills at this brick

* K-TST-MATTER STAYS ARMED: the forbidden sentence of scope §2 is not
  asserted anywhere in this module, in either direction.
* K-KNOT-COSTUME DOES NOT FIRE: the knot datum is a non-adjacent
  return (a pause does not count), the ground datum is one named
  site, and the three corner exhibits below are pairwise distinct in
  verdict — each datum does visible work.
* K-KNOT-VALUE DOES NOT FIRE: no physical constant or value is
  assigned anywhere; `m`, path lengths, and the exhibits' site values
  are finite model data, stated as such.
* K-KNOT-DEPENDENCY DOES NOT FIRE: Mathlib only; the rope knot locus
  is named as a different object and imported nowhere.
* K-KNOT-DEGENERATE DOES NOT FIRE: `m_pos` is a seat field, and
  `pull_eq_self_iff` — the pull fixes EXACTLY the ground — is this
  brick's standing test, proved below.
* K-KNOT-EXAM-SWAP: the exam seat and the three corner exhibits are
  fixed at this brick, in the lane contract, before any exam exists;
  the exhibits stated here are the exam's future derived data source.
* K-TST-STRING STAYS ARMED.
-/

namespace ThetLogos.KnotGroundSeatPin

/-- The knot-and-ground seat over the site line `Fin m`: the standing
field `0 < m` excludes the empty site line by hypothesis, not by
silence (chair KG-C4(a)). -/
structure KnotGroundSeat (m : ℕ) where
  /-- The site line is nonempty. -/
  m_pos : 0 < m

/-- The ground site of the seat: site `0` of the finite line — the
carrier's own origin, named by the seat. The distinguished reference a
configuration resolves against, carried as seat data. -/
def ground (S : KnotGroundSeat m) : Fin m :=
  ⟨0, S.m_pos⟩

/-- One settling step of a site toward ground: a site at ground stays
(`0 - 1 = 0` in ℕ); any other site moves one unit toward it. Defined
from the carrier's arithmetic alone (chair KG-C5(a)). -/
def pull (S : KnotGroundSeat m) (s : Fin m) : Fin m :=
  ⟨s.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩

/-- The settling step on a whole string: the pull applied at every
position. -/
def step (S : KnotGroundSeat m) {n : ℕ} (p : Fin (n + 1) → Fin m) :
    Fin (n + 1) → Fin m :=
  fun i => pull S (p i)

/-- The `k`-fold settling of a string. -/
def iter (S : KnotGroundSeat m) {n : ℕ} (k : ℕ) (p : Fin (n + 1) → Fin m) :
    Fin (n + 1) → Fin m :=
  (step S)^[k] p

/-- The knot datum: the string meets its own body — a *non-adjacent
return*, positions `i, j` with `i.val + 2 ≤ j.val` at one site
(chair KG-C3(a)). Self-contact as data; not a knot invariant. -/
def HasKnot (S : KnotGroundSeat m) {n : ℕ} (p : Fin (n + 1) → Fin m) : Prop :=
  ∃ i j : Fin (n + 1), i.val + 2 ≤ j.val ∧ p i = p j

/-- The ground datum: some position of the string sits at the seat's
ground site. A decidable finite condition, not a metaphor. -/
def FindsGround (S : KnotGroundSeat m) {n : ℕ} (p : Fin (n + 1) → Fin m) :
    Prop :=
  ∃ i : Fin (n + 1), p i = ground S

/-- The exam seat: `m = 3`, fixed by chair KG-C6(a) before this brick
lands (K-KNOT-EXAM-SWAP) — the smallest site line where all three
corner exhibits below live. -/
def examSeat : KnotGroundSeat 3 :=
  ⟨by decide⟩

/-- Corner exhibit, knotted and grounded: a return at positions
(0, 2) — value `1` at both — and the ground site at position 3. -/
def groundedKnotted : Fin 4 → Fin 3 :=
  ![1, 2, 1, 0]

/-- Corner exhibit, knotted and ungrounded: a return at positions
(0, 2) — value `1` at both — and no position at the ground site. -/
def ungroundedKnotted : Fin 4 → Fin 3 :=
  ![1, 2, 1, 2]

/-- Corner exhibit, grounded and unknotted: the ground site at
position 1, and every non-adjacent pair at distinct sites —
(0, 2): `2 ≠ 1`; (0, 3): `2 ≠ 1`; (1, 3): `0 ≠ 1`. -/
def groundedPlain : Fin 4 → Fin 3 :=
  ![2, 0, 1, 1]

variable {m n : ℕ} {S : KnotGroundSeat m} {p : Fin (n + 1) → Fin m}
  {s : Fin m} {a : Fin (n + 1)}

/-- The ground site has value `0`. -/
theorem ground_val : (ground S).val = 0 :=
  rfl

/-- The pull's value law: one unit toward ground, truncated at `0`. -/
theorem pull_val : (pull S s).val = s.val - 1 :=
  rfl

/-- The pull fixes the ground site. -/
theorem pull_ground : pull S (ground S) = ground S := by
  apply Fin.ext
  simp [pull_val, ground_val]

/-- The pull fixes EXACTLY the ground site: a site is unmoved by one
settling step iff it is the ground. The K-KNOT-DEGENERATE standing
test at this brick. -/
theorem pull_eq_self_iff : pull S s = s ↔ s = ground S := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    simp only [pull_val] at hv
    apply Fin.ext
    simp only [ground_val]
    omega
  · intro h
    rw [h]
    exact pull_ground

/-- The iterate closed form: after `k` pulls, a site's value is its
value minus `k`, truncated. -/
theorem pull_iter_val (k : ℕ) : ((pull S)^[k] s).val = s.val - k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', pull_val, ih, Nat.sub_sub]

/-- The ground site is fixed by every iterate of the pull. -/
theorem pull_iter_ground (k : ℕ) : (pull S)^[k] (ground S) = ground S := by
  apply Fin.ext
  rw [pull_iter_val, ground_val, Nat.zero_sub]

/-- Uniform settling: after `m` pulls, every site sits at ground. -/
theorem pull_iter_eq_ground : (pull S)^[m] s = ground S := by
  apply Fin.ext
  rw [pull_iter_val, ground_val, Nat.sub_eq_zero_of_le (le_of_lt s.isLt)]

/-- The step on a string is the pull at each position. -/
theorem step_apply (i : Fin (n + 1)) : step S p i = pull S (p i) :=
  rfl

/-- Zero settlings change nothing. -/
theorem iter_zero : iter S 0 p = p :=
  rfl

/-- One more settling is the step after the rest. -/
theorem iter_succ (k : ℕ) : iter S (k + 1) p = step S (iter S k p) := by
  simp only [iter, Function.iterate_succ_apply']

/-- The iterate on a string is pointwise the iterate of the pull. -/
theorem iter_apply : ∀ (k : ℕ) (p : Fin (n + 1) → Fin m) (i : Fin (n + 1)),
    iter S k p i = (pull S)^[k] (p i) := by
  intro k
  induction k with
  | zero => intro p i; rfl
  | succ k ih =>
      intro p i
      rw [iter_succ, step_apply, ih, Function.iterate_succ_apply']

/-- Contact is preserved by every iterate: a knotted string stays
knotted all the way down the settling. -/
theorem knot_iter {k : ℕ} (h : HasKnot S p) : HasKnot S (iter S k p) := by
  obtain ⟨i, j, hij, hEq⟩ := h
  exact ⟨i, j, hij, by rw [iter_apply, iter_apply, hEq]⟩

/-- A grounded string stays grounded under every iterate: its grounded
position is carried to the ground site, which the pull fixes. -/
theorem findsGround_iter {k : ℕ} (h : FindsGround S p) :
    FindsGround S (iter S k p) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, by rw [iter_apply, ha, pull_iter_ground]⟩

/-- The anchor law: a position sitting at ground is never moved by
any iterate of the settling. -/
theorem anchor_iter (ha : p a = ground S) (k : ℕ) : iter S k p a = p a := by
  rw [iter_apply, ha, pull_iter_ground]

/-- Uniform settling for strings: at step `m`, every string is the
constant ground string. -/
theorem iter_settles : iter S m p = fun _ => ground S := by
  funext i
  rw [iter_apply, pull_iter_eq_ground]

/-- The grounded-knotted exhibit is knotted: the return at (0, 2),
both positions at site `1`, distance exactly `2`. -/
theorem exam_groundedKnotted_knot : HasKnot examSeat groundedKnotted :=
  ⟨0, 2, by decide, rfl⟩

/-- The grounded-knotted exhibit finds ground: position 3 sits at
site `0`, the ground. -/
theorem exam_groundedKnotted_ground : FindsGround examSeat groundedKnotted :=
  ⟨3, rfl⟩

/-- The ungrounded-knotted exhibit is knotted: the return at (0, 2). -/
theorem exam_ungroundedKnotted_knot : HasKnot examSeat ungroundedKnotted :=
  ⟨0, 2, by decide, rfl⟩

/-- The ungrounded-knotted exhibit does not find ground: no position
sits at site `0` — checked at every position. -/
theorem exam_ungroundedKnotted_not_ground :
    ¬ FindsGround examSeat ungroundedKnotted := by
  rintro ⟨i, hi⟩
  fin_cases i <;> revert hi <;> decide

/-- The grounded-plain exhibit finds ground: position 1. -/
theorem exam_groundedPlain_ground : FindsGround examSeat groundedPlain :=
  ⟨1, rfl⟩

/-- The grounded-plain exhibit is not knotted: every non-adjacent pair
sits at distinct sites — checked at every pair of positions. -/
theorem exam_groundedPlain_not_knot : ¬ HasKnot examSeat groundedPlain := by
  rintro ⟨i, j, hij, hEq⟩
  fin_cases i <;> fin_cases j <;> revert hij hEq <;> decide

end ThetLogos.KnotGroundSeatPin
