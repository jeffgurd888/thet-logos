import ThetLogos.KnotGroundSeatPin
import ThetLogos.KnotGroundPersistencePin
import Mathlib.Tactic

/-!
# KnotGroundExamPin — KG-3 of the knot-and-ground line: the exam

**Lane grade only — built in an isolated worktree, not integrated, not in
the census. NO CLAIM. Dials 1/4, moved 0.**

**THE STANDING GUARD, NAMED FIRST: K-TST-MATTER IS ARMED, and it guards
exactly this door.** The outward sentence "the grounded knot is matter" —
and every synonym or paraphrase of it — is FORBIDDEN IN ADVANCE in any
commit, report, or post, under every outcome of this line. The seeing's
matter question is NOT answered by this brick, in either direction. What
this brick earns is the exam's finite sentence about a finite seat,
stated at §6 conjunct 4 and nowhere beyond it.

**Origin:** Zero's seeing sequence, 2026-12-23 13:34–13:35 EST, verbatim:
"what if the bossinic knot of | triggered connection to the next level
of 9" → "a string with a knot that finds ground would be matter?" —
quoted here as the line's MOTIVATION (T5), NOT as evidence. The word
"bossinic" is Zero's, held verbatim in the scope's motivation only; no
declaration in this module carries it or any expansion of it, and the
motivation's "9" is assigned nothing (K-KNOT-VALUE). Firing: Zero,
2026-12-23 13:36 EST, verbatim: "build it".

**Governing scope:** `~/workspace/proactivity/knot-and-ground-scope-
2026-12-23.md` §2 (the standing guard), §5 (brick KG-3), §6 (the exam —
the four conjuncts, stated exactly), §7 (pre-registered kills),
§8 chair KG-C6(a), §11 (fences).

## The exam

The closing conjunction of scope §6 at the exam seat (`examSeat`,
`m = 3`, positions `Fin 4` — fixed at KG-1 by chair KG-C6(a), before
any exam existed). Every exhibit is **derived from KG-1's seat data**:
the exam string is KG-1's `groundedKnotted`; the contrasts are KG-1's
`ungroundedKnotted` and `groundedPlain`. No configuration is hand-written
into this brick (K-KNOT-EXAM-SWAP). The four conjuncts:

1. **Knot and ground at the seat** — the exam string is knotted
   (contact pair (0, 2)) and grounded (position 3 at the ground site),
   computed from KG-1's exhibit verdicts.
2. **Persistence earned** — the exam string persists, by KG-2's iff;
   its contact pair's common value is computed at every step
   (`1 - k`: 1, then 0, then 0, then 0 — the pair settles onto ground
   together, in contact throughout), and its anchor at position 3 is
   at ground from step 0 and never moved.
3. **The two failures** — the knotted string without ground does not
   persist (it has the contact and *no anchor*), and the grounded
   string without a knot does not persist (it has the anchor and *no
   contact*); each failure is discharged through KG-2's iff with its
   failing half named as its own theorem.
4. **The settling** — at `k = m = 3` the exam string is the constant
   ground string, and its contact pair sits in contact at the ground
   site. The finite sentence this line permits itself: **the knot, in
   contact at every step, sits at ground at the settling step, and its
   anchor never moved.** Nothing beyond that sentence is asserted by
   this brick, in the module or in any report (scope §2, §10).

## Finite grade only

**This exam is finite data only** — computations at one small seat,
every value forced by KG-1/KG-2's general theorems applied to derived
data. The "knot" here is self-contact data (a non-adjacent return),
**NOT a knot invariant, not knot type, not topology**. The pull is not
a thermal or physical map; the settling is not a physical process;
nothing physical is claimed.

## Kills at this brick

* K-TST-MATTER STAYS ARMED: the forbidden sentence of scope §2 is not
  asserted anywhere in this module, in either direction.
* K-KNOT-COSTUME DOES NOT FIRE: the exam's verdicts are forced by
  KG-2's iff applied to KG-1's derived exhibits — the distinction
  between the three corners is the exam's content, and each failure
  names its failing half.
* K-KNOT-EXAM-SWAP DOES NOT FIRE: the exam seat is KG-1's `examSeat`
  (`m = 3`, positions `Fin 4`, chair KG-C6(a)), fixed before this
  brick existed, and every exhibit is cited from KG-1 — none is
  hand-written here.
* K-KNOT-VALUE DOES NOT FIRE: no physical constant or value is
  assigned anywhere; the exam's numbers are finite model data of the
  seat, stated as such.
* K-KNOT-DEPENDENCY DOES NOT FIRE: this brick imports KG-1, KG-2,
  and Mathlib only. No other line's exam is a premise; the rope-life
  knot locus is a different object and is imported nowhere.
* K-KNOT-DEGENERATE DOES NOT FIRE: the seat's standing tests stand at
  KG-1, and the exam's three corners are pairwise distinct in verdict
  — persistence holds at exactly one of the three.
* K-TST-STRING STAYS ARMED.
-/

namespace ThetLogos.KnotGroundExamPin

open ThetLogos.KnotGroundSeatPin
open ThetLogos.KnotGroundPersistencePin

/-- The exam string: KG-1's `groundedKnotted` exhibit, cited — derived
from KG-1's seat data, never re-entered by hand (K-KNOT-EXAM-SWAP). -/
def examString : Fin 4 → Fin 3 :=
  groundedKnotted

/-- The contact pair's first position, named: position `0` of the exam
string. -/
def contactI : Fin 4 :=
  0

/-- The contact pair's second position, named: position `2` of the
exam string, at distance exactly `2` from `contactI`. -/
def contactJ : Fin 4 :=
  2

/-- The anchor position, named: position `3` of the exam string, at
the ground site from step `0`. -/
def anchorPos : Fin 4 :=
  3

/-- Conjunct 1, knot half: the exam string is knotted — KG-1's verdict
on its own exhibit, cited. -/
theorem exam_knot : HasKnot examSeat examString :=
  exam_groundedKnotted_knot

/-- Conjunct 1, ground half: the exam string finds ground — KG-1's
verdict on its own exhibit, cited. -/
theorem exam_ground : FindsGround examSeat examString :=
  exam_groundedKnotted_ground

/-- Conjunct 2: the exam string persists — KG-2's iff applied to
conjunct 1. -/
theorem exam_persists : Persists examSeat examString :=
  persists_iff.mpr ⟨exam_knot, exam_ground⟩

/-- The contact pair's common value at `contactI`, computed at every
step: `1 - k` — it is `1` at step `0` and sits at ground from step `1`
on, settling onto ground together with its partner. -/
theorem exam_val_contactI (k : ℕ) :
    (iter examSeat k examString contactI).val = 1 - k := by
  have h1 : (examString contactI).val = 1 := by decide
  rw [iter_apply, pull_iter_val, h1]

/-- The contact pair's common value at `contactJ`, computed at every
step: the same `1 - k` — the pair is in contact throughout because
both positions carry the same value at every iterate. -/
theorem exam_val_contactJ (k : ℕ) :
    (iter examSeat k examString contactJ).val = 1 - k := by
  have h1 : (examString contactJ).val = 1 := by decide
  rw [iter_apply, pull_iter_val, h1]

/-- Conjunct 2, contact half: the named contact pair is in contact at
every iterate — both positions carry value `1 - k` at step `k`. -/
theorem exam_contact_at (k : ℕ) :
    iter examSeat k examString contactI =
      iter examSeat k examString contactJ := by
  apply Fin.ext
  rw [exam_val_contactI, exam_val_contactJ]

/-- The anchor position sits at the ground site from step `0`: its
value is the ground's value. -/
theorem exam_anchor_val : examString anchorPos = ground examSeat :=
  rfl

/-- Conjunct 2, anchor half: the anchor position is never moved by
any iterate (KG-1's `anchor_iter`). -/
theorem exam_anchor (k : ℕ) :
    iter examSeat k examString anchorPos = examString anchorPos :=
  anchor_iter exam_anchor_val k

/-- The anchor's value at every iterate: `0`, the ground's value —
computed, not assumed. -/
theorem exam_anchor_val_iter (k : ℕ) :
    (iter examSeat k examString anchorPos).val = 0 := by
  rw [exam_anchor, exam_anchor_val, ground_val]

/-- Conjunct 3, first failure: the knotted string without ground does
not persist — discharged through KG-2's corollary, with KG-1's two
verdicts on the exhibit as its premises. -/
theorem exam_ungrounded_not_persists :
    ¬ Persists examSeat ungroundedKnotted :=
  not_persists_of_knot_not_ground exam_ungroundedKnotted_knot
    exam_ungroundedKnotted_not_ground

/-- Conjunct 3, second failure: the grounded string without a knot
does not persist — discharged through KG-2's corollary, with KG-1's
two verdicts on the exhibit as its premises. -/
theorem exam_plain_not_persists : ¬ Persists examSeat groundedPlain :=
  not_persists_of_ground_not_knot exam_groundedPlain_ground
    exam_groundedPlain_not_knot

/-- The first failure's failing half, named: the ungrounded knotted
string has NO anchor — every position is moved by the first step
(via KG-2's `anchor_iff`). -/
theorem exam_ungrounded_no_anchor :
    ¬ HasAnchor examSeat ungroundedKnotted :=
  fun h => exam_ungroundedKnotted_not_ground (anchor_iff.mp h)

/-- The second failure's failing half, named: the grounded plain
string has NO persistent contact — no pair is in contact even at
iterate `0` (via KG-2's `contact_persists_iff`). -/
theorem exam_plain_no_contact :
    ¬ ContactPersists examSeat groundedPlain :=
  fun h => exam_groundedPlain_not_knot (contact_persists_iff.mp h)

/-- Conjunct 4: at the settling step `k = m = 3`, the exam string is
the constant ground string (KG-1's `iter_settles`). -/
theorem exam_settles :
    iter examSeat 3 examString = fun _ => ground examSeat :=
  iter_settles

/-- Conjunct 4, contact at ground: at the settling step the contact
pair's first position sits at the ground site. -/
theorem exam_settled_contactI :
    iter examSeat 3 examString contactI = ground examSeat :=
  congrFun exam_settles contactI

/-- Conjunct 4, contact at ground: at the settling step the contact
pair's second position sits at the ground site — the pair is in
contact at the ground site, having been in contact at every earlier
iterate. -/
theorem exam_settled_contactJ :
    iter examSeat 3 examString contactJ = ground examSeat :=
  congrFun exam_settles contactJ

/-- Conjunct 4, every position: at the settling step every position
of the exam string has value `0`, the ground's value. -/
theorem exam_settled_val (i : Fin 4) :
    (iter examSeat 3 examString i).val = 0 := by
  have h := congrFun exam_settles i
  rw [h, ground_val]

/-- **The exam, as one closing conjunction** (scope §6): knot and
ground at the seat; persistence earned; the two failures, each by its
named half; and the settling — the knot, in contact at every step,
sits at ground at the settling step, and its anchor never moved.
Nothing beyond this conjunction is asserted. -/
theorem knot_ground_exam :
    HasKnot examSeat examString ∧ FindsGround examSeat examString ∧
    Persists examSeat examString ∧
    ¬ Persists examSeat ungroundedKnotted ∧
    ¬ Persists examSeat groundedPlain ∧
    iter examSeat 3 examString = (fun _ => ground examSeat) ∧
    iter examSeat 3 examString contactI = ground examSeat ∧
    iter examSeat 3 examString contactJ = ground examSeat :=
  ⟨exam_knot, exam_ground, exam_persists, exam_ungrounded_not_persists,
   exam_plain_not_persists, exam_settles, exam_settled_contactI,
   exam_settled_contactJ⟩

end ThetLogos.KnotGroundExamPin
