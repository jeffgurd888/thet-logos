import ThetLogos.KnotGroundSeatPin
import Mathlib.Tactic

/-!
# KnotGroundPersistencePin — KG-2 of the knot-and-ground line: the readout

**Lane grade only — built in an isolated worktree, not integrated, not in
the census. NO CLAIM. Dials 1/4, moved 0.**

**THE STANDING GUARD, NAMED FIRST: K-TST-MATTER IS ARMED, and it guards
exactly this door.** The outward sentence "the grounded knot is matter" —
and every synonym or paraphrase of it — is FORBIDDEN IN ADVANCE in any
commit, report, or post, under every outcome of this line. The seeing's
matter question is NOT answered by this brick, in either direction. What
this brick earns is a finite persistence statement about a finite seat:
a decidable readout at a named finite carrier, nothing more.

**Origin:** Zero's seeing sequence, 2026-12-23 13:34–13:35 EST, verbatim:
"what if the bossinic knot of | triggered connection to the next level
of 9" → "a string with a knot that finds ground would be matter?" —
quoted here as the line's MOTIVATION (T5), NOT as evidence. The word
"bossinic" is Zero's, held verbatim in the scope's motivation only; no
declaration in this module carries it or any expansion of it, and the
motivation's "9" is assigned nothing (K-KNOT-VALUE). Firing: Zero,
2026-12-23 13:36 EST, verbatim: "build it".

**Governing scope:** `~/workspace/proactivity/knot-and-ground-scope-
2026-12-23.md` §2 (the standing guard), §4 (the seat and the readout),
§5 (brick KG-2), §7 (pre-registered kills), §11 (fences).

## The readout

KG-1 admitted the settling step before any readout existed. This brick
defines the readout from the step, the contact datum, and the anchor
alone: a string **persists** (`Persists`) when some contact pair of the
string is in contact at *every* iterate of the pull (`ContactPersists`)
and some position is never moved by any iterate (`HasAnchor`). The
brick's central theorem is the line's one question, answered as an iff:

`Persists S p ↔ HasKnot S p ∧ FindsGround S p`

proved as two separate characterizations — the anchor exists iff the
string finds ground (`anchor_iff`), and a pair is in contact at every
iterate iff it is a contact pair (`contact_persists_iff`) — plus the
two failure corollaries at full strength, each naming the half that
fails. Neither datum can be dropped: knotted without ground has the
contact and no anchor; grounded without knot has the anchor and no
contact.

## Finite grade only

**This readout is finite data only** — a predicate on finite path
functions over `Fin m`, stated through a finite arithmetic step. The
"knot" here is self-contact data (a non-adjacent return), **NOT a knot
invariant, not knot type, not topology**. The pull is not a thermal or
physical map; persistence here is not a physical process; nothing
physical is claimed.

## Kills at this brick

* K-TST-MATTER STAYS ARMED: the forbidden sentence of scope §2 is not
  asserted anywhere in this module, in either direction.
* K-KNOT-COSTUME DOES NOT FIRE: the iff is proved exactly as scoped —
  persistence is earned by the conjunction, and each datum's half is a
  separate characterization with its own failure corollary. The
  readout distinguishes the corners; neither datum is removable.
* K-KNOT-VALUE DOES NOT FIRE: no physical constant or value is
  assigned anywhere; the seat's numbers are finite model data.
* K-KNOT-DEPENDENCY DOES NOT FIRE: this brick imports KG-1 and
  Mathlib only. The rope-life knot locus is a different object (a
  threshold-concentration interval inside the adopted B-20 copying
  definition — no path, no return, no ground) and is imported nowhere.
* K-KNOT-DEGENERATE DOES NOT FIRE: the seat's standing tests stand at
  KG-1 (`pull_eq_self_iff`; the three corner exhibits, pairwise
  distinct in verdict), and this brick's characterizations keep the
  two datums distinct in strength — the anchor characterization is
  not the contact characterization.
* K-KNOT-EXAM-SWAP: no exam lives at this brick; the exam seat and
  exhibits stay KG-1's, fixed there before any exam exists.
* K-TST-STRING STAYS ARMED.
-/

namespace ThetLogos.KnotGroundPersistencePin

open ThetLogos.KnotGroundSeatPin

/-- The contact half of the readout: some contact pair of the string —
positions `i, j` with `i.val + 2 ≤ j.val` — is in contact at *every*
iterate of the settling step. -/
def ContactPersists (S : KnotGroundSeat m) {n : ℕ} (p : Fin (n + 1) → Fin m) :
    Prop :=
  ∃ i j : Fin (n + 1), i.val + 2 ≤ j.val ∧ ∀ k, iter S k p i = iter S k p j

/-- The anchor half of the readout: some position of the string is
never moved by any iterate of the settling step. -/
def HasAnchor (S : KnotGroundSeat m) {n : ℕ} (p : Fin (n + 1) → Fin m) :
    Prop :=
  ∃ a : Fin (n + 1), ∀ k, iter S k p a = p a

/-- The persistence readout: the string carries a contact pair that
stays in contact under every iterate of the settling step, and an
anchor position that the step never moves. Defined from the step, the
contact datum, and the anchor alone — the definition mentions no
verdict it will earn. -/
def Persists (S : KnotGroundSeat m) {n : ℕ} (p : Fin (n + 1) → Fin m) :
    Prop :=
  ContactPersists S p ∧ HasAnchor S p

variable {m n : ℕ} {S : KnotGroundSeat m} {p : Fin (n + 1) → Fin m}
  {a : Fin (n + 1)}

/-- An anchor position sits at the ground site: the first settling
step already moves every other site, by KG-1's `pull_eq_self_iff`. -/
theorem anchor_pos_eq_ground (ha : ∀ k, iter S k p a = p a) :
    p a = ground S := by
  have h1 := ha 1
  rw [iter_apply, Function.iterate_one] at h1
  exact pull_eq_self_iff.mp h1

/-- An anchor exists only at a grounded position. -/
theorem findsGround_of_hasAnchor (h : HasAnchor S p) : FindsGround S p := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, anchor_pos_eq_ground ha⟩

/-- A grounded position is an anchor: the pull fixes the ground site,
so no iterate moves it (KG-1's `anchor_iter`). -/
theorem hasAnchor_of_findsGround (h : FindsGround S p) : HasAnchor S p := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, fun k => anchor_iter ha k⟩

/-- The anchor characterization: a string has an anchor iff it finds
ground. Each direction is one datum doing its work: an anchor must sit
at ground, and a grounded position is never moved. -/
theorem anchor_iff : HasAnchor S p ↔ FindsGround S p :=
  ⟨findsGround_of_hasAnchor, hasAnchor_of_findsGround⟩

/-- A pair in contact at every iterate is in contact at iterate `0` —
the string itself — so it is a contact pair. -/
theorem hasKnot_of_contactPersists (h : ContactPersists S p) :
    HasKnot S p := by
  obtain ⟨i, j, hij, hc⟩ := h
  exact ⟨i, j, hij, hc 0⟩

/-- A contact pair is in contact at every iterate: every iterate
applies one fixed function pointwise, so contact is preserved. -/
theorem contactPersists_of_hasKnot (h : HasKnot S p) :
    ContactPersists S p := by
  obtain ⟨i, j, hij, hEq⟩ := h
  exact ⟨i, j, hij, fun k => by rw [iter_apply, iter_apply, hEq]⟩

/-- The contact characterization: a pair is in contact at every
iterate iff the string is knotted. -/
theorem contact_persists_iff : ContactPersists S p ↔ HasKnot S p :=
  ⟨hasKnot_of_contactPersists, contactPersists_of_hasKnot⟩

/-- A persistent string is knotted — the contact half of the iff. -/
theorem knot_of_persists (h : Persists S p) : HasKnot S p :=
  contact_persists_iff.mp h.1

/-- A persistent string finds ground — the anchor half of the iff. -/
theorem ground_of_persists (h : Persists S p) : FindsGround S p :=
  anchor_iff.mp h.2

/-- A knotted string that finds ground persists: the two
characterizations, assembled. -/
theorem persists_of_knot_ground (hk : HasKnot S p) (hg : FindsGround S p) :
    Persists S p :=
  ⟨contact_persists_iff.mpr hk, anchor_iff.mpr hg⟩

/-- **The line's one question, answered as an iff:** a string persists
iff it is knotted and finds ground. Persistence is earned by the
conjunction of the two data, and by nothing weaker. -/
theorem persists_iff : Persists S p ↔ HasKnot S p ∧ FindsGround S p :=
  ⟨fun h => ⟨knot_of_persists h, ground_of_persists h⟩,
   fun h => persists_of_knot_ground h.1 h.2⟩

/-- The first failure corollary, at full strength: a knotted string
that does not find ground does not persist — the half that fails is
the anchor. -/
theorem not_persists_of_knot_not_ground (hk : HasKnot S p)
    (hg : ¬ FindsGround S p) : ¬ Persists S p :=
  fun h => hg (persists_iff.mp h).2

/-- The second failure corollary, at full strength: a grounded string
that is not knotted does not persist — the half that fails is the
contact. -/
theorem not_persists_of_ground_not_knot (hg : FindsGround S p)
    (hk : ¬ HasKnot S p) : ¬ Persists S p :=
  fun h => hk (persists_iff.mp h).1

/-- Iterate additivity: settling `k + l` steps is settling `k`, then
`l` more. A support law for the readout's stability. -/
theorem iter_add (k : ℕ) : ∀ l : ℕ, iter S (k + l) p = iter S l (iter S k p) := by
  intro l
  induction l with
  | zero => rfl
  | succ l ih =>
      have e1 : iter S (k + (l + 1)) p = step S (iter S (k + l) p) := by
        rw [show k + (l + 1) = (k + l) + 1 from Nat.add_succ k l]
        exact iter_succ _
      rw [e1, ih, iter_succ]

/-- Persistence is itself persistent: a persistent string stays
persistent under every iterate of the settling — its contact pair is
in contact at every further iterate, and its anchor is never moved. -/
theorem persists_iter (h : Persists S p) (k : ℕ) : Persists S (iter S k p) := by
  obtain ⟨⟨i, j, hij, hc⟩, ⟨a, ha⟩⟩ := h
  refine ⟨⟨i, j, hij, ?_⟩, ⟨a, ?_⟩⟩
  · intro l
    rw [← iter_add]
    exact hc (k + l)
  · intro l
    rw [← iter_add, ha (k + l), ha k]

end ThetLogos.KnotGroundPersistencePin
