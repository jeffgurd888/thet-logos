import Mathlib.Tactic

/-!
# ThetLogos.EBShapeSpec — P3: the E/B shape, as specification only

Working label only — naming is Zero's hand. Fired by Zero's word,
2026-11-28 23:58 EST ("full fire" on the quarter-turn package;
P1 + P2 fired separately at 23:56 EST). Scope of record:
`~/workspace/your_files/adjoint-pair-quarter-turn-scoping-2026-11-28.md`
— the dossier is the contract for this line, including its NO-GOs
and armed kills. Vocabulary seats served: TST-B0 D0.4
(adjoint-pair vertex) and D0.5 (field observables), per
`~/workspace/your_files/tst-b0-ruling-2026-11-28.md`.

TIER: specification / definition grade (T2/T5). NO CLAIM.
Dials 0/4 under every outcome.

## What this brick is — and is not

This brick writes the EXAM Q1′ must pass; it does not sit the
exam. It states, as a structure of REQUIREMENTS, what a derived
pair of field observables must satisfy: two observables on one
seat, related by a quarter-turn (the B-seat required to be the
turn-image of the E-seat), with an explicitly represented
coupling slot that is EMPTY.

Zero's Q1′ safeguard governs verbatim: a coupling that appears
only because the answer was built into the definitions is a
FAILED derivation, even if the Lean theorem compiles. So here:

* `B` is candidate DATA, never defined as the turn of `E`. The
  relation `B = turn E` appears only as the requirement field
  `turn_rel`, which a candidate must prove of two independently
  given observables.
* The coupling slot is a typed field (`coupling : Option κ`)
  with the requirement `coupling_empty : coupling = none`. No
  coupling value is written anywhere in this line. A future
  derivation brick must amend this specification openly; it
  cannot sneak a coupling past it.
* No concrete pair of observables is claimed to satisfy this
  specification. The single existence statement at the end is a
  labeled, manifestly content-free CONSISTENCY check (both seats
  zero, slot empty): it shows the exam is not vacuous and
  derives nothing.

Kills armed on this line (from the dossier): K-TURN-BUILT-IN
(fires on any derivation whose turn relation traces to a
definition rather than to the pair's dynamics), K-TURN-TRIVIAL.

## Route note (build time)

The quarter-turn operator is referenced BY SPECIFICATION: the
turn is an abstract operator carried as data, constrained by the
requirements `turn_sq` and `turn_zero`. This module does NOT
import the sibling lane's `ThetLogos.QuarterTurnPair`
(`pairTurn`), which at build time was written in its own
worktree but not yet integrated into the main tree. Where a
candidate's turn comes from is Q1′'s question, not this
specification's.
-/

namespace ThetLogos

/-- **P3 — the E/B shape specification.** A candidate pair of
field observables on an observable seat `V`, with a coupling-data
type `κ` naming the slot's would-be contents. Every field is
either candidate data or a REQUIREMENT on that data; this
structure constructs nothing and claims no instance. -/
structure EBShapeSpec (V : Type*) [AddCommGroup V] (κ : Type*) where
  /-- The quarter-turn operator on the observable seat, carried
  as candidate data, constrained by the two requirements below.
  At specification grade, where a candidate's turn comes from is
  not this specification's business. -/
  turn : V → V
  /-- REQUIREMENT: the turn squares to negation, `J² = −1`. -/
  turn_sq : ∀ v : V, turn (turn v) = -v
  /-- REQUIREMENT: the turn fixes the zero observable. -/
  turn_zero : turn 0 = 0
  /-- The E-seat observable: candidate data. Nothing in this
  specification constructs it. -/
  E : V
  /-- The B-seat observable: candidate data. It is NOT defined as
  the turn of `E`; the relation between the seats is the
  requirement `turn_rel` below, and only that. -/
  B : V
  /-- REQUIREMENT (the exam's first line): the B-seat is the
  turn-image of the E-seat. A candidate must prove this of two
  independently given observables; installing it by definition
  is K-TURN-BUILT-IN and fails Q1′ by Zero's safeguard. -/
  turn_rel : B = turn E
  /-- The coupling slot, explicitly represented: at most one
  coupling datum of type `κ`. The slot's TYPE is part of the
  specification; its VALUE is governed by `coupling_empty`. -/
  coupling : Option κ
  /-- REQUIREMENT: at specification grade the coupling slot is
  EMPTY. No coupling value, no coupling derivation, and no
  claimed instance appears anywhere in this line. -/
  coupling_empty : coupling = none

namespace EBShapeSpec

variable {V : Type*} [AddCommGroup V] {κ : Type*} (s : EBShapeSpec V κ)

/-- The turn of the B-seat is the negated E-seat: `J B = −E`.
A consequence of the requirements alone (`turn_rel` composed
with `turn_sq`); no candidate is involved. -/
theorem turn_B : s.turn s.B = -s.E := by
  rw [s.turn_rel]
  exact s.turn_sq s.E

/-- Four turns of the E-seat is home: `J⁴ E = E`, from
`turn_sq` alone. -/
theorem turn_four_E :
    s.turn (s.turn (s.turn (s.turn s.E))) = s.E := by
  have h1 : s.turn (s.turn (s.turn (s.turn s.E)))
      = -(s.turn (s.turn s.E)) := s.turn_sq _
  have h2 : s.turn (s.turn s.E) = -s.E := s.turn_sq _
  rw [h1, h2, neg_neg]

/-- Four turns of the B-seat is home: `J⁴ B = B`, from
`turn_sq` alone. -/
theorem turn_four_B :
    s.turn (s.turn (s.turn (s.turn s.B))) = s.B := by
  have h1 : s.turn (s.turn (s.turn (s.turn s.B)))
      = -(s.turn (s.turn s.B)) := s.turn_sq _
  have h2 : s.turn (s.turn s.B) = -s.B := s.turn_sq _
  rw [h1, h2, neg_neg]

/-- The specification's turn loses nothing: any turn meeting
the requirements is bijective on the observable seat. -/
theorem turn_bijective : Function.Bijective s.turn := by
  constructor
  · intro a b h
    have h2 : -a = -b := by
      have h3 := congrArg s.turn h
      rwa [s.turn_sq, s.turn_sq] at h3
    exact neg_inj.mp h2
  · intro v
    exact ⟨s.turn (-v), by
      have h := s.turn_sq (-v)
      rwa [neg_neg] at h⟩

/-- The two seats vanish together: `E = 0 ↔ B = 0`. A
candidate with a nonzero E-seat cannot have a zero B-seat, and
conversely — the turn relation has teeth at the zero seat. -/
theorem E_eq_zero_iff : s.E = 0 ↔ s.B = 0 := by
  constructor
  · intro h
    rw [s.turn_rel, h, s.turn_zero]
  · intro h
    have h2 : s.turn s.B = s.turn 0 := congrArg s.turn h
    rw [s.turn_B, s.turn_zero] at h2
    exact neg_eq_zero.mp h2

end EBShapeSpec

/-- **Specification consistency check — manifestly content-free.**
The zero candidate (both seats zero, the bare pair turn
`(x, y) ↦ (−y, x)` written inline, coupling slot empty) satisfies
the specification, so the exam is not vacuous. This is NOT a
physical instance, NOT a Q1′ pass, and NOT a claim that any
derived pair of observables exists: both observables are zero,
and the turn relation holds trivially at the zero seat. -/
theorem ebShapeSpec_consistent {α : Type*} [AddCommGroup α]
    (κ : Type*) : Nonempty (EBShapeSpec (α × α) κ) :=
  ⟨{ turn := fun p => (-p.2, p.1)
     turn_sq := fun p => by
       obtain ⟨x, y⟩ := p
       rfl
     turn_zero := by ext <;> simp
     E := 0
     B := 0
     turn_rel := by ext <;> simp
     coupling := none
     coupling_empty := rfl }⟩

end ThetLogos
