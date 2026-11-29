import Mathlib.Tactic
import ThetLogos.EBShapeSpec

/-!
# ThetLogos.InversionSplitSpec — P4: the inversion split, as specification

Working label only — naming is Zero's hand. Fired by Zero's word,
2026-11-28 23:58 EST ("full fire" on the quarter-turn package;
P1 + P2 fired separately at 23:56 EST, P3 banked ahead of this
brick in the same lane). Scope of record:
`~/workspace/your_files/adjoint-pair-quarter-turn-scoping-2026-11-28.md`
— the dossier is the contract for this line, including its
NO-GOs and armed kills. Vocabulary seats served: TST-B0 D0.4
(adjoint-pair vertex) and D0.5 (field observables), per
`~/workspace/your_files/tst-b0-ruling-2026-11-28.md`.

TIER: specification / definition grade (T2/T5). NO CLAIM.
Dials 0/4 under every outcome.

## What this brick is — and is not

P3 (`ThetLogos.EBShapeSpec`) wrote the turn half of the Q1′ exam.
This brick writes the inversion half: an inversion operator `P`
with `P² = 1`, under which the two faces of a candidate pair
carry OPPOSITE parity — the E-face flips sign (polar), the
B-face does not (axial) — stated as REQUIREMENTS on any derived
pair, together with the compatibility requirement tying the
inversion to P3's quarter-turn: the two operators anticommute.

Like P3, this brick sits no exam. Zero's Q1′ safeguard governs
verbatim: a coupling that appears only because the answer was
built into the definitions is a FAILED derivation, even if the
Lean theorem compiles. So here:

* The faces `E` and `B` are candidate DATA. Their parities are
  requirement fields (`E_odd`, `B_even`), never constructions.
* The compatibility `compat` is a requirement a candidate pair
  must PROVE of its own operators, not an identity installed by
  defining one operator from the other.
* No concrete pair is claimed to satisfy the combined
  specification. The single existence statement at the end is a
  labeled, manifestly content-free CONSISTENCY check (both
  seats zero): the combined exam is not vacuous, and nothing
  is derived.

Kills armed on this line (from the dossier): K-TURN-BUILT-IN,
K-TURN-TRIVIAL.
-/

namespace ThetLogos

/-- **P4 — the inversion split specification.** An inversion
operator on an observable seat `V` and two candidate faces,
with the requirements that inversion is an involution fixing
zero, that the E-face is odd (flips), and that the B-face is
even (does not flip). Every field is candidate data or a
REQUIREMENT on that data; nothing is constructed or claimed. -/
structure InversionSplitSpec (V : Type*) [AddCommGroup V] where
  /-- The inversion operator, carried as candidate data,
  constrained by the requirements below. -/
  inv : V → V
  /-- REQUIREMENT: inversion is an involution, `P² = 1`. -/
  inv_sq : ∀ v : V, inv (inv v) = v
  /-- REQUIREMENT: inversion fixes the zero observable. -/
  inv_zero : inv 0 = 0
  /-- The E-face: candidate data. -/
  E : V
  /-- The B-face: candidate data. -/
  B : V
  /-- REQUIREMENT: the E-face is odd under inversion — it
  flips sign. This is the polar seat of the split. -/
  E_odd : inv E = -E
  /-- REQUIREMENT: the B-face is even under inversion — it
  does not flip. This is the axial seat of the split. -/
  B_even : inv B = B

namespace InversionSplitSpec

variable {V : Type*} [AddCommGroup V] (s : InversionSplitSpec V)

/-- The specification's inversion loses nothing: any inversion
meeting the requirements is bijective on the observable seat. -/
theorem inv_bijective : Function.Bijective s.inv :=
  ⟨fun a b h => by
     have h2 := congrArg s.inv h
     rwa [s.inv_sq, s.inv_sq] at h2,
   fun v => ⟨s.inv v, s.inv_sq v⟩⟩

/-- The split actually distinguishes the faces: one and the
same observable cannot occupy both seats unless it is
self-negative. If `E = B` as observables, the shared face
satisfies `E = −E`. -/
theorem faces_coincide_selfneg (h : s.E = s.B) : s.E = -s.E := by
  have h1 : s.inv s.E = -s.E := s.E_odd
  have h2 : s.inv s.E = s.E := by
    rw [h]
    exact s.B_even
  rw [h2] at h1
  exact h1

end InversionSplitSpec

/-- **P3 + P4 combined — the full Q1′ target shape.** One
candidate pair of field observables on one seat, carrying BOTH
the quarter-turn shape (P3) and the inversion split (P4) about
the SAME two seats, plus the compatibility requirement that
inversion and the quarter-turn anticommute. Requirements only:
this structure claims no instance and installs no coupling —
the P3 coupling slot inside `shape` remains governed by its
own `coupling_empty` requirement. -/
structure EBInversionSpec (V : Type*) [AddCommGroup V] (κ : Type*) where
  /-- The P3 quarter-turn shape specification. -/
  shape : EBShapeSpec V κ
  /-- The P4 inversion split specification. -/
  split : InversionSplitSpec V
  /-- REQUIREMENT: both specifications speak about the same
  E-seat. -/
  same_E : split.E = shape.E
  /-- REQUIREMENT: both specifications speak about the same
  B-seat. -/
  same_B : split.B = shape.B
  /-- REQUIREMENT (compatibility): inversion and the
  quarter-turn anticommute on the observable seat,
  `P (J v) = − J (P v)` for every observable `v`. A candidate
  must prove this of its own operators; it is not installed by
  defining either operator from the other. -/
  compat : ∀ v : V, split.inv (shape.turn v) = -shape.turn (split.inv v)

namespace EBInversionSpec

variable {V : Type*} [AddCommGroup V] {κ : Type*} (s : EBInversionSpec V κ)

/-- Inversion of the turned E-seat is the B-seat itself:
`P (J E) = B`. A consequence of the requirements alone
(P3's `turn_rel`, the shared B-seat, and P4's `B_even`). -/
theorem inv_turn_E : s.split.inv (s.shape.turn s.shape.E) = s.shape.B := by
  rw [← s.shape.turn_rel, ← s.same_B]
  exact s.split.B_even

/-- The turn of the inverted E-seat is the negated B-seat:
`J (P E) = −B`. This is the anticommutation requirement read
at the E-seat, via `inv_turn_E`. -/
theorem turn_inv_E :
    s.shape.turn (s.split.inv s.shape.E) = -s.shape.B := by
  have h := s.compat s.shape.E
  rw [s.inv_turn_E] at h
  rw [h]
  simp

end EBInversionSpec

/-- **Specification consistency check — manifestly content-free.**
The zero candidate (both seats zero; the bare pair turn
`(x, y) ↦ (−y, x)` and the first-coordinate flip
`(x, y) ↦ (−x, y)` written inline; coupling slot empty)
satisfies the combined P3 + P4 specification, so the combined
exam is not vacuous. This is NOT a physical instance, NOT a
Q1′ pass, and NOT a claim that any derived pair of observables
exists: both observables are zero, and every requirement holds
trivially at the zero seat. -/
theorem ebInversionSpec_consistent {α : Type*} [AddCommGroup α]
    (κ : Type*) : Nonempty (EBInversionSpec (α × α) κ) :=
  ⟨{ shape :=
      { turn := fun p => (-p.2, p.1)
        turn_sq := fun p => by
          obtain ⟨x, y⟩ := p
          rfl
        turn_zero := by ext <;> simp
        E := 0
        B := 0
        turn_rel := by ext <;> simp
        coupling := none
        coupling_empty := rfl }
     split :=
      { inv := fun p => (-p.1, p.2)
        inv_sq := fun p => by
          obtain ⟨x, y⟩ := p
          ext <;> simp
        inv_zero := by ext <;> simp
        E := 0
        B := 0
        E_odd := by ext <;> simp
        B_even := by ext <;> simp }
     same_E := rfl
     same_B := rfl
     compat := fun p => by
       obtain ⟨x, y⟩ := p
       ext <;> simp }⟩

end ThetLogos
