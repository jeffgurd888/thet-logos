import Mathlib.Tactic
import ThetLogos.QuarterTurnPair

/-!
# ThetLogos.TurnedAdjointPair — P2: the turned adjoint pair

Working label only — naming is Zero's hand. Fired by Zero's word,
2026-11-28 23:56 EST ("Fire P1 + P2 first (the turn itself)").
Scope of record:
`~/workspace/your_files/adjoint-pair-quarter-turn-scoping-2026-11-28.md`
— the dossier is the contract for this line, including its NO-GOs
and armed kills. Brick P1 (`ThetLogos.QuarterTurnPair`, banked
separately) supplies the quarter-turn `pairTurn`.

TIER: specification / definition grade (T2/T5 bookkeeping).
No physics is claimed, no field observable is defined, no
coupling is installed. Zero's Q1′ safeguard governs: nothing in
this brick defines one field observable as the turn of another —
the E/B specification is P3/P4, NOT in this firing. NO CLAIM.
Dials 0/4 under every outcome.

Kills armed on this line (from the dossier): K-TURN-BUILT-IN,
K-TURN-TRIVIAL — if the four-cycle below proves to be pure ℤ/4
bookkeeping with no seat where dynamics could enter, that is
reported at full rank, not dressed up.

## The move

The second move of Zero's seeing (2026-11-28 23:54 EST): the
INVERSION already inside adjunction — the adjoint reverses,
`(AB)* = B*A*`. On the pair seat the adjoint is componentwise
(the product star): `pairStarFlip (a, b) = (a*, b*)`. The TURNED
PAIR composes the two moves in the dossier's order — apply the
quarter-turn, then the adjoint-flip: `turnedPair = pairStarFlip ∘
pairTurn`. The composition still generates a four-cycle, and
its square is the same inversion as the bare turn's:
`turnedPair² = −id`, `turnedPair⁴ = id`.
-/

namespace ThetLogos

/-- **The adjoint-flip on the pair seat.** Componentwise star —
the pair seat's own adjoint (Mathlib's product star on
`α × α`). The flip each face undergoes under adjunction,
carried on both faces of the pair. -/
def pairStarFlip {α : Type*} [Star α] (p : α × α) : α × α :=
  (star p.1, star p.2)

theorem pairStarFlip_fst {α : Type*} [Star α] (p : α × α) :
    (pairStarFlip p).1 = star p.1 :=
  rfl

theorem pairStarFlip_snd {α : Type*} [Star α] (p : α × α) :
    (pairStarFlip p).2 = star p.2 :=
  rfl

/-- **The flip is an involution.** Adjunction applied twice
returns the pair: `pairStarFlip (pairStarFlip p) = p`. (Stated with
`[InvolutiveStar α]` alone: a separate `[Star α]` parameter
would create an instance diamond — two competing `Star α`
paths — and the `star_star` rewrite would no longer match.) -/
theorem pairStarFlip_involutive {α : Type*} [InvolutiveStar α]
    (p : α × α) : pairStarFlip (pairStarFlip p) = p := by
  obtain ⟨x, y⟩ := p
  simp [pairStarFlip, star_star]

/-- **The turned pair.** Apply the quarter-turn, then the
adjoint-flip (the dossier's order):
`turnedPair p = pairStarFlip (pairTurn p)`. An interaction-shaped
composition of the pair's two registered moves — turn and
adjoint — with no field content assigned. -/
def turnedPair {α : Type*} [AddCommGroup α] [Star α] (p : α × α) :
    α × α :=
  pairStarFlip (pairTurn p)

/-- The turned pair, computed: the second face returns starred
in the first seat; the first face returns starred and negated
in the second. -/
theorem turnedPair_apply {α : Type*} [AddCommGroup α]
    [StarAddMonoid α] (p : α × α) :
    turnedPair p = (-star p.2, star p.1) := by
  obtain ⟨x, y⟩ := p
  simp [turnedPair, pairStarFlip, pairTurn, star_neg]

/-- **The turned pair's square is inversion.** Turn-and-flip
applied twice negates the pair: `turnedPair (turnedPair p) =
−p` — the same inversion the bare quarter-turn squares to.
(`[StarAddMonoid α]` alone carries the star: in this Mathlib
pin `StarAddMonoid` extends `InvolutiveStar`, so `star_neg`
and `star_star` both speak about the one `Star` path; listing
`[InvolutiveStar α]` separately would fork it.) -/
theorem turnedPair_sq {α : Type*} [AddCommGroup α]
    [StarAddMonoid α] (p : α × α) :
    turnedPair (turnedPair p) = -p := by
  obtain ⟨x, y⟩ := p
  simp [turnedPair, pairStarFlip, pairTurn, star_neg, star_star]

/-- **The turned pair's four-cycle closes.** Turn-and-flip
applied four times is the identity on the pair seat. -/
theorem turnedPair_four {α : Type*} [AddCommGroup α]
    [StarAddMonoid α] (p : α × α) :
    turnedPair (turnedPair (turnedPair (turnedPair p))) = p := by
  have h := turnedPair_sq (turnedPair (turnedPair p))
  rw [h, turnedPair_sq, neg_neg]

end ThetLogos
