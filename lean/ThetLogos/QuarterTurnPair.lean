import Mathlib.Tactic

/-!
# ThetLogos.QuarterTurnPair — P1: the quarter-turn on the pair seat

Working label only — naming is Zero's hand. Fired by Zero's word,
2026-11-28 23:56 EST ("Fire P1 + P2 first (the turn itself)").
Scope of record:
`~/workspace/your_files/adjoint-pair-quarter-turn-scoping-2026-11-28.md`
— the dossier is the contract for this line, including its NO-GOs
and armed kills.

TIER: specification / definition grade (T2/T5 bookkeeping).
This brick is PURE BOOKKEEPING, honestly labeled as such on its
face: the quarter-turn of a bare pair, its square and its fourth
power. No physics is claimed, no field observable is defined, no
coupling is installed. Zero's Q1′ safeguard governs the whole
line: a coupling that appears only because the answer was built
into the definitions is a FAILED derivation, even if the Lean
theorem compiles — nothing in this brick defines one field
observable as the turn of another (that is P3/P4 territory, NOT
in this firing). NO CLAIM. Dials 0/4 under every outcome.

Kills armed on this line (from the dossier): K-TURN-BUILT-IN,
K-TURN-TRIVIAL.

## The seat

The pair seat is the corpus's own: configurations are adjoint
pairs `p = (a, b)` over a base `α`, as registered in
`ThetLogos.PairPrimitivePin` (where the generation face is the
face-exchange `pairGen`). This brick adds the second move of
Zero's seeing (2026-11-28 23:54 EST): the QUARTER-TURN
`J (x, y) = (−y, x)` — the partner stands orthogonal. The turn
obeys `J² = −1` (twice is inversion) and `J⁴ = id` (four turns
is home): the pair, spun, generates a four-cycle.
-/

namespace ThetLogos

/-- **The quarter-turn.** One quarter-turn of the adjoint pair:
`J (x, y) = (−y, x)`. The partner face stands orthogonal to the
first; the first face returns, negated, in the second seat.
Defined on the pair seat over any additive commutative group —
no further structure is imposed. -/
def pairTurn {α : Type*} [AddCommGroup α] (p : α × α) : α × α :=
  (-p.2, p.1)

theorem pairTurn_fst {α : Type*} [AddCommGroup α] (p : α × α) :
    (pairTurn p).1 = -p.2 :=
  rfl

theorem pairTurn_snd {α : Type*} [AddCommGroup α] (p : α × α) :
    (pairTurn p).2 = p.1 :=
  rfl

/-- **Twice is inversion.** Two quarter-turns negate the pair:
`J (J p) = −p`. This is the `J² = −1` of the seeing, stated on
the pair seat. -/
theorem pairTurn_sq {α : Type*} [AddCommGroup α] (p : α × α) :
    pairTurn (pairTurn p) = -p := by
  obtain ⟨x, y⟩ := p
  rfl

/-- **Four turns is home.** The quarter-turn generates a
four-cycle on the pair seat: `J⁴ = id`. Proved from the square:
two applications of `pairTurn_sq` leave `−(−p)`, closed by
`neg_neg` — the four-fold turn is NOT definitional, since the
third turn produces `−(−y)` in the first seat. -/
theorem pairTurn_four {α : Type*} [AddCommGroup α] (p : α × α) :
    pairTurn (pairTurn (pairTurn (pairTurn p))) = p := by
  have h := pairTurn_sq (pairTurn (pairTurn p))
  rw [h, pairTurn_sq, neg_neg]

end ThetLogos
