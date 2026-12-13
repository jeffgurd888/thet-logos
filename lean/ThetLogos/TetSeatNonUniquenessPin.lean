import ThetLogos.TetPrimitivePin

/-!
# TET-U1 — TetSeat non-uniqueness pin (2026-12-12)

Governing ruling (Zero, 2026-12-12): no theorem may inherit more
certainty than its primitives warrant. Definitions are not proofs,
field names are not relations, chosen conventions are not derived
necessities, conditional theorems retain their conditions, failed
closure attempts remain recorded, and no primitive is proved
circularly from a consequence depending on it.

This is the honest negative bound priced in
`scope-tet-2026-12-12.md` §4 (alternative brick TET-U1): at one
carrier, with one fixed domain, there are two distinct seats.
Inhabitation (`TetGradedPrimitive`) is existential; it does not
determine a seat, a bracket, or a core. Determination in the
strong sense (MT-NEXUS-4, Dial 3 Gate 2) therefore cannot be
read off seat existence alone — an additional selection principle
would have to be stated and earned, not assumed.

K-TET-U-RENAME stands: this is a bound, not determination
progress. Nothing here states anything about Tet itself
(K-TETE-IDENTITY); Tet remains the name of the equality, never
a value (K-TET-VALUE). NO CLAIM, dials 1/4, moved 0.
-/

namespace ThetLogos

/-- The false Bool seat: `false` bracketed with itself, its own
core. The banked witness seat, named for comparison. -/
def tetSeatBoolFalse : TetSeat Bool where
  bracket := ⟨false, false, trivial⟩
  core := ⟨false, rfl⟩
  equation := rfl

/-- The true Bool seat: `true` bracketed with itself, its own
core (`true && true = true` by computation). Same carrier, same
domain instance as `tetSeatBoolFalse` — the choice between them
is supplied by the constructor, not forced by the seat data. -/
def tetSeatBoolTrue : TetSeat Bool where
  bracket := ⟨true, true, trivial⟩
  core := ⟨true, rfl⟩
  equation := rfl

/-- **The two seats are distinct**, separated by their cores:
`false ≠ true`. Non-uniqueness is a theorem, not a gap in the
search for a uniqueness proof. -/
theorem tetSeatBoolFalse_ne_true : tetSeatBoolFalse ≠ tetSeatBoolTrue := by
  intro h
  have hc : tetSeatBoolFalse.core.core_state
      = tetSeatBoolTrue.core.core_state := by rw [h]
  exact Bool.noConfusion hc

/-- **The seat type at Bool is not a subsingleton.** Any future
determination claim must add a selection principle beyond
inhabitation; the carrier and domain alone do not determine
the seat. -/
theorem tetSeat_bool_not_subsingleton : ¬ Subsingleton (TetSeat Bool) :=
  fun _h => tetSeatBoolFalse_ne_true (Subsingleton.elim _ _)

/-- **No unique seat at Bool.** `Unique` would supply a canonical
seat every seat equals; the two exhibited seats refute it. -/
theorem tetSeat_bool_not_unique : ¬ Nonempty (Unique (TetSeat Bool)) := by
  rintro ⟨h⟩
  exact tetSeatBoolFalse_ne_true
    ((h.uniq tetSeatBoolFalse).trans (h.uniq tetSeatBoolTrue).symm)

/-- The exact positive locus, so the bound is not overstated:
once the bracket's two elements are fixed, the equation field
forces the core state — `meet left right` is the core. The
non-uniqueness lives entirely in the bracket choice; it is not
slack in the equation. -/
theorem TetSeat.core_state_eq_of_bracket_eq {Ω : Type u} [ThetDomain Ω]
    (s t : TetSeat Ω)
    (hl : s.bracket.left = t.bracket.left)
    (hr : s.bracket.right = t.bracket.right) :
    s.core.core_state = t.core.core_state := by
  rw [← s.equation, ← t.equation, hl, hr]

/-- **TET-U1 card.** At Bool: two distinct seats with distinct
cores, no subsingleton, no unique seat — while the bracket, once
chosen, determines the core. Failed closure recorded: seat
existence does not close to seat determination. This bounds
Gate-2 hopes honestly; it is not a step toward determination
(K-TET-U-RENAME), discharges neither MT-NEXUS-4 nor Dial 3
Gate 2, and moves no dial. -/
theorem tetU1_card :
    tetSeatBoolFalse ≠ tetSeatBoolTrue ∧
    tetSeatBoolFalse.core.core_state
      ≠ tetSeatBoolTrue.core.core_state ∧
    ¬ Subsingleton (TetSeat Bool) ∧
    ¬ Nonempty (Unique (TetSeat Bool)) :=
  ⟨tetSeatBoolFalse_ne_true, Bool.false_ne_true,
    tetSeat_bool_not_subsingleton, tetSeat_bool_not_unique⟩

end ThetLogos
