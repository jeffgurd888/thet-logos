import Mathlib.Tactic
import ThetLogos.NegativeDensityPin

/-!
# ThetLogos.NegativeDensityExhibit — the NED exhibit (Brick 1)

Working label only — naming is Zero's hand. Brick 1 of the
Negative Energy Density Pin; scope of record:
`~/workspace/your_files/negative-energy-density-pin-scope-DRAFT-2026-11-26.md`.
Brick 0 (registration) is `ThetLogos.NegativeDensityPin`,
banked at lane grade (commit 5ebeeb2). Fired under Zero's
"run everything" of 2026-11-27.

TIER: T5 as physics, NO CLAIM — under EVERY outcome of this
line, including total success. The finite core is T1-or-kill.
No dial moves; dials 0/4. No gravity object.

## The exhibit, computed end to end

The seat is `Fin 3` with microstate charges `![1, -1, 0]`.
The exhibit family is the **balanced family**
`p_t = ![-t, -t, 0]` (`t > 0`): equal negative weight on the
two oppositely charged microstates, nothing on the neutral
one. Read off exactly (theorems below):

- its charge is `0` at every `t` (the weights cancel);
- its entropy is `2 * (t * log t)`, which grows without
  bound as `t` grows;
- its density is therefore `-(2 * (t * log t))`, which
  falls without bound.

So on this seat the density functional's negative extreme
is **located: nowhere**. It is not attained at any
configuration — it escapes to infinity along the balanced
family — and entropy likewise has no maximal configuration.
The registered seat class of Brick 0 (ALL weight functions
`p : Ω → ℝ`, not only normalised distributions) is exactly
where this happens: negative weights let the entropy grow
past every bound while the charge stays cancelled. What
this means for the pinned statement is Brick 2's charge
(the characterisation, or K-NED); this brick only computes
the exhibit and records the escape.

## Kills

K-NED stays armed, not fired by this brick: on THIS seat
neither side of the pinned characterisation is attained,
so the exhibit alone neither proves nor kills it. Brick 2
decides the line on the seat where the extreme IS attained.
-/

namespace ThetLogos

/-- **The exhibit seat's charge function.** Microstate
charges `![1, -1, 0]` on `Fin 3`: a positive and a negative
microstate and one neutral microstate — the smallest seat
on which a balanced (zero-charge) family with growing
entropy exists. -/
def nedExhibitCharge : Fin 3 → ℤ :=
  ![1, -1, 0]

/-- **The balanced family.** `p_t = ![-t, -t, 0]`: equal
weight `-t` on the two oppositely charged microstates,
zero weight on the neutral one. The weights are negative —
inside Brick 0's registered seat class, which ranges over
ALL weight functions on the seat, not only normalised
distributions; that width is the exhibit's whole point. -/
def nedExhibitFam (t : ℝ) : Fin 3 → ℝ :=
  ![-t, -t, 0]

/-- **The balanced family is zero-charge at every `t`.**
The two weights cancel against the opposite charges
exactly: `(-t) * 1 + (-t) * (-1) + 0 * 0 = 0`. -/
theorem nedExhibitFam_charge (t : ℝ) :
    nedCharge nedExhibitCharge (nedExhibitFam t) = 0 := by
  simp only [nedCharge, nedExhibitCharge, nedExhibitFam, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Int.cast_one, Int.cast_neg,
    Int.cast_zero]
  ring

/-- **The balanced family's entropy, exactly.**
`nedEntropy p_t = 2 * (t * log t)` for `t > 0`: each of the
two live terms contributes `t * log t` (using
`log (-t) = log t`), and the zero-weight term vanishes. -/
theorem nedExhibitFam_entropy {t : ℝ} (ht : 0 < t) :
    nedEntropy (nedExhibitFam t) = 2 * (t * Real.log t) := by
  simp only [nedEntropy, gibbsEntropy, nedExhibitFam, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  rw [Real.log_neg_eq_log]
  ring

/-- **The balanced family's density, exactly.**
`nedDensity q p_t = -(2 * (t * log t))` for `t > 0`: the
charge vanishes (so its square contributes nothing) and
the density is minus the entropy. -/
theorem nedExhibitFam_density {t : ℝ} (ht : 0 < t) :
    nedDensity nedExhibitCharge (nedExhibitFam t)
      = -(2 * (t * Real.log t)) := by
  unfold nedDensity
  rw [nedExhibitFam_charge, nedExhibitFam_entropy ht]
  ring

/-- **Entropy is unbounded above on the exhibit seat.**
For every bound `S` some configuration — a member of the
balanced family — has entropy past `S`. (Take
`t = exp (|S| + 1)`: then `log t = |S| + 1` and
`t * log t ≥ |S| + 1 > S`.) -/
theorem nedExhibit_entropy_unbounded (S : ℝ) :
    ∃ p : Fin 3 → ℝ, S < nedEntropy p := by
  refine ⟨nedExhibitFam (Real.exp (|S| + 1)), ?_⟩
  rw [nedExhibitFam_entropy (Real.exp_pos _)]
  rw [Real.log_exp]
  have hexp : (1 : ℝ) ≤ Real.exp (|S| + 1) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have hS : S ≤ |S| := le_abs_self S
  nlinarith [hexp, hS, Real.exp_pos (|S| + 1), abs_nonneg S]

/-- **The density is unbounded below along the balanced
family, at zero charge throughout.** For every bound `D`
some zero-charge configuration has density below `D` —
the negative extreme is not a value any configuration
sits at; it is a direction the balanced family runs in. -/
theorem nedExhibit_density_unbounded_below (D : ℝ) :
    ∃ p : Fin 3 → ℝ, nedZeroCharge nedExhibitCharge p ∧
      nedDensity nedExhibitCharge p < D := by
  refine ⟨nedExhibitFam (Real.exp (|D| + 1)), ?_, ?_⟩
  · exact nedExhibitFam_charge _
  · rw [nedExhibitFam_density (Real.exp_pos _), Real.log_exp]
    have hexp : (1 : ℝ) ≤ Real.exp (|D| + 1) :=
      Real.one_le_exp_iff.mpr (by positivity)
    have hD : -D ≤ |D| := neg_le_abs D
    nlinarith [hexp, hD, Real.exp_pos (|D| + 1), abs_nonneg D]

/-- **No configuration has maximal entropy on the exhibit
seat.** The maximal-entropy side of the pinned
characterisation is attained by NOTHING here: whatever
configuration is offered, the balanced family runs past
it. -/
theorem nedExhibit_no_max_entropy (p : Fin 3 → ℝ) :
    ∃ r : Fin 3 → ℝ, nedEntropy p < nedEntropy r :=
  nedExhibit_entropy_unbounded (nedEntropy p)

/-- **No configuration attains the negative extreme on
the exhibit seat.** Whatever configuration is offered, a
balanced-family member sits strictly below it in density:
the negative extreme is attained by NOTHING here. -/
theorem nedExhibit_no_negative_extreme (p : Fin 3 → ℝ) :
    ∃ r : Fin 3 → ℝ,
      nedDensity nedExhibitCharge r < nedDensity nedExhibitCharge p := by
  obtain ⟨r, -, hr⟩ :=
    nedExhibit_density_unbounded_below (nedDensity nedExhibitCharge p)
  exact ⟨r, hr⟩

/-- **The exhibit's receipt.** On the exhibit seat, the
right-hand side of the pinned characterisation (maximal
entropy AND zero charge) is satisfied by no configuration
at all: the maximal-entropy conjunct already fails for
every `p`. Recorded so Brick 2 starts from the exact
shape of the escape: on seats where the extreme is
attained, it must be attained off the locus — or the
characterisation survives only vacuously. -/
theorem nedExhibit_rhs_empty (p : Fin 3 → ℝ) :
    ¬ ((∀ r : Fin 3 → ℝ, nedEntropy r ≤ nedEntropy p) ∧
      nedZeroCharge nedExhibitCharge p) := by
  rintro ⟨hmax, -⟩
  obtain ⟨r, hr⟩ := nedExhibit_no_max_entropy p
  exact (not_lt.mpr (hmax r)) hr

end ThetLogos
