import Mathlib.Tactic
import ThetLogos.NegativeDensityPin

/-!
# ThetLogos.NegativeDensityFinOne — Brick 2a: the one-microstate seat

Working label only — naming is Zero's hand. Brick 2a of
the Negative Energy Density Pin (the first half of Brick
2, split at the small-brick cap); scope of record:
`~/workspace/your_files/negative-energy-density-pin-scope-DRAFT-2026-11-26.md`.
Brick 0 is `ThetLogos.NegativeDensityPin` (registration);
Brick 1 is `ThetLogos.NegativeDensityExhibit` (the Fin 3
exhibit: on that seat the negative extreme is attained by
nothing — it escapes along the balanced family, and no
configuration has maximal entropy).

TIER: T5 as physics, NO CLAIM — under EVERY outcome of
this line. The finite core is T1-or-kill. Dials 0/4. No
gravity object.

## Why this seat decides the line

Brick 1 showed the mechanism: over Brick 0's registered
seat class (ALL weight functions), entropy is unbounded
above wherever a zero-charge direction lets it grow, so
the pinned characterisation can only survive vacuously —
both sides unattained. The one-microstate seat
(`Ω = Fin 1`, charge `q ≡ 1`) is where the escape closes:
weight and charge are the SAME number there (`charge = p 0`),
so the density `t ↦ t² + t * log t` is trapped between its
quadratic walls and ATTAINS its negative extreme — at a
configuration this brick's successor puts under the
characterisation's test. This brick registers the seat's
basic read-offs:

- charge, entropy, and density of a configuration are
  exact one-term formulas in `p 0`;
- entropy is unbounded above here too (negative weights),
  so NO configuration has maximal entropy on this seat;
- the zero-charge locus is exactly `{0}` — the zero
  configuration, whose entropy is `0`, far below the
  entropy other configurations reach.

K-NED stays armed through this brick; the firing is the
next module's (`ThetLogos.NegativeDensityKill`).
-/

namespace ThetLogos

/-- **Charge on the one-microstate seat.** With
`q ≡ 1` on `Fin 1`, a configuration's static charge is
its single weight: `nedCharge q p = p 0`. Weight and
charge are one number on this seat — the lock that closes
Brick 1's escape route. -/
theorem nedFinOneCharge (p : Fin 1 → ℝ) :
    nedCharge (fun _ => (1 : ℤ)) p = p 0 := by
  simp [nedCharge, Fintype.sum_unique]

/-- **Entropy on the one-microstate seat.** The entropy
of `p` is the single term `-(p 0 * log (p 0))` — the
one-term Gibbs entropy, with Mathlib's `log 0 = 0`
convention at `p 0 = 0`. -/
theorem nedFinOneEntropy (p : Fin 1 → ℝ) :
    nedEntropy p = -(p 0 * Real.log (p 0)) := by
  simp [nedEntropy, gibbsEntropy, Fintype.sum_unique]

/-- **Density on the one-microstate seat.** The density
of `p` at `q ≡ 1` is `(p 0)² + p 0 * log (p 0)`: squared
charge minus entropy, with charge and weight the same
number. This one-variable function is the whole Brick 2
question — its minimum is attained (next module), and
where it sits is the verdict. -/
theorem nedFinOneDensity (p : Fin 1 → ℝ) :
    nedDensity (fun _ => (1 : ℤ)) p = (p 0) ^ 2 + p 0 * Real.log (p 0) := by
  unfold nedDensity
  rw [nedFinOneCharge, nedFinOneEntropy]
  ring

/-- **Entropy is unbounded above on this seat too.** For
every bound `S`, the constant configuration at
`-exp (|S| + 1)` has entropy past `S`: negative weights
grow the one-term entropy `t * log t` without bound, here
exactly as on Brick 1's seat. -/
theorem nedFinOne_entropy_unbounded (S : ℝ) :
    ∃ p : Fin 1 → ℝ, S < nedEntropy p := by
  refine ⟨fun _ => -Real.exp (|S| + 1), ?_⟩
  rw [nedFinOneEntropy]
  have hlog : Real.log (-Real.exp (|S| + 1)) = |S| + 1 := by
    rw [Real.log_neg_eq_log, Real.log_exp]
  rw [hlog]
  have hexp : (1 : ℝ) ≤ Real.exp (|S| + 1) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have hS : S ≤ |S| := le_abs_self S
  nlinarith [hexp, hS, Real.exp_pos (|S| + 1), abs_nonneg S]

/-- **No configuration has maximal entropy on this seat.**
Whatever `p` is offered, another configuration's entropy
runs past it — so the maximal-entropy conjunct of the
pinned characterisation fails for EVERY configuration
here, zero-charge or not. -/
theorem nedFinOne_no_max_entropy (p : Fin 1 → ℝ) :
    ∃ r : Fin 1 → ℝ, nedEntropy p < nedEntropy r :=
  nedFinOne_entropy_unbounded (nedEntropy p)

/-- **The zero-charge locus on this seat is exactly
`{0}`.** A configuration is zero-charge iff it is the
zero configuration — charge being the weight itself,
vanishing charge means vanishing weight, and on `Fin 1`
that is the whole function. The locus the seeing names
(maximal entropy AND zero charge) therefore contains
exactly one candidate here, whose entropy is `0` — and
the previous theorem already shows it is not maximal. -/
theorem nedFinOne_zeroCharge_iff {p : Fin 1 → ℝ} :
    nedZeroCharge (fun _ => (1 : ℤ)) p ↔ p = 0 := by
  unfold nedZeroCharge
  rw [nedFinOneCharge]
  constructor
  · intro h
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    rw [hi, h, Pi.zero_apply]
  · intro h
    rw [h, Pi.zero_apply]

end ThetLogos
