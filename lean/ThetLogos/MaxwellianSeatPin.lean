/-
# MaxwellianSeatPin — M-1 of the Maxwellian Seat line: THE SEAT

LANE GRADE. Built in an isolated worktree (`~/workspace/thet-logos-m1`,
branch `m1-maxwellian-seat`, base master HEAD
`66ed2490139ee51a54a965ee46034a97ac25a65b`, ledger 486). NOT integrated,
NOT in the census. NO CLAIM; dials 1/4 moved 0.

## Origin

Zero's seeing 2026-12-23 10:00 EST, verbatim: "these are the primitives
to gravity" — quoted here as the line's MOTIVATION (T5), NOT as
evidence, and no statement in this module asserts it as content.
Zero's firing 2026-12-23 10:03 EST: "yes build the maxwellian seat
saddle and face".

Governing scope: `~/workspace/proactivity/maxwellian-seat-scope-2026-12-23.md`
§2 (the seat), §3 (brick M-1), §6 (kills), §7 (chairs M-C1(a):
independent host, Mathlib only; M-C2(a): phasors over ℂ, quarter-turn =
multiplication by `I`), §10 (fences). Lane brief:
`~/workspace/proactivity/maxwellian-seat-line-2026-12-23/M1-lane-brief.md`.

## What this brick proves

A finite seat carrying three gains — in-phase `r`, leading-quadrature
`c`, lagging-quadrature `l`, each strictly positive as a seat field —
and three responses to a complex drive `z`: in phase (`respR`),
quarter-turned forward (`respC`), quarter-turned backward (`respL`).
The quarter-turn `qt z = I * z` has order exactly 4. At every nonzero
drive the three response-to-drive ratios are exactly `r` (a positive
real), `c * I` (purely imaginary, positive part), and `-(l * I)`
(purely imaginary, negative part); the three ratios are pairwise
distinct; the three responses are nonzero; and the two quadrature
responses compose, in either order, to an in-phase scaling by the
product `c * l` — the resonance SHADOW, labeled as a shadow: no
oscillation is claimed.

## The face

This seat is a FINITE ANALOGUE ONLY — phasor algebra over ℂ at one
seat; it is not Maxwell's equations, not a field theory, and not a
statement about gravity; continuum Maxwell has no seat in this corpus
(Dec 10 atlas record).

## Kill lines

* K-MAXWELL-COSTUME does not fire: no statement in this module
  presents the seat as field theory, Maxwell's equations, or gravity;
  the seeing above is quoted as motivation only.
* K-MAXWELL-CONTINUUM-SMUGGLE does not fire: every proof is ℂ algebra
  from the seat's data; no field, manifold, differential equation,
  limit, or time variable appears.
* K-MAXWELL-TRIVIAL does not fire: positivity is a seat field, and
  the ratios are pairwise distinct at every nonzero drive —
  `ratioR_ne_ratioC`, `ratioR_ne_ratioL`, `ratioC_ne_ratioL` are the
  standing test.
* K-MAXWELL-DEPENDENCY does not fire: Mathlib only; nothing from the
  TST core is imported.
* K-TST-STRING / K-TST-MATTER stay ARMED. NO CLAIM, dials 1/4 moved 0.
  Finite analogue only.
-/

import Mathlib.Tactic

namespace ThetLogos.MaxwellianSeatPin

/-- The finite Maxwellian seat: three gains, each strictly positive as
a seat field — `r` the in-phase gain (dissipation), `c` the
leading-quadrature gain (separation/storage), `l` the
lagging-quadrature gain (winding/inertia). -/
structure MaxwellianSeat where
  r : ℝ
  c : ℝ
  l : ℝ
  r_pos : 0 < r
  c_pos : 0 < c
  l_pos : 0 < l

/-- The quarter-turn: multiplication by `I`. -/
def qt (z : ℂ) : ℂ := Complex.I * z

/-- The in-phase response: the drive scaled by the positive real `r`. -/
def respR (S : MaxwellianSeat) (z : ℂ) : ℂ := (S.r : ℂ) * z

/-- The leading response: the drive quarter-turned forward, scaled by
the positive real `c`. -/
def respC (S : MaxwellianSeat) (z : ℂ) : ℂ := (S.c : ℂ) * qt z

/-- The lagging response: the drive quarter-turned backward, scaled by
the positive real `l`. -/
def respL (S : MaxwellianSeat) (z : ℂ) : ℂ := (S.l : ℂ) * (- qt z)

/-- One quarter-turn of `1` is `I`. -/
theorem qt_one : qt 1 = Complex.I := by
  simp [qt]

/-- Two quarter-turns are negation. -/
theorem qt_sq (z : ℂ) : qt (qt z) = -z := by
  simp [qt, ← mul_assoc]

/-- Four quarter-turns are home. -/
theorem qt_four (z : ℂ) : qt (qt (qt (qt z))) = z := by
  rw [qt_sq, qt_sq, neg_neg]

/-- The turn is not the identity: the order does not collapse below 4
(first half). -/
theorem qt_one_ne_one : qt 1 ≠ 1 := by
  rw [qt_one]
  intro h
  have h2 := congrArg Complex.im h
  simp at h2

/-- Nor is the turn's square the identity (second half; with `qt_four`,
the order is exactly 4). -/
theorem qt_sq_one_ne_one : qt (qt 1) ≠ 1 := by
  rw [qt_sq]
  norm_num

/-- The in-phase ratio law: at a nonzero drive, `respR S z / z = r`. -/
theorem respR_ratio (S : MaxwellianSeat) {z : ℂ} (hz : z ≠ 0) :
    respR S z / z = (S.r : ℂ) := by
  rw [respR]
  exact mul_div_cancel_right₀ _ hz

/-- The leading ratio law: at a nonzero drive, `respC S z / z = c * I`. -/
theorem respC_ratio (S : MaxwellianSeat) {z : ℂ} (hz : z ≠ 0) :
    respC S z / z = (S.c : ℂ) * Complex.I := by
  have h : respC S z = ((S.c : ℂ) * Complex.I) * z := by
    simp [respC, qt, mul_assoc]
  rw [h]
  exact mul_div_cancel_right₀ _ hz

/-- The lagging ratio law: at a nonzero drive, `respL S z / z = -(l * I)`. -/
theorem respL_ratio (S : MaxwellianSeat) {z : ℂ} (hz : z ≠ 0) :
    respL S z / z = -((S.l : ℂ) * Complex.I) := by
  have h : respL S z = (-((S.l : ℂ) * Complex.I)) * z := by
    simp [respL, qt, mul_assoc]
  rw [h]
  exact mul_div_cancel_right₀ _ hz

/-- The R-ratio is in phase, stated exactly: it is a positive real. -/
theorem ratioR_phase (S : MaxwellianSeat) {z : ℂ} (hz : z ≠ 0) :
    (respR S z / z).im = 0 ∧ 0 < (respR S z / z).re := by
  rw [respR_ratio S hz]
  constructor
  · simp
  · simpa using S.r_pos

/-- The C-ratio leads by exactly one quarter-turn: purely imaginary
with positive imaginary part. -/
theorem ratioC_phase (S : MaxwellianSeat) {z : ℂ} (hz : z ≠ 0) :
    (respC S z / z).re = 0 ∧ 0 < (respC S z / z).im := by
  rw [respC_ratio S hz]
  constructor
  · simp [Complex.mul_re]
  · simpa [Complex.mul_re, Complex.mul_im] using S.c_pos

/-- The L-ratio lags by exactly one quarter-turn: purely imaginary
with negative imaginary part. -/
theorem ratioL_phase (S : MaxwellianSeat) {z : ℂ} (hz : z ≠ 0) :
    (respL S z / z).re = 0 ∧ (respL S z / z).im < 0 := by
  rw [respL_ratio S hz]
  constructor
  · simp [Complex.mul_re]
  · have h : (-((S.l : ℂ) * Complex.I)).im = -S.l := by
      simp [Complex.mul_im]
    rw [h]
    exact neg_lt_zero.mpr S.l_pos

/-- The R-ratio and the C-ratio are distinct at every nonzero drive. -/
theorem ratioR_ne_ratioC (S : MaxwellianSeat) {z : ℂ} (hz : z ≠ 0) :
    respR S z / z ≠ respC S z / z := by
  intro h
  have hR := (ratioR_phase S hz).2
  have hC := (ratioC_phase S hz).1
  rw [h] at hR
  rw [hC] at hR
  exact lt_irrefl 0 hR

/-- The R-ratio and the L-ratio are distinct at every nonzero drive. -/
theorem ratioR_ne_ratioL (S : MaxwellianSeat) {z : ℂ} (hz : z ≠ 0) :
    respR S z / z ≠ respL S z / z := by
  intro h
  have hR := (ratioR_phase S hz).2
  have hL := (ratioL_phase S hz).1
  rw [h] at hR
  rw [hL] at hR
  exact lt_irrefl 0 hR

/-- The C-ratio and the L-ratio are distinct at every nonzero drive. -/
theorem ratioC_ne_ratioL (S : MaxwellianSeat) {z : ℂ} (hz : z ≠ 0) :
    respC S z / z ≠ respL S z / z := by
  intro h
  have hC := (ratioC_phase S hz).2
  have hL := (ratioL_phase S hz).2
  rw [h] at hC
  linarith

/-- The in-phase response does not vanish at a nonzero drive. -/
theorem respR_ne_zero (S : MaxwellianSeat) {z : ℂ} (hz : z ≠ 0) :
    respR S z ≠ 0 := by
  rw [respR]
  exact mul_ne_zero (by exact_mod_cast ne_of_gt S.r_pos) hz

/-- The leading response does not vanish at a nonzero drive. -/
theorem respC_ne_zero (S : MaxwellianSeat) {z : ℂ} (hz : z ≠ 0) :
    respC S z ≠ 0 := by
  rw [respC, qt]
  exact mul_ne_zero (by exact_mod_cast ne_of_gt S.c_pos)
    (mul_ne_zero Complex.I_ne_zero hz)

/-- The lagging response does not vanish at a nonzero drive. -/
theorem respL_ne_zero (S : MaxwellianSeat) {z : ℂ} (hz : z ≠ 0) :
    respL S z ≠ 0 := by
  rw [respL, qt]
  exact mul_ne_zero (by exact_mod_cast ne_of_gt S.l_pos)
    (neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero hz))

/-- The composition law, leading after lagging: an in-phase scaling by
the product `c * l`. This is the resonance SHADOW, labeled as a
shadow — no oscillation is claimed. -/
theorem respC_respL (S : MaxwellianSeat) (z : ℂ) :
    respC S (respL S z) = ((S.c * S.l : ℝ) : ℂ) * z := by
  have h : qt (respL S z) = (S.l : ℂ) * z := by
    calc qt (respL S z) = (S.l : ℂ) * (-(Complex.I * (Complex.I * z))) := by
          simp [respL, qt]; ring
    _ = (S.l : ℂ) * z := by
          rw [← mul_assoc, Complex.I_mul_I]; simp
  rw [respC, h]
  push_cast
  ring

/-- The composition law, lagging after leading: the same in-phase
scaling by the product `c * l`. The resonance SHADOW, labeled as a
shadow — no oscillation is claimed. -/
theorem respL_respC (S : MaxwellianSeat) (z : ℂ) :
    respL S (respC S z) = ((S.c * S.l : ℝ) : ℂ) * z := by
  have h : qt (respC S z) = -((S.c : ℂ) * z) := by
    calc qt (respC S z) = (S.c : ℂ) * (Complex.I * (Complex.I * z)) := by
          simp [respC, qt]; ring
    _ = (S.c : ℂ) * (-z) := by
          congr 1
          rw [← mul_assoc, Complex.I_mul_I]; simp
    _ = -((S.c : ℂ) * z) := by ring
  rw [respL, h]
  simp only [neg_neg]
  push_cast
  ring

end ThetLogos.MaxwellianSeatPin
