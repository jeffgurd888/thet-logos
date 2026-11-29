import Mathlib.Tactic
import ThetLogos.GeometryForcesBrick1

/-!
# ThetLogos.GeomEntropyArmsTestBrick — geomForcesEntropy arms 1 and 3, tested (bench program phase 3, brick C)

Working label only — naming is Zero's hand. Test brick for
the Geometry Forces line's carried-forward silence, fired
under Zero's bench program ("do all of them", 2026-11-28),
phase 3. Lane-grade bank only; the census of record is not
moved by this brick. NO CLAIM; T5 charter; dials 0/4.

## What is being tested

`geomForcesEntropy` (`ThetLogos.GeometryForcesPin`) is a
three-arm conjunction. `GeometryForcesBrick1` killed the
statement through **arm 2** alone (`geom_entropy_kill`, on
`geomSeatId`) and stated on its face: "Arms 1 and 3 are
untested; the statement dies on arm 2." This brick tests
the two remaining arms individually, as scoped in
`~/workspace/your_files/geometry-forces-scope-DRAFT-2026-11-27.md`:

- **Arm 1** — every balanced configuration stands:
  `∀ p, cycleBalanced S p → p ∈ geomLocus S`.
- **Arm 3** — same geometry, same balanced entropy:
  `∀ S', geomOf S' = geomOf S → ∀ p p', cycleBalanced S p →
  cycleBalanced S' p' → nedEntropy p = nedEntropy p'`.

## Verdicts (each on its named seat, at proof rank)

**Arm 1: FALSE — K-GEOM-ENTROPY fires on arm 1 as well.**
On `armOneSeat` (Fin 3, charge `![1, 1, 0]`, exchange
swapping 0 and 1), the normalised zero-charge class is the
line `{(t, -t, 1)}`, on which `nedEntropy` is CONSTANT `0`
(the pair `(t, -t)` cancels in the entropy sum, by
`Real.log_neg_eq_log`). Every point of the class is
therefore balanced — including `![1, -1, 1]`, which does
NOT stand (the exchange moves it to `![-1, 1, 1]`). The
entropy maximum does not sit on the locus.

**Arm 3: FALSE — K-GEOM-ENTROPY fires on arm 3 as well.**
`armThreeSeatA` (Fin 2, charge `![1, -1]`) and
`armThreeSeatB` (Fin 2, charge `![1, 0]`) have the SAME
geometry — `geomOf` reads only the exchange (`id` for
both) and the distant component (`∅` for both); the charge
is not geometry, by the pin's own registration. Their
balanced points are the singleton classes `![1/2, 1/2]`
(entropy `log 2`) and `![0, 1]` (entropy `0`). Same
geometry, different balanced entropy: `log 2 ≠ 0`.

With this brick, K-GEOM-ENTROPY has fired on **all three
arms**, each on a named seat — arm 2 at census grade
(T13), arms 1 and 3 here at lane grade. A kill firing is a
successful outcome.
-/

namespace ThetLogos

/-- **The arm-1 test seat.** Fin 3, charge `![1, 1, 0]`,
distant component empty, exchange swapping 0 and 1 and
fixing 2. Its normalised zero-charge class is the line
`{(t, -t, 1) : t ∈ ℝ}`. -/
def armOneSeat : CycleSeat (Fin 3) :=
  { charge := ![1, 1, 0], distant := ∅, exch := ![1, 0, 2] }

/-- **The class's entropy is constant.** Every normalised
zero-charge configuration on `armOneSeat` has
`nedEntropy = 0`: the third weight is forced to `1`, the
first two cancel as `(t, -t)`, and `Real.log_neg_eq_log`
makes the pair's entropy contribution vanish identically. -/
theorem arm_one_entropy_zero (r : Fin 3 → ℝ)
    (hsum : (∑ i, r i) = 1)
    (hz : nedZeroCharge armOneSeat.charge r) :
    nedEntropy r = 0 := by
  have hz' : r 0 + r 1 = 0 := by
    have h := hz
    simp only [nedZeroCharge, nedCharge, armOneSeat, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two] at h
    norm_num at h
    linarith
  have hr1 : r 1 = -r 0 := by linarith
  have hr2 : r 2 = 1 := by
    have h := hsum
    simp only [Fin.sum_univ_three] at h
    linarith
  have e : nedEntropy r
      = -(r 0 * Real.log (r 0) + r 1 * Real.log (r 1)
        + r 2 * Real.log (r 2)) := by
    simp [nedEntropy, gibbsEntropy, Fin.sum_univ_three]
  rw [e, hr1, hr2, Real.log_neg_eq_log]
  simp

/-- **`![1, -1, 1]` is balanced on `armOneSeat`**:
normalised, zero-charge, and maximal — every configuration
in its class has the same entropy `0`
(`arm_one_entropy_zero`). -/
theorem arm_one_balanced : cycleBalanced armOneSeat ![1, -1, 1] := by
  refine ⟨by norm_num [Fin.sum_univ_three],
    by norm_num [nedZeroCharge, nedCharge, armOneSeat, Fin.sum_univ_three],
    ?_⟩
  intro r hs hz
  rw [arm_one_entropy_zero r hs hz,
    arm_one_entropy_zero ![1, -1, 1] (by norm_num [Fin.sum_univ_three])
      (by norm_num [nedZeroCharge, nedCharge, armOneSeat,
        Fin.sum_univ_three])]

/-- **K-GEOM-ENTROPY FIRES ON ARM 1.** The first arm of
`geomForcesEntropy` fails on `armOneSeat`: `![1, -1, 1]`
is balanced (`arm_one_balanced`) but does not stand — the
exchange carries its first weight `1` to the second
position's `-1`. The entropy maximum does not sit on the
geometry's locus. -/
theorem arm_one_kill :
    ¬ (∀ p : Fin 3 → ℝ, cycleBalanced armOneSeat p →
      p ∈ geomLocus armOneSeat) := by
  intro h
  have hm := h _ arm_one_balanced
  simp only [geomLocus, Set.mem_setOf_eq] at hm
  have h0 := congrFun hm 0
  simp only [armOneSeat, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] at h0
  norm_num at h0

/-- **The arm-3 test seat A.** Fin 2, charge `![1, -1]`,
distant component empty, identity exchange. Its normalised
zero-charge class is the singleton `{![1/2, 1/2]}`. -/
def armThreeSeatA : CycleSeat (Fin 2) :=
  { charge := ![1, -1], distant := ∅, exch := id }

/-- **The arm-3 test seat B.** Fin 2, charge `![1, 0]`,
distant component empty, identity exchange. Its normalised
zero-charge class is the singleton `{![0, 1]}`. Only the
charge differs from seat A — and the charge is not
geometry. -/
def armThreeSeatB : CycleSeat (Fin 2) :=
  { charge := ![1, 0], distant := ∅, exch := id }

/-- **Same geometry.** `geomOf` of the two arm-3 seats is
equal: the orbit relation and the locus read the exchange
(`id` for both) and the components read the distant
component (`∅` for both). -/
theorem arm_three_geom_eq : geomOf armThreeSeatB = geomOf armThreeSeatA := by
  have horb : geomOrbitRel armThreeSeatB = geomOrbitRel armThreeSeatA := by
    funext i j
    simp only [geomOrbitRel, armThreeSeatA, armThreeSeatB]
  have hcomp : geomComponents armThreeSeatB = geomComponents armThreeSeatA := by
    simp only [geomComponents, armThreeSeatA, armThreeSeatB]
  have hloc : geomLocus armThreeSeatB = geomLocus armThreeSeatA := by
    funext p
    simp only [geomLocus, armThreeSeatA, armThreeSeatB]
  simp only [geomOf, horb, hcomp, hloc]

/-- **`![1/2, 1/2]` is balanced on seat A** — its class is
a singleton, so maximality is the class's uniqueness. -/
theorem arm_three_balancedA :
    cycleBalanced armThreeSeatA ![1 / 2, 1 / 2] := by
  refine ⟨by norm_num [Fin.sum_univ_two],
    by norm_num [nedZeroCharge, nedCharge, armThreeSeatA, Fin.sum_univ_two],
    ?_⟩
  intro r hs hz
  have hs' : r 0 + r 1 = 1 := by
    simpa [Fin.sum_univ_two] using hs
  have hz' : r 0 - r 1 = 0 := by
    have h := hz
    simp only [nedZeroCharge, nedCharge, armThreeSeatA, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h
    norm_num at h
    linarith
  have hr : r = ![1 / 2, 1 / 2] := by
    funext i
    fin_cases i <;> simp <;> linarith
  rw [hr]

/-- **`![0, 1]` is balanced on seat B** — its class is a
singleton, so maximality is the class's uniqueness. -/
theorem arm_three_balancedB : cycleBalanced armThreeSeatB ![0, 1] := by
  refine ⟨by norm_num [Fin.sum_univ_two],
    by norm_num [nedZeroCharge, nedCharge, armThreeSeatB, Fin.sum_univ_two],
    ?_⟩
  intro r hs hz
  have hs' : r 0 + r 1 = 1 := by
    simpa [Fin.sum_univ_two] using hs
  have hz' : r 0 = 0 := by
    have h := hz
    simp only [nedZeroCharge, nedCharge, armThreeSeatB, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h
    norm_num at h
    linarith
  have hr : r = ![0, 1] := by
    funext i
    fin_cases i <;> simp <;> linarith
  rw [hr]

/-- **K-GEOM-ENTROPY FIRES ON ARM 3.** The third arm of
`geomForcesEntropy` fails on `armThreeSeatA`: seat B has
the same geometry (`arm_three_geom_eq`), yet its balanced
point `![0, 1]` carries entropy `0` while seat A's
balanced point `![1/2, 1/2]` carries `log 2 ≠ 0`. The
geometry does not fix the balanced entropy. -/
theorem arm_three_kill :
    ¬ (∀ S' : CycleSeat (Fin 2), geomOf S' = geomOf armThreeSeatA →
      ∀ p p' : Fin 2 → ℝ, cycleBalanced armThreeSeatA p →
        cycleBalanced S' p' → nedEntropy p = nedEntropy p') := by
  intro h
  have heq := h armThreeSeatB arm_three_geom_eq ![1 / 2, 1 / 2] ![0, 1]
    arm_three_balancedA arm_three_balancedB
  have hent : nedEntropy ![1 / 2, 1 / 2] = Real.log 2 := by
    have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
    have e : nedEntropy ![1 / 2, 1 / 2]
        = -(1 / 2 * Real.log (1 / 2) + 1 / 2 * Real.log (1 / 2)) := by
      simp [nedEntropy, gibbsEntropy, Fin.sum_univ_two]
    rw [e, hlog]
    ring
  have hent0 : nedEntropy ![0, 1] = 0 := by
    simp [nedEntropy, gibbsEntropy, Fin.sum_univ_two]
  rw [hent, hent0] at heq
  exact (ne_of_gt (Real.log_pos (by norm_num))) heq

end ThetLogos
