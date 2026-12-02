import Mathlib.Tactic
import ThetLogos.TSTGeneratorPin

/-!
# ThetLogos.TSTGeneratorExam — Bridge 2, Brick B2.2: the exam seat worked end to end

**Classification: T5 — foundational research specification.
NO CLAIM.** This module discharges the claims pinned in
`ThetLogos.TSTGeneratorPin` (Brick B2.1): the generator laws
for the general finite seat, and the exam seat computed end to
end. Grade: lane-grade bank only. Dial effect: NONE. Dials 0/4.

## What is proved here

General finite seat:

* `gradingOp_isHermitian` — the assigned generator is
  self-adjoint: a diagonal operator whose diagonal is
  real-valued (the sector signs, cast to ℂ);
* `generator_laws` — `GeneratorLaws S` holds for every finite
  seat: self-adjointness, diagonality with the pinned
  diagonal, and the scale statement. **Bridge 2's derivation
  test is met at this seat**: the assignment is one rule, a
  function of the seat's fields alone, and it provably carries
  no free scale. K-BRIDGE2-ASSIGNED does NOT fire.

Exam seat (`examState`, Fin 2):

* `exam_sectorSign` — the exam seat's sign function IS
  `examLam`, the pinned read-off function;
* `exam_generator` — `ExamGeneratorClaim` holds:
  `gradingOp examState = pauli3`. The general rule, on the
  exam seat, is Q1′'s grading operator itself — the ancestry
  claimed in B2.1, now proved;
* `exam_width` — `spectralWidth examLam = 2`, computed by the
  corpus's own `spectralWidth_eq` (maximal level `1`, minimal
  level `-1`);
* `exam_tick` — `masterTick examLam = π / 2`, read off by the
  corpus's own `masterTick`;
* `exam_readOff` — `ExamReadOff` holds: the two together.

The tick `π / 2` is therefore a **computed value at a derived
seat**: the spectrum was not inserted (contrast the Q2′ exam,
where `lam` was a free field and the same number was the kill's
second enrichment). What this does NOT do: re-ask Q2′. The
re-ask needs Bridge 3's flow as well, and is a separate,
future claim at this richer seat. The B0 kill stands.

## Kills armed on the face

* **K-BRIDGE2-ASSIGNED** — stays armed for any FUTURE seat
  shape: discharged here for the finite B0 seat only.
* **K-Q2-BUILT-IN** — stays armed (Zero's Q1′ safeguard).
* **K-TST-MATTER** — stays armed (charter §6).
-/

namespace ThetLogos.TSTGenerator

open ThetLogos.ThermalStringB0
open ThetLogos.TSTCollapseTime

open scoped Matrix

section GeneralSeat

variable {ι : Type} (S : ChargeSeparatedState ι)
  [Fintype S.carrier] [DecidableEq S.carrier]

/-- The assigned generator is self-adjoint: it is diagonal,
and its diagonal entries are real (casts of the sector signs),
so conjugate-transposition fixes it. -/
theorem gradingOp_isHermitian : (gradingOp S).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  rw [Matrix.conjTranspose_apply]
  by_cases h : i = j
  · subst h
    rw [gradingOp, Matrix.diagonal_apply_eq, Complex.star_def,
      Complex.conj_ofReal]
  · rw [gradingOp, Matrix.diagonal_apply_ne _ h,
      Matrix.diagonal_apply_ne _ (Ne.symm h), star_zero]

/-- **The generator laws, discharged for the general finite
seat.** Self-adjointness (`gradingOp_isHermitian`); diagonality
with the pinned diagonal (the definition of `Matrix.diagonal`
itself); and the scale statement — `sectorSign` takes only the
values `-1`, `0`, `1`, by its own case definition. No free
scale exists in the rule, so W cannot be rescaled. -/
theorem generator_laws : GeneratorLaws S := by
  refine ⟨gradingOp_isHermitian S, ?_, ?_, ?_⟩
  · intro i j hij
    rw [gradingOp, Matrix.diagonal_apply_ne _ hij]
  · intro i
    rw [gradingOp, Matrix.diagonal_apply_eq]
  · intro i
    rw [sectorSign]
    split_ifs with h1 h2
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

end GeneralSeat

section ExamSeat

-- The exam carrier is `Fin 2` definitionally; instances by
-- definitional unfolding only (the B1.2 / B2.1 device).
local instance : Fintype examState.carrier :=
  inferInstanceAs (Fintype (Fin 2))

local instance : DecidableEq examState.carrier :=
  inferInstanceAs (DecidableEq (Fin 2))

/-- The exam seat's sign function is the pinned read-off
function: `examState`'s designated points are `0` and `1`, so
the sign at `0` is `+1` and at `1` is `-1` — exactly
`examLam`. -/
theorem exam_sectorSign (i : Fin 2) :
    sectorSign examState i = examLam i := by
  fin_cases i <;> simp [sectorSign, examLam, examState]

/-- **The ancestry claim, proved.** The general assignment
rule on the exam seat is Q1′'s grading operator:
`gradingOp examState = pauli3 = !![1, 0; 0, -1]`. Entry by
entry: the diagonal is the exam sign function (`1, -1`), the
off-diagonal vanishes. -/
theorem exam_generator : ExamGeneratorClaim := by
  rw [ExamGeneratorClaim]
  ext i j
  by_cases h : i = j
  · subst h
    rw [gradingOp, Matrix.diagonal_apply_eq]
    fin_cases i <;> simp [sectorSign, examState, ThetLogos.TSTVertex.pauli3]
  · rw [gradingOp, Matrix.diagonal_apply, if_neg h]
    fin_cases i <;> fin_cases j <;> simp_all [ThetLogos.TSTVertex.pauli3]
    all_goals exact h rfl

/-- **The exam width, computed.** `spectralWidth examLam = 2`:
the maximal level is `1` (at `0`), the minimal level is `-1`
(at `1`), and `spectralWidth_eq` reads the width off as the
gap `1 - (-1)`. -/
theorem exam_width : ThetLogos.spectralWidth examLam = 2 := by
  have hi : ∀ k : Fin 2, examLam k ≤ examLam 0 := by
    intro k
    fin_cases k <;> simp [examLam]
  have hj : ∀ k : Fin 2, examLam 1 ≤ examLam k := by
    intro k
    fin_cases k <;> simp [examLam]
  have h := ThetLogos.spectralWidth_eq examLam hi hj
  rw [h]
  norm_num [examLam]

/-- **The exam tick, read off.** `masterTick examLam = π / 2`:
the corpus's own `masterTick` at the computed width `2`. The
number is a computed value at a derived seat — no constant
was inserted anywhere in this line. -/
theorem exam_tick : ThetLogos.masterTick examLam = Real.pi / 2 := by
  unfold ThetLogos.masterTick
  rw [exam_width]

/-- **The read-off claim, discharged.** `ExamReadOff` holds:
width `2`, tick `π / 2`, both computed. -/
theorem exam_readOff : ExamReadOff :=
  ⟨exam_width, exam_tick⟩

end ExamSeat

end ThetLogos.TSTGenerator
