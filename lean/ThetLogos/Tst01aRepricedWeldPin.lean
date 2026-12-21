import Mathlib.Tactic
import ThetLogos.TstChargeSeparatedStringPin
import ThetLogos.TstDerivedChargeStatePin
import ThetLogos.TSTGeneratorPin
import ThetLogos.TSTGeneratorExam
import ThetLogos.TSTVertexSeat

/-!
# ThetLogos.Tst01aRepricedWeldPin — BRICK Q1: TST-01A re-priced, the grading weld at the derived string

**LANE GRADE ONLY. NO CLAIM. Dials 1/4, moved 0 under every outcome.**

## What this brick claims (Zero's chair-2 ruling, 2026-12-20: pair-restricted re-price ADOPTED)

For `S(ρ) = stateOfChargeSeparation ρ hpos hneg` from Brick 0.5 (Q0), and
`sectorSign` / `gradingOp` from Bridge 2 (`ThetLogos.TSTGenerator`):

(a) the diagonal of `gradingOp S(ρ)` agrees with `chargeSign ρ` **at the
    designated pair only**: `+1` at `pointA`, `-1` at `pointB`, stated in the
    agreement form `sectorSign S(ρ) i = ((chargeSign ρ i : ℤ) : ℝ)` at
    `i = pointA` and `i = pointB` (and the `ℂ` diagonal form);
(b) the grading **vanishes off the pair**: `sectorSign S(ρ) i = 0` for every
    `i` distinct from both designated points;
(c) on the two-point exam reduction (`Fin 2`, `ρₑ 0 = 1`, `ρₑ 1 = -1`), the
    welded grading **is `pauli3`** (`ThetLogos.TSTVertex.pauli3`) and
    **squares to the identity**;
(d) every eigenvalue lies in `{-1, 0, +1}`, as a proved conjunct
    (the disjunction form, matching `GeneratorLaws`' scale statement),
    together with the diagonal-entry membership form.

## The form that must NEVER be stated as a claim

The literal whole-carrier form — "the diagonal of `gradingOp S(ρ)` equals
`chargeSign ρ` entry-by-entry on the whole carrier" — is **FALSE**.
Counterexample: any seat with two distinct positive vertices. `sectorSign`
is the designated-pair indicator (`+1` at `pointA` only), while
`chargeSign ρ` is `+1` on the whole positive region; at the second positive
vertex the diagonal is `0` and `chargeSign ρ` is `1`. This form appears
here only as this named-false warning; it is never stated as a theorem,
hypothesis, or claim of this brick.

## Exam-seat notes (from the Q1 audit, `Q1-audit.md` §7)

- **P1:** `Sₑ` has type `ChargeSeparatedState ℤ`; the hand-built
  `examState` has type `ChargeSeparatedState (Fin 2)`. No equality between
  them is statable, and `TSTGeneratorExam.exam_generator` (a theorem about
  `examState`) is **not** cited for `Sₑ` anywhere in this file. The exam
  conjuncts are proved directly about `gradingOp Sₑ`, and the point
  identifications `Sₑ.pointA = 0`, `Sₑ.pointB = 1` are proved by witness
  uniqueness (`Classical.choose_spec` + `Fin 2` exhaustion) — they are
  NOT `rfl` (the points are `Classical.choose` terms).
- **P2:** applying `sectorSign` / `gradingOp` needs the local-instance
  device of `TSTGeneratorExam` (`inferInstanceAs` instances for
  `Fintype S.carrier` / `DecidableEq S.carrier`), since the derived
  state's carrier is the seat (resp. `Fin 2` at the exam seat) only
  definitionally. Both sections below install that device.

## Must NOT decide (scope §3 Q1)

dynamics; temperature / β; gravity; physical meaning; final naming
(`Tst01aRepricedWeldPin` and every `weld_*` name below are working labels);
banking grade (lane-grade intent only).

## Pre-registered kills, on the face

- **K-TST-STRING** — stays armed; this weld does not discharge it.
- **K-TST0-COSTUME** — TESTED, DOES NOT FIRE: the pair agreement is proved
  through Q0's proved sector facts (`stateOfChargeSeparation_sector_pointA`
  / `_pointB`, via `stateOfChargeSeparation_sectorOf`), not by citing the
  definition of `gradingOp`; the exam grading is computed for the DERIVED
  state `Sₑ` from its own proved point identifications, never by
  substituting the hand-built `examState`.
- **K-BRIDGE2-ASSIGNED / K-Q2-BUILT-IN** — TESTED, DO NOT FIRE: no scale,
  parameter, or per-state choice is inserted anywhere in this file; the
  only numbers are `-1`, `0`, `1`, forced by the grading and by `ρₑ`'s
  stated exam values.
- **K-TST-VERTEX** — no coupling is stated anywhere in this file; `pauli3`
  appears only as the exam reduction's computed grading.
- **K-TST-MATTER** — untouched; no mass/matter content anywhere in this file.

Stands on: Q0 `stateOfChargeSeparation` and its proved seat facts; Brick 0
declaration 5 (`chargeSign ρ`); `TSTGeneratorPin` / `TSTGeneratorExam`;
`TSTVertexSeat.pauli3` as `ThetLogos.TSTVertex.pauli3`.
-/

namespace ThetLogos

open ThetLogos.TSTGenerator

section PairWeld

variable {V : Type} [Fintype V] [DecidableEq V] (ρ : V → ℝ)
  (hpos : ∃ i, 0 < ρ i) (hneg : ∃ j, ρ j < 0)

-- P2 device, general seat: the derived state's carrier is `V`
-- definitionally; supply its instances by definitional unfolding.
local instance : Fintype (stateOfChargeSeparation ρ hpos hneg).carrier :=
  inferInstanceAs (Fintype V)

local instance : DecidableEq (stateOfChargeSeparation ρ hpos hneg).carrier :=
  inferInstanceAs (DecidableEq V)

/-- (a) at `pointA` — the grading agrees with `chargeSign ρ` at the
positive designated point, in the scoped cast form. The agreement is
the weld's content: `sectorSign` at `pointA` is `1` by its first
branch, and `chargeSign ρ` at `pointA` is `1` by Q0's proved fact
`stateOfChargeSeparation_sector_pointA` (through
`stateOfChargeSeparation_sectorOf`). -/
theorem weld_sectorSign_pointA :
    sectorSign (stateOfChargeSeparation ρ hpos hneg)
        (stateOfChargeSeparation ρ hpos hneg).pointA
      = ((chargeSign ρ (stateOfChargeSeparation ρ hpos hneg).pointA : ℤ) : ℝ) := by
  have hA : chargeSign ρ (stateOfChargeSeparation ρ hpos hneg).pointA = 1 := by
    have h1 := stateOfChargeSeparation_sector_pointA ρ hpos hneg
    have h2 := stateOfChargeSeparation_sectorOf ρ hpos hneg
    rw [h2] at h1
    exact h1
  have hS : sectorSign (stateOfChargeSeparation ρ hpos hneg)
      (stateOfChargeSeparation ρ hpos hneg).pointA = 1 := by
    rw [sectorSign, if_pos rfl]
  rw [hS, hA]
  norm_num

/-- (a) at `pointB` — the grading agrees with `chargeSign ρ` at the
negative designated point, in the scoped cast form. The first branch
of `sectorSign` is excluded because the designated points are
distinct (their sectors `1` and `-1` differ, by
`sectors_distinct`); `chargeSign ρ` at `pointB` is `-1` by Q0's
proved fact `stateOfChargeSeparation_sector_pointB`. -/
theorem weld_sectorSign_pointB :
    sectorSign (stateOfChargeSeparation ρ hpos hneg)
        (stateOfChargeSeparation ρ hpos hneg).pointB
      = ((chargeSign ρ (stateOfChargeSeparation ρ hpos hneg).pointB : ℤ) : ℝ) := by
  have hB : chargeSign ρ (stateOfChargeSeparation ρ hpos hneg).pointB = -1 := by
    have h1 := stateOfChargeSeparation_sector_pointB ρ hpos hneg
    have h2 := stateOfChargeSeparation_sectorOf ρ hpos hneg
    rw [h2] at h1
    exact h1
  have hAB : (stateOfChargeSeparation ρ hpos hneg).pointA
      ≠ (stateOfChargeSeparation ρ hpos hneg).pointB := by
    intro h
    apply (stateOfChargeSeparation ρ hpos hneg).sectors_distinct
    rw [h]
  have hS : sectorSign (stateOfChargeSeparation ρ hpos hneg)
      (stateOfChargeSeparation ρ hpos hneg).pointB = -1 := by
    rw [sectorSign, if_neg (Ne.symm hAB), if_pos rfl]
  rw [hS, hB]
  norm_num

/-- (a) diagonal form at `pointA` — the `gradingOp` diagonal entry is the
cast of `chargeSign ρ` there. -/
theorem weld_gradingOp_diag_pointA :
    gradingOp (stateOfChargeSeparation ρ hpos hneg)
        (stateOfChargeSeparation ρ hpos hneg).pointA
        (stateOfChargeSeparation ρ hpos hneg).pointA
      = ((chargeSign ρ (stateOfChargeSeparation ρ hpos hneg).pointA : ℤ) : ℂ) := by
  have hA : chargeSign ρ (stateOfChargeSeparation ρ hpos hneg).pointA = 1 := by
    have h1 := stateOfChargeSeparation_sector_pointA ρ hpos hneg
    have h2 := stateOfChargeSeparation_sectorOf ρ hpos hneg
    rw [h2] at h1
    exact h1
  have hS : sectorSign (stateOfChargeSeparation ρ hpos hneg)
      (stateOfChargeSeparation ρ hpos hneg).pointA = 1 := by
    rw [sectorSign, if_pos rfl]
  rw [gradingOp, Matrix.diagonal_apply_eq, hS, hA]
  norm_num

/-- (a) diagonal form at `pointB`. -/
theorem weld_gradingOp_diag_pointB :
    gradingOp (stateOfChargeSeparation ρ hpos hneg)
        (stateOfChargeSeparation ρ hpos hneg).pointB
        (stateOfChargeSeparation ρ hpos hneg).pointB
      = ((chargeSign ρ (stateOfChargeSeparation ρ hpos hneg).pointB : ℤ) : ℂ) := by
  have hB : chargeSign ρ (stateOfChargeSeparation ρ hpos hneg).pointB = -1 := by
    have h1 := stateOfChargeSeparation_sector_pointB ρ hpos hneg
    have h2 := stateOfChargeSeparation_sectorOf ρ hpos hneg
    rw [h2] at h1
    exact h1
  have hAB : (stateOfChargeSeparation ρ hpos hneg).pointA
      ≠ (stateOfChargeSeparation ρ hpos hneg).pointB := by
    intro h
    apply (stateOfChargeSeparation ρ hpos hneg).sectors_distinct
    rw [h]
  have hS : sectorSign (stateOfChargeSeparation ρ hpos hneg)
      (stateOfChargeSeparation ρ hpos hneg).pointB = -1 := by
    rw [sectorSign, if_neg (Ne.symm hAB), if_pos rfl]
  rw [gradingOp, Matrix.diagonal_apply_eq, hS, hB]
  norm_num

/-- (b) off-pair vanishing, `sectorSign` form: every point distinct from
both designated points carries grading `0`. -/
theorem weld_sectorSign_off_pair (i : (stateOfChargeSeparation ρ hpos hneg).carrier) :
    i ≠ (stateOfChargeSeparation ρ hpos hneg).pointA →
    i ≠ (stateOfChargeSeparation ρ hpos hneg).pointB →
    sectorSign (stateOfChargeSeparation ρ hpos hneg) i = 0 := by
  intro hA hB
  rw [sectorSign, if_neg hA, if_neg hB]

/-- (b) off-pair vanishing, `gradingOp` diagonal form. -/
theorem weld_gradingOp_diag_off_pair (i : (stateOfChargeSeparation ρ hpos hneg).carrier) :
    i ≠ (stateOfChargeSeparation ρ hpos hneg).pointA →
    i ≠ (stateOfChargeSeparation ρ hpos hneg).pointB →
    gradingOp (stateOfChargeSeparation ρ hpos hneg) i i = 0 := by
  intro hA hB
  rw [gradingOp, Matrix.diagonal_apply_eq,
    weld_sectorSign_off_pair ρ hpos hneg i hA hB]
  norm_num

/-- (d) spectrum conjunct: every value of the welded grading is `1`,
`-1`, or `0` — stated as a disjunction, as scoped. -/
theorem weld_sectorSign_spectrum (i : (stateOfChargeSeparation ρ hpos hneg).carrier) :
    sectorSign (stateOfChargeSeparation ρ hpos hneg) i = 1 ∨
    sectorSign (stateOfChargeSeparation ρ hpos hneg) i = -1 ∨
    sectorSign (stateOfChargeSeparation ρ hpos hneg) i = 0 := by
  rw [sectorSign]
  split_ifs with h1 h2
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- (d) spectrum conjunct, diagonal-entry form: every diagonal entry
of the welded grading lies in `{(-1 : ℂ), 0, 1}`. -/
theorem weld_gradingOp_diag_mem (i : (stateOfChargeSeparation ρ hpos hneg).carrier) :
    gradingOp (stateOfChargeSeparation ρ hpos hneg) i i
      ∈ ({(-1 : ℂ), 0, 1} : Set ℂ) := by
  rw [gradingOp, Matrix.diagonal_apply_eq]
  rcases weld_sectorSign_spectrum ρ hpos hneg i with h | h | h <;> rw [h] <;> simp

/-- (e) the assembling verdict for Q1: pair agreement in both forms,
off-pair vanishing, and the spectrum conjunct, for the derived state
`S(ρ)`. Nothing more is claimed. -/
theorem weld_verdict :
    (sectorSign (stateOfChargeSeparation ρ hpos hneg)
        (stateOfChargeSeparation ρ hpos hneg).pointA
      = ((chargeSign ρ (stateOfChargeSeparation ρ hpos hneg).pointA : ℤ) : ℝ)) ∧
    (sectorSign (stateOfChargeSeparation ρ hpos hneg)
        (stateOfChargeSeparation ρ hpos hneg).pointB
      = ((chargeSign ρ (stateOfChargeSeparation ρ hpos hneg).pointB : ℤ) : ℝ)) ∧
    (∀ i : (stateOfChargeSeparation ρ hpos hneg).carrier, i ≠ (stateOfChargeSeparation ρ hpos hneg).pointA →
      i ≠ (stateOfChargeSeparation ρ hpos hneg).pointB →
      sectorSign (stateOfChargeSeparation ρ hpos hneg) i = 0) ∧
    (∀ i : (stateOfChargeSeparation ρ hpos hneg).carrier, sectorSign (stateOfChargeSeparation ρ hpos hneg) i = 1 ∨
      sectorSign (stateOfChargeSeparation ρ hpos hneg) i = -1 ∨
      sectorSign (stateOfChargeSeparation ρ hpos hneg) i = 0) :=
  ⟨weld_sectorSign_pointA ρ hpos hneg,
    weld_sectorSign_pointB ρ hpos hneg,
    fun i hA hB => weld_sectorSign_off_pair ρ hpos hneg i hA hB,
    fun i => weld_sectorSign_spectrum ρ hpos hneg i⟩

end PairWeld

section ExamWeld

variable (ρₑ : Fin 2 → ℝ)
  (hposₑ : ∃ i, 0 < ρₑ i) (hnegₑ : ∃ j, ρₑ j < 0)

-- P2 device, exam seat: the derived exam state's carrier is `Fin 2`
-- definitionally; supply its instances by definitional unfolding
-- (the `TSTGeneratorExam` precedent).
local instance : Fintype (stateOfChargeSeparation ρₑ hposₑ hnegₑ).carrier :=
  inferInstanceAs (Fintype (Fin 2))

local instance : DecidableEq (stateOfChargeSeparation ρₑ hposₑ hnegₑ).carrier :=
  inferInstanceAs (DecidableEq (Fin 2))

local instance : OfNat (stateOfChargeSeparation ρₑ hposₑ hnegₑ).carrier 0 :=
  inferInstanceAs (OfNat (Fin 2) 0)

local instance : OfNat (stateOfChargeSeparation ρₑ hposₑ hnegₑ).carrier 1 :=
  inferInstanceAs (OfNat (Fin 2) 1)

/-- (c) exam point identification, positive side: the derived exam
state's designated positive point is `0`. Proved by witness uniqueness
on `Fin 2` — the chosen positive witness carries `0 < ρₑ ·`, and the
only other point of `Fin 2` is `1`, where `ρₑ 1 = -1`. NOT `rfl`
(audit P1). -/
theorem weld_exam_pointA :
    ρₑ 0 = 1 → ρₑ 1 = -1 →
    (stateOfChargeSeparation ρₑ hposₑ hnegₑ).pointA = 0 := by
  intro h0 h1
  have hpos' : 0 < ρₑ (stateOfChargeSeparation ρₑ hposₑ hnegₑ).pointA :=
    Classical.choose_spec hposₑ
  have hor : ∀ i : Fin 2, i = 0 ∨ i = 1 := by
    intro i
    fin_cases i <;> simp
  rcases hor (stateOfChargeSeparation ρₑ hposₑ hnegₑ).pointA with h | h
  · exact h
  · exfalso
    rw [h, h1] at hpos'
    norm_num at hpos'

/-- (c) exam point identification, negative side: the designated
negative point is `1`, by witness uniqueness on `Fin 2` — the chosen
negative witness carries `ρₑ · < 0`, and the only other point is `0`,
where `ρₑ 0 = 1`. -/
theorem weld_exam_pointB :
    ρₑ 0 = 1 → ρₑ 1 = -1 →
    (stateOfChargeSeparation ρₑ hposₑ hnegₑ).pointB = 1 := by
  intro h0 h1
  have hneg' : ρₑ (stateOfChargeSeparation ρₑ hposₑ hnegₑ).pointB < 0 :=
    Classical.choose_spec hnegₑ
  have hor : ∀ i : Fin 2, i = 0 ∨ i = 1 := by
    intro i
    fin_cases i <;> simp
  rcases hor (stateOfChargeSeparation ρₑ hposₑ hnegₑ).pointB with h | h
  · exfalso
    rw [h, h0] at hneg'
    norm_num at hneg'
  · exact h

/-- (c) the welded grading at the exam seat IS `pauli3` — proved
directly about the derived state `Sₑ` from its proved point
identifications, never via an equality with the hand-built
`examState` (unstatable: audit P1) and never by citing
`exam_generator`. -/
theorem weld_exam_gradingOp_pauli3 :
    ρₑ 0 = 1 → ρₑ 1 = -1 →
    gradingOp (stateOfChargeSeparation ρₑ hposₑ hnegₑ)
      = ThetLogos.TSTVertex.pauli3 := by
  intro h0 h1
  have hA := weld_exam_pointA ρₑ hposₑ hnegₑ h0 h1
  have hB := weld_exam_pointB ρₑ hposₑ hnegₑ h0 h1
  have horC : ∀ i : (stateOfChargeSeparation ρₑ hposₑ hnegₑ).carrier,
      i = 0 ∨ i = 1 := by
    intro i
    have h2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by
      intro k
      fin_cases k <;> simp
    exact h2 i
  have hBA : (stateOfChargeSeparation ρₑ hposₑ hnegₑ).pointB
      ≠ (stateOfChargeSeparation ρₑ hposₑ hnegₑ).pointA := by
    intro h
    apply (stateOfChargeSeparation ρₑ hposₑ hnegₑ).sectors_distinct
    exact (congrArg (stateOfChargeSeparation ρₑ hposₑ hnegₑ).sectorOf h).symm
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [gradingOp, Matrix.diagonal_apply_eq]
    rcases horC i with hi | hi
    · have hSi : sectorSign (stateOfChargeSeparation ρₑ hposₑ hnegₑ) i = 1 := by
        rw [sectorSign, if_pos (hi.trans hA.symm)]
      rw [hSi, hi]
      show (1 : ℂ) = ThetLogos.TSTVertex.pauli3 (0 : Fin 2) (0 : Fin 2)
      simp [ThetLogos.TSTVertex.pauli3]
    · have hSi : sectorSign (stateOfChargeSeparation ρₑ hposₑ hnegₑ) i = -1 := by
        have hiB : i = (stateOfChargeSeparation ρₑ hposₑ hnegₑ).pointB :=
          hi.trans hB.symm
        rw [sectorSign, if_neg (fun h => hBA (hiB.symm.trans h)), if_pos hiB]
      rw [hSi, hi, Complex.ofReal_neg, Complex.ofReal_one]
      show (-1 : ℂ) = ThetLogos.TSTVertex.pauli3 (1 : Fin 2) (1 : Fin 2)
      simp [ThetLogos.TSTVertex.pauli3]
  · rw [gradingOp, Matrix.diagonal_apply, if_neg hij]
    rcases horC i with hi | hi <;> rcases horC j with hj | hj
    · exact absurd (hi.trans hj.symm) hij
    · rw [hi, hj]
      show (0 : ℂ) = ThetLogos.TSTVertex.pauli3 (0 : Fin 2) (1 : Fin 2)
      simp [ThetLogos.TSTVertex.pauli3]
    · rw [hi, hj]
      show (0 : ℂ) = ThetLogos.TSTVertex.pauli3 (1 : Fin 2) (0 : Fin 2)
      simp [ThetLogos.TSTVertex.pauli3]
    · exact absurd (hi.trans hj.symm) hij

/-- (c) the welded grading at the exam seat squares to the identity,
via its computed form `pauli3`. -/
theorem weld_exam_gradingOp_sq :
    ρₑ 0 = 1 → ρₑ 1 = -1 →
    gradingOp (stateOfChargeSeparation ρₑ hposₑ hnegₑ) *
        gradingOp (stateOfChargeSeparation ρₑ hposₑ hnegₑ) = 1 := by
  intro h0 h1
  have hA := weld_exam_pointA ρₑ hposₑ hnegₑ h0 h1
  have hB := weld_exam_pointB ρₑ hposₑ hnegₑ h0 h1
  have horC : ∀ i : (stateOfChargeSeparation ρₑ hposₑ hnegₑ).carrier,
      i = 0 ∨ i = 1 := by
    intro i
    have h2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by
      intro k
      fin_cases k <;> simp
    exact h2 i
  have hBA : (stateOfChargeSeparation ρₑ hposₑ hnegₑ).pointB
      ≠ (stateOfChargeSeparation ρₑ hposₑ hnegₑ).pointA := by
    intro h
    apply (stateOfChargeSeparation ρₑ hposₑ hnegₑ).sectors_distinct
    exact (congrArg (stateOfChargeSeparation ρₑ hposₑ hnegₑ).sectorOf h).symm
  have hsq : ∀ i : (stateOfChargeSeparation ρₑ hposₑ hnegₑ).carrier,
      (sectorSign (stateOfChargeSeparation ρₑ hposₑ hnegₑ) i : ℂ) *
        (sectorSign (stateOfChargeSeparation ρₑ hposₑ hnegₑ) i : ℂ) = 1 := by
    intro i
    rcases horC i with hi | hi
    · have hSi : sectorSign (stateOfChargeSeparation ρₑ hposₑ hnegₑ) i = 1 := by
        rw [sectorSign, if_pos (hi.trans hA.symm)]
      rw [hSi]
      norm_num
    · have hiB : i = (stateOfChargeSeparation ρₑ hposₑ hnegₑ).pointB :=
        hi.trans hB.symm
      have hSi : sectorSign (stateOfChargeSeparation ρₑ hposₑ hnegₑ) i = -1 := by
        rw [sectorSign, if_neg (fun h => hBA (hiB.symm.trans h)), if_pos hiB]
      rw [hSi]
      norm_num
  rw [gradingOp, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact hsq i

end ExamWeld

end ThetLogos
