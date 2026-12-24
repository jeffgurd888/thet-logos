/-
# MaxwellianResponseFacePin — M-3 of the Maxwellian Seat line: THE FACE

LANE GRADE. Built in an isolated worktree (`~/workspace/thet-logos-m3`,
branch `m3-maxwellian-response-face`, base master HEAD
`41455d289932d38ab96fe6cf15d33eae873abccb`, ledger 497). NOT integrated,
NOT in the census. NO CLAIM; dials 1/4 moved 0.

## Origin

Zero's seeing 2026-12-23 10:00 EST, verbatim: "these are the primitives
to gravity" — quoted here as the line's MOTIVATION (T5), NOT as
evidence, and no statement in this module asserts it as content.
Zero's firing 2026-12-23 10:03 EST: "yes build the maxwellian seat
saddle and face".

Governing scope: `~/workspace/proactivity/maxwellian-seat-scope-2026-12-23.md`
§3 (brick M-3), §5 (the exam — the four conjuncts), §6 (kills),
§7 (chairs M-C3(a): exam seat gains `(2, 3, 1)`, drive `1`; M-C5(a):
this line's exam waits for nothing external; M-C6(a): Gibbs machinery
not imported), §10 (fences). Lane brief:
`~/workspace/proactivity/maxwellian-seat-line-2026-12-23/M3-lane-brief.md`.

## What this brick proves

The three primitives of M-1 presenting together at one drive: the
combined response `combinedResp S z = respR S z + respC S z + respL S z`.
The presentation theorem: at every drive, `combinedResp S z` is
exactly M-2's face datum times the drive (`faceRatio S * z`) — the
face the three primitives present together is the saddle brick's face,
no more and no less. The balance characterization: the combined face
is purely in-phase iff the quadrature gains balance (`c = l`), and at
balance the combined response is exactly the in-phase primitive's
response; the lead and lag regions of the combined face are
characterized; the combined face is determined by the ambient alone
and is invariant under M-2's shift. The exam (§5): the closing
conjunction `response_face_exam` at the exam seat (gains `2, 3, 1`,
drive `1`), its four conjuncts computed from the seat's own data.

## The face

The combined response is a phasor sum, not a Gibbs expectation — no
thermal weight, no β, and no energy enters this brick.

Every exam exhibit is derived from the exam seat's own data by the
seat's own operations (the shift, the balancing) — no hand-written
configuration (the EXAM-SWAP discipline).

M-2's saddle — whose face this brick presents — is a COUSIN of D-2's
object in the duality-closing scope, not D-2's object in a new host;
this brick cites M-2's theorems only and does not fire the D-line.

This seat is a FINITE ANALOGUE ONLY — phasor algebra over ℂ at one
seat; it is not Maxwell's equations, not a field theory, and not a
statement about gravity; continuum Maxwell has no seat in this corpus
(Dec 10 atlas record).

## Kill lines

* K-MAXWELL-EXAM-SWAP does not fire: the exam seat is chair M-C3(a)'s,
  fixed before M-1 landed; every exhibit is derived (`shiftSeat
  examSeat`, `balancedExamSeat`) or computed from the seat's own data.
* K-MAXWELL-TRIVIAL does not fire: its standing test is re-run at the
  exam seat — `exam_ratioR`, `exam_ratioC`, `exam_ratioL`,
  `exam_ratios_distinct`.
* K-SADDLE-WELLPOSED-SMUGGLE does not fire: `exam_witness` states the
  witness and the shared face together, with the moved complement's
  numbers computed (`quadBalance` 4 vs 6).
* K-MAXWELL-COSTUME does not fire: no statement in this module
  presents the seat as field theory, Maxwell's equations, or gravity;
  the seeing above is quoted as motivation only.
* K-MAXWELL-CONTINUUM-SMUGGLE does not fire: every proof is ℂ algebra
  or computation from the seat's data; no field, manifold,
  differential equation, limit, or time variable appears.
* K-MAXWELL-DEPENDENCY does not fire: M-1 + M-2 + Mathlib only; the
  combined response is a phasor sum — no Gibbs machinery is imported.
* K-TST-STRING / K-TST-MATTER stay ARMED. NO CLAIM, dials 1/4 moved 0.
  Finite analogue only.
-/

import Mathlib.Tactic
import ThetLogos.MaxwellianSeatPin
import ThetLogos.MaxwellianSaddleFacePin

namespace ThetLogos.MaxwellianResponseFacePin

open ThetLogos.MaxwellianSeatPin
open ThetLogos.MaxwellianSaddleFacePin

/-- The combined response: the three primitives presenting together
at one drive — a phasor sum. -/
def combinedResp (S : MaxwellianSeat) (z : ℂ) : ℂ :=
  respR S z + respC S z + respL S z

/-- The exam seat (chair M-C3(a)): gains `r = 2, c = 3, l = 1`. -/
def examSeat : MaxwellianSeat :=
  ⟨2, 3, 1, by norm_num, by norm_num, by norm_num⟩

/-- The balanced seat, DERIVED from the exam seat's own data: its `r`
and `l` carried over, its leading gain set to its lagging gain. -/
def balancedExamSeat : MaxwellianSeat :=
  ⟨examSeat.r, examSeat.l, examSeat.l, examSeat.r_pos, examSeat.l_pos,
    examSeat.l_pos⟩

/-- THE PRESENTATION THEOREM: at every drive, the combined response is
exactly M-2's face datum times the drive — the face the three
primitives present together is the saddle brick's face, no more and
no less. -/
theorem combinedResp_eq (S : MaxwellianSeat) (z : ℂ) :
    combinedResp S z = faceRatio S * z := by
  simp only [combinedResp, respR, respC, respL, qt, faceRatio, quadDiff]
  push_cast
  ring

/-- The presentation theorem as a ratio: at a nonzero drive, the
combined response ratio is exactly the face datum. -/
theorem combinedResp_ratio (S : MaxwellianSeat) {z : ℂ} (hz : z ≠ 0) :
    combinedResp S z / z = faceRatio S := by
  rw [combinedResp_eq]
  exact mul_div_cancel_right₀ _ hz

/-- The combined face's imaginary part is the quadrature difference. -/
theorem combinedResp_im (S : MaxwellianSeat) {z : ℂ} (hz : z ≠ 0) :
    (combinedResp S z / z).im = quadDiff S := by
  rw [combinedResp_ratio S hz, faceRatio_im]

/-- THE BALANCE CHARACTERIZATION: the combined face is purely
in-phase iff the quadrature gains balance. -/
theorem balance_iff (S : MaxwellianSeat) {z : ℂ} (hz : z ≠ 0) :
    (combinedResp S z / z).im = 0 ↔ S.c = S.l := by
  rw [combinedResp_im S hz]
  exact quadDiff_eq_zero_iff S

/-- At balance, the combined response is exactly the in-phase
primitive's response. -/
theorem balanced_combined (S : MaxwellianSeat) (h : S.c = S.l) (z : ℂ) :
    combinedResp S z = (S.r : ℂ) * z := by
  have hd : quadDiff S = 0 := (quadDiff_eq_zero_iff S).mpr h
  rw [combinedResp_eq]
  simp [faceRatio, hd]

/-- The lead region of the combined face: its imaginary part is
positive iff the leading gain exceeds the lagging gain. -/
theorem lead_iff (S : MaxwellianSeat) {z : ℂ} (hz : z ≠ 0) :
    0 < (combinedResp S z / z).im ↔ S.l < S.c := by
  rw [combinedResp_im S hz]
  exact quadDiff_pos_iff S

/-- The lag region of the combined face: its imaginary part is
negative iff the lagging gain exceeds the leading gain. -/
theorem lag_iff (S : MaxwellianSeat) {z : ℂ} (hz : z ≠ 0) :
    (combinedResp S z / z).im < 0 ↔ S.c < S.l := by
  rw [combinedResp_im S hz]
  exact quadDiff_neg_iff S

/-- The combined face is determined by the ambient alone: equal `r`
and equal quadrature difference give equal combined responses, at
every drive. -/
theorem combined_determined {S₁ S₂ : MaxwellianSeat} (z : ℂ)
    (hr : S₁.r = S₂.r) (hd : quadDiff S₁ = quadDiff S₂) :
    combinedResp S₁ z = combinedResp S₂ z := by
  rw [combinedResp_eq, combinedResp_eq, face_determined hr hd]

/-- The saddle's witness at the response level: the shift moves the
seat and not the combined face. -/
theorem combined_shift (S : MaxwellianSeat) (z : ℂ) :
    combinedResp (shiftSeat S) z = combinedResp S z := by
  rw [combinedResp_eq, combinedResp_eq, faceRatio_shift]

/-- Exam, conjunct 1 first ratio: the in-phase ratio at the exam seat
is the positive real `2`. -/
theorem exam_ratioR : respR examSeat 1 / 1 = 2 := by
  simp [respR, examSeat]

/-- Exam, conjunct 1 second ratio: the leading ratio at the exam seat
is `3 * I` — purely imaginary, positive part. -/
theorem exam_ratioC : respC examSeat 1 / 1 = 3 * Complex.I := by
  simp [respC, qt, examSeat]

/-- Exam, conjunct 1 third ratio: the lagging ratio at the exam seat
is `-I` — purely imaginary, negative part. -/
theorem exam_ratioL : respL examSeat 1 / 1 = -Complex.I := by
  simp [respL, qt, examSeat]

/-- Exam, conjunct 1 distinctness: the three responses at the exam
seat are pairwise distinct — K-MAXWELL-TRIVIAL's standing test,
re-run at the exam seat. -/
theorem exam_ratios_distinct :
    respR examSeat 1 ≠ respC examSeat 1 ∧
    respR examSeat 1 ≠ respL examSeat 1 ∧
    respC examSeat 1 ≠ respL examSeat 1 := by
  have hR : respR examSeat 1 = 2 := by simpa using exam_ratioR
  have hC : respC examSeat 1 = 3 * Complex.I := by simpa using exam_ratioC
  have hL : respL examSeat 1 = -Complex.I := by simpa using exam_ratioL
  rw [hR, hC, hL]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [Complex.ext_iff]

/-- Exam, conjunct 1 composition: the quadrature pair composing at
the exam seat gives the in-phase value `c * l = 3`. -/
theorem exam_composition : respC examSeat (respL examSeat 1) = 3 := by
  rw [respC_respL]
  norm_num [examSeat]

/-- Exam, conjunct 2: the face value at the exam seat, computed
exactly — `2 + 2 * I`, the face datum `r + d * I` with `d = 2`. -/
theorem exam_face_value : combinedResp examSeat 1 = 2 + 2 * Complex.I := by
  rw [combinedResp_eq, mul_one]
  apply Complex.ext
  · rw [faceRatio_re]
    norm_num [examSeat]
  · rw [faceRatio_im]
    norm_num [quadDiff, examSeat]

/-- Exam, conjunct 3: the saddle at the seat — the derived witness
pair: the shift seat differs from the exam seat, the two share the
face and the combined response at the drive, and their complements
are the computed numbers 4 and 6. -/
theorem exam_witness :
    shiftSeat examSeat ≠ examSeat ∧
    faceRatio (shiftSeat examSeat) = faceRatio examSeat ∧
    quadBalance examSeat = 4 ∧
    quadBalance (shiftSeat examSeat) = 6 ∧
    combinedResp (shiftSeat examSeat) 1 = combinedResp examSeat 1 :=
  ⟨shiftSeat_ne examSeat, faceRatio_shift examSeat,
    by norm_num [quadBalance, examSeat],
    by rw [quadBalance_shift]; norm_num [quadBalance, examSeat],
    combined_shift examSeat 1⟩

/-- Exam, conjunct 4: the balance at the seat — the derived balanced
seat's quadrature difference is 0, and its combined response at the
drive is exactly `2`, the dissipative primitive's value alone. -/
theorem exam_balanced :
    quadDiff balancedExamSeat = 0 ∧ combinedResp balancedExamSeat 1 = 2 := by
  refine ⟨by simp [quadDiff, balancedExamSeat, examSeat], ?_⟩
  have h : balancedExamSeat.c = balancedExamSeat.l := rfl
  rw [balanced_combined balancedExamSeat h 1]
  simp [balancedExamSeat, examSeat]

/-- THE CLOSING CONJUNCTION (scope §5): the exam at the exam seat —
the phase laws and composition at the seat; the face value; the
saddle witness; the balance — assembled from the exam theorems
above. A failure in any conjunct is a failure of the line. -/
theorem response_face_exam :
    (respR examSeat 1 / 1 = 2 ∧
      respC examSeat 1 / 1 = 3 * Complex.I ∧
      respL examSeat 1 / 1 = -Complex.I ∧
      respC examSeat (respL examSeat 1) = 3) ∧
    (combinedResp examSeat 1 = 2 + 2 * Complex.I) ∧
    (shiftSeat examSeat ≠ examSeat ∧
      faceRatio (shiftSeat examSeat) = faceRatio examSeat ∧
      combinedResp (shiftSeat examSeat) 1 = combinedResp examSeat 1) ∧
    (quadDiff balancedExamSeat = 0 ∧
      combinedResp balancedExamSeat 1 = 2) :=
  ⟨⟨exam_ratioR, exam_ratioC, exam_ratioL, exam_composition⟩,
    exam_face_value,
    ⟨exam_witness.1, exam_witness.2.1, exam_witness.2.2.2.2⟩,
    exam_balanced⟩

end ThetLogos.MaxwellianResponseFacePin
