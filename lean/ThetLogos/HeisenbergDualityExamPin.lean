import Mathlib.Tactic
import ThetLogos.TstDerivedChargeStatePin
import ThetLogos.Tst01aRepricedWeldPin
import ThetLogos.HeisenbergDualPairPin
import ThetLogos.TSTGeneratorExam
import ThetLogos.TSTDensityRealizationProofs
import ThetLogos.TSTFlowTransport
import ThetLogos.TSTVertexSeat

/-!
# ThetLogos.HeisenbergDualityExamPin — Brick H-D2: HeisenbergDualityExam

**LANE GRADE ONLY. NO CLAIM. Dials 1/4, moved 0 under every outcome.**

Governing scope: `seeing-scope-flux-tube-thermal-strings-2026-12-19.md`
§2.1 + §4 Seat H-D2. Prep audit: `HD2-audit.md`; statement skeleton:
`HD2-skeleton.lean.draft` (flux-queue-prep). Statements follow the
skeleton exactly; no statement is weakened.

## Chair defaults (Zero unruled; board Part 2 — named on the face)

* **B-5 — DEFAULT ADOPTED, NOT RULED:** the four-conjunct shape is
  built in full as priced. The ruling decides what the brick may
  CLAIM, not what it builds.
* **B-6 — DEFAULT ADOPTED, NOT RULED:** grammar-only framing. The
  identification of this Heisenberg pair with the root adjoint pair
  (generation ⇄ identity) is **NOT decided** in this brick.
* **B-7 — DEFAULT ADOPTED, NOT RULED:** no face assignment is
  assumed. This brick does **not** present state = identity side /
  operator = generation side (nor the reverse) as assumed. No such
  assignment is stated anywhere below.

## Dependencies cited at lane grade

* Q0 `ThetLogos.TstDerivedChargeStatePin`, copied byte-identical
  (sha256 `07920bde26d5cbd405800e02398fc86f27b5254717a17b806bd2b53c13239a52`).
* Q1 `ThetLogos.Tst01aRepricedWeldPin`, copied byte-identical
  (sha256 `857feb279c2e1c626fc00a9790c12909f04d38b7593cb62ae966dc931d2fda50`);
  conjunct 1 is discharged through Q1's `weld_exam_gradingOp_pauli3`,
  proved for the DERIVED state.
* H-D1 `ThetLogos.HeisenbergDualPairPin`, copied byte-identical
  (sha256 `69d83a428f2bd79aa596c6acd67d0761cc65e461db70422b0b5b373f751c3bda`);
  the pairing form `⟨A⟩_S = Tr(densityOp S · A)` is H-D1's
  `dualPairing` (see `ThetLogos.HeisenbergDualPair.dualPairing_apply`).
  The skeleton's inline trace form is exactly that pairing unfolded.
* Bridges 1–3 are in master: `TSTDensityRealization`,
  `TSTGeneratorPin/Exam`, `TSTFlowPin/Transport`.

## The four conjuncts (all required)

1. State → operator, computed: `gradingOp Sₑ = pauli3` for the
   DERIVED state `Sₑ` (Brick 0.5 construction at the Fin 2 exam
   data) — NOT the hand-built `examState`. The scope's conditional
   equality `Sₑ = examState` is ill-typed (`ChargeSeparatedState ℤ`
   vs `ChargeSeparatedState (Fin 2)`; audit §3) and is NOT stated;
   in its place the identification triple
   (`examSe_carrier`, `examSe_pointA`, `examSe_pointB`) is carried,
   with the point identifications PROVED (witness uniqueness at
   Fin 2), exactly as the skeleton prescribes.
2. Operator → state, computed: `densityOp Sₑ` trace 1, realization
   laws, A–B coherence 1/2, `Tr(densityOp Sₑ · gradingOp Sₑ) = 0`.
3. Pairing transport for every `t` and operator `A`, in the exact
   conjugation convention of `collapseFlow`/`phaseFlow`:
   `collapseFlow S t A = U(t)† * A * U(t)` with
   `U(t) = diagonal (fun j => exp (+i t · sectorSign S j))` — the
   LEFT factor carries the minus sign, the RIGHT the plus sign
   (`ResonanceSpectrum.phaseFlow`). The density side therefore
   evolves at `-t`. THE SAME-`t` FORM IS FALSE (audit §4
   counterexample) and is not stated.
4. Recovery/characterization in BOTH directions: a Hermitian
   trace-1 operator with diagonal (1/2,1/2) and coherence 1/2 IS
   `densityOp Sₑ`; a diagonal operator with designated-pair entries
   (+1,−1) and zeros elsewhere IS `gradingOp Sₑ`.

## Kills on the face — all TESTED, NONE FIRE

* **K-HEIS-DUAL** — does not fire: both faces are computed
  (conjuncts 1–2), transport is proved (conjunct 3), and recovery
  is proved in both directions (conjunct 4). Neither face is merely
  packaged beside the other; the content is not a one-way reading.
* **K-HEIS-TRACE-ONLY** — does not fire: conjunct 3 is never
  presented alone; it counts only together with conjuncts 1, 2, 4,
  all proved in this same module.
* **K-HEIS-EXAM-SWAP** — does not fire: every statement is about
  the derived `examSe`; `examState` appears nowhere in any
  definition, signature, or proof below. Q1's exam weld and the
  general-seat bridge theorems are applied to `examSe` itself,
  through its own proved point identifications.
* **K-TST0-COSTUME** — does not fire: no relabeling; every conjunct
  is a computed/proved fact at the derived seat.
* **K-Q2-BUILT-IN** — standing, does not fire: no answer is inserted
  into any definition; the only numbers are those forced by the
  exam data `![1, -1]` and the landed bridge definitions.

Must NOT decide: the general-seat duality; the root-pair
identification (B-6); the face assignment (B-7); position/momentum
anything.
-/

namespace ThetLogos.HeisenbergDualityExam

open ThetLogos.ThermalStringB0
open ThetLogos.TSTGenerator
open ThetLogos.TSTDensityRealization
open ThetLogos.TSTFlow

open scoped Matrix

/-- **The exam charge distribution:** `1` at `0`, `-1` at `1`. -/
def examRho : Fin 2 → ℝ := ![1, -1]

theorem examRho_zero : examRho 0 = 1 := by simp [examRho]
theorem examRho_one : examRho 1 = -1 := by simp [examRho]

/-- Positive sign attained (witness `0`). -/
theorem examRho_pos : ∃ i, 0 < examRho i := by
  exact ⟨0, by rw [examRho_zero]; norm_num⟩

/-- Negative sign attained (witness `1`). -/
theorem examRho_neg : ∃ j, examRho j < 0 := by
  exact ⟨1, by rw [examRho_one]; norm_num⟩

/-- **The derived exam state** `Sₑ`: Brick 0.5's
`stateOfChargeSeparation` at the exam data. -/
noncomputable def examSe : ChargeSeparatedState ℤ :=
  stateOfChargeSeparation examRho examRho_pos examRho_neg

local instance : Fintype examSe.carrier :=
  inferInstanceAs (Fintype (Fin 2))

local instance : DecidableEq examSe.carrier :=
  inferInstanceAs (DecidableEq (Fin 2))

local instance : Nonempty examSe.carrier :=
  inferInstanceAs (Nonempty (Fin 2))

local instance : OfNat examSe.carrier 0 :=
  inferInstanceAs (OfNat (Fin 2) 0)

local instance : OfNat examSe.carrier 1 :=
  inferInstanceAs (OfNat (Fin 2) 1)

/-- The derived state's carrier is `Fin 2` (definitional, `rfl`). -/
theorem examSe_carrier : examSe.carrier = Fin 2 :=
  rfl

/-- The derived state's sector assignment is `chargeSign examRho`
(definitional, `rfl`). -/
theorem examSe_sectorOf : examSe.sectorOf = chargeSign examRho :=
  rfl

/-- **The positive designated point of the derived state is `0`**
— proved by witness uniqueness at Fin 2 (via Q1's
`weld_exam_pointA`, itself proved from `Classical.choose_spec`). -/
theorem examSe_pointA : examSe.pointA = 0 :=
  ThetLogos.weld_exam_pointA examRho examRho_pos examRho_neg
    examRho_zero examRho_one

/-- **The negative designated point of the derived state is `1`.** -/
theorem examSe_pointB : examSe.pointB = 1 :=
  ThetLogos.weld_exam_pointB examRho examRho_pos examRho_neg
    examRho_zero examRho_one

/-- Every carrier point is one of the two designated points. -/
theorem examSe_eq_pointA_or_pointB (i : examSe.carrier) :
    i = examSe.pointA ∨ i = examSe.pointB := by
  have h2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by
    intro k; fin_cases k <;> simp
  rcases h2 i with h | h
  · exact Or.inl (h.trans examSe_pointA.symm)
  · exact Or.inr (h.trans examSe_pointB.symm)

/-- The designated points are distinct. -/
theorem examSe_pointA_ne_pointB : examSe.pointA ≠ examSe.pointB :=
  ThetLogos.TSTDensityRealization.pointA_ne_pointB examSe

-- ============================================================================
-- CONJUNCT 1 — State -> operator, computed.
-- ============================================================================

/-- **Conjunct 1:** `gradingOp Sₑ = pauli3`, proved for the DERIVED
state through Q1's exam weld (`weld_exam_gradingOp_pauli3`), which
is itself proved from `Sₑ`'s own point identifications — never
cited from the hand-built `examState`. -/
theorem duality_grading_computed :
    gradingOp examSe = ThetLogos.TSTVertex.pauli3 :=
  ThetLogos.weld_exam_gradingOp_pauli3 examRho examRho_pos examRho_neg
    examRho_zero examRho_one

-- ============================================================================
-- CONJUNCT 2 — Operator -> state, computed.
-- ============================================================================

/-- **Conjunct 2a:** trace `1` (general-seat `density_trace` at `Sₑ`). -/
theorem duality_density_trace : (densityOp examSe).trace = 1 :=
  ThetLogos.TSTDensityRealization.density_trace examSe

/-- **Conjunct 2b:** the realization laws at `Sₑ`. -/
theorem duality_density_realization : RealizationLaws examSe :=
  ThetLogos.TSTDensityRealization.realization_laws examSe

/-- **Conjunct 2c:** A–B coherence `1/2` at the designated pair. -/
theorem duality_density_coherence :
    densityOp examSe examSe.pointA examSe.pointB = (1 / 2 : ℂ) :=
  ThetLogos.TSTDensityRealization.coherence_entry examSe

/-- `psiVec Sₑ` at any carrier point is the bare scalar: every
carrier point is a designated point. -/
theorem examSe_psiVec (i : examSe.carrier) :
    psiVec examSe i = ((Real.sqrt 2)⁻¹ : ℂ) := by
  rcases examSe_eq_pointA_or_pointB i with h | h
  · rw [h]; exact ThetLogos.TSTDensityRealization.psiVec_pointA examSe
  · rw [h]; exact ThetLogos.TSTDensityRealization.psiVec_pointB examSe

/-- **Conjunct 2d — the computed entries:** every entry of
`densityOp Sₑ` is `1/2`. The diagonal is therefore `(1/2, 1/2)`. -/
theorem duality_density_entries (i j : examSe.carrier) :
    densityOp examSe i j = (1 / 2 : ℂ) := by
  show psiVec examSe i * star (psiVec examSe j) = (1 / 2 : ℂ)
  rw [examSe_psiVec, examSe_psiVec,
    ThetLogos.TSTDensityRealization.scalar_mul_star]

/-- **Conjunct 2e — the grading expectation vanishes:**
`Tr(densityOp Sₑ · gradingOp Sₑ) = 0`, computed entrywise: the
trace is the sum over the two designated points of
`1/2 · 1 + 1/2 · (-1)`. -/
theorem duality_grading_expectation_zero :
    (densityOp examSe * gradingOp examSe).trace = 0 := by
  have hne : examSe.pointA ≠ examSe.pointB := examSe_pointA_ne_pointB
  have hdiag : ∀ i : examSe.carrier,
      (densityOp examSe * gradingOp examSe) i i
        = densityOp examSe i i * gradingOp examSe i i := by
    intro i
    rw [Matrix.mul_apply]
    have hsum : ∀ k : examSe.carrier,
        densityOp examSe i k * gradingOp examSe k i
          = if k = i then densityOp examSe i i * gradingOp examSe i i else 0 := by
      intro k
      by_cases hk : k = i
      · rw [if_pos hk, hk]
      · rw [if_neg hk]
        have hgo : gradingOp examSe k i = 0 := by
          rw [gradingOp, Matrix.diagonal_apply, if_neg hk]
        rw [hgo, mul_zero]
    rw [Finset.sum_congr rfl (fun k _ => hsum k), Finset.sum_ite_eq',
      if_pos (Finset.mem_univ i)]
  have hA : gradingOp examSe examSe.pointA examSe.pointA = (1 : ℂ) := by
    rw [duality_grading_computed, examSe_pointA]
    show ThetLogos.TSTVertex.pauli3 (0 : Fin 2) (0 : Fin 2) = 1
    simp [ThetLogos.TSTVertex.pauli3]
  have hB : gradingOp examSe examSe.pointB examSe.pointB = (-1 : ℂ) := by
    rw [duality_grading_computed, examSe_pointB]
    show ThetLogos.TSTVertex.pauli3 (1 : Fin 2) (1 : Fin 2) = -1
    simp [ThetLogos.TSTVertex.pauli3]
  have hval : ∀ i : examSe.carrier,
      densityOp examSe i i * gradingOp examSe i i
        = if i ∈ ({examSe.pointA, examSe.pointB} : Finset examSe.carrier)
          then densityOp examSe i i * gradingOp examSe i i else 0 := by
    intro i
    rcases examSe_eq_pointA_or_pointB i with h | h
    · rw [if_pos (by simp [h])]
    · rw [if_pos (by simp [h])]
  simp only [Matrix.trace, Matrix.diag]
  rw [Finset.sum_congr rfl (fun i _ => hdiag i),
    Finset.sum_congr rfl (fun i _ => hval i),
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_pair hne,
    duality_density_entries, duality_density_entries, hA, hB]
  norm_num

/-- **Conjunct 2, assembled.** -/
theorem duality_density_computed :
    (densityOp examSe).trace = 1 ∧
    RealizationLaws examSe ∧
    densityOp examSe examSe.pointA examSe.pointB = (1 / 2 : ℂ) ∧
    (densityOp examSe * gradingOp examSe).trace = 0 :=
  ⟨duality_density_trace, duality_density_realization,
    duality_density_coherence, duality_grading_expectation_zero⟩

-- ============================================================================
-- CONJUNCT 3 — Pairing transport (exact convention on the face:
-- collapseFlow S t = phaseFlow (sectorSign S) t
--   = diagonal (exp (-i t · sectorSign)) * A * diagonal (exp (+i t · sectorSign)),
-- so the density side evolves at -t; the same-t form is FALSE).
-- ============================================================================

/-- **Conjunct 3 — pairing transport:** for every `t` and every
operator `A` on the exam carrier,
`Tr(densityOp Sₑ · collapseFlow Sₑ t A)
   = Tr(collapseFlow Sₑ (-t) (densityOp Sₑ) · A)`,
the density evolved by `collapseFlow` at `-t` — the
Schrödinger-side evolution forced by the exact conjugation
convention above. Proved entrywise from `phaseFlow_apply`: both
traces are the same sum, term by term. -/
theorem duality_pairing_transport (t : ℝ)
    (A : Matrix examSe.carrier examSe.carrier ℂ) :
    (densityOp examSe * collapseFlow examSe t A).trace
      = (collapseFlow examSe (-t) (densityOp examSe) * A).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  have h1 : collapseFlow examSe t A k i
      = Complex.exp (-(Complex.I * (t : ℂ)
          * ((sectorSign examSe k : ℂ) - (sectorSign examSe i : ℂ))))
        * A k i :=
    ThetLogos.phaseFlow_apply _ _ _ _ _
  have h2 : collapseFlow examSe (-t) (densityOp examSe) i k
      = Complex.exp (-(Complex.I * ((-t : ℝ) : ℂ)
          * ((sectorSign examSe i : ℂ) - (sectorSign examSe k : ℂ))))
        * densityOp examSe i k :=
    ThetLogos.phaseFlow_apply _ _ _ _ _
  rw [h1, h2]
  have hexp : -(Complex.I * ((-t : ℝ) : ℂ)
        * ((sectorSign examSe i : ℂ) - (sectorSign examSe k : ℂ)))
      = -(Complex.I * (t : ℂ)
        * ((sectorSign examSe k : ℂ) - (sectorSign examSe i : ℂ))) := by
    push_cast
    ring
  rw [hexp]
  ring

-- ============================================================================
-- CONJUNCT 4 — Recovery / characterization, BOTH directions.
-- ============================================================================

/-- **Conjunct 4a — density recovery:** a Hermitian trace-1
operator on the exam carrier with diagonal entries `(1/2, 1/2)`
at the designated pair and A–B coherence `1/2` **is**
`densityOp Sₑ`. (The B–A entry is forced by Hermiticity:
`D pointB pointA = star (D pointA pointB) = star (1/2) = 1/2`;
every entry is then `1/2`, matching `duality_density_entries`.) -/
theorem duality_density_recovery
    (D : Matrix examSe.carrier examSe.carrier ℂ)
    (hHerm : D.IsHermitian)
    (htrace : D.trace = 1)
    (hdiagA : D examSe.pointA examSe.pointA = (1 / 2 : ℂ))
    (hdiagB : D examSe.pointB examSe.pointB = (1 / 2 : ℂ))
    (hcoh : D examSe.pointA examSe.pointB = (1 / 2 : ℂ)) :
    D = densityOp examSe := by
  have hBA : D examSe.pointB examSe.pointA = (1 / 2 : ℂ) := by
    have h : star (D examSe.pointB examSe.pointA)
        = D examSe.pointA examSe.pointB :=
      hHerm.apply _ _
    rw [hcoh] at h
    have h2 := congrArg star h
    simp only [star_star] at h2
    rw [h2]
    have hcast : ((1 : ℂ) / 2) = (((1 : ℝ) / 2 : ℝ) : ℂ) := by
      push_cast; norm_num
    rw [hcast, Complex.star_def, Complex.conj_ofReal]
  ext i j
  rw [duality_density_entries]
  rcases examSe_eq_pointA_or_pointB i with hi | hi <;>
    rcases examSe_eq_pointA_or_pointB j with hj | hj <;>
    rw [hi, hj]
  · exact hdiagA
  · exact hcoh
  · exact hBA
  · exact hdiagB

/-- **Conjunct 4b — grading recovery:** a diagonal operator on
the exam carrier with designated-pair entries `(+1, -1)` and
zeros elsewhere (off-diagonal entries vanish — exhaustive at
this seat, the carrier being exactly the designated pair) **is**
`gradingOp Sₑ`. -/
theorem duality_grading_recovery
    (G : Matrix examSe.carrier examSe.carrier ℂ)
    (hdiag : ∀ i j : examSe.carrier, i ≠ j → G i j = 0)
    (hA : G examSe.pointA examSe.pointA = (1 : ℂ))
    (hB : G examSe.pointB examSe.pointB = (-1 : ℂ)) :
    G = gradingOp examSe := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rcases examSe_eq_pointA_or_pointB i with hi | hi
    · rw [hi, hA]
      rw [gradingOp, Matrix.diagonal_apply_eq]
      have hS : sectorSign examSe examSe.pointA = 1 := by
        rw [sectorSign, if_pos rfl]
      rw [hS]; norm_num
    · rw [hi, hB]
      rw [gradingOp, Matrix.diagonal_apply_eq]
      have hS : sectorSign examSe examSe.pointB = -1 := by
        rw [sectorSign, if_neg (Ne.symm examSe_pointA_ne_pointB),
          if_pos rfl]
      rw [hS]; norm_num
  · rw [hdiag i j hij, gradingOp, Matrix.diagonal_apply, if_neg hij]

-- ============================================================================
-- VERDICT — all four conjuncts, assembled. Exam seat ONLY.
-- ============================================================================

/-- **H-D2 verdict:** the Heisenberg duality at the exam seat —
the computed exam pair (conjuncts 1–2), pairing transport in the
exact in-tree convention (conjunct 3), and recovery in both
directions (conjunct 4), all for the DERIVED state `Sₑ`. -/
theorem heisenberg_duality_exam :
    gradingOp examSe = ThetLogos.TSTVertex.pauli3 ∧
    (densityOp examSe).trace = 1 ∧
    RealizationLaws examSe ∧
    densityOp examSe examSe.pointA examSe.pointB = (1 / 2 : ℂ) ∧
    (densityOp examSe * gradingOp examSe).trace = 0 ∧
    (∀ (t : ℝ) (A : Matrix examSe.carrier examSe.carrier ℂ),
      (densityOp examSe * collapseFlow examSe t A).trace
        = (collapseFlow examSe (-t) (densityOp examSe) * A).trace) ∧
    (∀ D : Matrix examSe.carrier examSe.carrier ℂ,
      D.IsHermitian → D.trace = 1 →
      D examSe.pointA examSe.pointA = (1 / 2 : ℂ) →
      D examSe.pointB examSe.pointB = (1 / 2 : ℂ) →
      D examSe.pointA examSe.pointB = (1 / 2 : ℂ) →
      D = densityOp examSe) ∧
    (∀ G : Matrix examSe.carrier examSe.carrier ℂ,
      (∀ i j : examSe.carrier, i ≠ j → G i j = 0) →
      G examSe.pointA examSe.pointA = (1 : ℂ) →
      G examSe.pointB examSe.pointB = (-1 : ℂ) →
      G = gradingOp examSe) :=
  ⟨duality_grading_computed, duality_density_trace,
    duality_density_realization, duality_density_coherence,
    duality_grading_expectation_zero,
    fun t A => duality_pairing_transport t A,
    fun D h1 h2 h3 h4 h5 => duality_density_recovery D h1 h2 h3 h4 h5,
    fun G h1 h2 h3 => duality_grading_recovery G h1 h2 h3⟩

end ThetLogos.HeisenbergDualityExam
