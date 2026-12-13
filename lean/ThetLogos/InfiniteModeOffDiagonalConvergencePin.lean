import Mathlib.Tactic
import ThetLogos.InfiniteModeTwoPointConvergencePin

/-!
# ThetLogos.InfiniteModeOffDiagonalConvergencePin — Q1b brick

One-lane grind 2026-12-13. Census of record 17,163 strict /
896 modules, ledger 267; NOT imported until parent integration.
NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0. −1/|V| is NOT G.

Q1 (`InfiniteModeTwoPointConvergencePin`) banked diagonal
convergence for a compatible tower with bounded ℓ² mass, and
dropped the off-diagonal stretch as Q1b. This brick closes Q1b
at instance grade:

* combo families `v + c•w` (`‖c‖ = 1`) inherit bounded mass
  (decl 1) and compatibility (inside decl 3);
* the polarization identity expresses the off-diagonal
  two-point through four diagonal two-points (decl 2);
* hence two compatible, bounded-mass towers have convergent
  off-diagonal two-point, with explicit limit from the four
  combo mass suprema (decl 3), inheriting the Q1 norm bound
  (decl 4);
* **K-CONT-ONE-SIDED**: compatibility of ONE side does not
  suffice — oscillating `v` against a compatible bounded `w`
  has no off-diagonal limit (decls 5–6). Both compatibilities
  in decl 3 are load-bearing.

**Fences:** compatibility is a hypothesis on the families, NOT
proved forced (MT-CONT-1 proper open); limit is built from
finite-seat mass suprema, no continuum object. NOT continuum,
NOT QFT, NOT Wightman, NOT Dirac; Rung 3b PARK. MT-CONT-3
advances at instance grade, not discharged in general.
Duplicate check 2026-12-13: no off-diagonal convergence /
polarization two-point lemma in tree.
Grade: T5 · NO CLAIM · dials 1/4, move 0.
-/

namespace ThetLogos

open Filter Topology
open scoped InnerProductSpace

/-- **Combo mass bound** (decl 1): for `‖c‖ = 1`, the combo
family `v + c•w` has ℓ² mass `≤ 2Bᵥ + 2B_w` at every seat
when `v, w` have masses bounded by `Bᵥ, B_w`. -/
theorem combo_mass_le (v w : ∀ e : ℕ, Fin e → ℂ) {c : ℂ}
    (hc : ‖c‖ = 1) {Bv Bw : ℝ}
    (hv : ∀ e : ℕ, (∑ i, ‖v e i‖ ^ 2) ≤ Bv)
    (hw : ∀ e : ℕ, (∑ i, ‖w e i‖ ^ 2) ≤ Bw) (e : ℕ) :
    (∑ i, ‖v e i + c * w e i‖ ^ 2) ≤ 2 * Bv + 2 * Bw := by
  have hpoint : ∀ i : Fin e,
      ‖v e i + c * w e i‖ ^ 2
        ≤ 2 * ‖v e i‖ ^ 2 + 2 * ‖w e i‖ ^ 2 := by
    intro i
    have h1 : ‖v e i + c * w e i‖ ≤ ‖v e i‖ + ‖w e i‖ := by
      calc ‖v e i + c * w e i‖
          ≤ ‖v e i‖ + ‖c * w e i‖ := norm_add_le _ _
        _ = ‖v e i‖ + ‖w e i‖ := by
            rw [norm_mul, hc, one_mul]
    have h2 : ‖v e i + c * w e i‖ ^ 2
        ≤ (‖v e i‖ + ‖w e i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖v e i‖ - ‖w e i‖)]
  calc (∑ i, ‖v e i + c * w e i‖ ^ 2)
      ≤ ∑ i, (2 * ‖v e i‖ ^ 2 + 2 * ‖w e i‖ ^ 2) :=
        Finset.sum_le_sum (fun i _ => hpoint i)
    _ = 2 * (∑ i, ‖v e i‖ ^ 2) + 2 * (∑ i, ‖w e i‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum]
    _ ≤ 2 * Bv + 2 * Bw := by
        linarith [hv e, hw e]

/-- **Polarization identity** (decl 2): the off-diagonal
two-point is a fixed complex combination of the four diagonal
two-points of `v ± w`, `v ± i•w` at the same seat. -/
theorem finiteField_twoPoint_polarization {d : ℕ}
    (v w : Fin d → ℂ) :
    ⟪fockVac d, finiteField v (finiteField w (fockVac d))⟫_ℂ
      = (⟪fockVac d, finiteField (fun i => v i + w i)
            (finiteField (fun i => v i + w i) (fockVac d))⟫_ℂ
          - ⟪fockVac d, finiteField (fun i => v i - w i)
            (finiteField (fun i => v i - w i) (fockVac d))⟫_ℂ) / 4
        - Complex.I
          * (⟪fockVac d, finiteField (fun i => v i + Complex.I * w i)
                (finiteField (fun i => v i + Complex.I * w i)
                  (fockVac d))⟫_ℂ
              - ⟪fockVac d,
                  finiteField (fun i => v i - Complex.I * w i)
                    (finiteField (fun i => v i - Complex.I * w i)
                      (fockVac d))⟫_ℂ) / 4 := by
  rw [finiteField_twoPoint, finiteField_twoPoint,
    finiteField_twoPoint, finiteField_twoPoint,
    finiteField_twoPoint]
  have hpoint : ∀ i : Fin d,
      (starRingEnd ℂ) (v i) * w i
        = (((starRingEnd ℂ) (v i + w i) * (v i + w i)
            - (starRingEnd ℂ) (v i - w i) * (v i - w i))
          - Complex.I
            * ((starRingEnd ℂ) (v i + Complex.I * w i)
                * (v i + Complex.I * w i)
              - (starRingEnd ℂ) (v i - Complex.I * w i)
                * (v i - Complex.I * w i))) / 4 := by
    intro i
    simp only [map_add, map_sub, map_mul, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    ring
  calc (∑ i, (starRingEnd ℂ) (v i) * w i)
      = ∑ i, (((starRingEnd ℂ) (v i + w i) * (v i + w i)
            - (starRingEnd ℂ) (v i - w i) * (v i - w i))
          - Complex.I
            * ((starRingEnd ℂ) (v i + Complex.I * w i)
                * (v i + Complex.I * w i)
              - (starRingEnd ℂ) (v i - Complex.I * w i)
                * (v i - Complex.I * w i))) / 4 :=
        Finset.sum_congr rfl (fun i _ => hpoint i)
    _ = _ := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_sub_distrib]
        ring

/-- **Off-diagonal convergence** (decl 3, headline, Q1b): two
compatible towers with bounded ℓ² mass have convergent
off-diagonal two-point; the limit is the polarization
combination of the four combo mass suprema. Compatibility of
both families is a hypothesis, not forced (MT-CONT-1 open). -/
theorem compatible_offDiagonal_tendsto
    (v w : ∀ e : ℕ, Fin e → ℂ)
    (hvcompat : ∀ e (i : Fin e), v (e + 1) i.castSucc = v e i)
    (hwcompat : ∀ e (i : Fin e), w (e + 1) i.castSucc = w e i)
    {Bv Bw : ℝ}
    (hv : ∀ e : ℕ, (∑ i, ‖v e i‖ ^ 2) ≤ Bv)
    (hw : ∀ e : ℕ, (∑ i, ‖w e i‖ ^ 2) ≤ Bw) :
    ∃ L : ℂ, Tendsto (fun e : ℕ =>
        ⟪fockVac e,
          finiteField (v e) (finiteField (w e) (fockVac e))⟫_ℂ)
      atTop (𝓝 L) ∧ ‖L‖ ≤ Real.sqrt Bv * Real.sqrt Bw := by
  have hcombo : ∀ c : ℂ, ‖c‖ = 1 →
      ∃ L : ℂ, Tendsto (fun e : ℕ =>
          ⟪fockVac e,
            finiteField (fun i => v e i + c * w e i)
              (finiteField (fun i => v e i + c * w e i)
                (fockVac e))⟫_ℂ)
        atTop (𝓝 L) := by
    intro c hc
    exact ⟨_, compatible_twoPoint_tendsto_iSup
      (fun e i => v e i + c * w e i)
      (fun e i => by simp [hvcompat e i, hwcompat e i])
      (fun e => combo_mass_le v w hc hv hw e)⟩
  obtain ⟨L₁, h₁⟩ := hcombo 1 (by simp)
  obtain ⟨L₂, h₂⟩ := hcombo (-1) (by simp)
  obtain ⟨L₃, h₃⟩ := hcombo Complex.I (by simp)
  obtain ⟨L₄, h₄⟩ := hcombo (-Complex.I) (by simp)
  have hfun : (fun e : ℕ =>
        ⟪fockVac e,
          finiteField (v e) (finiteField (w e) (fockVac e))⟫_ℂ)
      = fun e : ℕ =>
        (⟪fockVac e, finiteField (fun i => v e i + w e i)
              (finiteField (fun i => v e i + w e i) (fockVac e))⟫_ℂ
            - ⟪fockVac e, finiteField (fun i => v e i - w e i)
              (finiteField (fun i => v e i - w e i) (fockVac e))⟫_ℂ)
          / 4
          - Complex.I
            * (⟪fockVac e,
                  finiteField (fun i => v e i + Complex.I * w e i)
                    (finiteField (fun i => v e i + Complex.I * w e i)
                      (fockVac e))⟫_ℂ
                - ⟪fockVac e,
                    finiteField (fun i => v e i - Complex.I * w e i)
                      (finiteField (fun i => v e i - Complex.I * w e i)
                        (fockVac e))⟫_ℂ) / 4 := by
    funext e
    exact finiteField_twoPoint_polarization (v e) (w e)
  have h₁' : Tendsto (fun e : ℕ =>
        ⟪fockVac e, finiteField (fun i => v e i + w e i)
          (finiteField (fun i => v e i + w e i) (fockVac e))⟫_ℂ)
      atTop (𝓝 L₁) := by
    simpa using h₁
  have h₂' : Tendsto (fun e : ℕ =>
        ⟪fockVac e, finiteField (fun i => v e i - w e i)
          (finiteField (fun i => v e i - w e i) (fockVac e))⟫_ℂ)
      atTop (𝓝 L₂) := by
    simpa [sub_eq_add_neg] using h₂
  have h₄' : Tendsto (fun e : ℕ =>
        ⟪fockVac e, finiteField (fun i => v e i - Complex.I * w e i)
          (finiteField (fun i => v e i - Complex.I * w e i)
            (fockVac e))⟫_ℂ)
      atTop (𝓝 L₄) := by
    simpa [sub_eq_add_neg] using h₄
  have hlim : Tendsto (fun e : ℕ =>
        ⟪fockVac e,
          finiteField (v e) (finiteField (w e) (fockVac e))⟫_ℂ)
      atTop (𝓝 ((L₁ - L₂) / 4
        - Complex.I * (L₃ - L₄) / 4)) := by
    rw [hfun]
    exact ((h₁'.sub h₂').div_const 4).sub
      ((tendsto_const_nhds.mul (h₃.sub h₄')).div_const 4)
  exact ⟨_, hlim,
    finiteField_twoPoint_limit_norm_le v w hv hw hlim⟩

/-- **Compatible bounded witness family** (decl 4, definition):
mode `0` carries `1` at every positive seat — compatible and
mass-bounded, the one-sided partner for K-CONT-ONE-SIDED. -/
def modeZeroFamily : ∀ e : ℕ, Fin e → ℂ :=
  fun _ i => if i.val = 0 then 1 else 0

/-- **K-CONT-ONE-SIDED** (decl 5, headline kill): the
oscillating family (bounded mass, Q1) against the compatible
bounded `modeZeroFamily` has NO off-diagonal limit — values
alternate `1, 0`. Compatibility of one side alone never earns
off-diagonal convergence; both hypotheses in decl 3 are
load-bearing. -/
theorem oscillating_modeZero_twoPoint_no_limit :
    ¬ ∃ L : ℂ, Tendsto (fun e : ℕ =>
        ⟪fockVac e,
          finiteField (oscillatingFamily e)
            (finiteField (modeZeroFamily e) (fockVac e))⟫_ℂ)
      atTop (𝓝 L) := by
  have hTP : ∀ e : ℕ,
      ⟪fockVac e,
          finiteField (oscillatingFamily e)
            (finiteField (modeZeroFamily e) (fockVac e))⟫_ℂ
        = (if Even e ∧ 0 < e then 1 else 0) := by
    intro e
    rw [finiteField_twoPoint]
    by_cases he : 0 < e
    · by_cases hEven : Even e
      · simp only [hEven, he, and_true, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨0, he⟩]
        · simp [oscillatingFamily, modeZeroFamily, hEven]
        · intro j _ hj
          have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
          simp [modeZeroFamily, hj0]
        · simp
      · simp only [hEven, false_and, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro i _
        simp [oscillatingFamily, hEven]
    · have he0 : e = 0 := by omega
      subst he0
      simp
  rintro ⟨L, hL⟩
  have hEven : Tendsto (fun k : ℕ =>
        ⟪fockVac (2 * k + 2),
          finiteField (oscillatingFamily (2 * k + 2))
            (finiteField (modeZeroFamily (2 * k + 2))
              (fockVac (2 * k + 2)))⟫_ℂ)
      atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_mono
      (fun k => by simp only [id_eq]; omega) tendsto_id)
  have hEvenConst : (fun k : ℕ =>
        ⟪fockVac (2 * k + 2),
          finiteField (oscillatingFamily (2 * k + 2))
            (finiteField (modeZeroFamily (2 * k + 2))
              (fockVac (2 * k + 2)))⟫_ℂ)
      = fun _ => (1 : ℂ) := by
    funext k
    rw [hTP]
    simp [show Even (2 * k + 2) from ⟨k + 1, by ring⟩]
  rw [hEvenConst] at hEven
  have hL1 : L = 1 :=
    tendsto_nhds_unique hEven tendsto_const_nhds
  have hOdd : Tendsto (fun k : ℕ =>
        ⟪fockVac (2 * k + 1),
          finiteField (oscillatingFamily (2 * k + 1))
            (finiteField (modeZeroFamily (2 * k + 1))
              (fockVac (2 * k + 1)))⟫_ℂ)
      atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_mono
      (fun k => by simp only [id_eq]; omega) tendsto_id)
  have hOddConst : (fun k : ℕ =>
        ⟪fockVac (2 * k + 1),
          finiteField (oscillatingFamily (2 * k + 1))
            (finiteField (modeZeroFamily (2 * k + 1))
              (fockVac (2 * k + 1)))⟫_ℂ)
      = fun _ => (0 : ℂ) := by
    funext k
    rw [hTP]
    simp [Nat.not_even_iff_odd.mpr (⟨k, rfl⟩ : Odd (2 * k + 1))]
  rw [hOddConst] at hOdd
  have hL0 : L = 0 :=
    tendsto_nhds_unique hOdd tendsto_const_nhds
  rw [hL1] at hL0
  exact one_ne_zero hL0

/-- **Ceiling card** (decl 6, definition, no theorem): combo
mass bound, polarization identity, off-diagonal convergence
for two compatible bounded towers with Q1 norm bound (Q1b
closed at instance grade); one-sided compatibility killed
(K-CONT-ONE-SIDED). Compatibility hypothesized, not forced;
NOT continuum/QFT/Wightman; Rung 3b PARK. NO CLAIM; dials
1/4, move 0. -/
def InfiniteModeOffDiagonalConvergenceCeiling : Prop := True

end ThetLogos
