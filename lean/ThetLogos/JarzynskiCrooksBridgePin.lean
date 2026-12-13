import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# ThetLogos.JarzynskiCrooksBridgePin — thermal bridge, finite seat (2026-12-12)

BR-J: Jarzynski equality + Crooks ratio, finite work seat.
Work values, probabilities, beta, free-energy difference bare
retained. Crooks ratio is a retained hypothesis; Jarzynski is
derived from it, and mean-work bound from Jarzynski via exp
convexity tangent. Kills K-BRJ-RENAME/CHOSEN/VALUE: ratio not
derived (needs BR-C/BR-T dynamics), no continuum protocol,
no valued constants.

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0.
Census unmoved at bank (16,989/871, ledger 262, fence 3580/3580).**
Governing ruling: no theorem inherits more certainty than its
primitives warrant. Conditions retained; failed closures recorded.
Duplicate check: no prior seat for this bridge in tree (grep
2026-12-12); neighboring Maxwell/Onsager/Green-Kubo cited, not rebuilt.
-/
namespace ThetLogos

/-- Mean work over a finite protocol seat. -/
def meanWork {n : ℕ} (p W : Fin n → ℝ) : ℝ := ∑ i, p i * W i

/-- Jarzynski exponential average. -/
noncomputable def jarzynskiAvg {n : ℕ} (β : ℝ) (p W : Fin n → ℝ) : ℝ :=
  ∑ i, p i * Real.exp (-β * W i)

/-- Crooks ratio (retained) implies Jarzynski equality. -/
theorem jarzynski_of_crooks {n : ℕ} {β ΔF : ℝ} {p q W : Fin n → ℝ}
    (hq : ∑ i, q i = 1)
    (hCrooks : ∀ i, p i = q i * Real.exp (β * (W i - ΔF))) :
    jarzynskiAvg β p W = Real.exp (-β * ΔF) := by
  unfold jarzynskiAvg
  have hterm : ∀ i : Fin n,
      p i * Real.exp (-β * W i) = Real.exp (-β * ΔF) * q i := by
    intro i; rw [hCrooks i]
    have : q i * Real.exp (β * (W i - ΔF)) * Real.exp (-β * W i)
        = q i * (Real.exp (β * (W i - ΔF)) * Real.exp (-β * W i)) := by ring
    rw [this, ← Real.exp_add]
    have hexp : β * (W i - ΔF) + -β * W i = -β * ΔF := by ring
    rw [hexp]; ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum, hq,
    mul_one]

/-- Jarzynski plus exp tangent gives mean work at least ΔF. -/
theorem meanWork_ge_of_jarzynski {n : ℕ} {β ΔF : ℝ} {p W : Fin n → ℝ}
    (hβ : 0 < β) (hp : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1)
    (hJ : jarzynskiAvg β p W = Real.exp (-β * ΔF)) :
    ΔF ≤ meanWork p W := by
  have hexp : ∀ i : Fin n,
      Real.exp (-β * ΔF) * (1 - β * (W i - ΔF))
        ≤ Real.exp (-β * W i) := by
    intro i
    have h := Real.add_one_le_exp (-β * (W i - ΔF))
    have hpos : 0 < Real.exp (-β * ΔF) := Real.exp_pos _
    have hsplit : Real.exp (-β * W i)
        = Real.exp (-β * ΔF) * Real.exp (-β * (W i - ΔF)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have := mul_le_mul_of_nonneg_left h (le_of_lt hpos)
    convert this using 1; ring
  have hsum : ∑ i, p i * (Real.exp (-β * ΔF) * (1 - β * (W i - ΔF)))
      ≤ jarzynskiAvg β p W := by
    unfold jarzynskiAvg
    exact Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (hexp i) (hp i))
  rw [hJ] at hsum
  have hmean : ∑ i, p i * (Real.exp (-β * ΔF) * (1 - β * (W i - ΔF)))
      = Real.exp (-β * ΔF) * (1 - β * (meanWork p W - ΔF)) := by
    have hterm : ∀ i : Fin n,
        p i * (Real.exp (-β * ΔF) * (1 - β * (W i - ΔF)))
          = Real.exp (-β * ΔF) * p i
            - Real.exp (-β * ΔF) * β * (p i * W i - ΔF * p i) := by
      intro i; ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hpsum]
    unfold meanWork; ring
  rw [hmean] at hsum
  have hpos : 0 < Real.exp (-β * ΔF) := Real.exp_pos _
  have hle : Real.exp (-β * ΔF) * (1 - β * (meanWork p W - ΔF))
      ≤ Real.exp (-β * ΔF) * 1 := by simpa using hsum
  have h2 : 1 - β * (meanWork p W - ΔF) ≤ 1 :=
    le_of_mul_le_mul_left hle hpos
  nlinarith

theorem jarzynski_const {n : ℕ} {β c : ℝ} {p : Fin n → ℝ}
    (hpsum : ∑ i, p i = 1) :
    jarzynskiAvg β p (fun _ => c) = Real.exp (-β * c) := by
  unfold jarzynskiAvg
  rw [← Finset.sum_mul, hpsum, one_mul]

/-- Failed closure: without Crooks ratio the equality fails. -/
theorem jarzynski_counterexample :
    jarzynskiAvg 1 (fun _ : Fin 1 => 1) (fun _ => 0) ≠ Real.exp (-1) := by
  simp [jarzynskiAvg]
  have : Real.exp (-1 : ℝ) < 1 := by
    rw [Real.exp_lt_one_iff]; norm_num
  linarith

theorem jarzynski_seat_inhabited :
    meanWork (fun _ : Fin 1 => 1) (fun _ => 3) = 3 := by
  simp [meanWork]

end ThetLogos
