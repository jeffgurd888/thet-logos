import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# ThetLogos.LandauerBridgePin — thermal bridge, finite seat (2026-12-12)

BR-L: Landauer erasure bound, bath-coupled finite seat.
k (read k_B) and T bare retained, no values. One bit erased:
system entropy drop log 2; minimum heat k*T*log 2; bath entropy
gain exactly cancels at the bound. Kills K-BRL-RENAME/CHOSEN/
VALUE: no Shannon capacity rebuild (cite-only), no valued
constants, bound is conditional on bath coupling.

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0.
Census unmoved at bank (16,989/871, ledger 262, fence 3580/3580).**
Governing ruling: no theorem inherits more certainty than its
primitives warrant. Conditions retained; failed closures recorded.
Duplicate check: no prior seat for this bridge in tree (grep
2026-12-12); neighboring Maxwell/Onsager/Green-Kubo cited, not rebuilt.
-/
namespace ThetLogos

/-- Minimum erasure heat for one bit at temperature T. -/
noncomputable def landauerHeat (k T : ℝ) : ℝ := k * T * Real.log 2

theorem landauerHeat_nonneg {k T : ℝ} (hk : 0 ≤ k) (hT : 0 ≤ T) :
    0 ≤ landauerHeat k T := by
  unfold landauerHeat
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

theorem landauerHeat_zero_T (k : ℝ) : landauerHeat k 0 = 0 := by
  simp [landauerHeat]

/-- Bath entropy gain at the bound exactly cancels the bit drop. -/
theorem landauer_total_entropy_zero {k T : ℝ} (hk : k ≠ 0) (hT : T ≠ 0) :
    -Real.log 2 + landauerHeat k T / (k * T) = 0 := by
  unfold landauerHeat; field_simp; ring

theorem landauerHeat_strictMono_T {k : ℝ} (hk : 0 < k) :
    StrictMono (fun T => landauerHeat k T) := by
  intro x y hxy; unfold landauerHeat
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have : k * Real.log 2 > 0 := by positivity
  nlinarith [mul_lt_mul_of_pos_left hxy this]

/-- Failed closure: without bath coupling (k = 0 seat) the bound
    collapses to zero; erasure cost is not unconditional. -/
theorem landauerHeat_no_bath (T : ℝ) : landauerHeat 0 T = 0 := by
  simp [landauerHeat]

theorem landauer_seat_inhabited :
    0 < landauerHeat 1 1 ∧ landauerHeat 1 2 = 2 * landauerHeat 1 1 := by
  constructor
  · unfold landauerHeat; simp [Real.log_pos (show (1:ℝ) < 2 by norm_num)]
  · unfold landauerHeat; ring

end ThetLogos
