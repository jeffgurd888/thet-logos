import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# ThetLogos.TransportBridgePin — thermal bridge, finite seat (2026-12-12)

BR-X: Fourier / Ohm / Joule / Seebeck at a two-node finite seat.
Conductivities, Seebeck coefficient, temperatures, voltages are bare
retained seat data. Proved: entropy-production sign for heat current,
Joule heating sign, Ohm power identity, Seebeck antisymmetry.
Kills K-BRX-RENAME/CHOSEN/CONTINUUM/VALUE: no gradients, no PDE,
no cross-coefficient derivation (BR-R reciprocity cited, not rebuilt),
no valued constants.

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0.
Census unmoved at bank (16,989/871, ledger 262, fence 3580/3580).**
Governing ruling: no theorem inherits more certainty than its
primitives warrant. Conditions retained; failed closures recorded.
Duplicate check: no prior seat for this bridge in tree (grep
2026-12-12); neighboring Maxwell/Onsager/Green-Kubo cited, not rebuilt.
-/
namespace ThetLogos

def heatCurrent (κ T₀ T₁ : ℝ) : ℝ := κ * (T₀ - T₁)
def chargeCurrent (σ V₀ V₁ : ℝ) : ℝ := σ * (V₀ - V₁)
def joulePower (I R : ℝ) : ℝ := I ^ 2 * R
def seebeckVoltage (S T₀ T₁ : ℝ) : ℝ := S * (T₀ - T₁)

theorem heat_entropy_production_nonneg {κ T₀ T₁ : ℝ} (hκ : 0 ≤ κ) :
    0 ≤ heatCurrent κ T₀ T₁ * (T₀ - T₁) := by
  unfold heatCurrent
  have : κ * (T₀ - T₁) * (T₀ - T₁) = κ * (T₀ - T₁) ^ 2 := by ring
  rw [this]; positivity

theorem joulePower_nonneg {I R : ℝ} (hR : 0 ≤ R) :
    0 ≤ joulePower I R := by unfold joulePower; positivity

theorem ohm_power (σ V₀ V₁ R : ℝ) (h : σ * R = 1) :
    joulePower (chargeCurrent σ V₀ V₁) R
      = chargeCurrent σ V₀ V₁ * (V₀ - V₁) := by
  unfold joulePower chargeCurrent
  have : (σ * (V₀ - V₁)) ^ 2 * R
      = (σ * R) * (σ * (V₀ - V₁) * (V₀ - V₁)) := by ring
  rw [this, h]; ring

theorem seebeckVoltage_swap (S T₀ T₁ : ℝ) :
    seebeckVoltage S T₁ T₀ = -seebeckVoltage S T₀ T₁ := by
  simp [seebeckVoltage]; ring

/-- Failed closure: negative conductivity inverts production sign;
    sign is earned from κ ≥ 0, not from the current definition. -/
theorem heat_production_negative_example :
    heatCurrent (-1) 1 0 * (1 - 0) = -1 := by norm_num [heatCurrent]

theorem transport_seat_inhabited :
    heatCurrent 2 3 1 = 4 ∧ joulePower 3 2 = 18
      ∧ seebeckVoltage 1 3 1 = 2 := by
  norm_num [heatCurrent, joulePower, seebeckVoltage]

end ThetLogos
