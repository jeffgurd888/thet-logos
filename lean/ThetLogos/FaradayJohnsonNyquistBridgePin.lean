import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# ThetLogos.FaradayJohnsonNyquistBridgePin — thermal bridge, finite seat (2026-12-12)

BR-4: Faraday induction + Johnson-Nyquist noise at a finite seat.
Flux values, step duration, and noise coefficient c (read 4k_B,
retained, no value) are bare seat data. EMF is defined from flux
difference; what is proved is constancy-kills-EMF, antisymmetry,
telescoping over steps, and noise variance sign/monotonicity.
Kills K-BR4F-RENAME/CHOSEN/CONTINUUM/VALUE: no fields, no loop
geometry, no continuum dPhi/dt, no valued constants.

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0.
Census unmoved at bank (16,989/871, ledger 262, fence 3580/3580).**
Governing ruling: no theorem inherits more certainty than its
primitives warrant. Conditions retained; failed closures recorded.
Duplicate check: no prior seat for this bridge in tree (grep
2026-12-12); neighboring Maxwell/Onsager/Green-Kubo cited, not rebuilt.
-/
namespace ThetLogos

/-- Finite-step EMF: negative flux change per step duration. -/
noncomputable def faradayEmf (Φ₀ Φ₁ dt : ℝ) : ℝ := -(Φ₁ - Φ₀) / dt

/-- Johnson-Nyquist variance seat: c = 4k_B retained bare. -/
def johnsonNyquistVar (c T R B : ℝ) : ℝ := c * T * R * B

theorem faradayEmf_const (Φ dt : ℝ) : faradayEmf Φ Φ dt = 0 := by
  simp [faradayEmf]

theorem faradayEmf_swap (Φ₀ Φ₁ dt : ℝ) :
    faradayEmf Φ₁ Φ₀ dt = -faradayEmf Φ₀ Φ₁ dt := by
  simp [faradayEmf]; ring

theorem faradayEmf_telescope (a b c dt : ℝ) (hdt : dt ≠ 0) :
    faradayEmf a b dt + faradayEmf b c dt = faradayEmf a c dt := by
  simp [faradayEmf]; field_simp; ring

/-- Failed closure: changing flux gives nonzero EMF; static seat
    does not generalize. -/
theorem faradayEmf_nonzero_example : faradayEmf 0 1 1 = -1 := by
  norm_num [faradayEmf]

theorem johnsonNyquistVar_nonneg {c T R B : ℝ}
    (hc : 0 ≤ c) (hT : 0 ≤ T) (hR : 0 ≤ R) (hB : 0 ≤ B) :
    0 ≤ johnsonNyquistVar c T R B := by
  unfold johnsonNyquistVar; positivity

theorem johnsonNyquistVar_zero_T (c R B : ℝ) :
    johnsonNyquistVar c 0 R B = 0 := by simp [johnsonNyquistVar]

theorem johnsonNyquistVar_strictMono_R {c T B : ℝ}
    (hc : 0 < c) (hT : 0 < T) (hB : 0 < B) :
    StrictMono (fun R => johnsonNyquistVar c T R B) := by
  intro x y hxy; unfold johnsonNyquistVar
  have : c * T * B > 0 := by positivity
  nlinarith [mul_lt_mul_of_pos_left hxy this]

theorem faraday_seat_inhabited :
    faradayEmf 0 2 1 = -2 ∧ johnsonNyquistVar 4 1 1 1 = 4 := by
  norm_num [faradayEmf, johnsonNyquistVar]

end ThetLogos
