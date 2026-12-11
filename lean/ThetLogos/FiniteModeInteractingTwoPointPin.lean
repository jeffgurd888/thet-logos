import Mathlib.Tactic
import ThetLogos.FiniteModeFieldDynamicsPin

/-!
# ThetLogos.FiniteModeInteractingTwoPointPin — Rung 2b

Zero order 2026-12-11 "fire it", scope Rung 2. Vacuum two-point
function of the finite-mode Heisenberg field (Rung 2a, MT-IF-1
convention carded there), interacting instance seat
`hamiltonianDens` (free + `g`·density interaction, cited).

**Face, exactly:** the symmetrized evolved two-point sum is exact
(CAR scalar) for any finite-mode `H`; zero-time recovers Rung-1
two-point; `g = 0` recovers free-Hamiltonian dynamics. The
individual evolved two-point phase formula is NOT claimed here
(exp-eigenvector seat not built); gap persistence is owned by
`FermionicInteraction`, cited in scope, not re-proved (DUP).
Finite-mode in every name; NOT interacting QFT (CONTACT).

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0.**
-/

namespace ThetLogos

open scoped InnerProductSpace

variable {d : ℕ}

/-- **Finite-mode interacting two-point** (declaration 1,
definition): vacuum expectation of evolved field product. -/
noncomputable def finiteModeInteractingTwoPoint
    (H : FermionicFock d →L[ℂ] FermionicFock d) (t : ℝ)
    (v w : Fin d → ℂ) : ℂ :=
  ⟪fockVac d, finiteModeFieldHeisenberg H t v
    (finiteModeFieldHeisenberg H t w (fockVac d))⟫_ℂ

/-- **Symmetrized evolved two-point is exact** (declaration 2):
sum over orderings equals Rung-1 CAR scalar, any finite-mode
`H`, any `t` (Rung-2a CAR preservation cited). -/
theorem finiteModeInteractingTwoPoint_add_swap
    (H : FermionicFock d →L[ℂ] FermionicFock d) (t : ℝ)
    (v w : Fin d → ℂ) :
    finiteModeInteractingTwoPoint H t v w
      + finiteModeInteractingTwoPoint H t w v
      = ∑ i, (v i * (starRingEnd ℂ) (w i)
          + (starRingEnd ℂ) (v i) * w i) := by
  unfold finiteModeInteractingTwoPoint
  have h := finiteModeFieldHeisenberg_anticomm H t v w
  have happ := congrArg (fun A : FermionicFock d →L[ℂ] FermionicFock d =>
    ⟪fockVac d, A (fockVac d)⟫_ℂ) h
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
    inner_add_right, inner_smul_right] at happ
  rw [happ]
  have hvac : ⟪fockVac d, fockVac d⟫_ℂ = 1 := by
    rw [fockVac, fockBasis_inner, if_pos rfl]
  rw [hvac, mul_one]

/-- **Zero-time two-point** (declaration 3): recovers Rung-1
two-point inner-product form (cited). -/
theorem finiteModeInteractingTwoPoint_zero
    (H : FermionicFock d →L[ℂ] FermionicFock d) (v w : Fin d → ℂ) :
    finiteModeInteractingTwoPoint H 0 v w
      = ∑ i, (starRingEnd ℂ) (v i) * w i := by
  unfold finiteModeInteractingTwoPoint
  rw [finiteModeFieldHeisenberg_zero, finiteModeFieldHeisenberg_zero]
  exact finiteField_twoPoint v w

/-- **Interacting instance, coupling off** (declaration 4): at
`g = 0` the density-interaction Hamiltonian dynamics two-point
equals free-Hamiltonian dynamics two-point
(`hamiltonianDens_zero` cited). -/
theorem finiteModeInteractingTwoPoint_g_zero
    (lam : Fin d → ℝ) (U : Fin d → Fin d → ℝ) (t : ℝ)
    (v w : Fin d → ℂ) :
    finiteModeInteractingTwoPoint
        (Module.End.toContinuousLinearMap _
          (hamiltonianDens d lam U 0)) t v w
      = finiteModeInteractingTwoPoint
        (Module.End.toContinuousLinearMap _
          (freeHamiltonian d lam)) t v w := by
  rw [hamiltonianDens_zero]

/-- **Ceiling card Rung 2b** (declaration 5, definition):
symmetrized evolved two-point exact, zero-time and `g=0`
recoveries. Individual phase formula not claimed; gap owned
elsewhere cited; no QFT contact. NO CLAIM; dials 1/4, move 0. -/
def FiniteModeInteractingTwoPointCeiling : Prop := True

end ThetLogos
