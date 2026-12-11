import Mathlib.Tactic
import Mathlib.Analysis.Normed.Algebra.Exponential
import ThetLogos.FiniteFieldPin
import ThetLogos.FermionicInteraction

/-!
# ThetLogos.FiniteModeFieldDynamicsPin — Rung 2a, finite-mode dynamics

Zero order 2026-12-11 "fire it", scope Rung 2. Heisenberg-picture
evolution of the Rung-1 finite-mode field under a finite-mode
Hamiltonian `H` (input data; instance seat `hamiltonianDens`).

**MT-IF-1 carded:** Heisenberg vs Schrödinger picture is a stated
convention (definition below), not discovered. Coupling inside
`H` is chosen data. Finite-mode in every name; NOT interacting
QFT, no continuum, no gauge/Yang–Mills/SM contact (CONTACT).

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0.**
-/

namespace ThetLogos

open scoped InnerProductSpace

variable {d : ℕ}

/-- **Finite-mode Heisenberg field** (declaration 1, definition,
MT-IF-1 convention): `ψ_H(t,v) = exp(itH) ψ(v) exp(-itH)` as
operators on finite-mode Fock space. -/
noncomputable def finiteModeFieldHeisenberg
    (H : FermionicFock d →L[ℂ] FermionicFock d) (t : ℝ)
    (v : Fin d → ℂ) : FermionicFock d →L[ℂ] FermionicFock d :=
  NormedSpace.exp ((t : ℂ) • (Complex.I • H))
    * Module.End.toContinuousLinearMap _ (finiteField v)
    * NormedSpace.exp (-((t : ℂ) • (Complex.I • H)))

/-- **Zero time** (declaration 2): `ψ_H(0,v) = ψ(v)`. -/
theorem finiteModeFieldHeisenberg_zero
    (H : FermionicFock d →L[ℂ] FermionicFock d) (v : Fin d → ℂ) :
    finiteModeFieldHeisenberg H 0 v
      = Module.End.toContinuousLinearMap _ (finiteField v) := by
  letI : NormedAlgebra ℚ (FermionicFock d →L[ℂ] FermionicFock d) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  unfold finiteModeFieldHeisenberg
  have hz : (((0 : ℝ) : ℂ) • Complex.I • H) = 0 := by
    rw [smul_smul]; simp only [Complex.ofReal_zero, zero_mul]; exact zero_smul ℂ H
  rw [hz]
  simp [NormedSpace.exp_zero]

/-- **Additivity preserved** (declaration 3):
`ψ_H(t,v+w) = ψ_H(t,v) + ψ_H(t,w)` (Rung-1 additivity cited). -/
theorem finiteModeFieldHeisenberg_add
    (H : FermionicFock d →L[ℂ] FermionicFock d) (t : ℝ) (v w : Fin d → ℂ) :
    finiteModeFieldHeisenberg H t (v + w)
      = finiteModeFieldHeisenberg H t v
        + finiteModeFieldHeisenberg H t w := by
  unfold finiteModeFieldHeisenberg
  rw [finiteField_add, map_add, mul_add, add_mul]

/-- **CAR preserved under finite-mode dynamics** (declaration 4):
anticommutator of evolved fields equals Rung-1 scalar, for any
finite-mode `H` (conjugation algebra; exp inverse from Mathlib,
Rung-1 CAR cited). -/
theorem finiteModeFieldHeisenberg_anticomm
    (H : FermionicFock d →L[ℂ] FermionicFock d) (t : ℝ) (v w : Fin d → ℂ) :
    finiteModeFieldHeisenberg H t v * finiteModeFieldHeisenberg H t w
      + finiteModeFieldHeisenberg H t w
        * finiteModeFieldHeisenberg H t v
      = (∑ i, (v i * (starRingEnd ℂ) (w i)
          + (starRingEnd ℂ) (v i) * w i))
        • (1 : FermionicFock d →L[ℂ] FermionicFock d) := by
  letI : NormedAlgebra ℚ (FermionicFock d →L[ℂ] FermionicFock d) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  set U := NormedSpace.exp ((t : ℂ) • (Complex.I • H)) with hU
  set Ui := NormedSpace.exp (-((t : ℂ) • (Complex.I • H))) with hUi
  have hmul : Ui * U = 1 := by
    rw [hU, hUi, ← NormedSpace.exp_add_of_commute]
    · simp
    · exact (Commute.refl ((t : ℂ) • (Complex.I • H))).neg_left
  have hmul' : U * Ui = 1 := by
    rw [hU, hUi, ← NormedSpace.exp_add_of_commute]
    · simp
    · exact (Commute.refl ((t : ℂ) • (Complex.I • H))).neg_right
  unfold finiteModeFieldHeisenberg
  rw [← hU, ← hUi]
  have key : ∀ A B : FermionicFock d →L[ℂ] FermionicFock d,
      (U * A * Ui) * (U * B * Ui) = U * (A * B) * Ui := by
    intro A B
    calc (U * A * Ui) * (U * B * Ui)
        = U * A * (Ui * U) * B * Ui := by noncomm_ring
      _ = U * (A * B) * Ui := by rw [hmul]; noncomm_ring
  rw [key, key, ← map_mul, ← map_mul]
  have hgroup : U * (Module.End.toContinuousLinearMap _
        (finiteField v * finiteField w)) * Ui
      + U * (Module.End.toContinuousLinearMap _
        (finiteField w * finiteField v)) * Ui
      = U * (Module.End.toContinuousLinearMap _
        (finiteField v * finiteField w + finiteField w * finiteField v))
        * Ui := by
    rw [map_add]; noncomm_ring
  rw [hgroup, finiteField_anticomm, map_smul, map_one]
  simp only [Algebra.smul_def, mul_one]
  rw [← Algebra.commutes, mul_assoc, hmul', mul_one,
    Algebra.algebraMap_eq_smul_one]

/-- **Ceiling card Rung 2a** (declaration 5, definition):
finite-mode Heisenberg convention carded MT-IF-1, zero-time,
additivity, CAR preservation. No derivative claim, no unitarity
claim, no QFT contact. NO CLAIM; dials 1/4, move 0. -/
def FiniteModeFieldDynamicsCeiling : Prop := True

end ThetLogos
