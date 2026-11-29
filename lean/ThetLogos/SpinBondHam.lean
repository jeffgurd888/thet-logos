import Mathlib.Tactic
import ThetLogos.SpinBondSpectrum

/-!
# ThetLogos.SpinBondHam — SPIN-2b: `S₁·S₂` and `H = J • (S₁·S₂)`

The Spin Bond line (charter:
`~/workspace/your_files/spin-bond-scoping-2026-11-29.md`).
The `1/4` scaling of SPIN-2a's bond spectrum gives the
`S₁ · S₂` spectrum (`+1/4` triplet, `-3/4` singlet), and the
further scaling by the INPUT parameter `J` gives the two-site
Hamiltonian's two levels. `J` is never derived: the sign cases
are bookkeeping on an input. For `J > 0` the least level is
the singlet's `-3J/4`, with the triplet level exactly `J`
above it; for `J < 0` the order inverts and the least level is
the triplet's `J/4`. Both levels are attained (SPIN-2a's
eigenvectors, rescaled), and every eigenvalue is one of the
two (confinement, inherited from `bond_eigenvalues`).

TIER: finite-model grade. NO CLAIM beyond the finite
statements of this line — in particular nothing about
magnetism or any physical system. TWO SITES ONLY. Dials 0/4.
-/

namespace ThetLogos.SpinBond

open Matrix
open scoped Kronecker

/-- `S₁ · S₂` on the singlet: eigenvalue `-3/4`. -/
theorem spinDot_mulVec_singlet :
    spinDot *ᵥ singlet = ((-3 : ℂ) / 4) • singlet := by
  unfold spinDot
  rw [Matrix.smul_mulVec, bond_mulVec_singlet, smul_smul]
  congr 1
  norm_num

/-- `S₁ · S₂` on the middle triplet vector: eigenvalue `1/4`. -/
theorem spinDot_mulVec_tripMid :
    spinDot *ᵥ tripMid = (1 / 4 : ℂ) • tripMid := by
  unfold spinDot
  rw [Matrix.smul_mulVec, bond_mulVec_tripMid]
  congr 1
  norm_num

/-- **Confinement for `S₁ · S₂`**: every eigenvalue on a
nonzero vector is `1/4` or `-3/4`. -/
theorem spinDot_eigenvalues (x : (Fin 2 × Fin 2) → ℂ) (μ : ℂ)
    (h : spinDot *ᵥ x = μ • x) (hx : x ≠ 0) :
    μ = 1 / 4 ∨ μ = (-3 : ℂ) / 4 := by
  have e : (4 : ℂ) • spinDot = bond := by
    unfold spinDot
    rw [smul_smul,
      show (4 : ℂ) * (4 : ℂ)⁻¹ = 1 by norm_num, one_smul]
  have hbond : bond *ᵥ x = (4 * μ) • x := by
    calc bond *ᵥ x = ((4 : ℂ) • spinDot) *ᵥ x := by rw [e]
      _ = (4 : ℂ) • (spinDot *ᵥ x) := by rw [Matrix.smul_mulVec]
      _ = (4 : ℂ) • (μ • x) := by rw [h]
      _ = (4 * μ) • x := by rw [smul_smul]
  rcases bond_eigenvalues x (4 * μ) hbond hx with h4 | h4
  · left
    rw [eq_div_iff (by norm_num : (4 : ℂ) ≠ 0), mul_comm]
    exact h4
  · right
    rw [eq_div_iff (by norm_num : (4 : ℂ) ≠ 0), mul_comm]
    exact h4

/-- `H = J • (S₁ · S₂)` on the singlet: level `-3J/4`
(`J` an input). -/
theorem ham_mulVec_singlet (J : ℝ) :
    ham J *ᵥ singlet = (-3 * (J : ℂ) / 4) • singlet := by
  unfold ham
  rw [Matrix.smul_mulVec, spinDot_mulVec_singlet, smul_smul]
  congr 1
  ring

/-- `H = J • (S₁ · S₂)` on the middle triplet vector: level
`J/4` (`J` an input). Both levels of `H` are therefore
attained. -/
theorem ham_mulVec_tripMid (J : ℝ) :
    ham J *ᵥ tripMid = ((J : ℂ) / 4) • tripMid := by
  unfold ham
  rw [Matrix.smul_mulVec, spinDot_mulVec_tripMid, smul_smul]
  congr 1
  ring

/-- **Confinement for `H`**: every eigenvalue of `ham J` on a
nonzero vector is `(J : ℂ)/4` or `-3(J : ℂ)/4`. -/
theorem ham_eigenvalues (J : ℝ) (x : (Fin 2 × Fin 2) → ℂ)
    (μ : ℂ) (h : ham J *ᵥ x = μ • x) (hx : x ≠ 0) :
    μ = (J : ℂ) / 4 ∨ μ = -3 * (J : ℂ) / 4 := by
  by_cases hJ : J = 0
  · subst hJ
    have h0 : μ • x = 0 := by
      have hz : ham (0 : ℝ) *ᵥ x = 0 := by
        unfold ham
        simp
      rw [h] at hz
      exact hz
    have hμ : μ = 0 := by
      rcases smul_eq_zero.mp h0 with hμ | hx0
      · exact hμ
      · exact absurd hx0 hx
    left
    rw [hμ]
    simp
  · have hJ' : (J : ℂ) ≠ 0 := by
      exact_mod_cast hJ
    have hsd : spinDot *ᵥ x = ((J : ℂ)⁻¹ * μ) • x := by
      have e : spinDot *ᵥ x = (J : ℂ)⁻¹ • (ham J *ᵥ x) := by
        unfold ham
        rw [Matrix.smul_mulVec, smul_smul,
          inv_mul_cancel₀ hJ', one_smul]
      rw [e, h, smul_smul]
    rcases spinDot_eigenvalues x _ hsd hx with h1 | h1
    · left
      have hμ : μ = (J : ℂ) * ((J : ℂ)⁻¹ * μ) :=
        (mul_inv_cancel_left₀ hJ' μ).symm
      rw [hμ, h1]
      ring
    · right
      have hμ : μ = (J : ℂ) * ((J : ℂ)⁻¹ * μ) :=
        (mul_inv_cancel_left₀ hJ' μ).symm
      rw [hμ, h1]
      ring

/-- For `J > 0`: every real eigenvalue of `ham J` is at least
the singlet level `-3J/4`, is one of the two levels, and the
two levels differ by exactly `J` (the gap). -/
theorem ham_levels_J_pos {J : ℝ} (hJ : 0 < J) {r : ℝ}
    {x : (Fin 2 × Fin 2) → ℂ} (hx : x ≠ 0)
    (h : ham J *ᵥ x = (r : ℂ) • x) :
    -3 * J / 4 ≤ r ∧ (r = -3 * J / 4 ∨ r = J / 4)
      ∧ J / 4 = -3 * J / 4 + J := by
  rcases ham_eigenvalues J x (r : ℂ) h hx with hμ | hμ
  · have hr : r = J / 4 := by
      have hcast : ((J / 4 : ℝ) : ℂ) = (J : ℂ) / 4 := by push_cast; ring
      rw [← hcast] at hμ
      exact_mod_cast hμ
    refine ⟨by linarith [hJ], Or.inr hr, by ring⟩
  · have hr : r = -3 * J / 4 := by
      have hcast : ((-3 * J / 4 : ℝ) : ℂ) = -3 * (J : ℂ) / 4 := by
        push_cast; ring
      rw [← hcast] at hμ
      exact_mod_cast hμ
    refine ⟨by linarith [hJ], Or.inl hr, by ring⟩

/-- For `J < 0`: the order inverts — every real eigenvalue of
`ham J` is at least the triplet level `J/4`, and is one of the
two levels, which still differ by exactly `J` (signed). -/
theorem ham_levels_J_neg {J : ℝ} (hJ : J < 0) {r : ℝ}
    {x : (Fin 2 × Fin 2) → ℂ} (hx : x ≠ 0)
    (h : ham J *ᵥ x = (r : ℂ) • x) :
    J / 4 ≤ r ∧ (r = -3 * J / 4 ∨ r = J / 4)
      ∧ J / 4 = -3 * J / 4 + J := by
  rcases ham_eigenvalues J x (r : ℂ) h hx with hμ | hμ
  · have hr : r = J / 4 := by
      have hcast : ((J / 4 : ℝ) : ℂ) = (J : ℂ) / 4 := by push_cast; ring
      rw [← hcast] at hμ
      exact_mod_cast hμ
    refine ⟨by linarith [hJ], Or.inr hr, by ring⟩
  · have hr : r = -3 * J / 4 := by
      have hcast : ((-3 * J / 4 : ℝ) : ℂ) = -3 * (J : ℂ) / 4 := by
        push_cast; ring
      rw [← hcast] at hμ
      exact_mod_cast hμ
    refine ⟨by linarith [hJ], Or.inl hr, by ring⟩

end ThetLogos.SpinBond
