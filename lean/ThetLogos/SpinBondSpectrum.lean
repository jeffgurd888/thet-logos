import Mathlib.Tactic
import ThetLogos.SpinBondExchange

/-!
# ThetLogos.SpinBondSpectrum — SPIN-2a: the bond's spectrum, I

The Spin Bond line (charter:
`~/workspace/your_files/spin-bond-scoping-2026-11-29.md`).
Everything in this brick is COMPUTED from the SPIN-B0
definitions through the SPIN-1 exchange identity
(`bond = 2 • swapM - 1`) and the swap's action on basis
vectors. The spectrum is read off the algebra: the swap's
eigenvalues on the seat are `±1` by its entry formula, the
identity `bond * bond = 3 - 2 • bond` follows from
`swapM * swapM = 1`, and the eigenvalue confinement
(`μ ∈ {1, -3}` for every eigenvector) is the polynomial
consequence `μ² + 2μ - 3 = 0`. No diagonalization is performed
and no eigenvalue is inserted (K-SPIN-BUILT-IN: the derivation
chain is definition-traced in the lane record).

TIER: finite-model grade. NO CLAIM beyond the finite
statements of this line. TWO SITES ONLY. Dials 0/4.
-/

namespace ThetLogos.SpinBond

open Matrix
open scoped Kronecker

/-- The swap acts on basis vectors by swapping the
configuration: `P *ᵥ e_p = e_{swap p}`, by entry computation. -/
theorem swapM_mulVec_basisVec (p : Fin 2 × Fin 2) :
    swapM *ᵥ basisVec p = basisVec (Prod.swap p) := by
  obtain ⟨p₁, p₂⟩ := p
  funext ⟨q₁, q₂⟩
  fin_cases p₁ <;> fin_cases p₂ <;> fin_cases q₁ <;> fin_cases q₂ <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, swapM, basisVec, Matrix.of_apply]

/-- The swap negates the singlet: `P *ᵥ s = -s` (the singlet is
the antisymmetric vector of the seat). -/
theorem swapM_mulVec_singlet : swapM *ᵥ singlet = -singlet := by
  have h1 : swapM *ᵥ basisVec (0, 1) = basisVec (1, 0) :=
    swapM_mulVec_basisVec (0, 1)
  have h2 : swapM *ᵥ basisVec (1, 0) = basisVec (0, 1) :=
    swapM_mulVec_basisVec (1, 0)
  simp only [singlet, Matrix.mulVec_sub, h1, h2]
  exact (neg_sub _ _).symm

/-- The swap fixes the middle triplet vector:
`P *ᵥ (e₀₁ + e₁₀) = e₀₁ + e₁₀` (it is symmetric). -/
theorem swapM_mulVec_tripMid : swapM *ᵥ tripMid = tripMid := by
  have h1 : swapM *ᵥ basisVec (0, 1) = basisVec (1, 0) :=
    swapM_mulVec_basisVec (0, 1)
  have h2 : swapM *ᵥ basisVec (1, 0) = basisVec (0, 1) :=
    swapM_mulVec_basisVec (1, 0)
  simp only [tripMid, Matrix.mulVec_add, h1, h2]
  exact add_comm _ _

/-- The bond's characteristic relation on this seat:
`bond * bond = 3 • 1 - 2 • bond`, from `bond = 2P - 1` and
`P * P = 1` by pure algebra. -/
theorem bond_sq :
    bond * bond = (3 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      - (2 : ℂ) • bond := by
  rw [bond_eq]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, smul_smul,
    swapM_sq, smul_sub, sub_smul]
  module

/-- The singlet is a bond eigenvector with eigenvalue `-3`:
`bond *ᵥ s = -3 • s`, from the exchange identity and the
swap's negation of the singlet. -/
theorem bond_mulVec_singlet :
    bond *ᵥ singlet = (-3 : ℂ) • singlet := by
  rw [bond_eq, Matrix.sub_mulVec, Matrix.smul_mulVec,
    swapM_mulVec_singlet, Matrix.one_mulVec]
  module

/-- The middle triplet vector is a bond eigenvector with
eigenvalue `+1`. -/
theorem bond_mulVec_tripMid : bond *ᵥ tripMid = tripMid := by
  rw [bond_eq, Matrix.sub_mulVec, Matrix.smul_mulVec,
    swapM_mulVec_tripMid, Matrix.one_mulVec]
  module

/-- The `e₀₀` triplet vector is a bond eigenvector with
eigenvalue `+1`. -/
theorem bond_mulVec_basisVec00 :
    bond *ᵥ basisVec (0, 0) = basisVec (0, 0) := by
  have h : swapM *ᵥ basisVec (0, 0) = basisVec (0, 0) :=
    swapM_mulVec_basisVec (0, 0)
  rw [bond_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, h,
    Matrix.one_mulVec]
  module

/-- The `e₁₁` triplet vector is a bond eigenvector with
eigenvalue `+1`. -/
theorem bond_mulVec_basisVec11 :
    bond *ᵥ basisVec (1, 1) = basisVec (1, 1) := by
  have h : swapM *ᵥ basisVec (1, 1) = basisVec (1, 1) :=
    swapM_mulVec_basisVec (1, 1)
  rw [bond_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, h,
    Matrix.one_mulVec]
  module

/-- **Eigenvalue confinement**: every eigenvalue of the bond
on a nonzero vector is `1` or `-3`. Computed from
`bond * bond = 3 - 2 • bond`: an eigenvalue `μ` satisfies
`μ² = 3 - 2μ`, i.e. `(μ - 1)(μ + 3) = 0`. -/
theorem bond_eigenvalues (x : (Fin 2 × Fin 2) → ℂ) (μ : ℂ)
    (h : bond *ᵥ x = μ • x) (hx : x ≠ 0) : μ = 1 ∨ μ = -3 := by
  have h2 : bond *ᵥ (bond *ᵥ x) = (μ * μ) • x := by
    rw [h, Matrix.mulVec_smul, h, smul_smul]
  have h3 : bond *ᵥ (bond *ᵥ x) = (3 : ℂ) • x - (2 * μ) • x := by
    rw [Matrix.mulVec_mulVec, bond_sq, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, h, ← smul_smul]
  have hμ : μ * μ = 3 - 2 * μ := by
    have heq : (μ * μ) • x = (3 - 2 * μ) • x := by
      rw [← h2, h3, sub_smul]
    have h0 : (μ * μ - (3 - 2 * μ)) • x = 0 := by
      rw [sub_smul, heq, sub_self]
    rcases smul_eq_zero.mp h0 with hscalar | hx0
    · exact eq_of_sub_eq_zero hscalar
    · exact absurd hx0 hx
  have hfact : (μ - 1) * (μ + 3) = 0 := by
    linear_combination hμ
  rcases mul_eq_zero.mp hfact with h1 | h2
  · left
    exact eq_of_sub_eq_zero h1
  · right
    exact eq_neg_of_add_eq_zero_left h2

end ThetLogos.SpinBond
