import Mathlib.Tactic
import ThetLogos.SpinBondSeat
import ThetLogos.TSTVertexFaces

/-!
# ThetLogos.SpinBondExchange — SPIN-1: the exchange identity

The Spin Bond line (charter:
`~/workspace/your_files/spin-bond-scoping-2026-11-29.md`).
This brick proves the load-bearing identity of the line,

> **Bond = 2P − I**,

BY COMPUTATION from the SPIN-B0 definitions: the bond is first
rewritten through the Q1′ face theorems (`E = σ₁`, `B = σ₂` —
themselves entry computations from the adjoint pair), and the
identity is then checked entry by entry on the two-site seat.
No eigenvalue and no spectral fact is inserted anywhere
upstream: the swap operator enters only through its SPIN-B0
entry formula. (K-SPIN-BUILT-IN assessment: see the lane
record — the derivation chain is definition-traced there.)

TIER: finite-model grade. NO CLAIM beyond the finite
statements of this line. TWO SITES ONLY. Dials 0/4.
-/

namespace ThetLogos.SpinBond

open Matrix
open scoped Kronecker

/-- The bond, read through the Q1′ face theorems: since the
derived faces compute to `E = σ₁` and `B = σ₂`, the bond is
`σ₁⊗σ₁ + σ₂⊗σ₂ + σ₃⊗σ₃` with every Pauli the q1p line's own. -/
theorem bond_eq_pauli :
    bond = ThetLogos.TSTVertex.pauli1 ⊗ₖ ThetLogos.TSTVertex.pauli1
      + ThetLogos.TSTVertex.pauli2 ⊗ₖ ThetLogos.TSTVertex.pauli2
      + ThetLogos.TSTVertex.pauli3 ⊗ₖ ThetLogos.TSTVertex.pauli3 := by
  unfold bond
  rw [ThetLogos.TSTVertex.E_eq, ThetLogos.TSTVertex.B_eq]

/-- **The exchange identity**: `Bond = 2 • P − I`, proved by
entry computation on the two-site seat (256 entries, each a
concrete complex arithmetic check). -/
theorem bond_eq : bond = 2 • swapM - 1 := by
  rw [bond_eq_pauli]
  ext ⟨i₁, i₂⟩ ⟨k₁, k₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases k₁ <;> fin_cases k₂ <;>
    simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, ThetLogos.TSTVertex.pauli1,
      ThetLogos.TSTVertex.pauli2, ThetLogos.TSTVertex.pauli3,
      swapM, Matrix.of_apply] <;>
    norm_num [Complex.ext_iff]

/-- The swap is an involution: `P * P = 1`. Proved by isolating
the single nonzero term of the entry sum — the intermediate
index forced to be the swapped row index. -/
theorem swapM_sq : swapM * swapM = 1 := by
  ext p q
  rw [Matrix.mul_apply, Finset.sum_eq_single (Prod.swap p)]
  · simp only [swapM, Matrix.of_apply, Prod.swap_swap, Matrix.one_apply]
    by_cases h : p = q <;> simp [h, eq_comm]
  · intro r _ hr
    simp only [swapM, Matrix.of_apply, hr, if_false, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The two lifts compose to the tensor product:
`(X ⊗ I) * (I ⊗ Y) = X ⊗ Y`. -/
theorem liftL_mul_liftR (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    liftL X * liftR Y = X ⊗ₖ Y := by
  simp only [liftL, liftR, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul]

/-- The two lifts compose in the other order:
`(I ⊗ X) * (Y ⊗ I) = Y ⊗ X`. -/
theorem liftR_mul_liftL (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    liftR X * liftL Y = Y ⊗ₖ X := by
  simp only [liftL, liftR, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul]

end ThetLogos.SpinBond
