import Mathlib.Tactic
import ThetLogos.SpinBondHam

/-!
# ThetLogos.SpinBondEntangle — SPIN-3: the singlet's overlap certificate

The Spin Bond line (charter:
`~/workspace/your_files/spin-bond-scoping-2026-11-29.md`).
The CHEAP OVERLAP FORM only (the partial-trace form is not
authorized in this run): the normalized singlet
`s = (e₀₁ − e₁₀)/√2` has self-overlap `1`, while its overlap
with every product vector `v ⊗ w` of unit-norm factors obeys
`|⟨s, v ⊗ w⟩|² ≤ 1/2`. A product state therefore cannot equal
the singlet — a finite, partial-trace-free certificate that
the SPIN-2 ground vector of the antiferromagnetic bond is not
a product state. The bound is the two-dimensional Lagrange
identity (the deficit is exactly `|⟨v, w⟩|² ≥ 0`).

TIER: finite-model grade. NO CLAIM beyond the finite
statements of this line. TWO SITES ONLY. Dials 0/4.
-/

namespace ThetLogos.SpinBond

open Matrix
open scoped Kronecker

/-- A product vector on the two-site seat:
`(v ⊗ w) (i, j) = v i * w j`. -/
def prodVec (v w : Fin 2 → ℂ) : (Fin 2 × Fin 2) → ℂ :=
  fun p => v p.1 * w p.2

/-- The inner product of seat vectors, linear in the second
argument: `⟨x, y⟩ = Σ_p conj (x p) * y p`. -/
noncomputable def innerProd (x y : (Fin 2 × Fin 2) → ℂ) : ℂ :=
  ∑ p, (starRingEnd ℂ) (x p) * y p

/-- The normalized singlet `(e₀₁ − e₁₀)/√2` — the scalar is
the real number `(√2)⁻¹`, cast to the seat. -/
noncomputable def singletN : (Fin 2 × Fin 2) → ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • singlet

/-- Value of the normalized singlet at `(0, 0)`: `0`. -/
theorem singletN_apply_00 : singletN (0, 0) = 0 := by
  simp [singletN, singlet, basisVec]

/-- Value of the normalized singlet at `(0, 1)`: `(√2)⁻¹`. -/
theorem singletN_apply_01 :
    singletN (0, 1) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  simp [singletN, singlet, basisVec, Pi.smul_apply, smul_eq_mul]

/-- Value of the normalized singlet at `(1, 0)`: `-(√2)⁻¹`. -/
theorem singletN_apply_10 :
    singletN (1, 0) = -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  simp [singletN, singlet, basisVec, Pi.smul_apply, smul_eq_mul]

/-- Value of the normalized singlet at `(1, 1)`: `0`. -/
theorem singletN_apply_11 : singletN (1, 1) = 0 := by
  simp [singletN, singlet, basisVec]

/-- The normalized singlet has self-overlap `1`:
`⟨s, s⟩ = 1/2 + 1/2 = 1`, by entry computation. -/
theorem innerProd_singletN_self : innerProd singletN singletN = 1 := by
  have hcast : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  unfold innerProd
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, singletN_apply_00, singletN_apply_01,
    singletN_apply_10, singletN_apply_11, map_neg, map_zero,
    Complex.conj_ofReal, neg_mul_neg, hcast]
  norm_num

/-- The overlap formula: `⟨s, v ⊗ w⟩ = (√2)⁻¹ (v₀w₁ − v₁w₀)`,
by entry computation — only the `(0,1)` and `(1,0)` seat
configurations contribute. -/
theorem innerProd_singletN_prodVec (v w : Fin 2 → ℂ) :
    innerProd singletN (prodVec v w)
      = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (v 0 * w 1 - v 1 * w 0) := by
  unfold innerProd
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, singletN_apply_00, singletN_apply_01,
    singletN_apply_10, singletN_apply_11, prodVec, map_neg, map_zero,
    Complex.conj_ofReal]
  ring

/-- The two-dimensional Lagrange identity:
`|v₀w₁ − v₁w₀|² + |⟨v, w⟩|² = (|v₀|² + |v₁|²)(|w₀|² + |w₁|²)`,
by expansion into real and imaginary parts. -/
theorem lagrange_fin2 (v w : Fin 2 → ℂ) :
    Complex.normSq (v 0 * w 1 - v 1 * w 0)
      + Complex.normSq ((starRingEnd ℂ) (v 0) * w 0
        + (starRingEnd ℂ) (v 1) * w 1)
    = (Complex.normSq (v 0) + Complex.normSq (v 1))
      * (Complex.normSq (w 0) + Complex.normSq (w 1)) := by
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- **The overlap certificate**: for unit-norm factors `v`,
`w`, the normalized singlet's overlap with the product vector
`v ⊗ w` obeys `|⟨s, v ⊗ w⟩|² ≤ 1/2` — while `⟨s, s⟩ = 1`
(`innerProd_singletN_self`). The singlet is therefore not a
product state. -/
theorem overlap_bound (v w : Fin 2 → ℂ)
    (hv : Complex.normSq (v 0) + Complex.normSq (v 1) = 1)
    (hw : Complex.normSq (w 0) + Complex.normSq (w 1) = 1) :
    Complex.normSq (innerProd singletN (prodVec v w)) ≤ 1 / 2 := by
  have hcast : Complex.normSq (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [Complex.normSq_ofReal, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hle : Complex.normSq (v 0 * w 1 - v 1 * w 0) ≤ 1 := by
    have hlag := lagrange_fin2 v w
    have hnn : 0 ≤ Complex.normSq ((starRingEnd ℂ) (v 0) * w 0
      + (starRingEnd ℂ) (v 1) * w 1) := Complex.normSq_nonneg _
    have hstep : Complex.normSq (v 0 * w 1 - v 1 * w 0)
        ≤ (Complex.normSq (v 0) + Complex.normSq (v 1))
          * (Complex.normSq (w 0) + Complex.normSq (w 1)) := by
      linarith [hlag, hnn]
    rwa [hv, hw, mul_one] at hstep
  rw [innerProd_singletN_prodVec, Complex.normSq_mul, hcast]
  have hfin := mul_le_mul_of_nonneg_left hle
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rwa [mul_one] at hfin

end ThetLogos.SpinBond
