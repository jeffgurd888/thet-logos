import Mathlib

/-!
# ThetLogos.SeventeenHarmonicSpectralPin — the 17th resonance harmonic
# in ACMD, level 2: certified mathematical consequences (the spectral face)

**Commission: fired by Zero 2026-12-31 20:16 EST, on the K-17 ruling
of the same evening. NO CLAIM. Dial-ineligible.**

Companion to `SeventeenHarmonicPin` (the finite core). This module
certifies the spectral face of the same chosen structure: the 17th
roots of unity, their mode orthogonality, and the end of Gauss's
cyclotomic tower, `ζ + ζ^16 = 2cos(2π/17)`. Level 2 only — 17 is an
input here, exactly as in the core module; K-17 (level 3, deriving
the modulus from the ACMD primitives) remains open. The governing
principle (Zero, 2026-12-31): *a number is an input until the theory
proves it is an output.*
-/

namespace ThetLogos.SeventeenHarmonicSpectralPin

open Finset

/-- The spectral seat: `ζ = exp(2πi/17)`, the primitive 17th root of unity. -/
noncomputable def zeta : ℂ := Complex.exp (2 * Real.pi * Complex.I / 17)

theorem zeta_prim : IsPrimitiveRoot zeta 17 :=
  Complex.isPrimitiveRoot_exp 17 (by norm_num)

theorem zeta_pow_17 : zeta ^ 17 = 1 := zeta_prim.pow_eq_one

/-- Mode orthogonality: in every nontrivial mode the 17th roots of
unity cancel exactly — the spectral shadow of the full-cycle walk. -/
theorem mode_orthogonality (m : ℕ) (hm : ¬ 17 ∣ m) :
    ∑ k ∈ Finset.range 17, (zeta ^ m) ^ k = 0 := by
  have h1 : (zeta ^ m) ^ 17 = 1 := by
    rw [← pow_mul, mul_comm m 17, pow_mul, zeta_pow_17, one_pow]
  have hne : zeta ^ m ≠ 1 := by
    rw [Ne, zeta_prim.pow_eq_one_iff_dvd]
    exact hm
  have hmul := geom_sum_mul (zeta ^ m) 17
  rw [h1, sub_self] at hmul
  rcases mul_eq_zero.mp hmul with h | h
  · exact h
  · exact absurd (sub_eq_zero.mp h) hne

/-- The end of Gauss's tower: `ζ + ζ^16 = 2cos(2π/17)`, reached from the
group structure by successive quadratic splits — the coupling product
that makes the 17-gon constructible. -/
theorem zeta_add_pow16 :
    zeta + zeta ^ 16 = 2 * Complex.cos (2 * Real.pi / 17) := by
  have hform : zeta = Complex.exp ((2 * Real.pi / 17 : ℝ) * Complex.I) := by
    rw [zeta]
    congr 1
    push_cast
    ring
  have hmul : zeta ^ 16 * zeta = 1 := by
    have h := zeta_pow_17
    rwa [show (17 : ℕ) = 16 + 1 from rfl, pow_succ] at h
  have hinv : zeta ^ 16 = zeta⁻¹ := eq_inv_of_mul_eq_one_left hmul
  have hnorm : ‖zeta‖ = 1 := by
    rw [hform]
    exact Complex.norm_exp_ofReal_mul_I _
  have hconj : zeta⁻¹ = (starRingEnd ℂ) zeta := Complex.inv_eq_conj hnorm
  have hcast : ((2 * Real.pi / 17 : ℝ) : ℂ) = (2 * Real.pi / 17 : ℂ) := by
    push_cast
    ring
  have hre : (zeta.re : ℂ) = Complex.cos (2 * Real.pi / 17) := by
    rw [hform, Complex.exp_ofReal_mul_I_re, ← hcast]
    exact Complex.ofReal_cos _
  rw [hinv, hconj, Complex.add_conj]
  push_cast
  rw [hre]

end ThetLogos.SeventeenHarmonicSpectralPin
