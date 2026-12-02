import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import ThetLogos.TSTDensityRealizationPin
import ThetLogos.TSTCollapseNoTime

/-!
# ThetLogos.TSTDensityRealizationProofs — Bridge 1, Brick B1.2: the realization laws proved

**Classification: T5 — foundational research specification.
NO CLAIM.** This module proves the three laws pinned in
`ThetLogos.TSTDensityRealizationPin` (Brick B1.1) for the general
finite seat, and computes the exam seat explicitly.
Grade: lane-grade bank only. Dial effect: NONE. Dials 0/4.

## What is proved here

For every B0 `ChargeSeparatedState` `S` with finite carrier:

* `coherence_entry` — the A–B coherence entry of `densityOp S`
  is `(1/2 : ℂ)`, the value the equal-weight definition forces;
* `density_trace` — `(densityOp S).trace = 1`;
* `quadForm_nonneg` — positivity in the pinned quadratic form;
* `realization_laws` — the three together: `RealizationLaws S`
  holds for every finite seat. **Bridge 1's derivation test is
  met at this seat**: the realization is one rule, a function of
  the seat's fields alone; no per-state choice appears anywhere
  in the proofs. K-BRIDGE1-FIAT does NOT fire.

And for the exam seat (`examState`, Fin 2, from the Q2′ exam):

* `exam_psiVec` — every component of `psiVec examState` is the
  scalar `((√2)⁻¹ : ℂ)`;
* `exam_densityOp` — every entry of `densityOp examState` is
  `(1/2 : ℂ)`: the realized exam state is the maximally coherent
  2×2 density operator with all entries 1/2.

## Kills armed on the face

* **K-BRIDGE1-FIAT** — stays armed for any FUTURE seat shape:
  this module discharges the finite pure-state seat only. A seat
  whose realization needs a per-state choice is a different,
  still-armed question.
* **K-Q2-BUILT-IN** — stays armed (Zero's Q1′ safeguard).
* **K-TST-MATTER** — stays armed (charter §6).

Nothing here touches Bridge 2 (no generator is assigned) or
Bridge 3 (no flow is defined). The coherence proved here is the
object those bridges must act on.
-/

namespace ThetLogos.TSTDensityRealization

open ThetLogos.ThermalStringB0
open ThetLogos.TSTCollapseTime

open scoped Matrix

section GeneralSeat

variable {ι : Type} (S : ChargeSeparatedState ι)
  [Fintype S.carrier] [DecidableEq S.carrier]

/-- The two designated points of a charge-separated state are
distinct: they carry distinct sectors (`sectors_distinct`), and
equal points would carry equal sectors. A seat fact, derived
from the fields alone. -/
theorem pointA_ne_pointB : S.pointA ≠ S.pointB := by
  intro h
  apply S.sectors_distinct
  rw [h]

/-- The scalar identity the whole brick turns on:
`((√2)⁻¹ : ℂ)` times its conjugate is `(1/2 : ℂ)`. -/
theorem scalar_mul_star : ((Real.sqrt 2)⁻¹ : ℂ) * star ((Real.sqrt 2)⁻¹ : ℂ)
    = (1 / 2 : ℂ) := by
  have hcast : ((Real.sqrt 2)⁻¹ : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv]
  have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [hcast, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, h]
  norm_num

/-- `psiVec` at `pointA`: the basis vector at `pointA`
contributes `1`, the one at `pointB` contributes `0` (the points
are distinct), so the value is the bare scalar. -/
theorem psiVec_pointA : psiVec S S.pointA = ((Real.sqrt 2)⁻¹ : ℂ) := by
  have hne : S.pointA ≠ S.pointB := pointA_ne_pointB S
  simp [psiVec, basisVec, Pi.single_eq_same, Pi.single_eq_of_ne hne]

/-- `psiVec` at `pointB`: symmetric to `pointA`. -/
theorem psiVec_pointB : psiVec S S.pointB = ((Real.sqrt 2)⁻¹ : ℂ) := by
  have hne : S.pointA ≠ S.pointB := pointA_ne_pointB S
  simp [psiVec, basisVec, Pi.single_eq_same,
    Pi.single_eq_of_ne (Ne.symm hne)]

/-- **Law (c) — the A–B coherence entry.** `densityOp S` at
`(pointA, pointB)` is `(1/2 : ℂ)`: the product of the two forced
components. Nothing was tuned — the value is read off the
equal-weight definition. -/
theorem coherence_entry :
    densityOp S S.pointA S.pointB = (1 / 2 : ℂ) := by
  rw [densityOp, psiVec_pointA, psiVec_pointB, scalar_mul_star]

/-- **Law (b) — the trace is `1`.** The diagonal summand
`psiVec S i * star (psiVec S i)` is `1/2` at each designated
point and `0` everywhere else; the sum over the carrier is
`1/2 + 1/2 = 1`. -/
theorem density_trace : (densityOp S).trace = 1 := by
  have hne : S.pointA ≠ S.pointB := pointA_ne_pointB S
  have hdiag : ∀ i : S.carrier,
      densityOp S i i = if i ∈ ({S.pointA, S.pointB} : Finset S.carrier)
        then (1 / 2 : ℂ) else 0 := by
    intro i
    by_cases hi : i ∈ ({S.pointA, S.pointB} : Finset S.carrier)
    · rw [if_pos hi]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · rw [densityOp, psiVec_pointA, scalar_mul_star]
      · rw [densityOp, psiVec_pointB, scalar_mul_star]
    · rw [if_neg hi]
      simp only [Finset.mem_insert, Finset.mem_singleton,
        not_or] at hi
      have hψ : psiVec S i = 0 := by
        simp [psiVec, basisVec, Pi.single_eq_of_ne hi.1,
          Pi.single_eq_of_ne hi.2]
      rw [densityOp, hψ]
      simp
  simp only [Matrix.trace, Matrix.diag]
  rw [Finset.sum_congr rfl (fun i _ => hdiag i)]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.sum_pair hne]
  norm_num

/-- **Law (a) — positivity in the pinned quadratic form.** For
every vector `v`, `star v ⬝ᵥ densityOp S *ᵥ v` collapses to
`star u * u` with `u = ∑ j, star (psiVec S j) * v j`, whose real
part is `‖u‖² ≥ 0`. The outer product is positive because it is
a square — no choice is involved. -/
theorem quadForm_nonneg (v : S.carrier → ℂ) :
    0 ≤ (star v ⬝ᵥ (densityOp S) *ᵥ v).re := by
  set u : ℂ := ∑ j, star (psiVec S j) * v j with hu
  have h1 : (densityOp S) *ᵥ v = fun i => psiVec S i * u := by
    funext i
    simp only [Matrix.mulVec, dotProduct, densityOp]
    rw [hu, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hstar : star u = ∑ i, psiVec S i * star (v i) := by
    rw [hu, star_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [star_mul, star_star, mul_comm]
  have hform : star v ⬝ᵥ (densityOp S) *ᵥ v = star u * u := by
    rw [h1]
    simp only [dotProduct]
    have hterm : ∀ i : S.carrier,
        (star v) i * (psiVec S i * u) = (psiVec S i * star (v i)) * u := by
      intro i
      rw [Pi.star_apply]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.sum_mul, ← hstar]
  have hnn : (star u * u).re = ‖u‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  rw [hform, hnn]
  positivity

/-- **The three laws together.** `RealizationLaws S` — pinned in
Brick B1.1 as a bare `Prop` — holds for every finite
charge-separated seat. Bridge 1's construction is thereby
discharged at this seat: ρ is a density operator (positive,
trace one) and its A–B coherence is the forced value `1/2`. -/
theorem realization_laws : RealizationLaws S :=
  ⟨quadForm_nonneg S, density_trace S, coherence_entry S⟩

end GeneralSeat

section ExamSeat

-- The exam carrier is `Fin 2` definitionally; TC cannot see
-- through the structure projection on its own, so the instances
-- are supplied locally, by definitional unfolding only.
local instance : Fintype examState.carrier :=
  inferInstanceAs (Fintype (Fin 2))

local instance : DecidableEq examState.carrier :=
  inferInstanceAs (DecidableEq (Fin 2))

/-- The exam state's `psiVec`: both components of the Fin 2
carrier are the bare scalar — the equal-weight sum over the two
distinct designated points `0` and `1`. -/
theorem exam_psiVec (i : Fin 2) :
    psiVec examState i = ((Real.sqrt 2)⁻¹ : ℂ) := by
  fin_cases i
  · exact psiVec_pointA examState
  · exact psiVec_pointB examState

/-- **The exam density operator, computed explicitly.** Every
entry of `densityOp examState` is `(1/2 : ℂ)`: the realized exam
state is the 2×2 operator with all entries `1/2` — the
maximally coherent pure state on the two designated points. -/
theorem exam_densityOp (i j : Fin 2) :
    densityOp examState i j = (1 / 2 : ℂ) := by
  show psiVec examState i * star (psiVec examState j) = (1 / 2 : ℂ)
  rw [exam_psiVec, exam_psiVec, scalar_mul_star]

end ExamSeat

end ThetLogos.TSTDensityRealization
