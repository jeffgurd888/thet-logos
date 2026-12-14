import Mathlib.Tactic
import ThetLogos.InfiniteModeLimitReconstructionPin

/-!
# InfiniteModeLimitAlgebraPin — MT-CONT limit algebra

Ledger 270 census 17,184/900. NO CLAIM, dials 1/4, move 0.
Reconstruction gave ℓ² ⇄ compatible bounded tower. This brick:
towers add/scale compatibly, coefficients follow, ℓ² inner
product is summable, conjugate-symmetric, positive on diagonal.
Kill: adding unbounded to itself stays unbounded/non-ℓ².
Compatibility hypothesized (MT-CONT-1 proper open). NOT
continuum/QFT/Wightman/Yang-Mills gap; no gauge/Hamiltonian/
spectrum/gap. Duplicate check: no addFamily/inner_tsum in tree.
-/
namespace ThetLogos
open Filter Topology

def addFamily (v w : ∀ e : ℕ, Fin e → ℂ) : ∀ e : ℕ, Fin e → ℂ :=
  fun e i => v e i + w e i

def smulFamily (c : ℂ) (v : ∀ e : ℕ, Fin e → ℂ) :
    ∀ e : ℕ, Fin e → ℂ := fun e i => c * v e i

theorem addFamily_compat (v w : ∀ e : ℕ, Fin e → ℂ)
    (hv : ∀ e (i : Fin e), v (e + 1) i.castSucc = v e i)
    (hw : ∀ e (i : Fin e), w (e + 1) i.castSucc = w e i) :
    ∀ e (i : Fin e),
      addFamily v w (e + 1) i.castSucc = addFamily v w e i := by
  intro e i; simp [addFamily, hv, hw]

theorem towerCoeff_addFamily (v w : ∀ e : ℕ, Fin e → ℂ) (k : ℕ) :
    towerCoeff (addFamily v w) k
      = towerCoeff v k + towerCoeff w k := rfl

theorem smulFamily_compat (c : ℂ) (v : ∀ e : ℕ, Fin e → ℂ)
    (hv : ∀ e (i : Fin e), v (e + 1) i.castSucc = v e i) :
    ∀ e (i : Fin e),
      smulFamily c v (e + 1) i.castSucc = smulFamily c v e i := by
  intro e i; simp [smulFamily, hv]

theorem towerCoeff_smulFamily (c : ℂ) (v : ∀ e : ℕ, Fin e → ℂ)
    (k : ℕ) :
    towerCoeff (smulFamily c v) k = c * towerCoeff v k := rfl

/-- ℓ² inner-product terms are summable. -/
theorem summable_inner_towerCoeff
    (v w : ∀ e : ℕ, Fin e → ℂ)
    (hv : ∀ e (i : Fin e), v (e + 1) i.castSucc = v e i)
    (hw : ∀ e (i : Fin e), w (e + 1) i.castSucc = w e i)
    {Bv Bw : ℝ}
    (hbv : ∀ e : ℕ, (∑ i, ‖v e i‖ ^ 2) ≤ Bv)
    (hbw : ∀ e : ℕ, (∑ i, ‖w e i‖ ^ 2) ≤ Bw) :
    Summable (fun k =>
      (starRingEnd ℂ) (towerCoeff v k) * towerCoeff w k) := by
  have hsv := (summable_towerCoeff_mass v hv hbv).1
  have hsw := (summable_towerCoeff_mass w hw hbw).1
  apply Summable.of_norm_bounded
    ((hsv.add hsw).div_const 2)
  intro k
  rw [norm_mul, Complex.norm_conj]
  have h := sq_nonneg (‖towerCoeff v k‖ - ‖towerCoeff w k‖)
  nlinarith [norm_nonneg (towerCoeff v k),
    norm_nonneg (towerCoeff w k)]

/-- Conjugate symmetry of the limit inner product. -/
theorem inner_tsum_conj_symm (a b : ℕ → ℂ) :
    (∑' k, (starRingEnd ℂ) (a k) * b k)
      = (starRingEnd ℂ)
          (∑' k, (starRingEnd ℂ) (b k) * a k) := by
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro k
  simp [mul_comm]

/-- Diagonal inner product is the nonnegative real mass. -/
theorem inner_tsum_self_eq_mass (a : ℕ → ℂ) :
    (∑' k, (starRingEnd ℂ) (a k) * a k)
      = ((∑' k, ‖a k‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro k
  rw [Complex.conj_mul' ]
  simp

/-- Kill: addition does not rescue unboundedness. -/
theorem addFamily_constOne_not_summable :
    ¬ Summable (fun k =>
      ‖towerCoeff (addFamily constOneFamily constOneFamily) k‖ ^ 2) := by
  have h : (fun k =>
      ‖towerCoeff (addFamily constOneFamily constOneFamily) k‖ ^ 2)
      = fun _ => (4 : ℝ) := by
    funext k
    simp [addFamily, towerCoeff, constOneFamily]
    norm_num
  rw [h]
  intro hs
  have h1 : (4 : ℝ) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero
  norm_num at h1

def InfiniteModeLimitAlgebraCeiling : Prop := True
end ThetLogos
