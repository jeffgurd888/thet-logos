import Mathlib.Tactic
import ThetLogos.InfiniteModeLimitVectorPin

/-!
# InfiniteModeLimitReconstructionPin — MT-CONT reconstruction

Ledger 269 census 17,177/899. NO CLAIM, dials 1/4, move 0.
LimitVector built ℓ² coefficients from compatible bounded tower.
This brick closes the loop both ways at infinite-mode grade:
every ℓ² sequence truncates to compatible bounded tower with
those coefficients; coefficients determine tower uniquely;
tail mass vanishes. Compatibility still hypothesized for
arbitrary towers (MT-CONT-1 proper open). NOT continuum/QFT/
Wightman/Yang-Mills gap; no gauge/Hamiltonian/spectrum.
Duplicate check: no truncFamily/reconstruction in tree.
-/
namespace ThetLogos
open Filter Topology
open scoped InnerProductSpace

/-- Truncation tower of a coefficient sequence. -/
def truncFamily (a : ℕ → ℂ) : ∀ e : ℕ, Fin e → ℂ :=
  fun _ i => a i.val

theorem truncFamily_compat (a : ℕ → ℂ) :
    ∀ e (i : Fin e),
      truncFamily a (e + 1) i.castSucc = truncFamily a e i :=
  fun _ _ => rfl

theorem towerCoeff_truncFamily (a : ℕ → ℂ) (k : ℕ) :
    towerCoeff (truncFamily a) k = a k := rfl

theorem truncFamily_mass_le_tsum (a : ℕ → ℂ)
    (ha : Summable (fun k => ‖a k‖ ^ 2)) (e : ℕ) :
    (∑ i, ‖truncFamily a e i‖ ^ 2)
      ≤ ∑' k, ‖a k‖ ^ 2 := by
  have h := mass_le_tsum_towerCoeff (truncFamily a)
    (truncFamily_compat a) (by simpa [towerCoeff_truncFamily] using ha) e
  simpa [towerCoeff_truncFamily] using h

/-- Reconstruction headline: ℓ² data gives tower whose
two-point tends to tsum inner product. -/
theorem truncFamily_twoPoint_tendsto_tsum (a b : ℕ → ℂ)
    (ha : Summable (fun k => ‖a k‖ ^ 2))
    (hb : Summable (fun k => ‖b k‖ ^ 2)) :
    Tendsto (fun e : ℕ =>
        ⟪fockVac e, finiteField (truncFamily a e)
          (finiteField (truncFamily b e) (fockVac e))⟫_ℂ)
      atTop (𝓝 (∑' k, (starRingEnd ℂ) (a k) * b k)) := by
  have h := compatible_twoPoint_tendsto_tsum
    (truncFamily a) (truncFamily b)
    (truncFamily_compat a) (truncFamily_compat b)
    (fun e => truncFamily_mass_le_tsum a ha e)
    (fun e => truncFamily_mass_le_tsum b hb e)
  simpa [towerCoeff_truncFamily] using h

/-- Uniqueness: compatible tower is its coefficients truncated. -/
theorem eq_truncFamily_towerCoeff (v : ∀ e : ℕ, Fin e → ℂ)
    (hcompat : ∀ e (i : Fin e), v (e + 1) i.castSucc = v e i) :
    v = truncFamily (towerCoeff v) := by
  funext e i
  exact towerCoeff_eq_of_compat v hcompat i.isLt

/-- Tail mass vanishes for ℓ² coefficients. -/
theorem tail_mass_tendsto_zero (a : ℕ → ℂ)
    (ha : Summable (fun k => ‖a k‖ ^ 2)) :
    Tendsto (fun e : ℕ =>
        (∑' k, ‖a k‖ ^ 2)
          - ∑ k ∈ Finset.range e, ‖a k‖ ^ 2)
      atTop (𝓝 0) := by
  have h := ha.hasSum.tendsto_sum_nat
  have : Tendsto (fun e : ℕ =>
        (∑' k, ‖a k‖ ^ 2)
          - ∑ k ∈ Finset.range e, ‖a k‖ ^ 2)
      atTop (𝓝 ((∑' k, ‖a k‖ ^ 2) - ∑' k, ‖a k‖ ^ 2)) :=
    tendsto_const_nhds.sub h
  simpa using this

/-- Kill: non-ℓ² constant sequence truncates compatibly but
mass unbounded — reconstruction boundedness needs ℓ². -/
theorem truncFamily_const_mass_unbounded :
    ¬ ∃ B : ℝ, ∀ e : ℕ,
      (∑ i, ‖truncFamily (fun _ => (1 : ℂ)) e i‖ ^ 2) ≤ B := by
  rintro ⟨B, hB⟩
  obtain ⟨e, he⟩ := exists_nat_gt B
  have h := hB e
  simp [truncFamily] at h
  linarith

def InfiniteModeLimitReconstructionCeiling : Prop := True
end ThetLogos
