import Mathlib.Tactic
import ThetLogos.InfiniteModeNonabelianInteractionPin

/-!
# InfiniteModeContinuumSpectrumUniformPin — next-no seat

Ledger 273 census 17,208/903. NO CLAIM, dials 1/4, move 0.
Replaces ledger-272/273 "no continuum spectrum / uniform
estimates open" at seat grade only: finite-mode truncations of
the diagonal Hamiltonian converge to the infinite-mode energy,
monotonically, with bounds uniform in the truncation seat N —
above IF eigenvalues are uniformly bounded, below (gap form)
IF eigenvalues are uniformly ≥ m. A limit of eigenvalues lies
in the closure of the spectrum seat (range λ), the continuum-
spectrum limit-point seat. Kills at same volume: unbounded
eigenvalues (λ k = k) admit NO uniform energy bound at unit
mass, and eigenvalues accumulating at 0 admit NO positive
uniform gap — uniformity is a hypothesis with a price, not
forced by assembly. λ is seat data, not derived; this is NOT
a continuum QFT spectrum, NOT uniform control of an interacting
theory, NOT the Clay Yang–Mills mass gap. MT-CONT-1 proper
remains open.
-/
namespace ThetLogos

open Filter Topology

/-- Finite-mode truncation of diagonal Hamiltonian energy. -/
noncomputable def truncHamEnergy (lam : ℕ → ℝ) (a : ℕ → ℂ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, lam k * ‖a k‖ ^ 2

theorem truncHamEnergy_nonneg (lam : ℕ → ℝ) (a : ℕ → ℂ)
    (hlam : ∀ k, 0 ≤ lam k) (N : ℕ) :
    0 ≤ truncHamEnergy lam a N := by
  apply Finset.sum_nonneg
  intro k _
  exact mul_nonneg (hlam k) (by positivity)

theorem truncHamEnergy_mono (lam : ℕ → ℝ) (a : ℕ → ℂ)
    (hlam : ∀ k, 0 ≤ lam k) {N M : ℕ} (h : N ≤ M) :
    truncHamEnergy lam a N ≤ truncHamEnergy lam a M := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    simp only [Finset.mem_range] at hk ⊢
    exact lt_of_lt_of_le hk h
  · intro k _ _
    exact mul_nonneg (hlam k) (by positivity)

/-- Uniform-in-N upper bound: IF λ ≤ C everywhere and mass is
summable, every truncation is ≤ C × total mass. -/
theorem truncHamEnergy_uniform_le (lam : ℕ → ℝ) (a : ℕ → ℂ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ k, lam k ≤ C)
    (hsm : Summable (fun k => ‖a k‖ ^ 2)) (N : ℕ) :
    truncHamEnergy lam a N ≤ C * (∑' k, ‖a k‖ ^ 2) := by
  calc truncHamEnergy lam a N
      ≤ ∑ k ∈ Finset.range N, C * ‖a k‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_mul_of_nonneg_right (hC k) (by positivity)
    _ ≤ ∑' k, C * ‖a k‖ ^ 2 :=
        Summable.sum_le_tsum _ (fun k _ =>
          mul_nonneg hC0 (by positivity)) (hsm.mul_left C)
    _ = C * (∑' k, ‖a k‖ ^ 2) := tsum_mul_left

/-- Uniform-in-N gap form: IF λ ≥ m everywhere, every
truncation dominates m × truncated mass, same m at every seat. -/
theorem truncHamEnergy_uniform_gap (lam : ℕ → ℝ) (a : ℕ → ℂ)
    {m : ℝ} (hm : ∀ k, m ≤ lam k) (N : ℕ) :
    m * (∑ k ∈ Finset.range N, ‖a k‖ ^ 2)
      ≤ truncHamEnergy lam a N := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_right (hm k) (by positivity)

/-- Truncations converge to the infinite-mode energy when the
energy series is summable: the continuum-seat limit exists. -/
theorem truncHamEnergy_tendsto (lam : ℕ → ℝ) (a : ℕ → ℂ)
    (hsh : Summable (fun k => lam k * ‖a k‖ ^ 2)) :
    Tendsto (truncHamEnergy lam a) atTop
      (𝓝 (diagHamEnergy lam a)) :=
  hsh.hasSum.tendsto_sum_nat

/-- Spectrum limit-point seat: a limit of eigenvalues lies in
the closure of the spectrum seat `Set.range lam`. -/
theorem spectrum_limit_mem_closure (lam : ℕ → ℝ) {L : ℝ}
    (h : Tendsto lam atTop (𝓝 L)) :
    L ∈ closure (Set.range lam) :=
  mem_closure_of_tendsto h (Filter.Eventually.of_forall
    (fun k => ⟨k, rfl⟩))

/-- Kill: unbounded eigenvalues admit no uniform bound — at
λ k = k, unit-mass single modes have energy k, unbounded. -/
theorem diagHamEnergy_unbounded_no_uniform :
    ¬ ∃ C : ℝ, ∀ k : ℕ,
      diagHamEnergy (fun j => (j : ℝ))
        (Pi.single k (1 : ℂ)) ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have h := hC k
  rw [diagHamEnergy, tsum_eq_single k] at h
  · simp at h
    linarith
  · intro j hj
    simp [Pi.single_eq_of_ne hj]

/-- Kill: eigenvalues accumulating at 0 admit no positive
uniform gap — for λ k = 1/(k+1), every m > 0 is beaten. -/
theorem spectrum_accum_zero_no_uniform_gap :
    ¬ ∃ m : ℝ, 0 < m ∧ ∀ k : ℕ, m ≤ 1 / (k + 1 : ℝ) := by
  rintro ⟨m, hm, hle⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / m)
  have h := hle k
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have : 1 / m < k + 1 := lt_trans hk (by
    exact_mod_cast Nat.lt_succ_self k)
  rw [div_lt_iff₀ hm] at this
  rw [le_div_iff₀ hk1] at h
  nlinarith

def InfiniteModeContinuumSpectrumUniformCeiling : Prop := True
end ThetLogos
