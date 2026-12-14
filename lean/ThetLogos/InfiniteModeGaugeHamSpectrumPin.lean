import Mathlib.Tactic
import ThetLogos.InfiniteModeLimitAlgebraPin

/-!
# InfiniteModeGaugeHamSpectrumPin — assembly seat

Ledger 271 census 17,192/901. NO CLAIM, dials 1/4, move 0.
Assembles three pieces on the ℓ² limit coefficients: a diagonal
unit-phase (U(1)-seat) gauge action, a diagonal Hamiltonian
energy form, and its basis spectrum seat. Gauge invariance of
mass and energy; a conditional gap lower bound IF every
eigenvalue is ≥ m (hypothesis, not derived); kill: a zero
eigenvalue gives a nonzero zero-energy mode, so no gap is
forced by assembly alone. Eigenvalues λ are seat data, not
derived from base data; no nonabelian gauge group, no
interacting Hamiltonian, no continuum spectrum, NOT the Clay
Yang–Mills mass gap. MT-CONT-1 proper remains open.
Duplicate check: no gaugePhase/diagHamEnergy in tree.
-/
namespace ThetLogos

/-- Diagonal unit-phase gauge action on mode coefficients. -/
def gaugePhase (u : ℕ → ℂ) (a : ℕ → ℂ) : ℕ → ℂ :=
  fun k => u k * a k

/-- Diagonal Hamiltonian energy form for eigenvalue seat `λ`. -/
noncomputable def diagHamEnergy (lam : ℕ → ℝ) (a : ℕ → ℂ) : ℝ :=
  ∑' k, lam k * ‖a k‖ ^ 2

/-- Diagonal Hamiltonian action. -/
def diagHamAction (lam : ℕ → ℝ) (a : ℕ → ℂ) : ℕ → ℂ :=
  fun k => (lam k : ℂ) * a k

theorem gaugePhase_mass (u a : ℕ → ℂ)
    (hu : ∀ k, ‖u k‖ = 1) (k : ℕ) :
    ‖gaugePhase u a k‖ ^ 2 = ‖a k‖ ^ 2 := by
  simp [gaugePhase, norm_mul, hu]

theorem diagHamEnergy_gaugePhase (u : ℕ → ℂ) (lam : ℕ → ℝ)
    (a : ℕ → ℂ) (hu : ∀ k, ‖u k‖ = 1) :
    diagHamEnergy lam (gaugePhase u a) = diagHamEnergy lam a := by
  apply tsum_congr
  intro k
  rw [gaugePhase_mass u a hu k]

theorem gaugePhase_comp (u v a : ℕ → ℂ) :
    gaugePhase u (gaugePhase v a)
      = gaugePhase (fun k => u k * v k) a := by
  funext k
  simp [gaugePhase, mul_assoc]

theorem diagHamEnergy_nonneg (lam : ℕ → ℝ) (a : ℕ → ℂ)
    (hlam : ∀ k, 0 ≤ lam k) :
    0 ≤ diagHamEnergy lam a := by
  apply tsum_nonneg
  intro k
  exact mul_nonneg (hlam k) (by positivity)

/-- Conditional gap bound: IF all eigenvalues ≥ m, energy
dominates m × mass. The hypothesis is the price; not derived. -/
theorem diagHamEnergy_gap_bound (lam : ℕ → ℝ) (a : ℕ → ℂ)
    {m : ℝ} (hm : ∀ k, m ≤ lam k)
    (hsm : Summable (fun k => ‖a k‖ ^ 2))
    (hsh : Summable (fun k => lam k * ‖a k‖ ^ 2)) :
    m * (∑' k, ‖a k‖ ^ 2) ≤ diagHamEnergy lam a := by
  rw [diagHamEnergy, ← Summable.tsum_mul_left m hsm]
  apply Summable.tsum_le_tsum _ (hsm.mul_left m) hsh
  intro k
  exact mul_le_mul_of_nonneg_right (hm k) (by positivity)

/-- Spectrum seat: basis mode j is an eigenvector, eigenvalue λ j. -/
theorem diagHamAction_single (lam : ℕ → ℝ) (j : ℕ) :
    diagHamAction lam (Pi.single j (1 : ℂ))
      = (lam j : ℂ) • Pi.single j (1 : ℂ) := by
  funext k
  by_cases h : k = j
  · subst h; simp [diagHamAction]
  · simp [diagHamAction, Pi.single_eq_of_ne h, Pi.single_eq_of_ne' h]

/-- Kill: zero eigenvalue ⇒ nonzero mode, zero energy; assembly
alone forces no gap. -/
theorem diagHamEnergy_zero_mode (lam : ℕ → ℝ)
    (h0 : lam 0 = 0) :
    diagHamEnergy lam ((Pi.single (0 : ℕ) (1 : ℂ) : ℕ → ℂ)) = 0
      ∧ (Pi.single (0 : ℕ) (1 : ℂ) : ℕ → ℂ) ≠ 0 := by
  constructor
  · rw [diagHamEnergy, tsum_eq_single 0]
    · simp [h0]
    · intro k hk
      simp [Pi.single_eq_of_ne hk]
  · simp

/-- Gauge action commutes with the diagonal Hamiltonian. -/
theorem gaugePhase_diagHamAction (u : ℕ → ℂ) (lam : ℕ → ℝ)
    (a : ℕ → ℂ) :
    gaugePhase u (diagHamAction lam a)
      = diagHamAction lam (gaugePhase u a) := by
  funext k
  simp [gaugePhase, diagHamAction, mul_assoc, mul_comm (u k)]

def InfiniteModeGaugeHamSpectrumCeiling : Prop := True
end ThetLogos
