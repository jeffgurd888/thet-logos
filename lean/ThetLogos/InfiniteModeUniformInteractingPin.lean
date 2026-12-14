import Mathlib.Tactic
import ThetLogos.InfiniteModeContinuumSpectrumUniformPin

/-!
# InfiniteModeUniformInteractingPin — MT-CONT-3 next-no seat

Ledger 276 census 17,232/906. NO CLAIM, dials 1/4, move 0.
Replaces "no uniform control of the interacting theory" at
seat grade only: the two-mode coupling is bounded by
|g|/2 × ℓ² mass, so IF eigenvalues lie in [m, C] the
interacting energy lies between (m - |g|/2) × mass and
(C + |g|/2) × mass, uniformly in the state; a family with
uniformly bounded mass and coupling is uniformly bounded at
every seat; truncations including the coupled modes converge
to the interacting energy. Kills at same volume: coupling
past the threshold destroys positivity (λ ≡ 1, g = -3 gives
energy -1 at mass 2), and there is NO bound uniform in the
coupling itself. g, λ are seat data, not derived; this is
NOT uniform control of a continuum interacting QFT, NOT a
spectrum/gap theorem for Yang–Mills, NOT the Clay mass gap.
-/
namespace ThetLogos

open Filter Topology

/-- Truncated interacting energy: diagonal truncation plus the
coupling once both coupled modes are inside the truncation. -/
noncomputable def truncInteractingEnergy (lam : ℕ → ℝ) (g : ℝ)
    (a : ℕ → ℂ) (N : ℕ) : ℝ :=
  truncHamEnergy lam a N
    + (if 2 ≤ N then interactionEnergy g a else 0)

/-- Coupling bound at the two coupled modes:
|interaction| ≤ |g|/2 × (‖a₀‖² + ‖a₁‖²). -/
theorem interactionEnergy_abs_le (g : ℝ) (a : ℕ → ℂ) :
    |interactionEnergy g a|
      ≤ |g| / 2 * (‖a 0‖ ^ 2 + ‖a 1‖ ^ 2) := by
  have h1 : |interactionEnergy g a| ≤ |g| * (‖a 0‖ * ‖a 1‖) := by
    rw [interactionEnergy, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg g)
    calc |(star (a 0) * a 1).re|
        ≤ ‖star (a 0) * a 1‖ := Complex.abs_re_le_norm _
      _ = ‖a 0‖ * ‖a 1‖ := by simp
  have h2 : ‖a 0‖ * ‖a 1‖
      ≤ (‖a 0‖ ^ 2 + ‖a 1‖ ^ 2) / 2 := by
    have h := two_mul_le_add_sq (‖a 0‖) (‖a 1‖)
    linarith
  calc |interactionEnergy g a|
      ≤ |g| * (‖a 0‖ * ‖a 1‖) := h1
    _ ≤ |g| * ((‖a 0‖ ^ 2 + ‖a 1‖ ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg g)
    _ = |g| / 2 * (‖a 0‖ ^ 2 + ‖a 1‖ ^ 2) := by ring

/-- Coupling bound by total ℓ² mass, uniform in the state. -/
theorem interactionEnergy_abs_le_mass (g : ℝ) (a : ℕ → ℂ)
    (hsm : Summable (fun k => ‖a k‖ ^ 2)) :
    |interactionEnergy g a|
      ≤ |g| / 2 * (∑' k, ‖a k‖ ^ 2) := by
  apply le_trans (interactionEnergy_abs_le g a)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := Summable.sum_le_tsum ({0, 1} : Finset ℕ)
    (fun k _ => by positivity) hsm
  simpa [Finset.sum_pair (show (0 : ℕ) ≠ 1 by decide)] using h

/-- Uniform gap survival: IF λ ≥ m everywhere, interacting
energy dominates (m - |g|/2) × mass — the gap survives
exactly while |g| < 2m, same constant at every state. -/
theorem interactingEnergy_uniform_gap (lam : ℕ → ℝ) (g : ℝ)
    (a : ℕ → ℂ) {m : ℝ} (hm : ∀ k, m ≤ lam k)
    (hsm : Summable (fun k => ‖a k‖ ^ 2))
    (hsh : Summable (fun k => lam k * ‖a k‖ ^ 2)) :
    (m - |g| / 2) * (∑' k, ‖a k‖ ^ 2)
      ≤ interactingEnergy lam g a := by
  have hdiag := diagHamEnergy_gap_bound lam a hm hsm hsh
  have hint := interactionEnergy_abs_le_mass g a hsm
  have hge : -(|g| / 2 * (∑' k, ‖a k‖ ^ 2))
      ≤ interactionEnergy g a := neg_le_of_abs_le hint
  rw [interactingEnergy]
  linarith [hdiag, hge]

/-- Uniform upper bound: IF λ ≤ C everywhere, interacting
energy is at most (C + |g|/2) × mass, uniform in the state. -/
theorem interactingEnergy_uniform_le (lam : ℕ → ℝ) (g : ℝ)
    (a : ℕ → ℂ) {C : ℝ} (hC : ∀ k, lam k ≤ C)
    (hsm : Summable (fun k => ‖a k‖ ^ 2))
    (hsh : Summable (fun k => lam k * ‖a k‖ ^ 2)) :
    interactingEnergy lam g a
      ≤ (C + |g| / 2) * (∑' k, ‖a k‖ ^ 2) := by
  have hdiag : diagHamEnergy lam a
      ≤ C * (∑' k, ‖a k‖ ^ 2) := by
    rw [diagHamEnergy, ← Summable.tsum_mul_left C hsm]
    apply Summable.tsum_le_tsum _ hsh (hsm.mul_left C)
    intro k
    exact mul_le_mul_of_nonneg_right (hC k) (by positivity)
  have hint := interactionEnergy_abs_le_mass g a hsm
  have hle : interactionEnergy g a
      ≤ |g| / 2 * (∑' k, ‖a k‖ ^ 2) := le_of_abs_le hint
  rw [interactingEnergy]
  linarith [hdiag, hle]

/-- MT-CONT-3 family form: seat-dependent states and couplings
with mass ≤ B and |g| ≤ G at every seat, λ ≤ C, have
interacting energy ≤ (C + G/2) × B at every seat — one bound,
uniform in the seat. -/
theorem interactingEnergy_family_uniform_le (lam : ℕ → ℝ)
    (g : ℕ → ℝ) (a : ℕ → ℕ → ℂ) {C G B : ℝ}
    (hC0 : 0 ≤ C) (hG0 : 0 ≤ G)
    (hC : ∀ k, lam k ≤ C)
    (hg : ∀ e, |g e| ≤ G)
    (hmass : ∀ e, (∑' k, ‖a e k‖ ^ 2) ≤ B)
    (hsm : ∀ e, Summable (fun k => ‖a e k‖ ^ 2))
    (hsh : ∀ e, Summable (fun k => lam k * ‖a e k‖ ^ 2)) :
    ∀ e, interactingEnergy lam (g e) (a e)
      ≤ (C + G / 2) * B := by
  intro e
  have hmass0 : 0 ≤ ∑' k, ‖a e k‖ ^ 2 :=
    tsum_nonneg (fun k => by positivity)
  calc interactingEnergy lam (g e) (a e)
      ≤ (C + |g e| / 2) * (∑' k, ‖a e k‖ ^ 2) :=
        interactingEnergy_uniform_le lam (g e) (a e) hC
          (hsm e) (hsh e)
    _ ≤ (C + G / 2) * B :=
        mul_le_mul (by linarith [hg e]) (hmass e) hmass0
          (by linarith)

/-- Truncations converge to the interacting energy: once the
truncation contains both coupled modes the coupling term is
constant, and the diagonal part converges (ledger 274). -/
theorem truncInteractingEnergy_tendsto (lam : ℕ → ℝ) (g : ℝ)
    (a : ℕ → ℂ)
    (hsh : Summable (fun k => lam k * ‖a k‖ ^ 2)) :
    Tendsto (truncInteractingEnergy lam g a) atTop
      (𝓝 (interactingEnergy lam g a)) := by
  have hev : ∀ᶠ N in atTop,
      truncHamEnergy lam a N + interactionEnergy g a
        = truncInteractingEnergy lam g a N := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    simp [truncInteractingEnergy, hN]
  apply Tendsto.congr' hev
  rw [interactingEnergy]
  exact Tendsto.add (truncHamEnergy_tendsto lam a hsh)
    tendsto_const_nhds

/-- Kill: past the threshold the gap dies — λ ≡ 1 (gap m = 1),
g = -3, unit modes 0 and 1: interacting energy is -1 at
mass 2, so no positivity is forced once |g| ≥ 2m. -/
theorem interactingEnergy_large_coupling_kill :
    interactingEnergy (fun _ => 1) (-3)
        ((Pi.single (0 : ℕ) (1 : ℂ)
          + Pi.single (1 : ℕ) (1 : ℂ)) : ℕ → ℂ) = -1
      ∧ ¬ (0 : ℝ) ≤ -1 := by
  constructor
  · have hdiag : diagHamEnergy (fun _ => (1 : ℝ))
        ((Pi.single (0 : ℕ) (1 : ℂ)
          + Pi.single (1 : ℕ) (1 : ℂ)) : ℕ → ℂ) = 2 := by
      rw [diagHamEnergy,
        tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
      · norm_num [Finset.sum_pair (show (0 : ℕ) ≠ 1 by decide)]
      · intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton,
          not_or] at hk
        simp [Pi.single_eq_of_ne hk.1, Pi.single_eq_of_ne hk.2]
    rw [interactingEnergy, hdiag]
    norm_num [interactionEnergy]
  · norm_num

/-- Kill: no bound uniform in the coupling itself — at zero
eigenvalues the example energy is exactly g, unbounded. -/
theorem interactingEnergy_no_uniform_in_coupling :
    ¬ ∃ C : ℝ, ∀ g : ℝ,
      interactingEnergy (fun _ => 0) g
        ((Pi.single (0 : ℕ) (1 : ℂ)
          + Pi.single (1 : ℕ) (1 : ℂ)) : ℕ → ℂ) ≤ C := by
  rintro ⟨C, hC⟩
  have h := hC (C + 1)
  simp [interactingEnergy, diagHamEnergy, interactionEnergy] at h
  linarith

def InfiniteModeUniformInteractingCeiling : Prop := True
end ThetLogos
