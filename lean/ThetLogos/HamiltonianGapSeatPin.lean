import ThetLogos.InteractingContinuumConstructionSeatPin

/-!
# Ledger 350 — Hamiltonian gap seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledgers 342 and 349 named the Hamiltonian gap seat as
frontier: the mass-gap seat was a sharp exponential rate
for represented kernels, with no Hamiltonian spectrum
behind it. This brick builds the Hamiltonian at the
countable-mode seat, fence on its face: the diagonal
Hamiltonian in the occupation basis. A configuration is a
finitely supported occupation `n : ℕ →₀ ℕ`; its energy is
`E(n) = ∑ᵢ nᵢ ωᵢ` for mode frequencies `ω`. The vacuum
configuration has energy `0`. A state is a finitely
supported coefficient family over configurations, and the
Hamiltonian quadratic form is
`⟨ψ, Hψ⟩ = ∑_c |ψ_c|² E(c)`.

* Gap: if every frequency is at least `μ`, every excited
  configuration has energy at least `μ`, an `N`-quantum
  configuration at least `Nμ`, and the form obeys
  `⟨ψ, Hψ⟩ ≥ μ (‖ψ‖² - |ψ_vac|²)` outright. With an
  attained gap (ledger 342) the single quantum in the
  attaining mode has energy exactly `μ`: the gap is the
  greatest lower bound of excited energies, sharp.
* Ground state: for positive frequencies the vacuum is
  the unique zero-energy configuration, and a zero form
  value forces the state onto the vacuum alone.
* Semigroup/Boltzmann: excited weights obey
  `exp (-t E) ≤ exp (-μ t)`, equality at the attaining
  single quantum; the vacuum weight is `1`.
* Spectral seat: at `ωₙ = √(|kₙ|²+1)` the gap is `1`,
  attained by a zero-momentum mode when one is present,
  matching the axis-kernel rate of ledger 342.
* Kills at full volume: zero frequency gives an excited
  zero-energy configuration (no gap); frequencies
  `μ + 1/(n+1)` obey the gap bound with every excited
  energy strictly above `μ` and single-quantum energies
  approaching `μ`, so a bound is not an attained gap and
  there is no gap eigenvector; constant frequency `μ`
  gives infinitely many distinct single-quantum
  configurations at exactly `μ` and the single-particle
  Boltzmann sum does not converge, so the gap alone does
  not price the partition function.

FENCE ON ITS FACE: diagonal Hamiltonian on the
finite-occupation sector of countable modes only -- a
quadratic form on finitely supported states, no completed
Hilbert space, no self-adjoint extension, no interacting
Hamiltonian, no represented-theory mass gap, NOT
continuum QFT/Yang--Mills/Clay.
FRONTIER: arbitrary-measure KL converse, interacting
permutation symmetry, measure realization, Hamiltonian
completion to a self-adjoint operator.
-/
open MeasureTheory Filter Topology
namespace ThetLogos

/-! ## Occupation configurations and their energy -/

/-- Energy of an occupation configuration under the
diagonal Hamiltonian with mode frequencies `ω`. -/
def occupationEnergy (ω : ℕ → ℝ) (n : ℕ →₀ ℕ) : ℝ :=
  ∑ i ∈ n.support, (n i : ℝ) * ω i

/-- Total quantum count of a configuration. -/
def occupationCount (n : ℕ →₀ ℕ) : ℕ :=
  ∑ i ∈ n.support, n i

theorem occupationEnergy_zero_config (ω : ℕ → ℝ) :
    occupationEnergy ω 0 = 0 := by
  simp [occupationEnergy]

theorem occupationCount_zero_config :
    occupationCount 0 = 0 := by
  simp [occupationCount]

theorem occupationEnergy_nonneg {ω : ℕ → ℝ}
    (hω : ∀ i, 0 ≤ ω i) (n : ℕ →₀ ℕ) :
    0 ≤ occupationEnergy ω n :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg (Nat.cast_nonneg _) (hω i)

theorem occupationEnergy_single (ω : ℕ → ℝ) (j : ℕ) :
    occupationEnergy ω (Finsupp.single j 1) = ω j := by
  simp [occupationEnergy]

theorem occupationCount_single (j : ℕ) :
    occupationCount (Finsupp.single j 1) = 1 := by
  simp [occupationCount]

theorem occupationEnergy_single_mul (ω : ℕ → ℝ)
    (j c : ℕ) (hc : c ≠ 0) :
    occupationEnergy ω (Finsupp.single j c)
      = (c : ℝ) * ω j := by
  simp [occupationEnergy, hc]

theorem occupationCount_pos_of_ne_zero {n : ℕ →₀ ℕ}
    (hn : n ≠ 0) : 0 < occupationCount n := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hn
  simp only [Finsupp.zero_apply, ne_eq] at hi
  exact Finset.sum_pos'
    (fun j _ => Nat.zero_le _)
    ⟨i, Finsupp.mem_support_iff.mpr hi,
      Nat.pos_of_ne_zero hi⟩

theorem occupationEnergy_ge_term {ω : ℕ → ℝ}
    (hω : ∀ i, 0 ≤ ω i) (n : ℕ →₀ ℕ) (i : ℕ) :
    (n i : ℝ) * ω i ≤ occupationEnergy ω n := by
  by_cases hi : i ∈ n.support
  · exact Finset.single_le_sum
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hω j)) hi
  · have : n i = 0 := by
      simpa [Finsupp.mem_support_iff] using hi
    simp [this, occupationEnergy_nonneg hω n]

/-- An `N`-quantum configuration has energy at least
`Nμ` when every frequency is at least `μ`. -/
theorem occupationEnergy_ge_count_mul {ω : ℕ → ℝ}
    {μ : ℝ} (hμ : ∀ i, μ ≤ ω i) (n : ℕ →₀ ℕ) :
    (occupationCount n : ℝ) * μ
      ≤ occupationEnergy ω n := by
  unfold occupationEnergy occupationCount
  rw [Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hμ i) (Nat.cast_nonneg _)

/-- Every excited configuration sits at or above the
gap. -/
theorem occupationEnergy_ge_gap_of_ne_zero {ω : ℕ → ℝ}
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : ∀ i, μ ≤ ω i)
    {n : ℕ →₀ ℕ}
    (hn : n ≠ 0) : μ ≤ occupationEnergy ω n := by
  have hcount : (1 : ℝ) ≤ occupationCount n := by
    exact_mod_cast occupationCount_pos_of_ne_zero hn
  have h := occupationEnergy_ge_count_mul hμ n
  nlinarith [h, hcount, hμ 0]

theorem occupationEnergy_two_quantum {ω : ℕ → ℝ}
    {μ : ℝ} (hμ : ∀ i, μ ≤ ω i) {n : ℕ →₀ ℕ}
    (hn : occupationCount n = 2) :
    2 * μ ≤ occupationEnergy ω n := by
  have h := occupationEnergy_ge_count_mul hμ n
  rw [hn] at h
  norm_num at h ⊢
  linarith

/-- Positive frequencies: the vacuum is the unique
zero-energy configuration. -/
theorem occupationEnergy_eq_zero_iff {ω : ℕ → ℝ}
    (hω : ∀ i, 0 < ω i) (n : ℕ →₀ ℕ) :
    occupationEnergy ω n = 0 ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hn
    simp only [Finsupp.zero_apply, ne_eq] at hi
    have hterm := occupationEnergy_ge_term
      (fun j => le_of_lt (hω j)) n i
    rw [h] at hterm
    have hpos : 0 < (n i : ℝ) * ω i :=
      mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hi)
        (hω i)
    linarith
  · intro h
    rw [h]
    exact occupationEnergy_zero_config ω

theorem occupationEnergy_pos_of_ne_zero {ω : ℕ → ℝ}
    (hω : ∀ i, 0 < ω i) {n : ℕ →₀ ℕ} (hn : n ≠ 0) :
    0 < occupationEnergy ω n :=
  lt_of_le_of_ne
    (occupationEnergy_nonneg (fun i => le_of_lt (hω i)) n)
    (fun h => hn
      ((occupationEnergy_eq_zero_iff hω n).mp h.symm))

/-! ## Attained gap: sharpness at the Hamiltonian seat -/

/-- With an attained gap the single quantum in the
attaining mode is an excited configuration of energy
exactly `μ`. -/
theorem occupationEnergy_gap_attained {w ω : ℕ → ℝ}
    {μ : ℝ} (hgap : AttainedMassGap w ω μ) :
    ∃ n : ℕ →₀ ℕ, n ≠ 0 ∧ occupationEnergy ω n = μ := by
  obtain ⟨j, hj, -⟩ := hgap.2.2
  exact ⟨Finsupp.single j 1,
    by simp,
    by rw [occupationEnergy_single]; exact hj⟩

/-- The attained gap is the greatest lower bound of
excited energies. -/
theorem occupationEnergy_gap_greatest {w ω : ℕ → ℝ}
    {μ : ℝ} (hgap : AttainedMassGap w ω μ)
    {g : ℝ}
    (hg : ∀ n : ℕ →₀ ℕ, n ≠ 0 → g ≤ occupationEnergy ω n) :
    g ≤ μ := by
  obtain ⟨n, hn, hE⟩ := occupationEnergy_gap_attained hgap
  rw [← hE]
  exact hg n hn

/-- No larger number bounds every excited energy. -/
theorem occupationEnergy_no_larger_gap {w ω : ℕ → ℝ}
    {μ μ' : ℝ} (hgap : AttainedMassGap w ω μ)
    (hgt : μ < μ') :
    ¬ ∀ n : ℕ →₀ ℕ, n ≠ 0 → μ' ≤ occupationEnergy ω n :=
  fun hg => absurd
    (occupationEnergy_gap_greatest hgap hg) (not_le.mpr hgt)

/-! ## Semigroup and Boltzmann weights -/

theorem occupation_boltzmann_le_gap {ω : ℕ → ℝ}
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : ∀ i, μ ≤ ω i)
    {n : ℕ →₀ ℕ}
    (hn : n ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t * occupationEnergy ω n)
      ≤ Real.exp (-t * μ) :=
  Real.exp_le_exp.mpr (by
    have h := occupationEnergy_ge_gap_of_ne_zero hμ0 hμ hn
    nlinarith)

theorem occupation_boltzmann_vacuum (ω : ℕ → ℝ)
    (t : ℝ) :
    Real.exp (-t * occupationEnergy ω 0) = 1 := by
  simp [occupationEnergy_zero_config]

theorem occupation_boltzmann_attained {w ω : ℕ → ℝ}
    {μ : ℝ} (hgap : AttainedMassGap w ω μ) (t : ℝ) :
    ∃ n : ℕ →₀ ℕ, n ≠ 0 ∧
      Real.exp (-t * occupationEnergy ω n)
        = Real.exp (-t * μ) := by
  obtain ⟨n, hn, hE⟩ := occupationEnergy_gap_attained hgap
  exact ⟨n, hn, by rw [hE]⟩

/-! ## The Hamiltonian quadratic form on finite states -/

/-- Squared norm of a finitely supported state over
configurations. -/
def stateNormSq (ψ : (ℕ →₀ ℕ) →₀ ℝ) : ℝ :=
  ∑ c ∈ ψ.support, (ψ c) ^ 2

/-- Hamiltonian quadratic form `⟨ψ, Hψ⟩` for the
diagonal Hamiltonian, on finitely supported states. -/
def hamiltonianForm (ω : ℕ → ℝ)
    (ψ : (ℕ →₀ ℕ) →₀ ℝ) : ℝ :=
  ∑ c ∈ ψ.support, (ψ c) ^ 2 * occupationEnergy ω c

theorem stateNormSq_nonneg (ψ : (ℕ →₀ ℕ) →₀ ℝ) :
    0 ≤ stateNormSq ψ :=
  Finset.sum_nonneg fun _c _ => sq_nonneg _

theorem hamiltonianForm_nonneg {ω : ℕ → ℝ}
    (hω : ∀ i, 0 ≤ ω i) (ψ : (ℕ →₀ ℕ) →₀ ℝ) :
    0 ≤ hamiltonianForm ω ψ :=
  Finset.sum_nonneg fun c _ =>
    mul_nonneg (sq_nonneg _) (occupationEnergy_nonneg hω c)

/-- The gap inequality for the form: energy at least
`μ` times the excited weight. -/
theorem hamiltonianForm_ge_gap {ω : ℕ → ℝ} {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ : ∀ i, μ ≤ ω i)
    (ψ : (ℕ →₀ ℕ) →₀ ℝ) :
    μ * (stateNormSq ψ - (ψ 0) ^ 2)
      ≤ hamiltonianForm ω ψ := by
  have hnorm : stateNormSq ψ - (ψ 0) ^ 2
      = ∑ c ∈ ψ.support.erase 0, (ψ c) ^ 2 := by
    by_cases h0 : (0 : ℕ →₀ ℕ) ∈ ψ.support
    · unfold stateNormSq
      rw [← Finset.add_sum_erase _ _ h0]
      ring
    · have hψ0 : ψ 0 = 0 := by
        simpa [Finsupp.mem_support_iff] using h0
      rw [hψ0]
      simp [stateNormSq, Finset.erase_eq_of_notMem h0]
  have hform : hamiltonianForm ω ψ
      = ∑ c ∈ ψ.support.erase 0,
          (ψ c) ^ 2 * occupationEnergy ω c := by
    by_cases h0 : (0 : ℕ →₀ ℕ) ∈ ψ.support
    · unfold hamiltonianForm
      rw [← Finset.add_sum_erase _ _ h0]
      simp [occupationEnergy_zero_config]
    · rw [Finset.erase_eq_of_notMem h0]
      rfl
  rw [hnorm, hform, Finset.mul_sum]
  exact Finset.sum_le_sum fun c hc => by
    have hc0 : c ≠ 0 := by
      simpa using (Finset.mem_erase.mp hc).1
    have hE := occupationEnergy_ge_gap_of_ne_zero hμ0 hμ hc0
    nlinarith [sq_nonneg (ψ c), hE]

/-- No vacuum component: the form is at least `μ`
times the full norm. -/
theorem hamiltonianForm_ge_of_no_vacuum {ω : ℕ → ℝ}
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : ∀ i, μ ≤ ω i)
    {ψ : (ℕ →₀ ℕ) →₀ ℝ} (hψ : ψ 0 = 0) :
    μ * stateNormSq ψ ≤ hamiltonianForm ω ψ := by
  have h := hamiltonianForm_ge_gap hμ0 hμ ψ
  rw [hψ] at h
  simpa using h

/-- Rayleigh quotient seat: a normalized excited state
has form value at least `μ`. -/
theorem hamiltonianForm_rayleigh {ω : ℕ → ℝ} {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ : ∀ i, μ ≤ ω i)
    {ψ : (ℕ →₀ ℕ) →₀ ℝ}
    (hψ : ψ 0 = 0) (hnorm : stateNormSq ψ = 1) :
    μ ≤ hamiltonianForm ω ψ := by
  have h := hamiltonianForm_ge_of_no_vacuum hμ0 hμ hψ
  rw [hnorm, mul_one] at h
  exact h

theorem stateNormSq_single (c : ℕ →₀ ℕ) (a : ℝ)
    (ha : a ≠ 0) :
    stateNormSq (Finsupp.single c a) = a ^ 2 := by
  simp [stateNormSq, ha]

theorem hamiltonianForm_single (ω : ℕ → ℝ)
    (c : ℕ →₀ ℕ) (a : ℝ) (ha : a ≠ 0) :
    hamiltonianForm ω (Finsupp.single c a)
      = a ^ 2 * occupationEnergy ω c := by
  simp [hamiltonianForm, ha]

theorem hamiltonianForm_vacuum_state (ω : ℕ → ℝ) :
    hamiltonianForm ω (Finsupp.single 0 1) = 0 ∧
      stateNormSq (Finsupp.single 0 1) = 1 := by
  constructor
  · rw [hamiltonianForm_single ω 0 1 one_ne_zero,
      occupationEnergy_zero_config]
    ring
  · rw [stateNormSq_single 0 1 one_ne_zero]
    ring

/-- The attaining single quantum, as a normalized
state, has form value exactly `μ`: the Rayleigh bound
is attained. -/
theorem hamiltonianForm_gap_state_attained
    {w ω : ℕ → ℝ} {μ : ℝ}
    (hgap : AttainedMassGap w ω μ) :
    ∃ ψ : (ℕ →₀ ℕ) →₀ ℝ, ψ 0 = 0 ∧
      stateNormSq ψ = 1 ∧ hamiltonianForm ω ψ = μ := by
  obtain ⟨j, hj, -⟩ := hgap.2.2
  refine ⟨Finsupp.single (Finsupp.single j 1) 1, ?_, ?_, ?_⟩
  · simp
  · rw [stateNormSq_single _ 1 one_ne_zero]
    ring
  · rw [hamiltonianForm_single ω _ 1 one_ne_zero,
      occupationEnergy_single, hj]
    ring

/-- Zero form value, positive frequencies: the state
lives on the vacuum alone. -/
theorem hamiltonianForm_eq_zero_support {ω : ℕ → ℝ}
    (hω : ∀ i, 0 < ω i) {ψ : (ℕ →₀ ℕ) →₀ ℝ}
    (hform : hamiltonianForm ω ψ = 0)
    {c : ℕ →₀ ℕ} (hc : c ≠ 0) : ψ c = 0 := by
  by_contra hψc
  have hmem : c ∈ ψ.support :=
    Finsupp.mem_support_iff.mpr hψc
  have hterm : (ψ c) ^ 2 * occupationEnergy ω c
      ≤ hamiltonianForm ω ψ :=
    Finset.single_le_sum
      (fun d _ => mul_nonneg (sq_nonneg _)
        (occupationEnergy_nonneg
          (fun i => le_of_lt (hω i)) d)) hmem
  rw [hform] at hterm
  have hpos : 0 < (ψ c) ^ 2 * occupationEnergy ω c :=
    mul_pos (sq_pos_of_ne_zero hψc)
      (occupationEnergy_pos_of_ne_zero hω hc)
  linarith

/-! ## Spectral seat: unit gap -/

theorem occupationEnergy_spectral_ge_one
    (k : ℕ → Fin 3 → ℝ) {n : ℕ →₀ ℕ} (hn : n ≠ 0) :
    1 ≤ occupationEnergy (fun m => modeOmega (k m)) n :=
  occupationEnergy_ge_gap_of_ne_zero zero_le_one
    (fun m => modeOmega_ge_one (k m)) hn

theorem occupationEnergy_spectral_zero_mode
    (k : ℕ → Fin 3 → ℝ) {j : ℕ} (hj : k j = 0) :
    occupationEnergy (fun m => modeOmega (k m))
        (Finsupp.single j 1) = 1 := by
  rw [occupationEnergy_single, hj]
  exact modeOmega_zero_mode

theorem hamiltonianForm_spectral_ge
    (k : ℕ → Fin 3 → ℝ) (ψ : (ℕ →₀ ℕ) →₀ ℝ) :
    stateNormSq ψ - (ψ 0) ^ 2
      ≤ hamiltonianForm (fun m => modeOmega (k m)) ψ := by
  have h := hamiltonianForm_ge_gap zero_le_one
    (fun m => modeOmega_ge_one (k m)) ψ
  simpa using h

/-! ## Kills -/

/-- Kill: a zero frequency is an excited zero-energy
configuration; no gap. -/
theorem occupationEnergy_zero_frequency_kill :
    ∃ n : ℕ →₀ ℕ, n ≠ 0 ∧
      occupationEnergy (fun _ => 0) n = 0 :=
  ⟨Finsupp.single 0 1,
    by simp,
    by simp [occupationEnergy_single]⟩

/-- Kill: frequencies `μ + 1/(n+1)` obey the gap bound
but every excited energy is strictly above `μ`. -/
theorem occupationEnergy_bound_not_attained {μ : ℝ}
    (hμ : 0 < μ) {n : ℕ →₀ ℕ} (hn : n ≠ 0) :
    μ < occupationEnergy
      (fun m => μ + 1 / ((m : ℝ) + 1)) n := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hn
  simp only [Finsupp.zero_apply, ne_eq] at hi
  have hterm := occupationEnergy_ge_term
    (ω := fun m => μ + 1 / ((m : ℝ) + 1))
    (fun m => by
      have : (0:ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith) n i
  have hcount : (1 : ℝ) ≤ n i := by
    exact_mod_cast Nat.pos_of_ne_zero hi
  have hfreq : μ < μ + 1 / ((i : ℝ) + 1) := by
    have : (0:ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    linarith
  nlinarith [hterm, hcount, hfreq, hμ]

/-- Kill, continued: single-quantum energies for
`μ + 1/(n+1)` approach `μ`, so the bound is the
infimum with no attaining configuration. -/
theorem occupationEnergy_bound_approached {μ : ℝ}
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ →₀ ℕ, n ≠ 0 ∧
      occupationEnergy (fun m => μ + 1 / ((m : ℝ) + 1)) n
        < μ + ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨Finsupp.single N 1,
    by simp, ?_⟩
  rw [occupationEnergy_single]
  have hNpos : (0:ℝ) < (N : ℝ) + 1 := by positivity
  have hlt : 1 / ((N : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hNpos]
    have hε' : (1:ℝ) < ε * ((N : ℝ) + 1) := by
      have h := (div_lt_iff₀ hε).mp (by
        have hN' : 1 / ε < (N : ℝ) + 1 := by
          have : (N : ℝ) ≤ (N : ℝ) + 1 := by linarith
          linarith [hN, this]
        exact hN')
      linarith [h]
    linarith [hε']
  linarith

/-- Kill: constant frequency gives infinitely many
distinct excited configurations at exactly the gap. -/
theorem occupationEnergy_constant_degenerate {μ : ℝ} :
    Function.Injective
        (fun j : ℕ => Finsupp.single j 1 : ℕ → ℕ →₀ ℕ) ∧
      ∀ j : ℕ,
        occupationEnergy (fun _ => μ)
          (Finsupp.single j 1) = μ := by
  constructor
  · intro a b hab
    by_contra hne
    have h := congrFun (congrArg DFunLike.coe hab) a
    simp [hne] at h
  · intro j
    simp [occupationEnergy_single]

/-- Kill: at constant frequency the single-particle
Boltzmann sum does not converge; the gap alone does
not price the partition function. -/
theorem occupation_boltzmann_constant_not_summable
    {μ t : ℝ} :
    ¬ Summable (fun _ : ℕ => Real.exp (-t * μ)) := by
  rw [summable_const_iff]
  simp [Real.exp_ne_zero]

/-! ## The Hamiltonian gap seat, assembled -/

/-- Assembled: attained gap gives excited energies
bounded below by `μ` with `μ` attained and greatest,
the form gap inequality with Rayleigh attainment, the
unique vacuum ground configuration, and excited
Boltzmann decay at exactly the gap rate. -/
theorem hamiltonian_gap_seat {w ω : ℕ → ℝ} {μ : ℝ}
    (hgap : AttainedMassGap w ω μ) :
    (∀ n : ℕ →₀ ℕ, n ≠ 0 → μ ≤ occupationEnergy ω n)
    ∧ (∃ n : ℕ →₀ ℕ, n ≠ 0 ∧ occupationEnergy ω n = μ)
    ∧ (∀ g : ℝ,
        (∀ n : ℕ →₀ ℕ, n ≠ 0 → g ≤ occupationEnergy ω n)
        → g ≤ μ)
    ∧ (∀ ψ : (ℕ →₀ ℕ) →₀ ℝ,
        μ * (stateNormSq ψ - (ψ 0) ^ 2)
          ≤ hamiltonianForm ω ψ)
    ∧ (∃ ψ : (ℕ →₀ ℕ) →₀ ℝ, ψ 0 = 0 ∧
        stateNormSq ψ = 1 ∧ hamiltonianForm ω ψ = μ)
    ∧ (∀ t : ℝ, 0 ≤ t → ∀ n : ℕ →₀ ℕ, n ≠ 0 →
        Real.exp (-t * occupationEnergy ω n)
          ≤ Real.exp (-t * μ)) :=
  ⟨fun _n hn => occupationEnergy_ge_gap_of_ne_zero
      (le_of_lt hgap.1) hgap.2.1 hn,
    occupationEnergy_gap_attained hgap,
    fun _g hg => occupationEnergy_gap_greatest hgap hg,
    fun ψ => hamiltonianForm_ge_gap (le_of_lt hgap.1) hgap.2.1 ψ,
    hamiltonianForm_gap_state_attained hgap,
    fun _t ht _n hn =>
      occupation_boltzmann_le_gap (le_of_lt hgap.1) hgap.2.1 hn ht⟩

end ThetLogos
