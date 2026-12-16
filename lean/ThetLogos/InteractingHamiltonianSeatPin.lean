import ThetLogos.GaussianConverseMarginalSeatPin
import ThetLogos.HamiltonianCompletionSeatPin

/-!
# Ledger 359 — Interacting Hamiltonian
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledgers 356--358 named the interacting Hamiltonian as
frontier: ledger 356 completed the free diagonal occupation
Hamiltonian as a self-adjoint operator on the completed
real `ℓ²` configuration space, with no interaction. This
brick adds the interaction at that completed seat, fence on
its face.

The interaction is the on-site density--density (pair)
interaction: a configuration `n` carries, besides its free
occupation energy, the coupling `λ` times its pair count
`∑ⱼ nⱼ(nⱼ-1)/2` -- the number of same-mode quantum pairs.
The interacting Hamiltonian is the maximal diagonal
operator with these interacting-energy weights on the
completed occupation Hilbert space. We prove outright that
it is densely defined, closed, and self-adjoint in
Mathlib's `LinearPMap` sense for every coupling, with
finite-support graph-norm approximation. The vacuum and
every single-quantum configuration are untouched by the
interaction (pair count zero); two quanta in one mode are
shifted by exactly `λ`; two quanta in distinct modes are
unshifted. At zero coupling the free completed Hamiltonian
of ledger 356 is recovered exactly. For repulsive coupling
`λ ≥ 0` the gap inequality of ledger 356 persists on the
whole maximal domain, positivity holds, and for positive
frequencies the kernel is exactly the vacuum line. The
spectral seat keeps its unit gap under repulsive coupling.

Kills at full volume: attractive coupling `λ < 0` makes
the interacting energy unbounded below (same-mode pile-up
wins quadratically), so no ground state and no gap
persistence in general; at constant unit frequency with
`λ < -2` positivity itself dies on the double-occupancy
configuration. No eigenvalue occurs outside the range of
interacting configuration energies.

FENCE ON ITS FACE: the number-conserving on-site
density--density interaction on the completed real `ℓ²`
occupation space only -- diagonal in the occupation basis.
No off-diagonal (hopping/field-polynomial) interaction at
the completed seat, no OS bundle inhabited, no represented
field, no represented-theory mass gap, NOT continuum
QFT/Yang--Mills/Clay. Euclidean covariance (E1) stands.
FRONTIER: off-diagonal interaction at the completed seat,
represented field.
-/
open Filter Topology
open scoped LinearPMap ENNReal

namespace ThetLogos

/-! ## Pair count and interacting energy -/

/-- Same-mode pair count of an occupation configuration:
`∑ⱼ nⱼ(nⱼ-1)/2`. -/
noncomputable def pairCount (n : ℕ →₀ ℕ) : ℝ :=
  ∑ i ∈ n.support, (n i : ℝ) * ((n i : ℝ) - 1) / 2

theorem pairCount_nonneg (n : ℕ →₀ ℕ) : 0 ≤ pairCount n := by
  refine Finset.sum_nonneg fun i _ => ?_
  by_cases hi : n i = 0
  · simp [hi]
  · have h1 : (1 : ℝ) ≤ n i := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
    positivity

theorem pairCount_zero : pairCount 0 = 0 := by
  simp [pairCount]

theorem pairCount_single (j : ℕ) :
    pairCount (Finsupp.single j 1) = 0 := by
  simp [pairCount]

theorem pairCount_single_mul (j c : ℕ) (hc : c ≠ 0) :
    pairCount (Finsupp.single j c)
      = (c : ℝ) * ((c : ℝ) - 1) / 2 := by
  simp [pairCount, hc]

theorem pairCount_double_same (j : ℕ) :
    pairCount (Finsupp.single j 2) = 1 := by
  rw [pairCount_single_mul j 2 (by norm_num)]
  norm_num

theorem pairCount_two_distinct {i j : ℕ} (hij : i ≠ j) :
    pairCount (Finsupp.single i 1 + Finsupp.single j 1)
      = 0 := by
  rw [pairCount]
  rw [Finsupp.support_add_eq]
  · simp [Finset.sum_pair hij, Finsupp.single_apply,
      hij, Ne.symm hij]
  · exact (Finsupp.support_single_disjoint one_ne_zero
      one_ne_zero).mpr hij

/-- Interacting energy: free occupation energy plus
coupling times same-mode pair count. -/
noncomputable def interactingHamiltonianEnergy (ω : ℕ → ℝ) (lam : ℝ)
    (n : ℕ →₀ ℕ) : ℝ :=
  occupationEnergy ω n + lam * pairCount n

theorem interactingHamiltonianEnergy_zero_coupling (ω : ℕ → ℝ)
    (n : ℕ →₀ ℕ) :
    interactingHamiltonianEnergy ω 0 n = occupationEnergy ω n := by
  simp [interactingHamiltonianEnergy]

theorem interactingHamiltonianEnergy_vacuum (ω : ℕ → ℝ) (lam : ℝ) :
    interactingHamiltonianEnergy ω lam 0 = 0 := by
  simp [interactingHamiltonianEnergy, occupationEnergy_zero_config,
    pairCount_zero]

theorem interactingHamiltonianEnergy_single (ω : ℕ → ℝ) (lam : ℝ)
    (j : ℕ) :
    interactingHamiltonianEnergy ω lam (Finsupp.single j 1) = ω j := by
  simp [interactingHamiltonianEnergy, occupationEnergy_single,
    pairCount_single]

theorem interactingHamiltonianEnergy_double_same (ω : ℕ → ℝ)
    (lam : ℝ) (j : ℕ) :
    interactingHamiltonianEnergy ω lam (Finsupp.single j 2)
      = 2 * ω j + lam := by
  rw [interactingHamiltonianEnergy, pairCount_double_same,
    occupationEnergy_single_mul ω j 2 (by norm_num)]
  ring

theorem interactingHamiltonianEnergy_two_distinct (ω : ℕ → ℝ)
    (lam : ℝ) {i j : ℕ} (hij : i ≠ j) :
    interactingHamiltonianEnergy ω lam
        (Finsupp.single i 1 + Finsupp.single j 1)
      = ω i + ω j := by
  rw [interactingHamiltonianEnergy, pairCount_two_distinct hij]
  simp [occupationEnergy, Finsupp.support_add_eq,
    Finset.sum_pair hij, Finsupp.single_apply, hij,
    Ne.symm hij]

theorem interactingHamiltonianEnergy_nonneg {ω : ℕ → ℝ} {lam : ℝ}
    (hω : ∀ i, 0 ≤ ω i) (hlam : 0 ≤ lam) (n : ℕ →₀ ℕ) :
    0 ≤ interactingHamiltonianEnergy ω lam n :=
  add_nonneg (occupationEnergy_nonneg hω n)
    (mul_nonneg hlam (pairCount_nonneg n))

theorem interactingHamiltonianEnergy_ge_free {ω : ℕ → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (n : ℕ →₀ ℕ) :
    occupationEnergy ω n ≤ interactingHamiltonianEnergy ω lam n := by
  unfold interactingHamiltonianEnergy
  have h := mul_nonneg hlam (pairCount_nonneg n)
  linarith

theorem interactingHamiltonianEnergy_ge_gap_of_ne_zero {ω : ℕ → ℝ}
    {μ lam : ℝ} (hμ0 : 0 ≤ μ) (hμ : ∀ i, μ ≤ ω i)
    (hlam : 0 ≤ lam) {n : ℕ →₀ ℕ} (hn : n ≠ 0) :
    μ ≤ interactingHamiltonianEnergy ω lam n :=
  le_trans (occupationEnergy_ge_gap_of_ne_zero hμ0 hμ hn)
    (interactingHamiltonianEnergy_ge_free hlam n)

theorem interactingHamiltonianEnergy_pos_of_ne_zero {ω : ℕ → ℝ}
    {lam : ℝ} (hω : ∀ i, 0 < ω i) (hlam : 0 ≤ lam)
    {n : ℕ →₀ ℕ} (hn : n ≠ 0) :
    0 < interactingHamiltonianEnergy ω lam n :=
  lt_of_lt_of_le (occupationEnergy_pos_of_ne_zero hω hn)
    (interactingHamiltonianEnergy_ge_free hlam n)

/-! ## The completed interacting Hamiltonian -/

/-- The completed interacting Hamiltonian: maximal diagonal
operator with interacting-energy weights. -/
noncomputable def interactingHamiltonian (ω : ℕ → ℝ) (lam : ℝ) :
    OccupationHilbert →ₗ.[ℝ] OccupationHilbert :=
  diagonalOperator (interactingHamiltonianEnergy ω lam)

theorem interactingHamiltonian_isSelfAdjoint (ω : ℕ → ℝ)
    (lam : ℝ) :
    IsSelfAdjoint (interactingHamiltonian ω lam) :=
  diagonalOperator_isSelfAdjoint _

theorem interactingHamiltonian_isClosed (ω : ℕ → ℝ)
    (lam : ℝ) :
    (interactingHamiltonian ω lam).IsClosed :=
  diagonalOperator_isClosed _

theorem interactingHamiltonian_domain_dense (ω : ℕ → ℝ)
    (lam : ℝ) :
    Dense ((interactingHamiltonian ω lam).domain :
      Set OccupationHilbert) :=
  diagonalDomain_dense _

theorem interactingHamiltonian_adjoint_eq (ω : ℕ → ℝ)
    (lam : ℝ) :
    (interactingHamiltonian ω lam)†
      = interactingHamiltonian ω lam :=
  diagonalOperator_adjoint_eq _

theorem interactingHamiltonian_zero_coupling (ω : ℕ → ℝ) :
    interactingHamiltonian ω 0 = completedHamiltonian ω := by
  unfold interactingHamiltonian completedHamiltonian
  congr 1
  funext n
  exact interactingHamiltonianEnergy_zero_coupling ω n

/-- Every occupation configuration is an eigenvector with
its interacting energy. -/
theorem interactingHamiltonian_config_eigenvector
    (ω : ℕ → ℝ) (lam : ℝ) (c : ℕ →₀ ℕ) :
    interactingHamiltonian ω lam
        ⟨lp.single 2 c 1, single_mem_diagonalDomain _ c 1⟩
      = interactingHamiltonianEnergy ω lam c • lp.single 2 c 1 :=
  diagonalOperator_single _ c 1

theorem interactingHamiltonian_vacuum_eigenvector
    (ω : ℕ → ℝ) (lam : ℝ) :
    interactingHamiltonian ω lam
        ⟨lp.single 2 0 1, single_mem_diagonalDomain _ 0 1⟩
      = 0 := by
  rw [interactingHamiltonian_config_eigenvector,
    interactingHamiltonianEnergy_vacuum]
  simp

/-- Single quanta are untouched by the interaction. -/
theorem interactingHamiltonian_single_quantum_eigenvector
    (ω : ℕ → ℝ) (lam : ℝ) (j : ℕ) :
    interactingHamiltonian ω lam
        ⟨lp.single 2 (Finsupp.single j 1) 1,
          single_mem_diagonalDomain _ _ 1⟩
      = ω j • lp.single 2 (Finsupp.single j 1) 1 := by
  rw [interactingHamiltonian_config_eigenvector,
    interactingHamiltonianEnergy_single]

/-- Two quanta in one mode are shifted by exactly the
coupling. -/
theorem interactingHamiltonian_double_quantum_eigenvector
    (ω : ℕ → ℝ) (lam : ℝ) (j : ℕ) :
    interactingHamiltonian ω lam
        ⟨lp.single 2 (Finsupp.single j 2) 1,
          single_mem_diagonalDomain _ _ 1⟩
      = (2 * ω j + lam)
          • lp.single 2 (Finsupp.single j 2) 1 := by
  rw [interactingHamiltonian_config_eigenvector,
    interactingHamiltonianEnergy_double_same]

theorem interactingHamiltonian_form_nonneg {ω : ℕ → ℝ}
    {lam : ℝ} (hω : ∀ i, 0 ≤ ω i) (hlam : 0 ≤ lam)
    (x : (interactingHamiltonian ω lam).domain) :
    0 ≤ inner ℝ x.1 (interactingHamiltonian ω lam x) :=
  diagonalOperator_inner_self_nonneg
    (fun c => interactingHamiltonianEnergy_nonneg hω hlam c) x

/-- Gap persistence: for repulsive coupling the ledger-356
gap inequality holds on the whole maximal domain. -/
theorem interactingHamiltonian_form_ge_gap {ω : ℕ → ℝ}
    {μ lam : ℝ} (hμ0 : 0 ≤ μ) (hμ : ∀ i, μ ≤ ω i)
    (hlam : 0 ≤ lam)
    (x : (interactingHamiltonian ω lam).domain) :
    μ * (‖x.1‖ ^ 2 - (x.1 0) ^ 2)
      ≤ inner ℝ x.1 (interactingHamiltonian ω lam x) := by
  have hform : inner ℝ x.1 (interactingHamiltonian ω lam x)
      = ∑' c, interactingHamiltonianEnergy ω lam c * (x.1 c) ^ 2 :=
    diagonalOperator_inner_self_eq_tsum _ x
  have hnorm := diagHilbert_norm_sq_eq_tsum x.1
  have hsq := diagHilbert_summable_sq x.1
  have hite : Summable fun c =>
      if c = (0 : ℕ →₀ ℕ) then (x.1 0) ^ 2 else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun c hc => by
      simp [Finset.mem_singleton] at hc
      simp [hc]
  have htsum_ite :
      (∑' c, if c = (0 : ℕ →₀ ℕ) then (x.1 0) ^ 2 else 0)
        = (x.1 0) ^ 2 := by
    rw [tsum_ite_eq]
  have hleft : μ * (‖x.1‖ ^ 2 - (x.1 0) ^ 2)
      = ∑' c, μ * ((x.1 c) ^ 2
          - if c = (0 : ℕ →₀ ℕ) then (x.1 0) ^ 2 else 0) := by
    conv_lhs => rw [hnorm, ← htsum_ite,
      ← Summable.tsum_sub hsq hite, ← tsum_mul_left]
  rw [hleft, hform]
  refine Summable.tsum_mono ((hsq.sub hite).mul_left μ) ?_ ?_
  · have h := lp.summable_inner (𝕜 := ℝ) x.1
      (interactingHamiltonian ω lam x)
    refine h.congr fun c => ?_
    show interactingHamiltonianEnergy ω lam c * x.1 c * x.1 c
      = interactingHamiltonianEnergy ω lam c * (x.1 c) ^ 2
    ring
  · intro c
    by_cases hc : c = 0
    · subst hc
      simp [interactingHamiltonianEnergy_vacuum]
    · simp only [hc, ↓reduceIte, sub_zero]
      have hE := interactingHamiltonianEnergy_ge_gap_of_ne_zero
        hμ0 hμ hlam hc
      exact mul_le_mul_of_nonneg_right hE (sq_nonneg _)

/-- Positive frequencies and repulsive coupling: the
completed interacting kernel is exactly the vacuum line. -/
theorem interactingHamiltonian_kernel_vacuum_line
    {ω : ℕ → ℝ} {lam : ℝ} (hω : ∀ i, 0 < ω i)
    (hlam : 0 ≤ lam)
    {x : (interactingHamiltonian ω lam).domain}
    (hx : interactingHamiltonian ω lam x = 0) :
    x.1 = x.1 0 • lp.single 2 0 1 := by
  ext c
  by_cases hc : c = 0
  · subst hc
    simp
  · have hcoord := congrArg
      (fun y : OccupationHilbert => y c) hx
    simp only [interactingHamiltonian, lp.coeFn_zero,
      Pi.zero_apply] at hcoord
    have hE : interactingHamiltonianEnergy ω lam c ≠ 0 :=
      ne_of_gt (interactingHamiltonianEnergy_pos_of_ne_zero hω hlam hc)
    have hxc : x.1 c = 0 :=
      (mul_eq_zero.mp hcoord).resolve_left hE
    simp [hxc, hc]

theorem interactingHamiltonian_eigenvalue_is_energy
    {ω : ℕ → ℝ} {lam : ℝ}
    {x : (interactingHamiltonian ω lam).domain}
    {e : ℝ} (hx : x.1 ≠ 0)
    (heig : interactingHamiltonian ω lam x = e • x.1) :
    ∃ c, interactingHamiltonianEnergy ω lam c = e :=
  diagonalOperator_eigenvalue_mem_range hx heig

/-- Spectral seat: unit gap persists under repulsive
coupling. -/
theorem interactingHamiltonian_spectral_form_ge
    (k : ℕ → Fin 3 → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (x : (interactingHamiltonian
      (fun m => modeOmega (k m)) lam).domain) :
    ‖x.1‖ ^ 2 - (x.1 0) ^ 2
      ≤ inner ℝ x.1
          (interactingHamiltonian
            (fun m => modeOmega (k m)) lam x) := by
  have h := interactingHamiltonian_form_ge_gap zero_le_one
    (fun m => modeOmega_ge_one (k m)) hlam x
  simpa using h

theorem interactingHamiltonian_truncation_tendsto
    (ω : ℕ → ℝ) (lam : ℝ)
    (x : (interactingHamiltonian ω lam).domain) :
    Tendsto
      (fun s : Finset (ℕ →₀ ℕ) =>
        (∑ c ∈ s, lp.single 2 c (x.1 c),
          ∑ c ∈ s, lp.single 2 c
            (interactingHamiltonianEnergy ω lam c * x.1 c)))
      atTop (𝓝 (x.1, interactingHamiltonian ω lam x)) :=
  diagonalOperator_truncation_tendsto _ x

/-! ## Kills: attractive coupling -/

/-- Kill: attractive coupling makes the interacting energy
unbounded below -- same-mode pile-up wins quadratically.
No ground state, no gap persistence in general. -/
theorem interactingHamiltonianEnergy_attractive_unbounded_below
    {lam : ℝ} (hlam : lam < 0) (C : ℝ) :
    ∃ n : ℕ →₀ ℕ,
      interactingHamiltonianEnergy (fun _ => 0) lam n < C := by
  obtain ⟨m, hm⟩ := exists_nat_gt
    (max 2 (2 * |C| / (-lam) + 1))
  refine ⟨Finsupp.single 0 m, ?_⟩
  have hm2 : (2 : ℝ) ≤ m :=
    le_of_lt (lt_of_le_of_lt (le_max_left _ _) hm)
  have hmC : 2 * |C| / (-lam) + 1 < m :=
    lt_of_le_of_lt (le_max_right _ _) hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hE : interactingHamiltonianEnergy (fun _ => 0) lam
        (Finsupp.single 0 m)
      = lam * ((m : ℝ) * ((m : ℝ) - 1) / 2) := by
    rw [interactingHamiltonianEnergy, pairCount_single_mul 0 m
      (by exact_mod_cast ne_of_gt hmpos)]
    simp [occupationEnergy]
  rw [hE]
  have hpair : (m : ℝ) / 2
      ≤ (m : ℝ) * ((m : ℝ) - 1) / 2 := by nlinarith
  have hmul : lam * ((m : ℝ) * ((m : ℝ) - 1) / 2)
      ≤ lam * ((m : ℝ) / 2) :=
    mul_le_mul_of_nonpos_left hpair (le_of_lt hlam)
  refine lt_of_le_of_lt hmul ?_
  have h1 : 2 * |C| / (-lam) < m := by linarith
  have h2 : 2 * |C| < m * (-lam) := by
    rw [div_lt_iff₀ (by linarith : (0:ℝ) < -lam)] at h1
    linarith [h1]
  have h3 : |C| < (-lam) * (m / 2) := by linarith
  have h4 : -C ≤ |C| := neg_le_abs C
  linarith

/-- Kill: at constant unit frequency with coupling below
`-2`, positivity dies on the double-occupancy
configuration. -/
theorem interactingHamiltonian_attractive_not_positive
    {lam : ℝ} (hlam : lam < -2) :
    ∃ x : (interactingHamiltonian (fun _ => 1) lam).domain,
      inner ℝ x.1
        (interactingHamiltonian (fun _ => 1) lam x) < 0 := by
  refine diagonalOperator_negative_weight_not_positive
    (a := interactingHamiltonianEnergy (fun _ => 1) lam)
    (i := Finsupp.single 0 2) ?_
  rw [interactingHamiltonianEnergy_double_same]
  simp
  linarith

/-- Assembled: the completed interacting Hamiltonian is
densely defined, closed, and self-adjoint for every
coupling, with configuration eigenvectors, vacuum and
single quanta untouched, double occupancy shifted by the
coupling, repulsive gap persistence, and finite-support
graph-norm approximation. -/
theorem interacting_hamiltonian_seat {ω : ℕ → ℝ}
    {μ lam : ℝ} (hμ0 : 0 ≤ μ) (hμ : ∀ i, μ ≤ ω i)
    (hlam : 0 ≤ lam) :
    IsSelfAdjoint (interactingHamiltonian ω lam)
    ∧ (interactingHamiltonian ω lam).IsClosed
    ∧ Dense ((interactingHamiltonian ω lam).domain :
        Set OccupationHilbert)
    ∧ (∀ c : ℕ →₀ ℕ,
        interactingHamiltonian ω lam
            ⟨lp.single 2 c 1,
              single_mem_diagonalDomain _ c 1⟩
          = interactingHamiltonianEnergy ω lam c
              • lp.single 2 c 1)
    ∧ (∀ j : ℕ,
        interactingHamiltonian ω lam
            ⟨lp.single 2 (Finsupp.single j 1) 1,
              single_mem_diagonalDomain _ _ 1⟩
          = ω j • lp.single 2 (Finsupp.single j 1) 1)
    ∧ (∀ j : ℕ,
        interactingHamiltonian ω lam
            ⟨lp.single 2 (Finsupp.single j 2) 1,
              single_mem_diagonalDomain _ _ 1⟩
          = (2 * ω j + lam)
              • lp.single 2 (Finsupp.single j 2) 1)
    ∧ (∀ x : (interactingHamiltonian ω lam).domain,
        μ * (‖x.1‖ ^ 2 - (x.1 0) ^ 2)
          ≤ inner ℝ x.1
              (interactingHamiltonian ω lam x))
    ∧ (∀ x : (interactingHamiltonian ω lam).domain,
        Tendsto
          (fun s : Finset (ℕ →₀ ℕ) =>
            (∑ c ∈ s, lp.single 2 c (x.1 c),
              ∑ c ∈ s, lp.single 2 c
                (interactingHamiltonianEnergy ω lam c * x.1 c)))
          atTop
          (𝓝 (x.1, interactingHamiltonian ω lam x))) :=
  ⟨interactingHamiltonian_isSelfAdjoint ω lam,
    interactingHamiltonian_isClosed ω lam,
    interactingHamiltonian_domain_dense ω lam,
    fun c => interactingHamiltonian_config_eigenvector
      ω lam c,
    fun j =>
      interactingHamiltonian_single_quantum_eigenvector
        ω lam j,
    fun j =>
      interactingHamiltonian_double_quantum_eigenvector
        ω lam j,
    fun x => interactingHamiltonian_form_ge_gap
      hμ0 hμ hlam x,
    fun x => interactingHamiltonian_truncation_tendsto
      ω lam x⟩

end ThetLogos
