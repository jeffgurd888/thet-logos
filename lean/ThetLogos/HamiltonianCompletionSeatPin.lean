import ThetLogos.MeasureRealizationSeatPin
import ThetLogos.HamiltonianGapSeatPin
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries

/-!
# Ledger 356 — Hamiltonian completion
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledgers 350--355 named Hamiltonian completion as frontier:
ledger 350 built the diagonal Hamiltonian only as a
quadratic form on finitely supported states, with no
completed Hilbert space and no self-adjoint operator. This
brick completes it at the countable occupation seat, fence
on its face.

The completed state space is the real Hilbert space
`ℓ²` over occupation configurations. For real weights
`a`, the diagonal operator has the maximal weighted
domain `{x | (aᵢxᵢ) ∈ ℓ²}` and acts coordinatewise by
multiplication by `aᵢ`. We prove outright that this
operator is densely defined, closed, and self-adjoint in
Mathlib's `LinearPMap` sense: its adjoint has exactly the
same domain and the same coordinate action. Finite-support
states lie in the domain, are dense, and approximate every
domain vector in graph norm by coordinate truncations, so
the finite sector of ledger 350 is a core seat for the
completed operator.

Instantiating the weights at occupation energies gives
the completed occupation Hamiltonian. The vacuum and every
single-quantum configuration are eigenvectors; every
configuration is an eigenvector with its ledger-350
energy. For frequencies bounded below by `μ ≥ 0`, the
completed quadratic form obeys the same gap inequality
as ledger 350, now for every vector in the maximal
domain. For positive frequencies the kernel is exactly
the vacuum line. The spectral seat has unit gap.

Kills at full volume: an unbounded weight sequence gives
an unbounded operator on unit basis vectors and a proper
domain, so completion does not make the Hamiltonian
bounded or everywhere defined; a zero frequency gives a
nonzero kernel vector; a negative frequency destroys
positivity; bounded weights are the opposite seat, where
the domain is everything. No eigenvalue occurs outside
the range of configuration energies.

FENCE ON ITS FACE: the free diagonal occupation
Hamiltonian on the completed real `ℓ²` configuration
space only. No interacting Hamiltonian, no OS bundle
inhabited, no represented field, no represented-theory
mass gap, NOT continuum QFT/Yang--Mills/Clay. Euclidean
covariance (E1, the single-mode rotation witness of
ledger 338) stands.
FRONTIER: Laplace uniqueness, Gaussian converse at the
marginal seat, interacting Hamiltonian.
-/
open Filter Topology
open scoped LinearPMap ENNReal

namespace ThetLogos

/-! ## The completed diagonal operator -/

/-- Real square-summable sequences over an index type. -/
abbrev DiagHilbert (α : Type*) := lp (fun _ : α => ℝ) 2

/-- Maximal domain of the diagonal multiplication operator
with real weights `a`. -/
def diagonalDomain {α : Type*} (a : α → ℝ) :
    Submodule ℝ (DiagHilbert α) where
  carrier := {x | Memℓp (fun i => a i * x i) 2}
  zero_mem' := by
    have hfun : (fun i => a i * (0 : DiagHilbert α) i) = 0 := by
      funext i
      simp
    rw [Set.mem_ofPred_eq, hfun]
    exact zero_memℓp
  add_mem' {x y} hx hy := by
    have h := hx.add hy
    have hfun : (fun i => a i * (x + y) i)
        = (fun i => a i * x i) + (fun i => a i * y i) := by
      funext i
      simp [mul_add]
    rw [Set.mem_ofPred_eq, hfun]
    exact h
  smul_mem' c x hx := by
    have h := hx.const_smul c
    have hfun : (fun i => a i * (c • x) i)
        = c • (fun i => a i * x i) := by
      funext i
      simp [mul_assoc, mul_comm c]
    rw [Set.mem_ofPred_eq, hfun]
    exact h

/-- The completed diagonal operator, as a partially
defined linear operator on `ℓ²`. -/
def diagonalOperator {α : Type*} (a : α → ℝ) :
    DiagHilbert α →ₗ.[ℝ] DiagHilbert α where
  domain := diagonalDomain a
  toFun :=
    { toFun := fun x => ⟨fun i => a i * x.1 i, x.2⟩
      map_add' := by
        intro x y
        ext i
        show a i * (x.1 + y.1) i
          = a i * x.1 i + a i * y.1 i
        simp [mul_add]
      map_smul' := by
        intro c x
        ext i
        simp [mul_assoc, mul_comm c] }

theorem mem_diagonalDomain_iff {α : Type*} {a : α → ℝ}
    {x : DiagHilbert α} :
    x ∈ diagonalDomain a ↔ Memℓp (fun i => a i * x i) 2 :=
  Iff.rfl

theorem diagonalOperator_domain {α : Type*} (a : α → ℝ) :
    (diagonalOperator a).domain = diagonalDomain a :=
  rfl

theorem diagonalOperator_apply_apply {α : Type*}
    (a : α → ℝ) (x : (diagonalOperator a).domain) (i : α) :
    diagonalOperator a x i = a i * x.1 i :=
  rfl

theorem single_mem_diagonalDomain {α : Type*}
    [DecidableEq α] (a : α → ℝ) (i : α) (c : ℝ) :
    lp.single 2 i c ∈ diagonalDomain a := by
  rw [mem_diagonalDomain_iff]
  apply memℓp_gen
  apply summable_of_ne_finset_zero (s := {i})
  intro j hj
  have hji : j ≠ i := by simpa using hj
  simp [lp.single_apply, Pi.single_eq_of_ne hji]

theorem diagonalOperator_single {α : Type*}
    [DecidableEq α] (a : α → ℝ) (i : α) (c : ℝ) :
    diagonalOperator a
        ⟨lp.single 2 i c, single_mem_diagonalDomain a i c⟩
      = a i • lp.single 2 i c := by
  ext j
  by_cases h : j = i
  · subst h
    simp [diagonalOperator_apply_apply]
  · simp [diagonalOperator_apply_apply, lp.single_apply, h]

theorem finite_sum_single_mem_diagonalDomain {α : Type*}
    [DecidableEq α] (a : α → ℝ) (x : DiagHilbert α)
    (s : Finset α) :
    (∑ i ∈ s, lp.single 2 i (x i)) ∈ diagonalDomain a :=
  Submodule.sum_mem _ fun i _ =>
    single_mem_diagonalDomain a i (x i)

theorem diagonalOperator_finite_sum_single {α : Type*}
    [DecidableEq α] (a : α → ℝ) (x : DiagHilbert α)
    (s : Finset α) :
    diagonalOperator a
        ⟨∑ i ∈ s, lp.single 2 i (x i),
          finite_sum_single_mem_diagonalDomain a x s⟩
      = ∑ i ∈ s, lp.single 2 i (a i * x i) := by
  ext j
  simp only [diagonalOperator_apply_apply, lp.coeFn_sum,
    Finset.sum_apply, lp.single_apply, Pi.single_apply]
  rw [Finset.sum_ite_eq s j (fun i => x i),
    Finset.sum_ite_eq s j (fun i => a i * x i)]
  by_cases hj : j ∈ s <;> simp [hj]

/-- Finite-support truncations converge to every vector;
hence the maximal diagonal domain is dense. -/
theorem diagonalDomain_dense {α : Type*}
    [DecidableEq α] (a : α → ℝ) :
    Dense ((diagonalOperator a).domain :
      Set (DiagHilbert α)) := by
  intro x
  have hsum := lp.hasSum_single (p := (2 : ℝ≥0∞))
    (by simp) x
  have htend : Tendsto
      (fun s : Finset α => ∑ i ∈ s, lp.single 2 i (x i))
      atTop (𝓝 x) := hsum
  apply mem_closure_of_tendsto htend
  filter_upwards with s
  exact finite_sum_single_mem_diagonalDomain a x s

/-- Truncations of a domain vector converge in graph
norm: both the vector and its diagonal image are limits
of their finite-support truncations. -/
theorem diagonalOperator_truncation_tendsto {α : Type*}
    [DecidableEq α] (a : α → ℝ)
    (x : (diagonalOperator a).domain) :
    Tendsto
      (fun s : Finset α =>
        (∑ i ∈ s, lp.single 2 i (x.1 i),
          ∑ i ∈ s, lp.single 2 i (a i * x.1 i)))
      atTop (𝓝 (x.1, diagonalOperator a x)) := by
  apply Tendsto.prodMk_nhds
  · exact lp.hasSum_single (p := (2 : ℝ≥0∞)) (by simp) x.1
  · have h := lp.hasSum_single (p := (2 : ℝ≥0∞))
      (by simp) (diagonalOperator a x)
    exact h

/-- The diagonal operator is formally self-adjoint on its
maximal domain. -/
theorem diagonalOperator_isFormalAdjoint {α : Type*}
    (a : α → ℝ) :
    (diagonalOperator a).IsFormalAdjoint
      (diagonalOperator a) := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  simp only [diagonalOperator_apply_apply, RCLike.inner_apply,
    conj_trivial]
  ring

/-- Every vector in the adjoint domain already lies in
the maximal weighted domain.  Testing against basis
vectors identifies the adjoint action coordinatewise. -/
theorem diagonalOperator_adjoint_domain_le {α : Type*}
    [DecidableEq α] (a : α → ℝ) :
    (diagonalOperator a)†.domain ≤ diagonalDomain a := by
  intro y hy
  have hdense := diagonalDomain_dense a
  have hformal := LinearPMap.adjoint_isFormalAdjoint
    (T := diagonalOperator a) hdense
  set w := (diagonalOperator a)† ⟨y, hy⟩ with hw
  have hcoord : ∀ i, a i * y i = w i := by
    intro i
    have h := hformal ⟨y, hy⟩
      ⟨lp.single 2 i 1, single_mem_diagonalDomain a i 1⟩
    rw [diagonalOperator_single] at h
    simp [inner_smul_right, lp.inner_single_right] at h
    -- `h : ⟪w, eᵢ⟫ = ⟪y, aᵢ • eᵢ⟫`, both sides coordinates.
    simpa [mul_comm] using h.symm
  rw [mem_diagonalDomain_iff]
  have hwmem : Memℓp (fun i => w i) 2 := lp.memℓp w
  simpa [hcoord] using hwmem

/-- The adjoint action is the same coordinatewise
multiplication. -/
theorem diagonalOperator_adjoint_apply {α : Type*}
    [DecidableEq α] (a : α → ℝ)
    (y : (diagonalOperator a)†.domain) :
    (diagonalOperator a)† y
      = diagonalOperator a
          ⟨y.1, diagonalOperator_adjoint_domain_le a y.2⟩ := by
  have hdense := diagonalDomain_dense a
  have hformal := LinearPMap.adjoint_isFormalAdjoint
    (T := diagonalOperator a) hdense
  ext i
  have h := hformal y
    ⟨lp.single 2 i 1, single_mem_diagonalDomain a i 1⟩
  rw [diagonalOperator_single] at h
  simp [inner_smul_right, lp.inner_single_right,
    diagonalOperator_apply_apply] at h ⊢
  simpa [mul_comm] using h

/-- **Self-adjointness outright.**  The maximal diagonal
operator equals its adjoint. -/
theorem diagonalOperator_isSelfAdjoint {α : Type*}
    [DecidableEq α] (a : α → ℝ) :
    IsSelfAdjoint (diagonalOperator a) := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply LinearPMap.ext
  · apply le_antisymm
    · exact diagonalOperator_adjoint_domain_le a
    · intro y hy
      have h := (diagonalOperator_isFormalAdjoint a).le_adjoint
        (hT := diagonalDomain_dense a)
      exact h.1 hy
  · intro x hxadj hxdom
    have h := diagonalOperator_adjoint_apply a ⟨x, hxadj⟩
    simpa using h

theorem diagonalOperator_isClosed {α : Type*}
    [DecidableEq α] (a : α → ℝ) :
    (diagonalOperator a).IsClosed :=
  (diagonalOperator_isSelfAdjoint a).isClosed

theorem diagonalOperator_adjoint_eq {α : Type*}
    [DecidableEq α] (a : α → ℝ) :
    (diagonalOperator a)† = diagonalOperator a :=
  LinearPMap.isSelfAdjoint_def.mp
    (diagonalOperator_isSelfAdjoint a)


/-! ## Completed form, eigenvalues, and boundedness seats -/

theorem diagonalOperator_inner_self_eq_tsum {α : Type*}
    (a : α → ℝ) (x : (diagonalOperator a).domain) :
    inner ℝ x.1 (diagonalOperator a x)
      = ∑' i, a i * (x.1 i) ^ 2 := by
  rw [lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  simp [diagonalOperator_apply_apply]
  ring

theorem diagHilbert_norm_sq_eq_tsum {α : Type*}
    (x : DiagHilbert α) :
    ‖x‖ ^ 2 = ∑' i, (x i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  simp [sq]

theorem diagHilbert_summable_sq {α : Type*}
    (x : DiagHilbert α) :
    Summable fun i => (x i) ^ 2 := by
  have h := lp.summable_inner (𝕜 := ℝ) x x
  simpa [sq] using h

theorem diagonalOperator_inner_self_nonneg {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    (x : (diagonalOperator a).domain) :
    0 ≤ inner ℝ x.1 (diagonalOperator a x) := by
  rw [diagonalOperator_inner_self_eq_tsum]
  exact tsum_nonneg fun i =>
    mul_nonneg (ha i) (sq_nonneg _)

theorem diagonalOperator_form_ge {α : Type*}
    {a : α → ℝ} {μ : ℝ} (ha : ∀ i, μ ≤ a i)
    (x : (diagonalOperator a).domain) :
    μ * ‖x.1‖ ^ 2
      ≤ inner ℝ x.1 (diagonalOperator a x) := by
  rw [diagHilbert_norm_sq_eq_tsum,
    diagonalOperator_inner_self_eq_tsum, ← tsum_mul_left]
  refine Summable.tsum_mono
    ((diagHilbert_summable_sq x.1).mul_left μ) ?_ ?_
  · have h := lp.summable_inner (𝕜 := ℝ) x.1
      (diagonalOperator a x)
    refine h.congr fun i => ?_
    simp [diagonalOperator_apply_apply]
    ring
  · intro i
    have h := mul_le_mul_of_nonneg_right (ha i)
      (sq_nonneg (x.1 i))
    simpa [mul_comm] using h

/-- No eigenvalue outside the range of the weights. -/
theorem diagonalOperator_eigenvalue_mem_range {α : Type*}
    {a : α → ℝ} {x : (diagonalOperator a).domain} {lam : ℝ}
    (hx : x.1 ≠ 0)
    (heig : diagonalOperator a x = lam • x.1) :
    ∃ i, a i = lam := by
  obtain ⟨i, hi⟩ : ∃ i, x.1 i ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext i
    simp [h i]
  refine ⟨i, ?_⟩
  have h := congrArg (fun y : DiagHilbert α => y i) heig
  simp only [diagonalOperator_apply_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul] at h
  have h' : x.1 i * a i = x.1 i * lam := by
    rw [mul_comm (x.1 i) (a i), mul_comm (x.1 i) lam]
    exact h
  exact mul_left_cancel₀ hi h'

theorem diagonalOperator_domain_eq_top_of_bounded
    {α : Type*} {a : α → ℝ} {C : ℝ}
    (ha : ∀ i, |a i| ≤ C) :
    diagonalDomain a = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro x
  rw [mem_diagonalDomain_iff]
  set B := max C 0 with hB
  have hB0 : 0 ≤ B := le_max_right C 0
  have hbound : ∀ i, ‖a i * x i‖ ≤ ‖B * x i‖ := by
    intro i
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg hB0]
    exact mul_le_mul_of_nonneg_right
      ((ha i).trans (le_max_left C 0)) (abs_nonneg _)
  exact Memℓp.mono' ((lp.memℓp x).const_mul B) hbound

theorem diagonalOperator_constant_domain_eq_top
    {α : Type*} (c : ℝ) :
    diagonalDomain (fun _ : α => c) = ⊤ :=
  diagonalOperator_domain_eq_top_of_bounded
    (C := |c|) fun _ => le_rfl

/-- Kill: unbounded weights make the completed operator
unbounded on unit basis vectors. -/
theorem diagonalOperator_unbounded_of_unbounded_weights
    {α : Type*} [DecidableEq α] {a : α → ℝ}
    (ha : ∀ C : ℝ, ∃ i, C < |a i|) :
    ¬ ∃ C : ℝ, ∀ x : (diagonalOperator a).domain,
        ‖diagonalOperator a x‖ ≤ C * ‖x.1‖ := by
  rintro ⟨C, hC⟩
  obtain ⟨i, hi⟩ := ha C
  have h := hC ⟨lp.single 2 i 1,
    single_mem_diagonalDomain a i 1⟩
  rw [diagonalOperator_single] at h
  simp [norm_smul, lp.norm_single] at h
  linarith

/-- Kill: for weights `aₙ = n`, the vector `1/(n+1)` is
in `ℓ²` but outside the maximal domain. -/
theorem diagonalOperator_natCast_domain_ne_top :
    diagonalDomain (fun n : ℕ => (n : ℝ)) ≠ ⊤ := by
  intro htop
  have hxmem : Memℓp (fun n : ℕ => 1 / ((n : ℝ) + 1)) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    have h := (summable_nat_add_iff 1).mpr
      ((Real.summable_one_div_nat_pow).mpr (by norm_num : 1 < 2))
    refine h.congr fun n => ?_
    simp [Real.norm_eq_abs]
  set x : DiagHilbert ℕ :=
    ⟨fun n => 1 / ((n : ℝ) + 1), hxmem⟩ with hx
  have hxdom : x ∈ diagonalDomain (fun n : ℕ => (n : ℝ)) := by
    rw [htop]
    exact Submodule.mem_top
  rw [mem_diagonalDomain_iff] at hxdom
  rw [memℓp_gen_iff (by norm_num)] at hxdom
  have htend := hxdom.tendsto_atTop_zero
  have hge : ∀ᶠ n : ℕ in atTop,
      (1 : ℝ) / 4 ≤ ‖(n : ℝ) * x n‖ ^ (2 : ℝ≥0∞).toReal := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hfrac : (1 : ℝ) / 2 ≤ (n : ℝ) / ((n : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hnorm : ‖(n : ℝ) * x n‖ = (n : ℝ) / ((n : ℝ) + 1) := by
      have hnn : (0:ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) :=
        div_nonneg (Nat.cast_nonneg n) (by positivity)
      simp [hx, Real.norm_eq_abs, div_eq_mul_inv,
        abs_of_nonneg (show (0:ℝ) ≤ (n : ℝ) + 1 by positivity)]
    rw [hnorm]
    norm_num
    nlinarith [hfrac, sq_nonneg ((n : ℝ) / ((n : ℝ) + 1))]
  have hle := htend.eventually (gt_mem_nhds (by norm_num :
    (0 : ℝ) < 1 / 4))
  obtain ⟨n, hn1, hn2⟩ := (hge.and hle).exists
  linarith

/-- Kill: a zero weight gives a nonzero kernel vector. -/
theorem diagonalOperator_zero_weight_kernel {α : Type*}
    [DecidableEq α] {a : α → ℝ} {i : α} (hi : a i = 0) :
    ∃ x : (diagonalOperator a).domain,
      x.1 ≠ 0 ∧ diagonalOperator a x = 0 := by
  refine ⟨⟨lp.single 2 i 1,
    single_mem_diagonalDomain a i 1⟩, ?_, ?_⟩
  · intro h
    have := congrArg (fun y : DiagHilbert α => y i) h
    simp at this
  · rw [diagonalOperator_single, hi]
    simp

/-- Kill: a negative weight destroys positivity. -/
theorem diagonalOperator_negative_weight_not_positive
    {α : Type*} [DecidableEq α] {a : α → ℝ} {i : α}
    (hi : a i < 0) :
    ∃ x : (diagonalOperator a).domain,
      inner ℝ x.1 (diagonalOperator a x) < 0 := by
  refine ⟨⟨lp.single 2 i 1,
    single_mem_diagonalDomain a i 1⟩, ?_⟩
  rw [diagonalOperator_single]
  simp [inner_smul_right]
  exact hi

/-! ## The completed occupation Hamiltonian -/

/-- Completed state space: `ℓ²` over occupation
configurations. -/
abbrev OccupationHilbert := DiagHilbert (ℕ →₀ ℕ)

/-- The completed occupation Hamiltonian: the maximal
diagonal operator with occupation-energy weights. -/
def completedHamiltonian (ω : ℕ → ℝ) :
    OccupationHilbert →ₗ.[ℝ] OccupationHilbert :=
  diagonalOperator (occupationEnergy ω)

theorem completedHamiltonian_isSelfAdjoint (ω : ℕ → ℝ) :
    IsSelfAdjoint (completedHamiltonian ω) :=
  diagonalOperator_isSelfAdjoint _

theorem completedHamiltonian_isClosed (ω : ℕ → ℝ) :
    (completedHamiltonian ω).IsClosed :=
  diagonalOperator_isClosed _

theorem completedHamiltonian_domain_dense (ω : ℕ → ℝ) :
    Dense ((completedHamiltonian ω).domain :
      Set OccupationHilbert) :=
  diagonalDomain_dense _

theorem completedHamiltonian_adjoint_eq (ω : ℕ → ℝ) :
    (completedHamiltonian ω)† = completedHamiltonian ω :=
  diagonalOperator_adjoint_eq _

/-- Every occupation configuration is an eigenvector of
the completed Hamiltonian with its ledger-350 energy. -/
theorem completedHamiltonian_config_eigenvector
    (ω : ℕ → ℝ) (c : ℕ →₀ ℕ) :
    completedHamiltonian ω
        ⟨lp.single 2 c 1, single_mem_diagonalDomain _ c 1⟩
      = occupationEnergy ω c • lp.single 2 c 1 :=
  diagonalOperator_single _ c 1

theorem completedHamiltonian_vacuum_eigenvector
    (ω : ℕ → ℝ) :
    completedHamiltonian ω
        ⟨lp.single 2 0 1, single_mem_diagonalDomain _ 0 1⟩
      = 0 := by
  rw [completedHamiltonian_config_eigenvector,
    occupationEnergy_zero_config]
  simp

theorem completedHamiltonian_single_quantum_eigenvector
    (ω : ℕ → ℝ) (j : ℕ) :
    completedHamiltonian ω
        ⟨lp.single 2 (Finsupp.single j 1) 1,
          single_mem_diagonalDomain _ _ 1⟩
      = ω j • lp.single 2 (Finsupp.single j 1) 1 := by
  rw [completedHamiltonian_config_eigenvector,
    occupationEnergy_single]

/-- The ledger-350 gap inequality, completed: it holds
for every vector in the maximal domain. -/
theorem completedHamiltonian_form_ge_gap {ω : ℕ → ℝ}
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : ∀ i, μ ≤ ω i)
    (x : (completedHamiltonian ω).domain) :
    μ * (‖x.1‖ ^ 2 - (x.1 0) ^ 2)
      ≤ inner ℝ x.1 (completedHamiltonian ω x) := by
  have hform : inner ℝ x.1 (completedHamiltonian ω x)
      = ∑' c, occupationEnergy ω c * (x.1 c) ^ 2 :=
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
      (completedHamiltonian ω x)
    refine h.congr fun c => ?_
    show occupationEnergy ω c * x.1 c * x.1 c
      = occupationEnergy ω c * (x.1 c) ^ 2
    ring
  · intro c
    by_cases hc : c = 0
    · subst hc
      simp [occupationEnergy_zero_config]
    · simp only [hc, ↓reduceIte, sub_zero]
      have hE := occupationEnergy_ge_gap_of_ne_zero hμ0 hμ hc
      exact mul_le_mul_of_nonneg_right hE (sq_nonneg _)

theorem completedHamiltonian_form_nonneg {ω : ℕ → ℝ}
    (hω : ∀ i, 0 ≤ ω i)
    (x : (completedHamiltonian ω).domain) :
    0 ≤ inner ℝ x.1 (completedHamiltonian ω x) :=
  diagonalOperator_inner_self_nonneg
    (fun c => occupationEnergy_nonneg hω c) x

/-- Positive frequencies: the completed kernel is exactly
the vacuum line. -/
theorem completedHamiltonian_kernel_vacuum_line
    {ω : ℕ → ℝ} (hω : ∀ i, 0 < ω i)
    {x : (completedHamiltonian ω).domain}
    (hx : completedHamiltonian ω x = 0) :
    x.1 = x.1 0 • lp.single 2 0 1 := by
  ext c
  by_cases hc : c = 0
  · subst hc
    simp
  · have hcoord := congrArg (fun y : OccupationHilbert => y c) hx
    simp only [completedHamiltonian, lp.coeFn_zero,
      Pi.zero_apply] at hcoord
    have hE : occupationEnergy ω c ≠ 0 :=
      ne_of_gt (occupationEnergy_pos_of_ne_zero hω hc)
    have hxc : x.1 c = 0 :=
      (mul_eq_zero.mp hcoord).resolve_left hE
    simp [hxc, hc]

theorem completedHamiltonian_eigenvalue_is_energy
    {ω : ℕ → ℝ} {x : (completedHamiltonian ω).domain}
    {lam : ℝ} (hx : x.1 ≠ 0)
    (heig : completedHamiltonian ω x = lam • x.1) :
    ∃ c, occupationEnergy ω c = lam :=
  diagonalOperator_eigenvalue_mem_range hx heig

/-- Spectral seat: the completed Hamiltonian at
`ωₙ = √(|kₙ|²+1)` obeys the unit-gap form inequality. -/
theorem completedHamiltonian_spectral_form_ge
    (k : ℕ → Fin 3 → ℝ)
    (x : (completedHamiltonian
      (fun m => modeOmega (k m))).domain) :
    ‖x.1‖ ^ 2 - (x.1 0) ^ 2
      ≤ inner ℝ x.1
          (completedHamiltonian
            (fun m => modeOmega (k m)) x) := by
  have h := completedHamiltonian_form_ge_gap zero_le_one
    (fun m => modeOmega_ge_one (k m)) x
  simpa using h

/-- Finite-support truncations approximate every completed
domain vector in graph norm: the ledger-350 finite sector
is a core seat. -/
theorem completedHamiltonian_truncation_tendsto
    (ω : ℕ → ℝ) (x : (completedHamiltonian ω).domain) :
    Tendsto
      (fun s : Finset (ℕ →₀ ℕ) =>
        (∑ c ∈ s, lp.single 2 c (x.1 c),
          ∑ c ∈ s, lp.single 2 c
            (occupationEnergy ω c * x.1 c)))
      atTop (𝓝 (x.1, completedHamiltonian ω x)) :=
  diagonalOperator_truncation_tendsto _ x

/-- Assembled: the completed occupation Hamiltonian is
densely defined, closed, and self-adjoint, with
configuration eigenvectors, the completed gap inequality,
and finite-support graph-norm approximation. -/
theorem hamiltonian_completion_seat {ω : ℕ → ℝ}
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : ∀ i, μ ≤ ω i) :
    IsSelfAdjoint (completedHamiltonian ω)
    ∧ (completedHamiltonian ω).IsClosed
    ∧ Dense ((completedHamiltonian ω).domain :
        Set OccupationHilbert)
    ∧ (∀ c : ℕ →₀ ℕ,
        completedHamiltonian ω
            ⟨lp.single 2 c 1,
              single_mem_diagonalDomain _ c 1⟩
          = occupationEnergy ω c • lp.single 2 c 1)
    ∧ (∀ x : (completedHamiltonian ω).domain,
        μ * (‖x.1‖ ^ 2 - (x.1 0) ^ 2)
          ≤ inner ℝ x.1 (completedHamiltonian ω x))
    ∧ (∀ x : (completedHamiltonian ω).domain,
        Tendsto
          (fun s : Finset (ℕ →₀ ℕ) =>
            (∑ c ∈ s, lp.single 2 c (x.1 c),
              ∑ c ∈ s, lp.single 2 c
                (occupationEnergy ω c * x.1 c)))
          atTop (𝓝 (x.1, completedHamiltonian ω x))) :=
  ⟨completedHamiltonian_isSelfAdjoint ω,
    completedHamiltonian_isClosed ω,
    completedHamiltonian_domain_dense ω,
    fun c => completedHamiltonian_config_eigenvector ω c,
    fun x => completedHamiltonian_form_ge_gap hμ0 hμ x,
    fun x => completedHamiltonian_truncation_tendsto ω x⟩

end ThetLogos
