import ThetLogos.InteractingHamiltonianSeatPin

/-!
# Ledger 360 — Off-diagonal interaction at the completed seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledger 359 named the off-diagonal interaction at the
completed seat as frontier: its interacting Hamiltonian is
diagonal in the occupation basis. This brick adds the
off-diagonal seat, fence on its face.

First the general bounded seat: if `A` is a self-adjoint
partially defined operator on the completed occupation
Hilbert space and `V` is a bounded self-adjoint operator,
then `A + V` on the unchanged domain `D(A)` is densely
defined, closed, and self-adjoint in Mathlib's
`LinearPMap` sense, with the Kato--Rellich relative bound
at `a = 0`. Applied to ledger 359, every bounded
self-adjoint off-diagonal perturbation of the interacting
Hamiltonian is self-adjoint on exactly the interacting
domain; at zero perturbation ledger 359 is recovered
exactly. For repulsive density--density coupling the gap
form persists up to the explicit loss `‖V‖ * ‖x‖^2`, and
finite-support truncations converge in graph norm.

Then the explicit hopping witness: `hoppingOperator g`
couples the two single-quantum configurations (one quantum
in mode 0, one quantum in mode 1) with amplitude `g` in
both directions and annihilates the vacuum. It is bounded
and self-adjoint, mixes the single-quantum configurations
under the full Hamiltonian, and preserves the vacuum
eigenvector.

Kills at full volume: a one-way (non-self-adjoint) hopping
term destroys formal self-adjointness, so the
self-adjointness hypothesis on the perturbation cannot be
dropped in general; for nonzero hopping amplitude the
single-quantum configuration is no longer an eigenvector;
and at unit frequency with hopping amplitude `g > 1` the
unit-gap form itself dies on the antisymmetric
single-quantum vector. The gap loss is real, not an
artifact of the estimate.

FENCE ON ITS FACE: bounded off-diagonal perturbations of
the completed interacting Hamiltonian only, with the
explicit witness a finite-rank hopping between two
single-quantum configurations. No unbounded
field-polynomial (creation/annihilation) interaction, no
all-mode hopping sum, no OS bundle inhabited, no
represented field, no represented-theory mass gap, NOT
continuum QFT/Yang--Mills/Clay. Euclidean covariance (E1)
stands. FRONTIER: unbounded field-polynomial interaction
at the completed seat, represented field.
-/
open Filter Topology
open scoped LinearPMap ENNReal

namespace ThetLogos

/-! ## Bounded perturbations on the completed seat -/

/-- The sum of a partially defined operator `A` on the
completed occupation Hilbert space and a bounded operator
`V`: domain `D(A)`, value `A x + V x`. -/
noncomputable def completedAddBounded
    (A : OccupationHilbert →ₗ.[ℝ] OccupationHilbert)
    (V : OccupationHilbert →L[ℝ] OccupationHilbert) :
    OccupationHilbert →ₗ.[ℝ] OccupationHilbert where
  domain := A.domain
  toFun := A.toFun + V.toLinearMap.comp A.domain.subtype

theorem completedAddBounded_domain
    (A : OccupationHilbert →ₗ.[ℝ] OccupationHilbert)
    (V : OccupationHilbert →L[ℝ] OccupationHilbert) :
    (completedAddBounded A V).domain = A.domain :=
  rfl

theorem completedAddBounded_apply
    (A : OccupationHilbert →ₗ.[ℝ] OccupationHilbert)
    (V : OccupationHilbert →L[ℝ] OccupationHilbert)
    (x : (completedAddBounded A V).domain) :
    completedAddBounded A V x = A x + V (x : OccupationHilbert) :=
  rfl

theorem completedAddBounded_dense_domain
    {A : OccupationHilbert →ₗ.[ℝ] OccupationHilbert}
    (hA : IsSelfAdjoint A)
    (V : OccupationHilbert →L[ℝ] OccupationHilbert) :
    Dense ((completedAddBounded A V).domain :
      Set OccupationHilbert) :=
  hA.dense_domain

/-- The Kato--Rellich relative bound at `a = 0` for a
bounded perturbation. -/
theorem completedAddBounded_relative_bound_zero
    (A : OccupationHilbert →ₗ.[ℝ] OccupationHilbert)
    (V : OccupationHilbert →L[ℝ] OccupationHilbert)
    (x : (completedAddBounded A V).domain) :
    ‖V (x : OccupationHilbert)‖
      ≤ 0 * ‖A x‖ + ‖V‖ * ‖(x : OccupationHilbert)‖ := by
  have h := ContinuousLinearMap.le_opNorm V (x : OccupationHilbert)
  simpa only [zero_mul, zero_add] using h

theorem completedAddBounded_isFormalAdjoint_self
    {A : OccupationHilbert →ₗ.[ℝ] OccupationHilbert}
    {V : OccupationHilbert →L[ℝ] OccupationHilbert}
    (hA : IsSelfAdjoint A) (hV : IsSelfAdjoint V) :
    (completedAddBounded A V).IsFormalAdjoint
      (completedAddBounded A V) := by
  have hAform : A.IsFormalAdjoint A := by
    have h := LinearPMap.adjoint_isFormalAdjoint
      (T := A) hA.dense_domain
    rwa [LinearPMap.isSelfAdjoint_def.mp hA] at h
  intro x y
  rw [completedAddBounded_apply, completedAddBounded_apply,
    inner_add_left, inner_add_right, hAform x y,
    show inner ℝ (V (x : OccupationHilbert))
          (y : OccupationHilbert)
        = inner ℝ (x : OccupationHilbert)
          (V (y : OccupationHilbert)) from
      hV.isSymmetric (x : OccupationHilbert)
        (y : OccupationHilbert)]

/-- Every vector in the adjoint domain of `A + V` is
already in `D(A)`, with the same value: subtracting the
bounded part moves the adjoint relation back to `A`, and
self-adjointness of `A` closes it. -/
theorem completedAddBounded_adjoint_apply
    {A : OccupationHilbert →ₗ.[ℝ] OccupationHilbert}
    {V : OccupationHilbert →L[ℝ] OccupationHilbert}
    (hA : IsSelfAdjoint A) (hV : IsSelfAdjoint V)
    (y : (completedAddBounded A V)†.domain) :
    ∃ x : (completedAddBounded A V).domain,
      x.1 = y.1 ∧ completedAddBounded A V x
        = (completedAddBounded A V)† y := by
  have hdense : Dense ((completedAddBounded A V).domain :
      Set OccupationHilbert) :=
    completedAddBounded_dense_domain hA V
  have hpair : ∀ a : (completedAddBounded A V).domain,
      inner ℝ ((completedAddBounded A V)† y
          - V (y : OccupationHilbert)) a
        = inner ℝ (y : OccupationHilbert) (A a) := by
    intro a
    have hadj := LinearPMap.adjoint_isFormalAdjoint
      (T := completedAddBounded A V) hdense y a
    rw [inner_sub_left, hadj, completedAddBounded_apply,
      inner_add_right,
      show inner ℝ (V (y : OccupationHilbert))
            (a : OccupationHilbert)
          = inner ℝ (y : OccupationHilbert)
            (V (a : OccupationHilbert)) from
        hV.isSymmetric (y : OccupationHilbert)
          (a : OccupationHilbert),
      add_sub_cancel_right]
  have hyA : (y : OccupationHilbert) ∈ A†.domain :=
    LinearPMap.mem_adjoint_domain_of_exists (T := A)
      (y : OccupationHilbert)
      ⟨(completedAddBounded A V)† y
        - V (y : OccupationHilbert), hpair⟩
  have hval : A† ⟨(y : OccupationHilbert), hyA⟩
      = (completedAddBounded A V)† y
        - V (y : OccupationHilbert) :=
    LinearPMap.adjoint_apply_eq hA.dense_domain
      ⟨(y : OccupationHilbert), hyA⟩ hpair
  have hdom : A†.domain = A.domain :=
    congrArg LinearPMap.domain
      (LinearPMap.isSelfAdjoint_def.mp hA)
  have hy : (y : OccupationHilbert) ∈ A.domain := by
    rwa [hdom] at hyA
  have hswap : A† ⟨(y : OccupationHilbert), hyA⟩
      = A ⟨(y : OccupationHilbert), hy⟩ :=
    (le_of_eq (LinearPMap.isSelfAdjoint_def.mp hA)).2 rfl
  refine ⟨⟨(y : OccupationHilbert), hy⟩, rfl, ?_⟩
  rw [completedAddBounded_apply]
  have hAeq : A ⟨(y : OccupationHilbert), hy⟩
      = (completedAddBounded A V)† y
        - V (y : OccupationHilbert) := by
    rw [← hswap, hval]
  exact (congrArg₂ (· + ·) hAeq rfl).trans
    (sub_add_cancel _ _)

theorem completedAddBounded_adjoint_le
    {A : OccupationHilbert →ₗ.[ℝ] OccupationHilbert}
    {V : OccupationHilbert →L[ℝ] OccupationHilbert}
    (hA : IsSelfAdjoint A) (hV : IsSelfAdjoint V) :
    (completedAddBounded A V)† ≤ completedAddBounded A V := by
  constructor
  · intro y hy
    obtain ⟨x, hx, -⟩ :=
      completedAddBounded_adjoint_apply hA hV ⟨y, hy⟩
    change x.1 = y at hx
    exact hx.symm ▸ x.2
  · intro x y hxy
    obtain ⟨u, hu1, hu2⟩ :=
      completedAddBounded_adjoint_apply hA hV x
    have hy : y = u := Subtype.ext (hxy.symm.trans hu1.symm)
    rw [hy]
    exact hu2.symm

/-- **Bounded perturbation outright.** A bounded
self-adjoint perturbation of a self-adjoint operator on
the completed seat is self-adjoint on the unchanged
domain. -/
theorem completedAddBounded_isSelfAdjoint
    {A : OccupationHilbert →ₗ.[ℝ] OccupationHilbert}
    {V : OccupationHilbert →L[ℝ] OccupationHilbert}
    (hA : IsSelfAdjoint A) (hV : IsSelfAdjoint V) :
    IsSelfAdjoint (completedAddBounded A V) := by
  rw [LinearPMap.isSelfAdjoint_def]
  exact le_antisymm (completedAddBounded_adjoint_le hA hV)
    ((completedAddBounded_isFormalAdjoint_self hA hV).le_adjoint
      (completedAddBounded_dense_domain hA V))

theorem completedAddBounded_isClosed
    {A : OccupationHilbert →ₗ.[ℝ] OccupationHilbert}
    {V : OccupationHilbert →L[ℝ] OccupationHilbert}
    (hA : IsSelfAdjoint A) (hV : IsSelfAdjoint V) :
    (completedAddBounded A V).IsClosed :=
  (completedAddBounded_isSelfAdjoint hA hV).isClosed

theorem completedAddBounded_adjoint_eq
    {A : OccupationHilbert →ₗ.[ℝ] OccupationHilbert}
    {V : OccupationHilbert →L[ℝ] OccupationHilbert}
    (hA : IsSelfAdjoint A) (hV : IsSelfAdjoint V) :
    (completedAddBounded A V)† = completedAddBounded A V :=
  LinearPMap.isSelfAdjoint_def.mp
    (completedAddBounded_isSelfAdjoint hA hV)

theorem completedAddBounded_zero
    (A : OccupationHilbert →ₗ.[ℝ] OccupationHilbert) :
    completedAddBounded A 0 = A := by
  cases A
  simp [completedAddBounded]

/-! ## The off-diagonal Hamiltonian -/

/-- The completed interacting Hamiltonian of ledger 359
plus a bounded off-diagonal perturbation `V`. -/
noncomputable def offDiagonalHamiltonian (ω : ℕ → ℝ) (lam : ℝ)
    (V : OccupationHilbert →L[ℝ] OccupationHilbert) :
    OccupationHilbert →ₗ.[ℝ] OccupationHilbert :=
  completedAddBounded (interactingHamiltonian ω lam) V

theorem offDiagonalHamiltonian_domain (ω : ℕ → ℝ) (lam : ℝ)
    (V : OccupationHilbert →L[ℝ] OccupationHilbert) :
    (offDiagonalHamiltonian ω lam V).domain
      = (interactingHamiltonian ω lam).domain :=
  rfl

theorem offDiagonalHamiltonian_apply (ω : ℕ → ℝ) (lam : ℝ)
    (V : OccupationHilbert →L[ℝ] OccupationHilbert)
    (x : (offDiagonalHamiltonian ω lam V).domain) :
    offDiagonalHamiltonian ω lam V x
      = interactingHamiltonian ω lam x
        + V (x : OccupationHilbert) :=
  rfl

theorem offDiagonalHamiltonian_isSelfAdjoint (ω : ℕ → ℝ)
    (lam : ℝ)
    {V : OccupationHilbert →L[ℝ] OccupationHilbert}
    (hV : IsSelfAdjoint V) :
    IsSelfAdjoint (offDiagonalHamiltonian ω lam V) :=
  completedAddBounded_isSelfAdjoint
    (interactingHamiltonian_isSelfAdjoint ω lam) hV

theorem offDiagonalHamiltonian_isClosed (ω : ℕ → ℝ)
    (lam : ℝ)
    {V : OccupationHilbert →L[ℝ] OccupationHilbert}
    (hV : IsSelfAdjoint V) :
    (offDiagonalHamiltonian ω lam V).IsClosed :=
  completedAddBounded_isClosed
    (interactingHamiltonian_isSelfAdjoint ω lam) hV

theorem offDiagonalHamiltonian_domain_dense (ω : ℕ → ℝ)
    (lam : ℝ)
    (V : OccupationHilbert →L[ℝ] OccupationHilbert) :
    Dense ((offDiagonalHamiltonian ω lam V).domain :
      Set OccupationHilbert) :=
  interactingHamiltonian_domain_dense ω lam

theorem offDiagonalHamiltonian_adjoint_eq (ω : ℕ → ℝ)
    (lam : ℝ)
    {V : OccupationHilbert →L[ℝ] OccupationHilbert}
    (hV : IsSelfAdjoint V) :
    (offDiagonalHamiltonian ω lam V)†
      = offDiagonalHamiltonian ω lam V :=
  completedAddBounded_adjoint_eq
    (interactingHamiltonian_isSelfAdjoint ω lam) hV

theorem offDiagonalHamiltonian_zero_perturbation
    (ω : ℕ → ℝ) (lam : ℝ) :
    offDiagonalHamiltonian ω lam 0
      = interactingHamiltonian ω lam :=
  completedAddBounded_zero _

/-- Gap persistence with explicit loss: for repulsive
density--density coupling, the ledger-359 gap form
persists up to `‖V‖ * ‖x‖^2`. -/
theorem offDiagonalHamiltonian_form_ge_gap {ω : ℕ → ℝ}
    {μ lam : ℝ} (hμ0 : 0 ≤ μ) (hμ : ∀ i, μ ≤ ω i)
    (hlam : 0 ≤ lam)
    (V : OccupationHilbert →L[ℝ] OccupationHilbert)
    (x : (offDiagonalHamiltonian ω lam V).domain) :
    μ * (‖x.1‖ ^ 2 - (x.1 0) ^ 2) - ‖V‖ * ‖x.1‖ ^ 2
      ≤ inner ℝ x.1 (offDiagonalHamiltonian ω lam V x) := by
  rw [offDiagonalHamiltonian_apply, inner_add_right]
  have hgap := interactingHamiltonian_form_ge_gap hμ0 hμ hlam x
  have hV : -‖V‖ * ‖x.1‖ ^ 2
      ≤ inner ℝ x.1 (V (x : OccupationHilbert)) := by
    have h1 : |inner ℝ x.1 (V (x : OccupationHilbert))|
        ≤ ‖x.1‖ * ‖V (x : OccupationHilbert)‖ :=
      abs_real_inner_le_norm _ _
    have h2 : ‖V (x : OccupationHilbert)‖ ≤ ‖V‖ * ‖x.1‖ :=
      ContinuousLinearMap.le_opNorm V _
    have h3 : ‖x.1‖ * ‖V (x : OccupationHilbert)‖
        ≤ ‖V‖ * ‖x.1‖ ^ 2 := by
      calc ‖x.1‖ * ‖V (x : OccupationHilbert)‖
          ≤ ‖x.1‖ * (‖V‖ * ‖x.1‖) :=
            mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ = ‖V‖ * ‖x.1‖ ^ 2 := by ring
    have h4 := neg_abs_le
      (inner ℝ x.1 (V (x : OccupationHilbert)))
    linarith [abs_le.mp (le_trans h1 h3)]
  linarith

/-- Spectral seat: at the mode frequencies of ledger 359
the unit gap persists up to the explicit loss
`‖V‖ * ‖x‖^2`. -/
theorem offDiagonalHamiltonian_spectral_form_ge
    (k : ℕ → Fin 3 → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (V : OccupationHilbert →L[ℝ] OccupationHilbert)
    (x : (offDiagonalHamiltonian
      (fun m => modeOmega (k m)) lam V).domain) :
    ‖x.1‖ ^ 2 - (x.1 0) ^ 2 - ‖V‖ * ‖x.1‖ ^ 2
      ≤ inner ℝ x.1
          (offDiagonalHamiltonian
            (fun m => modeOmega (k m)) lam V x) := by
  have h := offDiagonalHamiltonian_form_ge_gap zero_le_one
    (fun m => modeOmega_ge_one (k m)) hlam V x
  simpa using h

/-- Finite-support truncations converge in graph norm for
the off-diagonal Hamiltonian. -/
theorem offDiagonalHamiltonian_truncation_tendsto
    (ω : ℕ → ℝ) (lam : ℝ)
    (V : OccupationHilbert →L[ℝ] OccupationHilbert)
    (x : (offDiagonalHamiltonian ω lam V).domain) :
    Tendsto
      (fun s : Finset (ℕ →₀ ℕ) =>
        (∑ c ∈ s, lp.single 2 c (x.1 c),
          (∑ c ∈ s, lp.single 2 c
              (interactingHamiltonianEnergy ω lam c * x.1 c))
            + V (∑ c ∈ s, lp.single 2 c (x.1 c))))
      atTop (𝓝 (x.1, offDiagonalHamiltonian ω lam V x)) := by
  have htrunc := interactingHamiltonian_truncation_tendsto ω lam x
  have hfirst : Tendsto
      (fun s : Finset (ℕ →₀ ℕ) =>
        ∑ c ∈ s, lp.single 2 c (x.1 c))
      atTop (𝓝 x.1) :=
    lp.hasSum_single (p := (2 : ℝ≥0∞)) (by simp) x.1
  have hV : Tendsto
      (fun s : Finset (ℕ →₀ ℕ) =>
        V (∑ c ∈ s, lp.single 2 c (x.1 c)))
      atTop (𝓝 (V (x : OccupationHilbert))) :=
    (V.continuous.tendsto _).comp hfirst
  refine Tendsto.prodMk_nhds hfirst ?_
  rw [offDiagonalHamiltonian_apply]
  have hsecond := (continuous_snd.tendsto _).comp htrunc
  simpa using hsecond.add hV

/-! ## The explicit hopping witness -/

/-- Hopping between the two single-quantum configurations:
amplitude `g` from mode 0 to mode 1 and from mode 1 to
mode 0, zero on the orthogonal complement. -/
noncomputable def hoppingOperator (g : ℝ) :
    OccupationHilbert →L[ℝ] OccupationHilbert :=
  g • ((InnerProductSpace.rankOne ℝ
        (lp.single 2 (Finsupp.single 0 1) 1)
        (lp.single 2 (Finsupp.single 1 1) 1)
      + InnerProductSpace.rankOne ℝ
        (lp.single 2 (Finsupp.single 1 1) 1)
        (lp.single 2 (Finsupp.single 0 1) 1)) :
      OccupationHilbert →L[ℝ] OccupationHilbert)

theorem singleQuantumConfig_zero_ne_one :
    (Finsupp.single 0 1 : ℕ →₀ ℕ)
      ≠ Finsupp.single 1 1 := by
  intro h
  have h0 := congrFun (congrArg DFunLike.coe h) 0
  simp at h0

theorem hoppingOperator_apply_single_zero (g : ℝ) :
    hoppingOperator g (lp.single 2 (Finsupp.single 0 1) 1)
      = g • lp.single 2 (Finsupp.single 1 1) 1 := by
  have hne := singleQuantumConfig_zero_ne_one
  simp [hoppingOperator, InnerProductSpace.rankOne_apply,
    lp.inner_single_left, lp.single_apply,
    Pi.single_eq_of_ne (Ne.symm hne)]

theorem hoppingOperator_apply_single_one (g : ℝ) :
    hoppingOperator g (lp.single 2 (Finsupp.single 1 1) 1)
      = g • lp.single 2 (Finsupp.single 0 1) 1 := by
  have hne := singleQuantumConfig_zero_ne_one
  simp [hoppingOperator, InnerProductSpace.rankOne_apply,
    lp.inner_single_left, lp.single_apply,
    Pi.single_eq_of_ne hne]

theorem hoppingOperator_apply_vacuum (g : ℝ) :
    hoppingOperator g (lp.single 2 (0 : ℕ →₀ ℕ) 1) = 0 := by
  simp [hoppingOperator, InnerProductSpace.rankOne_apply,
    lp.inner_single_left, lp.single_apply]

theorem hoppingOperator_isSelfAdjoint (g : ℝ) :
    IsSelfAdjoint (hoppingOperator g) := by
  unfold hoppingOperator IsSelfAdjoint
  simp only [star_smul, ContinuousLinearMap.star_eq_adjoint,
    map_add, InnerProductSpace.adjoint_rankOne,
    RCLike.star_def, conj_trivial]
  rw [add_comm]

theorem hoppingOperator_norm_le (g : ℝ) :
    ‖hoppingOperator g‖ ≤ 2 * |g| := by
  unfold hoppingOperator
  rw [norm_smul, Real.norm_eq_abs]
  have h1 : ‖(InnerProductSpace.rankOne ℝ
        (lp.single 2 (Finsupp.single 0 1) 1)
        (lp.single 2 (Finsupp.single 1 1) 1)
      + InnerProductSpace.rankOne ℝ
        (lp.single 2 (Finsupp.single 1 1) 1)
        (lp.single 2 (Finsupp.single 0 1) 1) :
      OccupationHilbert →L[ℝ] OccupationHilbert)‖ ≤ 2 := by
    refine le_trans (norm_add_le _ _) ?_
    norm_num [InnerProductSpace.norm_rankOne, lp.norm_single]
  calc |g| * ‖(InnerProductSpace.rankOne ℝ
          (lp.single 2 (Finsupp.single 0 1) 1)
          (lp.single 2 (Finsupp.single 1 1) 1)
        + InnerProductSpace.rankOne ℝ
          (lp.single 2 (Finsupp.single 1 1) 1)
          (lp.single 2 (Finsupp.single 0 1) 1) :
        OccupationHilbert →L[ℝ] OccupationHilbert)‖
      ≤ |g| * 2 :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg g)
    _ = 2 * |g| := by ring

/-- The full Hamiltonian with hopping mixes the
single-quantum configuration in mode 0 into mode 1. -/
theorem offDiagonalHamiltonian_hopping_single_zero
    (ω : ℕ → ℝ) (lam g : ℝ) :
    offDiagonalHamiltonian ω lam (hoppingOperator g)
        ⟨lp.single 2 (Finsupp.single 0 1) 1,
          single_mem_diagonalDomain _ _ 1⟩
      = ω 0 • lp.single 2 (Finsupp.single 0 1) 1
        + g • lp.single 2 (Finsupp.single 1 1) 1 := by
  rw [offDiagonalHamiltonian_apply]
  exact congrArg₂ (· + ·)
    (interactingHamiltonian_single_quantum_eigenvector ω lam 0)
    (hoppingOperator_apply_single_zero g)

theorem offDiagonalHamiltonian_hopping_single_one
    (ω : ℕ → ℝ) (lam g : ℝ) :
    offDiagonalHamiltonian ω lam (hoppingOperator g)
        ⟨lp.single 2 (Finsupp.single 1 1) 1,
          single_mem_diagonalDomain _ _ 1⟩
      = ω 1 • lp.single 2 (Finsupp.single 1 1) 1
        + g • lp.single 2 (Finsupp.single 0 1) 1 := by
  rw [offDiagonalHamiltonian_apply]
  exact congrArg₂ (· + ·)
    (interactingHamiltonian_single_quantum_eigenvector ω lam 1)
    (hoppingOperator_apply_single_one g)

theorem offDiagonalHamiltonian_hopping_vacuum
    (ω : ℕ → ℝ) (lam g : ℝ) :
    offDiagonalHamiltonian ω lam (hoppingOperator g)
        ⟨lp.single 2 (0 : ℕ →₀ ℕ) 1,
          single_mem_diagonalDomain _ 0 1⟩
      = 0 := by
  rw [offDiagonalHamiltonian_apply]
  exact (congrArg₂ (· + ·)
    (interactingHamiltonian_vacuum_eigenvector ω lam)
    (hoppingOperator_apply_vacuum g)).trans (add_zero 0)

theorem offDiagonalHamiltonian_hopping_isSelfAdjoint
    (ω : ℕ → ℝ) (lam g : ℝ) :
    IsSelfAdjoint
      (offDiagonalHamiltonian ω lam (hoppingOperator g)) :=
  offDiagonalHamiltonian_isSelfAdjoint ω lam
    (hoppingOperator_isSelfAdjoint g)

/-! ## Kills -/

/-- Kill: for nonzero hopping amplitude the
single-quantum configuration is no longer an eigenvector
-- the off-diagonal term genuinely mixes configurations. -/
theorem offDiagonalHamiltonian_hopping_not_eigenvector
    (ω : ℕ → ℝ) (lam : ℝ) {g : ℝ} (hg : g ≠ 0) :
    ¬ ∃ e : ℝ,
      offDiagonalHamiltonian ω lam (hoppingOperator g)
          ⟨lp.single 2 (Finsupp.single 0 1) 1,
            single_mem_diagonalDomain _ _ 1⟩
        = e • lp.single 2 (Finsupp.single 0 1) 1 := by
  rintro ⟨e, he⟩
  rw [offDiagonalHamiltonian_hopping_single_zero] at he
  have hcoord := congrArg
    (fun y : OccupationHilbert => y (Finsupp.single 1 1)) he
  have hne := singleQuantumConfig_zero_ne_one
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
    Pi.smul_apply, lp.single_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (Ne.symm hne), smul_eq_mul, mul_one,
    mul_zero, zero_add] at hcoord
  exact hg hcoord

/-- One-way hopping: amplitude `g` from mode 1 to mode 0
only, with no return term. -/
noncomputable def oneWayHoppingOperator (g : ℝ) :
    OccupationHilbert →L[ℝ] OccupationHilbert :=
  g • ((InnerProductSpace.rankOne ℝ
    (lp.single 2 (Finsupp.single 0 1) 1)
    (lp.single 2 (Finsupp.single 1 1) 1)) :
    OccupationHilbert →L[ℝ] OccupationHilbert)

theorem oneWayHoppingOperator_apply_single_one (g : ℝ) :
    oneWayHoppingOperator g
        (lp.single 2 (Finsupp.single 1 1) 1)
      = g • lp.single 2 (Finsupp.single 0 1) 1 := by
  simp [oneWayHoppingOperator, InnerProductSpace.rankOne_apply]

theorem oneWayHoppingOperator_apply_single_zero (g : ℝ) :
    oneWayHoppingOperator g
        (lp.single 2 (Finsupp.single 0 1) 1)
      = 0 := by
  have hne := singleQuantumConfig_zero_ne_one
  simp [oneWayHoppingOperator, InnerProductSpace.rankOne_apply,
    lp.inner_single_left, lp.single_apply,
    Pi.single_eq_of_ne (Ne.symm hne)]

/-- Kill: one-way hopping destroys formal
self-adjointness. The self-adjointness hypothesis on the
bounded perturbation cannot be dropped in general. -/
theorem offDiagonalHamiltonian_oneWay_not_formalAdjoint
    (lam : ℝ) {g : ℝ} (hg : g ≠ 0) :
    ¬ (offDiagonalHamiltonian (fun _ => 0) lam
        (oneWayHoppingOperator g)).IsFormalAdjoint
      (offDiagonalHamiltonian (fun _ => 0) lam
        (oneWayHoppingOperator g)) := by
  intro hform
  have hmem_a : lp.single 2 (Finsupp.single 0 1) (1 : ℝ) ∈
      (offDiagonalHamiltonian (fun _ => 0) lam
        (oneWayHoppingOperator g)).domain :=
    single_mem_diagonalDomain _ _ 1
  have hmem_b : lp.single 2 (Finsupp.single 1 1) (1 : ℝ) ∈
      (offDiagonalHamiltonian (fun _ => 0) lam
        (oneWayHoppingOperator g)).domain :=
    single_mem_diagonalDomain _ _ 1
  have h := hform
    ⟨lp.single 2 (Finsupp.single 0 1) 1, hmem_a⟩
    ⟨lp.single 2 (Finsupp.single 1 1) 1, hmem_b⟩
  have hleft : offDiagonalHamiltonian (fun _ => 0) lam
        (oneWayHoppingOperator g)
        ⟨lp.single 2 (Finsupp.single 0 1) 1, hmem_a⟩ = 0 := by
    rw [offDiagonalHamiltonian_apply]
    exact (congrArg₂ (· + ·)
      (interactingHamiltonian_single_quantum_eigenvector
        (fun _ => 0) lam 0)
      (oneWayHoppingOperator_apply_single_zero g)).trans
      (by simp)
  have hright : offDiagonalHamiltonian (fun _ => 0) lam
        (oneWayHoppingOperator g)
        ⟨lp.single 2 (Finsupp.single 1 1) 1, hmem_b⟩
      = g • lp.single 2 (Finsupp.single 0 1) 1 := by
    rw [offDiagonalHamiltonian_apply]
    exact (congrArg₂ (· + ·)
      (interactingHamiltonian_single_quantum_eigenvector
        (fun _ => 0) lam 1)
      (oneWayHoppingOperator_apply_single_one g)).trans
      (by simp)
  rw [hleft, hright] at h
  simp [lp.inner_single_left, lp.single_apply] at h
  exact hg h.symm

/-- Kill: at unit frequency with hopping amplitude
`g > 1`, the unit-gap form dies on the antisymmetric
single-quantum vector. The gap loss in
`offDiagonalHamiltonian_form_ge_gap` is real. -/
theorem offDiagonalHamiltonian_hopping_gap_dies
    (lam : ℝ) {g : ℝ} (hg : 1 < g) :
    ∃ x : (offDiagonalHamiltonian (fun _ => 1) lam
        (hoppingOperator g)).domain,
      inner ℝ x.1
          (offDiagonalHamiltonian (fun _ => 1) lam
            (hoppingOperator g) x)
        < ‖x.1‖ ^ 2 - (x.1 0) ^ 2 := by
  set ea : OccupationHilbert :=
    lp.single 2 (Finsupp.single 0 1) 1 with hea
  set eb : OccupationHilbert :=
    lp.single 2 (Finsupp.single 1 1) 1 with heb
  have hmem : ea - eb ∈ diagonalDomain
      (interactingHamiltonianEnergy (fun _ => 1) lam) :=
    Submodule.sub_mem _
      (single_mem_diagonalDomain _ _ 1)
      (single_mem_diagonalDomain _ _ 1)
  refine ⟨⟨ea - eb, hmem⟩, ?_⟩
  have hH : offDiagonalHamiltonian (fun _ => 1) lam
        (hoppingOperator g) ⟨ea - eb, hmem⟩
      = (1 - g) • ea - (1 - g) • eb := by
    have hmem_a : ea ∈ (offDiagonalHamiltonian (fun _ => 1) lam
        (hoppingOperator g)).domain :=
      single_mem_diagonalDomain _ _ 1
    have hmem_b : eb ∈ (offDiagonalHamiltonian (fun _ => 1) lam
        (hoppingOperator g)).domain :=
      single_mem_diagonalDomain _ _ 1
    have hxa : (⟨ea, hmem_a⟩ :
        (offDiagonalHamiltonian (fun _ => 1) lam
          (hoppingOperator g)).domain)
        - ⟨eb, hmem_b⟩
        = ⟨ea - eb, hmem⟩ := rfl
    rw [← hxa, LinearPMap.map_sub,
      offDiagonalHamiltonian_hopping_single_zero,
      offDiagonalHamiltonian_hopping_single_one]
    simp only [hea, heb]
    module
  rw [hH]
  have hne := singleQuantumConfig_zero_ne_one
  have hinner_aa : inner ℝ ea ea = 1 := by
    simp [hea]
  have hinner_bb : inner ℝ eb eb = 1 := by
    simp [heb]
  have hinner_ab : inner ℝ ea eb = 0 := by
    simp [hea, heb, lp.inner_single_left, lp.single_apply,
      Pi.single_eq_of_ne hne]
  have hinner_ba : inner ℝ eb ea = 0 := by
    simp [hea, heb, lp.inner_single_left, lp.single_apply,
      Pi.single_eq_of_ne (Ne.symm hne)]
  have hform : inner ℝ (ea - eb) ((1 - g) • ea - (1 - g) • eb)
      = 2 * (1 - g) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_right, inner_smul_right, inner_smul_right,
      inner_smul_right, hinner_aa, hinner_bb, hinner_ab,
      hinner_ba]
    ring
  have hnorm : ‖ea - eb‖ ^ 2 = 2 := by
    have h := real_inner_self_eq_norm_mul_norm (ea - eb)
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      hinner_aa, hinner_bb, hinner_ab, hinner_ba] at h
    have h2 : ‖ea - eb‖ * ‖ea - eb‖ = 2 := by linarith [h]
    calc ‖ea - eb‖ ^ 2 = ‖ea - eb‖ * ‖ea - eb‖ := by ring
      _ = 2 := h2
  have hvac : (ea - eb) (0 : ℕ →₀ ℕ) = 0 := by
    have h0 : (Finsupp.single 0 1 : ℕ →₀ ℕ) ≠ 0 := by simp
    have h1 : (Finsupp.single 1 1 : ℕ →₀ ℕ) ≠ 0 := by simp
    simp [hea, heb, lp.single_apply]
  rw [hform, hnorm, hvac]
  simp
  linarith

/-- Assembled: the off-diagonal Hamiltonian is densely
defined, closed, and self-adjoint on the unchanged
interacting domain for every bounded self-adjoint
perturbation, recovers ledger 359 at zero perturbation,
keeps the gap form up to the explicit loss, admits
finite-support graph-norm approximation, and the explicit
hopping witness mixes the single-quantum configurations
while preserving the vacuum. -/
theorem off_diagonal_interaction_seat {ω : ℕ → ℝ}
    {μ lam : ℝ} (hμ0 : 0 ≤ μ) (hμ : ∀ i, μ ≤ ω i)
    (hlam : 0 ≤ lam)
    {V : OccupationHilbert →L[ℝ] OccupationHilbert}
    (hV : IsSelfAdjoint V) :
    IsSelfAdjoint (offDiagonalHamiltonian ω lam V)
    ∧ (offDiagonalHamiltonian ω lam V).IsClosed
    ∧ Dense ((offDiagonalHamiltonian ω lam V).domain :
        Set OccupationHilbert)
    ∧ (offDiagonalHamiltonian ω lam V).domain
        = (interactingHamiltonian ω lam).domain
    ∧ offDiagonalHamiltonian ω lam 0
        = interactingHamiltonian ω lam
    ∧ (∀ x : (offDiagonalHamiltonian ω lam V).domain,
        μ * (‖x.1‖ ^ 2 - (x.1 0) ^ 2) - ‖V‖ * ‖x.1‖ ^ 2
          ≤ inner ℝ x.1 (offDiagonalHamiltonian ω lam V x))
    ∧ (∀ x : (offDiagonalHamiltonian ω lam V).domain,
        Tendsto
          (fun s : Finset (ℕ →₀ ℕ) =>
            (∑ c ∈ s, lp.single 2 c (x.1 c),
              (∑ c ∈ s, lp.single 2 c
                  (interactingHamiltonianEnergy ω lam c
                    * x.1 c))
                + V (∑ c ∈ s, lp.single 2 c (x.1 c))))
          atTop
          (𝓝 (x.1, offDiagonalHamiltonian ω lam V x)))
    ∧ (∀ g : ℝ,
        offDiagonalHamiltonian ω lam (hoppingOperator g)
            ⟨lp.single 2 (Finsupp.single 0 1) 1,
              single_mem_diagonalDomain _ _ 1⟩
          = ω 0 • lp.single 2 (Finsupp.single 0 1) 1
            + g • lp.single 2 (Finsupp.single 1 1) 1)
    ∧ (∀ g : ℝ,
        offDiagonalHamiltonian ω lam (hoppingOperator g)
            ⟨lp.single 2 (0 : ℕ →₀ ℕ) 1,
              single_mem_diagonalDomain _ 0 1⟩
          = 0) :=
  ⟨offDiagonalHamiltonian_isSelfAdjoint ω lam hV,
    offDiagonalHamiltonian_isClosed ω lam hV,
    offDiagonalHamiltonian_domain_dense ω lam V,
    offDiagonalHamiltonian_domain ω lam V,
    offDiagonalHamiltonian_zero_perturbation ω lam,
    fun x => offDiagonalHamiltonian_form_ge_gap
      hμ0 hμ hlam V x,
    fun x => offDiagonalHamiltonian_truncation_tendsto
      ω lam V x,
    fun g => offDiagonalHamiltonian_hopping_single_zero
      ω lam g,
    fun g => offDiagonalHamiltonian_hopping_vacuum
      ω lam g⟩

end ThetLogos
