import ThetLogos.HamiltonianCompletionSeatPin
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# HamiltonianLogTransferSeatPin — `S = exp (-H)`, `H = -log S`
# at the diagonal/completed seat

Census at lane start: 21,490 strict / 1,025 modules.
NO CLAIM, dials 1/4, moved 0. Zero sorry.
Parent integration owns any census/root update.

`HamiltonianCompletionSeatPin` completed the diagonal
Hamiltonian: for real weights `a`, `diagonalOperator a` on
the real `ℓ²` space `DiagHilbert α` is densely defined,
closed, and self-adjoint on its maximal domain
`{x | (aᵢxᵢ) ∈ ℓ²}`, with basis eigenvectors. It did not
build the transfer operator `S = exp (-H)`, nor the inverse
logarithm that recovers a Hamiltonian from a transfer.
`StoneGeneratorCompletionSeatPin` killed a *bounded*
logarithm for a vector-killing transfer. This brick seats
the unbounded diagonal version, fence on its face:

* The spectral transfer. For weights `aᵢ ≥ 0` — so
  `H = diagonalOperator a` is self-adjoint with nonnegative
  form — `expNegTransfer ha` is the bounded diagonal
  multiplier by `exp (-aᵢ) ∈ (0, 1]`, i.e. `S = exp (-H)`
  in the diagonal spectral seat. It is a self-adjoint
  contraction, positive, injective, with basis eigenvectors
  `S eᵢ = exp (-aᵢ) • eᵢ`, it commutes with `H` on the
  domain of `H`, and `expNegTransferAt ha t` (multiplier
  `exp (-t aᵢ)`, `t ≥ 0`) is a contraction semigroup:
  `S₀ = 1`, `S_{s+t} = Sₛ ∘L S_t`, `S₁ = S`. A uniform
  spectral floor `aᵢ ≥ μ` gives `‖S x‖ ≤ exp (-μ) ‖x‖`;
  more generally the bound holds on any vector supported
  where `aᵢ ≥ μ`.
* The logarithm. Diagonal weights `sᵢ` come from a
  nonnegative finite Hamiltonian iff `0 < sᵢ ≤ 1` for every
  `i`: then `aᵢ = -log sᵢ ≥ 0` is the unique such weight
  family, `H = diagonalOperator a` is self-adjoint with
  nonnegative form on the maximal domain
  `{x | (-log sᵢ · xᵢ) ∈ ℓ²}`, and `exp (-H)` is the
  multiplier by `s`. Self-adjointness alone is cheaper:
  every real weight family is self-adjoint; the sign
  `a ≥ 0` is exactly `s ≤ 1`.
* Occupation seat. For frequencies `ω ≥ 0` the completed
  Hamiltonian `completedHamiltonian ω` has transfer
  `occupationTransfer hω`: the vacuum is fixed, a single
  quantum in mode `j` has eigenvalue `exp (-ω j)`, and
  under a frequency floor `μ ≤ ω` every excited vector
  (`x₀ = 0`) contracts by `exp (-μ)`.
* Kills at full volume. (i) **Vector-killing has no finite
  Hamiltonian**: `exp (-aᵢ) > 0` for every finite real
  `aᵢ`, of either sign, so no diagonal `exp (-H)` kills
  any nonzero vector, is the zero operator, or has a
  weight `sᵢ ≤ 0` — a transfer that kills a vector needs
  `aᵢ = +∞` on that coordinate, which is not a finite
  weight and not an operator on the maximal domain above.
  Quantitatively `sᵢ < exp (-C)` forces `aᵢ > C`.
  (ii) `sᵢ > 1` has a logarithm only with `aᵢ < 0`: no
  `H ≥ 0`, and the negative-weight transfer is not a
  contraction. (iii) The boundary is genuinely unbounded:
  `sₙ = exp (-n)` gives `aₙ = n`, proper domain, unbounded
  `H`; its transfer is injective but not surjective and
  not bounded below, so injectivity does not buy a bounded
  inverse. (iv) No global gap contraction: the vacuum is
  fixed even when every excited mode contracts, and
  `a = 0` gives `S = 1`.

FENCE ON ITS FACE: the diagonal spectral seat on the
completed real `ℓ²` space only — `S = exp (-H)` and
`H = -log S` for diagonal `H ≥ 0` / diagonal weights in
`(0, 1]`. No general spectral theorem for an arbitrary
self-adjoint operator, no logarithm of a non-diagonal or
vector-killing transfer (killed above at this seat, not
constructed), no OS reconstruction, no represented field,
no interacting inhabitant, no represented-theory mass
gap, NOT continuum QFT/Yang--Mills/Clay.
FRONTIER: the same log/exp pair off the diagonal seat
(general positive contraction with dense range), strong
continuity / generator recovery `(1 - S_t)/t → H` on the
domain, interacting Hamiltonian.
-/
open Filter Topology
open scoped LinearPMap ENNReal

namespace ThetLogos

/-! ## Bounded diagonal multipliers on the completed space -/

/-- Square-sum estimate behind every bounded diagonal
multiplier, in support form: `|mᵢ| ≤ C` is only needed
where `x` lives. -/
theorem diagMultiplier_norm_le_of_support {α : Type*}
    {m : α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (x y : DiagHilbert α) (hy : ∀ i, y i = m i * x i)
    (hm : ∀ i, x i ≠ 0 → |m i| ≤ C) :
    ‖y‖ ≤ C * ‖x‖ := by
  have hsq : ‖y‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [diagHilbert_norm_sq_eq_tsum, mul_pow,
      diagHilbert_norm_sq_eq_tsum, ← tsum_mul_left]
    refine Summable.tsum_mono (diagHilbert_summable_sq y)
      ((diagHilbert_summable_sq x).mul_left (C ^ 2)) fun i => ?_
    rw [hy i, mul_pow]
    by_cases hi : x i = 0
    · simp [hi]
    · have hm2 : (m i) ^ 2 ≤ C ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg (m i))
          (hm i hi) 2
        simpa [sq_abs] using h
      exact mul_le_mul_of_nonneg_right hm2 (sq_nonneg _)
  have h := abs_le_of_sq_le_sq hsq
    (mul_nonneg hC (norm_nonneg x))
  simpa using h

/-- Square-sum estimate behind every bounded diagonal
multiplier: coordinatewise `|mᵢ| ≤ C` bounds the norm. -/
theorem diagMultiplier_norm_le {α : Type*} {m : α → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hm : ∀ i, |m i| ≤ C)
    (x y : DiagHilbert α) (hy : ∀ i, y i = m i * x i) :
    ‖y‖ ≤ C * ‖x‖ :=
  diagMultiplier_norm_le_of_support hC x y hy (fun i _ => hm i)

/-- The bounded diagonal multiplier by weights `m` with
`|mᵢ| ≤ C`, as a continuous linear map on `ℓ²`. -/
noncomputable def diagBoundedMultiplier {α : Type*} {m : α → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hm : ∀ i, |m i| ≤ C) :
    DiagHilbert α →L[ℝ] DiagHilbert α :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ⟨fun i => m i * x i,
          Memℓp.mono' ((lp.memℓp x).const_mul C) fun i => by
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
              abs_mul, abs_of_nonneg hC]
            exact mul_le_mul_of_nonneg_right (hm i)
              (abs_nonneg _)⟩
      map_add' := by
        intro x y
        ext i
        show m i * (x + y) i = m i * x i + m i * y i
        simp [mul_add]
      map_smul' := by
        intro c x
        ext i
        simp [mul_assoc, mul_comm c] }
    C
    (fun x => diagMultiplier_norm_le hC hm x _ fun _ => rfl)

theorem diagBoundedMultiplier_apply_apply {α : Type*}
    {m : α → ℝ} {C : ℝ} (hC : 0 ≤ C) (hm : ∀ i, |m i| ≤ C)
    (x : DiagHilbert α) (i : α) :
    diagBoundedMultiplier hC hm x i = m i * x i :=
  rfl

/-- The norm bound at any admissible constant, not only
the one used to build the multiplier. -/
theorem diagBoundedMultiplier_norm_apply_le {α : Type*}
    {m : α → ℝ} {C D : ℝ} (hC : 0 ≤ C) (hm : ∀ i, |m i| ≤ C)
    (hD : 0 ≤ D) (hmD : ∀ i, |m i| ≤ D) (x : DiagHilbert α) :
    ‖diagBoundedMultiplier hC hm x‖ ≤ D * ‖x‖ :=
  diagMultiplier_norm_le hD hmD x _
    fun i => diagBoundedMultiplier_apply_apply hC hm x i

theorem diagBoundedMultiplier_opNorm_le {α : Type*}
    {m : α → ℝ} {C : ℝ} (hC : 0 ≤ C) (hm : ∀ i, |m i| ≤ C) :
    ‖diagBoundedMultiplier hC hm‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun x =>
    diagBoundedMultiplier_norm_apply_le hC hm hC hm x

theorem diagBoundedMultiplier_inner_self_eq_tsum
    {α : Type*} {m : α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ i, |m i| ≤ C) (x : DiagHilbert α) :
    inner ℝ x (diagBoundedMultiplier hC hm x)
      = ∑' i, m i * (x i) ^ 2 := by
  rw [lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  simp [diagBoundedMultiplier_apply_apply]
  ring

theorem diagBoundedMultiplier_inner_symm {α : Type*}
    {m : α → ℝ} {C : ℝ} (hC : 0 ≤ C) (hm : ∀ i, |m i| ≤ C)
    (x y : DiagHilbert α) :
    inner ℝ (diagBoundedMultiplier hC hm x) y
      = inner ℝ x (diagBoundedMultiplier hC hm y) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  simp [diagBoundedMultiplier_apply_apply]
  ring

/-- A real bounded diagonal multiplier is self-adjoint. -/
theorem diagBoundedMultiplier_isSelfAdjoint {α : Type*}
    [DecidableEq α] {m : α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ i, |m i| ≤ C) :
    IsSelfAdjoint (diagBoundedMultiplier hC hm) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  ext x i
  have h := ContinuousLinearMap.adjoint_inner_left
    (A := diagBoundedMultiplier hC hm) (lp.single 2 i 1) x
  have hcoord : inner ℝ
        (ContinuousLinearMap.adjoint
          (diagBoundedMultiplier hC hm) x) (lp.single 2 i 1)
      = (ContinuousLinearMap.adjoint
          (diagBoundedMultiplier hC hm) x) i := by
    simp [lp.inner_single_right]
  rw [hcoord] at h
  rw [h, ← diagBoundedMultiplier_inner_symm hC hm x
    (lp.single 2 i 1)]
  simp [lp.inner_single_right,
    diagBoundedMultiplier_apply_apply]

theorem diagBoundedMultiplier_single {α : Type*}
    [DecidableEq α] {m : α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ i, |m i| ≤ C) (i : α) (c : ℝ) :
    diagBoundedMultiplier hC hm (lp.single 2 i c)
      = m i • lp.single 2 i c := by
  ext j
  by_cases h : j = i
  · subst h
    simp [diagBoundedMultiplier_apply_apply]
  · simp [diagBoundedMultiplier_apply_apply, lp.single_apply, h]

/-- Multipliers compose by pointwise product of weights. -/
theorem diagBoundedMultiplier_comp {α : Type*}
    {m n : α → ℝ} {C D : ℝ} (hC : 0 ≤ C) (hm : ∀ i, |m i| ≤ C)
    (hD : 0 ≤ D) (hn : ∀ i, |n i| ≤ D) :
    (diagBoundedMultiplier hC hm) ∘L
        (diagBoundedMultiplier hD hn)
      = diagBoundedMultiplier (mul_nonneg hC hD)
          (m := fun i => m i * n i)
          (fun i => by
            rw [abs_mul]
            exact mul_le_mul (hm i) (hn i) (abs_nonneg _)
              hC) := by
  ext x i
  simp [diagBoundedMultiplier_apply_apply, mul_assoc]

/-- The multiplier depends only on its weights. -/
theorem diagBoundedMultiplier_eq_of_weights_eq {α : Type*}
    {m n : α → ℝ} {C D : ℝ} (hC : 0 ≤ C) (hm : ∀ i, |m i| ≤ C)
    (hD : 0 ≤ D) (hn : ∀ i, |n i| ≤ D) (h : ∀ i, m i = n i) :
    diagBoundedMultiplier hC hm
      = diagBoundedMultiplier hD hn := by
  ext x i
  simp [diagBoundedMultiplier_apply_apply, h i]

/-! ## The spectral transfer `S = exp (-H)`, `H ≥ 0` -/

theorem exp_neg_abs_le_one {α : Type*} {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    (i : α) : |Real.exp (-a i)| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ha i))

/-- The transfer operator `S = exp (-H)` at the diagonal
seat: the bounded multiplier by `exp (-aᵢ)`, for the
self-adjoint nonnegative Hamiltonian
`H = diagonalOperator a`. -/
noncomputable def expNegTransfer {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    DiagHilbert α →L[ℝ] DiagHilbert α :=
  diagBoundedMultiplier zero_le_one (exp_neg_abs_le_one ha)

theorem expNegTransfer_apply_apply {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) (x : DiagHilbert α) (i : α) :
    expNegTransfer ha x i = Real.exp (-a i) * x i :=
  rfl

theorem expNegTransfer_weight_pos {α : Type*} {a : α → ℝ}
    (_ha : ∀ i, 0 ≤ a i) (i : α) :
    0 < Real.exp (-a i) :=
  Real.exp_pos _

theorem expNegTransfer_weight_le_one {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) (i : α) :
    Real.exp (-a i) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ha i))

/-- The Hamiltonian behind the transfer is self-adjoint
with nonnegative form: `H ≥ 0` at this seat. -/
theorem expNegTransfer_hamiltonian_isSelfAdjoint
    {α : Type*} [DecidableEq α] {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    IsSelfAdjoint (diagonalOperator a)
    ∧ ∀ x : (diagonalOperator a).domain,
        0 ≤ inner ℝ x.1 (diagonalOperator a x) :=
  ⟨diagonalOperator_isSelfAdjoint a,
    fun x => diagonalOperator_inner_self_nonneg ha x⟩

theorem expNegTransfer_isSelfAdjoint {α : Type*}
    [DecidableEq α] {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) :
    IsSelfAdjoint (expNegTransfer ha) :=
  diagBoundedMultiplier_isSelfAdjoint _ _

theorem expNegTransfer_norm_apply_le {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) (x : DiagHilbert α) :
    ‖expNegTransfer ha x‖ ≤ ‖x‖ := by
  have h := diagBoundedMultiplier_norm_apply_le zero_le_one
    (exp_neg_abs_le_one ha) zero_le_one (exp_neg_abs_le_one ha) x
  simpa [expNegTransfer] using h

theorem expNegTransfer_opNorm_le_one {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    ‖expNegTransfer ha‖ ≤ 1 :=
  diagBoundedMultiplier_opNorm_le _ _

theorem expNegTransfer_inner_self_nonneg {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) (x : DiagHilbert α) :
    0 ≤ inner ℝ x (expNegTransfer ha x) := by
  rw [show inner ℝ x (expNegTransfer ha x)
      = ∑' i, Real.exp (-a i) * (x i) ^ 2 from
    diagBoundedMultiplier_inner_self_eq_tsum _ _ x]
  exact tsum_nonneg fun i =>
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

/-- The transfer kills no nonzero vector: `exp (-aᵢ) > 0`
on every coordinate. -/
theorem expNegTransfer_eq_zero_iff {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) {x : DiagHilbert α} :
    expNegTransfer ha x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    have hi := congrArg (fun y : DiagHilbert α => y i) h
    simp only [expNegTransfer_apply_apply, lp.coeFn_zero,
      Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left
      (Real.exp_ne_zero _)
  · intro h
    rw [h, map_zero]

theorem expNegTransfer_injective {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    Function.Injective (expNegTransfer ha) := by
  intro x y hxy
  have h : expNegTransfer ha (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  exact sub_eq_zero.mp ((expNegTransfer_eq_zero_iff ha).mp h)

theorem expNegTransfer_single {α : Type*} [DecidableEq α]
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) (i : α) (c : ℝ) :
    expNegTransfer ha (lp.single 2 i c)
      = Real.exp (-a i) • lp.single 2 i c :=
  diagBoundedMultiplier_single _ _ i c

/-- `S` preserves the domain of `H` and commutes with `H`
there: the spectral calculus commutes with its generator
at this seat. -/
theorem expNegTransfer_mem_diagonalDomain {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    {x : DiagHilbert α} (hx : x ∈ diagonalDomain a) :
    expNegTransfer ha x ∈ diagonalDomain a := by
  rw [mem_diagonalDomain_iff] at hx ⊢
  refine Memℓp.mono' hx fun i => ?_
  rw [expNegTransfer_apply_apply]
  have h1 : ‖a i * (Real.exp (-a i) * x i)‖
      = Real.exp (-a i) * ‖a i * x i‖ := by
    rw [show a i * (Real.exp (-a i) * x i)
        = Real.exp (-a i) * (a i * x i) by ring,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
  rw [h1]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (expNegTransfer_weight_le_one ha i)

theorem expNegTransfer_commutes_hamiltonian {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    (x : (diagonalOperator a).domain) :
    expNegTransfer ha (diagonalOperator a x)
      = diagonalOperator a
          ⟨expNegTransfer ha x.1,
            expNegTransfer_mem_diagonalDomain ha x.2⟩ := by
  ext i
  simp [expNegTransfer_apply_apply,
    diagonalOperator_apply_apply]
  ring

/-- Support-restricted contraction: on a vector supported
where the spectral weights are at least `μ`, the transfer
contracts by `exp (-μ)`. -/
theorem expNegTransfer_norm_le_of_support_ge {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {μ : ℝ}
    {x : DiagHilbert α}
    (hx : ∀ i, x i ≠ 0 → μ ≤ a i) :
    ‖expNegTransfer ha x‖ ≤ Real.exp (-μ) * ‖x‖ := by
  refine diagMultiplier_norm_le_of_support (Real.exp_pos _).le
    (m := fun i => Real.exp (-a i))
    (C := Real.exp (-μ)) x _ ?_ ?_
  · intro i
    exact expNegTransfer_apply_apply ha x i
  · intro i hi
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (neg_le_neg (hx i hi))


theorem expNegTransfer_norm_le_of_floor {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {μ : ℝ}
    (hμ : ∀ i, μ ≤ a i) (x : DiagHilbert α) :
    ‖expNegTransfer ha x‖ ≤ Real.exp (-μ) * ‖x‖ :=
  expNegTransfer_norm_le_of_support_ge ha
    (fun i _ => hμ i)

/-! ## The contraction semigroup `S_t = exp (-t H)` -/

/-- The time-`t` transfer `exp (-t H)`, `t ≥ 0`: the
bounded multiplier by `exp (-t aᵢ)`. -/
noncomputable def expNegTransferAt {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) (t : ℝ) (ht : 0 ≤ t) :
    DiagHilbert α →L[ℝ] DiagHilbert α :=
  diagBoundedMultiplier zero_le_one (m := fun i =>
    Real.exp (-t * a i)) fun i => by
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_one_iff.mpr ?_
    have h := mul_nonneg ht (ha i)
    linarith

theorem expNegTransferAt_apply_apply {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) (t : ℝ) (ht : 0 ≤ t)
    (x : DiagHilbert α) (i : α) :
    expNegTransferAt ha t ht x i
      = Real.exp (-t * a i) * x i :=
  rfl

theorem expNegTransferAt_zero {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    expNegTransferAt ha 0 le_rfl = 1 := by
  ext x i
  simp [expNegTransferAt_apply_apply]

theorem expNegTransferAt_one {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    expNegTransferAt ha 1 zero_le_one = expNegTransfer ha := by
  ext x i
  simp [expNegTransferAt_apply_apply,
    expNegTransfer_apply_apply]

/-- The semigroup law `S_{s+t} = Sₛ ∘L S_t`. -/
theorem expNegTransferAt_add {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    expNegTransferAt ha (s + t) (add_nonneg hs ht)
      = (expNegTransferAt ha s hs) ∘L
          (expNegTransferAt ha t ht) := by
  ext x i
  simp only [expNegTransferAt_apply_apply,
    ContinuousLinearMap.comp_apply]
  rw [show -(s + t) * a i = -s * a i + -t * a i by ring,
    Real.exp_add]
  ring

theorem expNegTransferAt_norm_apply_le {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) (t : ℝ) (ht : 0 ≤ t)
    (x : DiagHilbert α) :
    ‖expNegTransferAt ha t ht x‖ ≤ ‖x‖ := by
  have h := diagBoundedMultiplier_norm_apply_le zero_le_one
    (m := fun i => Real.exp (-t * a i))
    (fun i => by
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_one_iff.mpr ?_
      have h := mul_nonneg ht (ha i)
      linarith)
    zero_le_one
    (fun i => by
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_one_iff.mpr ?_
      have h := mul_nonneg ht (ha i)
      linarith) x
  simpa [expNegTransferAt] using h

theorem expNegTransferAt_eq_zero_iff {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) (t : ℝ) (ht : 0 ≤ t)
    {x : DiagHilbert α} :
    expNegTransferAt ha t ht x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    have hi := congrArg (fun y : DiagHilbert α => y i) h
    simp only [expNegTransferAt_apply_apply, lp.coeFn_zero,
      Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left
      (Real.exp_ne_zero _)
  · intro h
    rw [h, map_zero]

theorem expNegTransferAt_single {α : Type*} [DecidableEq α]
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) (t : ℝ) (ht : 0 ≤ t)
    (i : α) (c : ℝ) :
    expNegTransferAt ha t ht (lp.single 2 i c)
      = Real.exp (-t * a i) • lp.single 2 i c :=
  diagBoundedMultiplier_single _ _ i c

/-! ## The logarithm `H = -log S` -/

/-- Logarithmic weights `-log sᵢ`: the Hamiltonian weights
whose transfer has diagonal weights `s`. -/
noncomputable def logHamiltonianWeights {α : Type*} (s : α → ℝ) :
    α → ℝ :=
  fun i => -Real.log (s i)

/-- The logarithmic Hamiltonian `H = -log S` at the
diagonal seat: the maximal diagonal operator with weights
`-log sᵢ`.  Self-adjoint for every real `s` (every real
weight family is); nonnegative exactly when `sᵢ ≤ 1`. -/
noncomputable def logHamiltonian {α : Type*} (s : α → ℝ) :
    DiagHilbert α →ₗ.[ℝ] DiagHilbert α :=
  diagonalOperator (logHamiltonianWeights s)

theorem logHamiltonianWeights_nonneg {α : Type*}
    {s : α → ℝ} (hs : ∀ i, 0 < s i ∧ s i ≤ 1) (i : α) :
    0 ≤ logHamiltonianWeights s i :=
  neg_nonneg.mpr
    (Real.log_nonpos (hs i).1.le (hs i).2)

theorem exp_neg_logHamiltonianWeights {α : Type*}
    {s : α → ℝ} (hs : ∀ i, 0 < s i) (i : α) :
    Real.exp (-logHamiltonianWeights s i) = s i := by
  simp [logHamiltonianWeights, Real.exp_log (hs i)]

theorem logHamiltonian_isSelfAdjoint {α : Type*}
    [DecidableEq α] (s : α → ℝ) :
    IsSelfAdjoint (logHamiltonian s) :=
  diagonalOperator_isSelfAdjoint _

theorem logHamiltonian_form_nonneg {α : Type*}
    {s : α → ℝ} (hs : ∀ i, 0 < s i ∧ s i ≤ 1)
    (x : (logHamiltonian s).domain) :
    0 ≤ inner ℝ x.1 (logHamiltonian s x) :=
  diagonalOperator_inner_self_nonneg
    (logHamiltonianWeights_nonneg hs) x

theorem logHamiltonian_domain_mem_iff {α : Type*}
    (s : α → ℝ) {x : DiagHilbert α} :
    x ∈ (logHamiltonian s).domain
      ↔ Memℓp (fun i => -Real.log (s i) * x i) 2 :=
  Iff.rfl

/-- `exp (-H) = S` for `H = -log S`: the transfer of the
logarithmic Hamiltonian is the multiplier by `s` itself. -/
theorem expNegTransfer_logHamiltonian {α : Type*}
    {s : α → ℝ} (hs : ∀ i, 0 < s i ∧ s i ≤ 1) :
    expNegTransfer (logHamiltonianWeights_nonneg hs)
      = diagBoundedMultiplier zero_le_one
          (m := s) (fun i => by
            rw [abs_of_pos (hs i).1]
            exact (hs i).2) := by
  ext x i
  simp [expNegTransfer_apply_apply,
    diagBoundedMultiplier_apply_apply,
    exp_neg_logHamiltonianWeights (fun j => (hs j).1) i]

/-- **The log/exp characterization.**  Diagonal weights
come from a nonnegative finite Hamiltonian iff every
weight lies in `(0, 1]`. -/
theorem exists_nonneg_weights_exp_neg_eq_iff {α : Type*}
    {s : α → ℝ} :
    (∀ i, 0 < s i ∧ s i ≤ 1)
      ↔ ∃ a : α → ℝ, (∀ i, 0 ≤ a i)
          ∧ ∀ i, Real.exp (-a i) = s i := by
  constructor
  · intro hs
    exact ⟨logHamiltonianWeights s,
      logHamiltonianWeights_nonneg hs,
      fun i => exp_neg_logHamiltonianWeights
        (fun j => (hs j).1) i⟩
  · rintro ⟨a, ha, h⟩ i
    constructor
    · rw [← h i]
      exact Real.exp_pos _
    · rw [← h i]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ha i))

/-- The logarithmic weights are unique: `exp (-a) = s`
with `s > 0` forces `a = -log s`, with no sign hypothesis
needed for uniqueness. -/
theorem weights_eq_log_of_exp_neg_eq {α : Type*}
    {a s : α → ℝ} (_hs : ∀ i, 0 < s i)
    (h : ∀ i, Real.exp (-a i) = s i) (i : α) :
    a i = -Real.log (s i) := by
  have h1 : Real.log (Real.exp (-a i)) = Real.log (s i) :=
    congrArg Real.log (h i)
  rw [Real.log_exp] at h1
  linarith

theorem exp_neg_injective_weights {α : Type*}
    {a b : α → ℝ}
    (h : ∀ i, Real.exp (-a i) = Real.exp (-b i)) (i : α) :
    a i = b i := by
  have h1 := Real.exp_injective (h i)
  linarith

/-! ## Occupation seat: transfer of the completed
Hamiltonian -/

/-- The occupation transfer `exp (-H)` for the completed
Hamiltonian at frequencies `ω ≥ 0`. -/
noncomputable def occupationTransfer {ω : ℕ → ℝ} (hω : ∀ i, 0 ≤ ω i) :
    OccupationHilbert →L[ℝ] OccupationHilbert :=
  expNegTransfer (occupationEnergy_nonneg hω)

theorem occupationTransfer_apply_apply {ω : ℕ → ℝ}
    (hω : ∀ i, 0 ≤ ω i) (x : OccupationHilbert)
    (c : ℕ →₀ ℕ) :
    occupationTransfer hω x c
      = Real.exp (-occupationEnergy ω c) * x c :=
  rfl

theorem occupationTransfer_vacuum {ω : ℕ → ℝ}
    (hω : ∀ i, 0 ≤ ω i) :
    occupationTransfer hω (lp.single 2 0 1)
      = lp.single 2 0 1 := by
  rw [show occupationTransfer hω (lp.single 2 0 1)
      = Real.exp (-occupationEnergy ω 0)
          • lp.single 2 0 1 from
    expNegTransfer_single _ 0 1,
    occupationEnergy_zero_config]
  simp

theorem occupationTransfer_single_quantum {ω : ℕ → ℝ}
    (hω : ∀ i, 0 ≤ ω i) (j : ℕ) :
    occupationTransfer hω (lp.single 2 (Finsupp.single j 1) 1)
      = Real.exp (-ω j)
          • lp.single 2 (Finsupp.single j 1) 1 := by
  rw [show occupationTransfer hω
        (lp.single 2 (Finsupp.single j 1) 1)
      = Real.exp (-occupationEnergy ω (Finsupp.single j 1))
          • lp.single 2 (Finsupp.single j 1) 1 from
    expNegTransfer_single _ _ 1,
    occupationEnergy_single]

theorem occupationTransfer_injective {ω : ℕ → ℝ}
    (hω : ∀ i, 0 ≤ ω i) :
    Function.Injective (occupationTransfer hω) :=
  expNegTransfer_injective _

theorem occupationTransfer_norm_apply_le {ω : ℕ → ℝ}
    (hω : ∀ i, 0 ≤ ω i) (x : OccupationHilbert) :
    ‖occupationTransfer hω x‖ ≤ ‖x‖ :=
  expNegTransfer_norm_apply_le _ x

/-- Excited contraction: under a frequency floor `μ`,
every vector with no vacuum component contracts by
`exp (-μ)` under the occupation transfer. -/
theorem occupationTransfer_excited_norm_le {ω : ℕ → ℝ}
    (hω : ∀ i, 0 ≤ ω i) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : ∀ i, μ ≤ ω i) {x : OccupationHilbert}
    (hx : x 0 = 0) :
    ‖occupationTransfer hω x‖
      ≤ Real.exp (-μ) * ‖x‖ := by
  refine expNegTransfer_norm_le_of_support_ge
    (occupationEnergy_nonneg hω) ?_
  intro c hc
  by_cases hc0 : c = 0
  · subst hc0
    exact absurd hx hc
  · exact occupationEnergy_ge_gap_of_ne_zero hμ0 hμ hc0

/-! ## Kills -/

/-- **Kill: vector-killing has no finite Hamiltonian.**
For every finite real weight family, of either sign, the
diagonal weight `exp (-aᵢ)` is strictly positive; in
particular no finite `a` gives weight `0`, or any
nonpositive weight, on any coordinate. -/
theorem exp_neg_weight_pos_of_finite {α : Type*}
    (a : α → ℝ) (i : α) :
    0 < Real.exp (-a i) :=
  Real.exp_pos _

theorem no_finite_weights_weight_nonpos {α : Type*}
    {s : α → ℝ} {i : α} (hi : s i ≤ 0) :
    ¬ ∃ a : α → ℝ, ∀ j, Real.exp (-a j) = s j := by
  rintro ⟨a, h⟩
  rw [← h i] at hi
  exact absurd hi (not_le.mpr (Real.exp_pos _))

theorem no_finite_nonneg_weights_weight_zero {α : Type*}
    {s : α → ℝ} {i : α} (hi : s i = 0) :
    ¬ ∃ a : α → ℝ, (∀ j, 0 ≤ a j)
        ∧ ∀ j, Real.exp (-a j) = s j :=
  by
    rintro ⟨a, -, h⟩
    exact no_finite_weights_weight_nonpos hi.le ⟨a, h⟩

/-- Kill, operator form: no diagonal `exp (-H)` with
finite nonnegative weights kills a nonzero vector. -/
theorem no_expNegTransfer_kills_vector {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ¬ ∃ x : DiagHilbert α, x ≠ 0
        ∧ expNegTransfer ha x = 0 := by
  rintro ⟨x, hx, h⟩
  exact hx ((expNegTransfer_eq_zero_iff ha).mp h)

theorem expNegTransfer_ne_zero {α : Type*} [Nonempty α]
    [DecidableEq α] {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) :
    expNegTransfer ha ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty α›
  intro h
  have h1 : expNegTransfer ha (lp.single 2 i 1) = 0 := by
    rw [h]
    rfl
  have h2 := (expNegTransfer_eq_zero_iff ha).mp h1
  have h3 := congrArg (fun y : DiagHilbert α => y i) h2
  simp at h3

/-- Kill, quantitative: a weight below `exp (-C)` forces
Hamiltonian weight above `C`; weight `0` is the
`C → ∞` boundary, not a finite weight. -/
theorem weight_gt_of_exp_neg_lt {a C : ℝ}
    (h : Real.exp (-a) < Real.exp (-C)) :
    C < a := by
  have h1 := Real.exp_lt_exp.mp h
  linarith

theorem log_weight_gt_of_weight_lt {s C : ℝ} (hs : 0 < s)
    (h : s < Real.exp (-C)) :
    C < -Real.log s := by
  have h1 := Real.log_lt_log hs h
  rw [Real.log_exp] at h1
  linarith

/-- Kill: weight `sᵢ > 1` has no nonnegative Hamiltonian;
its logarithm is strictly negative, so the sign in
`H ≥ 0` is exactly the contraction side. -/
theorem no_nonneg_weights_weight_gt_one {α : Type*}
    {s : α → ℝ} {i : α} (hi : 1 < s i) :
    ¬ ∃ a : α → ℝ, (∀ j, 0 ≤ a j)
        ∧ ∀ j, Real.exp (-a j) = s j := by
  rintro ⟨a, ha, h⟩
  rw [← h i] at hi
  have h1 : Real.exp (-a i) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ha i))
  linarith

theorem log_weight_neg_of_weight_gt_one {s : ℝ}
    (hs : 1 < s) :
    -Real.log s < 0 :=
  neg_neg_of_pos (Real.log_pos hs)

/-- Kill: the negative-weight transfer is not a
contraction.  Constant weight `a = -1` multiplies by
`exp 1 > 1`. -/
theorem neg_weight_transfer_not_contraction :
    ¬ ∀ x : DiagHilbert ℕ,
        ‖diagBoundedMultiplier (m := fun _ : ℕ => Real.exp 1)
            (C := Real.exp 1) (Real.exp_pos 1).le
            (fun _ => by
              rw [abs_of_pos (Real.exp_pos 1)]) x‖
          ≤ ‖x‖ := by
  intro h
  have h1 := h (lp.single 2 0 1)
  rw [diagBoundedMultiplier_single] at h1
  simp [norm_smul, lp.norm_single,
    abs_of_pos (Real.exp_pos 1)] at h1
  have h2 : (1 : ℝ) < Real.exp 1 :=
    Real.one_lt_exp_iff.mpr one_pos
  linarith

/-- Kill: zero Hamiltonian gives identity transfer; no
contraction is strict without a spectral floor. -/
theorem expNegTransfer_zero_weights {α : Type*} :
    expNegTransfer (a := fun _ : α => 0)
        (fun _ => le_rfl) = 1 := by
  ext x i
  simp [expNegTransfer_apply_apply]

/-- Kill: no global gap contraction at the occupation
seat — the vacuum is fixed even when every excited mode
contracts by `exp (-μ) < 1`. -/
theorem occupationTransfer_no_global_gap_contraction
    {ω : ℕ → ℝ} (hω : ∀ i, 0 ≤ ω i) {μ : ℝ} (hμ : 0 < μ) :
    ¬ ∀ x : OccupationHilbert,
        ‖occupationTransfer hω x‖
          ≤ Real.exp (-μ) * ‖x‖ := by
  intro h
  have h1 := h (lp.single 2 0 1)
  rw [occupationTransfer_vacuum] at h1
  simp [lp.norm_single] at h1
  have h2 : Real.exp (-μ) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos hμ)
  linarith

/-- Kill: the boundary weights `sₙ = exp (-n)` have
logarithmic Hamiltonian `aₙ = n` — proper domain,
unbounded.  Approaching a killed coordinate costs an
unbounded Hamiltonian. -/
theorem logHamiltonian_exp_neg_natCast :
    logHamiltonian (fun n : ℕ => Real.exp (-(n : ℝ)))
      = diagonalOperator (fun n : ℕ => (n : ℝ)) := by
  unfold logHamiltonian logHamiltonianWeights
  congr 1
  funext n
  simp [Real.log_exp]

theorem logHamiltonian_exp_neg_natCast_domain_ne_top :
    (logHamiltonian (fun n : ℕ => Real.exp (-(n : ℝ)))).domain
      ≠ ⊤ := by
  rw [logHamiltonian_exp_neg_natCast]
  exact diagonalOperator_natCast_domain_ne_top

theorem logHamiltonian_exp_neg_natCast_unbounded :
    ¬ ∃ C : ℝ, ∀ x :
        (logHamiltonian
          (fun n : ℕ => Real.exp (-(n : ℝ)))).domain,
        ‖logHamiltonian
            (fun n : ℕ => Real.exp (-(n : ℝ))) x‖
          ≤ C * ‖x.1‖ := by
  rw [logHamiltonian_exp_neg_natCast]
  refine diagonalOperator_unbounded_of_unbounded_weights ?_
  intro C
  obtain ⟨n, hn⟩ := exists_nat_gt C
  exact ⟨n, by
    rwa [abs_of_nonneg (Nat.cast_nonneg n)]⟩

/-- Kill: the boundary transfer `aₙ = n` is injective but
not surjective — `1/(n+1) ∈ ℓ²` would need preimage
`exp n / (n+1) ∉ ℓ²`.  Injectivity does not buy a
bounded inverse. -/
theorem expNegTransfer_natCast_not_surjective :
    ¬ Function.Surjective
        (expNegTransfer (a := fun n : ℕ => (n : ℝ))
          (fun n => Nat.cast_nonneg n)) := by
  intro hsurj
  have hxmem : Memℓp (fun n : ℕ => 1 / ((n : ℝ) + 1)) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    have h := (summable_nat_add_iff 1).mpr
      ((Real.summable_one_div_nat_pow).mpr
        (by norm_num : 1 < 2))
    refine h.congr fun n => ?_
    simp [Real.norm_eq_abs]
  obtain ⟨x, hx⟩ := hsurj ⟨fun n => 1 / ((n : ℝ) + 1), hxmem⟩
  have hxn : ∀ n : ℕ,
      x n = Real.exp (n : ℝ) / ((n : ℝ) + 1) := by
    intro n
    have hcoord := congrArg (fun y : DiagHilbert ℕ => y n) hx
    simp only [expNegTransfer_apply_apply] at hcoord
    have h1 : Real.exp (n : ℝ)
          * (Real.exp (-(n : ℝ)) * x n)
        = Real.exp (n : ℝ) * (1 / ((n : ℝ) + 1)) :=
      congrArg _ hcoord
    rw [← mul_assoc, ← Real.exp_add] at h1
    simp only [add_neg_cancel, Real.exp_zero, one_mul] at h1
    rw [h1, mul_one_div]
  have hge : ∀ n : ℕ, 1 ≤ x n := by
    intro n
    rw [hxn n]
    refine (one_le_div (by positivity)).mpr ?_
    have h := Real.add_one_le_exp (n : ℝ)
    linarith
  have htend := (diagHilbert_summable_sq x).tendsto_atTop_zero
  have hle := htend.eventually (gt_mem_nhds (by norm_num :
    (0 : ℝ) < 1))
  obtain ⟨n, hn⟩ := hle.exists
  have h1 : (1 : ℝ) ≤ (x n) ^ 2 := by
    nlinarith [hge n]
  linarith

/-- Kill: the boundary transfer is not bounded below;
basis vectors are contracted by `exp (-n) → 0`. -/
theorem expNegTransfer_natCast_not_bounded_below :
    ∀ c : ℝ, 0 < c → ∃ x : DiagHilbert ℕ, x ≠ 0
      ∧ ‖expNegTransfer (a := fun n : ℕ => (n : ℝ))
            (fun n => Nat.cast_nonneg n) x‖
          < c * ‖x‖ := by
  intro c hc
  obtain ⟨n, hn⟩ := exists_nat_gt (-Real.log c)
  refine ⟨lp.single 2 n 1, ?_, ?_⟩
  · intro h
    have h3 := congrArg (fun y : DiagHilbert ℕ => y n) h
    simp at h3
  · rw [expNegTransfer_single]
    simp [norm_smul, lp.norm_single,
      abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-(n : ℝ)) < Real.exp (Real.log c) :=
      Real.exp_lt_exp.mpr (by
        have hn' : -Real.log c < (n : ℝ) := hn
        linarith)
    rwa [Real.exp_log hc] at h1

/-! ## The seat, assembled -/

/-- Assembled: for nonnegative diagonal weights, `H` is
self-adjoint with nonnegative form, `S = exp (-H)` is a
self-adjoint contraction semigroup at time one, injective
(kills no vector), commuting with `H` on its domain; and
diagonal weights arise this way iff they lie in `(0, 1]`,
with unique logarithmic Hamiltonian weights. -/
theorem hamiltonian_log_transfer_seat {α : Type*}
    [DecidableEq α] {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) :
    IsSelfAdjoint (diagonalOperator a)
    ∧ (∀ x : (diagonalOperator a).domain,
        0 ≤ inner ℝ x.1 (diagonalOperator a x))
    ∧ IsSelfAdjoint (expNegTransfer ha)
    ∧ ‖expNegTransfer ha‖ ≤ 1
    ∧ Function.Injective (expNegTransfer ha)
    ∧ (∀ s t : ℝ, ∀ hs : 0 ≤ s, ∀ ht : 0 ≤ t,
        expNegTransferAt ha (s + t) (add_nonneg hs ht)
          = (expNegTransferAt ha s hs) ∘L
              (expNegTransferAt ha t ht))
    ∧ (∀ x : (diagonalOperator a).domain,
        expNegTransfer ha (diagonalOperator a x)
          = diagonalOperator a
              ⟨expNegTransfer ha x.1,
                expNegTransfer_mem_diagonalDomain ha x.2⟩)
    ∧ (∀ s : α → ℝ, (∀ i, 0 < s i ∧ s i ≤ 1)
        ↔ ∃ b : α → ℝ, (∀ i, 0 ≤ b i)
            ∧ ∀ i, Real.exp (-b i) = s i)
    ∧ ¬ ∃ x : DiagHilbert α, x ≠ 0
        ∧ expNegTransfer ha x = 0 :=
  ⟨diagonalOperator_isSelfAdjoint a,
    fun x => diagonalOperator_inner_self_nonneg ha x,
    expNegTransfer_isSelfAdjoint ha,
    expNegTransfer_opNorm_le_one ha,
    expNegTransfer_injective ha,
    fun _s _t hs ht => expNegTransferAt_add ha hs ht,
    fun x => expNegTransfer_commutes_hamiltonian ha x,
    fun _ => exists_nonneg_weights_exp_neg_eq_iff,
    no_expNegTransfer_kills_vector ha⟩

end ThetLogos
