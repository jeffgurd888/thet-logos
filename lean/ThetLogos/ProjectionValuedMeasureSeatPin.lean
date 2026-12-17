import ThetLogos.UnboundedBorelDomainSeatPin

/-!
# Projection-valued measure at the diagonal spectral seat

NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

## Where this sits (checked first, not duplicated)

* `UnboundedStoneSeatPin.lean` defines the spectral
  projections `diagStoneProj a S = P(S)` for arbitrary
  `S ⊆ ℝ` at the diagonal seat `ℓ²(ℕ; ℂ)`, `A eₙ = aₙ eₙ`,
  and proves `P(∅) = 0`, `P(univ) = 1`,
  `P(S ∩ T) = P(S) P(T)`, idempotence, self-adjointness,
  disjoint ranges orthogonal, and contractivity. It does
  **not** prove additivity over disjoint unions.
* `SpectralBorelCalculusSeatPin.lean` proves the bounded
  Borel calculus `diagBorel a f`, `(1_S)(A) = P(S)`, and
  bounded pointwise convergence is strong convergence. Its
  frontier names, in substance: countable additivity of
  `P` as a projection-valued measure.
* `UnboundedBorelDomainSeatPin.lean` proves the unbounded
  Borel calculus `f(A)` on its maximal domain and repeats
  that frontier: `∫ f(u) dP(u)` for a general `A`, and
  countable additivity of `P` as a projection-valued
  measure, remain frontier there.

This brick is exactly that frontier item **at the diagonal
seat**: `diagPVM a S := P(S)` is a projection-valued
measure there. Proved, not quoted:

* **finite additivity**: `P(S ∪ T) = P(S) + P(T)` for
  disjoint `S T`, and over a finite pairwise-disjoint
  family `P(⋃ i ∈ t, S i) = ∑ i ∈ t, P(S i)`, with the
  finite Pythagoras law for the scalar measures
  `μₓ(S) = ‖P(S) x‖²`;
* **countable additivity in the strong topology**: for
  pairwise disjoint `S : ℕ → Set ℝ` and every `x`,
  `HasSum (fun k => P(S k) x) (P(⋃ k, S k) x)`, i.e. the
  partial sums `∑ k < N, P(S k) x` converge to
  `P(⋃ k, S k) x` in norm of vectors, unconditionally in
  the index finset; hence the scalar measure `μₓ` and
  every inner-product measure `μ_{x,y}(S) = ⟪x, P(S) y⟫`
  are countably additive (`HasSum` of reals / complexes);
* **continuity of `P`**: strong continuity from below
  (monotone `S N ↑ ⋃ N, S N`) and from above (antitone
  `S N ↓ ⋂ N, S N`), via one eventual-membership lemma;
* **integral of simple functions**: for a finite family
  `∑ i ∈ t, c i • P(S i)` (`diagPVMSimpleIntegral`), its
  coordinate form, linearity in the coefficients,
  additivity over disjoint index sets, the disjoint-case
  Pythagoras identity
  `‖(∫ f dP) x‖² = ∑ i ∈ t, ‖c i‖² ‖P(S i) x‖²`, the
  resulting norm bound, and identification with the
  bounded Borel calculus: if every `S i` is Borel then
  `∫ (∑ i ∈ t, c i 1_{S i}) dP = diagBorel a f`, i.e.
  the simple-function integral is `f(A)`, and hence also
  agrees with the unbounded calculus `f(A)` of the
  previous brick on (in fact everywhere on) its domain.

Kills at full volume: countable additivity is **strong,
not norm**. Operator norm is not additive over disjoint
unions: two disjoint seat-meeting sets have
`‖P(S)‖ = ‖P(T)‖ = ‖P(S ∪ T)‖ = 1 ≠ 2`. Concretely, for
`a n = n` and the singleton partition `S k = {k}`, every
`‖P(S k)‖ = 1`, the tail residual
`‖P(⋃ k, S k) - ∑ k < N, P(S k)‖ = 1` for every `N`, the
partial sums do **not** converge in operator norm, and
`fun k => P(S k)` is not summable in operator norm —
while for every fixed `x` the same series sums in norm
of vectors to `P(⋃ k, S k) x`. Also `μₓ(S) = 0` does not
imply `P(S) = 0`: the scalar measure sees only the
component of `x` in the seat over `S`.

FENCE ON ITS FACE: the diagonal spectral seat only —
`ℓ²(ℕ; ℂ)` with a real eigenvalue sequence `a`, where the
spectral theorem is explicit. This is **not** a general
spectral theorem, **not** a projection-valued measure for
a general unbounded self-adjoint `LinearPMap`, and not a
continuum statement. FRONTIER, named not claimed: Mathlib
at this pin has no spectral measure / projection-valued
measure and no Borel functional calculus for general
unbounded self-adjoint operators, so `∫ f(u) dP(u)` for a
general `A` (in particular the field/momentum operators
of the earlier seats), the passage from simple functions
to general Borel `f` as an integral against a general
`P`, and the passage from this seat to continuum
spacetime fields remain frontier. No continuum spacetime
field, no OS bundle inhabited, no represented-theory mass
gap, NOT continuum QFT/Yang--Mills/Clay. Euclidean
covariance (E1) stands.
-/

open Filter Topology

namespace ThetLogos

attribute [local instance] Classical.propDecidable

/-! ## The diagonal projection-valued measure -/

/-- The projection-valued measure of the diagonal operator
with eigenvalue sequence `a`: `diagPVM a S = P(S)`, the
multiplier by the indicator of `{n | a n ∈ S}`. This is
`diagStoneProj` of the Stone seat, named here for its
measure role; the additivity theorems below are the new
content. -/
noncomputable def diagPVM (a : ℕ → ℝ) (S : Set ℝ) :
    DiagStoneH →L[ℂ] DiagStoneH :=
  diagStoneProj a S

@[simp]
theorem diagPVM_apply_coord (a : ℕ → ℝ) (S : Set ℝ)
    (x : DiagStoneH) (n : ℕ) :
    diagPVM a S x n
      = (if a n ∈ S then 1 else 0) * x n := rfl

theorem diagPVM_empty (a : ℕ → ℝ) :
    diagPVM a ∅ = 0 := diagStoneProj_empty a

theorem diagPVM_univ (a : ℕ → ℝ) :
    diagPVM a Set.univ = 1 := diagStoneProj_univ a

theorem diagPVM_inter_mul (a : ℕ → ℝ) (S T : Set ℝ) :
    diagPVM a (S ∩ T) = diagPVM a S * diagPVM a T :=
  diagStoneProj_inter_mul a S T

theorem diagPVM_mul_self (a : ℕ → ℝ) (S : Set ℝ) :
    diagPVM a S * diagPVM a S = diagPVM a S :=
  diagStoneProj_mul_self a S

theorem diagPVM_isSelfAdjoint (a : ℕ → ℝ) (S : Set ℝ) :
    IsSelfAdjoint (diagPVM a S) :=
  diagStoneProj_isSelfAdjoint a S

theorem diagPVM_disjoint_mul (a : ℕ → ℝ)
    {S T : Set ℝ} (h : Disjoint S T) :
    diagPVM a S * diagPVM a T = 0 :=
  diagStoneProj_disjoint_mul a h

theorem diagPVM_compl (a : ℕ → ℝ) (S : Set ℝ) :
    diagPVM a Sᶜ = 1 - diagPVM a S :=
  diagStoneProj_compl a S

/-- Contractivity on vectors: `‖P(S) x‖ ≤ ‖x‖`. -/
theorem diagPVM_norm_apply_le (a : ℕ → ℝ) (S : Set ℝ)
    (x : DiagStoneH) : ‖diagPVM a S x‖ ≤ ‖x‖ :=
  diagStoneProj_norm_le a S x

/-- Operator-norm contractivity: `‖P(S)‖ ≤ 1`. -/
theorem diagPVM_opNorm_le_one (a : ℕ → ℝ) (S : Set ℝ) :
    ‖diagPVM a S‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun x => ?_
  simpa using diagPVM_norm_apply_le a S x

/-- `P(S)` fixes a basis vector over the seat:
`a n ∈ S` gives `P(S) eₙ = eₙ`. -/
theorem diagPVM_basis_of_mem (a : ℕ → ℝ) {S : Set ℝ}
    {n : ℕ} (hn : a n ∈ S) :
    diagPVM a S (diagStoneBasis n) = diagStoneBasis n := by
  ext k
  rw [diagPVM_apply_coord, diagStoneBasis_apply]
  by_cases hk : k = n
  · subst hk
    simp [hn]
  · simp [hk]

/-- `P(S)` kills a basis vector off the seat:
`a n ∉ S` gives `P(S) eₙ = 0`. -/
theorem diagPVM_basis_of_notMem (a : ℕ → ℝ) {S : Set ℝ}
    {n : ℕ} (hn : a n ∉ S) :
    diagPVM a S (diagStoneBasis n) = 0 := by
  ext k
  rw [diagPVM_apply_coord, diagStoneBasis_apply]
  by_cases hk : k = n
  · subst hk
    simp [hn]
  · simp [hk]

/-- Sharpness: if `S` meets the seat `range a` then
`‖P(S)‖ = 1`. -/
theorem diagPVM_opNorm_eq_one_of_mem (a : ℕ → ℝ)
    {S : Set ℝ} (hS : ∃ n : ℕ, a n ∈ S) :
    ‖diagPVM a S‖ = 1 := by
  obtain ⟨n, hn⟩ := hS
  apply le_antisymm (diagPVM_opNorm_le_one a S)
  have hle := (diagPVM a S).le_opNorm (diagStoneBasis n)
  rw [diagPVM_basis_of_mem a hn, diagStone_norm_basis,
    mul_one] at hle
  exact hle

/-- If `S` misses the seat entirely then `P(S) = 0`:
the measure sees only `range a`. -/
theorem diagPVM_eq_zero_of_forall_notMem (a : ℕ → ℝ)
    {S : Set ℝ} (hS : ∀ n : ℕ, a n ∉ S) :
    diagPVM a S = 0 := by
  ext x n
  rw [diagPVM_apply_coord]
  simp [hS n]

theorem diagPVM_eq_zero_iff (a : ℕ → ℝ) (S : Set ℝ) :
    diagPVM a S = 0 ↔ ∀ n : ℕ, a n ∉ S := by
  constructor
  · intro h n hn
    have h1 := congrFun (congrArg DFunLike.coe h)
      (diagStoneBasis n)
    rw [diagPVM_basis_of_mem a hn] at h1
    simp only [zero_apply] at h1
    have hnorm := congrArg (fun y : DiagStoneH => ‖y‖) h1
    rw [diagStone_norm_basis] at hnorm
    simp at hnorm
  · exact diagPVM_eq_zero_of_forall_notMem a

/-- Monotonicity in the set, vector form: `S ⊆ T` gives
`P(S) P(T) = P(S)`. -/
theorem diagPVM_mono_mul (a : ℕ → ℝ)
    {S T : Set ℝ} (h : S ⊆ T) :
    diagPVM a S * diagPVM a T = diagPVM a S :=
  diagStoneProj_mono_mul a h

/-- Difference over a subset: `U ⊆ T` gives
`P(T) - P(U) = P(T \ U)`. -/
theorem diagPVM_sub_of_subset (a : ℕ → ℝ)
    {U T : Set ℝ} (h : U ⊆ T) :
    diagPVM a T - diagPVM a U = diagPVM a (T \ U) := by
  ext x n
  simp only [sub_apply,
    diagPVM_apply_coord]
  by_cases hnT : a n ∈ T <;> by_cases hnU : a n ∈ U <;>
    simp [hnT, hnU]
  exact absurd (h hnU) hnT

/-- Monotonicity of the scalar mass: `S ⊆ T` gives
`‖P(S) x‖ ≤ ‖P(T) x‖`. -/
theorem diagPVM_norm_apply_mono (a : ℕ → ℝ)
    {S T : Set ℝ} (h : S ⊆ T) (x : DiagStoneH) :
    ‖diagPVM a S x‖ ≤ ‖diagPVM a T x‖ := by
  apply diagStone_norm_le_of_coord_le
  intro n
  rw [diagPVM_apply_coord, diagPVM_apply_coord]
  by_cases hnS : a n ∈ S
  · simp [hnS, h hnS]
  · simp [hnS]

/-! ## Finite additivity over disjoint unions -/

/-- **Finite additivity, two sets**: disjoint `S T` give
`P(S ∪ T) = P(S) + P(T)`. -/
theorem diagPVM_union_add_of_disjoint (a : ℕ → ℝ)
    {S T : Set ℝ} (h : Disjoint S T) :
    diagPVM a (S ∪ T) = diagPVM a S + diagPVM a T := by
  ext x n
  simp only [add_apply,
    diagPVM_apply_coord]
  by_cases hnS : a n ∈ S
  · have hnT : a n ∉ T :=
      fun hT => Set.disjoint_left.mp h hnS hT
    simp [hnS, hnT]
  · by_cases hnT : a n ∈ T <;> simp [hnS, hnT]

/-- **Finite additivity, finite family**: for pairwise
disjoint `S i` (`i ∈ t`),
`P(⋃ i ∈ t, S i) = ∑ i ∈ t, P(S i)`. -/
theorem diagPVM_biUnion_sum_of_disjoint {ι : Type*}
    (a : ℕ → ℝ) (t : Finset ι) (S : ι → Set ℝ)
    (hdisj : ∀ i ∈ t, ∀ j ∈ t, i ≠ j →
      Disjoint (S i) (S j)) :
    diagPVM a (⋃ i ∈ t, S i)
      = ∑ i ∈ t, diagPVM a (S i) := by
  induction t using Finset.induction with
  | empty => simp [diagPVM_empty]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    have hdisj_t : ∀ j ∈ t, ∀ k ∈ t, j ≠ k →
        Disjoint (S j) (S k) :=
      fun j hj k hk hjk => hdisj j (Finset.mem_insert_of_mem hj)
        k (Finset.mem_insert_of_mem hk) hjk
    rw [← ih hdisj_t]
    have hunion : (⋃ j ∈ insert i t, S j)
        = S i ∪ ⋃ j ∈ t, S j := by
      rw [Finset.set_biUnion_insert]
    rw [hunion]
    apply diagPVM_union_add_of_disjoint
    rw [Set.disjoint_left]
    rintro u hu hmem
    simp only [Set.mem_iUnion₂] at hmem
    obtain ⟨j, hj, huj⟩ := hmem
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    exact Set.disjoint_left.mp
      (hdisj i (Finset.mem_insert_self i t) j
        (Finset.mem_insert_of_mem hj) hij) hu huj

/-- Finite additivity applied to a vector. -/
theorem diagPVM_biUnion_apply_sum_of_disjoint {ι : Type*}
    (a : ℕ → ℝ) (t : Finset ι) (S : ι → Set ℝ)
    (hdisj : ∀ i ∈ t, ∀ j ∈ t, i ≠ j →
      Disjoint (S i) (S j)) (x : DiagStoneH) :
    diagPVM a (⋃ i ∈ t, S i) x
      = ∑ i ∈ t, diagPVM a (S i) x := by
  rw [diagPVM_biUnion_sum_of_disjoint a t S hdisj]
  simp

/-! ## The scalar and inner-product measures -/

/-- The scalar measure of `x` against `P`:
`μₓ(S) = ‖P(S) x‖²`. -/
noncomputable def diagPVMScalar (a : ℕ → ℝ)
    (x : DiagStoneH) (S : Set ℝ) : ℝ :=
  ‖diagPVM a S x‖ ^ 2

theorem diagPVMScalar_nonneg (a : ℕ → ℝ)
    (x : DiagStoneH) (S : Set ℝ) :
    0 ≤ diagPVMScalar a x S := by
  unfold diagPVMScalar
  positivity

theorem diagPVMScalar_empty (a : ℕ → ℝ)
    (x : DiagStoneH) : diagPVMScalar a x ∅ = 0 := by
  unfold diagPVMScalar
  rw [diagPVM_empty]
  simp

theorem diagPVMScalar_univ (a : ℕ → ℝ)
    (x : DiagStoneH) :
    diagPVMScalar a x Set.univ = ‖x‖ ^ 2 := by
  unfold diagPVMScalar
  rw [diagPVM_univ]
  simp

theorem diagPVMScalar_mono (a : ℕ → ℝ)
    (x : DiagStoneH) {S T : Set ℝ} (h : S ⊆ T) :
    diagPVMScalar a x S ≤ diagPVMScalar a x T := by
  unfold diagPVMScalar
  exact pow_le_pow_left₀ (norm_nonneg _)
    (diagPVM_norm_apply_mono a h x) 2

theorem diagPVMScalar_le (a : ℕ → ℝ)
    (x : DiagStoneH) (S : Set ℝ) :
    diagPVMScalar a x S ≤ ‖x‖ ^ 2 := by
  unfold diagPVMScalar
  exact pow_le_pow_left₀ (norm_nonneg _)
    (diagPVM_norm_apply_le a S x) 2

/-- Pythagoras for two disjoint sets:
`μₓ(S ∪ T) = μₓ(S) + μₓ(T)`. -/
theorem diagPVMScalar_union_add_of_disjoint (a : ℕ → ℝ)
    (x : DiagStoneH) {S T : Set ℝ} (h : Disjoint S T) :
    diagPVMScalar a x (S ∪ T)
      = diagPVMScalar a x S + diagPVMScalar a x T := by
  unfold diagPVMScalar
  rw [diagPVM_union_add_of_disjoint a h]
  simp only [add_apply]
  have horth : inner ℂ (diagPVM a S x)
      (diagPVM a T x) = 0 :=
    diagStoneProj_inner_disjoint a h x x
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (𝕜 := ℂ) (diagPVM a S x) (diagPVM a T x) horth
  rw [sq, sq, sq]
  exact hpyth

/-- Finite Pythagoras: the scalar measure is finitely
additive over a pairwise-disjoint finite family. -/
theorem diagPVMScalar_biUnion_sum_of_disjoint {ι : Type*}
    (a : ℕ → ℝ) (x : DiagStoneH) (t : Finset ι)
    (S : ι → Set ℝ)
    (hdisj : ∀ i ∈ t, ∀ j ∈ t, i ≠ j →
      Disjoint (S i) (S j)) :
    diagPVMScalar a x (⋃ i ∈ t, S i)
      = ∑ i ∈ t, diagPVMScalar a x (S i) := by
  induction t using Finset.induction with
  | empty => simp [diagPVMScalar_empty]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    have hdisj_t : ∀ j ∈ t, ∀ k ∈ t, j ≠ k →
        Disjoint (S j) (S k) :=
      fun j hj k hk hjk => hdisj j (Finset.mem_insert_of_mem hj)
        k (Finset.mem_insert_of_mem hk) hjk
    rw [← ih hdisj_t]
    have hunion : (⋃ j ∈ insert i t, S j)
        = S i ∪ ⋃ j ∈ t, S j := by
      rw [Finset.set_biUnion_insert]
    rw [hunion]
    apply diagPVMScalar_union_add_of_disjoint
    rw [Set.disjoint_left]
    rintro u hu hmem
    simp only [Set.mem_iUnion₂] at hmem
    obtain ⟨j, hj, huj⟩ := hmem
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    exact Set.disjoint_left.mp
      (hdisj i (Finset.mem_insert_self i t) j
        (Finset.mem_insert_of_mem hj) hij) hu huj

/-- The inner-product (complex) measure
`μ_{x,y}(S) = ⟪x, P(S) y⟫`. -/
noncomputable def diagPVMInner (a : ℕ → ℝ)
    (x y : DiagStoneH) (S : Set ℝ) : ℂ :=
  inner ℂ x (diagPVM a S y)

/-- Self-adjointness moves `P(S)` to the other side:
`⟪x, P(S) y⟫ = ⟪P(S) x, y⟫`. -/
theorem diagPVMInner_eq_inner_left (a : ℕ → ℝ)
    (x y : DiagStoneH) (S : Set ℝ) :
    diagPVMInner a x y S
      = inner ℂ (diagPVM a S x) y := by
  unfold diagPVMInner
  have hstar : star (diagPVM a S) = diagPVM a S :=
    diagPVM_isSelfAdjoint a S
  rw [ContinuousLinearMap.star_eq_adjoint] at hstar
  rw [← hstar, ContinuousLinearMap.adjoint_inner_right, hstar]

theorem diagPVMInner_empty (a : ℕ → ℝ)
    (x y : DiagStoneH) : diagPVMInner a x y ∅ = 0 := by
  unfold diagPVMInner
  rw [diagPVM_empty]
  simp

theorem diagPVMInner_univ (a : ℕ → ℝ)
    (x y : DiagStoneH) :
    diagPVMInner a x y Set.univ = inner ℂ x y := by
  unfold diagPVMInner
  rw [diagPVM_univ]
  simp

/-- Finite additivity of the inner-product measure. -/
theorem diagPVMInner_biUnion_sum_of_disjoint {ι : Type*}
    (a : ℕ → ℝ) (x y : DiagStoneH) (t : Finset ι)
    (S : ι → Set ℝ)
    (hdisj : ∀ i ∈ t, ∀ j ∈ t, i ≠ j →
      Disjoint (S i) (S j)) :
    diagPVMInner a x y (⋃ i ∈ t, S i)
      = ∑ i ∈ t, diagPVMInner a x y (S i) := by
  unfold diagPVMInner
  rw [diagPVM_biUnion_apply_sum_of_disjoint a t S hdisj y,
    inner_sum]


/-! ## Strong continuity and countable additivity -/

/-- **Strong continuity from eventual membership**: if for
every `u` the membership `u ∈ T N` eventually agrees with
`u ∈ Tlim`, then `P(T N) x → P(Tlim) x` for every `x`.
This one lemma carries continuity from below, continuity
from above, and countable additivity. -/
theorem diagPVM_tendsto_of_eventually_mem (a : ℕ → ℝ)
    (T : ℕ → Set ℝ) (Tlim : Set ℝ)
    (h : ∀ u : ℝ, ∀ᶠ N in atTop, (u ∈ T N ↔ u ∈ Tlim))
    (x : DiagStoneH) :
    Tendsto (fun N => diagPVM a (T N) x) atTop
      (𝓝 (diagPVM a Tlim x)) := by
  refine diagStone_tendsto_of_finite_approx
    (F := fun N => diagPVM a (T N))
    (G := diagPVM a Tlim) ?_ ?_ ?_ x
  · intro N y
    exact diagPVM_norm_apply_le a (T N) y
  · intro y
    exact diagPVM_norm_apply_le a Tlim y
  · rintro y ⟨s, hs⟩
    refine diagStone_tendsto_of_finite_support_coord
      (s := s) ?_ ?_ ?_
    · intro N n hn
      rw [diagPVM_apply_coord, hs n hn, mul_zero]
    · intro n hn
      rw [diagPVM_apply_coord, hs n hn, mul_zero]
    · intro n _
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h (a n))
      refine tendsto_atTop_of_eventually_const (i₀ := N₀)
        fun N hN => ?_
      rw [diagPVM_apply_coord, diagPVM_apply_coord]
      by_cases hn : a n ∈ Tlim
      · have hnN : a n ∈ T N := (hN₀ N hN).mpr hn
        simp [hn, hnN]
      · have hnN : a n ∉ T N :=
          fun hmem => hn ((hN₀ N hN).mp hmem)
        simp [hn, hnN]

/-- **Strong continuity from below**: monotone `S` gives
`P(S N) x → P(⋃ N, S N) x`. -/
theorem diagPVM_tendsto_iUnion_of_monotone (a : ℕ → ℝ)
    {S : ℕ → Set ℝ} (hS : Monotone S) (x : DiagStoneH) :
    Tendsto (fun N => diagPVM a (S N) x) atTop
      (𝓝 (diagPVM a (⋃ N, S N) x)) := by
  apply diagPVM_tendsto_of_eventually_mem
  intro u
  by_cases hu : ∃ N, u ∈ S N
  · obtain ⟨N₀, hN₀⟩ := hu
    refine eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
    constructor
    · intro _
      exact Set.mem_iUnion.mpr ⟨_, hN₀⟩
    · intro _
      exact hS hN hN₀
  · refine Eventually.of_forall fun N => ?_
    constructor
    · intro hmem
      exact absurd ⟨N, hmem⟩ hu
    · intro hmem
      simp only [Set.mem_iUnion] at hmem
      exact absurd hmem hu

/-- **Strong continuity from above**: antitone `S` gives
`P(S N) x → P(⋂ N, S N) x`. No finiteness hypothesis is
needed: projections are contractive. -/
theorem diagPVM_tendsto_iInter_of_antitone (a : ℕ → ℝ)
    {S : ℕ → Set ℝ} (hS : Antitone S) (x : DiagStoneH) :
    Tendsto (fun N => diagPVM a (S N) x) atTop
      (𝓝 (diagPVM a (⋂ N, S N) x)) := by
  apply diagPVM_tendsto_of_eventually_mem
  intro u
  by_cases hu : ∀ N, u ∈ S N
  · refine Eventually.of_forall fun N => ?_
    constructor
    · intro _
      exact Set.mem_iInter.mpr hu
    · intro _
      exact hu N
  · push Not at hu
    obtain ⟨N₀, hN₀⟩ := hu
    refine eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
    constructor
    · intro hmem
      exact absurd (hS hN hmem) hN₀
    · intro hmem
      exact Set.mem_iInter.mp hmem N

/-- **Countable additivity, strong form (partial sums)**:
for pairwise disjoint `S : ℕ → Set ℝ`,
`∑ k < N, P(S k) x → P(⋃ k, S k) x` for every `x`. -/
theorem diagPVM_tendsto_sum_range_of_pairwise_disjoint
    (a : ℕ → ℝ) {S : ℕ → Set ℝ}
    (hdisj : ∀ i j : ℕ, i ≠ j → Disjoint (S i) (S j)) (x : DiagStoneH) :
    Tendsto (fun N => ∑ k ∈ Finset.range N,
        diagPVM a (S k) x)
      atTop (𝓝 (diagPVM a (⋃ k, S k) x)) := by
  have hsum : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, diagPVM a (S k) x)
        = diagPVM a (⋃ k ∈ Finset.range N, S k) x := by
    intro N
    rw [diagPVM_biUnion_apply_sum_of_disjoint a
      (Finset.range N) S
      (fun i _ j _ hij => hdisj i j hij) x]
  simp only [hsum]
  apply diagPVM_tendsto_of_eventually_mem
  intro u
  by_cases hu : ∃ k, u ∈ S k
  · obtain ⟨k₀, hk₀⟩ := hu
    refine eventually_atTop.mpr ⟨k₀ + 1, fun N hN => ?_⟩
    constructor
    · intro hmem
      simp only [Set.mem_iUnion₂] at hmem
      obtain ⟨k, -, huk⟩ := hmem
      exact Set.mem_iUnion.mpr ⟨_, huk⟩
    · intro _
      simp only [Set.mem_iUnion₂]
      exact ⟨k₀, Finset.mem_range.mpr (by omega), hk₀⟩
  · refine Eventually.of_forall fun N => ?_
    constructor
    · intro hmem
      simp only [Set.mem_iUnion₂] at hmem
      obtain ⟨k, -, huk⟩ := hmem
      exact absurd ⟨k, huk⟩ hu
    · intro hmem
      simp only [Set.mem_iUnion] at hmem
      exact absurd hmem hu

/-- **Countable additivity, strong form (`HasSum`)**:
for pairwise disjoint `S : ℕ → Set ℝ` and every `x`, the
series `∑ k, P(S k) x` sums unconditionally (over index
finsets) to `P(⋃ k, S k) x`. The proof bounds the residual
over any index finset containing an initial segment by
the initial-segment residual, using
`P(T) - P(U) = P(T \ U)` and monotonicity of the mass. -/
theorem diagPVM_hasSum_of_pairwise_disjoint
    (a : ℕ → ℝ) {S : ℕ → Set ℝ}
    (hdisj : ∀ i j : ℕ, i ≠ j → Disjoint (S i) (S j)) (x : DiagStoneH) :
    HasSum (fun k => diagPVM a (S k) x)
      (diagPVM a (⋃ k, S k) x) := by
  unfold HasSum
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim := diagPVM_tendsto_sum_range_of_pairwise_disjoint
    a hdisj x
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  have hN' : dist (∑ k ∈ Finset.range N,
        diagPVM a (S k) x)
      (diagPVM a (⋃ k, S k) x) < ε := hN N le_rfl
  filter_upwards [eventually_ge_atTop (Finset.range N)]
    with t ht
  -- Residual over `t` is `P(union \ ⋃ k ∈ t, S k) x`.
  have hsub_t : (⋃ k ∈ t, S k) ⊆ ⋃ k, S k := by
    intro u hu
    simp only [Set.mem_iUnion₂] at hu
    obtain ⟨k, -, huk⟩ := hu
    exact Set.mem_iUnion.mpr ⟨_, huk⟩
  have hsub_N : (⋃ k ∈ Finset.range N, S k) ⊆ ⋃ k, S k := by
    intro u hu
    simp only [Set.mem_iUnion₂] at hu
    obtain ⟨k, -, huk⟩ := hu
    exact Set.mem_iUnion.mpr ⟨_, huk⟩
  have hres_t : diagPVM a (⋃ k, S k) x
        - ∑ k ∈ t, diagPVM a (S k) x
      = diagPVM a ((⋃ k, S k) \ ⋃ k ∈ t, S k) x := by
    rw [← diagPVM_biUnion_apply_sum_of_disjoint a t S
      (fun i _ j _ hij => hdisj i j hij) x,
      ← sub_apply,
      diagPVM_sub_of_subset a hsub_t]
  have hres_N : diagPVM a (⋃ k, S k) x
        - ∑ k ∈ Finset.range N, diagPVM a (S k) x
      = diagPVM a ((⋃ k, S k) \ ⋃ k ∈ Finset.range N, S k) x := by
    rw [← diagPVM_biUnion_apply_sum_of_disjoint a
      (Finset.range N) S
      (fun i _ j _ hij => hdisj i j hij) x,
      ← sub_apply,
      diagPVM_sub_of_subset a hsub_N]
  have hmono : ((⋃ k, S k) \ ⋃ k ∈ t, S k)
      ⊆ (⋃ k, S k) \ ⋃ k ∈ Finset.range N, S k := by
    intro u hu
    refine ⟨hu.1, fun hmem => hu.2 ?_⟩
    simp only [Set.mem_iUnion₂] at hmem ⊢
    obtain ⟨k, hk, huk⟩ := hmem
    exact ⟨k, ht hk, huk⟩
  calc dist (∑ k ∈ t, diagPVM a (S k) x)
        (diagPVM a (⋃ k, S k) x)
      = ‖diagPVM a ((⋃ k, S k) \ ⋃ k ∈ t, S k) x‖ := by
        rw [dist_eq_norm, norm_sub_rev, hres_t]
    _ ≤ ‖diagPVM a
          ((⋃ k, S k) \ ⋃ k ∈ Finset.range N, S k) x‖ :=
        diagPVM_norm_apply_mono a hmono x
    _ = dist (∑ k ∈ Finset.range N, diagPVM a (S k) x)
          (diagPVM a (⋃ k, S k) x) := by
        rw [dist_eq_norm, norm_sub_rev, hres_N]
    _ < ε := hN'

theorem diagPVM_summable_of_pairwise_disjoint
    (a : ℕ → ℝ) {S : ℕ → Set ℝ}
    (hdisj : ∀ i j : ℕ, i ≠ j → Disjoint (S i) (S j)) (x : DiagStoneH) :
    Summable fun k => diagPVM a (S k) x :=
  (diagPVM_hasSum_of_pairwise_disjoint a hdisj x).summable

theorem diagPVM_tsum_eq_of_pairwise_disjoint
    (a : ℕ → ℝ) {S : ℕ → Set ℝ}
    (hdisj : ∀ i j : ℕ, i ≠ j → Disjoint (S i) (S j)) (x : DiagStoneH) :
    (∑' k, diagPVM a (S k) x)
      = diagPVM a (⋃ k, S k) x :=
  (diagPVM_hasSum_of_pairwise_disjoint a hdisj x).tsum_eq

/-- Countable additivity over a partition of `ℝ`:
`∑ k, P(S k) x` sums to `x` itself. -/
theorem diagPVM_hasSum_of_partition (a : ℕ → ℝ)
    {S : ℕ → Set ℝ} (hdisj : ∀ i j : ℕ, i ≠ j → Disjoint (S i) (S j))
    (hunion : ⋃ k, S k = Set.univ) (x : DiagStoneH) :
    HasSum (fun k => diagPVM a (S k) x) x := by
  have h := diagPVM_hasSum_of_pairwise_disjoint a hdisj x
  rw [hunion, diagPVM_univ] at h
  simpa using h

/-- The tail of a disjoint union vanishes strongly:
`P(⋃ k, S (k + N)) x → 0`. -/
theorem diagPVM_tendsto_tail_of_pairwise_disjoint
    (a : ℕ → ℝ) {S : ℕ → Set ℝ}
    (hdisj : ∀ i j : ℕ, i ≠ j → Disjoint (S i) (S j)) (x : DiagStoneH) :
    Tendsto (fun N => diagPVM a (⋃ k, S (k + N)) x)
      atTop (𝓝 0) := by
  have hlim := diagPVM_tendsto_sum_range_of_pairwise_disjoint
    a hdisj x
  have htail : ∀ N : ℕ,
      diagPVM a (⋃ k, S (k + N)) x
        = diagPVM a (⋃ k, S k) x
          - ∑ k ∈ Finset.range N, diagPVM a (S k) x := by
    intro N
    have hsub : (⋃ k ∈ Finset.range N, S k) ⊆ ⋃ k, S k := by
      intro u hu
      simp only [Set.mem_iUnion₂] at hu
      obtain ⟨k, -, huk⟩ := hu
      exact Set.mem_iUnion.mpr ⟨_, huk⟩
    have hset : (⋃ k, S (k + N))
        = (⋃ k, S k) \ ⋃ k ∈ Finset.range N, S k := by
      ext u
      constructor
      · intro hu
        simp only [Set.mem_iUnion] at hu
        obtain ⟨k, huk⟩ := hu
        refine ⟨Set.mem_iUnion.mpr ⟨_, huk⟩, ?_⟩
        simp only [Set.mem_iUnion₂]
        rintro ⟨j, hj, huj⟩
        rw [Finset.mem_range] at hj
        have hne : j ≠ k + N := by omega
        exact Set.disjoint_left.mp (hdisj j (k + N) hne) huj huk
      · intro hu
        obtain ⟨hu1, hu2⟩ := hu
        simp only [Set.mem_iUnion] at hu1
        obtain ⟨k, huk⟩ := hu1
        by_cases hk : k < N
        · exfalso
          apply hu2
          simp only [Set.mem_iUnion₂]
          exact ⟨k, Finset.mem_range.mpr hk, huk⟩
        · obtain ⟨m, rfl⟩ : ∃ m, k = m + N :=
            ⟨k - N, by omega⟩
          exact Set.mem_iUnion.mpr ⟨_, huk⟩
    rw [hset, ← diagPVM_sub_of_subset a hsub]
    rw [sub_apply,
      diagPVM_biUnion_apply_sum_of_disjoint a
        (Finset.range N) S
        (fun i _ j _ hij => hdisj i j hij) x]
  simp only [htail]
  have h := (tendsto_const_nhds (x := diagPVM a (⋃ k, S k) x)).sub hlim
  simpa only [Pi.sub_apply, sub_self] using h

/-! ## Countable additivity of the scalar measures -/

/-- **Countable additivity of `μₓ`**: for pairwise
disjoint `S`, `HasSum (fun k => μₓ(S k)) μₓ(⋃ k, S k)`. -/
theorem diagPVMScalar_hasSum_of_pairwise_disjoint
    (a : ℕ → ℝ) (x : DiagStoneH) {S : ℕ → Set ℝ}
    (hdisj : ∀ i j : ℕ, i ≠ j → Disjoint (S i) (S j)) :
    HasSum (fun k => diagPVMScalar a x (S k))
      (diagPVMScalar a x (⋃ k, S k)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg
    (fun k => diagPVMScalar_nonneg a x (S k))]
  have hfin : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, diagPVMScalar a x (S k))
        = diagPVMScalar a x (⋃ k ∈ Finset.range N, S k) := by
    intro N
    rw [diagPVMScalar_biUnion_sum_of_disjoint a x
      (Finset.range N) S
      (fun i _ j _ hij => hdisj i j hij)]
  simp only [hfin]
  unfold diagPVMScalar
  have hlim : Tendsto
      (fun N => diagPVM a (⋃ k ∈ Finset.range N, S k) x)
      atTop (𝓝 (diagPVM a (⋃ k, S k) x)) := by
    have h := diagPVM_tendsto_sum_range_of_pairwise_disjoint
      a hdisj x
    have hsum : ∀ N : ℕ,
        (∑ k ∈ Finset.range N, diagPVM a (S k) x)
          = diagPVM a (⋃ k ∈ Finset.range N, S k) x := by
      intro N
      rw [diagPVM_biUnion_apply_sum_of_disjoint a
        (Finset.range N) S
        (fun i _ j _ hij => hdisj i j hij) x]
    simpa only [hsum] using h
  exact ((continuous_norm.tendsto _).comp hlim).pow 2

theorem diagPVMScalar_summable_of_pairwise_disjoint
    (a : ℕ → ℝ) (x : DiagStoneH) {S : ℕ → Set ℝ}
    (hdisj : ∀ i j : ℕ, i ≠ j → Disjoint (S i) (S j)) :
    Summable fun k => diagPVMScalar a x (S k) :=
  (diagPVMScalar_hasSum_of_pairwise_disjoint a x hdisj).summable

theorem diagPVMScalar_tsum_eq_of_pairwise_disjoint
    (a : ℕ → ℝ) (x : DiagStoneH) {S : ℕ → Set ℝ}
    (hdisj : ∀ i j : ℕ, i ≠ j → Disjoint (S i) (S j)) :
    (∑' k, diagPVMScalar a x (S k))
      = diagPVMScalar a x (⋃ k, S k) :=
  (diagPVMScalar_hasSum_of_pairwise_disjoint a x hdisj).tsum_eq

/-- Parseval over a partition of `ℝ`:
`∑ k, ‖P(S k) x‖² = ‖x‖²`. -/
theorem diagPVMScalar_hasSum_of_partition (a : ℕ → ℝ)
    (x : DiagStoneH) {S : ℕ → Set ℝ}
    (hdisj : ∀ i j : ℕ, i ≠ j → Disjoint (S i) (S j))
    (hunion : ⋃ k, S k = Set.univ) :
    HasSum (fun k => diagPVMScalar a x (S k)) (‖x‖ ^ 2) := by
  have h := diagPVMScalar_hasSum_of_pairwise_disjoint a x hdisj
  rw [hunion, diagPVMScalar_univ] at h
  exact h

/-- **Countable additivity of `μ_{x,y}`**: the complex
measure is countably additive, by applying the continuous
linear functional `⟪x, ·⟫` to the strong `HasSum`. -/
theorem diagPVMInner_hasSum_of_pairwise_disjoint
    (a : ℕ → ℝ) (x y : DiagStoneH) {S : ℕ → Set ℝ}
    (hdisj : ∀ i j : ℕ, i ≠ j → Disjoint (S i) (S j)) :
    HasSum (fun k => diagPVMInner a x y (S k))
      (diagPVMInner a x y (⋃ k, S k)) := by
  have h := (diagPVM_hasSum_of_pairwise_disjoint a hdisj y).map
    (innerSL ℂ x) (innerSL ℂ x).continuous
  unfold diagPVMInner
  simpa only [Function.comp_def, innerSL_apply_apply]
    using h

theorem diagPVMInner_tsum_eq_of_pairwise_disjoint
    (a : ℕ → ℝ) (x y : DiagStoneH) {S : ℕ → Set ℝ}
    (hdisj : ∀ i j : ℕ, i ≠ j → Disjoint (S i) (S j)) :
    (∑' k, diagPVMInner a x y (S k))
      = diagPVMInner a x y (⋃ k, S k) :=
  (diagPVMInner_hasSum_of_pairwise_disjoint a x y hdisj).tsum_eq


/-! ## Integral of simple functions against `P` -/

/-- The integral of a simple function against `P`, in
partition form: `∫ (∑ i ∈ t, c i 1_{S i}) dP
= ∑ i ∈ t, c i • P(S i)`. No disjointness or measurability
is needed to form it; disjointness gives the Pythagoras
identity and measurability identifies it with `f(A)`. -/
noncomputable def diagPVMSimpleIntegral {ι : Type*}
    (a : ℕ → ℝ) (t : Finset ι) (c : ι → ℂ)
    (S : ι → Set ℝ) : DiagStoneH →L[ℂ] DiagStoneH :=
  ∑ i ∈ t, c i • diagPVM a (S i)

/-- The simple function itself:
`u ↦ ∑ i ∈ t, c i 1_{S i}(u)`. -/
noncomputable def diagPVMSimpleFunction {ι : Type*}
    (t : Finset ι) (c : ι → ℂ) (S : ι → Set ℝ) :
    ℝ → ℂ :=
  fun u => ∑ i ∈ t, (S i).indicator (fun _ => c i) u

theorem diagPVMSimpleIntegral_apply {ι : Type*}
    (a : ℕ → ℝ) (t : Finset ι) (c : ι → ℂ)
    (S : ι → Set ℝ) (x : DiagStoneH) :
    diagPVMSimpleIntegral a t c S x
      = ∑ i ∈ t, c i • diagPVM a (S i) x := by
  simp [diagPVMSimpleIntegral]

theorem diagPVMSimpleIntegral_apply_coord {ι : Type*}
    (a : ℕ → ℝ) (t : Finset ι) (c : ι → ℂ)
    (S : ι → Set ℝ) (x : DiagStoneH) (n : ℕ) :
    diagPVMSimpleIntegral a t c S x n
      = (∑ i ∈ t, c i * (if a n ∈ S i then 1 else 0))
          * x n := by
  rw [diagPVMSimpleIntegral_apply, lp.coeFn_sum]
  simp only [Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, diagPVM_apply_coord]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem diagPVMSimpleIntegral_empty {ι : Type*}
    (a : ℕ → ℝ) (c : ι → ℂ) (S : ι → Set ℝ) :
    diagPVMSimpleIntegral a ∅ c S = 0 := by
  simp [diagPVMSimpleIntegral]

theorem diagPVMSimpleIntegral_single {ι : Type*}
    (a : ℕ → ℝ) (i : ι) (c : ι → ℂ) (S : ι → Set ℝ) :
    diagPVMSimpleIntegral a {i} c S
      = c i • diagPVM a (S i) := by
  simp [diagPVMSimpleIntegral]

/-- The projection itself is the integral of its
indicator: `∫ 1_{S i} dP = P(S i)`. -/
theorem diagPVMSimpleIntegral_single_one {ι : Type*}
    (a : ℕ → ℝ) (i : ι) (S : ι → Set ℝ) :
    diagPVMSimpleIntegral a {i} (fun _ => 1) S
      = diagPVM a (S i) := by
  simp [diagPVMSimpleIntegral]

theorem diagPVMSimpleIntegral_add_coeff {ι : Type*}
    (a : ℕ → ℝ) (t : Finset ι) (c d : ι → ℂ)
    (S : ι → Set ℝ) :
    diagPVMSimpleIntegral a t (fun i => c i + d i) S
      = diagPVMSimpleIntegral a t c S
        + diagPVMSimpleIntegral a t d S := by
  apply ContinuousLinearMap.ext
  intro x
  rw [diagPVMSimpleIntegral_apply, add_apply,
    diagPVMSimpleIntegral_apply, diagPVMSimpleIntegral_apply,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_smul]

theorem diagPVMSimpleIntegral_smul_coeff {ι : Type*}
    (a : ℕ → ℝ) (t : Finset ι) (z : ℂ) (c : ι → ℂ)
    (S : ι → Set ℝ) :
    diagPVMSimpleIntegral a t (fun i => z * c i) S
      = z • diagPVMSimpleIntegral a t c S := by
  simp only [diagPVMSimpleIntegral, Finset.smul_sum,
    smul_smul]

theorem diagPVMSimpleIntegral_union_index {ι : Type*}
    (a : ℕ → ℝ) {t u : Finset ι} (h : Disjoint t u)
    (c : ι → ℂ) (S : ι → Set ℝ) :
    diagPVMSimpleIntegral a (t ∪ u) c S
      = diagPVMSimpleIntegral a t c S
        + diagPVMSimpleIntegral a u c S := by
  simp only [diagPVMSimpleIntegral, Finset.sum_union h]

/-- Integral of a constant over a finite partition of
`ℝ` is that constant times the identity. -/
theorem diagPVMSimpleIntegral_const_of_partition
    {ι : Type*} (a : ℕ → ℝ) (t : Finset ι) (z : ℂ)
    (S : ι → Set ℝ)
    (hdisj : ∀ i ∈ t, ∀ j ∈ t, i ≠ j →
      Disjoint (S i) (S j))
    (hunion : ⋃ i ∈ t, S i = Set.univ) :
    diagPVMSimpleIntegral a t (fun _ => z) S = z • 1 := by
  unfold diagPVMSimpleIntegral
  rw [← Finset.smul_sum,
    ← diagPVM_biUnion_sum_of_disjoint a t S hdisj,
    hunion, diagPVM_univ]

/-- **Pythagoras for the simple integral** over a
pairwise-disjoint family:
`‖(∫ f dP) x‖² = ∑ i ∈ t, ‖c i‖² μₓ(S i)`. This is the
identity that makes `f ↦ ∫ f dP` an isometry from simple
functions (in `L²(μₓ)`) to vectors. -/
theorem diagPVMSimpleIntegral_norm_sq_of_disjoint
    {ι : Type*} (a : ℕ → ℝ) (t : Finset ι) (c : ι → ℂ)
    (S : ι → Set ℝ)
    (hdisj : ∀ i ∈ t, ∀ j ∈ t, i ≠ j →
      Disjoint (S i) (S j)) (x : DiagStoneH) :
    ‖diagPVMSimpleIntegral a t c S x‖ ^ 2
      = ∑ i ∈ t, ‖c i‖ ^ 2 * diagPVMScalar a x (S i) := by
  have hcoord : ∀ n : ℕ,
      ‖diagPVMSimpleIntegral a t c S x n‖ ^ 2
        = ∑ i ∈ t, ‖c i‖ ^ 2
            * ‖diagPVM a (S i) x n‖ ^ 2 := by
    intro n
    by_cases hex : ∃ i ∈ t, a n ∈ S i
    · obtain ⟨i₀, hi₀, hS₀⟩ := hex
      have hother : ∀ i ∈ t, i ≠ i₀ → a n ∉ S i := by
        intro i hi hii hmem
        exact Set.disjoint_left.mp
          (hdisj i hi i₀ hi₀ hii) hmem hS₀
      rw [diagPVMSimpleIntegral_apply_coord,
        Finset.sum_eq_single i₀
          (fun i hi hii => by simp [hother i hi hii])
          (fun h => absurd hi₀ h)]
      rw [Finset.sum_eq_single i₀
        (fun i hi hii => by
          rw [diagPVM_apply_coord]
          simp [hother i hi hii])
        (fun h => absurd hi₀ h)]
      rw [diagPVM_apply_coord]
      simp [hS₀, mul_pow]
    · push Not at hex
      rw [diagPVMSimpleIntegral_apply_coord]
      have hsum0 : (∑ i ∈ t,
          c i * (if a n ∈ S i then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          simp [hex i hi]
      rw [hsum0]
      simp only [zero_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      rw [diagPVM_apply_coord]
      simp [hex i hi]
  unfold diagPVMScalar
  rw [diagStone_norm_sq]
  simp only [hcoord]
  rw [Summable.tsum_finsetSum (fun i _ =>
    (diagStone_summable_norm_sq (diagPVM a (S i) x)).mul_left
      (‖c i‖ ^ 2))]
  apply Finset.sum_congr rfl
  intro i _
  rw [tsum_mul_left, ← diagStone_norm_sq]

/-- Norm bound for the simple integral over a disjoint
family, in terms of the largest coefficient bound. -/
theorem diagPVMSimpleIntegral_norm_apply_le_of_disjoint
    {ι : Type*} (a : ℕ → ℝ) (t : Finset ι) (c : ι → ℂ)
    (S : ι → Set ℝ)
    (hdisj : ∀ i ∈ t, ∀ j ∈ t, i ≠ j →
      Disjoint (S i) (S j))
    {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ i ∈ t, ‖c i‖ ≤ C) (x : DiagStoneH) :
    ‖diagPVMSimpleIntegral a t c S x‖ ≤ C * ‖x‖ := by
  have hsq : ‖diagPVMSimpleIntegral a t c S x‖ ^ 2
      ≤ (C * ‖x‖) ^ 2 := by
    rw [diagPVMSimpleIntegral_norm_sq_of_disjoint a t c S
      hdisj x, mul_pow]
    calc ∑ i ∈ t, ‖c i‖ ^ 2 * diagPVMScalar a x (S i)
        ≤ ∑ i ∈ t, C ^ 2 * diagPVMScalar a x (S i) := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hc i hi) 2)
            (diagPVMScalar_nonneg a x (S i))
      _ = C ^ 2 * diagPVMScalar a x (⋃ i ∈ t, S i) := by
          rw [← Finset.mul_sum,
            diagPVMScalar_biUnion_sum_of_disjoint a x t S
              hdisj]
      _ ≤ C ^ 2 * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (diagPVMScalar_le a x _) (by positivity)
  have habs := abs_le_of_sq_le_sq hsq
    (mul_nonneg hC (norm_nonneg x))
  rwa [abs_of_nonneg (norm_nonneg _)] at habs

theorem diagPVMSimpleIntegral_opNorm_le_of_disjoint
    {ι : Type*} (a : ℕ → ℝ) (t : Finset ι) (c : ι → ℂ)
    (S : ι → Set ℝ)
    (hdisj : ∀ i ∈ t, ∀ j ∈ t, i ≠ j →
      Disjoint (S i) (S j))
    {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ i ∈ t, ‖c i‖ ≤ C) :
    ‖diagPVMSimpleIntegral a t c S‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  exact diagPVMSimpleIntegral_norm_apply_le_of_disjoint
    a t c S hdisj hC hc x

theorem diagPVMSimpleFunction_measurable {ι : Type*}
    (t : Finset ι) (c : ι → ℂ) (S : ι → Set ℝ)
    (hS : ∀ i ∈ t, MeasurableSet (S i)) :
    Measurable (diagPVMSimpleFunction t c S) := by
  unfold diagPVMSimpleFunction
  exact Finset.measurable_sum t fun i hi =>
    measurable_const.indicator (hS i hi)

theorem diagPVMSimpleFunction_norm_le {ι : Type*}
    (t : Finset ι) (c : ι → ℂ) (S : ι → Set ℝ)
    (u : ℝ) :
    ‖diagPVMSimpleFunction t c S u‖
      ≤ ∑ i ∈ t, ‖c i‖ := by
  unfold diagPVMSimpleFunction
  refine (norm_sum_le t _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  by_cases hu : u ∈ S i <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, hu]

/-- **The simple integral is `f(A)`** for the bounded
Borel calculus: `∫ f dP = diagBorel a f` for the simple
function `f`. No disjointness is needed for this
identification. -/
theorem diagPVMSimpleIntegral_eq_diagBorel {ι : Type*}
    (a : ℕ → ℝ) (t : Finset ι) (c : ι → ℂ)
    (S : ι → Set ℝ)
    (hf : Measurable (diagPVMSimpleFunction t c S))
    {C : ℝ}
    (hb : ∀ u : ℝ, ‖diagPVMSimpleFunction t c S u‖ ≤ C) :
    diagPVMSimpleIntegral a t c S
      = diagBorel a (diagPVMSimpleFunction t c S) hf hb := by
  ext x n
  rw [diagPVMSimpleIntegral_apply_coord,
    diagBorel_apply_coord]
  congr 1
  unfold diagPVMSimpleFunction
  apply Finset.sum_congr rfl
  intro i _
  by_cases hn : a n ∈ S i <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, hn]

/-- The simple integral also agrees with the **unbounded**
Borel calculus `f(A)` of the previous brick; since a
simple function is bounded, the domain is everything. -/
theorem diagPVMSimpleIntegral_apply_eq_diagBorelUnbounded
    {ι : Type*} (a : ℕ → ℝ) (t : Finset ι) (c : ι → ℂ)
    (S : ι → Set ℝ)
    (hf : Measurable (diagPVMSimpleFunction t c S))
    {C : ℝ}
    (hb : ∀ u : ℝ, ‖diagPVMSimpleFunction t c S u‖ ≤ C)
    (x : DiagStoneH) :
    diagPVMSimpleIntegral a t c S x
      = diagBorelUnbounded a (diagPVMSimpleFunction t c S) hf
          ⟨x, by
            rw [diagBorelUnbounded_domain_eq_top_of_bounded
              a hf hb]
            exact Submodule.mem_top⟩ := by
  rw [diagPVMSimpleIntegral_eq_diagBorel a t c S hf hb]
  exact (diagBorelUnbounded_apply_eq_diagBorel_of_bounded
    a hf hb x).symm

/-! ## Kills: strong additivity is not norm additivity -/

/-- Kill: operator norm is not additive over a disjoint
union. Two disjoint seat-meeting sets each have
projection norm `1`, and so does their union: `1 ≠ 1 + 1`,
even though `P(S ∪ T) = P(S) + P(T)` exactly. -/
theorem diagPVM_opNorm_union_add_kill (a : ℕ → ℝ)
    {S T : Set ℝ} (h : Disjoint S T)
    (hS : ∃ n : ℕ, a n ∈ S) (hT : ∃ n : ℕ, a n ∈ T) :
    ‖diagPVM a (S ∪ T)‖ = 1
    ∧ ‖diagPVM a S‖ + ‖diagPVM a T‖ = 2
    ∧ ‖diagPVM a S + diagPVM a T‖
        ≠ ‖diagPVM a S‖ + ‖diagPVM a T‖ := by
  have hunion : ‖diagPVM a (S ∪ T)‖ = 1 := by
    apply diagPVM_opNorm_eq_one_of_mem
    obtain ⟨n, hn⟩ := hS
    exact ⟨n, Or.inl hn⟩
  refine ⟨hunion, ?_, ?_⟩
  · rw [diagPVM_opNorm_eq_one_of_mem a hS,
      diagPVM_opNorm_eq_one_of_mem a hT]
    norm_num
  · rw [← diagPVM_union_add_of_disjoint a h, hunion,
      diagPVM_opNorm_eq_one_of_mem a hS,
      diagPVM_opNorm_eq_one_of_mem a hT]
    norm_num

/-- The residual of a countable disjoint union has
operator norm exactly `1` whenever the tail still meets
the seat, however far out the partial sum goes. -/
theorem diagPVM_residual_opNorm_eq_one (a : ℕ → ℝ)
    {S : ℕ → Set ℝ}
    (hdisj : ∀ i j : ℕ, i ≠ j → Disjoint (S i) (S j))
    (N : ℕ)
    (htail : ∃ n : ℕ, a n ∈ ⋃ k, S k
      ∧ a n ∉ ⋃ k ∈ Finset.range N, S k) :
    ‖diagPVM a (⋃ k, S k)
        - ∑ k ∈ Finset.range N, diagPVM a (S k)‖ = 1 := by
  have hsub : (⋃ k ∈ Finset.range N, S k) ⊆ ⋃ k, S k := by
    intro u hu
    simp only [Set.mem_iUnion₂] at hu
    obtain ⟨k, -, huk⟩ := hu
    exact Set.mem_iUnion.mpr ⟨k, huk⟩
  have hres : diagPVM a (⋃ k, S k)
        - ∑ k ∈ Finset.range N, diagPVM a (S k)
      = diagPVM a ((⋃ k, S k) \ ⋃ k ∈ Finset.range N, S k) := by
    rw [← diagPVM_biUnion_sum_of_disjoint a (Finset.range N) S
      (fun i _ j _ hij => hdisj i j hij),
      diagPVM_sub_of_subset a hsub]
  rw [hres]
  apply diagPVM_opNorm_eq_one_of_mem
  obtain ⟨n, hn1, hn2⟩ := htail
  exact ⟨n, hn1, hn2⟩

/-- Kill, concrete: for `a n = n` and the singleton
partition `S k = {k}`, every projection has operator norm
`1`, so the series is **not summable in operator norm**
and its partial sums do **not** converge in operator
norm to `P(⋃ k, S k)` — while
`diagPVM_hasSum_of_pairwise_disjoint` gives convergence
for every fixed vector `x`. Countable additivity of `P`
is strong, not norm. -/
theorem diagPVM_singleton_partition_norm_kill :
    (∀ k : ℕ, ‖diagPVM (fun n : ℕ => (n : ℝ))
        ({(k : ℝ)} : Set ℝ)‖ = 1)
    ∧ ¬ Summable (fun k : ℕ =>
        diagPVM (fun n : ℕ => (n : ℝ)) ({(k : ℝ)} : Set ℝ))
    ∧ ¬ Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
          diagPVM (fun n : ℕ => (n : ℝ)) ({(k : ℝ)} : Set ℝ))
        atTop
        (𝓝 (diagPVM (fun n : ℕ => (n : ℝ))
          (⋃ k : ℕ, ({(k : ℝ)} : Set ℝ)))) := by
  have hdisj : ∀ i j : ℕ, i ≠ j →
      Disjoint ({(i : ℝ)} : Set ℝ) ({(j : ℝ)} : Set ℝ) := by
    intro i j hij
    rw [Set.disjoint_singleton]
    intro h
    exact hij (by exact_mod_cast h)
  have hnorm : ∀ k : ℕ,
      ‖diagPVM (fun n : ℕ => (n : ℝ))
          ({(k : ℝ)} : Set ℝ)‖ = 1 :=
    fun k => diagPVM_opNorm_eq_one_of_mem _ ⟨k, rfl⟩
  refine ⟨hnorm, ?_, ?_⟩
  · intro hsum
    have h0 := hsum.tendsto_atTop_zero
    have hnorm0 : Tendsto (fun k : ℕ =>
        ‖diagPVM (fun n : ℕ => (n : ℝ))
          ({(k : ℝ)} : Set ℝ)‖) atTop (𝓝 0) := by
      have h := (continuous_norm.tendsto 0).comp h0
      simpa only [Function.comp_def, norm_zero] using h
    simp only [hnorm] at hnorm0
    have h01 : (0 : ℝ) = 1 :=
      tendsto_nhds_unique hnorm0 tendsto_const_nhds
    norm_num at h01
  · intro htend
    have hres : ∀ N : ℕ,
        ‖diagPVM (fun n : ℕ => (n : ℝ))
            (⋃ k : ℕ, ({(k : ℝ)} : Set ℝ))
          - ∑ k ∈ Finset.range N,
              diagPVM (fun n : ℕ => (n : ℝ))
                ({(k : ℝ)} : Set ℝ)‖ = 1 := by
      intro N
      apply diagPVM_residual_opNorm_eq_one _ hdisj N
      refine ⟨N, Set.mem_iUnion.mpr ⟨N, rfl⟩, ?_⟩
      simp only [Set.mem_iUnion₂, Set.mem_singleton_iff]
      rintro ⟨k, hk, hkk⟩
      rw [Finset.mem_range] at hk
      have : N = k := by exact_mod_cast hkk
      omega
    have hdiff : Tendsto (fun N : ℕ =>
        diagPVM (fun n : ℕ => (n : ℝ))
            (⋃ k : ℕ, ({(k : ℝ)} : Set ℝ))
          - ∑ k ∈ Finset.range N,
              diagPVM (fun n : ℕ => (n : ℝ))
                ({(k : ℝ)} : Set ℝ))
        atTop (𝓝 0) := by
      have h := (tendsto_const_nhds
        (x := diagPVM (fun n : ℕ => (n : ℝ))
          (⋃ k : ℕ, ({(k : ℝ)} : Set ℝ)))).sub htend
      simpa only [Pi.sub_apply, sub_self] using h
    have hnorm0 : Tendsto (fun N : ℕ =>
        ‖diagPVM (fun n : ℕ => (n : ℝ))
            (⋃ k : ℕ, ({(k : ℝ)} : Set ℝ))
          - ∑ k ∈ Finset.range N,
              diagPVM (fun n : ℕ => (n : ℝ))
                ({(k : ℝ)} : Set ℝ)‖)
        atTop (𝓝 0) := by
      have h := (continuous_norm.tendsto 0).comp hdiff
      simpa only [Function.comp_def, norm_zero] using h
    simp only [hres] at hnorm0
    have h01 : (0 : ℝ) = 1 :=
      tendsto_nhds_unique hnorm0 tendsto_const_nhds
    norm_num at h01

/-- Kill: `μₓ(S) = 0` does not imply `P(S) = 0`. The
scalar measure sees only the component of `x` over `S`;
here `x = e₁`, `S = {0}`, `a n = n`. -/
theorem diagPVMScalar_eq_zero_not_imp_proj_eq_zero :
    diagPVMScalar (fun n : ℕ => (n : ℝ))
        (diagStoneBasis 1) ({(0 : ℝ)} : Set ℝ) = 0
    ∧ diagPVM (fun n : ℕ => (n : ℝ))
        ({(0 : ℝ)} : Set ℝ) ≠ 0 := by
  constructor
  · unfold diagPVMScalar
    rw [diagPVM_basis_of_notMem]
    · simp
    · simp
  · rw [ne_eq, diagPVM_eq_zero_iff]
    push Not
    exact ⟨0, by simp⟩

/-! ## The pin -/

/-- The projection-valued measure seat pin, assembled:
`P` is a projection-valued measure at the diagonal seat —
`P(∅) = 0`, `P(univ) = 1`, `P(S ∩ T) = P(S) P(T)`,
self-adjoint projections, **countable additivity in the
strong topology** over pairwise-disjoint unions, with
countably additive scalar and inner-product measures, the
simple-function integral identified with `f(A)` in both
the bounded and unbounded Borel calculi — and the norm
kill: for the singleton partition at `a n = n` the same
series is not summable in operator norm.
NO CLAIM, dials 1/4: diagonal seat only, no general
spectral theorem or general projection-valued measure
claimed. -/
theorem diagPVM_seat_pin (a : ℕ → ℝ) :
    (diagPVM a ∅ = 0 ∧ diagPVM a Set.univ = 1
      ∧ (∀ S T : Set ℝ,
          diagPVM a (S ∩ T) = diagPVM a S * diagPVM a T)
      ∧ ∀ S : Set ℝ, IsSelfAdjoint (diagPVM a S)
          ∧ diagPVM a S * diagPVM a S = diagPVM a S)
    ∧ (∀ {S : ℕ → Set ℝ}
          (_hdisj : ∀ i j : ℕ, i ≠ j → Disjoint (S i) (S j))
          (x : DiagStoneH),
        HasSum (fun k => diagPVM a (S k) x)
          (diagPVM a (⋃ k, S k) x)
        ∧ HasSum (fun k => diagPVMScalar a x (S k))
            (diagPVMScalar a x (⋃ k, S k))
        ∧ ∀ y : DiagStoneH,
            HasSum (fun k => diagPVMInner a x y (S k))
              (diagPVMInner a x y (⋃ k, S k)))
    ∧ (∀ {ι : Type*} (t : Finset ι) (c : ι → ℂ)
          (S : ι → Set ℝ)
          (hf : Measurable (diagPVMSimpleFunction t c S))
          (C : ℝ)
          (hb : ∀ u : ℝ,
            ‖diagPVMSimpleFunction t c S u‖ ≤ C),
        diagPVMSimpleIntegral a t c S
          = diagBorel a (diagPVMSimpleFunction t c S) hf hb)
    ∧ ¬ Summable (fun k : ℕ =>
        diagPVM (fun n : ℕ => (n : ℝ)) ({(k : ℝ)} : Set ℝ)) :=
  ⟨⟨diagPVM_empty a, diagPVM_univ a,
      fun S T => diagPVM_inter_mul a S T,
      fun S => ⟨diagPVM_isSelfAdjoint a S,
        diagPVM_mul_self a S⟩⟩,
    fun hdisj x => ⟨
      diagPVM_hasSum_of_pairwise_disjoint a hdisj x,
      diagPVMScalar_hasSum_of_pairwise_disjoint a x hdisj,
      fun y => diagPVMInner_hasSum_of_pairwise_disjoint
        a x y hdisj⟩,
    fun t c S hf _C hb =>
      diagPVMSimpleIntegral_eq_diagBorel a t c S hf hb,
    diagPVM_singleton_partition_norm_kill.2.1⟩

end ThetLogos
