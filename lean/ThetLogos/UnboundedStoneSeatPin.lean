import ThetLogos.StoneSeatPin
import ThetLogos.SpectralStoneFiniteSeatPin
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Unbounded Stone direction at the diagonal spectral seat

NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

## Where this sits (checked first, not duplicated)

* `StoneSeatPin.lean` (ledger 366) proves essential
  self-adjointness and the Stone identification in
  generator/series form for the finite-support field and
  momentum cores, via analytic vectors and deficiency
  indices. Its named frontier: the *literal* unbounded
  functional calculus / spectral-theorem form of
  `exp (i • closure φ(f))`, because Mathlib at this pin has
  no Stone theorem, no exponential for unbounded operators,
  no spectral measure / Borel functional calculus for
  unbounded self-adjoint operators, and no bounded-transform
  or Cayley-transform theory for `LinearPMap`s.
* `L2StoneWeylSeatPin.lean` extends that identification to
  `ℓ²` smearing by the same analytic-vector route.
* `SpectralStoneFiniteSeatPin.lean` proves the forward
  Stone direction for a **bounded** self-adjoint `A`:
  `spectralStoneU A t = exp (i t A)`, also in the cfc forms
  `cfc Complex.exp ((i t) • A)` and
  `cfc (fun z => Complex.exp ((i t) * z)) A`, with the
  finite-dimensional eigenbasis diagonal form. Its named
  frontier is exactly the unbounded seat.

This brick builds the unbounded spectral seat that Mathlib
*does* allow, in the one model where the spectral theorem
is explicit: a diagonal (multiplication) operator
`A eₙ = aₙ eₙ` on `ℓ²(ℕ; ℂ)` for an arbitrary real
sequence `a : ℕ → ℝ`, possibly unbounded. Everything is
proved from the multiplier calculus on `ℓ²`, not quoted:

* the spectral projections `P(S)`, `S ⊆ ℝ`, as multipliers
  by `1_{aₙ ∈ S}`: `P(∅) = 0`, `P(univ) = 1`,
  `P(S ∩ T) = P(S) P(T)`, self-adjoint, idempotent,
  orthogonal on disjoint sets, commuting with everything
  below — the projection-valued-measure shadow, in
  coordinate form;
* the resolvent shadow `R(z) = (A - z)⁻¹` for `z ∉ ℝ` as
  the multiplier `(aₙ - z)⁻¹`, with
  `‖R(z)‖ ≤ |Im z|⁻¹`, the resolvent identity, and
  `R(z)† = R(conj z)`;
* the Cayley transform `C = (A - i)(A + i)⁻¹` as the
  multiplier `(aₙ - i)/(aₙ + i)`: unitary, `1` not an
  eigenvalue, `C = 1 - 2i R(-i)`, finite-support vectors in
  the range of `C - 1`;
* the bounded transform `B = A (1 + A²)⁻¹ᐟ²` as the
  multiplier `aₙ / √(1 + aₙ²)`: self-adjoint, `‖B‖ ≤ 1`,
  kernel exactly `ker A`, `B² + diag (1/(1+aₙ²)) = 1`, and
  `B x = diag (1/√(1+aₙ²)) (A x)` on the domain;
* the unbounded operator `A` itself as a `LinearPMap` with
  maximal domain `{x | (aₙ xₙ) ∈ ℓ²}`: densely defined,
  symmetric, **self-adjoint** (`A† = A`, the adjoint domain
  read off coordinatewise against `eₙ`), closed, with the
  finite-support vectors a core
  (`(A.domRestrict finiteSupport).closure = A`, and the
  restriction is essentially self-adjoint:
  closure = adjoint);
* the Stone group `U(t) = exp (i t A)` in spectral form,
  the multiplier `exp (i t aₙ)`: unitary group law,
  `U(t)† = U(-t)`, strong continuity, spectral expansion
  `U(t) x = ∑'ₙ exp (i t aₙ) • (xₙ • eₙ)`, preservation of
  and commutation with the domain, and the generator
  identification exactly: `t ↦ U(t) x` is differentiable
  at `0` **iff** `x ∈ D(A)`, with derivative `i • A x`
  (and `(d/dt) U(t) x = U(t) (i • A x)` on `D(A)`);
* the bounded/cfc shadow converging to it: the spectral
  truncations `A_N = diag (clamp aₙ to [-N, N])` are
  bounded self-adjoint, `spectralStoneU A_N t` is the
  multiplier `exp (i t clamp aₙ)` — i.e. the
  `cfc (fun z => exp (i t z)) A_N` of the bounded brick —
  and `spectralStoneU A_N t x → U(t) x` strongly as
  `N → ∞`, for every `x` and `t`.

Kills at full volume, for unbounded `a`
(`∀ C, ∃ n, C < |a n|`): `A` has **no bounded
everywhere-defined extension**; `U` has **no bounded
generator** (no bounded self-adjoint `B` with
`U(t) = spectralStoneU B t` for all `t`, since that would
make every orbit differentiable, hence every `x ∈ D(A)`,
hence `A = B` on `D(A)`); `t ↦ U(t)` is **not continuous
in operator norm** at `0` (phases `exp (i t aₙ) = -1` at
arbitrarily small `t > 0`), so strong continuity is the
correct topology, not a defect of the proof; and the
finite-support core restriction is **not closed and not
self-adjoint** as stated — essential self-adjointness,
not self-adjointness on the core, is the correct
statement, matching the field/momentum kills of ledger
366. The sequence `a` is recovered from the group:
`U_a = U_b` for all `t` forces `a = b`.

FENCE ON ITS FACE: the diagonal spectral seat only —
`ℓ²(ℕ; ℂ)` with a real eigenvalue sequence. This is the
spectral-theorem *model* of an unbounded self-adjoint
operator, proved where Mathlib allows it; it is not a
general unbounded Stone theorem. FRONTIER, named not
claimed: Mathlib at this pin has no Stone theorem
(strongly continuous unitary group ⇒ unbounded
self-adjoint generator in general), no spectral measure /
Borel functional calculus for a general unbounded
self-adjoint `LinearPMap`, no `exp` of an unbounded
operator as a literal term, and no bounded-transform /
Cayley theory for general `LinearPMap`s — so the
identification of the ledger-366/367 field and momentum
unitaries with a spectral integral `∫ exp (i t λ) dP(λ)`
remains frontier as a *form*. No continuum spacetime
field, no OS bundle inhabited, no represented-theory mass
gap, NOT continuum QFT/Yang--Mills/Clay. Euclidean
covariance (E1) stands.
-/

open Filter Topology
open scoped LinearPMap ENNReal

namespace ThetLogos

/-! ## The diagonal seat and its multiplier calculus -/

/-- The diagonal spectral seat: complex `ℓ²` over `ℕ`. -/
noncomputable abbrev DiagStoneH := lp (fun _ : ℕ => ℂ) 2

/-- The standard basis vector `eₙ` at the diagonal seat. -/
noncomputable def diagStoneBasis (n : ℕ) : DiagStoneH :=
  lp.single 2 n 1

theorem diagStoneBasis_apply (n k : ℕ) :
    diagStoneBasis n k = if k = n then 1 else 0 := by
  simp [diagStoneBasis, lp.single_apply, Pi.single_apply]

theorem diagStone_norm_basis (n : ℕ) :
    ‖diagStoneBasis n‖ = 1 := by
  simp [diagStoneBasis, lp.norm_single]

/-- Squared norm at the diagonal seat, coordinate form. -/
theorem diagStone_norm_sq (x : DiagStoneH) :
    ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞))
    (by simp) x
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  simp only [h2, Real.rpow_two] at h
  exact h

theorem diagStone_summable_norm_sq (x : DiagStoneH) :
    Summable fun n : ℕ => ‖x n‖ ^ 2 := by
  have h := (lp.memℓp x).summable
    (show 0 < (2 : ℝ≥0∞).toReal by simp)
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [h2] at h
  refine h.congr fun n => ?_
  rw [Real.rpow_two]

/-- Coordinatewise domination bounds the `ℓ²` norm. -/
theorem diagStone_norm_le_of_coord_le {y z : DiagStoneH}
    (h : ∀ n : ℕ, ‖y n‖ ≤ ‖z n‖) : ‖y‖ ≤ ‖z‖ := by
  have hsq : ‖y‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [diagStone_norm_sq, diagStone_norm_sq]
    refine Summable.tsum_le_tsum (fun n => ?_)
      (diagStone_summable_norm_sq y)
      (diagStone_summable_norm_sq z)
    exact pow_le_pow_left₀ (norm_nonneg _) (h n) 2
  have := abs_le_of_sq_le_sq hsq (norm_nonneg z)
  rwa [abs_of_nonneg (norm_nonneg y)] at this

theorem diagStone_coord_le_norm (x : DiagStoneH) (n : ℕ) :
    ‖x n‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm (by norm_num) x n

/-- The `n`-th coordinate as a continuous linear functional. -/
noncomputable def diagStoneCoord (n : ℕ) :
    DiagStoneH →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x => x n
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
    1 (fun x => by
      change ‖x n‖ ≤ 1 * ‖x‖
      simpa using diagStone_coord_le_norm x n)

@[simp]
theorem diagStoneCoord_apply (n : ℕ) (x : DiagStoneH) :
    diagStoneCoord n x = x n := rfl

/-- A bounded multiplier preserves `ℓ²`. -/
theorem diagStone_memℓp_mul {m : ℕ → ℂ} {C : ℝ}
    (hm : ∀ n, ‖m n‖ ≤ C) (x : DiagStoneH) :
    Memℓp (fun n => m n * x n) 2 := by
  apply memℓp_gen
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [h2]
  have hC : 0 ≤ C :=
    le_trans (norm_nonneg (m 0)) (hm 0)
  refine Summable.of_nonneg_of_le
    (fun n => by rw [Real.rpow_two]; positivity)
    (fun n => ?_)
    ((diagStone_summable_norm_sq x).mul_left (C ^ 2))
  rw [Real.rpow_two, norm_mul]
  calc (‖m n‖ * ‖x n‖) ^ 2
      = ‖m n‖ ^ 2 * ‖x n‖ ^ 2 := by ring
    _ ≤ C ^ 2 * ‖x n‖ ^ 2 := by
        gcongr
        exact hm n

/-- The diagonal multiplier operator of a bounded sequence
`m : ℕ → ℂ`: `(diagMul m x) n = m n * x n`. The bound `C`
is data of the proof, not of the operator: two bounds give
the same operator (`diagMul_ext`). -/
noncomputable def diagMul (m : ℕ → ℂ) {C : ℝ}
    (hm : ∀ n, ‖m n‖ ≤ C) : DiagStoneH →L[ℂ] DiagStoneH :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ⟨fun n => m n * x n, diagStone_memℓp_mul hm x⟩
      map_add' := fun x y => by
        ext n
        change m n * (x n + y n) = m n * x n + m n * y n
        rw [mul_add]
      map_smul' := fun c x => by
        ext n
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring }
    (max C 0) (fun x => by
      have hC : 0 ≤ max C 0 := le_max_right C 0
      calc ‖(⟨fun n => m n * x n,
              diagStone_memℓp_mul hm x⟩ : DiagStoneH)‖
          ≤ ‖(max C 0 : ℝ) • x‖ := by
            apply diagStone_norm_le_of_coord_le
            intro n
            have hcoord :
                ((max C 0 : ℝ) • x) n
                  = ((max C 0 : ℝ) : ℂ) * x n := by
              simp [Complex.real_smul]
            rw [hcoord, norm_mul, norm_mul]
            have hnorm : ‖((max C 0 : ℝ) : ℂ)‖ = max C 0 := by
              rw [Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg hC]
            rw [hnorm]
            exact mul_le_mul_of_nonneg_right
              (le_trans (hm n) (le_max_left C 0))
              (norm_nonneg _)
        _ = max C 0 * ‖x‖ := by
            rw [norm_smul, Real.norm_eq_abs,
              abs_of_nonneg hC])

@[simp]
theorem diagMul_apply_coord (m : ℕ → ℂ) {C : ℝ}
    (hm : ∀ n, ‖m n‖ ≤ C) (x : DiagStoneH) (n : ℕ) :
    diagMul m hm x n = m n * x n := rfl

/-- Multipliers are determined by their symbol, bound
irrelevant. -/
theorem diagMul_ext {m k : ℕ → ℂ} {C D : ℝ}
    {hm : ∀ n, ‖m n‖ ≤ C} {hk : ∀ n, ‖k n‖ ≤ D}
    (h : ∀ n, m n = k n) : diagMul m hm = diagMul k hk := by
  ext x n
  simp [h n]

theorem diagMul_norm_le (m : ℕ → ℂ) {C : ℝ}
    (hm : ∀ n, ‖m n‖ ≤ C) (x : DiagStoneH) :
    ‖diagMul m hm x‖ ≤ max C 0 * ‖x‖ := by
  have hC : 0 ≤ max C 0 := le_max_right C 0
  calc ‖diagMul m hm x‖ ≤ ‖(max C 0 : ℝ) • x‖ := by
        apply diagStone_norm_le_of_coord_le
        intro n
        rw [diagMul_apply_coord]
        have hcoord : ((max C 0 : ℝ) • x) n
            = ((max C 0 : ℝ) : ℂ) * x n := by
          simp [Complex.real_smul]
        rw [hcoord, norm_mul, norm_mul,
          Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hC]
        exact mul_le_mul_of_nonneg_right
          (le_trans (hm n) (le_max_left C 0))
          (norm_nonneg _)
    _ = max C 0 * ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]

/-- Composition of multipliers multiplies symbols. -/
theorem diagMul_mul {m k : ℕ → ℂ} {C D : ℝ}
    (hm : ∀ n, ‖m n‖ ≤ C) (hk : ∀ n, ‖k n‖ ≤ D) :
    diagMul m hm * diagMul k hk
      = diagMul (fun n => m n * k n)
          (C := max C 0 * max D 0) (fun n => by
            rw [norm_mul]
            exact mul_le_mul
              (le_trans (hm n) (le_max_left C 0))
              (le_trans (hk n) (le_max_left D 0))
              (norm_nonneg _)
              (le_max_right C 0)) := by
  ext x n
  simp [mul_assoc]

theorem diagMul_comm {m k : ℕ → ℂ} {C D : ℝ}
    (hm : ∀ n, ‖m n‖ ≤ C) (hk : ∀ n, ‖k n‖ ≤ D) :
    diagMul m hm * diagMul k hk
      = diagMul k hk * diagMul m hm := by
  rw [diagMul_mul, diagMul_mul]
  exact diagMul_ext fun n => mul_comm (m n) (k n)

theorem diagMul_one :
    diagMul (fun _ => (1 : ℂ)) (C := 1)
        (fun _ => by simp) = 1 := by
  ext x n
  simp

theorem diagMul_zero :
    diagMul (fun _ => (0 : ℂ)) (C := 0)
        (fun _ => by simp) = 0 := by
  ext x n
  simp

/-- The adjoint of a multiplier conjugates the symbol. -/
theorem diagMul_adjoint {m : ℕ → ℂ} {C : ℝ}
    (hm : ∀ n, ‖m n‖ ≤ C) :
    ContinuousLinearMap.adjoint (diagMul m hm)
      = diagMul (fun n => (starRingEnd ℂ) (m n))
          (fun n => by
            rw [Complex.norm_conj]; exact hm n) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right,
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  simp only [diagMul_apply_coord, RCLike.inner_apply,
    map_mul]
  ring

theorem diagMul_star {m : ℕ → ℂ} {C : ℝ}
    (hm : ∀ n, ‖m n‖ ≤ C) :
    star (diagMul m hm)
      = diagMul (fun n => (starRingEnd ℂ) (m n))
          (fun n => by
            rw [Complex.norm_conj]; exact hm n) := by
  rw [ContinuousLinearMap.star_eq_adjoint, diagMul_adjoint]

/-- A real-symbol multiplier is self-adjoint. -/
theorem diagMul_isSelfAdjoint {m : ℕ → ℂ} {C : ℝ}
    (hm : ∀ n, ‖m n‖ ≤ C)
    (hreal : ∀ n, (starRingEnd ℂ) (m n) = m n) :
    IsSelfAdjoint (diagMul m hm) := by
  rw [IsSelfAdjoint, diagMul_star]
  exact diagMul_ext hreal

/-- A unit-modulus multiplier is unitary. -/
theorem diagMul_mem_unitary {m : ℕ → ℂ} {C : ℝ}
    (hm : ∀ n, ‖m n‖ ≤ C) (hunit : ∀ n, ‖m n‖ = 1) :
    diagMul m hm ∈ unitary (DiagStoneH →L[ℂ] DiagStoneH) := by
  rw [Unitary.mem_iff, diagMul_star, diagMul_mul,
    diagMul_mul]
  constructor
  · refine (diagMul_ext fun n => ?_).trans diagMul_one
    rw [Complex.conj_mul']
    simp [hunit n]
  · refine (diagMul_ext fun n => ?_).trans diagMul_one
    rw [Complex.mul_conj']
    simp [hunit n]

theorem diagMul_norm_map_of_unit {m : ℕ → ℂ} {C : ℝ}
    (hm : ∀ n, ‖m n‖ ≤ C) (hunit : ∀ n, ‖m n‖ = 1)
    (x : DiagStoneH) : ‖diagMul m hm x‖ = ‖x‖ :=
  (diagMul m hm).norm_map_of_mem_unitary
    (diagMul_mem_unitary hm hunit) x


/-- Sum of multipliers adds symbols. -/
theorem diagMul_add {m k : ℕ → ℂ} {C D : ℝ}
    (hm : ∀ n, ‖m n‖ ≤ C) (hk : ∀ n, ‖k n‖ ≤ D) :
    diagMul m hm + diagMul k hk
      = diagMul (fun n => m n + k n)
          (C := max C 0 + max D 0) (fun n => by
            calc ‖m n + k n‖ ≤ ‖m n‖ + ‖k n‖ :=
                  norm_add_le _ _
              _ ≤ max C 0 + max D 0 :=
                  add_le_add
                    (le_trans (hm n) (le_max_left C 0))
                    (le_trans (hk n) (le_max_left D 0))) := by
  ext x n
  simp [add_mul]

/-- Difference of multipliers subtracts symbols. -/
theorem diagMul_sub {m k : ℕ → ℂ} {C D : ℝ}
    (hm : ∀ n, ‖m n‖ ≤ C) (hk : ∀ n, ‖k n‖ ≤ D) :
    diagMul m hm - diagMul k hk
      = diagMul (fun n => m n - k n)
          (C := max C 0 + max D 0) (fun n => by
            calc ‖m n - k n‖ ≤ ‖m n‖ + ‖k n‖ :=
                  norm_sub_le _ _
              _ ≤ max C 0 + max D 0 :=
                  add_le_add
                    (le_trans (hm n) (le_max_left C 0))
                    (le_trans (hk n) (le_max_left D 0))) := by
  ext x n
  simp [sub_mul]

/-- Scalar multiple of a multiplier scales the symbol. -/
theorem diagMul_smul (c : ℂ) {m : ℕ → ℂ} {C : ℝ}
    (hm : ∀ n, ‖m n‖ ≤ C) :
    c • diagMul m hm
      = diagMul (fun n => c * m n)
          (C := ‖c‖ * max C 0) (fun n => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left
              (le_trans (hm n) (le_max_left C 0))
              (norm_nonneg c)) := by
  ext x n
  simp [mul_assoc]

/-! ## Finite-support vectors, truncations, approximation -/

/-- The finite-support submodule of `ℓ²(ℕ; ℂ)`: the core
seat for every diagonal operator below. -/
def diagStoneFiniteSupport : Submodule ℂ DiagStoneH where
  carrier := {x | ∃ s : Finset ℕ, ∀ n ∉ s, x n = 0}
  zero_mem' := ⟨∅, fun n _ => rfl⟩
  add_mem' := by
    rintro x y ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s ∪ t, fun n hn => ?_⟩
    rw [Finset.mem_union] at hn
    simp only [not_or] at hn
    change x n + y n = 0
    rw [hs n hn.1, ht n hn.2, add_zero]
  smul_mem' := by
    rintro c x ⟨s, hs⟩
    refine ⟨s, fun n hn => ?_⟩
    change c * x n = 0
    rw [hs n hn, mul_zero]

theorem diagStoneBasis_mem_finiteSupport (n : ℕ) :
    diagStoneBasis n ∈ diagStoneFiniteSupport :=
  ⟨{n}, fun k hk => by
    rw [diagStoneBasis_apply]
    simp [Finset.mem_singleton] at hk
    exact ite_eq_right hk⟩

/-- Coordinate truncation to the first `N` modes. -/
noncomputable def diagStoneTruncVec (x : DiagStoneH)
    (N : ℕ) : DiagStoneH :=
  ∑ i ∈ Finset.range N, lp.single 2 i (x i)

theorem diagStoneTruncVec_apply (x : DiagStoneH) (N n : ℕ) :
    diagStoneTruncVec x N n = if n < N then x n else 0 := by
  by_cases hn : n < N
  · rw [ite_eq_left hn]
    unfold diagStoneTruncVec
    rw [lp.coeFn_sum]
    simp only [Finset.sum_apply, lp.single_apply,
      Pi.single_apply]
    rw [Finset.sum_eq_single n]
    · simp
    · intro i _ hi
      simp [show n ≠ i from fun h => hi h.symm]
    · intro h
      exact absurd (Finset.mem_range.mpr hn) h
  · rw [ite_eq_right hn]
    unfold diagStoneTruncVec
    rw [lp.coeFn_sum]
    simp only [Finset.sum_apply, lp.single_apply,
      Pi.single_apply]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    simp [show n ≠ i by omega]

theorem diagStoneTruncVec_mem_finiteSupport
    (x : DiagStoneH) (N : ℕ) :
    diagStoneTruncVec x N ∈ diagStoneFiniteSupport :=
  ⟨Finset.range N, fun n hn => by
    rw [diagStoneTruncVec_apply]
    exact ite_eq_right (by simpa using hn)⟩

/-- Truncations converge: finite-support vectors are dense
in `ℓ²(ℕ; ℂ)` (Mathlib's `lp.hasSum_single`). -/
theorem diagStone_tendsto_truncVec (x : DiagStoneH) :
    Tendsto (diagStoneTruncVec x) atTop (𝓝 x) :=
  (lp.hasSum_single (p := (2 : ℝ≥0∞)) (by norm_num)
    x).tendsto_sum_nat

theorem diagStone_dense_finiteSupport :
    Dense (diagStoneFiniteSupport : Set DiagStoneH) := by
  intro x
  refine mem_closure_of_tendsto
    (diagStone_tendsto_truncVec x) ?_
  exact Eventually.of_forall fun N =>
    diagStoneTruncVec_mem_finiteSupport x N

/-- A vector supported in a finite set has norm at most the
sum of its coordinate norms there. -/
theorem diagStone_norm_le_sum_coord {s : Finset ℕ}
    {z : DiagStoneH} (hz : ∀ n ∉ s, z n = 0) :
    ‖z‖ ≤ ∑ n ∈ s, ‖z n‖ := by
  have hdecomp : z = (∑ n ∈ s, lp.single (E := fun _ : ℕ => ℂ) 2 n (z n) :
      DiagStoneH) := by
    ext k
    by_cases hk : k ∈ s
    · rw [lp.coeFn_sum]
      simp only [Finset.sum_apply, lp.single_apply,
        Pi.single_apply]
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hi
        simp [show k ≠ i from fun h => hi h.symm]
      · intro h
        exact absurd hk h
    · rw [hz k hk, lp.coeFn_sum]
      simp only [Finset.sum_apply, lp.single_apply,
        Pi.single_apply]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      simp [show k ≠ i by
        rintro rfl; exact hk hi]
  calc ‖z‖ = ‖(∑ n ∈ s, lp.single (E := fun _ : ℕ => ℂ) 2 n (z n) :
          DiagStoneH)‖ :=
        congrArg (fun w : DiagStoneH => ‖w‖) hdecomp
    _ ≤ ∑ n ∈ s, ‖lp.single (E := fun _ : ℕ => ℂ) 2 n (z n)‖ :=
        norm_sum_le s (fun n =>
          (lp.single (E := fun _ : ℕ => ℂ) 2 n (z n) : DiagStoneH))
    _ = ∑ n ∈ s, ‖z n‖ := by
        apply Finset.sum_congr rfl
        intro n _
        rw [lp.norm_single (by norm_num)]

/-- Convergence on finite-support vectors, for uniformly
contractive operator families, extends to all vectors:
the `3ε` argument that carries strong continuity and the
strong truncation limit below. -/
theorem diagStone_tendsto_of_finite_approx {α : Type*}
    {l : Filter α} [NeBot l]
    {F : α → DiagStoneH →L[ℂ] DiagStoneH}
    {G : DiagStoneH →L[ℂ] DiagStoneH}
    (hF : ∀ i y, ‖F i y‖ ≤ ‖y‖)
    (hG : ∀ y, ‖G y‖ ≤ ‖y‖)
    (hfin : ∀ y ∈ diagStoneFiniteSupport,
      Tendsto (fun i => F i y) l (𝓝 (G y)))
    (x : DiagStoneH) :
    Tendsto (fun i => F i x) l (𝓝 (G x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
    (diagStone_tendsto_truncVec x)) (ε / 3)
    (by positivity)
  set y := diagStoneTruncVec x N with hy
  have hyx : dist y x < ε / 3 := hN N le_rfl
  have hfin' := (Metric.tendsto_nhds.mp
    (hfin y (diagStoneTruncVec_mem_finiteSupport x N)))
    (ε / 3) (by positivity)
  filter_upwards [hfin'] with i hi
  have hyx1 : ‖x - y‖ < ε / 3 := by
    rw [← dist_eq_norm, dist_comm]
    exact hyx
  have hyx2 : ‖y - x‖ < ε / 3 := by
    rw [← dist_eq_norm]
    exact hyx
  have h1 : dist (F i x) (F i y) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub]
    exact (hF i (x - y)).trans_lt hyx1
  have h3 : dist (G y) (G x) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub]
    exact (hG (y - x)).trans_lt hyx2
  have htri1 := dist_triangle (F i x) (F i y) (G x)
  have htri2 := dist_triangle (F i y) (G y) (G x)
  linarith

/-- Convergence of finitely supported vectors, coordinate
by coordinate. -/
theorem diagStone_tendsto_of_finite_support_coord
    {α : Type*} {l : Filter α} {s : Finset ℕ}
    {F : α → DiagStoneH} {y : DiagStoneH}
    (hF : ∀ i n, n ∉ s → F i n = 0)
    (hy : ∀ n ∉ s, y n = 0)
    (hcoord : ∀ n ∈ s,
      Tendsto (fun i => F i n) l (𝓝 (y n))) :
    Tendsto F l (𝓝 y) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero
    (g := fun i => ∑ n ∈ s, ‖F i n - y n‖)
    (fun i => dist_nonneg) (fun i => ?_) ?_
  · rw [dist_eq_norm]
    refine (diagStone_norm_le_sum_coord (s := s)
      (z := F i - y) fun n hn => ?_).trans_eq ?_
    · change F i n - y n = 0
      rw [hF i n hn, hy n hn, sub_zero]
    · apply Finset.sum_congr rfl
      intro n _
      change ‖F i n - y n‖ = ‖F i n - y n‖
      rfl
  · have hsum : Tendsto
        (fun i => ∑ n ∈ s, ‖F i n - y n‖) l
        (𝓝 (∑ n ∈ s, (0 : ℝ))) := by
      apply tendsto_finsetSum
      intro n hn
      have h := (hcoord n hn).sub_const (y n)
      rw [sub_self] at h
      simpa only [Function.comp_def, norm_zero] using
        (continuous_norm.tendsto (0 : ℂ)).comp h
    simpa using hsum

/-! ## Spectral projections: the projection-valued shadow -/

attribute [local instance] Classical.propDecidable

/-- The spectral projection `P(S)` of the diagonal
operator with eigenvalue sequence `a`: the multiplier by
the indicator of `{n | a n ∈ S}`. -/
noncomputable def diagStoneProj (a : ℕ → ℝ) (S : Set ℝ) :
    DiagStoneH →L[ℂ] DiagStoneH :=
  diagMul (fun n => if a n ∈ S then 1 else 0)
    (C := 1) (fun n => by split_ifs <;> simp)

@[simp]
theorem diagStoneProj_apply_coord (a : ℕ → ℝ) (S : Set ℝ)
    (x : DiagStoneH) (n : ℕ) :
    diagStoneProj a S x n
      = (if a n ∈ S then 1 else 0) * x n := rfl

theorem diagStoneProj_empty (a : ℕ → ℝ) :
    diagStoneProj a ∅ = 0 := by
  show diagMul _ _ = 0
  exact (diagMul_ext fun n => by simp).trans diagMul_zero

theorem diagStoneProj_univ (a : ℕ → ℝ) :
    diagStoneProj a Set.univ = 1 := by
  show diagMul _ _ = 1
  exact (diagMul_ext fun n => by simp).trans diagMul_one

theorem diagStoneProj_inter_mul (a : ℕ → ℝ)
    (S T : Set ℝ) :
    diagStoneProj a (S ∩ T)
      = diagStoneProj a S * diagStoneProj a T := by
  show diagMul _ _ = diagMul _ _ * diagMul _ _
  rw [diagMul_mul]
  exact diagMul_ext fun n => by
    by_cases hS : a n ∈ S <;> by_cases hT : a n ∈ T <;>
      simp [hS, hT, Set.mem_inter_iff]

theorem diagStoneProj_mul_self (a : ℕ → ℝ) (S : Set ℝ) :
    diagStoneProj a S * diagStoneProj a S
      = diagStoneProj a S := by
  rw [← diagStoneProj_inter_mul, Set.inter_self]

theorem diagStoneProj_isSelfAdjoint (a : ℕ → ℝ)
    (S : Set ℝ) : IsSelfAdjoint (diagStoneProj a S) := by
  show IsSelfAdjoint (diagMul _ _)
  apply diagMul_isSelfAdjoint
  intro n
  split_ifs <;> simp

theorem diagStoneProj_disjoint_mul (a : ℕ → ℝ)
    {S T : Set ℝ} (h : Disjoint S T) :
    diagStoneProj a S * diagStoneProj a T = 0 := by
  rw [← diagStoneProj_inter_mul,
    Set.disjoint_iff_inter_eq_empty.mp h,
    diagStoneProj_empty]

/-- Spectral projections of disjoint sets have orthogonal
ranges. -/
theorem diagStoneProj_inner_disjoint (a : ℕ → ℝ)
    {S T : Set ℝ} (h : Disjoint S T)
    (x y : DiagStoneH) :
    inner ℂ (diagStoneProj a S x)
      (diagStoneProj a T y) = 0 := by
  rw [lp.inner_eq_tsum]
  have hzero : ∀ n : ℕ,
      inner ℂ (diagStoneProj a S x n)
        (diagStoneProj a T y n) = 0 := by
    intro n
    rw [diagStoneProj_apply_coord,
      diagStoneProj_apply_coord]
    by_cases hS : a n ∈ S
    · have hT : a n ∉ T :=
        fun hT => Set.disjoint_left.mp h hS hT
      simp [hS, hT]
    · simp [hS]
  simp only [hzero, tsum_zero]

theorem diagStoneProj_norm_le (a : ℕ → ℝ) (S : Set ℝ)
    (x : DiagStoneH) : ‖diagStoneProj a S x‖ ≤ ‖x‖ := by
  show ‖diagMul _ _ x‖ ≤ ‖x‖
  refine (diagMul_norm_le _ _ x).trans ?_
  simp

/-! ## Resolvent, Cayley transform, bounded transform -/

/-- The resolvent shadow `R(z) = (A - z)⁻¹`, `z ∉ ℝ`, as
the multiplier `(aₙ - z)⁻¹`. -/
noncomputable def diagStoneResolvent (a : ℕ → ℝ)
    {z : ℂ} (hz : z.im ≠ 0) :
    DiagStoneH →L[ℂ] DiagStoneH :=
  diagMul (fun n => ((a n : ℂ) - z)⁻¹)
    (C := |z.im|⁻¹) (fun n => by
      rw [norm_inv]
      refine inv_anti₀ (abs_pos.mpr hz) ?_
      have him : ((a n : ℂ) - z).im = -z.im := by simp
      calc |z.im| = |((a n : ℂ) - z).im| := by
            rw [him, abs_neg]
        _ ≤ ‖(a n : ℂ) - z‖ := Complex.abs_im_le_norm _)

@[simp]
theorem diagStoneResolvent_apply_coord (a : ℕ → ℝ)
    {z : ℂ} (hz : z.im ≠ 0) (x : DiagStoneH) (n : ℕ) :
    diagStoneResolvent a hz x n
      = ((a n : ℂ) - z)⁻¹ * x n := rfl

theorem diagStoneResolvent_norm_le (a : ℕ → ℝ)
    {z : ℂ} (hz : z.im ≠ 0) (x : DiagStoneH) :
    ‖diagStoneResolvent a hz x‖ ≤ |z.im|⁻¹ * ‖x‖ := by
  refine (diagMul_norm_le _ _ x).trans ?_
  gcongr
  rw [max_eq_left (inv_nonneg.mpr (abs_nonneg _))]

/-- The resolvent identity, in multiplier form. -/
theorem diagStoneResolvent_identity (a : ℕ → ℝ)
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    diagStoneResolvent a hz - diagStoneResolvent a hw
      = (z - w) • (diagStoneResolvent a hz
          * diagStoneResolvent a hw) := by
  show diagMul _ _ - diagMul _ _
      = (z - w) • (diagMul _ _ * diagMul _ _)
  rw [diagMul_sub, diagMul_mul, diagMul_smul]
  refine diagMul_ext fun n => ?_
  have hz' : (a n : ℂ) - z ≠ 0 := by
    intro h
    apply hz
    have := congrArg Complex.im h
    simp at this
    linarith [this]
  have hw' : (a n : ℂ) - w ≠ 0 := by
    intro h
    apply hw
    have := congrArg Complex.im h
    simp at this
    linarith [this]
  field_simp
  ring

theorem diagStoneResolvent_adjoint (a : ℕ → ℝ)
    {z : ℂ} (hz : z.im ≠ 0) :
    ContinuousLinearMap.adjoint (diagStoneResolvent a hz)
      = diagStoneResolvent a
          (z := (starRingEnd ℂ) z) (by
            simp [Complex.conj_im, hz]) := by
  show ContinuousLinearMap.adjoint (diagMul _ _)
      = diagMul _ _
  rw [diagMul_adjoint]
  refine diagMul_ext fun n => ?_
  rw [map_inv₀, map_sub, Complex.conj_ofReal]

/-- The Cayley transform `C = (A - i)(A + i)⁻¹` as the
multiplier `(aₙ - i)/(aₙ + i)`. -/
noncomputable def diagStoneCayley (a : ℕ → ℝ) :
    DiagStoneH →L[ℂ] DiagStoneH :=
  diagMul
    (fun n => ((a n : ℂ) - Complex.I)
      / ((a n : ℂ) + Complex.I))
    (C := 1) (fun n => by
      rw [norm_div, div_le_one (by
        rw [norm_pos_iff]
        intro h
        have := congrArg Complex.im h
        simp at this)]
      have hnorm : ∀ s : ℝ,
          ‖(a n : ℂ) + s * Complex.I‖
            = Real.sqrt (a n ^ 2 + s ^ 2) := by
        intro s
        rw [← Real.sqrt_sq (norm_nonneg _)]
        congr 1
        rw [← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply]
        ring
      have h1 : ‖(a n : ℂ) - Complex.I‖
          = Real.sqrt (a n ^ 2 + 1) := by
        have := hnorm (-1)
        simpa [sub_eq_add_neg] using this
      have h2 : ‖(a n : ℂ) + Complex.I‖
          = Real.sqrt (a n ^ 2 + 1) := by
        have := hnorm 1
        simpa using this
      rw [h1, h2])

@[simp]
theorem diagStoneCayley_apply_coord (a : ℕ → ℝ)
    (x : DiagStoneH) (n : ℕ) :
    diagStoneCayley a x n
      = (((a n : ℂ) - Complex.I)
          / ((a n : ℂ) + Complex.I)) * x n := rfl

theorem diagStoneCayley_norm_symbol (a : ℕ → ℝ) (n : ℕ) :
    ‖((a n : ℂ) - Complex.I)
      / ((a n : ℂ) + Complex.I)‖ = 1 := by
  rw [norm_div]
  have hnorm : ∀ s : ℝ,
      ‖(a n : ℂ) + s * Complex.I‖
        = Real.sqrt (a n ^ 2 + s ^ 2) := by
    intro s
    rw [← Real.sqrt_sq (norm_nonneg _)]
    congr 1
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    ring
  have h1 : ‖(a n : ℂ) - Complex.I‖
      = Real.sqrt (a n ^ 2 + 1) := by
    have := hnorm (-1)
    simpa [sub_eq_add_neg] using this
  have h2 : ‖(a n : ℂ) + Complex.I‖
      = Real.sqrt (a n ^ 2 + 1) := by
    have := hnorm 1
    simpa using this
  rw [h1, h2, div_self]
  positivity

theorem diagStoneCayley_mem_unitary (a : ℕ → ℝ) :
    diagStoneCayley a
      ∈ unitary (DiagStoneH →L[ℂ] DiagStoneH) :=
  diagMul_mem_unitary _ (diagStoneCayley_norm_symbol a)

/-- `C = 1 - 2i R(-i)`: the Cayley transform read off the
resolvent shadow. -/
theorem diagStoneCayley_eq_one_sub_resolvent
    (a : ℕ → ℝ) :
    diagStoneCayley a
      = 1 - (2 * Complex.I) •
          diagStoneResolvent a
            (z := -Complex.I) (by simp) := by
  ext x n
  simp only [sub_apply,
    one_apply_eq_self,
    smul_apply,
    diagStoneCayley_apply_coord]
  change (((a n : ℂ) - Complex.I)
        / ((a n : ℂ) + Complex.I)) * x n
      = x n - (2 * Complex.I)
          * (((a n : ℂ) - -Complex.I)⁻¹ * x n)
  have hne : (a n : ℂ) + Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
  have hsym : ((a n : ℂ) - Complex.I)
        / ((a n : ℂ) + Complex.I)
      = 1 - (2 * Complex.I)
          * ((a n : ℂ) - -Complex.I)⁻¹ := by
    rw [div_eq_iff hne, sub_mul, one_mul]
    have hcancel : (2 * Complex.I)
          * ((a n : ℂ) - -Complex.I)⁻¹
          * ((a n : ℂ) + Complex.I) = 2 * Complex.I := by
      rw [show (a n : ℂ) - -Complex.I
            = (a n : ℂ) + Complex.I by ring,
        mul_assoc, inv_mul_cancel₀ hne, mul_one]
    rw [hcancel]
    ring
  rw [hsym]
  ring

/-- `1` is not an eigenvalue of the Cayley transform. -/
theorem diagStoneCayley_eq_self_iff (a : ℕ → ℝ)
    (x : DiagStoneH) :
    diagStoneCayley a x = x ↔ x = 0 := by
  constructor
  · intro h
    ext n
    have hn := congrFun (congrArg
      (fun y : DiagStoneH => (y : ℕ → ℂ)) h) n
    rw [diagStoneCayley_apply_coord] at hn
    have hne : (a n : ℂ) + Complex.I ≠ 0 := by
      intro hh
      have := congrArg Complex.im hh
      simp at this
    have hfactor :
        ((((a n : ℂ) - Complex.I)
            / ((a n : ℂ) + Complex.I)) - 1) * x n
          = 0 := by
      rw [sub_mul, one_mul, hn, sub_self]
    have hcoef :
        (((a n : ℂ) - Complex.I)
            / ((a n : ℂ) + Complex.I)) - 1 ≠ 0 := by
      rw [div_sub_one hne]
      apply div_ne_zero _ hne
      intro hh
      have := congrArg Complex.im hh
      simp at this
      norm_num at this
    exact (mul_eq_zero.mp hfactor).resolve_left hcoef
  · rintro rfl
    simp

/-- Finite-support vectors lie in the range of `C - 1`:
the range is dense, as the Cayley theory requires. -/
theorem diagStoneFiniteSupport_subset_range_cayley_sub_one
    (a : ℕ → ℝ) :
    ∀ y ∈ diagStoneFiniteSupport,
      ∃ x : DiagStoneH, (diagStoneCayley a - 1) x = y := by
  rintro y ⟨s, hs⟩
  refine ⟨⟨fun n => (((a n : ℂ) + Complex.I)
      / (-2 * Complex.I)) * y n, ?_⟩, ?_⟩
  · apply memℓp_gen
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
    rw [h2]
    refine summable_of_ne_finset_zero (s := s) fun n hn => ?_
    rw [hs n hn]
    simp
  · ext n
    have hne : (a n : ℂ) + Complex.I ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
    simp only [sub_apply, one_apply_eq_self]
    change ((((a n : ℂ) - Complex.I)
          / ((a n : ℂ) + Complex.I))
        * ((((a n : ℂ) + Complex.I)
            / (-2 * Complex.I)) * y n))
        - ((((a n : ℂ) + Complex.I)
            / (-2 * Complex.I)) * y n) = y n
    field_simp
    ring

/-- The bounded transform `B = A (1 + A²)⁻¹ᐟ²` as the
multiplier `aₙ / √(1 + aₙ²)`. -/
noncomputable def diagStoneBounded (a : ℕ → ℝ) :
    DiagStoneH →L[ℂ] DiagStoneH :=
  diagMul
    (fun n => ((a n / Real.sqrt (1 + a n ^ 2) : ℝ) : ℂ))
    (C := 1) (fun n => by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq_abs]
      nlinarith [sq_nonneg (a n)])

@[simp]
theorem diagStoneBounded_apply_coord (a : ℕ → ℝ)
    (x : DiagStoneH) (n : ℕ) :
    diagStoneBounded a x n
      = ((a n / Real.sqrt (1 + a n ^ 2) : ℝ) : ℂ) * x n :=
  rfl

theorem diagStoneBounded_isSelfAdjoint (a : ℕ → ℝ) :
    IsSelfAdjoint (diagStoneBounded a) := by
  apply diagMul_isSelfAdjoint
  intro n
  simp

theorem diagStoneBounded_norm_le (a : ℕ → ℝ)
    (x : DiagStoneH) : ‖diagStoneBounded a x‖ ≤ ‖x‖ := by
  refine (diagMul_norm_le _ _ x).trans ?_
  simp

/-- The kernel of the bounded transform is exactly the
kernel of `A`: `B x = 0` iff `aₙ xₙ = 0` for all `n`. In
particular `B` is injective iff no `aₙ` vanishes — the
bounded transform does not manufacture injectivity. -/
theorem diagStoneBounded_apply_eq_zero_iff (a : ℕ → ℝ)
    (x : DiagStoneH) :
    diagStoneBounded a x = 0
      ↔ ∀ n, (a n : ℂ) * x n = 0 := by
  constructor
  · intro h n
    have hn := congrFun (congrArg
      (fun y : DiagStoneH => (y : ℕ → ℂ)) h) n
    rw [diagStoneBounded_apply_coord] at hn
    rcases mul_eq_zero.mp hn with hsym | hx
    · have : a n = 0 := by
        have h1 : a n / Real.sqrt (1 + a n ^ 2) = 0 := by
          exact_mod_cast hsym
        exact (div_eq_zero_iff.mp h1).resolve_right
          (Real.sqrt_ne_zero'.mpr (by positivity))
      simp [this]
    · simp [hx]
  · intro h
    ext n
    rw [diagStoneBounded_apply_coord]
    change ((a n / Real.sqrt (1 + a n ^ 2) : ℝ) : ℂ)
        * x n = 0
    rcases mul_eq_zero.mp (h n) with ha | hx
    · have : a n = 0 := by exact_mod_cast ha
      simp [this]
    · simp [hx]

/-- `B² + (1 + A²)⁻¹ = 1` in multiplier form: the bounded
transform identity. -/
theorem diagStoneBounded_sq_add (a : ℕ → ℝ) :
    diagStoneBounded a * diagStoneBounded a
      + diagMul (fun n => ((1 / (1 + a n ^ 2) : ℝ) : ℂ))
          (C := 1) (fun n => by
            rw [Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (by positivity)]
            rw [div_le_one (by positivity)]
            nlinarith [sq_nonneg (a n)])
      = 1 := by
  show diagMul _ _ * diagMul _ _ + diagMul _ _ = 1
  rw [diagMul_mul, diagMul_add]
  refine (diagMul_ext fun n => ?_).trans diagMul_one
  have hsqrt : Real.sqrt (1 + a n ^ 2) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  have hsq : (Real.sqrt (1 + a n ^ 2)) ^ 2
      = 1 + a n ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hreal : (a n / Real.sqrt (1 + a n ^ 2))
        * (a n / Real.sqrt (1 + a n ^ 2))
      + 1 / (1 + a n ^ 2) = 1 := by
    field_simp
    nlinarith [hsq]
  push_cast
  exact_mod_cast hreal

/-! ## Spectral truncations: the bounded operators -/

/-- Clamping an eigenvalue to `[-N, N]`. -/
def diagStoneClamp (a : ℕ → ℝ) (N : ℝ) (n : ℕ) : ℝ :=
  max (-N) (min N (a n))

theorem diagStoneClamp_eq_of_abs_le {a : ℕ → ℝ}
    {N : ℝ} {n : ℕ} (h : |a n| ≤ N) :
    diagStoneClamp a N n = a n := by
  unfold diagStoneClamp
  rw [min_eq_right (le_trans (le_abs_self _) h),
    max_eq_right]
  have := (abs_le.mp h).1
  linarith

theorem abs_diagStoneClamp_le {a : ℕ → ℝ} {N : ℝ}
    (n : ℕ) : |diagStoneClamp a N n| ≤ |N| := by
  unfold diagStoneClamp
  rw [abs_le]
  constructor
  · refine le_max_of_le_left ?_
    have := le_abs_self N
    linarith
  · refine max_le (by
      have := neg_abs_le N
      linarith) ?_
    exact le_trans (min_le_left N (a n)) (le_abs_self N)

theorem abs_diagStoneClamp_le_abs {a : ℕ → ℝ} {N : ℝ}
    (hN : 0 ≤ N) (n : ℕ) :
    |diagStoneClamp a N n| ≤ |a n| := by
  unfold diagStoneClamp
  rw [abs_le]
  constructor
  · by_cases h : a n ≤ N
    · rw [min_eq_right h]
      refine le_max_of_le_right ?_
      exact neg_abs_le _
    · rw [min_eq_left (le_of_not_ge h)]
      refine le_max_of_le_right ?_
      have := abs_nonneg (a n)
      linarith
  · refine max_le (by
      have := abs_nonneg (a n)
      linarith) ?_
    exact le_trans (min_le_right N (a n)) (le_abs_self _)

/-- The spectral truncation `A_N`: the bounded diagonal
operator with clamped eigenvalues. -/
noncomputable def diagStoneTrunc (a : ℕ → ℝ) (N : ℝ) :
    DiagStoneH →L[ℂ] DiagStoneH :=
  diagMul (fun n => (diagStoneClamp a N n : ℂ))
    (C := |N|) (fun n => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_diagStoneClamp_le n)

@[simp]
theorem diagStoneTrunc_apply_coord (a : ℕ → ℝ) (N : ℝ)
    (x : DiagStoneH) (n : ℕ) :
    diagStoneTrunc a N x n
      = (diagStoneClamp a N n : ℂ) * x n := rfl

theorem diagStoneTrunc_isSelfAdjoint (a : ℕ → ℝ)
    (N : ℝ) : IsSelfAdjoint (diagStoneTrunc a N) := by
  apply diagMul_isSelfAdjoint
  intro n
  simp

theorem diagStoneTrunc_norm_le (a : ℕ → ℝ) (N : ℝ)
    (x : DiagStoneH) :
    ‖diagStoneTrunc a N x‖ ≤ |N| * ‖x‖ := by
  refine (diagMul_norm_le _ _ x).trans ?_
  gcongr
  rw [max_eq_left (abs_nonneg N)]


/-! ## The unbounded diagonal operator and its domain -/

/-- The maximal domain of the diagonal operator with
eigenvalue sequence `a`: `{x | (aₙ xₙ) ∈ ℓ²}`, stated as
existence of the image vector. -/
def diagStoneDom (a : ℕ → ℝ) : Submodule ℂ DiagStoneH where
  carrier := {x | ∃ y : DiagStoneH,
    ∀ n, y n = (a n : ℂ) * x n}
  zero_mem' := ⟨0, fun n => by simp⟩
  add_mem' := by
    rintro x y ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨u + v, fun n => ?_⟩
    change u n + v n = (a n : ℂ) * (x n + y n)
    rw [hu n, hv n, mul_add]
  smul_mem' := by
    rintro c x ⟨u, hu⟩
    refine ⟨c • u, fun n => ?_⟩
    change c * u n = (a n : ℂ) * (c * x n)
    rw [hu n]
    ring

/-- The unbounded diagonal operator `A eₙ = aₙ eₙ` on its
maximal domain, as a `LinearPMap`. -/
noncomputable def diagStoneOp (a : ℕ → ℝ) :
    DiagStoneH →ₗ.[ℂ] DiagStoneH where
  domain := diagStoneDom a
  toFun :=
    { toFun := fun x => Classical.choose x.2
      map_add' := fun x y => by
        ext n
        have h1 := Classical.choose_spec (x + y).2 n
        have h2 := Classical.choose_spec x.2 n
        have h3 := Classical.choose_spec y.2 n
        change (Classical.choose (x + y).2) n
            = (Classical.choose x.2) n
              + (Classical.choose y.2) n
        rw [h1, h2, h3]
        change (a n : ℂ) * (x.1 n + y.1 n)
            = (a n : ℂ) * x.1 n + (a n : ℂ) * y.1 n
        rw [mul_add]
      map_smul' := fun c x => by
        ext n
        have h1 := Classical.choose_spec (c • x).2 n
        have h2 := Classical.choose_spec x.2 n
        change (Classical.choose (c • x).2) n
            = c * (Classical.choose x.2) n
        rw [h1, h2]
        change (a n : ℂ) * (c * x.1 n)
            = c * ((a n : ℂ) * x.1 n)
        ring }

@[simp]
theorem diagStoneOp_apply_coord (a : ℕ → ℝ)
    (x : (diagStoneOp a).domain) (n : ℕ) :
    diagStoneOp a x n = (a n : ℂ) * x.1 n :=
  Classical.choose_spec x.2 n

theorem diagStoneOp_domain (a : ℕ → ℝ) :
    (diagStoneOp a).domain = diagStoneDom a := rfl

/-- Domain membership is square-summability of the
eigenvalue-weighted coordinates. -/
theorem diagStone_mem_dom_iff (a : ℕ → ℝ)
    (x : DiagStoneH) :
    x ∈ diagStoneDom a
      ↔ Summable fun n => ‖(a n : ℂ) * x n‖ ^ 2 := by
  constructor
  · rintro ⟨y, hy⟩
    refine (diagStone_summable_norm_sq y).congr fun n => ?_
    rw [hy n]
  · intro h
    refine ⟨⟨fun n => (a n : ℂ) * x n, ?_⟩, fun n => rfl⟩
    apply memℓp_gen
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
    rw [h2]
    refine h.congr fun n => ?_
    rw [Real.rpow_two]

theorem diagStoneFiniteSupport_le_dom (a : ℕ → ℝ) :
    diagStoneFiniteSupport ≤ diagStoneDom a := by
  rintro x ⟨s, hs⟩
  refine ⟨⟨fun n => (a n : ℂ) * x n, ?_⟩, fun n => rfl⟩
  apply memℓp_gen
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [h2]
  refine summable_of_ne_finset_zero (s := s) fun n hn => ?_
  rw [hs n hn]
  simp

theorem diagStoneOp_basis_mem (a : ℕ → ℝ) (n : ℕ) :
    diagStoneBasis n ∈ (diagStoneOp a).domain :=
  diagStoneFiniteSupport_le_dom a
    (diagStoneBasis_mem_finiteSupport n)

theorem diagStoneOp_dense_dom (a : ℕ → ℝ) :
    Dense ((diagStoneOp a).domain : Set DiagStoneH) :=
  Dense.mono (fun _ hx =>
    diagStoneFiniteSupport_le_dom a hx)
    diagStone_dense_finiteSupport

/-- Basis vectors are eigenvectors: `A eₙ = aₙ • eₙ`. -/
theorem diagStoneOp_basis (a : ℕ → ℝ) (n : ℕ) :
    diagStoneOp a ⟨diagStoneBasis n,
        diagStoneOp_basis_mem a n⟩
      = (a n : ℂ) • diagStoneBasis n := by
  ext k
  rw [diagStoneOp_apply_coord]
  change (a k : ℂ) * diagStoneBasis n k
      = (a n : ℂ) * diagStoneBasis n k
  rw [diagStoneBasis_apply]
  by_cases hk : k = n
  · subst hk
    simp
  · simp [hk]

theorem diagStoneOp_symmetric (a : ℕ → ℝ) :
    (diagStoneOp a).IsFormalAdjoint (diagStoneOp a) := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  rw [diagStoneOp_apply_coord, diagStoneOp_apply_coord]
  simp only [RCLike.inner_apply, map_mul,
    Complex.conj_ofReal]
  ring

/-- The adjoint acts coordinatewise by the same symbol:
testing against `eₙ` reads off the `n`-th coordinate of
`A† y`. This is the step Mathlib's missing spectral
theorem would hide; here it is explicit. -/
theorem diagStoneOp_adjoint_apply_coord (a : ℕ → ℝ)
    (y : (diagStoneOp a)†.domain) (n : ℕ) :
    (diagStoneOp a)† y n = (a n : ℂ) * y.1 n := by
  have hform := LinearPMap.adjoint_isFormalAdjoint
    (diagStoneOp_dense_dom a) y
    ⟨diagStoneBasis n, diagStoneOp_basis_mem a n⟩
  rw [diagStoneOp_basis] at hform
  have hleft : inner ℂ ((diagStoneOp a)† y)
        (diagStoneBasis n)
      = (starRingEnd ℂ) ((diagStoneOp a)† y n) := by
    rw [diagStoneBasis, lp.inner_single_right]
    simp [RCLike.inner_apply]
  have hright : inner ℂ y.1
        ((a n : ℂ) • diagStoneBasis n)
      = (a n : ℂ) * (starRingEnd ℂ) (y.1 n) := by
    rw [inner_smul_right, diagStoneBasis,
      lp.inner_single_right]
    simp [RCLike.inner_apply]
  rw [hleft, hright] at hform
  have hconj := congrArg (starRingEnd ℂ) hform
  simp only [Complex.conj_conj, map_mul,
    Complex.conj_ofReal] at hconj
  exact hconj

/-- The diagonal operator on its maximal domain is
self-adjoint: `A† = A`. -/
theorem diagStoneOp_isSelfAdjoint (a : ℕ → ℝ) :
    IsSelfAdjoint (diagStoneOp a) := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply le_antisymm
  · refine ⟨fun y hy => ?_, fun {x y} hxy => ?_⟩
    · exact ⟨(diagStoneOp a)† ⟨y, hy⟩,
        fun n => diagStoneOp_adjoint_apply_coord a
          ⟨y, hy⟩ n⟩
    · ext n
      rw [diagStoneOp_adjoint_apply_coord,
        diagStoneOp_apply_coord, hxy]
  · exact (diagStoneOp_symmetric a).le_adjoint
      (diagStoneOp_dense_dom a)

theorem diagStoneOp_isClosed (a : ℕ → ℝ) :
    (diagStoneOp a).IsClosed :=
  (diagStoneOp_isSelfAdjoint a).isClosed

/-! ## The finite-support core: essential self-adjointness -/

theorem diagStoneOp_core_dense (a : ℕ → ℝ) :
    Dense (((diagStoneOp a).domRestrict
      diagStoneFiniteSupport).domain : Set DiagStoneH) :=
  Dense.mono (fun _ hx => ⟨hx,
    diagStoneFiniteSupport_le_dom a hx⟩)
    diagStone_dense_finiteSupport

theorem diagStoneOp_core_symmetric (a : ℕ → ℝ) :
    ((diagStoneOp a).domRestrict
        diagStoneFiniteSupport).IsFormalAdjoint
      ((diagStoneOp a).domRestrict
        diagStoneFiniteSupport) := by
  intro x y
  have hx : (x.1 : DiagStoneH)
      ∈ (diagStoneOp a).domain := x.2.2
  have hy : (y.1 : DiagStoneH)
      ∈ (diagStoneOp a).domain := y.2.2
  rw [LinearPMap.domRestrict_apply (x := x)
      (y := ⟨x.1, hx⟩) rfl,
    LinearPMap.domRestrict_apply (x := y)
      (y := ⟨y.1, hy⟩) rfl]
  exact diagStoneOp_symmetric a ⟨x.1, hx⟩ ⟨y.1, hy⟩

/-- Graph approximation by truncations: every `x ∈ D(A)`
is a graph limit of finite-support vectors, since
`A (trunc_N x) = trunc_N (A x)`. -/
theorem diagStoneOp_le_closure_core (a : ℕ → ℝ) :
    diagStoneOp a
      ≤ ((diagStoneOp a).domRestrict
          diagStoneFiniteSupport).closure := by
  have hclosable : ((diagStoneOp a).domRestrict
      diagStoneFiniteSupport).IsClosable :=
    (diagStoneOp_isClosed a).isClosable.leIsClosable
      LinearPMap.domRestrict_le
  refine ⟨fun x hx => ?_, fun {x y} hxy => ?_⟩
  · -- `x` is in the closure domain, via the graph.
    have hgraph : (x, diagStoneOp a ⟨x, hx⟩)
        ∈ closure (((diagStoneOp a).domRestrict
            diagStoneFiniteSupport).graph :
            Set (DiagStoneH × DiagStoneH)) := by
      have htend : Tendsto (fun N : ℕ =>
            (diagStoneTruncVec x N,
              diagStoneOp a ⟨diagStoneTruncVec x N,
                diagStoneFiniteSupport_le_dom a
                  (diagStoneTruncVec_mem_finiteSupport
                    x N)⟩))
          atTop (𝓝 (x, diagStoneOp a ⟨x, hx⟩)) := by
        refine Tendsto.prodMk_nhds
          (diagStone_tendsto_truncVec x) ?_
        have hAx : ∀ N : ℕ,
            diagStoneOp a ⟨diagStoneTruncVec x N,
                diagStoneFiniteSupport_le_dom a
                  (diagStoneTruncVec_mem_finiteSupport
                    x N)⟩
              = diagStoneTruncVec
                  (diagStoneOp a ⟨x, hx⟩) N := by
          intro N
          ext n
          rw [diagStoneOp_apply_coord,
            diagStoneTruncVec_apply,
            diagStoneTruncVec_apply,
            diagStoneOp_apply_coord]
          by_cases hn : n < N
          · rw [ite_eq_left hn, ite_eq_left hn]
          · rw [ite_eq_right hn, ite_eq_right hn]
            simp
        simp only [hAx]
        exact diagStone_tendsto_truncVec _
      refine mem_closure_of_tendsto htend ?_
      refine Eventually.of_forall fun N => ?_
      exact (LinearPMap.mem_graph_iff _).mpr
        ⟨⟨diagStoneTruncVec x N,
          ⟨diagStoneTruncVec_mem_finiteSupport x N,
            diagStoneFiniteSupport_le_dom a
              (diagStoneTruncVec_mem_finiteSupport
                x N)⟩⟩, rfl,
          LinearPMap.domRestrict_apply rfl⟩
    have hmem : (x, diagStoneOp a ⟨x, hx⟩)
        ∈ ((diagStoneOp a).domRestrict
            diagStoneFiniteSupport).closure.graph := by
      rw [← hclosable.graph_closure_eq_closure_graph]
      exact hgraph
    rw [LinearPMap.mem_graph_iff] at hmem
    obtain ⟨y, hy1, -⟩ := hmem
    change y.1 = x at hy1
    rw [← hy1]
    exact y.2
  · -- The closure agrees with `A` on `D(A)`.
    have hle : ((diagStoneOp a).domRestrict
          diagStoneFiniteSupport).closure
        ≤ diagStoneOp a := by
      have hmono := LinearPMap.IsClosable.closure_mono
        (diagStoneOp_isClosed a).isClosable
        (LinearPMap.domRestrict_le :
          (diagStoneOp a).domRestrict
              diagStoneFiniteSupport
            ≤ diagStoneOp a)
      rwa [stone_closed_closure_eq
        (diagStoneOp_isClosed a)] at hmono
    exact (hle.2 hxy.symm).symm

/-- Finite-support vectors are a core of `A`. -/
theorem diagStoneOp_hasCore (a : ℕ → ℝ) :
    (diagStoneOp a).HasCore diagStoneFiniteSupport := by
  refine ⟨diagStoneFiniteSupport_le_dom a, ?_⟩
  apply le_antisymm
  · have hmono := LinearPMap.IsClosable.closure_mono
      (diagStoneOp_isClosed a).isClosable
      (LinearPMap.domRestrict_le :
        (diagStoneOp a).domRestrict
            diagStoneFiniteSupport
          ≤ diagStoneOp a)
    rwa [stone_closed_closure_eq
      (diagStoneOp_isClosed a)] at hmono
  · exact diagStoneOp_le_closure_core a

/-- The adjoint of the core restriction also acts
coordinatewise by the same symbol, testing against `eₙ`
in the core. -/
theorem diagStoneOp_core_adjoint_apply_coord (a : ℕ → ℝ)
    (y : ((diagStoneOp a).domRestrict
        diagStoneFiniteSupport)†.domain) (n : ℕ) :
    ((diagStoneOp a).domRestrict
        diagStoneFiniteSupport)† y n
      = (a n : ℂ) * y.1 n := by
  have hbasis : diagStoneBasis n
      ∈ ((diagStoneOp a).domRestrict
          diagStoneFiniteSupport).domain :=
    ⟨diagStoneBasis_mem_finiteSupport n,
      diagStoneOp_basis_mem a n⟩
  have hform := LinearPMap.adjoint_isFormalAdjoint
    (diagStoneOp_core_dense a) y
    ⟨diagStoneBasis n, hbasis⟩
  have hval : ((diagStoneOp a).domRestrict
        diagStoneFiniteSupport)
        ⟨diagStoneBasis n, hbasis⟩
      = (a n : ℂ) • diagStoneBasis n := by
    exact (LinearPMap.domRestrict_apply rfl).trans
      (diagStoneOp_basis a n)
  rw [hval] at hform
  have hleft : inner ℂ
        (((diagStoneOp a).domRestrict
          diagStoneFiniteSupport)† y)
        (diagStoneBasis n)
      = (starRingEnd ℂ)
          (((diagStoneOp a).domRestrict
            diagStoneFiniteSupport)† y n) := by
    rw [diagStoneBasis, lp.inner_single_right]
    simp [RCLike.inner_apply]
  have hright : inner ℂ y.1
        ((a n : ℂ) • diagStoneBasis n)
      = (a n : ℂ) * (starRingEnd ℂ) (y.1 n) := by
    rw [inner_smul_right, diagStoneBasis,
      lp.inner_single_right]
    simp [RCLike.inner_apply]
  rw [hleft, hright] at hform
  have hconj := congrArg (starRingEnd ℂ) hform
  simp only [Complex.conj_conj, map_mul,
    Complex.conj_ofReal] at hconj
  exact hconj

/-- Essential self-adjointness of the core restriction:
its closure is its adjoint (both are `A`). -/
theorem diagStoneOp_core_essential_self_adjoint
    (a : ℕ → ℝ) :
    ((diagStoneOp a).domRestrict
        diagStoneFiniteSupport).closure
      = ((diagStoneOp a).domRestrict
          diagStoneFiniteSupport)† := by
  have hclosure := (diagStoneOp_hasCore a).closure_eq
  apply le_antisymm
  · exact stone_closure_le_adjoint
      (diagStoneOp_core_dense a)
      (diagStoneOp_core_symmetric a)
  · rw [hclosure]
    refine ⟨fun y hy => ?_, fun {x y} hxy => ?_⟩
    · exact ⟨((diagStoneOp a).domRestrict
          diagStoneFiniteSupport)† ⟨y, hy⟩,
        fun n => diagStoneOp_core_adjoint_apply_coord a
          ⟨y, hy⟩ n⟩
    · ext n
      rw [diagStoneOp_core_adjoint_apply_coord,
        diagStoneOp_apply_coord, hxy]

/-! ## Resolvent range and bounded transform on the domain -/

theorem diagStoneResolvent_mem_dom (a : ℕ → ℝ)
    {z : ℂ} (hz : z.im ≠ 0) (y : DiagStoneH) :
    diagStoneResolvent a hz y ∈ diagStoneDom a := by
  refine ⟨y + z • diagStoneResolvent a hz y, fun n => ?_⟩
  have hz' : (a n : ℂ) - z ≠ 0 := by
    intro h
    apply hz
    have := congrArg Complex.im h
    simp at this
    linarith [this]
  change y n + z * (((a n : ℂ) - z)⁻¹ * y n)
      = (a n : ℂ) * (((a n : ℂ) - z)⁻¹ * y n)
  field_simp
  ring

/-- `(A - z) R(z) = 1` on the nose: the resolvent shadow
is a genuine right inverse. -/
theorem diagStoneOp_resolvent (a : ℕ → ℝ)
    {z : ℂ} (hz : z.im ≠ 0) (y : DiagStoneH) :
    diagStoneOp a ⟨diagStoneResolvent a hz y,
        diagStoneResolvent_mem_dom a hz y⟩
      = y + z • diagStoneResolvent a hz y := by
  ext n
  rw [diagStoneOp_apply_coord,
    diagStoneResolvent_apply_coord]
  have hz' : (a n : ℂ) - z ≠ 0 := by
    intro h
    apply hz
    have := congrArg Complex.im h
    simp at this
    linarith [this]
  change (a n : ℂ) * (((a n : ℂ) - z)⁻¹ * y n)
      = y n + z * (((a n : ℂ) - z)⁻¹ * y n)
  field_simp
  ring

/-- `R(z) (A - z) = 1` on `D(A)`: the resolvent shadow is
a genuine left inverse on the domain. -/
theorem diagStoneResolvent_op (a : ℕ → ℝ)
    {z : ℂ} (hz : z.im ≠ 0)
    (x : (diagStoneOp a).domain) :
    diagStoneResolvent a hz
        (diagStoneOp a x - z • x.1) = x.1 := by
  ext n
  rw [diagStoneResolvent_apply_coord]
  have hz' : (a n : ℂ) - z ≠ 0 := by
    intro h
    apply hz
    have := congrArg Complex.im h
    simp at this
    linarith [this]
  change ((a n : ℂ) - z)⁻¹
        * (diagStoneOp a x n - z * x.1 n) = x.1 n
  rw [diagStoneOp_apply_coord]
  field_simp

/-- The bounded transform factors through the domain:
`B x = (1 + A²)⁻¹ᐟ² (A x)` for `x ∈ D(A)`, in multiplier
form. -/
theorem diagStoneBounded_eq_of_mem_dom (a : ℕ → ℝ)
    (x : (diagStoneOp a).domain) :
    diagStoneBounded a x.1
      = diagMul
          (fun n => ((1 / Real.sqrt (1 + a n ^ 2) : ℝ)
            : ℂ))
          (C := 1) (fun n => by
            rw [Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (by positivity)]
            rw [div_le_one (Real.sqrt_pos.mpr
              (by positivity))]
            refine Real.le_sqrt_of_sq_le ?_
            nlinarith [sq_nonneg (a n)])
          (diagStoneOp a x) := by
  ext n
  rw [diagStoneBounded_apply_coord, diagMul_apply_coord,
    diagStoneOp_apply_coord]
  push_cast
  ring


/-! ## The Stone group in spectral form -/

/-- The Stone unitary group `U(t) = exp (i t A)` in
spectral form: the multiplier `exp (i t aₙ)`. This is the
literal spectral-theorem form of the exponential, at the
diagonal seat where Mathlib allows it to be built. -/
noncomputable def diagStoneU (a : ℕ → ℝ) (t : ℝ) :
    DiagStoneH →L[ℂ] DiagStoneH :=
  diagMul (fun n => Complex.exp (Complex.I * t * a n))
    (C := 1) (fun n => by
      have h : Complex.I * (t : ℂ) * (a n : ℂ)
          = ((t * a n : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [h, Complex.norm_exp_ofReal_mul_I])

@[simp]
theorem diagStoneU_apply_coord (a : ℕ → ℝ) (t : ℝ)
    (x : DiagStoneH) (n : ℕ) :
    diagStoneU a t x n
      = Complex.exp (Complex.I * t * a n) * x n := rfl

theorem diagStoneU_zero (a : ℕ → ℝ) :
    diagStoneU a 0 = 1 := by
  show diagMul _ _ = 1
  exact (diagMul_ext fun n => by simp).trans diagMul_one

theorem diagStoneU_add (a : ℕ → ℝ) (s t : ℝ) :
    diagStoneU a (s + t)
      = diagStoneU a s * diagStoneU a t := by
  show diagMul _ _ = diagMul _ _ * diagMul _ _
  rw [diagMul_mul]
  refine diagMul_ext fun n => ?_
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem diagStoneU_add_apply (a : ℕ → ℝ) (s t : ℝ)
    (x : DiagStoneH) :
    diagStoneU a (s + t) x
      = diagStoneU a s (diagStoneU a t x) := by
  rw [diagStoneU_add]
  rfl

theorem diagStoneU_neg_mul (a : ℕ → ℝ) (t : ℝ) :
    diagStoneU a (-t) * diagStoneU a t = 1 := by
  rw [← diagStoneU_add]
  simp [diagStoneU_zero]

theorem diagStoneU_mul_neg (a : ℕ → ℝ) (t : ℝ) :
    diagStoneU a t * diagStoneU a (-t) = 1 := by
  rw [← diagStoneU_add]
  simp [diagStoneU_zero]

theorem diagStoneU_adjoint (a : ℕ → ℝ) (t : ℝ) :
    ContinuousLinearMap.adjoint (diagStoneU a t)
      = diagStoneU a (-t) := by
  show ContinuousLinearMap.adjoint (diagMul _ _)
      = diagMul _ _
  rw [diagMul_adjoint]
  refine diagMul_ext fun n => ?_
  rw [← Complex.exp_conj]
  congr 1
  simp [map_mul, Complex.conj_I]

theorem diagStoneU_mem_unitary (a : ℕ → ℝ) (t : ℝ) :
    diagStoneU a t
      ∈ unitary (DiagStoneH →L[ℂ] DiagStoneH) := by
  show diagMul _ _ ∈ unitary _
  refine diagMul_mem_unitary _ fun n => ?_
  have h : Complex.I * (t : ℂ) * (a n : ℂ)
      = ((t * a n : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem diagStoneU_norm_map (a : ℕ → ℝ) (t : ℝ)
    (x : DiagStoneH) : ‖diagStoneU a t x‖ = ‖x‖ :=
  (diagStoneU a t).norm_map_of_mem_unitary
    (diagStoneU_mem_unitary a t) x

theorem diagStoneU_inner_map_map (a : ℕ → ℝ) (t : ℝ)
    (x y : DiagStoneH) :
    inner ℂ (diagStoneU a t x) (diagStoneU a t y)
      = inner ℂ x y :=
  (diagStoneU a t).inner_map_map_of_mem_unitary
    (diagStoneU_mem_unitary a t) x y

/-- The Stone group commutes with every multiplier, in
particular with the spectral projections, resolvent,
Cayley transform, bounded transform, and truncations:
the whole bounded shadow is in its commutant. -/
theorem diagStoneU_commute_diagMul (a : ℕ → ℝ) (t : ℝ)
    {m : ℕ → ℂ} {C : ℝ} (hm : ∀ n, ‖m n‖ ≤ C) :
    diagStoneU a t * diagMul m hm
      = diagMul m hm * diagStoneU a t := by
  show diagMul _ _ * diagMul m hm
      = diagMul m hm * diagMul _ _
  exact diagMul_comm _ hm

theorem diagStoneU_commute_proj (a : ℕ → ℝ) (t : ℝ)
    (S : Set ℝ) :
    diagStoneU a t * diagStoneProj a S
      = diagStoneProj a S * diagStoneU a t := by
  show diagMul _ _ * diagMul _ _
      = diagMul _ _ * diagMul _ _
  exact diagMul_comm _ _

theorem diagStoneU_commute_resolvent (a : ℕ → ℝ)
    (t : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    diagStoneU a t * diagStoneResolvent a hz
      = diagStoneResolvent a hz * diagStoneU a t := by
  show diagMul _ _ * diagMul _ _
      = diagMul _ _ * diagMul _ _
  exact diagMul_comm _ _

theorem diagStoneU_commute_cayley (a : ℕ → ℝ) (t : ℝ) :
    diagStoneU a t * diagStoneCayley a
      = diagStoneCayley a * diagStoneU a t := by
  show diagMul _ _ * diagMul _ _
      = diagMul _ _ * diagMul _ _
  exact diagMul_comm _ _

theorem diagStoneU_commute_bounded (a : ℕ → ℝ) (t : ℝ) :
    diagStoneU a t * diagStoneBounded a
      = diagStoneBounded a * diagStoneU a t := by
  show diagMul _ _ * diagMul _ _
      = diagMul _ _ * diagMul _ _
  exact diagMul_comm _ _

theorem diagStoneU_commute_trunc (a : ℕ → ℝ) (t N : ℝ) :
    diagStoneU a t * diagStoneTrunc a N
      = diagStoneTrunc a N * diagStoneU a t := by
  show diagMul _ _ * diagMul _ _
      = diagMul _ _ * diagMul _ _
  exact diagMul_comm _ _

/-- Basis vectors are eigenvectors of the group with the
spectral phase: `U(t) eₙ = exp (i t aₙ) • eₙ`. -/
theorem diagStoneU_basis (a : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    diagStoneU a t (diagStoneBasis n)
      = Complex.exp (Complex.I * t * a n)
          • diagStoneBasis n := by
  ext k
  rw [diagStoneU_apply_coord]
  change Complex.exp (Complex.I * t * a k)
        * diagStoneBasis n k
      = Complex.exp (Complex.I * t * a n)
        * diagStoneBasis n k
  rw [diagStoneBasis_apply]
  by_cases hk : k = n
  · subst hk
    simp
  · simp [hk]

/-- Spectral expansion of the group: `U(t) x` is the sum
of its eigenmode phases. This is the coordinate form of
`∫ exp (i t λ) dP(λ) x`. -/
theorem diagStoneU_hasSum (a : ℕ → ℝ) (t : ℝ)
    (x : DiagStoneH) :
    HasSum (fun n => Complex.exp (Complex.I * t * a n)
        • (x n • diagStoneBasis n))
      (diagStoneU a t x) := by
  have h := (lp.hasSum_single (p := (2 : ℝ≥0∞))
    (by norm_num) x).mapL (diagStoneU a t)
  refine h.congr_fun fun n => ?_
  have hsingle : lp.single (E := fun _ : ℕ => ℂ) 2 n
        (x n) = x n • diagStoneBasis n := by
    rw [diagStoneBasis, ← lp.single_smul]
    simp
  rw [hsingle, map_smul, diagStoneU_basis]
  simp [smul_smul, mul_comm]

/-- The group preserves the domain and commutes with
`A` there. -/
theorem diagStoneU_mem_dom (a : ℕ → ℝ) (t : ℝ)
    (x : (diagStoneOp a).domain) :
    diagStoneU a t x.1 ∈ (diagStoneOp a).domain :=
  ⟨diagStoneU a t (diagStoneOp a x), fun n => by
    rw [diagStoneU_apply_coord, diagStoneOp_apply_coord,
      diagStoneU_apply_coord]
    ring⟩

theorem diagStoneOp_U (a : ℕ → ℝ) (t : ℝ)
    (x : (diagStoneOp a).domain) :
    diagStoneOp a ⟨diagStoneU a t x.1,
        diagStoneU_mem_dom a t x⟩
      = diagStoneU a t (diagStoneOp a x) := by
  ext n
  rw [diagStoneOp_apply_coord, diagStoneU_apply_coord,
    diagStoneU_apply_coord, diagStoneOp_apply_coord]
  ring

/-- Strong continuity of the Stone group: every orbit
`t ↦ U(t) x` is continuous. -/
theorem diagStoneU_continuous_apply (a : ℕ → ℝ)
    (x : DiagStoneH) :
    Continuous fun t : ℝ => diagStoneU a t x := by
  rw [continuous_iff_continuousAt]
  intro t0
  refine diagStone_tendsto_of_finite_approx
    (F := diagStoneU a) (G := diagStoneU a t0)
    (fun t y => le_of_eq (diagStoneU_norm_map a t y))
    (fun y => le_of_eq (diagStoneU_norm_map a t0 y))
    (fun y hy => ?_) x
  obtain ⟨s, hs⟩ := hy
  refine diagStone_tendsto_of_finite_support_coord
    (s := s) (fun t n hn => ?_) (fun n hn => ?_)
    (fun n _ => ?_)
  · rw [diagStoneU_apply_coord, hs n hn, mul_zero]
  · rw [diagStoneU_apply_coord, hs n hn, mul_zero]
  · have hcont : Continuous fun t : ℝ =>
        Complex.exp (Complex.I * t * a n) * y n := by
      fun_prop
    exact hcont.tendsto t0

/-! ## The bounded/cfc shadow converges strongly -/

/-- The bounded Stone group of a spectral truncation is
the phase multiplier of the clamped eigenvalues: the
`exp`/`cfc` of the bounded brick, read coordinatewise. -/
theorem diagStoneTrunc_spectralStoneU (a : ℕ → ℝ)
    (N t : ℝ) :
    spectralStoneU (diagStoneTrunc a N) t
      = diagMul
          (fun n => Complex.exp
            (Complex.I * t * diagStoneClamp a N n))
          (C := 1) (fun n => by
            have h : Complex.I * (t : ℂ)
                  * (diagStoneClamp a N n : ℂ)
                = ((t * diagStoneClamp a N n : ℝ) : ℂ)
                    * Complex.I := by
              push_cast
              ring
            rw [h, Complex.norm_exp_ofReal_mul_I]) := by
  apply lp.ext_continuousLinearMap (by norm_num)
  intro i
  apply ContinuousLinearMap.ext
  intro c
  simp only [ContinuousLinearMap.comp_apply,
    lp.singleContinuousLinearMap_apply]
  have heigen : diagStoneTrunc a N
        (lp.single (E := fun _ : ℕ => ℂ) 2 i c)
      = (diagStoneClamp a N i : ℂ)
          • lp.single (E := fun _ : ℕ => ℂ) 2 i c := by
    ext k
    rw [diagStoneTrunc_apply_coord]
    change (diagStoneClamp a N k : ℂ)
          * lp.single (E := fun _ : ℕ => ℂ) 2 i c k
        = (diagStoneClamp a N i : ℂ)
          * lp.single (E := fun _ : ℕ => ℂ) 2 i c k
    by_cases hk : k = i
    · subst hk
      rfl
    · simp [lp.single_apply, hk]
  rw [spectralStoneU_eigenvector_phase heigen]
  ext k
  rw [diagMul_apply_coord]
  change Complex.exp
        (Complex.I * t * diagStoneClamp a N i)
      * lp.single (E := fun _ : ℕ => ℂ) 2 i c k
    = Complex.exp
        (Complex.I * t * diagStoneClamp a N k)
      * lp.single (E := fun _ : ℕ => ℂ) 2 i c k
  by_cases hk : k = i
  · subst hk
    rfl
  · simp [lp.single_apply, hk]

/-- The truncation group in cfc form, from the bounded
brick: `spectralStoneU A_N t = cfc (exp (i t ·)) A_N`. -/
theorem diagStoneTrunc_spectralStoneU_cfc (a : ℕ → ℝ)
    (N t : ℝ) :
    spectralStoneU (diagStoneTrunc a N) t
      = cfc (fun z : ℂ =>
          Complex.exp ((Complex.I * (t : ℂ)) * z))
          (diagStoneTrunc a N) :=
  spectralStoneU_cfc_spectral
    (diagStoneTrunc_isSelfAdjoint a N) t

/-- Strong convergence of the bounded shadow:
`spectralStoneU A_N t x → U(t) x` as `N → ∞`, every
`x`, every `t`. The unbounded group is the strong limit
of bounded cfc exponentials. -/
theorem diagStoneTrunc_spectralStoneU_tendsto
    (a : ℕ → ℝ) (t : ℝ) (x : DiagStoneH) :
    Tendsto (fun N : ℕ =>
        spectralStoneU (diagStoneTrunc a N) t x)
      atTop (𝓝 (diagStoneU a t x)) := by
  refine diagStone_tendsto_of_finite_approx
    (F := fun N : ℕ =>
      spectralStoneU (diagStoneTrunc a N) t)
    (G := diagStoneU a t)
    (fun N y => le_of_eq
      (spectralStoneU_norm_map
        (diagStoneTrunc_isSelfAdjoint a N) t y))
    (fun y => le_of_eq (diagStoneU_norm_map a t y))
    (fun y hy => ?_) x
  obtain ⟨s, hs⟩ := hy
  obtain ⟨N0, hN0⟩ := exists_nat_gt
    (∑ n ∈ s, |a n|)
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop N0] with N hN
  rw [diagStoneTrunc_spectralStoneU]
  ext n
  rw [diagMul_apply_coord, diagStoneU_apply_coord]
  by_cases hn : n ∈ s
  · have hle : |a n| ≤ (N : ℝ) := by
      refine le_trans ?_ (le_trans hN0.le ?_)
      · exact Finset.single_le_sum
          (fun i _ => abs_nonneg (a i)) hn
      · exact_mod_cast hN
    rw [diagStoneClamp_eq_of_abs_le hle]
  · rw [hs n hn]
    simp


/-! ## Generator identification -/

theorem diagStoneOp_truncVec (a : ℕ → ℝ)
    (x : (diagStoneOp a).domain) (N : ℕ) :
    diagStoneOp a ⟨diagStoneTruncVec x.1 N,
        diagStoneFiniteSupport_le_dom a
          (diagStoneTruncVec_mem_finiteSupport x.1 N)⟩
      = diagStoneTruncVec (diagStoneOp a x) N := by
  ext n
  rw [diagStoneOp_apply_coord, diagStoneTruncVec_apply,
    diagStoneTruncVec_apply, diagStoneOp_apply_coord]
  by_cases hn : n < N
  · rw [ite_eq_left hn, ite_eq_left hn]
  · rw [ite_eq_right hn, ite_eq_right hn]
    simp

/-- Scalar phase derivative: `(d/dt) exp (i t a) c` at
`0` is `i a c`. -/
theorem diagStone_phase_hasDerivAt (a : ℕ → ℝ) (n : ℕ)
    (c : ℂ) :
    HasDerivAt
      (fun t : ℝ => Complex.exp (Complex.I * t * a n) * c)
      (Complex.I * a n * c) 0 := by
  have h1 : HasDerivAt (fun h : ℝ => (h : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hinner : HasDerivAt
      (fun h : ℝ => Complex.I * (h : ℂ) * (a n : ℂ))
      (Complex.I * (a n : ℂ)) 0 := by
    have h2 := ((hasDerivAt_const (0 : ℝ)
      Complex.I).mul h1).mul_const (a n : ℂ)
    simpa using h2
  have hexp := hinner.cexp.mul_const c
  simpa using hexp

/-- Scalar slope bound: the difference quotient of the
phase is within `2|a|` of its generator value, uniformly
in `h ≠ 0`. This is the estimate that lets finite-support
approximation carry the derivative to the whole domain. -/
theorem diagStone_phase_slope_bound (a : ℕ → ℝ) (n : ℕ)
    {h : ℝ} (hh : h ≠ 0) :
    ‖(h : ℂ)⁻¹ * (Complex.exp (Complex.I * h * a n) - 1)
        - Complex.I * a n‖ ≤ 2 * |a n| := by
  have hexp : ‖Complex.exp (Complex.I * h * a n) - 1‖
      ≤ |h| * |a n| := by
    have hform : Complex.I * (h : ℂ) * (a n : ℂ)
        = Complex.I * ((h * a n : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hform]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq
      ?_
    rw [Real.norm_eq_abs, abs_mul]
  calc ‖(h : ℂ)⁻¹
          * (Complex.exp (Complex.I * h * a n) - 1)
          - Complex.I * a n‖
      ≤ ‖(h : ℂ)⁻¹
            * (Complex.exp (Complex.I * h * a n) - 1)‖
          + ‖Complex.I * (a n : ℂ)‖ :=
        norm_sub_le _ _
    _ ≤ |a n| + |a n| := by
        gcongr
        · rw [norm_mul, norm_inv,
            Complex.norm_real, Real.norm_eq_abs]
          calc |h|⁻¹
                * ‖Complex.exp (Complex.I * h * a n) - 1‖
              ≤ |h|⁻¹ * (|h| * |a n|) :=
                mul_le_mul_of_nonneg_left hexp
                  (inv_nonneg.mpr (abs_nonneg h))
            _ = |a n| := by
                field_simp
        · rw [norm_mul, Complex.norm_I,
            Complex.norm_real, Real.norm_eq_abs, one_mul]
    _ = 2 * |a n| := by ring

/-- Slope bound on the domain:
`‖h⁻¹ (U(h) x - x) - i A x‖ ≤ 2 ‖A x‖`. -/
theorem diagStoneU_slope_sub_le (a : ℕ → ℝ)
    (x : (diagStoneOp a).domain) {h : ℝ} (hh : h ≠ 0) :
    ‖h⁻¹ • (diagStoneU a h x.1 - x.1)
        - Complex.I • diagStoneOp a x‖
      ≤ 2 * ‖diagStoneOp a x‖ := by
  refine (diagStone_norm_le_of_coord_le
    (z := (2 : ℂ) • diagStoneOp a x) fun n => ?_).trans_eq
    ?_
  · have hcoord :
        (h⁻¹ • (diagStoneU a h x.1 - x.1)
            - Complex.I • diagStoneOp a x) n
          = ((h : ℂ)⁻¹
              * (Complex.exp (Complex.I * h * a n) - 1)
              - Complex.I * a n) * x.1 n := by
      change h⁻¹ • (diagStoneU a h x.1 n - x.1 n)
          - Complex.I * (diagStoneOp a x n) = _
      rw [diagStoneU_apply_coord, diagStoneOp_apply_coord]
      simp only [Complex.real_smul]
      push_cast
      ring
    rw [hcoord, norm_mul]
    have h2coord :
        ((2 : ℂ) • diagStoneOp a x) n
          = (2 : ℂ) * ((a n : ℂ) * x.1 n) := by
      change (2 : ℂ) * (diagStoneOp a x n) = _
      rw [diagStoneOp_apply_coord]
    rw [h2coord, norm_mul, norm_mul]
    have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [hnorm2, Complex.norm_real, Real.norm_eq_abs]
    calc ‖(h : ℂ)⁻¹
            * (Complex.exp (Complex.I * h * a n) - 1)
            - Complex.I * a n‖ * ‖x.1 n‖
        ≤ (2 * |a n|) * ‖x.1 n‖ :=
          mul_le_mul_of_nonneg_right
            (diagStone_phase_slope_bound a n hh)
            (norm_nonneg _)
      _ = 2 * (|a n| * ‖x.1 n‖) := by ring
  · rw [norm_smul]
    norm_num

/-- Generator identification, forward direction: on
`D(A)`, the orbit derivative at `0` is `i • A x`. -/
theorem diagStoneU_hasDerivAt_zero (a : ℕ → ℝ)
    (x : (diagStoneOp a).domain) :
    HasDerivAt (fun t : ℝ => diagStoneU a t x.1)
      (Complex.I • diagStoneOp a x) 0 := by
  rw [hasDerivAt_iff_tendsto_slope,
    Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
    (diagStone_tendsto_truncVec (diagStoneOp a x)))
    (ε / 4) (by positivity)
  have hNdist : dist
      (diagStoneTruncVec (diagStoneOp a x) N)
      (diagStoneOp a x) < ε / 4 := hN N le_rfl
  set y := diagStoneTruncVec x.1 N with hy
  have hy_dom : y ∈ (diagStoneOp a).domain :=
    diagStoneFiniteSupport_le_dom a
      (diagStoneTruncVec_mem_finiteSupport x.1 N)
  -- Finite-support slope convergence.
  have hfin : Tendsto
      (fun h : ℝ => slope (fun t : ℝ =>
        diagStoneU a t y) 0 h)
      (𝓝[≠] 0)
      (𝓝 (Complex.I • diagStoneOp a ⟨y, hy_dom⟩)) := by
    refine diagStone_tendsto_of_finite_support_coord
      (s := Finset.range N) (fun h n hn => ?_)
      (fun n hn => ?_) (fun n _ => ?_)
    · have hyn : y n = 0 := by
        rw [hy, diagStoneTruncVec_apply]
        exact ite_eq_right (by simpa using hn)
      have hslope : slope (fun t : ℝ =>
            diagStoneU a t y) 0 h
          = h⁻¹ • (diagStoneU a h y - y) := by
        rw [slope_def_module, diagStoneU_zero]
        simp
      rw [hslope]
      change h⁻¹ • (diagStoneU a h y n - y n) = 0
      rw [diagStoneU_apply_coord, hyn]
      simp
    · have hyn : y n = 0 := by
        rw [hy, diagStoneTruncVec_apply]
        exact ite_eq_right (by simpa using hn)
      change Complex.I * (diagStoneOp a ⟨y, hy_dom⟩ n)
          = 0
      rw [diagStoneOp_apply_coord, hyn]
      simp
    · have hcoord : ∀ h : ℝ,
          slope (fun t : ℝ => diagStoneU a t y) 0 h n
            = slope (fun t : ℝ =>
                Complex.exp (Complex.I * t * a n) * y n)
                0 h := by
        intro h
        have hslope : slope (fun t : ℝ =>
              diagStoneU a t y) 0 h
            = h⁻¹ • (diagStoneU a h y - y) := by
          rw [slope_def_module, diagStoneU_zero]
          simp
        rw [hslope, slope_def_module]
        change h⁻¹ • (diagStoneU a h y n - y n)
            = (h - 0)⁻¹
              • (Complex.exp (Complex.I * h * a n) * y n
                  - Complex.exp (Complex.I * 0 * a n)
                    * y n)
        rw [diagStoneU_apply_coord]
        simp [Complex.real_smul]
      simp only [hcoord]
      have htarget :
          (Complex.I • diagStoneOp a ⟨y, hy_dom⟩) n
            = Complex.I * a n * y n := by
        change Complex.I * (diagStoneOp a ⟨y, hy_dom⟩ n)
            = Complex.I * a n * y n
        rw [diagStoneOp_apply_coord]
        simp [mul_assoc]
      rw [htarget]
      exact hasDerivAt_iff_tendsto_slope.mp
        (diagStone_phase_hasDerivAt a n (y n))
  obtain ⟨δ, hδ, hδ'⟩ :=
    (Metric.tendsto_nhdsWithin_nhds.mp hfin)
      (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun {h} hhne hhdist0 => ?_⟩
  have hhdist := hδ' hhne hhdist0
  have hh : h ≠ 0 := hhne
  -- Decompose the slope at `x` around the truncation.
  have hsub_dom : x.1 - y ∈ (diagStoneOp a).domain :=
    Submodule.sub_mem _ x.2 hy_dom
  have hAsub : diagStoneOp a ⟨x.1 - y, hsub_dom⟩
      = diagStoneOp a x
        - diagStoneOp a ⟨y, hy_dom⟩ := by
    have hsub_eq : (⟨x.1 - y, hsub_dom⟩ :
        (diagStoneOp a).domain) = x - ⟨y, hy_dom⟩ :=
      Subtype.ext rfl
    rw [hsub_eq]
    exact map_sub _ _ _
  have hdecomp :
      slope (fun t : ℝ => diagStoneU a t x.1) 0 h
        - Complex.I • diagStoneOp a x
      = (slope (fun t : ℝ =>
            diagStoneU a t (x.1 - y)) 0 h
          - Complex.I
            • diagStoneOp a ⟨x.1 - y, hsub_dom⟩)
        + (slope (fun t : ℝ => diagStoneU a t y) 0 h
          - Complex.I • diagStoneOp a ⟨y, hy_dom⟩) := by
    rw [slope_def_module, slope_def_module,
      slope_def_module, diagStoneU_zero, hAsub]
    simp only [sub_zero, one_apply_eq_self, map_sub]
    module
  have hbound : ‖slope (fun t : ℝ =>
        diagStoneU a t (x.1 - y)) 0 h
      - Complex.I • diagStoneOp a ⟨x.1 - y, hsub_dom⟩‖
      < ε / 2 := by
    have hslope : slope (fun t : ℝ =>
          diagStoneU a t (x.1 - y)) 0 h
        = h⁻¹ • (diagStoneU a h (x.1 - y) - (x.1 - y)) := by
      rw [slope_def_module, diagStoneU_zero]
      simp
    rw [hslope]
    refine (diagStoneU_slope_sub_le a
      ⟨x.1 - y, hsub_dom⟩ hh).trans_lt ?_
    rw [hAsub, diagStoneOp_truncVec]
    have hnorm : ‖diagStoneOp a x
        - diagStoneTruncVec (diagStoneOp a x) N‖
        < ε / 4 := by
      rw [← dist_eq_norm, dist_comm]
      exact hNdist
    linarith
  calc dist (slope (fun t : ℝ => diagStoneU a t x.1)
          0 h) (Complex.I • diagStoneOp a x)
      = ‖slope (fun t : ℝ => diagStoneU a t x.1) 0 h
          - Complex.I • diagStoneOp a x‖ :=
        dist_eq_norm _ _
    _ ≤ ‖slope (fun t : ℝ =>
            diagStoneU a t (x.1 - y)) 0 h
          - Complex.I
            • diagStoneOp a ⟨x.1 - y, hsub_dom⟩‖
        + ‖slope (fun t : ℝ => diagStoneU a t y) 0 h
          - Complex.I • diagStoneOp a ⟨y, hy_dom⟩‖ := by
        rw [hdecomp]
        exact norm_add_le _ _
    _ < ε / 2 + ε / 2 := by
        gcongr
        rwa [dist_eq_norm] at hhdist
    _ = ε := by ring

/-- Generator identification, exact domain: the orbit
`t ↦ U(t) x` is differentiable at `0` **iff** `x ∈ D(A)`.
The domain is not a technicality; it is exactly the
differentiability domain of the group. -/
theorem diagStoneU_hasDerivAt_zero_iff (a : ℕ → ℝ)
    (x : DiagStoneH) :
    (∃ y : DiagStoneH,
      HasDerivAt (fun t : ℝ => diagStoneU a t x) y 0)
      ↔ x ∈ (diagStoneOp a).domain := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(-Complex.I) • y, fun n => ?_⟩
    have hcoord : HasDerivAt
        (fun t : ℝ =>
          Complex.exp (Complex.I * t * a n) * x n)
        (y n) 0 := by
      have hcomp :=
        ((diagStoneCoord n).restrictScalars
          ℝ).hasFDerivAt.comp_hasDerivAt 0 hy
      refine hcomp.congr_of_eventuallyEq ?_
      exact Eventually.of_forall fun t => by
        simp [diagStoneU_apply_coord]
    have hyn : y n = Complex.I * a n * x n :=
      hcoord.unique (diagStone_phase_hasDerivAt a n (x n))
    change (-Complex.I) * y n = (a n : ℂ) * x n
    rw [hyn]
    ring_nf
    simp [Complex.I_sq]
  · intro hx
    exact ⟨Complex.I • diagStoneOp a ⟨x, hx⟩,
      diagStoneU_hasDerivAt_zero a ⟨x, hx⟩⟩

/-- Orbit derivative at every time, on the domain:
`(d/dt) U(t) x = U(t) (i A x)`. -/
theorem diagStoneU_hasDerivAt (a : ℕ → ℝ)
    (x : (diagStoneOp a).domain) (t0 : ℝ) :
    HasDerivAt (fun t : ℝ => diagStoneU a t x.1)
      (diagStoneU a t0 (Complex.I • diagStoneOp a x))
      t0 := by
  have hfun : (fun t : ℝ => diagStoneU a t x.1)
      = fun t : ℝ =>
          diagStoneU a t0 (diagStoneU a (t - t0) x.1) := by
    funext t
    rw [← diagStoneU_add_apply]
    congr 2
    ring
  rw [hfun]
  have h := HasDerivAt.comp_sub_const t0 t0
    (by simpa using diagStoneU_hasDerivAt_zero a x)
  have h2 := ((diagStoneU a t0).restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt t0 h
  refine h2.congr_deriv ?_
  simp

/-- The eigenvalue sequence is recovered from the group:
`U_a = U_b` forces `a = b`. The Stone group determines
its generator's spectrum at this seat. -/
theorem diagStoneU_injective :
    Function.Injective diagStoneU := by
  intro a b hab
  funext n
  have hphase : ∀ t : ℝ,
      Complex.exp (Complex.I * t * a n)
        = Complex.exp (Complex.I * t * b n) := by
    intro t
    have h := congrFun (congrArg
      (fun U : ℝ → DiagStoneH →L[ℂ] DiagStoneH =>
        (U t (diagStoneBasis n) : ℕ → ℂ)) hab) n
    simpa [diagStoneU_apply_coord,
      diagStoneBasis_apply] using h
  have hderiv : Complex.I * a n * (1 : ℂ)
      = Complex.I * b n * (1 : ℂ) := by
    have ha := diagStone_phase_hasDerivAt a n 1
    have hb := diagStone_phase_hasDerivAt b n 1
    rw [show (fun t : ℝ =>
          Complex.exp (Complex.I * t * a n) * (1 : ℂ))
        = fun t : ℝ =>
          Complex.exp (Complex.I * t * b n) * (1 : ℂ)
        from funext fun t => by rw [hphase t]] at ha
    exact ha.unique hb
  have : (a n : ℂ) = (b n : ℂ) := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    simp only [mul_one] at hderiv
    exact mul_left_cancel₀ hI hderiv
  exact_mod_cast this


/-! ## Kills: the unbounded case is genuinely unbounded -/

/-- Kill: for unbounded `a`, `A` has no bounded
everywhere-defined extension. The basis vectors already
forbid it: `‖A eₙ‖ = |aₙ|`. -/
theorem diagStoneOp_no_bounded_extension (a : ℕ → ℝ)
    (ha : ∀ C : ℝ, ∃ n, C < |a n|) :
    ¬ ∃ B : DiagStoneH →L[ℂ] DiagStoneH,
      ∀ x : (diagStoneOp a).domain, B x.1
        = diagStoneOp a x := by
  rintro ⟨B, hB⟩
  obtain ⟨n, hn⟩ := ha ‖B‖
  have hnorm : ‖diagStoneOp a
        ⟨diagStoneBasis n, diagStoneOp_basis_mem a n⟩‖
      = |a n| := by
    rw [diagStoneOp_basis, norm_smul, diagStone_norm_basis,
      mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hle := B.le_opNorm (diagStoneBasis n)
  rw [hB ⟨diagStoneBasis n, diagStoneOp_basis_mem a n⟩,
    hnorm, diagStone_norm_basis, mul_one] at hle
  linarith

/-- Kill: for unbounded `a`, the Stone group has no
bounded generator: no bounded self-adjoint `B` with
`U(t) = spectralStoneU B t` for all `t`. A bounded
generator would make every orbit differentiable at `0`,
hence every vector lie in `D(A)`, hence `A = B` on
`D(A)` — the previous kill. -/
theorem diagStoneU_no_bounded_generator (a : ℕ → ℝ)
    (ha : ∀ C : ℝ, ∃ n, C < |a n|) :
    ¬ ∃ B : DiagStoneH →L[ℂ] DiagStoneH,
      IsSelfAdjoint B ∧ ∀ t : ℝ,
        diagStoneU a t = spectralStoneU B t := by
  rintro ⟨B, -, hU⟩
  refine diagStoneOp_no_bounded_extension a ha
    ⟨B, fun x => ?_⟩
  have hderiv_bounded : HasDerivAt
      (fun t : ℝ => diagStoneU a t x.1)
      (Complex.I • B x.1) 0 := by
    simp only [hU]
    exact spectralStoneU_orbit_hasDerivAt_zero x.1
  have hderiv_unbounded :=
    diagStoneU_hasDerivAt_zero a x
  have heq : Complex.I • B x.1
      = Complex.I • diagStoneOp a x :=
    hderiv_bounded.unique hderiv_unbounded
  have hcancel := congrArg (fun v => (-Complex.I) • v)
    heq
  simp only [smul_smul] at hcancel
  have hI : (-Complex.I) * Complex.I = 1 := by
    rw [neg_mul, Complex.I_mul_I, neg_neg]
  rw [hI, one_smul, one_smul] at hcancel
  exact hcancel

/-- Kill: for unbounded `a`, `t ↦ U(t)` is not continuous
in operator norm at `0`: phases `exp (i t aₙ) = -1` occur
at arbitrarily small `t > 0`. Strong continuity is the
correct topology for Stone's theorem, not a defect. -/
theorem diagStoneU_not_continuous_norm (a : ℕ → ℝ)
    (ha : ∀ C : ℝ, ∃ n, C < |a n|) :
    ¬ Continuous (diagStoneU a) := by
  intro hcont
  obtain ⟨δ, hδ, hδ'⟩ := (Metric.continuousAt_iff.mp
    (hcont.continuousAt (x := (0 : ℝ)))) 1 one_pos
  obtain ⟨n, hn⟩ := ha (Real.pi / δ)
  have han : a n ≠ 0 := by
    intro h
    rw [h] at hn
    simp at hn
    have hpi : 0 < Real.pi / δ :=
      div_pos Real.pi_pos hδ
    linarith
  set t := Real.pi / a n with ht
  have ht_dist : dist t 0 < δ := by
    rw [dist_zero_right, ht, Real.norm_eq_abs,
      abs_div, abs_of_pos Real.pi_pos]
    rw [div_lt_iff₀ (abs_pos.mpr han)]
    calc Real.pi = (Real.pi / δ) * δ := by
          field_simp
      _ < |a n| * δ :=
          mul_lt_mul_of_pos_right hn hδ
      _ = δ * |a n| := by ring
  have hdist := hδ' ht_dist
  rw [diagStoneU_zero, dist_eq_norm] at hdist
  have hphase : Complex.exp (Complex.I * t * a n)
      = -1 := by
    have hform : Complex.I * (t : ℂ) * (a n : ℂ)
        = Complex.I * Real.pi := by
      rw [ht]
      have han' : (a n : ℂ) ≠ 0 := by exact_mod_cast han
      push_cast
      field_simp
    rw [hform,
      show Complex.I * (Real.pi : ℂ)
          = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_pi_mul_I]
  have hnorm : ‖(diagStoneU a t - 1)
        (diagStoneBasis n)‖ = 2 := by
    have hU : diagStoneU a t (diagStoneBasis n)
        = -diagStoneBasis n := by
      rw [diagStoneU_basis, hphase]
      simp
    rw [sub_apply, hU]
    simp only [one_apply_eq_self]
    rw [show -diagStoneBasis n - diagStoneBasis n
          = (-2 : ℂ) • diagStoneBasis n by module,
      norm_smul, diagStone_norm_basis]
    norm_num
  have hle := (diagStoneU a t - 1).le_opNorm
    (diagStoneBasis n)
  rw [hnorm, diagStone_norm_basis, mul_one] at hle
  linarith

/-- A concrete vector in `D(A)` outside the finite-support
core, for every `a`: coordinates
`1 / ((1 + |aₙ|) 2ⁿ)`, all nonzero, with
`|aₙ xₙ| ≤ 2⁻ⁿ`. -/
noncomputable def diagStoneDomWitness (a : ℕ → ℝ) :
    DiagStoneH :=
  ⟨fun n => (((1 + |a n|) * 2 ^ n)⁻¹ : ℝ),
    by
      apply memℓp_gen
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
      rw [h2]
      refine Summable.of_nonneg_of_le
        (fun n => by rw [Real.rpow_two]; positivity)
        (fun n => ?_)
        (summable_geometric_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))
      rw [Real.rpow_two, Complex.norm_real,
        Real.norm_eq_abs]
      have hbound : |((1 + |a n|) * 2 ^ n)⁻¹|
          ≤ (1 / 2) ^ n := by
        rw [abs_of_pos (by positivity)]
        calc ((1 + |a n|) * 2 ^ n)⁻¹
            ≤ ((2 : ℝ) ^ n)⁻¹ :=
              inv_anti₀ (by positivity) (by
                have h := mul_le_mul_of_nonneg_right
                  (show (1 : ℝ) ≤ 1 + |a n| by
                    have := abs_nonneg (a n)
                    linarith)
                  (pow_pos (show (0 : ℝ) < 2 by
                    norm_num) n).le
                simp)
          _ = (1 / 2) ^ n := by
              rw [div_pow, one_pow, one_div]
      calc |((1 + |a n|) * 2 ^ n)⁻¹| ^ 2
          ≤ ((1 / 2) ^ n) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hbound 2
        _ = (1 / 4) ^ n := by
            rw [← pow_mul, mul_comm n 2, pow_mul]
            congr 1
            norm_num⟩

@[simp]
theorem diagStoneDomWitness_apply (a : ℕ → ℝ) (n : ℕ) :
    diagStoneDomWitness a n
      = (((1 + |a n|) * 2 ^ n)⁻¹ : ℝ) := rfl

theorem diagStoneDomWitness_mem_dom (a : ℕ → ℝ) :
    diagStoneDomWitness a ∈ (diagStoneOp a).domain := by
  rw [diagStoneOp_domain, diagStone_mem_dom_iff]
  refine Summable.of_nonneg_of_le
    (fun n => by positivity) (fun n => ?_)
    (summable_geometric_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))
  rw [diagStoneDomWitness_apply, norm_mul,
    Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have hbound : |a n| * |((1 + |a n|) * 2 ^ n)⁻¹|
      ≤ (1 / 2) ^ n := by
    rw [abs_inv, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 + |a n|),
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
    have h1 : |a n| ≤ 1 + |a n| := by linarith
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    calc |a n| * ((1 + |a n|) * 2 ^ n)⁻¹
        = (|a n| / (1 + |a n|)) * ((2 : ℝ) ^ n)⁻¹ := by
          field_simp
      _ ≤ 1 * ((2 : ℝ) ^ n)⁻¹ := by
          gcongr
          rw [div_le_one (by positivity)]
          exact h1
      _ = (1 / 2) ^ n := by
          rw [one_mul, div_pow, one_pow, one_div]
  calc (|a n| * |((1 + |a n|) * 2 ^ n)⁻¹|) ^ 2
      ≤ ((1 / 2) ^ n) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hbound 2
    _ = (1 / 4) ^ n := by
        rw [← pow_mul, mul_comm n 2, pow_mul]
        congr 1
        norm_num

theorem diagStoneDomWitness_not_finiteSupport
    (a : ℕ → ℝ) :
    diagStoneDomWitness a ∉ diagStoneFiniteSupport := by
  rintro ⟨s, hs⟩
  obtain ⟨n, hn⟩ := s.exists_notMem
  have hzero := hs n hn
  have hne : diagStoneDomWitness a n ≠ 0 := by
    rw [diagStoneDomWitness_apply]
    exact Complex.ofReal_ne_zero.mpr
      (inv_ne_zero (by positivity))
  exact hne hzero

/-- Kill: the finite-support core restriction is not
closed, for every `a`. Essential self-adjointness, not
self-adjointness on the core, is the correct statement. -/
theorem diagStoneOp_core_not_isClosed (a : ℕ → ℝ) :
    ¬ ((diagStoneOp a).domRestrict
        diagStoneFiniteSupport).IsClosed := by
  intro hclosed
  have hclosure := (diagStoneOp_hasCore a).closure_eq
  rw [stone_closed_closure_eq hclosed] at hclosure
  have hdom : (diagStoneOp a).domain
      = ((diagStoneOp a).domRestrict
          diagStoneFiniteSupport).domain :=
    congrArg LinearPMap.domain hclosure.symm
  have hwit := diagStoneDomWitness_mem_dom a
  rw [hdom] at hwit
  exact diagStoneDomWitness_not_finiteSupport a hwit.1

theorem diagStoneOp_core_not_isSelfAdjoint (a : ℕ → ℝ) :
    ¬ IsSelfAdjoint ((diagStoneOp a).domRestrict
        diagStoneFiniteSupport) :=
  fun h => diagStoneOp_core_not_isClosed a h.isClosed

/-! ## Capstone -/

/-- The unbounded Stone seat pin, packaged: for an
unbounded eigenvalue sequence, the diagonal operator is
self-adjoint with finite-support core, its spectral group
is a strongly continuous unitary group whose
differentiability domain at `0` is exactly `D(A)`, the
bounded cfc truncations converge strongly to it, and the
kills hold: no bounded extension, no bounded generator,
no operator-norm continuity, core not closed. NO CLAIM,
dials 1/4, moved 0. -/
theorem diagStone_unbounded_stone_pin (a : ℕ → ℝ)
    (ha : ∀ C : ℝ, ∃ n, C < |a n|) :
    IsSelfAdjoint (diagStoneOp a)
    ∧ (diagStoneOp a).HasCore diagStoneFiniteSupport
    ∧ ((diagStoneOp a).domRestrict
          diagStoneFiniteSupport).closure
        = ((diagStoneOp a).domRestrict
            diagStoneFiniteSupport)†
    ∧ (∀ t : ℝ, diagStoneU a t
        ∈ unitary (DiagStoneH →L[ℂ] DiagStoneH))
    ∧ (∀ s t : ℝ, diagStoneU a (s + t)
        = diagStoneU a s * diagStoneU a t)
    ∧ (∀ x : DiagStoneH,
        Continuous fun t : ℝ => diagStoneU a t x)
    ∧ (∀ x : DiagStoneH,
        (∃ y : DiagStoneH,
          HasDerivAt (fun t : ℝ => diagStoneU a t x)
            y 0)
          ↔ x ∈ (diagStoneOp a).domain)
    ∧ (∀ (t : ℝ) (x : DiagStoneH),
        Tendsto (fun N : ℕ =>
            spectralStoneU (diagStoneTrunc a N) t x)
          atTop (𝓝 (diagStoneU a t x)))
    ∧ (¬ ∃ B : DiagStoneH →L[ℂ] DiagStoneH,
        ∀ x : (diagStoneOp a).domain, B x.1
          = diagStoneOp a x)
    ∧ (¬ ∃ B : DiagStoneH →L[ℂ] DiagStoneH,
        IsSelfAdjoint B ∧ ∀ t : ℝ,
          diagStoneU a t = spectralStoneU B t)
    ∧ ¬ Continuous (diagStoneU a)
    ∧ ¬ ((diagStoneOp a).domRestrict
          diagStoneFiniteSupport).IsClosed :=
  ⟨diagStoneOp_isSelfAdjoint a,
    diagStoneOp_hasCore a,
    diagStoneOp_core_essential_self_adjoint a,
    diagStoneU_mem_unitary a,
    diagStoneU_add a,
    diagStoneU_continuous_apply a,
    diagStoneU_hasDerivAt_zero_iff a,
    diagStoneTrunc_spectralStoneU_tendsto a,
    diagStoneOp_no_bounded_extension a ha,
    diagStoneU_no_bounded_generator a ha,
    diagStoneU_not_continuous_norm a ha,
    diagStoneOp_core_not_isClosed a⟩

end ThetLogos
