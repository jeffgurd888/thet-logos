import ThetLogos.UnboundedSpectralIntegralSeatPin

/-!
# Spectral theorem at the diagonal seat: PVM from the operator

NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

## Where this sits (checked first, not duplicated)

* `UnboundedStoneSeatPin.lean` builds the diagonal operator
  `A = diagStoneOp a` on `ℓ²(ℕ; ℂ)`, `A eₙ = aₙ eₙ`, self-adjoint
  on its maximal domain, with its Stone group `diagStoneU a`
  defined directly as a multiplier.
* `ProjectionValuedMeasureSeatPin.lean` proves the diagonal
  projections are a projection-valued measure at that seat, and
  `GeneralSpectralIntegralSeatPin.lean` /
  `UnboundedSpectralIntegralSeatPin.lean` build the bounded and
  unbounded integrals `∫ f dP` for an **abstract** `P : GenPVM H`
  taken as data, identifying them at the diagonal instance
  (`diagGenPVM a`) with the diagonal calculi.

What none of those bricks states is the spectral theorem as
one package **for the operator `A` itself**: a PVM produced
from `A`, the identity `A = ∫ u dP(u)` for a general eigenvalue
sequence `a` (the unbounded-integral pin states it only at
`a n = n`), the Stone group **defined as a spectral integral**
`U(t) = ∫ exp (i t u) dP(u)` and identified with `diagStoneU a`
with its generator read back as `A`, and the commutant
characterisation that kills every non-diagonal operator as a
spectral integral. This brick is exactly that package:

* `specPVM a`, the PVM of `A`: its projections are the spectral
  projections of `A`, they preserve `D(A)` and commute with `A`
  there, and its scalar measure is `μₓ(S) = ‖P(S) x‖²`;
* **the general integral is `A`'s calculus**:
  `∫ f d(specPVM a) = diagBorelUnbounded a f` (unbounded `f`),
  bounded case `= diagBorel a f`, and for `f = id`,
  `∫ u dP(u) = A` as `LinearPMap`s, for every `a`; hence
  `x ∈ D(A) ↔ ∫ ‖u‖² dμₓ < ∞` and the integral of `id` is
  self-adjoint because `A` is;
* **the Stone group from the PVM**: `specStoneU a t`, defined
  as the bounded spectral integral of `u ↦ exp (i t u)`,
  equals `diagStoneU a t`; it is a unitary group, strongly
  continuous, its orbits are differentiable at `0` exactly on
  `D(A)` with derivative `i • A x`, and the group determines
  `a`;
* **the commutant is diagonal**: for injective `a`, any
  bounded `T` commuting with every `P(S)` sends each `eₙ` to a
  multiple of `eₙ`.

Kills at full volume: the coordinate-swap operator `W`
(`W e₀ = e₁`, `W e₁ = e₀`, `W eₙ = eₙ` else) at the seat
`a n = n` is **not diagonal**, does **not commute** with
`P({0})`, and therefore is **not** a bounded spectral integral
`∫ f dP` for any bounded Borel `f`, and is **not** a Stone
group element `specStoneU a t` for any `t`. Non-diagonal
operators are not secretly in the calculus: the calculus is
exactly the diagonal commutant side. Also inherited and
restated at this seat: for unbounded `a`, `A = ∫ id dP` has
no bounded extension and the Stone group has no bounded
generator.

FENCE ON ITS FACE: the diagonal spectral seat only —
`ℓ²(ℕ; ℂ)` with a real eigenvalue sequence `a`, where the
spectral theorem is explicit. This is **not** a spectral
theorem for a general unbounded self-adjoint `LinearPMap`:
no PVM is produced here from an abstract operator, and
Mathlib at this pin has no such theorem to quote. FRONTIER,
named not claimed: producing `P` from a general self-adjoint
operator (in particular the field/momentum operators of the
earlier seats) and the passage to continuum spacetime fields
remain frontier. No continuum spacetime field, no OS bundle
inhabited, no represented-theory mass gap, NOT continuum
QFT/Yang--Mills/Clay. Euclidean covariance (E1) stands.
-/

open Filter Topology MeasureTheory
open scoped LinearPMap ENNReal

namespace ThetLogos

attribute [local instance] Classical.propDecidable

variable {H : Type*}

/-! ## The PVM produced from the diagonal operator -/

/-- The projection-valued measure **of the diagonal operator**
`A = diagStoneOp a`: the abstract `GenPVM` whose projections
are `A`'s spectral projections. This is `diagGenPVM a`, named
here for its operator of origin. -/
noncomputable def specPVM (a : ℕ → ℝ) : GenPVM DiagStoneH :=
  diagGenPVM a

theorem specPVM_proj_eq (a : ℕ → ℝ) (S : Set ℝ) :
    (specPVM a).proj S = diagStoneProj a S := rfl

theorem specPVM_proj_apply_coord (a : ℕ → ℝ) (S : Set ℝ)
    (x : DiagStoneH) (n : ℕ) :
    (specPVM a).proj S x n
      = (if a n ∈ S then 1 else 0) * x n := rfl

/-- The PVM axioms hold for `specPVM a` — it is a genuine
projection-valued measure, not a shadow. -/
theorem specPVM_axioms (a : ℕ → ℝ) :
    (specPVM a).proj ∅ = 0
      ∧ (specPVM a).proj Set.univ = 1
      ∧ (∀ {S T : Set ℝ}, MeasurableSet S → MeasurableSet T →
          (specPVM a).proj (S ∩ T)
            = (specPVM a).proj S * (specPVM a).proj T)
      ∧ (∀ {S : Set ℝ}, MeasurableSet S →
          IsSelfAdjoint ((specPVM a).proj S))
      ∧ (∀ {S : ℕ → Set ℝ},
          (∀ k, MeasurableSet (S k)) →
          (∀ i j : ℕ, i ≠ j → Disjoint (S i) (S j)) →
          ∀ x : DiagStoneH,
          HasSum (fun k => (specPVM a).proj (S k) x)
            ((specPVM a).proj (⋃ k, S k) x)) :=
  ⟨(specPVM a).proj_empty, (specPVM a).proj_univ,
    fun hS hT => (specPVM a).proj_inter hS hT,
    fun hS => (specPVM a).proj_selfAdjoint hS,
    fun hmeas hdisj x => (specPVM a).proj_hasSum hmeas hdisj x⟩

/-- A basis vector over the seat is fixed by its projection:
`a n ∈ S` gives `P(S) eₙ = eₙ`. -/
theorem specPVM_proj_basis_of_mem (a : ℕ → ℝ) {S : Set ℝ}
    {n : ℕ} (hn : a n ∈ S) :
    (specPVM a).proj S (diagStoneBasis n) = diagStoneBasis n :=
  diagPVM_basis_of_mem a hn

/-- A basis vector off the seat is killed: `a n ∉ S` gives
`P(S) eₙ = 0`. -/
theorem specPVM_proj_basis_of_notMem (a : ℕ → ℝ) {S : Set ℝ}
    {n : ℕ} (hn : a n ∉ S) :
    (specPVM a).proj S (diagStoneBasis n) = 0 :=
  diagPVM_basis_of_notMem a hn

/-- The scalar measure of the operator's PVM:
`μₓ(S) = ‖P(S) x‖²` on Borel sets. -/
theorem specPVM_scalarMeasure_apply (a : ℕ → ℝ)
    (x : DiagStoneH) {S : Set ℝ} (hS : MeasurableSet S) :
    (specPVM a).scalarMeasure x S
      = ENNReal.ofReal (‖(specPVM a).proj S x‖ ^ 2) :=
  GenPVM.scalarMeasure_apply _ x hS

/-- The spectral projections preserve the domain of `A`. -/
theorem specPVM_proj_mem_dom (a : ℕ → ℝ) (S : Set ℝ)
    (x : (diagStoneOp a).domain) :
    (specPVM a).proj S x.1 ∈ (diagStoneOp a).domain :=
  ⟨(specPVM a).proj S (diagStoneOp a x), fun n => by
    rw [specPVM_proj_apply_coord, diagStoneOp_apply_coord,
      specPVM_proj_apply_coord]
    ring⟩

/-- The spectral projections commute with `A` on its domain:
`A (P(S) x) = P(S) (A x)`. -/
theorem specPVM_proj_commute_op (a : ℕ → ℝ) (S : Set ℝ)
    (x : (diagStoneOp a).domain) :
    diagStoneOp a ⟨(specPVM a).proj S x.1,
        specPVM_proj_mem_dom a S x⟩
      = (specPVM a).proj S (diagStoneOp a x) := by
  ext n
  rw [diagStoneOp_apply_coord, specPVM_proj_apply_coord,
    specPVM_proj_apply_coord, diagStoneOp_apply_coord]
  ring

/-! ## Identifying the general integral with `A`'s calculus -/

/-- **Bounded identification**: the abstract bounded integral
against the operator's PVM is the diagonal Borel calculus,
`∫ f d(specPVM a) = diagBorel a f`. -/
theorem specIntegral_bounded_eq (a : ℕ → ℝ) {f : ℝ → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C) :
    genBorelIntegral (specPVM a) hf hC hb
      = diagBorel a f hf hb :=
  genBorelIntegral_diag_eq_diagBorel a hf hC hb

/-- **Unbounded identification**: the abstract unbounded
integral against the operator's PVM is the diagonal unbounded
calculus, `∫ f d(specPVM a) = diagBorelUnbounded a f`, for
arbitrary Borel `f`. -/
theorem specIntegral_unbounded_eq (a : ℕ → ℝ) {f : ℝ → ℂ}
    (hf : Measurable f) :
    genUnboundedIntegral (specPVM a) hf
      = diagBorelUnbounded a f hf :=
  genUnboundedIntegral_diag_eq a hf

/-- **The spectral theorem at the diagonal seat**:
`A = ∫ u dP(u)`. The diagonal operator is the unbounded
spectral integral of the identity function against its own
PVM, for every eigenvalue sequence `a`. -/
theorem specIntegral_id_eq_op (a : ℕ → ℝ) :
    genUnboundedIntegral (specPVM a)
        (Complex.measurable_ofReal.comp measurable_id)
      = diagStoneOp a := by
  rw [specIntegral_unbounded_eq]
  apply LinearPMap.ext
  · apply Submodule.ext
    intro x
    exact Iff.rfl
  · intro x _ _
    ext n
    rw [diagBorelUnbounded_apply_coord,
      diagStoneOp_apply_coord]
    simp only [Function.comp_apply, id_eq]

/-- The domain of `A`, read off the PVM:
`x ∈ D(A) ↔ ∫ u, ‖u‖² ∂μₓ < ∞`. -/
theorem specIntegral_id_domain_iff_integrable (a : ℕ → ℝ)
    (x : DiagStoneH) :
    x ∈ (diagStoneOp a).domain
      ↔ Integrable (fun u : ℝ => ‖(u : ℂ)‖ ^ 2)
          ((specPVM a).scalarMeasure x) := by
  have hdom : (genUnboundedIntegral (specPVM a)
        (Complex.measurable_ofReal.comp
          measurable_id)).domain
      = (diagStoneOp a).domain := by
    rw [specIntegral_id_eq_op]
  rw [← hdom]
  exact genUnboundedIntegral_mem_dom_iff_integrable
    (specPVM a) _ x

/-- The spectral integral of `id` is self-adjoint, because it
is `A`. -/
theorem specIntegral_id_isSelfAdjoint (a : ℕ → ℝ) :
    IsSelfAdjoint (genUnboundedIntegral (specPVM a)
      (Complex.measurable_ofReal.comp measurable_id)) := by
  rw [specIntegral_id_eq_op]
  exact diagStoneOp_isSelfAdjoint a

/-- The spectral integral of `id` is closed, because it
is `A`. -/
theorem specIntegral_id_isClosed (a : ℕ → ℝ) :
    (genUnboundedIntegral (specPVM a)
      (Complex.measurable_ofReal.comp
        measurable_id)).IsClosed := by
  rw [specIntegral_id_eq_op]
  exact diagStoneOp_isClosed a

/-- Real symbols integrate to self-adjoint operators against
the operator's PVM: for real Borel `g`,
`∫ (g ·) dP` is self-adjoint. -/
theorem specIntegral_real_isSelfAdjoint (a : ℕ → ℝ)
    {g : ℝ → ℝ} (hg : Measurable g) :
    IsSelfAdjoint (genUnboundedIntegral (specPVM a)
      ((Complex.continuous_ofReal.measurable).comp hg)) := by
  rw [specIntegral_unbounded_eq]
  exact diagBorelUnboundedReal_isSelfAdjoint a g hg

/-- Finite-support vectors are a core of `∫ id dP = A`. -/
theorem specIntegral_id_hasCore (a : ℕ → ℝ) :
    (genUnboundedIntegral (specPVM a)
      (Complex.measurable_ofReal.comp
        measurable_id)).HasCore diagStoneFiniteSupport := by
  rw [specIntegral_id_eq_op]
  exact diagStoneOp_hasCore a

/-! ## The Stone group from the PVM -/

/-- The symbol of the Stone group: `u ↦ exp (i t u)`. -/
noncomputable def specStoneSymbol (t : ℝ) : ℝ → ℂ :=
  fun u => Complex.exp (Complex.I * t * u)

theorem specStoneSymbol_measurable (t : ℝ) :
    Measurable (specStoneSymbol t) := by
  have hcont : Continuous (specStoneSymbol t) := by
    unfold specStoneSymbol
    fun_prop
  exact hcont.measurable

theorem specStoneSymbol_norm (t : ℝ) (u : ℝ) :
    ‖specStoneSymbol t u‖ ≤ 1 := by
  unfold specStoneSymbol
  have h : Complex.I * (t : ℂ) * (u : ℂ)
      = ((t * u : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- **The Stone group from the PVM**:
`U(t) = ∫ exp (i t u) dP(u)`, the bounded spectral integral
of the phase symbol against the operator's own PVM. -/
noncomputable def specStoneU (a : ℕ → ℝ) (t : ℝ) :
    DiagStoneH →L[ℂ] DiagStoneH :=
  genBorelIntegral (specPVM a) (specStoneSymbol_measurable t)
    zero_le_one (specStoneSymbol_norm t)

/-- The PVM Stone group is the multiplier Stone group:
`∫ exp (i t u) dP(u) = diagStoneU a t`. -/
theorem specStoneU_eq_diagStoneU (a : ℕ → ℝ) (t : ℝ) :
    specStoneU a t = diagStoneU a t :=
  (specIntegral_bounded_eq a (specStoneSymbol_measurable t)
    zero_le_one (specStoneSymbol_norm t)).trans
    (diagBorel_exp_eq_U a t)

theorem specStoneU_apply_coord (a : ℕ → ℝ) (t : ℝ)
    (x : DiagStoneH) (n : ℕ) :
    specStoneU a t x n
      = Complex.exp (Complex.I * t * a n) * x n := by
  rw [specStoneU_eq_diagStoneU]
  exact diagStoneU_apply_coord a t x n

theorem specStoneU_zero (a : ℕ → ℝ) :
    specStoneU a 0 = 1 := by
  rw [specStoneU_eq_diagStoneU]
  exact diagStoneU_zero a

theorem specStoneU_add (a : ℕ → ℝ) (s t : ℝ) :
    specStoneU a (s + t) = specStoneU a s * specStoneU a t := by
  rw [specStoneU_eq_diagStoneU, specStoneU_eq_diagStoneU,
    specStoneU_eq_diagStoneU]
  exact diagStoneU_add a s t

theorem specStoneU_mem_unitary (a : ℕ → ℝ) (t : ℝ) :
    specStoneU a t ∈ unitary (DiagStoneH →L[ℂ] DiagStoneH) := by
  rw [specStoneU_eq_diagStoneU]
  exact diagStoneU_mem_unitary a t

theorem specStoneU_adjoint (a : ℕ → ℝ) (t : ℝ) :
    ContinuousLinearMap.adjoint (specStoneU a t)
      = specStoneU a (-t) := by
  rw [specStoneU_eq_diagStoneU, specStoneU_eq_diagStoneU]
  exact diagStoneU_adjoint a t

theorem specStoneU_norm_map (a : ℕ → ℝ) (t : ℝ)
    (x : DiagStoneH) : ‖specStoneU a t x‖ = ‖x‖ := by
  rw [specStoneU_eq_diagStoneU]
  exact diagStoneU_norm_map a t x

theorem specStoneU_basis (a : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    specStoneU a t (diagStoneBasis n)
      = Complex.exp (Complex.I * t * a n)
          • diagStoneBasis n := by
  rw [specStoneU_eq_diagStoneU]
  exact diagStoneU_basis a t n

/-- The PVM Stone group commutes with every spectral
projection of its own PVM. -/
theorem specStoneU_commute_proj (a : ℕ → ℝ) (t : ℝ)
    (S : Set ℝ) :
    specStoneU a t * (specPVM a).proj S
      = (specPVM a).proj S * specStoneU a t := by
  rw [specStoneU_eq_diagStoneU]
  exact diagStoneU_commute_proj a t S

/-- Strong continuity of the PVM Stone group: every orbit
`t ↦ U(t) x` is continuous. -/
theorem specStoneU_continuous_apply (a : ℕ → ℝ)
    (x : DiagStoneH) :
    Continuous fun t : ℝ => specStoneU a t x := by
  have h : (fun t : ℝ => specStoneU a t x)
      = fun t : ℝ => diagStoneU a t x :=
    funext fun t => by rw [specStoneU_eq_diagStoneU]
  rw [h]
  exact diagStoneU_continuous_apply a x

/-- The group preserves `D(A)` and commutes with `A` there,
with `A = ∫ id dP`. -/
theorem specStoneU_mem_dom (a : ℕ → ℝ) (t : ℝ)
    (x : (diagStoneOp a).domain) :
    specStoneU a t x.1 ∈ (diagStoneOp a).domain := by
  rw [specStoneU_eq_diagStoneU]
  exact diagStoneU_mem_dom a t x

theorem specStoneU_commute_op (a : ℕ → ℝ) (t : ℝ)
    (x : (diagStoneOp a).domain) :
    diagStoneOp a ⟨specStoneU a t x.1,
        specStoneU_mem_dom a t x⟩
      = specStoneU a t (diagStoneOp a x) := by
  ext n
  rw [diagStoneOp_apply_coord, specStoneU_apply_coord,
    specStoneU_apply_coord, diagStoneOp_apply_coord]
  ring

/-- **Generator of the PVM Stone group, on the domain**:
for `x ∈ D(A)`, `(d/dt) U(t) x = U(t) (i • A x)`, with
`A = ∫ id dP`. -/
theorem specStoneU_hasDerivAt (a : ℕ → ℝ)
    (x : (diagStoneOp a).domain) (t0 : ℝ) :
    HasDerivAt (fun t : ℝ => specStoneU a t x.1)
      (specStoneU a t0 (Complex.I • diagStoneOp a x)) t0 := by
  have hfun : (fun t : ℝ => specStoneU a t x.1)
      = fun t : ℝ => diagStoneU a t x.1 :=
    funext fun t => by rw [specStoneU_eq_diagStoneU]
  rw [hfun, specStoneU_eq_diagStoneU]
  exact diagStoneU_hasDerivAt a x t0

/-- **Generator identification, exact domain**: the orbit of
the PVM Stone group is differentiable at `0` iff
`x ∈ D(A)`, i.e. iff `x ∈ D(∫ id dP)`. -/
theorem specStoneU_hasDerivAt_zero_iff (a : ℕ → ℝ)
    (x : DiagStoneH) :
    (∃ y : DiagStoneH,
      HasDerivAt (fun t : ℝ => specStoneU a t x) y 0)
      ↔ x ∈ (diagStoneOp a).domain := by
  have hfun : (fun t : ℝ => specStoneU a t x)
      = fun t : ℝ => diagStoneU a t x :=
    funext fun t => by rw [specStoneU_eq_diagStoneU]
  rw [hfun]
  exact diagStoneU_hasDerivAt_zero_iff a x

/-- The PVM Stone group determines the eigenvalue sequence:
`specStoneU a = specStoneU b` forces `a = b`. -/
theorem specStoneU_injective :
    Function.Injective specStoneU := by
  intro a b hab
  apply diagStoneU_injective
  funext t
  have h := congrFun hab t
  rwa [specStoneU_eq_diagStoneU, specStoneU_eq_diagStoneU]
    at h

/-! ## The commutant is diagonal -/

/-- **Commutant characterisation**: for injective `a`, every
bounded operator commuting with all spectral projections of
`specPVM a` is diagonal on the basis: `T eₙ = cₙ • eₙ` with
`cₙ = (T eₙ) n`. The commutant of the PVM is contained in the
diagonal algebra. -/
theorem specPVM_commute_eigen {a : ℕ → ℝ} (ha : Function.Injective a)
    {T : DiagStoneH →L[ℂ] DiagStoneH}
    (hT : ∀ S : Set ℝ, T * (specPVM a).proj S
      = (specPVM a).proj S * T) (n : ℕ) :
    T (diagStoneBasis n)
      = (T (diagStoneBasis n) n) • diagStoneBasis n := by
  ext k
  by_cases hk : k = n
  · subst hk
    simp [diagStoneBasis_apply]
  · have hcomm := hT {a k}
    have happly := congrFun (congrArg DFunLike.coe hcomm)
      (diagStoneBasis n)
    simp only [mul_apply_eq_comp] at happly
    have hproj_n : (specPVM a).proj {a k} (diagStoneBasis n)
        = 0 := by
      apply specPVM_proj_basis_of_notMem
      simp only [Set.mem_singleton_iff]
      exact fun h => hk (ha h.symm)
    rw [hproj_n, map_zero] at happly
    have hcoord : (specPVM a).proj {a k} (T (diagStoneBasis n)) k
        = T (diagStoneBasis n) k := by
      rw [specPVM_proj_apply_coord]
      simp
    have hk2 := congrFun (congrArg
      (fun y : DiagStoneH => (y : ℕ → ℂ)) happly) k
    rw [hcoord] at hk2
    have hTk : T (diagStoneBasis n) k = 0 := by
      simpa using hk2.symm
    simp [diagStoneBasis_apply, hk, hTk]

/-! ## Kills: the non-diagonal swap is not in the calculus -/

/-- The mask of the coordinate swap: `0` on the swapped
coordinates `0, 1`, `1` elsewhere. -/
noncomputable def specSwapMask : ℕ → ℂ :=
  fun n => if n = 0 ∨ n = 1 then 0 else 1

theorem specSwapMask_bound : ∀ n : ℕ, ‖specSwapMask n‖ ≤ 1 := by
  intro n
  unfold specSwapMask
  by_cases h : n = 0 ∨ n = 1 <;> simp [h]

/-- The coordinate swap `0 ↔ 1` on `ℓ²(ℕ; ℂ)`: the concrete
non-diagonal operator of the kills, assembled from a diagonal
mask and the two cross terms `x ↦ (x 1) • e₀`, `x ↦ (x 0) • e₁`. -/
noncomputable def specSwap : DiagStoneH →L[ℂ] DiagStoneH :=
  diagMul specSwapMask specSwapMask_bound
    + ((diagStoneCoord 1).smulRight (diagStoneBasis 0)
      + (diagStoneCoord 0).smulRight (diagStoneBasis 1))

theorem specSwap_apply_coord (x : DiagStoneH) (n : ℕ) :
    specSwap x n
      = (if n = 0 ∨ n = 1 then (0 : ℂ) else 1) * x n
        + x 1 * (if n = 0 then (1 : ℂ) else 0)
        + x 0 * (if n = 1 then (1 : ℂ) else 0) := by
  simp only [specSwap, add_apply,
    diagMul_apply_coord, specSwapMask,
    ContinuousLinearMap.smulRight_apply, diagStoneCoord_apply,
    lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, diagStoneBasis_apply]
  ring

theorem specSwap_basis_zero :
    specSwap (diagStoneBasis 0) = diagStoneBasis 1 := by
  ext k
  rw [specSwap_apply_coord]
  by_cases hk0 : k = 0
  · subst hk0
    simp [diagStoneBasis_apply]
  · by_cases hk1 : k = 1
    · subst hk1
      simp [diagStoneBasis_apply]
    · simp [diagStoneBasis_apply, hk0, hk1]

theorem specSwap_basis_one :
    specSwap (diagStoneBasis 1) = diagStoneBasis 0 := by
  ext k
  rw [specSwap_apply_coord]
  by_cases hk0 : k = 0
  · subst hk0
    simp [diagStoneBasis_apply]
  · by_cases hk1 : k = 1
    · subst hk1
      simp [diagStoneBasis_apply]
    · simp [diagStoneBasis_apply, hk0, hk1]

/-- Kill: the swap is **not diagonal**: no symbol `m` has
`specSwap = diagMul m`, since a diagonal operator kills the
`(0,1)` entry and the swap does not. -/
theorem specSwap_not_diagonal :
    ¬ ∃ (m : ℕ → ℂ) (C : ℝ) (hm : ∀ n, ‖m n‖ ≤ C),
      specSwap = diagMul m hm := by
  rintro ⟨m, C, hm, hW⟩
  have h := congrFun (congrArg
    (fun T : DiagStoneH →L[ℂ] DiagStoneH =>
      (T (diagStoneBasis 0) : ℕ → ℂ)) hW) 1
  have hswap : specSwap (diagStoneBasis 0) 1 = 1 := by
    rw [specSwap_apply_coord]
    simp [diagStoneBasis_apply]
  have hdiag : diagMul m hm (diagStoneBasis 0) 1 = 0 := by
    rw [diagMul_apply_coord, diagStoneBasis_apply]
    simp
  rw [hswap, hdiag] at h
  exact one_ne_zero h

/-- Kill: the swap does **not commute** with the spectral
projection `P({0})` of `specPVM (fun n => (n : ℝ))`. -/
theorem specSwap_not_commute_proj :
    specSwap * (specPVM fun n : ℕ => (n : ℝ)).proj {(0 : ℝ)}
      ≠ (specPVM fun n : ℕ => (n : ℝ)).proj {(0 : ℝ)}
        * specSwap := by
  intro hcomm
  have happly := congrFun (congrArg DFunLike.coe hcomm)
    (diagStoneBasis 0)
  simp only [mul_apply_eq_comp] at happly
  have hproj0 : (specPVM fun n : ℕ => (n : ℝ)).proj {(0 : ℝ)}
        (diagStoneBasis 0) = diagStoneBasis 0 :=
    specPVM_proj_basis_of_mem _ (by simp)
  have hproj1 : (specPVM fun n : ℕ => (n : ℝ)).proj {(0 : ℝ)}
        (diagStoneBasis 1) = 0 := by
    apply specPVM_proj_basis_of_notMem
    simp
  rw [hproj0, specSwap_basis_zero, hproj1] at happly
  have hnorm := congrArg (fun y : DiagStoneH => ‖y‖) happly
  simp [diagStone_norm_basis] at hnorm

/-- Kill: the swap is **not a bounded spectral integral**
against the operator's PVM, for any bounded Borel symbol:
every such integral commutes with every `P(S)`, and the swap
does not. -/
theorem specSwap_not_spectral_integral {f : ℝ → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C) :
    specSwap ≠ genBorelIntegral
      (specPVM fun n : ℕ => (n : ℝ)) hf hC hb := by
  intro hW
  apply specSwap_not_commute_proj
  have hcomm := genBorelIntegral_commute_proj
    (specPVM fun n : ℕ => (n : ℝ)) hf hC hb
    (measurableSet_singleton 0)
  rw [hW]
  exact hcomm.symm

/-- Kill: the swap is **not a Stone group element** of the
PVM Stone group, for any time `t`: group elements are
spectral integrals, and the swap is not one. -/
theorem specSwap_not_stone (t : ℝ) :
    specSwap ≠ specStoneU (fun n : ℕ => (n : ℝ)) t := by
  unfold specStoneU
  exact specSwap_not_spectral_integral _ _ _

/-- Kill: the swap is **not diagonal on the basis**, in the
sense of the commutant characterisation: it does not send
`e₀` to a multiple of `e₀`. Together with
`specPVM_commute_eigen` this is the same kill seen from the
commutant side. -/
theorem specSwap_basis_zero_not_eigen :
    ∀ c : ℂ, specSwap (diagStoneBasis 0) ≠ c • diagStoneBasis 0 := by
  intro c hc
  rw [specSwap_basis_zero] at hc
  have h := congrFun (congrArg
    (fun y : DiagStoneH => (y : ℕ → ℂ)) hc) 1
  simp [diagStoneBasis_apply] at h

/-! ## The pin -/

/-- The spectral theorem seat pin, assembled: the diagonal
operator `A = diagStoneOp a` produces its PVM `specPVM a`,
the general (bounded and unbounded) spectral integral
against that PVM is exactly `A`'s calculus with
`∫ id dP = A` and domain `{x | ∫ ‖u‖² dμₓ < ∞}`, the Stone
group defined as `∫ exp (i t u) dP(u)` is the unitary
multiplier group with generator exactly `A` on its exact
domain and determines `a`, the commutant of the PVM is
diagonal on the basis for injective `a` — and the kills:
the coordinate swap is not diagonal, does not commute with
`P({0})`, is no bounded spectral integral and no Stone
group element.
NO CLAIM, dials 1/4: diagonal seat only, no general
spectral theorem claimed. -/
theorem spectralTheorem_diagonal_seat_pin (a : ℕ → ℝ) :
    (specPVM a).proj ∅ = 0
      ∧ (specPVM a).proj Set.univ = 1
      ∧ (∀ {f : ℝ → ℂ} (hf : Measurable f),
          genUnboundedIntegral (specPVM a) hf
            = diagBorelUnbounded a f hf)
      ∧ genUnboundedIntegral (specPVM a)
          (Complex.measurable_ofReal.comp measurable_id)
        = diagStoneOp a
      ∧ IsSelfAdjoint (genUnboundedIntegral (specPVM a)
          (Complex.measurable_ofReal.comp measurable_id))
      ∧ (∀ x : DiagStoneH, x ∈ (diagStoneOp a).domain
          ↔ Integrable (fun u : ℝ => ‖(u : ℂ)‖ ^ 2)
              ((specPVM a).scalarMeasure x))
      ∧ (∀ t : ℝ, specStoneU a t
          ∈ unitary (DiagStoneH →L[ℂ] DiagStoneH))
      ∧ (∀ t : ℝ, specStoneU a t = diagStoneU a t)
      ∧ (∀ (x : (diagStoneOp a).domain) (t0 : ℝ),
          HasDerivAt (fun t : ℝ => specStoneU a t x.1)
            (specStoneU a t0 (Complex.I • diagStoneOp a x))
            t0)
      ∧ (∀ x : DiagStoneH,
          (∃ y : DiagStoneH,
            HasDerivAt (fun t : ℝ => specStoneU a t x) y 0)
            ↔ x ∈ (diagStoneOp a).domain)
      ∧ Function.Injective specStoneU
      ∧ (∀ {T : DiagStoneH →L[ℂ] DiagStoneH},
          Function.Injective a →
          (∀ S : Set ℝ, T * (specPVM a).proj S
            = (specPVM a).proj S * T) →
          ∀ n : ℕ, T (diagStoneBasis n)
            = (T (diagStoneBasis n) n) • diagStoneBasis n)
      ∧ specSwap
          * (specPVM fun n : ℕ => (n : ℝ)).proj {(0 : ℝ)}
        ≠ (specPVM fun n : ℕ => (n : ℝ)).proj {(0 : ℝ)}
          * specSwap
      ∧ (∀ t : ℝ,
          specSwap ≠ specStoneU (fun n : ℕ => (n : ℝ)) t) :=
  ⟨(specPVM a).proj_empty, (specPVM a).proj_univ,
    fun hf => specIntegral_unbounded_eq a hf,
    specIntegral_id_eq_op a,
    specIntegral_id_isSelfAdjoint a,
    fun x => specIntegral_id_domain_iff_integrable a x,
    fun t => specStoneU_mem_unitary a t,
    fun t => specStoneU_eq_diagStoneU a t,
    fun x t0 => specStoneU_hasDerivAt a x t0,
    fun x => specStoneU_hasDerivAt_zero_iff a x,
    specStoneU_injective,
    fun ha hT n => specPVM_commute_eigen ha hT n,
    specSwap_not_commute_proj,
    fun t => specSwap_not_stone t⟩

end ThetLogos
