import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Extend
import ThetLogos.ComplexOSQuotientSeatPin

/-!
# InfiniteOSCompletionSeatPin — pre-Hilbert RP quotient completion

Census at lane start: 21,162 strict / 1,017 modules.
NO CLAIM, dials 1/4, moved 0. Zero sorry.
Parent integration owns any census/root update.

`ComplexOSQuotientSeatPin` built the complex RP quotient form
and named infinite-dimensional completion as FRONTIER: at
finite level the quotient is already complete, and that
shortcut does not survive. `LatticeSliceOperator` completed
one specific lattice quotient. This brick is the abstract
seat between them, for an arbitrary RP quotient / arbitrary
pre-Hilbert space, in finite and infinite form:

* RP quotient as pre-Hilbert space. The quotient form of
  `OSComplexRPForm` is packaged, on a type synonym (so no
  pre-existing quotient norm can diamond against it), as an
  `InnerProductSpace.Core`: the norm is
  `‖a‖ = √(re (quotientForm a a))`, definiteness is exactly
  quotienting by the radical. No completeness is assumed or
  proved for the quotient in general.
* Cauchy completion, abstract pieces. For any complex
  pre-Hilbert space `E` (normed, inner product, completeness
  *not* assumed), the completion `OSCompletion E` is a
  complete inner product space; the canonical embedding is a
  linear isometry, preserves the inner product, is injective,
  and has dense range. Every point of the completion is
  approximated arbitrarily well by embedded points, and every
  Cauchy sequence in `E` acquires a limit in the completion.
* Finite form: if `E` is already complete — in particular if
  it is finite-dimensional — the embedding is surjective:
  completion adds nothing. Conversely, surjectivity of the
  embedding forces `E` complete, so "completion adds nothing"
  and completeness are the same seat.
* Transfer extension by continuity. A linear transfer with a
  norm bound `‖T x‖ ≤ C‖x‖` on the pre-Hilbert space extends
  uniquely to a continuous linear map on the completion,
  agreeing with `T` on the dense embedded copy, with the same
  bound at every completed point and operator norm at most
  `C` (for `C ≥ 0`). Contraction, symmetry (self-adjointness
  at bounded level), and positivity `0 ≤ re ⟪u, S u⟫` all
  persist from the dense copy to the whole completion;
  extension respects identity, composition, and iterates, so
  a contracting transfer becomes a contraction semigroup on
  the completed space. Applied to the RP quotient: a
  self-adjoint positive contracting transfer descends to the
  quotient (previous brick), is a contraction for the
  quotient norm, and extends to the completed quotient still
  symmetric, positive, and contracting.
* Infinite form / kills at full volume. The finite-support
  sequences inside `ℓ²(ℕ, ℂ)` are a genuine noncomplete
  pre-Hilbert space: truncations of `((1/2)^i)_i` are Cauchy
  with no limit there, so its completion embedding is not
  surjective — completion really adds points. And boundedness
  cannot drop: the diagonal multiplier `x ↦ (i · x_i)` on
  finite-support sequences is linear and everywhere defined
  there, but admits *no* continuous linear extension to the
  completion agreeing on the dense copy, since it sends the
  unit vector `e_n` to a vector of norm `n`. Abstractly, any
  linear map unbounded on unit vectors has no such extension.

FENCE ON ITS FACE: abstract completion of an already-given
pre-Hilbert / RP-quotient space only. This is NOT the
Osterwalder--Schrader reconstruction theorem and claims no
continuum reconstruction: no Schwinger distributions on
`ℝ⁴ⁿ`, no E0 temperedness, no E1 Euclidean covariance or E3
symmetry or E4 clustering at spacetime level, no
positive-time algebra, no identification of this abstract
completion with an OS Hilbert space of a continuum theory,
no analytic continuation, no Wightman functions, no
reconstructed Hamiltonian, generator, or spectral condition
beyond the bounded symmetric positive contraction shadow, no
interacting/non-Gaussian inhabitant, NOT continuum
QFT/Yang--Mills/Clay. The completion used is Mathlib's
uniform-space completion; what is proved here is that the
RP quotient seats into it and that bounded transfers extend,
not that any continuum Schwinger family inhabits the seat.
FRONTIER: spacetime E0--E4 for an actual Schwinger family,
the positive-time algebra and its completion identification,
analytic continuation (Bargmann--Hall--Wightman /
edge-of-the-wedge), the Wightman pin, Stone generator of a
reconstructed translation group, an interacting inhabitant.
-/

open Filter Topology

namespace ThetLogos

/-! ## The RP quotient as a pre-Hilbert space -/

section RPQuotient

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  (F : OSComplexRPForm E)

/-- The RP quotient as a type synonym, so that the norm coming
from the quotient form is the only norm in play (no diamond
against any ambient quotient topology). Underneath it is
`E ⧸ F.radical`. -/
def OSQuotientPreHilbert : Type _ := E ⧸ F.radical

instance : AddCommGroup (OSQuotientPreHilbert F) :=
  inferInstanceAs (AddCommGroup (E ⧸ F.radical))

instance : Module ℂ (OSQuotientPreHilbert F) :=
  inferInstanceAs (Module ℂ (E ⧸ F.radical))

/-- The quotient form as an inner-product core: Hermitian,
positive, and definite exactly because the radical was
divided out. This is the pre-Hilbert seat; completeness is
neither assumed nor claimed. -/
@[instance_reducible]
noncomputable def osQuotientCore :
    InnerProductSpace.Core ℂ (OSQuotientPreHilbert F) where
  inner a b := F.quotientForm a b
  conj_inner_symm a b := by
    rw [F.quotientForm_conj_symm b a]
    simp
  re_inner_nonneg a := F.quotientForm_self_re_nonneg a
  add_left a b c := F.quotientForm_add_left a b c
  smul_left a b r := F.quotientForm_smul_left r a b
  definite a h := (F.quotientForm_self_eq_zero_iff a).mp h

noncomputable instance : NormedAddCommGroup
    (OSQuotientPreHilbert F) :=
  (osQuotientCore F).toNormedAddCommGroup

noncomputable instance : InnerProductSpace ℂ
    (OSQuotientPreHilbert F) :=
  InnerProductSpace.ofCore (osQuotientCore F).toCore

/-- The inner product on the quotient synonym is the RP
quotient form, on the nose. -/
theorem osQuotient_inner (a b : OSQuotientPreHilbert F) :
    inner ℂ a b = F.quotientForm a b :=
  rfl

/-- The quotient norm squared is the RP diagonal. -/
theorem osQuotient_norm_sq (a : OSQuotientPreHilbert F) :
    ‖a‖ ^ 2 = (F.quotientForm a a).re :=
  InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) a

/-- The quotient norm is the square root of the RP diagonal:
the seminorm of the form, made a norm by the radical
quotient. -/
theorem osQuotient_norm (a : OSQuotientPreHilbert F) :
    ‖a‖ = Real.sqrt (F.quotientForm a a).re := by
  rw [← Real.sqrt_sq (norm_nonneg a), osQuotient_norm_sq]

/-- The class of an original vector in the pre-Hilbert
quotient. -/
def osQuotientMk (x : E) : OSQuotientPreHilbert F :=
  Submodule.Quotient.mk x

/-- Classes of original vectors: the inner product of classes
is the original RP form. -/
theorem osQuotient_inner_mk (x y : E) :
    inner ℂ (osQuotientMk F x) (osQuotientMk F y)
      = F.form x y := by
  rw [osQuotient_inner]
  exact F.quotientForm_mk x y

/-- The descended transfer as a linear map on the pre-Hilbert
quotient (the previous brick proved additivity and
homogeneity of the representative-level map). -/
noncomputable def osQuotientTransfer (T : E →ₗ[ℂ] E)
    (hT : ∀ x y, F.form (T x) y = F.form x (T y)) :
    OSQuotientPreHilbert F →ₗ[ℂ] OSQuotientPreHilbert F where
  toFun := F.quotientTransfer T
  map_add' a b := F.quotientTransfer_add T hT a b
  map_smul' r a := F.quotientTransfer_smul T hT r a

theorem osQuotientTransfer_apply (T : E →ₗ[ℂ] E)
    (hT : ∀ x y, F.form (T x) y = F.form x (T y))
    (a : OSQuotientPreHilbert F) :
    osQuotientTransfer F T hT a = F.quotientTransfer T a :=
  rfl

/-- A contracting transfer is a contraction for the quotient
norm: form-contraction and norm-contraction are the same
statement after the radical quotient. -/
theorem osQuotientTransfer_norm_le (T : E →ₗ[ℂ] E)
    (hT : ∀ x y, F.form (T x) y = F.form x (T y))
    (hcontr : ∀ x, (F.form (T x) (T x)).re
      ≤ (F.form x x).re)
    (a : OSQuotientPreHilbert F) :
    ‖osQuotientTransfer F T hT a‖ ≤ ‖a‖ := by
  have hsq : ‖osQuotientTransfer F T hT a‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    rw [osQuotient_norm_sq, osQuotient_norm_sq,
      osQuotientTransfer_apply]
    exact F.quotientTransfer_contraction T hT hcontr a
  have h := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (norm_nonneg _)] at h

/-- The descended transfer is symmetric for the quotient
inner product. -/
theorem osQuotientTransfer_symmetric (T : E →ₗ[ℂ] E)
    (hT : ∀ x y, F.form (T x) y = F.form x (T y))
    (a b : OSQuotientPreHilbert F) :
    inner ℂ (osQuotientTransfer F T hT a) b
      = inner ℂ a (osQuotientTransfer F T hT b) := by
  rw [osQuotient_inner, osQuotient_inner,
    osQuotientTransfer_apply, osQuotientTransfer_apply]
  exact F.quotientTransfer_self_adjoint T hT a b

/-- The descended transfer is positive for the quotient
inner product. -/
theorem osQuotientTransfer_pos (T : E →ₗ[ℂ] E)
    (hT : ∀ x y, F.form (T x) y = F.form x (T y))
    (hpos : ∀ x, 0 ≤ (F.form x (T x)).re)
    (a : OSQuotientPreHilbert F) :
    0 ≤ (inner ℂ a (osQuotientTransfer F T hT a)).re := by
  rw [osQuotient_inner, osQuotientTransfer_apply]
  exact F.quotientTransfer_pos T hT hpos a

end RPQuotient

/-! ## Abstract Cauchy completion of a pre-Hilbert space -/

section Completion

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E]

/-- The Cauchy (uniform-space) completion of a pre-Hilbert
space. Completeness of `E` is not assumed. -/
abbrev OSCompletion (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] : Type _ :=
  UniformSpace.Completion E

/-- The canonical embedding into the completion, as a linear
isometry. -/
noncomputable def osEmbed (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] :
    E →ₗᵢ[ℂ] OSCompletion E :=
  UniformSpace.Completion.toComplₗᵢ

theorem osEmbed_apply (x : E) :
    osEmbed E x = ((x : OSCompletion E)) :=
  rfl

/-- The embedding is an isometry on norms. -/
theorem osEmbed_norm (x : E) : ‖osEmbed E x‖ = ‖x‖ :=
  LinearIsometry.norm_map _ x

/-- The embedding preserves the inner product: the RP pairing
of two classes is unchanged by completing. -/
theorem osEmbed_inner (x y : E) :
    inner ℂ (osEmbed E x) (osEmbed E y) = inner ℂ x y :=
  LinearIsometry.inner_map_map _ x y

/-- The embedding is injective: completion identifies nothing
that the radical quotient did not already identify. -/
theorem osEmbed_injective :
    Function.Injective (osEmbed E) :=
  LinearIsometry.injective _

/-- The embedded copy is dense in the completion. -/
theorem osEmbed_denseRange :
    DenseRange (osEmbed E) := by
  have h : DenseRange ((↑) : E → OSCompletion E) :=
    UniformSpace.Completion.denseRange_coe
  exact h

/-- The completion is complete: Cauchy sequences there
converge. -/
theorem osCompletion_completeSpace :
    CompleteSpace (OSCompletion E) :=
  inferInstance

/-- The completion is an inner product space (Mathlib's
instance), hence a Hilbert space. -/
theorem osCompletion_innerProductSpace :
    Nonempty (InnerProductSpace ℂ (OSCompletion E)) :=
  ⟨inferInstance⟩

/-- Approximation: every completed point is within any
`ε > 0` of an embedded pre-Hilbert point. -/
theorem osCompletion_exists_dist_lt (u : OSCompletion E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : E, dist u (osEmbed E x) < ε := by
  exact (osEmbed_denseRange (E := E)).exists_dist_lt u hε

/-- Every Cauchy sequence in the pre-Hilbert space acquires a
limit in the completion: the completion is exactly where
the missing limits live. -/
theorem osCompletion_cauchySeq_tendsto {u : ℕ → E}
    (hu : CauchySeq u) :
    ∃ w : OSCompletion E,
      Tendsto (fun n => osEmbed E (u n)) atTop (𝓝 w) := by
  have hc : CauchySeq (fun n => osEmbed E (u n)) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn => by
      have h := hN m hm n hn
      simpa only [dist_eq_norm, ← map_sub, osEmbed_norm]
        using h⟩
  exact cauchySeq_tendsto_of_complete hc

/-- Finite/complete form: if the pre-Hilbert space is already
complete, the embedding is surjective — completion adds
nothing. -/
theorem osEmbed_surjective_of_complete [CompleteSpace E] :
    Function.Surjective (osEmbed E) := by
  have hclosed : IsClosed (Set.range (osEmbed E)) :=
    (osEmbed E).isometry.antilipschitzWith.isClosed_range
      (osEmbed E).isometry.uniformContinuous
  have hdense : Dense (Set.range (osEmbed E)) :=
    osEmbed_denseRange
  have hrange : Set.range (osEmbed E) = Set.univ := by
    rw [← hclosed.closure_eq, hdense.closure_eq]
  exact Set.range_eq_univ.mp hrange

/-- Finite-dimensional form: a finite-dimensional
pre-Hilbert space is complete, so its completion embedding
is surjective. This is the previous brick's finite shortcut,
now as a corollary of the abstract seat. -/
theorem osEmbed_surjective_of_finiteDimensional
    [FiniteDimensional ℂ E] :
    Function.Surjective (osEmbed E) := by
  have hcomp : CompleteSpace E :=
    FiniteDimensional.complete ℂ E
  exact @osEmbed_surjective_of_complete E _ _ hcomp

/-- Converse: if the embedding is surjective, the
pre-Hilbert space was already complete. "Completion adds
nothing" and completeness are the same seat; a noncomplete
quotient genuinely gains points. -/
theorem osComplete_of_embed_surjective
    (h : Function.Surjective (osEmbed E)) :
    CompleteSpace E := by
  have hiff := (UniformSpace.Completion.isUniformInducing_coe
    E).completeSpace_congr (f := ((↑) : E → OSCompletion E)) h
  exact hiff.mpr inferInstance

end Completion

/-! ## Transfer extension by continuity -/

section TransferExtension

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E]

/-- Extension by continuity of a bounded linear transfer to
the completion. The bound is the hypothesis that makes this
possible; the unbounded kill below shows it cannot drop. -/
noncomputable def osTransferCompleted (T : E →ₗ[ℂ] E)
    {C : ℝ} (_hC : ∀ x, ‖T x‖ ≤ C * ‖x‖) :
    OSCompletion E →L[ℂ] OSCompletion E :=
  ((osEmbed E).toLinearMap.comp T).extendOfNorm
    (osEmbed E).toLinearMap

/-- The extension agrees with the transfer on the dense
embedded copy. -/
theorem osTransferCompleted_embed (T : E →ₗ[ℂ] E)
    {C : ℝ} (hC : ∀ x, ‖T x‖ ≤ C * ‖x‖) (x : E) :
    osTransferCompleted T hC (osEmbed E x)
      = osEmbed E (T x) := by
  unfold osTransferCompleted
  have hbound : ∀ y : E,
      ‖((osEmbed E).toLinearMap.comp T) y‖
        ≤ C * ‖(osEmbed E).toLinearMap y‖ := by
    intro y
    simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap]
    rw [osEmbed_norm, osEmbed_norm]
    exact hC y
  have h := LinearMap.extendOfNorm_eq
    (f := (osEmbed E).toLinearMap.comp T)
    (e := (osEmbed E).toLinearMap)
    osEmbed_denseRange ⟨C, hbound⟩ x
  exact h

/-- The bound persists at every completed point. -/
theorem osTransferCompleted_norm_le (T : E →ₗ[ℂ] E)
    {C : ℝ} (hC : ∀ x, ‖T x‖ ≤ C * ‖x‖)
    (u : OSCompletion E) :
    ‖osTransferCompleted T hC u‖ ≤ C * ‖u‖ := by
  unfold osTransferCompleted
  apply LinearMap.norm_extendOfNorm_apply_le
    osEmbed_denseRange C _ u
  intro y
  simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap]
  rw [osEmbed_norm, osEmbed_norm]
  exact hC y

/-- Operator-norm form of the persisted bound. -/
theorem osTransferCompleted_opNorm_le (T : E →ₗ[ℂ] E)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, ‖T x‖ ≤ C * ‖x‖) :
    ‖osTransferCompleted T hC‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC0
    (osTransferCompleted_norm_le T hC)

/-- Uniqueness: a continuous linear map on the completion is
determined by its values on the dense embedded copy. -/
theorem osTransferCompleted_unique (T : E →ₗ[ℂ] E)
    {C : ℝ} (hC : ∀ x, ‖T x‖ ≤ C * ‖x‖)
    (S : OSCompletion E →L[ℂ] OSCompletion E)
    (hS : ∀ x, S (osEmbed E x) = osEmbed E (T x)) :
    S = osTransferCompleted T hC := by
  unfold osTransferCompleted
  symm
  refine LinearMap.extendOfNorm_unique osEmbed_denseRange C
    ?_ S ?_
  · intro y
    simp only [LinearMap.comp_apply,
      LinearIsometry.coe_toLinearMap]
    rw [osEmbed_norm, osEmbed_norm]
    exact hC y
  · ext x
    simp only [LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe,
      LinearIsometry.coe_toLinearMap]
    exact hS x

/-- Contraction form: a contracting transfer extends to a
contraction on the whole completion. -/
theorem osTransferCompleted_contraction (T : E →ₗ[ℂ] E)
    (hcontr : ∀ x, ‖T x‖ ≤ ‖x‖) (u : OSCompletion E) :
    ‖osTransferCompleted T (C := 1) (fun x => by
        simpa using hcontr x) u‖ ≤ ‖u‖ := by
  have h := osTransferCompleted_norm_le T
    (C := 1) (fun x => by simpa using hcontr x) u
  simpa using h

/-- Symmetry persists: a symmetric bounded transfer extends
to a symmetric operator on the completion (bounded and
everywhere defined, so symmetric is the self-adjointness
shadow available at this seat). -/
theorem osTransferCompleted_symmetric (T : E →ₗ[ℂ] E)
    {C : ℝ} (hC : ∀ x, ‖T x‖ ≤ C * ‖x‖)
    (hsymm : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    (u v : OSCompletion E) :
    inner ℂ (osTransferCompleted T hC u) v
      = inner ℂ u (osTransferCompleted T hC v) := by
  refine UniformSpace.Completion.induction_on₂ u v ?_ ?_
  · exact isClosed_eq
      (Continuous.inner
        ((osTransferCompleted T hC).continuous.comp
          continuous_fst) continuous_snd)
      (Continuous.inner continuous_fst
        ((osTransferCompleted T hC).continuous.comp
          continuous_snd))
  · intro a b
    rw [← osEmbed_apply a, ← osEmbed_apply b,
      osTransferCompleted_embed, osTransferCompleted_embed,
      osEmbed_inner, osEmbed_inner]
    exact hsymm a b

/-- Positivity persists: `0 ≤ re ⟪u, S u⟫` on the whole
completion if it held on the dense copy. -/
theorem osTransferCompleted_pos (T : E →ₗ[ℂ] E)
    {C : ℝ} (hC : ∀ x, ‖T x‖ ≤ C * ‖x‖)
    (hpos : ∀ x, 0 ≤ (inner ℂ x (T x)).re)
    (u : OSCompletion E) :
    0 ≤ (inner ℂ u (osTransferCompleted T hC u)).re := by
  refine UniformSpace.Completion.induction_on u ?_ ?_
  · have hcont : Continuous
        fun u : OSCompletion E =>
          (inner ℂ u (osTransferCompleted T hC u)).re :=
      Complex.continuous_re.comp
        (Continuous.inner continuous_id
          (osTransferCompleted T hC).continuous)
    exact isClosed_le continuous_const hcont
  · intro a
    rw [← osEmbed_apply a, osTransferCompleted_embed,
      osEmbed_inner]
    exact hpos a

/-- Extension respects the identity transfer. -/
theorem osTransferCompleted_id :
    osTransferCompleted (LinearMap.id : E →ₗ[ℂ] E)
        (C := 1) (fun x => by simp)
      = 1 := by
  symm
  apply osTransferCompleted_unique
  intro x
  simp

/-- Extension respects composition: completing a composite
transfer is the composite of the completions. With iterates
this is the semigroup law on the completed space. -/
theorem osTransferCompleted_comp (S T : E →ₗ[ℂ] E)
    {Cs Ct : ℝ} (hCs0 : 0 ≤ Cs)
    (hS : ∀ x, ‖S x‖ ≤ Cs * ‖x‖)
    (hT : ∀ x, ‖T x‖ ≤ Ct * ‖x‖) :
    osTransferCompleted (S.comp T)
        (C := Cs * Ct)
        (fun x => by
          calc ‖(S.comp T) x‖ = ‖S (T x)‖ := rfl
            _ ≤ Cs * ‖T x‖ := hS _
            _ ≤ Cs * (Ct * ‖x‖) :=
                mul_le_mul_of_nonneg_left (hT x) hCs0
            _ = Cs * Ct * ‖x‖ := by ring)
      = (osTransferCompleted S hS).comp
          (osTransferCompleted T hT) := by
  symm
  apply osTransferCompleted_unique
  intro x
  simp only [ContinuousLinearMap.comp_apply,
    osTransferCompleted_embed, LinearMap.comp_apply]

/-- Iterates agree on the dense copy: the `n`-th iterate of
the completed transfer sends the class of `x` to the class
of the `n`-th iterate of `x`. -/
theorem osTransferCompleted_iterate_embed (T : E →ₗ[ℂ] E)
    {C : ℝ} (hC : ∀ x, ‖T x‖ ≤ C * ‖x‖) (n : ℕ) (x : E) :
    (osTransferCompleted T hC)^[n] (osEmbed E x)
      = osEmbed E (T^[n] x) := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih,
        osTransferCompleted_embed,
        ← Function.iterate_succ_apply' (⇑T) k x]

/-- A contracting transfer iterates as a contraction
semigroup on the completion: norms never increase at any
step, at any completed point. -/
theorem osTransferCompleted_iterate_norm_le (T : E →ₗ[ℂ] E)
    (hcontr : ∀ x, ‖T x‖ ≤ ‖x‖) (n : ℕ)
    (u : OSCompletion E) :
    ‖(osTransferCompleted T (C := 1) (fun x => by
        simpa using hcontr x))^[n] u‖ ≤ ‖u‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans
        (osTransferCompleted_contraction T hcontr _) ih

/-- Kill, abstract form: a linear map unbounded on unit
vectors admits no continuous linear extension to the
completion agreeing on the dense copy. Boundedness is not a
technicality; it is exactly the extension hypothesis. -/
theorem osNoExtension_of_unbounded (T : E →ₗ[ℂ] E)
    (hunb : ∀ C : ℝ, ∃ x : E, ‖x‖ = 1 ∧ C < ‖T x‖) :
    ¬ ∃ S : OSCompletion E →L[ℂ] OSCompletion E,
      ∀ x, S (osEmbed E x) = osEmbed E (T x) := by
  rintro ⟨S, hS⟩
  obtain ⟨x, hx1, hx⟩ := hunb ‖S‖
  have hle : ‖S (osEmbed E x)‖ ≤ ‖S‖ * ‖osEmbed E x‖ :=
    S.le_opNorm _
  rw [hS x, osEmbed_norm, osEmbed_norm, hx1, mul_one] at hle
  exact not_lt.mpr hle hx

end TransferExtension

/-! ## The RP transfer on the completed quotient -/

section CompletedQuotientTransfer

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  (F : OSComplexRPForm E) (T : E →ₗ[ℂ] E)
  (hT : ∀ x y, F.form (T x) y = F.form x (T y))
  (hpos : ∀ x, 0 ≤ (F.form x (T x)).re)
  (hcontr : ∀ x, (F.form (T x) (T x)).re
    ≤ (F.form x x).re)

/-- The completed RP transfer: the descended quotient
transfer, extended by continuity to the completion of the
RP quotient. This is the abstract `e^{-tH}` seat — bounded,
symmetric, positive, contracting — with no generator or
spectral claim attached. -/
noncomputable def osCompletedQuotientTransfer :
    OSCompletion (OSQuotientPreHilbert F) →L[ℂ]
      OSCompletion (OSQuotientPreHilbert F) :=
  osTransferCompleted (osQuotientTransfer F T hT)
    (C := 1) (fun a => by
      simpa using
        osQuotientTransfer_norm_le F T hT hcontr a)

theorem osCompletedQuotientTransfer_embed
    (a : OSQuotientPreHilbert F) :
    osCompletedQuotientTransfer F T hT hcontr
        (osEmbed _ a)
      = osEmbed _ (osQuotientTransfer F T hT a) :=
  osTransferCompleted_embed _ _ a

theorem osCompletedQuotientTransfer_contraction
    (u : OSCompletion (OSQuotientPreHilbert F)) :
    ‖osCompletedQuotientTransfer F T hT hcontr u‖
      ≤ ‖u‖ := by
  unfold osCompletedQuotientTransfer
  exact osTransferCompleted_contraction _
    (osQuotientTransfer_norm_le F T hT hcontr) u

theorem osCompletedQuotientTransfer_symmetric
    (u v : OSCompletion (OSQuotientPreHilbert F)) :
    inner ℂ
        (osCompletedQuotientTransfer F T hT hcontr u) v
      = inner ℂ u
          (osCompletedQuotientTransfer F T hT hcontr v) := by
  unfold osCompletedQuotientTransfer
  exact osTransferCompleted_symmetric _ _
    (osQuotientTransfer_symmetric F T hT) u v

theorem osCompletedQuotientTransfer_pos
    (hpos : ∀ x, 0 ≤ (F.form x (T x)).re)
    (u : OSCompletion (OSQuotientPreHilbert F)) :
    0 ≤ (inner ℂ u
      (osCompletedQuotientTransfer F T hT hcontr u)).re := by
  unfold osCompletedQuotientTransfer
  exact osTransferCompleted_pos _ _
    (osQuotientTransfer_pos F T hT hpos) u

end CompletedQuotientTransfer

/-! ## Infinite form: a noncomplete pre-Hilbert space and
the unbounded kill, concretely -/

/-- Finite-support sequences inside `ℓ²(ℕ, ℂ)`: the standard
noncomplete pre-Hilbert space. -/
def osFiniteSupport :
    Submodule ℂ (lp (fun _ : ℕ => ℂ) 2) where
  carrier := {x | ∃ s : Finset ℕ, ∀ n ∉ s, x n = 0}
  zero_mem' := ⟨∅, fun n _ => by simp⟩
  add_mem' := by
    rintro x y ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨s ∪ t, fun n hn => by
      simp [hs n (fun h => hn (Finset.mem_union_left t h)),
        ht n (fun h => hn (Finset.mem_union_right s h))]⟩
  smul_mem' := by
    rintro c x ⟨s, hs⟩
    exact ⟨s, fun n hn => by simp [hs n hn]⟩

/-- The unit basis vector `e_n` in the finite-support space. -/
noncomputable def osBasisVec (n : ℕ) : osFiniteSupport where
  val := lp.single 2 n 1
  property := ⟨{n}, fun m hm => by
    have hmn : m ≠ n := fun h => hm (by simp [h])
    simp [lp.single_apply, Pi.single_eq_of_ne hmn]⟩

theorem osBasisVec_norm (n : ℕ) : ‖osBasisVec n‖ = 1 := by
  have h : ‖(osBasisVec n).val‖ = 1 := by
    rw [osBasisVec, lp.norm_single (by norm_num)]
    simp
  exact h

/-- The geometric sequence `((1/2)^i)_i` as an `ℓ²` point:
in the completion's world, not in the finite-support space. -/
noncomputable def osGeomSeq : lp (fun _ : ℕ => ℂ) 2 where
  val := fun i => (1 / 2 : ℂ) ^ i
  property := by
    apply memℓp_gen
    have heq : (fun i => ‖(1 / 2 : ℂ) ^ i‖
        ^ (2 : ENNReal).toReal)
        = fun i => (1 / 4 : ℝ) ^ i := by
      funext i
      rw [show (2 : ENNReal).toReal = 2 by norm_num,
        Real.rpow_two, norm_pow]
      have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
      rw [hnorm, ← pow_mul, mul_comm i 2, pow_mul]
      norm_num
    rw [heq]
    exact summable_geometric_of_lt_one (by norm_num)
      (by norm_num)

theorem osGeomSeq_apply (i : ℕ) :
    osGeomSeq i = (1 / 2 : ℂ) ^ i :=
  rfl

/-- Truncations of the geometric sequence, in the
finite-support space. -/
noncomputable def osGeomTrunc (k : ℕ) : osFiniteSupport where
  val := ∑ i ∈ Finset.range k, lp.single 2 i ((1 / 2 : ℂ) ^ i)
  property := ⟨Finset.range k, fun n hn => by
    simp only [lp.coeFn_sum, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    rw [lp.single_apply, Pi.single_eq_of_ne]
    intro h
    exact hn (h ▸ hi)⟩

theorem osGeomTrunc_val_tendsto :
    Tendsto (fun k => (osGeomTrunc k).val) atTop
      (𝓝 osGeomSeq) := by
  have h := (lp.hasSum_single (p := (2 : ENNReal))
    (by norm_num) osGeomSeq).tendsto_sum_nat
  refine h.congr (fun k => ?_)
  apply Finset.sum_congr rfl
  intro i _
  rw [osGeomSeq_apply]

/-- The truncations are Cauchy in the finite-support space. -/
theorem osGeomTrunc_cauchySeq :
    CauchySeq osGeomTrunc := by
  rw [Metric.cauchySeq_iff] at *
  intro ε hε
  have hc : CauchySeq (fun k => (osGeomTrunc k).val) :=
    osGeomTrunc_val_tendsto.cauchySeq
  rw [Metric.cauchySeq_iff] at hc
  obtain ⟨N, hN⟩ := hc ε hε
  exact ⟨N, fun m hm n hn => hN m hm n hn⟩

/-- But they have no limit in the finite-support space: a
limit would have every coordinate `(1/2)^i ≠ 0`, contradicting
finite support. -/
theorem osGeomTrunc_no_limit :
    ¬ ∃ x : osFiniteSupport,
      Tendsto osGeomTrunc atTop (𝓝 x) := by
  rintro ⟨x, hx⟩
  have hval : Tendsto (fun k => (osGeomTrunc k).val) atTop
      (𝓝 x.val) :=
    (continuous_subtype_val.tendsto x).comp hx
  have hEq : x.val = osGeomSeq :=
    tendsto_nhds_unique hval osGeomTrunc_val_tendsto
  obtain ⟨s, hs⟩ := x.property
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset s
  have hcoord : x.val n = (1 / 2 : ℂ) ^ n := by
    rw [hEq, osGeomSeq_apply]
  rw [hs n hn] at hcoord
  exact pow_ne_zero n (by norm_num) hcoord.symm

/-- Kill: the finite-support pre-Hilbert space is not
complete. Completeness of the RP quotient cannot be assumed
in infinite dimensions; it must be constructed, and the
construction adds points. -/
theorem osFiniteSupport_not_complete :
    ¬ CompleteSpace osFiniteSupport := by
  intro hcomplete
  exact osGeomTrunc_no_limit
    (cauchySeq_tendsto_of_complete osGeomTrunc_cauchySeq)

/-- Kill: its completion embedding is not surjective. -/
theorem osFiniteSupport_embed_not_surjective :
    ¬ Function.Surjective (osEmbed osFiniteSupport) := by
  intro hsurj
  exact osFiniteSupport_not_complete
    (osComplete_of_embed_surjective hsurj)

/-- The diagonal multiplier `x ↦ (i · x_i)` on finite-support
sequences: linear and everywhere defined there. -/
noncomputable def osDiagUnbounded :
    osFiniteSupport →ₗ[ℂ] osFiniteSupport where
  toFun x :=
    { val :=
        { val := fun i => (i : ℂ) * x.val i
          property := by
            obtain ⟨s, hs⟩ := x.property
            have hfin : {i : ℕ | (i : ℂ) * x.val i ≠ 0}.Finite := by
              apply Set.Finite.subset (s.finite_toSet)
              intro i hi
              by_contra his
              exact hi (by simp [hs i his])
            exact (memℓp_zero hfin).of_exponent_ge
              (by norm_num) }
      property := by
        obtain ⟨s, hs⟩ := x.property
        exact ⟨s, fun n hn => by simp [hs n hn]⟩ }
  map_add' x y := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    show (i : ℂ) * (x + y).val i
      = (i : ℂ) * x.val i + (i : ℂ) * y.val i
    simp [mul_add]
  map_smul' c x := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    simp [mul_assoc, mul_comm c]

/-- The diagonal multiplier sends `e_n` to `n • e_n`. -/
theorem osDiagUnbounded_basisVec (n : ℕ) :
    osDiagUnbounded (osBasisVec n) = (n : ℂ) • osBasisVec n := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  by_cases hi : i = n
  · subst hi
    simp [osDiagUnbounded, osBasisVec, lp.single_apply]
  · simp [osDiagUnbounded, osBasisVec, lp.single_apply,
      Pi.single_eq_of_ne hi]

theorem osDiagUnbounded_basisVec_norm (n : ℕ) :
    ‖osDiagUnbounded (osBasisVec n)‖ = n := by
  rw [osDiagUnbounded_basisVec, norm_smul, osBasisVec_norm,
    mul_one]
  simp

/-- The diagonal multiplier is unbounded on unit vectors. -/
theorem osDiagUnbounded_unbounded :
    ∀ C : ℝ, ∃ x : osFiniteSupport,
      ‖x‖ = 1 ∧ C < ‖osDiagUnbounded x‖ := by
  intro C
  obtain ⟨n, hn⟩ := exists_nat_gt C
  exact ⟨osBasisVec n, osBasisVec_norm n, by
    rw [osDiagUnbounded_basisVec_norm]
    exact hn⟩

/-- Kill: the diagonal multiplier admits no continuous linear
extension to the completion agreeing on the dense copy.
Boundedness of the transfer cannot drop, even though the map
is linear and everywhere defined on the pre-Hilbert space. -/
theorem osDiagUnbounded_no_extension :
    ¬ ∃ S : OSCompletion osFiniteSupport →L[ℂ]
        OSCompletion osFiniteSupport,
      ∀ x, S (osEmbed osFiniteSupport x)
        = osEmbed osFiniteSupport (osDiagUnbounded x) :=
  osNoExtension_of_unbounded osDiagUnbounded
    osDiagUnbounded_unbounded

/-! ## Headline pin -/

/-- Headline pin, scoped fence on its face: the complex RP
quotient is a pre-Hilbert space (norm from the quotient
form, definiteness from the radical); any pre-Hilbert space
embeds as a dense linear isometry preserving the inner
product into its complete Cauchy completion, Cauchy
sequences acquire limits there, and the embedding is
surjective iff the space was already complete (finite form:
finite-dimensional spaces gain nothing); bounded transfers
extend uniquely by continuity with bound, contraction,
symmetry, and positivity persisting, respecting identity,
composition, and iterates — in particular the RP transfer
on the completed quotient is a symmetric positive
contraction; the finite-support space is noncomplete with
nonsurjective embedding (infinite form: completion adds
points), and its diagonal multiplier, though linear
everywhere on it, has no continuous extension to the
completion. NO CLAIM, dials 1/4: this is not the OS
reconstruction theorem, not continuum reconstruction, not
E0/E1/E3/E4 at spacetime level, no positive-time algebra or
identification with a continuum OS Hilbert space, not
analytic continuation or Wightman functions, no Hamiltonian
generator or spectral condition beyond the bounded
symmetric positive contraction shadow, not continuum
QFT/Yang--Mills/Clay. -/
theorem infinite_os_completion_seat_pin {E : Type*}
    [AddCommGroup E] [Module ℂ E]
    (F : OSComplexRPForm E) (T : E →ₗ[ℂ] E)
    (hT : ∀ x y, F.form (T x) y = F.form x (T y))
    (hpos : ∀ x, 0 ≤ (F.form x (T x)).re)
    (hcontr : ∀ x, (F.form (T x) (T x)).re
      ≤ (F.form x x).re)
    (a : OSQuotientPreHilbert F)
    (u : OSCompletion (OSQuotientPreHilbert F))
    {n : ℕ} (G : OSComplexRPForm (Fin n → ℂ)) :
    (‖a‖ ^ 2 = (F.quotientForm a a).re)
      ∧ DenseRange (osEmbed (OSQuotientPreHilbert F))
      ∧ CompleteSpace
          (OSCompletion (OSQuotientPreHilbert F))
      ∧ (∀ x y : OSQuotientPreHilbert F,
          inner ℂ (osEmbed _ x) (osEmbed _ y)
            = inner ℂ x y)
      ∧ (‖osCompletedQuotientTransfer F T hT hcontr u‖
          ≤ ‖u‖)
      ∧ (0 ≤ (inner ℂ u
          (osCompletedQuotientTransfer F T hT hcontr
            u)).re)
      ∧ (∀ v, inner ℂ
            (osCompletedQuotientTransfer F T hT hcontr
              u) v
          = inner ℂ u
              (osCompletedQuotientTransfer F T hT hcontr
                v))
      ∧ Function.Surjective
          (osEmbed (OSQuotientPreHilbert G))
      ∧ (¬ CompleteSpace osFiniteSupport)
      ∧ (¬ Function.Surjective (osEmbed osFiniteSupport))
      ∧ (¬ ∃ S : OSCompletion osFiniteSupport →L[ℂ]
            OSCompletion osFiniteSupport,
          ∀ x, S (osEmbed osFiniteSupport x)
            = osEmbed osFiniteSupport (osDiagUnbounded x)) := by
  have hfin : FiniteDimensional ℂ
      (OSQuotientPreHilbert G) :=
    inferInstanceAs
      (FiniteDimensional ℂ ((Fin n → ℂ) ⧸ G.radical))
  refine ⟨osQuotient_norm_sq F a, osEmbed_denseRange,
    osCompletion_completeSpace, fun x y => osEmbed_inner x y,
    osCompletedQuotientTransfer_contraction F T hT hcontr u,
    osCompletedQuotientTransfer_pos F T hT hcontr hpos u,
    fun v => osCompletedQuotientTransfer_symmetric F T hT
      hcontr u v,
    @osEmbed_surjective_of_finiteDimensional _ _ _ hfin,
    osFiniteSupport_not_complete,
    osFiniteSupport_embed_not_surjective,
    osDiagUnbounded_no_extension⟩

end ThetLogos
