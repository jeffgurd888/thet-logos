import ThetLogos.SpectralBorelCalculusSeatPin
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Unbounded Borel `f(A)` at the diagonal spectral seat

NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

## Where this sits (checked first, not duplicated)

* `SpectralBorelCalculusSeatPin.lean` builds the **bounded**
  Borel calculus `diagBorel a f` for bounded Borel
  `f : ℝ → ℂ` at the diagonal seat, and names as its
  frontier, verbatim in substance: unbounded Borel `f` as
  an unbounded operator `f(A)` with domain
  `{x | (f(aₙ) xₙ) ∈ ℓ²}`. This brick is exactly that
  frontier item, at the same seat.
* `UnboundedStoneSeatPin.lean` builds the diagonal operator
  `A = diagStoneOp a` itself (the case `f = id`, real
  symbol `aₙ`) as a self-adjoint `LinearPMap`, with core,
  Stone group, and kills. It does not build `f(A)` for a
  general Borel `f`, nor a complex-symbol diagonal
  `LinearPMap` with its adjoint.

This brick builds, for an arbitrary symbol `m : ℕ → ℂ`,
the diagonal `LinearPMap` `diagUnboundedOp m` on its
maximal domain `{x | (mₙ xₙ) ∈ ℓ²}`, and then
`diagBorelUnbounded a f hf = f(A)` for an arbitrary Borel
`f : ℝ → ℂ` — **no boundedness hypothesis on `f`** — with
domain exactly `{x | (f (a n) * x n) ∈ ℓ²}`, stated both
as `Memℓp` and as square-summability. Proved, not quoted:

* densely defined (finite-support vectors, which are a
  **core**), basis vectors are eigenvectors
  `f(A) eₙ = f (a n) • eₙ`, closed for every symbol;
* **adjoint is the conjugate symbol**:
  `(diagUnboundedOp m)† = diagUnboundedOp (conj ∘ m)`, so
  `(f(A))† = (conj f)(A)`, and for real-valued Borel `f`,
  `f(A)` is **self-adjoint**; for real `f : ℝ → ℝ`,
  `f(A) = diagStoneOp (f ∘ a)`, inheriting essential
  self-adjointness on the finite-support core, and
  `id(A) = A`;
* **composition**: `g(f(A)) = (g ∘ f)(A)` for Borel
  `f : ℝ → ℝ` (unbounded allowed) and Borel `g : ℝ → ℂ`
  (unbounded allowed), in diagonal-seat form
  `diagBorelUnbounded (f ∘ a) g = diagBorelUnbounded a (g ∘ f)`,
  and the real–real form; this extends the bounded
  composition law of the previous brick, where `g` had to
  be bounded;
* product and sum are **extensions, not equalities**:
  `f(A) + g(A) ≤ (f + g)(A)` as `LinearPMap`s, and if
  `x ∈ D(g(A))` with `g(A) x ∈ D(f(A))` then
  `x ∈ D((f g)(A))` with `(f g)(A) x = f(A) (g(A) x)`;
  scalar multiples likewise, with equality for `c ≠ 0`;
* the bounded calculus is recovered: if `f` is bounded on
  the seat then `D(f(A)) = ⊤` and `f(A)` agrees everywhere
  with the bounded operator `diagBorel a f` of the
  previous brick; bounded Borel operators preserve
  `D(f(A))` and commute with `f(A)` there;
* the calculus still sees only the seat: `f = g` on
  `range a` gives `f(A) = g(A)`, measurability being data
  of the proof, not of the operator.

Kills at full volume: if `f ∘ a` is unbounded on the seat
then `f(A)` has **no bounded everywhere-defined
extension** (agreeing on `D(f(A))`, indeed already on
basis vectors), and its domain is a **proper** dense
subdomain, `D(f(A)) ≠ ⊤` (closed graph: everywhere
defined would make it bounded). In particular for
unbounded `a`, `id(A) = A` and `(u ↦ u²)(A)` have no
bounded extension and proper domains. The zero scalar
kill: `0 • f(A) ≠ (0 • f)(A)` in that case — the left side
keeps the proper domain `D(f(A))`, the right side is
everywhere defined — so scalar multiplication of
unbounded operators does not naively commute with the
calculus at `c = 0`.

FENCE ON ITS FACE: the diagonal spectral seat only —
`ℓ²(ℕ; ℂ)` with a real eigenvalue sequence `a`, where the
spectral theorem is explicit. This is **not** a general
spectral theorem, **not** a Borel functional calculus for
a general unbounded self-adjoint `LinearPMap`, and not a
continuum statement. FRONTIER, named not claimed: Mathlib
at this pin has no spectral measure / projection-valued
measure and no Borel functional calculus for general
unbounded self-adjoint operators, so `f(A)` for a general
`A` (in particular the field/momentum operators of the
earlier seats) as `∫ f(u) dP(u)`, countable additivity of
`P` as a projection-valued measure, and the passage from
this seat to continuum spacetime fields remain frontier.
No continuum spacetime field, no OS bundle inhabited, no
represented-theory mass gap, NOT continuum
QFT/Yang--Mills/Clay. Euclidean covariance (E1) stands.
-/

open Filter Topology
open scoped LinearPMap ENNReal

namespace ThetLogos

/-! ## The general diagonal `LinearPMap` of an arbitrary symbol -/

/-- The maximal domain of the diagonal operator with
symbol `m : ℕ → ℂ`: `{x | (mₙ xₙ) ∈ ℓ²}`, stated as
existence of the image vector. -/
def diagUnboundedDom (m : ℕ → ℂ) : Submodule ℂ DiagStoneH where
  carrier := {x | ∃ y : DiagStoneH, ∀ n, y n = m n * x n}
  zero_mem' := ⟨0, fun n => by simp⟩
  add_mem' := by
    rintro x y ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨u + v, fun n => ?_⟩
    change u n + v n = m n * (x n + y n)
    rw [hu n, hv n, mul_add]
  smul_mem' := by
    rintro c x ⟨u, hu⟩
    refine ⟨c • u, fun n => ?_⟩
    change c * u n = m n * (c * x n)
    rw [hu n]
    ring

/-- The diagonal operator with arbitrary (possibly
unbounded) symbol `m : ℕ → ℂ`, as a `LinearPMap` on its
maximal domain. -/
noncomputable def diagUnboundedOp (m : ℕ → ℂ) :
    DiagStoneH →ₗ.[ℂ] DiagStoneH where
  domain := diagUnboundedDom m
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
        change m n * (x.1 n + y.1 n)
            = m n * x.1 n + m n * y.1 n
        rw [mul_add]
      map_smul' := fun c x => by
        ext n
        have h1 := Classical.choose_spec (c • x).2 n
        have h2 := Classical.choose_spec x.2 n
        change (Classical.choose (c • x).2) n
            = c * (Classical.choose x.2) n
        rw [h1, h2]
        change m n * (c * x.1 n) = c * (m n * x.1 n)
        ring }

@[simp]
theorem diagUnboundedOp_apply_coord (m : ℕ → ℂ)
    (x : (diagUnboundedOp m).domain) (n : ℕ) :
    diagUnboundedOp m x n = m n * x.1 n :=
  Classical.choose_spec x.2 n

theorem diagUnboundedOp_domain (m : ℕ → ℂ) :
    (diagUnboundedOp m).domain = diagUnboundedDom m := rfl

/-- Domain membership is square-summability of the
symbol-weighted coordinates. -/
theorem diagUnbounded_mem_dom_iff (m : ℕ → ℂ)
    (x : DiagStoneH) :
    x ∈ diagUnboundedDom m
      ↔ Summable fun n => ‖m n * x n‖ ^ 2 := by
  constructor
  · rintro ⟨y, hy⟩
    refine (diagStone_summable_norm_sq y).congr fun n => ?_
    rw [hy n]
  · intro h
    refine ⟨⟨fun n => m n * x n, ?_⟩, fun n => rfl⟩
    apply memℓp_gen
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
    rw [h2]
    refine h.congr fun n => ?_
    rw [Real.rpow_two]

/-- Domain membership is `(mₙ xₙ) ∈ ℓ²`, in `Memℓp` form:
the domain is exactly `{x | (mₙ xₙ) ∈ ℓ²}`. -/
theorem diagUnbounded_mem_dom_iff_memℓp (m : ℕ → ℂ)
    (x : DiagStoneH) :
    x ∈ diagUnboundedDom m
      ↔ Memℓp (fun n => m n * x n) 2 := by
  rw [diagUnbounded_mem_dom_iff]
  constructor
  · intro h
    apply memℓp_gen
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
    rw [h2]
    refine h.congr fun n => ?_
    rw [Real.rpow_two]
  · intro h
    have h' := h.summable (show 0 < (2 : ℝ≥0∞).toReal by simp)
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
    rw [h2] at h'
    refine h'.congr fun n => ?_
    rw [Real.rpow_two]

theorem diagUnboundedFiniteSupport_le_dom (m : ℕ → ℂ) :
    diagStoneFiniteSupport ≤ diagUnboundedDom m := by
  rintro x ⟨s, hs⟩
  refine ⟨⟨fun n => m n * x n, ?_⟩, fun n => rfl⟩
  apply memℓp_gen
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [h2]
  refine summable_of_ne_finset_zero (s := s) fun n hn => ?_
  rw [hs n hn]
  simp

theorem diagUnboundedOp_basis_mem (m : ℕ → ℂ) (n : ℕ) :
    diagStoneBasis n ∈ (diagUnboundedOp m).domain :=
  diagUnboundedFiniteSupport_le_dom m
    (diagStoneBasis_mem_finiteSupport n)

theorem diagUnboundedOp_dense_dom (m : ℕ → ℂ) :
    Dense ((diagUnboundedOp m).domain : Set DiagStoneH) :=
  Dense.mono (fun _ hx =>
    diagUnboundedFiniteSupport_le_dom m hx)
    diagStone_dense_finiteSupport

/-- Basis vectors are eigenvectors: `M eₙ = mₙ • eₙ`. -/
theorem diagUnboundedOp_basis (m : ℕ → ℂ) (n : ℕ) :
    diagUnboundedOp m ⟨diagStoneBasis n,
        diagUnboundedOp_basis_mem m n⟩
      = m n • diagStoneBasis n := by
  ext k
  rw [diagUnboundedOp_apply_coord]
  change m k * diagStoneBasis n k
      = m n * diagStoneBasis n k
  rw [diagStoneBasis_apply]
  by_cases hk : k = n
  · subst hk
    simp
  · simp [hk]

/-- The operator is determined by its symbol. -/
theorem diagUnboundedOp_ext {m k : ℕ → ℂ}
    (h : ∀ n, m n = k n) :
    diagUnboundedOp m = diagUnboundedOp k := by
  have hmk : m = k := funext h
  rw [hmk]

/-- Squared norm of the image, coordinate form. -/
theorem diagUnboundedOp_norm_sq (m : ℕ → ℂ)
    (x : (diagUnboundedOp m).domain) :
    ‖diagUnboundedOp m x‖ ^ 2
      = ∑' n : ℕ, ‖m n * x.1 n‖ ^ 2 := by
  rw [diagStone_norm_sq]
  exact tsum_congr fun n => by
    rw [diagUnboundedOp_apply_coord]

/-! ## Adjoint, self-adjointness, closedness -/

/-- The conjugate-symbol operator is a formal adjoint. -/
theorem diagUnboundedOp_formalAdjoint (m : ℕ → ℂ) :
    (diagUnboundedOp m).IsFormalAdjoint
      (diagUnboundedOp fun n => (starRingEnd ℂ) (m n)) := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  rw [diagUnboundedOp_apply_coord,
    diagUnboundedOp_apply_coord]
  simp only [RCLike.inner_apply, map_mul]
  ring

/-- Testing against `eₙ` reads off the adjoint's
coordinates: `(M† y)ₙ = conj (mₙ) yₙ`. -/
theorem diagUnboundedOp_adjoint_apply_coord (m : ℕ → ℂ)
    (y : (diagUnboundedOp m)†.domain) (n : ℕ) :
    (diagUnboundedOp m)† y n
      = (starRingEnd ℂ) (m n) * y.1 n := by
  have hform := LinearPMap.adjoint_isFormalAdjoint
    (diagUnboundedOp_dense_dom m) y
    ⟨diagStoneBasis n, diagUnboundedOp_basis_mem m n⟩
  rw [diagUnboundedOp_basis] at hform
  have hleft : inner ℂ ((diagUnboundedOp m)† y)
        (diagStoneBasis n)
      = (starRingEnd ℂ) ((diagUnboundedOp m)† y n) := by
    rw [diagStoneBasis, lp.inner_single_right]
    simp [RCLike.inner_apply]
  have hright : inner ℂ y.1 (m n • diagStoneBasis n)
      = m n * (starRingEnd ℂ) (y.1 n) := by
    rw [inner_smul_right, diagStoneBasis,
      lp.inner_single_right]
    simp [RCLike.inner_apply]
  rw [hleft, hright] at hform
  have hconj := congrArg (starRingEnd ℂ) hform
  simp only [Complex.conj_conj, map_mul] at hconj
  exact hconj

/-- **The adjoint conjugates the symbol**:
`(diagUnboundedOp m)† = diagUnboundedOp (conj ∘ m)`,
with maximal domain on both sides. -/
theorem diagUnboundedOp_adjoint_eq (m : ℕ → ℂ) :
    (diagUnboundedOp m)†
      = diagUnboundedOp (fun n => (starRingEnd ℂ) (m n)) := by
  apply le_antisymm
  · refine ⟨fun y hy => ?_, fun {x y} hxy => ?_⟩
    · exact ⟨(diagUnboundedOp m)† ⟨y, hy⟩,
        fun n => diagUnboundedOp_adjoint_apply_coord m
          ⟨y, hy⟩ n⟩
    · ext n
      rw [diagUnboundedOp_adjoint_apply_coord,
        diagUnboundedOp_apply_coord, hxy]
  · exact (diagUnboundedOp_formalAdjoint m).le_adjoint
      (diagUnboundedOp_dense_dom m)

/-- A real symbol gives a self-adjoint operator. -/
theorem diagUnboundedOp_isSelfAdjoint_of_real
    {m : ℕ → ℂ} (hreal : ∀ n, (starRingEnd ℂ) (m n) = m n) :
    IsSelfAdjoint (diagUnboundedOp m) := by
  rw [LinearPMap.isSelfAdjoint_def,
    diagUnboundedOp_adjoint_eq]
  exact diagUnboundedOp_ext hreal

/-- Every diagonal symbol operator is closed: it is the
adjoint of the conjugate-symbol operator. -/
theorem diagUnboundedOp_isClosed (m : ℕ → ℂ) :
    (diagUnboundedOp m).IsClosed := by
  have heq : diagUnboundedOp m
      = (diagUnboundedOp
          (fun n => (starRingEnd ℂ) (m n)))† := by
    rw [diagUnboundedOp_adjoint_eq]
    exact diagUnboundedOp_ext fun n => by simp
  rw [heq]
  exact LinearPMap.adjoint_isClosed
    (diagUnboundedOp_dense_dom _)

/-! ## The finite-support core -/

theorem diagUnboundedOp_le_closure_core (m : ℕ → ℂ) :
    diagUnboundedOp m
      ≤ ((diagUnboundedOp m).domRestrict
          diagStoneFiniteSupport).closure := by
  have hclosable : ((diagUnboundedOp m).domRestrict
      diagStoneFiniteSupport).IsClosable :=
    (diagUnboundedOp_isClosed m).isClosable.leIsClosable
      LinearPMap.domRestrict_le
  refine ⟨fun x hx => ?_, fun {x y} hxy => ?_⟩
  · have hgraph : (x, diagUnboundedOp m ⟨x, hx⟩)
        ∈ closure (((diagUnboundedOp m).domRestrict
            diagStoneFiniteSupport).graph :
            Set (DiagStoneH × DiagStoneH)) := by
      have htend : Tendsto (fun N : ℕ =>
            (diagStoneTruncVec x N,
              diagUnboundedOp m ⟨diagStoneTruncVec x N,
                diagUnboundedFiniteSupport_le_dom m
                  (diagStoneTruncVec_mem_finiteSupport
                    x N)⟩))
          atTop (𝓝 (x, diagUnboundedOp m ⟨x, hx⟩)) := by
        refine Tendsto.prodMk_nhds
          (diagStone_tendsto_truncVec x) ?_
        have hAx : ∀ N : ℕ,
            diagUnboundedOp m ⟨diagStoneTruncVec x N,
                diagUnboundedFiniteSupport_le_dom m
                  (diagStoneTruncVec_mem_finiteSupport
                    x N)⟩
              = diagStoneTruncVec
                  (diagUnboundedOp m ⟨x, hx⟩) N := by
          intro N
          ext n
          rw [diagUnboundedOp_apply_coord,
            diagStoneTruncVec_apply,
            diagStoneTruncVec_apply,
            diagUnboundedOp_apply_coord]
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
            diagUnboundedFiniteSupport_le_dom m
              (diagStoneTruncVec_mem_finiteSupport
                x N)⟩⟩, rfl,
          LinearPMap.domRestrict_apply rfl⟩
    have hmem : (x, diagUnboundedOp m ⟨x, hx⟩)
        ∈ ((diagUnboundedOp m).domRestrict
            diagStoneFiniteSupport).closure.graph := by
      rw [← hclosable.graph_closure_eq_closure_graph]
      exact hgraph
    rw [LinearPMap.mem_graph_iff] at hmem
    obtain ⟨y, hy1, -⟩ := hmem
    change y.1 = x at hy1
    rw [← hy1]
    exact y.2
  · have hle : ((diagUnboundedOp m).domRestrict
          diagStoneFiniteSupport).closure
        ≤ diagUnboundedOp m := by
      have hmono := LinearPMap.IsClosable.closure_mono
        (diagUnboundedOp_isClosed m).isClosable
        (LinearPMap.domRestrict_le :
          (diagUnboundedOp m).domRestrict
              diagStoneFiniteSupport
            ≤ diagUnboundedOp m)
      rwa [stone_closed_closure_eq
        (diagUnboundedOp_isClosed m)] at hmono
    exact (hle.2 hxy.symm).symm

/-- Finite-support vectors are a core of every diagonal
symbol operator. -/
theorem diagUnboundedOp_hasCore (m : ℕ → ℂ) :
    (diagUnboundedOp m).HasCore diagStoneFiniteSupport := by
  refine ⟨diagUnboundedFiniteSupport_le_dom m, ?_⟩
  apply le_antisymm
  · have hmono := LinearPMap.IsClosable.closure_mono
      (diagUnboundedOp_isClosed m).isClosable
      (LinearPMap.domRestrict_le :
        (diagUnboundedOp m).domRestrict
            diagStoneFiniteSupport
          ≤ diagUnboundedOp m)
    rwa [stone_closed_closure_eq
      (diagUnboundedOp_isClosed m)] at hmono
  · exact diagUnboundedOp_le_closure_core m

/-! ## Bounded symbols, product, sum, scalar multiples -/

/-- A bounded symbol is everywhere defined. -/
theorem diagUnboundedOp_domain_eq_top_of_bounded
    {m : ℕ → ℂ} {C : ℝ} (hm : ∀ n, ‖m n‖ ≤ C) :
    (diagUnboundedOp m).domain = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro x
  exact ⟨diagMul m hm x, fun n => rfl⟩

/-- On a bounded symbol the unbounded operator agrees
with the bounded multiplier everywhere. -/
theorem diagUnboundedOp_apply_eq_diagMul
    {m : ℕ → ℂ} {C : ℝ} (hm : ∀ n, ‖m n‖ ≤ C)
    (x : DiagStoneH) :
    diagUnboundedOp m
        ⟨x, by
          rw [diagUnboundedOp_domain_eq_top_of_bounded hm]
          exact Submodule.mem_top⟩
      = diagMul m hm x := by
  ext n
  rw [diagUnboundedOp_apply_coord, diagMul_apply_coord]

/-- Product: `(m k)(A)` extends the composition, in the
only sense available for partial operators: wherever the
composition is defined, the product operator is defined
and agrees. -/
theorem diagUnboundedOp_mul_apply_of_mem
    (m k : ℕ → ℂ) {x : DiagStoneH}
    (hx : x ∈ (diagUnboundedOp k).domain)
    (hkx : diagUnboundedOp k ⟨x, hx⟩
      ∈ (diagUnboundedOp m).domain) :
    ∃ h : x ∈ (diagUnboundedOp (fun n => m n * k n)).domain,
      diagUnboundedOp (fun n => m n * k n) ⟨x, h⟩
        = diagUnboundedOp m
            ⟨diagUnboundedOp k ⟨x, hx⟩, hkx⟩ := by
  refine ⟨⟨diagUnboundedOp m
      ⟨diagUnboundedOp k ⟨x, hx⟩, hkx⟩, fun n => ?_⟩, ?_⟩
  · rw [diagUnboundedOp_apply_coord,
      diagUnboundedOp_apply_coord]
    ring
  · ext n
    rw [diagUnboundedOp_apply_coord,
      diagUnboundedOp_apply_coord,
      diagUnboundedOp_apply_coord]
    ring

/-- Sum: `M + K ≤ (m + k)(A)` as `LinearPMap`s — the sum
operator has the intersection domain, the symbol-sum
operator the maximal one. -/
theorem diagUnboundedOp_add_le (m k : ℕ → ℂ) :
    diagUnboundedOp m + diagUnboundedOp k
      ≤ diagUnboundedOp (fun n => m n + k n) := by
  refine ⟨fun x hx => ?_, fun {x y} hxy => ?_⟩
  · obtain ⟨hxm, hxk⟩ := hx
    obtain ⟨u, hu⟩ := hxm
    obtain ⟨v, hv⟩ := hxk
    refine ⟨u + v, fun n => ?_⟩
    change u n + v n = (m n + k n) * x n
    rw [hu n, hv n]
    ring
  · ext n
    rw [diagUnboundedOp_apply_coord]
    have hadd : (diagUnboundedOp m + diagUnboundedOp k) x
        = diagUnboundedOp m ⟨x.1, x.2.1⟩
          + diagUnboundedOp k ⟨x.1, x.2.2⟩ :=
      LinearPMap.add_apply _ _ _
    rw [hadd]
    change diagUnboundedOp m ⟨x.1, x.2.1⟩ n
        + diagUnboundedOp k ⟨x.1, x.2.2⟩ n
      = (m n + k n) * y.1 n
    rw [diagUnboundedOp_apply_coord,
      diagUnboundedOp_apply_coord, ← hxy]
    ring

/-- Scalar multiple: `c • M ≤ (c m)(A)`, with the domain
of the left side frozen at `D(M)`. -/
theorem diagUnboundedOp_smul_le (c : ℂ) (m : ℕ → ℂ) :
    c • diagUnboundedOp m
      ≤ diagUnboundedOp (fun n => c * m n) := by
  refine ⟨fun x hx => ?_, fun {x y} hxy => ?_⟩
  · obtain ⟨u, hu⟩ := hx
    refine ⟨c • u, fun n => ?_⟩
    change c * u n = (c * m n) * x n
    rw [hu n]
    ring
  · ext n
    rw [diagUnboundedOp_apply_coord, LinearPMap.smul_apply]
    change c * diagUnboundedOp m x n = (c * m n) * y.1 n
    rw [diagUnboundedOp_apply_coord, ← hxy]
    ring

/-- For `c ≠ 0` the scalar multiple is an equality: the
domains coincide. -/
theorem diagUnboundedOp_smul_eq_of_ne_zero
    {c : ℂ} (hc : c ≠ 0) (m : ℕ → ℂ) :
    c • diagUnboundedOp m
      = diagUnboundedOp (fun n => c * m n) := by
  apply LinearPMap.eq_of_le_of_domain_eq
    (diagUnboundedOp_smul_le c m)
  apply le_antisymm
  · intro x hx
    exact (diagUnboundedOp_smul_le c m).1 hx
  · intro x hx
    rw [LinearPMap.smul_domain]
    obtain ⟨u, hu⟩ := hx
    refine ⟨c⁻¹ • u, fun n => ?_⟩
    change c⁻¹ * u n = m n * x n
    rw [hu n,
      show c⁻¹ * ((c * m n) * x n)
          = (c⁻¹ * c) * (m n * x n) by ring,
      inv_mul_cancel₀ hc, one_mul]

/-- Bounded multipliers preserve the domain and commute
with the unbounded operator there. -/
theorem diagMul_mem_dom_diagUnboundedOp
    {k : ℕ → ℂ} {C : ℝ} (hk : ∀ n, ‖k n‖ ≤ C)
    (m : ℕ → ℂ) {x : DiagStoneH}
    (hx : x ∈ (diagUnboundedOp m).domain) :
    diagMul k hk x ∈ (diagUnboundedOp m).domain :=
  ⟨diagMul k hk (diagUnboundedOp m ⟨x, hx⟩), fun n => by
    rw [diagMul_apply_coord, diagMul_apply_coord,
      diagUnboundedOp_apply_coord]
    ring⟩

theorem diagMul_op_commute_diagUnboundedOp
    {k : ℕ → ℂ} {C : ℝ} (hk : ∀ n, ‖k n‖ ≤ C)
    (m : ℕ → ℂ) {x : DiagStoneH}
    (hx : x ∈ (diagUnboundedOp m).domain) :
    diagUnboundedOp m
        ⟨diagMul k hk x,
          diagMul_mem_dom_diagUnboundedOp hk m hx⟩
      = diagMul k hk (diagUnboundedOp m ⟨x, hx⟩) := by
  ext n
  rw [diagUnboundedOp_apply_coord, diagMul_apply_coord,
    diagMul_apply_coord, diagUnboundedOp_apply_coord]
  ring

/-! ## Kills: unbounded symbol, no bounded extension, proper domain -/

/-- Kill: an unbounded symbol has no bounded
everywhere-defined extension agreeing on its domain —
the basis vectors already forbid it. -/
theorem diagUnboundedOp_no_bounded_extension
    {m : ℕ → ℂ} (hm : ∀ C : ℝ, ∃ n, C < ‖m n‖) :
    ¬ ∃ B : DiagStoneH →L[ℂ] DiagStoneH,
      ∀ x : (diagUnboundedOp m).domain, B x.1
        = diagUnboundedOp m x := by
  rintro ⟨B, hB⟩
  obtain ⟨n, hn⟩ := hm ‖B‖
  have hnorm : ‖diagUnboundedOp m
        ⟨diagStoneBasis n,
          diagUnboundedOp_basis_mem m n⟩‖ = ‖m n‖ := by
    rw [diagUnboundedOp_basis, norm_smul,
      diagStone_norm_basis, mul_one]
  have hle := B.le_opNorm (diagStoneBasis n)
  rw [hB ⟨diagStoneBasis n,
      diagUnboundedOp_basis_mem m n⟩,
    hnorm, diagStone_norm_basis, mul_one] at hle
  linarith

/-- Kill: an unbounded symbol has a **proper** domain.
Everywhere defined plus closed graph would be a bounded
extension, which the previous kill forbids. So the domain
restriction in `f(A)` is real, not a formality. -/
theorem diagUnboundedOp_domain_ne_top_of_unbounded
    {m : ℕ → ℂ} (hm : ∀ C : ℝ, ∃ n, C < ‖m n‖) :
    (diagUnboundedOp m).domain ≠ ⊤ := by
  intro hdom
  set L : DiagStoneH →ₗ[ℂ] DiagStoneH :=
    (diagUnboundedOp m).toFun.comp
      (LinearEquiv.ofTop _ hdom).symm.toLinearMap with hL
  have hLapply : ∀ x : DiagStoneH, ∀ hx : x ∈ (diagUnboundedOp m).domain,
      L x = diagUnboundedOp m ⟨x, hx⟩ := by
    intro x hx
    have hsub : (LinearEquiv.ofTop _ hdom).symm x = ⟨x, hx⟩ :=
      Subtype.ext rfl
    simp [hL, hsub]
  have hgraph : IsClosed (L.graph : Set (DiagStoneH × DiagStoneH)) := by
    have hset : (L.graph : Set (DiagStoneH × DiagStoneH))
        = ((diagUnboundedOp m).graph :
            Set (DiagStoneH × DiagStoneH)) := by
      ext ⟨x, y⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff,
        LinearPMap.mem_graph_iff]
      constructor
      · intro hy
        refine ⟨⟨x, hdom.symm ▸ Submodule.mem_top⟩, rfl, ?_⟩
        rw [hy, hLapply]
      · rintro ⟨z, hz1, hz2⟩
        change z.1 = x at hz1
        rw [← hz2, ← hz1, hLapply]
    rw [hset]
    exact diagUnboundedOp_isClosed m
  refine diagUnboundedOp_no_bounded_extension hm
    ⟨ContinuousLinearMap.ofIsClosedGraph hgraph, fun x => ?_⟩
  rw [ContinuousLinearMap.coeFn_ofIsClosedGraph]
  exact hLapply x.1 x.2

/-- Kill: the zero scalar does not commute with the
calculus. `0 • M` keeps the proper domain `D(M)`, while
the zero symbol is everywhere defined. -/
theorem diagUnboundedOp_zero_smul_ne
    {m : ℕ → ℂ} (hm : ∀ C : ℝ, ∃ n, C < ‖m n‖) :
    (0 : ℂ) • diagUnboundedOp m
      ≠ diagUnboundedOp (fun n => (0 : ℂ) * m n) := by
  intro heq
  have hdom := congrArg LinearPMap.domain heq
  rw [LinearPMap.smul_domain] at hdom
  refine diagUnboundedOp_domain_ne_top_of_unbounded hm ?_
  rw [hdom]
  exact diagUnboundedOp_domain_eq_top_of_bounded
    (C := 0) (fun n => by simp)

/-! ## The unbounded Borel calculus `f(A)` -/

/-- The unbounded Borel functional calculus at the
diagonal seat: for Borel `f : ℝ → ℂ` with **no
boundedness hypothesis**, `f(A)` is the diagonal
`LinearPMap` with symbol `f (a n)`, on domain
`{x | (f (a n) * x n) ∈ ℓ²}`. Measurability is data of
the proof, not of the operator
(`diagBorelUnbounded_ext_of_eqOn_range`). -/
noncomputable def diagBorelUnbounded (a : ℕ → ℝ)
    (f : ℝ → ℂ) (_hf : Measurable f) :
    DiagStoneH →ₗ.[ℂ] DiagStoneH :=
  diagUnboundedOp (fun n => f (a n))

@[simp]
theorem diagBorelUnbounded_apply_coord (a : ℕ → ℝ)
    (f : ℝ → ℂ) (hf : Measurable f)
    (x : (diagBorelUnbounded a f hf).domain) (n : ℕ) :
    diagBorelUnbounded a f hf x n = f (a n) * x.1 n :=
  diagUnboundedOp_apply_coord _ x n

/-- **The domain, exactly**: `x ∈ D(f(A))` iff
`(f (a n) * x n) ∈ ℓ²`. -/
theorem diagBorelUnbounded_mem_dom_iff_memℓp
    (a : ℕ → ℝ) (f : ℝ → ℂ) (hf : Measurable f)
    (x : DiagStoneH) :
    x ∈ (diagBorelUnbounded a f hf).domain
      ↔ Memℓp (fun n => f (a n) * x n) 2 :=
  diagUnbounded_mem_dom_iff_memℓp _ x

theorem diagBorelUnbounded_mem_dom_iff_summable
    (a : ℕ → ℝ) (f : ℝ → ℂ) (hf : Measurable f)
    (x : DiagStoneH) :
    x ∈ (diagBorelUnbounded a f hf).domain
      ↔ Summable fun n => ‖f (a n) * x n‖ ^ 2 :=
  diagUnbounded_mem_dom_iff _ x

/-- The calculus sees only the seat: functions agreeing
on `range a` give the same unbounded operator. -/
theorem diagBorelUnbounded_ext_of_eqOn_range
    (a : ℕ → ℝ) {f g : ℝ → ℂ}
    (hf : Measurable f) (hg : Measurable g)
    (h : ∀ n : ℕ, f (a n) = g (a n)) :
    diagBorelUnbounded a f hf
      = diagBorelUnbounded a g hg :=
  diagUnboundedOp_ext h

theorem diagBorelUnbounded_dense_dom (a : ℕ → ℝ)
    (f : ℝ → ℂ) (hf : Measurable f) :
    Dense ((diagBorelUnbounded a f hf).domain :
      Set DiagStoneH) :=
  diagUnboundedOp_dense_dom _

theorem diagBorelUnbounded_isClosed (a : ℕ → ℝ)
    (f : ℝ → ℂ) (hf : Measurable f) :
    (diagBorelUnbounded a f hf).IsClosed :=
  diagUnboundedOp_isClosed _

theorem diagBorelUnbounded_hasCore (a : ℕ → ℝ)
    (f : ℝ → ℂ) (hf : Measurable f) :
    (diagBorelUnbounded a f hf).HasCore
      diagStoneFiniteSupport :=
  diagUnboundedOp_hasCore _

/-- Basis vectors are eigenvectors of `f(A)`. -/
theorem diagBorelUnbounded_basis (a : ℕ → ℝ)
    (f : ℝ → ℂ) (hf : Measurable f) (n : ℕ) :
    diagBorelUnbounded a f hf
        ⟨diagStoneBasis n,
          diagUnboundedOp_basis_mem _ n⟩
      = f (a n) • diagStoneBasis n :=
  diagUnboundedOp_basis _ n

/-- **Adjoint of the calculus**: `(f(A))† = (conj f)(A)`. -/
theorem diagBorelUnbounded_adjoint_eq (a : ℕ → ℝ)
    (f : ℝ → ℂ) (hf : Measurable f) :
    (diagBorelUnbounded a f hf)†
      = diagBorelUnbounded a (fun u => star (f u))
          (continuous_star.measurable.comp hf) :=
  diagUnboundedOp_adjoint_eq _

/-- Real-valued Borel `f` gives self-adjoint `f(A)`,
however unbounded `f` is. -/
theorem diagBorelUnbounded_isSelfAdjoint_of_real
    (a : ℕ → ℝ) {f : ℝ → ℂ} (hf : Measurable f)
    (hreal : ∀ u : ℝ, star (f u) = f u) :
    IsSelfAdjoint (diagBorelUnbounded a f hf) :=
  diagUnboundedOp_isSelfAdjoint_of_real
    (fun n => hreal (a n))

/-! ## Composition, product, sum for the unbounded calculus -/

/-- **Composition law, unbounded on both sides**:
`g(f(A)) = (g ∘ f)(A)` for Borel `f : ℝ → ℝ` and Borel
`g : ℝ → ℂ`, neither assumed bounded. This extends the
bounded composition law, where `g` had to be bounded. -/
theorem diagBorelUnbounded_comp (a : ℕ → ℝ)
    {f : ℝ → ℝ} {g : ℝ → ℂ}
    (hf : Measurable f) (hg : Measurable g) :
    diagBorelUnbounded (fun n => f (a n)) g hg
      = diagBorelUnbounded a (g ∘ f) (hg.comp hf) :=
  diagUnboundedOp_ext fun _ => rfl

/-- Product: `(f g)(A)` extends the composition wherever
the composition is defined. -/
theorem diagBorelUnbounded_mul_apply_of_mem
    (a : ℕ → ℝ) {f g : ℝ → ℂ}
    (hf : Measurable f) (hg : Measurable g)
    {x : DiagStoneH}
    (hx : x ∈ (diagBorelUnbounded a g hg).domain)
    (hkx : diagBorelUnbounded a g hg ⟨x, hx⟩
      ∈ (diagBorelUnbounded a f hf).domain) :
    ∃ h : x ∈ (diagBorelUnbounded a (fun u => f u * g u)
        (hf.mul hg)).domain,
      diagBorelUnbounded a (fun u => f u * g u)
          (hf.mul hg) ⟨x, h⟩
        = diagBorelUnbounded a f hf
            ⟨diagBorelUnbounded a g hg ⟨x, hx⟩, hkx⟩ :=
  diagUnboundedOp_mul_apply_of_mem _ _ hx hkx

/-- Sum: `f(A) + g(A) ≤ (f + g)(A)` as `LinearPMap`s. -/
theorem diagBorelUnbounded_add_le (a : ℕ → ℝ)
    {f g : ℝ → ℂ} (hf : Measurable f) (hg : Measurable g) :
    diagBorelUnbounded a f hf + diagBorelUnbounded a g hg
      ≤ diagBorelUnbounded a (fun u => f u + g u)
          (hf.add hg) :=
  diagUnboundedOp_add_le _ _

/-- Bounded Borel operators preserve `D(f(A))` and commute
with `f(A)` there: the bounded calculus of the previous
brick sits inside the commutant of the unbounded one. -/
theorem diagBorel_mem_dom_diagBorelUnbounded
    (a : ℕ → ℝ) {f g : ℝ → ℂ} {C : ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hbg : ∀ u : ℝ, ‖g u‖ ≤ C)
    {x : DiagStoneH}
    (hx : x ∈ (diagBorelUnbounded a f hf).domain) :
    diagBorel a g hg hbg x
      ∈ (diagBorelUnbounded a f hf).domain :=
  diagMul_mem_dom_diagUnboundedOp
    (fun n => hbg (a n)) _ hx

theorem diagBorel_op_commute_diagBorelUnbounded
    (a : ℕ → ℝ) {f g : ℝ → ℂ} {C : ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hbg : ∀ u : ℝ, ‖g u‖ ≤ C)
    {x : DiagStoneH}
    (hx : x ∈ (diagBorelUnbounded a f hf).domain) :
    diagBorelUnbounded a f hf
        ⟨diagBorel a g hg hbg x,
          diagBorel_mem_dom_diagBorelUnbounded
            a hf hg hbg hx⟩
      = diagBorel a g hg hbg
          (diagBorelUnbounded a f hf ⟨x, hx⟩) :=
  diagMul_op_commute_diagUnboundedOp
    (fun n => hbg (a n)) _ hx

/-! ## Recovery of the bounded calculus -/

/-- If `f` is bounded, `D(f(A)) = ⊤`: the domain
restriction evaporates exactly when it should. -/
theorem diagBorelUnbounded_domain_eq_top_of_bounded
    (a : ℕ → ℝ) {f : ℝ → ℂ} {C : ℝ}
    (hf : Measurable f) (hbf : ∀ u : ℝ, ‖f u‖ ≤ C) :
    (diagBorelUnbounded a f hf).domain = ⊤ :=
  diagUnboundedOp_domain_eq_top_of_bounded
    (fun n => hbf (a n))

/-- If `f` is bounded, the unbounded `f(A)` agrees
everywhere with the bounded operator `diagBorel a f` of
`SpectralBorelCalculusSeatPin`: one calculus, two
regimes. -/
theorem diagBorelUnbounded_apply_eq_diagBorel_of_bounded
    (a : ℕ → ℝ) {f : ℝ → ℂ} {C : ℝ}
    (hf : Measurable f) (hbf : ∀ u : ℝ, ‖f u‖ ≤ C)
    (x : DiagStoneH) :
    diagBorelUnbounded a f hf
        ⟨x, by
          rw [diagBorelUnbounded_domain_eq_top_of_bounded
            a hf hbf]
          exact Submodule.mem_top⟩
      = diagBorel a f hf hbf x :=
  diagUnboundedOp_apply_eq_diagMul (fun n => hbf (a n)) x

/-! ## The real calculus: `f(A) = diagStoneOp (f ∘ a)` -/

/-- The real unbounded Borel calculus: `f(A)` for Borel
`f : ℝ → ℝ`, no boundedness assumed. -/
noncomputable def diagBorelUnboundedReal (a : ℕ → ℝ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    DiagStoneH →ₗ.[ℂ] DiagStoneH :=
  diagBorelUnbounded a (fun u => (f u : ℂ))
    ((Complex.continuous_ofReal.measurable).comp hf)

/-- Real `f(A)` is the diagonal operator of the composed
eigenvalue sequence: `f(A) = diagStoneOp (f ∘ a)`. -/
theorem diagBorelUnboundedReal_eq_diagStoneOp
    (a : ℕ → ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    diagBorelUnboundedReal a f hf
      = diagStoneOp (fun n => f (a n)) := by
  unfold diagBorelUnboundedReal
  apply LinearPMap.ext
  · apply Submodule.ext
    intro x
    exact Iff.rfl
  · intro x _ _
    ext n
    rw [diagBorelUnbounded_apply_coord,
      diagStoneOp_apply_coord]

/-- Real Borel `f` gives self-adjoint `f(A)`. -/
theorem diagBorelUnboundedReal_isSelfAdjoint
    (a : ℕ → ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    IsSelfAdjoint (diagBorelUnboundedReal a f hf) := by
  rw [diagBorelUnboundedReal_eq_diagStoneOp]
  exact diagStoneOp_isSelfAdjoint _

/-- Essential self-adjointness on the finite-support core,
inherited from the Stone seat. -/
theorem diagBorelUnboundedReal_core_essential
    (a : ℕ → ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    ((diagBorelUnboundedReal a f hf).domRestrict
        diagStoneFiniteSupport).closure
      = ((diagBorelUnboundedReal a f hf).domRestrict
          diagStoneFiniteSupport)† := by
  rw [diagBorelUnboundedReal_eq_diagStoneOp]
  exact diagStoneOp_core_essential_self_adjoint _

/-- Kill, inherited: the finite-support restriction of
real `f(A)` is not closed — essential self-adjointness,
not self-adjointness on the core. -/
theorem diagBorelUnboundedReal_core_not_isClosed
    (a : ℕ → ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    ¬ ((diagBorelUnboundedReal a f hf).domRestrict
        diagStoneFiniteSupport).IsClosed := by
  rw [diagBorelUnboundedReal_eq_diagStoneOp]
  exact diagStoneOp_core_not_isClosed _

/-- `id(A) = A`: the identity function, Borel and
unbounded, recovers the diagonal operator itself. -/
theorem diagBorelUnboundedReal_id (a : ℕ → ℝ) :
    diagBorelUnboundedReal a id measurable_id
      = diagStoneOp a := by
  rw [diagBorelUnboundedReal_eq_diagStoneOp]
  rfl

/-- Composition, real–real form: `g(f(A)) = (g ∘ f)(A)`
for unbounded Borel `f g : ℝ → ℝ`. -/
theorem diagBorelUnboundedReal_comp (a : ℕ → ℝ)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    diagBorelUnboundedReal (fun n => f (a n)) g hg
      = diagBorelUnboundedReal a (g ∘ f) (hg.comp hf) := by
  rw [diagBorelUnboundedReal_eq_diagStoneOp,
    diagBorelUnboundedReal_eq_diagStoneOp]
  rfl

/-! ## Kills for the unbounded Borel calculus -/

/-- Kill: if `f ∘ a` is unbounded on the seat, `f(A)` has
no bounded everywhere-defined extension. Boundedness in
the previous brick was necessary, and here is the
operator that lives beyond it. -/
theorem diagBorelUnbounded_no_bounded_extension
    (a : ℕ → ℝ) (f : ℝ → ℂ) (hf : Measurable f)
    (hfu : ∀ C : ℝ, ∃ n : ℕ, C < ‖f (a n)‖) :
    ¬ ∃ B : DiagStoneH →L[ℂ] DiagStoneH,
      ∀ x : (diagBorelUnbounded a f hf).domain, B x.1
        = diagBorelUnbounded a f hf x :=
  diagUnboundedOp_no_bounded_extension hfu

/-- Kill: if `f ∘ a` is unbounded on the seat,
`D(f(A)) ≠ ⊤` — a proper dense domain. -/
theorem diagBorelUnbounded_domain_ne_top
    (a : ℕ → ℝ) (f : ℝ → ℂ) (hf : Measurable f)
    (hfu : ∀ C : ℝ, ∃ n : ℕ, C < ‖f (a n)‖) :
    (diagBorelUnbounded a f hf).domain ≠ ⊤ :=
  diagUnboundedOp_domain_ne_top_of_unbounded hfu

/-- Kill, concrete: for unbounded `a`, `(u ↦ u²)(A)` has
no bounded extension and a proper domain — polynomials
in `A` leave the bounded calculus immediately. -/
theorem diagBorelUnbounded_sq_kills (a : ℕ → ℝ)
    (ha : ∀ C : ℝ, ∃ n : ℕ, C < |a n|) :
    (¬ ∃ B : DiagStoneH →L[ℂ] DiagStoneH,
      ∀ x : (diagBorelUnboundedReal a (fun u => u ^ 2)
          (by measurability)).domain, B x.1
        = diagBorelUnboundedReal a (fun u => u ^ 2)
            (by measurability) x)
    ∧ (diagBorelUnboundedReal a (fun u => u ^ 2)
          (by measurability)).domain ≠ ⊤ := by
  have hfu : ∀ C : ℝ, ∃ n : ℕ,
      C < ‖((a n ^ 2 : ℝ) : ℂ)‖ := by
    intro C
    obtain ⟨n, hn⟩ := ha (max C 1)
    refine ⟨n, ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have h1 : (1 : ℝ) < |a n| :=
      lt_of_le_of_lt (le_max_right C 1) hn
    have hC : C < |a n| :=
      lt_of_le_of_lt (le_max_left C 1) hn
    nlinarith [abs_nonneg (a n), sq_abs (a n)]
  exact ⟨diagUnboundedOp_no_bounded_extension hfu,
    diagUnboundedOp_domain_ne_top_of_unbounded hfu⟩

/-! ## The pin -/

/-- The unbounded Borel domain seat pin, assembled: for
unbounded `a`, real Borel `f(A)` is self-adjoint on its
exact maximal domain with finite-support core,
composition holds with both functions unbounded, the
bounded calculus is recovered when `f` is bounded, and
the kills hold — no bounded extension, proper domain.
NO CLAIM, dials 1/4: diagonal seat only, no general
spectral theorem or general Borel calculus claimed. -/
theorem diagBorelUnbounded_domain_seat_pin (a : ℕ → ℝ)
    (ha : ∀ C : ℝ, ∃ n : ℕ, C < |a n|) :
    (∀ (f : ℝ → ℝ) (hf : Measurable f),
      IsSelfAdjoint (diagBorelUnboundedReal a f hf)
      ∧ (diagBorelUnboundedReal a f hf).HasCore
          diagStoneFiniteSupport
      ∧ ∀ x : DiagStoneH,
          x ∈ (diagBorelUnboundedReal a f hf).domain
            ↔ Memℓp (fun n => (f (a n) : ℂ) * x n) 2)
    ∧ (∀ {f : ℝ → ℝ} {g : ℝ → ℂ}
        (hf : Measurable f) (hg : Measurable g),
      diagBorelUnbounded (fun n => f (a n)) g hg
        = diagBorelUnbounded a (g ∘ f) (hg.comp hf))
    ∧ (∀ {f : ℝ → ℂ} {C : ℝ}
        (hf : Measurable f) (hbf : ∀ u : ℝ, ‖f u‖ ≤ C)
        (x : DiagStoneH),
      diagBorelUnbounded a f hf
          ⟨x, by
            rw [diagBorelUnbounded_domain_eq_top_of_bounded
              a hf hbf]
            exact Submodule.mem_top⟩
        = diagBorel a f hf hbf x)
    ∧ diagBorelUnboundedReal a id measurable_id
        = diagStoneOp a
    ∧ (¬ ∃ B : DiagStoneH →L[ℂ] DiagStoneH,
        ∀ x : (diagBorelUnboundedReal a id
            measurable_id).domain, B x.1
          = diagBorelUnboundedReal a id measurable_id x)
    ∧ (diagBorelUnboundedReal a id measurable_id).domain
        ≠ ⊤ := by
  have hfu : ∀ C : ℝ, ∃ n : ℕ, C < ‖((a n : ℝ) : ℂ)‖ := by
    intro C
    obtain ⟨n, hn⟩ := ha C
    exact ⟨n, by
      rwa [Complex.norm_real, Real.norm_eq_abs]⟩
  exact ⟨fun f hf => ⟨
      diagBorelUnboundedReal_isSelfAdjoint a f hf,
      diagBorelUnbounded_hasCore a _ _,
      fun x => diagBorelUnbounded_mem_dom_iff_memℓp a _ _ x⟩,
    fun hf hg => diagBorelUnbounded_comp a hf hg,
    fun hf hbf x =>
      diagBorelUnbounded_apply_eq_diagBorel_of_bounded
        a hf hbf x,
    diagBorelUnboundedReal_id a,
    diagUnboundedOp_no_bounded_extension hfu,
    diagUnboundedOp_domain_ne_top_of_unbounded hfu⟩

end ThetLogos
