import ThetLogos.WeylUnitarySeatPin

/-!
# Complex essential self-adjointness at the complex
# occupation seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledger 364 (`ComplexWeylMomentumSeatPin`) built the complex
field `φ(f) = a(f) + a†(f)` and momentum
`π(f) = (a(f) - a†(f)) / (2i)` for finite-support real test
sequences on weighted domains, symmetric, with
`[φ(f), π(g)] = i⟨f,g⟩` on the finite-support core, and
named complex essential self-adjointness as frontier.
Ledger 365 (`WeylUnitarySeatPin`) built the explicit Fock
displacement unitaries `W(α)`, the field/momentum Weyl
unitaries `U(f) = W(if)`, `V(g) = W(-g/2)`, the Weyl
relation, and generator derivatives `iφ(f)` / `iπ(g)` on the
core, still fencing essential self-adjointness and the
Stone identification. This brick closes the essential
self-adjointness frontier at this seat, fence on its face.

Route: analytic vectors plus deficiency indices, made
explicit. Finite-support core vectors are analytic for
`φ(f)` and for `π(f)`: the ledger-365 displacement series
is `∑ₙ (it)ⁿ Tⁿx / n!` on the core (with `T = φ(f)`,
resp. `π(f)`), absolutely convergent for every real `t`.
If `w` is orthogonal to the range of `T + i` (resp.
`T - i`) on the core, then `⟨w, Tⁿx⟩ = (∓i)ⁿ⟨w, x⟩` for
core `x`, so `⟨w, U(t)x⟩ = exp(±t)⟨w, x⟩`; the left side
is bounded in `t` because `U(t)` is unitary, hence
`⟨w, x⟩ = 0` for every core `x`, and density of the core
gives `w = 0`. So both deficiency ranges `Ran(T ± i)` are
dense — already for the core restriction, hence also for
the weighted-domain operator. For a densely defined
symmetric operator, density of both deficiency ranges
implies `closure T = T†`: the norm identity
`‖(T + i)x‖² = ‖Tx‖² + ‖x‖²` turns approximation of
`(T† + i)y` by `(T + i)xₙ` into graph approximation of
`y`, and density of `Ran(T - i)` kills the residual
eigenvector of `T†`. Therefore `φ(f)` and `π(f)` are
essentially self-adjoint on their weighted domains and
already on the finite-support core: the closure is
self-adjoint, finite-support vectors are a core
(`LinearPMap.HasCore`), the adjoint domain is exactly the
maximal domain `{y | formal T y ∈ ℓ²}` with the formal
coordinate action, and both deficiency indices vanish in
the range-density sense above.

Kills at full volume: essential self-adjointness is the
correct statement, not self-adjointness on the weighted
domain — for `f ≠ 0` the weighted domain is a proper
subset of the adjoint (maximal) domain, so `φ(f)` and
`π(f)` as stated on the weighted domain are neither
closed nor self-adjoint; they remain unbounded with no
bounded everywhere-defined extension (ledger 364), so the
unitaries of ledger 365 are still not formed by the
bounded-operator exponential. The displacement does not
preserve the finite-support core for nonzero parameter
(ledger 365), so analyticity of core vectors is a
convergence statement, not core invariance of `U(t)`.

FENCE ON ITS FACE: finite-support real test sequences at
the complexified completed occupation seat only. No
identification of `U(f)` / `V(g)` with
`exp(i closure φ(f))` / `exp(i closure π(g))` by Stone's
theorem or unbounded functional calculus is claimed —
Mathlib at this pin has no Stone theorem for unbounded
generators, and that identification is not needed for
essential self-adjointness here; it remains frontier,
together with `ℓ²` (non-finite-support) test sequences,
the OS bundle, and a continuum represented field. NOT
continuum QFT/Yang--Mills/Clay. Euclidean covariance (E1)
stands.
FRONTIER: Stone / unbounded functional-calculus
identification of the ledger-365 unitaries with the
exponentials of the self-adjoint closures proved here,
`ℓ²` test sequences, OS bundle / continuum represented
field.
-/
open Filter Topology
open scoped LinearPMap ENNReal

namespace ThetLogos

/-! ## Generic deficiency machinery (complex Hilbert space)

Mathlib at this pin has `LinearPMap.adjoint` and
`LinearPMap.closure` but no deficiency-index or Nelson
analytic-vector theorem. The lemmas in this section are
the general unbounded-operator facts used below, proved
in-tree: the shifted-range norm identity, range density
from vanishing orthogonal complement, the adjoint
eigenvector reading of a deficiency vector, and
`closure T = T†` from density of both deficiency ranges.
-/

section GenericDeficiency

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]
  {T S : E →ₗ.[ℂ] E}

/-- The range of the shifted operator `T + c`, as a
submodule: `{T x + c • x | x ∈ D(T)}`. For `c = ±i` these
are the two deficiency ranges. -/
noncomputable def pmapShiftRange (T : E →ₗ.[ℂ] E) (c : ℂ) :
    Submodule ℂ E :=
  LinearMap.range (T.toFun + c • T.domain.subtype)

theorem mem_pmapShiftRange_iff {c : ℂ} {z : E} :
    z ∈ pmapShiftRange T c
      ↔ ∃ x : T.domain, T x + c • x.1 = z := by
  constructor
  · intro hz
    obtain ⟨x, hx⟩ := hz
    exact ⟨x, by simpa using hx⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, by simp⟩

theorem pmapShift_mem_shiftRange (c : ℂ) (x : T.domain) :
    T x + c • x.1 ∈ pmapShiftRange T c :=
  mem_pmapShiftRange_iff.mpr ⟨x, rfl⟩

/-- A closed operator equals its closure (complex form of
the ledger-362 graph argument). -/
theorem closed_closure_eqC {T : E →ₗ.[ℂ] E}
    (h : T.IsClosed) : T.closure = T := by
  apply LinearPMap.eq_of_eq_graph
  rw [← h.isClosable.graph_closure_eq_closure_graph,
    h.submodule_topologicalClosure_eq]

/-- A densely defined symmetric operator is closable: its
adjoint is a closed extension. -/
theorem symmetric_isClosableC
    (hT : Dense (T.domain : Set E))
    (hsym : T.IsFormalAdjoint T) : T.IsClosable :=
  (LinearPMap.adjoint_isClosed hT).isClosable.leIsClosable
    (hsym.le_adjoint hT)

/-- The closure of a densely defined symmetric operator is
contained in its adjoint. -/
theorem closure_le_adjoint_of_symmetricC
    (hT : Dense (T.domain : Set E))
    (hsym : T.IsFormalAdjoint T) : T.closure ≤ T† := by
  have hmono := LinearPMap.IsClosable.closure_mono
    (LinearPMap.adjoint_isClosed hT).isClosable
    (hsym.le_adjoint hT)
  rwa [closed_closure_eqC (LinearPMap.adjoint_isClosed hT)]
    at hmono

/-- The adjoint reverses extensions (complex form). -/
theorem adjoint_antitoneC (hT : Dense (T.domain : Set E))
    (h : T ≤ S) : S† ≤ T† := by
  have hS : Dense (S.domain : Set E) :=
    Dense.mono (fun x hx => h.1 hx) hT
  refine ⟨fun y hy => LinearPMap.mem_adjoint_domain_of_exists y
    ⟨S† ⟨y, hy⟩, fun x => ?_⟩, fun {x y} hxy => ?_⟩
  · have hform := LinearPMap.adjoint_isFormalAdjoint hS
      ⟨y, hy⟩ ⟨x.1, h.1 x.2⟩
    rw [← h.2 (x := x) (y := ⟨x.1, h.1 x.2⟩) rfl] at hform
    simpa using hform
  · have hx : x.1 = y.1 := hxy
    refine (LinearPMap.adjoint_apply_eq hT y ?_).symm
    intro v
    have hform := LinearPMap.adjoint_isFormalAdjoint hS
      x ⟨v.1, h.1 v.2⟩
    rw [← h.2 (x := v) (y := ⟨v.1, h.1 v.2⟩) rfl] at hform
    simpa [hx] using hform

/-- The closure of a symmetric densely defined operator is
symmetric (complex form of the ledger-362 argument). -/
theorem closure_isFormalAdjoint_selfC
    (hT : Dense (T.domain : Set E))
    (hsym : T.IsFormalAdjoint T) :
    T.closure.IsFormalAdjoint T.closure := by
  intro x y
  have hle : T.closure ≤ T† :=
    closure_le_adjoint_of_symmetricC hT hsym
  have hy' : T.closure y = T† ⟨y.1, hle.1 y.2⟩ := hle.2 rfl
  have hclos : T.IsClosable :=
    symmetric_isClosableC hT hsym
  have hmem : (x.1, T.closure x)
      ∈ closure (T.graph : Set (E × E)) := by
    have h := LinearPMap.mem_graph T.closure x
    rw [← hclos.graph_closure_eq_closure_graph] at h
    have hset : (x.1, T.closure x)
        ∈ (T.graph.topologicalClosure : Set (E × E)) := h
    rwa [Submodule.topologicalClosure_coe] at hset
  rw [mem_closure_iff_seq_limit] at hmem
  obtain ⟨u, hu_mem, hu_lim⟩ := hmem
  have hchoice : ∀ k, ∃ a : T.domain,
      a.1 = (u k).1 ∧ T a = (u k).2 := by
    intro k
    have h : u k ∈ T.graph := hu_mem k
    rw [LinearPMap.mem_graph_iff] at h
    exact h
  choose a ha1 ha2 using hchoice
  have ha_lim : Tendsto (fun k => (a k).1) atTop (𝓝 x.1) := by
    have h := (continuous_fst.tendsto _).comp hu_lim
    simpa [ha1, Function.comp_def] using h
  have hTa_lim : Tendsto (fun k => T (a k)) atTop
      (𝓝 (T.closure x)) := by
    have h := (continuous_snd.tendsto _).comp hu_lim
    simpa [ha2, Function.comp_def] using h
  have hlim1 : Tendsto (fun k => inner ℂ (T (a k)) y.1)
      atTop (𝓝 (inner ℂ (T.closure x) y.1)) :=
    (continuous_inner.tendsto _).comp
      (hTa_lim.prodMk_nhds tendsto_const_nhds)
  have hlim2 : Tendsto (fun k => inner ℂ (a k).1 (T.closure y))
      atTop (𝓝 (inner ℂ x.1 (T.closure y))) :=
    (continuous_inner.tendsto _).comp
      (ha_lim.prodMk_nhds tendsto_const_nhds)
  have heq : ∀ k, inner ℂ (T (a k)) y.1
      = inner ℂ (a k).1 (T.closure y) := by
    intro k
    have hform := LinearPMap.adjoint_isFormalAdjoint hT
      ⟨y.1, hle.1 y.2⟩ (a k)
    rw [← hy'] at hform
    have hconj := congrArg (starRingEnd ℂ) hform
    simpa [inner_conj_symm] using hconj.symm
  exact tendsto_nhds_unique hlim1
    (hlim2.congr (fun k => (heq k).symm))

/-- Essential self-adjointness (`closure T = T†`) makes the
closure self-adjoint (complex form). -/
theorem isSelfAdjoint_closure_of_esaC
    (hT : Dense (T.domain : Set E))
    (hsym : T.IsFormalAdjoint T)
    (hesa : T.closure = T†) : IsSelfAdjoint T.closure := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply le_antisymm
  · calc T.closure† ≤ T† :=
        adjoint_antitoneC hT T.le_closure
      _ = T.closure := hesa.symm
  · have hdense : Dense (T.closure.domain : Set E) :=
      Dense.mono (fun x hx => T.le_closure.1 hx) hT
    exact (closure_isFormalAdjoint_selfC hT hsym).le_adjoint
      hdense

/-- **Shifted norm identity.** For symmetric `T` and a
purely imaginary unit `c` (in particular `c = ±i`),
`‖T x + c • x‖² = ‖T x‖² + ‖x‖²`: the cross term is
purely imaginary because `⟨T x, x⟩` is real. -/
theorem norm_pmap_add_smul_sq
    (hsym : T.IsFormalAdjoint T) {c : ℂ}
    (hc : c.re = 0) (hc1 : ‖c‖ = 1) (x : T.domain) :
    ‖T x + c • x.1‖ ^ 2 = ‖T x‖ ^ 2 + ‖x.1‖ ^ 2 := by
  have hreal : (inner ℂ (T x) x.1).im = 0 := by
    have h1 : inner ℂ (T x) x.1 = inner ℂ x.1 (T x) :=
      hsym x x
    have h2 : (starRingEnd ℂ) (inner ℂ (T x) x.1)
        = inner ℂ (T x) x.1 := by
      rw [inner_conj_symm, h1]
    exact RCLike.conj_eq_iff_im.mp h2
  have hcross : (inner ℂ (T x) (c • x.1)).re = 0 := by
    rw [inner_smul_right]
    simp [Complex.mul_re, hc, hreal]
  have h := norm_add_sq (𝕜 := ℂ) (T x) (c • x.1)
  rw [norm_smul, hc1, one_mul] at h
  have hre : RCLike.re (inner ℂ (T x) (c • x.1)) = 0 := by
    have : RCLike.re (inner ℂ (T x) (c • x.1))
        = (inner ℂ (T x) (c • x.1)).re := rfl
    rw [this, hcross]
  rw [hre] at h
  linarith [h]

/-- Lower bound from the shifted norm identity:
`‖x‖ ≤ ‖T x + c • x‖` for `c = ±i`. -/
theorem norm_le_norm_pmap_add_smul
    (hsym : T.IsFormalAdjoint T) {c : ℂ}
    (hc : c.re = 0) (hc1 : ‖c‖ = 1) (x : T.domain) :
    ‖x.1‖ ≤ ‖T x + c • x.1‖ := by
  have hsq : ‖x.1‖ ^ 2 ≤ ‖T x + c • x.1‖ ^ 2 := by
    rw [norm_pmap_add_smul_sq hsym hc hc1]
    have : (0 : ℝ) ≤ ‖T x‖ ^ 2 := by positivity
    linarith
  simpa using abs_le_of_sq_le_sq hsq (norm_nonneg _)

/-- Lower bound from the shifted norm identity:
`‖T x‖ ≤ ‖T x + c • x‖` for `c = ±i`. -/
theorem norm_pmap_le_norm_pmap_add_smul
    (hsym : T.IsFormalAdjoint T) {c : ℂ}
    (hc : c.re = 0) (hc1 : ‖c‖ = 1) (x : T.domain) :
    ‖T x‖ ≤ ‖T x + c • x.1‖ := by
  have hsq : ‖T x‖ ^ 2 ≤ ‖T x + c • x.1‖ ^ 2 := by
    rw [norm_pmap_add_smul_sq hsym hc hc1]
    have : (0 : ℝ) ≤ ‖x.1‖ ^ 2 := by positivity
    linarith
  simpa using abs_le_of_sq_le_sq hsq (norm_nonneg _)

/-- A deficiency vector is an adjoint eigenvector: if `w`
is orthogonal to `Ran(T + c)` then `w ∈ D(T†)` and
`T† w = -(conj c) • w`. For `c = i` this is `T† w = i • w`;
for `c = -i`, `T† w = -i • w`. -/
theorem adjoint_eigenvector_of_orthogonal_shift
    (hT : Dense (T.domain : Set E)) {c : ℂ} {w : E}
    (h : ∀ x : T.domain,
      inner ℂ w (T x + c • x.1) = 0) :
    ∃ hw : w ∈ T†.domain,
      T† ⟨w, hw⟩ = -((starRingEnd ℂ) c) • w := by
  have hpair : ∀ x : T.domain,
      inner ℂ (-((starRingEnd ℂ) c) • w) x.1
        = inner ℂ w (T x) := by
    intro x
    have hx := h x
    rw [inner_add_right, inner_smul_right] at hx
    rw [inner_smul_left]
    simp only [map_neg, Complex.conj_conj]
    linear_combination -hx
  exact ⟨LinearPMap.mem_adjoint_domain_of_exists w
      ⟨-((starRingEnd ℂ) c) • w, hpair⟩,
    LinearPMap.adjoint_apply_eq hT _ hpair⟩

/-- Conversely, an adjoint eigenvector is orthogonal to the
opposite deficiency range: if `T† y = d • y` then `y` is
orthogonal to `Ran(T - conj d)`. -/
theorem orthogonal_shift_of_adjoint_eigenvector
    (hT : Dense (T.domain : Set E)) {d c : ℂ} {y : E}
    (hy : y ∈ T†.domain) (hd : T† ⟨y, hy⟩ = d • y)
    (hc : c = -((starRingEnd ℂ) d)) (x : T.domain) :
    inner ℂ y (T x + c • x.1) = 0 := by
  have hform := LinearPMap.adjoint_isFormalAdjoint hT
    ⟨y, hy⟩ x
  rw [hd, inner_smul_left] at hform
  rw [inner_add_right, inner_smul_right, ← hform, hc]
  simp [mul_comm]

/-- Range density from vanishing orthogonal complement:
if every vector orthogonal to `Ran(T + c)` is zero, the
range is dense. -/
theorem dense_pmapShiftRange_of_orthogonal_eq_zero
    {c : ℂ}
    (h : ∀ w : E, (∀ x : T.domain,
        inner ℂ w (T x + c • x.1) = 0) → w = 0) :
    Dense ((pmapShiftRange T c) : Set E) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff]
  rw [Submodule.eq_bot_iff]
  intro w hw
  rw [Submodule.mem_orthogonal'] at hw
  have hw0 : w = 0 := h w (fun x =>
    hw _ (pmapShift_mem_shiftRange c x))
  exact hw0

/-- Vanishing orthogonal complement from range density
(the easy direction, recorded for the deficiency
statement). -/
theorem eq_zero_of_orthogonal_shift_of_dense
    {c : ℂ}
    (hdense : Dense ((pmapShiftRange T c) : Set E))
    {w : E}
    (h : ∀ x : T.domain,
      inner ℂ w (T x + c • x.1) = 0) : w = 0 := by
  have hw : w ∈ (pmapShiftRange T c)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro u hu
    obtain ⟨x, hx⟩ := mem_pmapShiftRange_iff.mp hu
    rw [← hx]
    exact h x
  exact Dense.eq_zero_of_mem_orthogonal hdense hw

/-- Graph-Cauchy extraction from the shifted norm identity:
if `(T + i) xₙ` is Cauchy then both `xₙ` and `T xₙ` are
Cauchy. -/
theorem cauchySeq_of_cauchySeq_shift
    (hsym : T.IsFormalAdjoint T) (x : ℕ → T.domain)
    (hu : CauchySeq
      (fun n => T (x n) + Complex.I • (x n).1)) :
    CauchySeq (fun n => (x n).1)
      ∧ CauchySeq (fun n => T (x n)) := by
  have hdist : ∀ m n : ℕ,
      dist (x m).1 (x n).1
        ≤ dist (T (x m) + Complex.I • (x m).1)
            (T (x n) + Complex.I • (x n).1)
      ∧ dist (T (x m)) (T (x n))
        ≤ dist (T (x m) + Complex.I • (x m).1)
            (T (x n) + Complex.I • (x n).1) := by
    intro m n
    have hsub : (T (x m) + Complex.I • (x m).1)
          - (T (x n) + Complex.I • (x n).1)
        = T (x m - x n)
          + Complex.I • (x m - x n).1 := by
      simp only [LinearPMap.map_sub, Submodule.coe_sub,
        smul_sub]
      abel
    constructor
    · rw [dist_eq_norm, dist_eq_norm, hsub]
      have h1 : ‖(x m).1 - (x n).1‖
          = ‖(x m - x n).1‖ := by simp
      rw [h1]
      exact norm_le_norm_pmap_add_smul hsym (by simp)
        (by simp) _
    · rw [dist_eq_norm, dist_eq_norm, hsub]
      have h1 : T (x m) - T (x n) = T (x m - x n) :=
        (T.map_sub (x m) (x n)).symm
      rw [h1]
      exact norm_pmap_le_norm_pmap_add_smul hsym (by simp)
        (by simp) _
  constructor
  · rw [Metric.cauchySeq_iff'] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun n hn =>
      lt_of_le_of_lt (hdist n N).1 (hN n hn)⟩
  · rw [Metric.cauchySeq_iff'] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun n hn =>
      lt_of_le_of_lt (hdist n N).2 (hN n hn)⟩

/-- **Essential self-adjointness from deficiency ranges.**
For a densely defined symmetric operator `T` on a complex
Hilbert space, if both deficiency ranges `Ran(T + i)` and
`Ran(T - i)` are dense, then `closure T = T†`. Proof:
approximate `(T† + i) y` by `(T + i) xₙ`; the shifted norm
identity makes `(xₙ, T xₙ)` graph-Cauchy, so its limit
`(a, b)` lies in the closure graph with `b + i a =
(T† + i) y`; the residual `a - y` is then a `(-i)`-
eigenvector of `T†`, hence orthogonal to `Ran(T - i)`,
hence zero by density. -/
theorem closure_eq_adjoint_of_dense_shiftRanges
    (hT : Dense (T.domain : Set E))
    (hsym : T.IsFormalAdjoint T)
    (hplus : Dense ((pmapShiftRange T Complex.I) : Set E))
    (hminus :
      Dense ((pmapShiftRange T (-Complex.I)) : Set E)) :
    T.closure = T† := by
  refine le_antisymm
    (closure_le_adjoint_of_symmetricC hT hsym) ?_
  have hclos : T.IsClosable := symmetric_isClosableC hT hsym
  have hle : T.closure ≤ T† :=
    closure_le_adjoint_of_symmetricC hT hsym
  have key : ∀ y : T†.domain,
      ∃ a : T.closure.domain, a.1 = y.1
        ∧ T.closure a = T† y := by
    intro y
    set z : E := T† y + Complex.I • y.1 with hzdef
    have hz : z ∈ closure
        ((pmapShiftRange T Complex.I) : Set E) := hplus z
    rw [mem_closure_iff_seq_limit] at hz
    obtain ⟨u, hu_mem, hu_lim⟩ := hz
    have hchoice : ∀ n, ∃ x : T.domain,
        T x + Complex.I • x.1 = u n :=
      fun n => mem_pmapShiftRange_iff.mp (hu_mem n)
    choose x hx using hchoice
    have hu_cauchy : CauchySeq
        (fun n => T (x n) + Complex.I • (x n).1) := by
      have hfun : (fun n => T (x n) + Complex.I • (x n).1)
          = u := funext hx
      rw [hfun]
      exact hu_lim.cauchySeq
    obtain ⟨hx_cauchy, hTx_cauchy⟩ :=
      cauchySeq_of_cauchySeq_shift hsym x hu_cauchy
    obtain ⟨a, ha_lim⟩ :=
      cauchySeq_tendsto_of_complete hx_cauchy
    obtain ⟨b, hb_lim⟩ :=
      cauchySeq_tendsto_of_complete hTx_cauchy
    have hgraph : (a, b) ∈ T.closure.graph := by
      rw [← hclos.graph_closure_eq_closure_graph]
      have hset : (a, b)
          ∈ (T.graph.topologicalClosure : Set (E × E)) := by
        rw [Submodule.topologicalClosure_coe]
        apply mem_closure_of_tendsto
          (ha_lim.prodMk_nhds hb_lim)
        filter_upwards with n
        exact LinearPMap.mem_graph T (x n)
      exact hset
    rw [LinearPMap.mem_graph_iff] at hgraph
    obtain ⟨a', ha'1, ha'2⟩ := hgraph
    change a'.1 = a at ha'1
    change T.closure a' = b at ha'2
    have hlimz : Tendsto
        (fun n => T (x n) + Complex.I • (x n).1)
        atTop (𝓝 (b + Complex.I • a)) :=
      hb_lim.add (ha_lim.const_smul Complex.I)
    have hzb : b + Complex.I • a = z :=
      tendsto_nhds_unique hlimz
        (hu_lim.congr (fun n => (hx n).symm))
    have ha_adj : a ∈ T†.domain := by
      rw [← ha'1]
      exact hle.1 a'.2
    have hadj_a : T† ⟨a, ha_adj⟩ = b := by
      have h := hle.2 (x := a') (y := ⟨a, ha_adj⟩) ha'1
      rw [ha'2] at h
      exact h.symm
    set uvec : E := a - y.1 with huvec
    have hu_adj : uvec ∈ T†.domain :=
      Submodule.sub_mem _ ha_adj y.2
    have hu_eig : T† ⟨uvec, hu_adj⟩
        = (-Complex.I) • uvec := by
      have hsub_eq : (⟨uvec, hu_adj⟩ : T†.domain)
          = ⟨a, ha_adj⟩ - y := by
        apply Subtype.ext
        simp [huvec]
      rw [hsub_eq, LinearPMap.map_sub, hadj_a]
      have hres : b - T† y
          = (-Complex.I) • (a - y.1) := by
        rw [hzdef] at hzb
        rw [smul_sub, neg_smul]
        have h2 : b = T† y + Complex.I • y.1
            - Complex.I • a := by
          rw [← hzb]
          abel
        rw [h2]
        module
      rw [huvec]
      exact hres
    have hu0 : uvec = 0 := by
      apply eq_zero_of_orthogonal_shift_of_dense hminus
      intro v
      exact orthogonal_shift_of_adjoint_eigenvector hT
        hu_adj hu_eig (by simp) v
    have hay : a = y.1 := sub_eq_zero.mp hu0
    refine ⟨a', ha'1.trans hay, ?_⟩
    rw [ha'2]
    have h3 : b + Complex.I • y.1
        = T† y + Complex.I • y.1 := by
      rw [hzdef] at hzb
      rwa [hay] at hzb
    exact add_right_cancel h3
  refine ⟨fun y hy => ?_, fun {x y} hxy => ?_⟩
  · obtain ⟨a, ha1, -⟩ := key ⟨y, hy⟩
    have hy_eq : y = a.1 := ha1.symm
    rw [hy_eq]
    exact a.2
  · obtain ⟨a, ha1, ha2⟩ := key x
    have hya : y = a :=
      Subtype.ext (hxy.symm.trans ha1.symm)
    rw [hya, ha2]

end GenericDeficiency
/-! ## Core field and momentum, analytic vectors

The finite-support core is preserved by `φ(f)` and `π(f)`
(ledger 364), so they restrict to endomorphisms of the
core. Ledger 365 identifies the displacement generator
with `iφ(f)` / `iπ(g)` on the core; hence core vectors
are analytic for `φ(f)` / `π(f)` and the displacement
series is the exponential series of the core operator. -/

/-- The field `φ(f)` as an endomorphism of the
finite-support core. -/
noncomputable def esaCoreField (f : ℕ →₀ ℝ) :
    ComplexCore →ₗ[ℂ] ComplexCore where
  toFun x := ⟨complexSmearedField f
      ⟨x.1, complexFinite_le_smearedDomain f x.2⟩,
    complexSmearedField_mem_finiteSupportDomain f x.2
      (complexFinite_le_smearedDomain f x.2)⟩
  map_add' x y := by
    apply Subtype.ext
    show complexSmearedField f ⟨(x + y).1, _⟩
      = complexSmearedField f ⟨x.1, _⟩
        + complexSmearedField f ⟨y.1, _⟩
    have h := map_add (complexSmearedField f).toFun
      ⟨x.1, complexFinite_le_smearedDomain f x.2⟩
      ⟨y.1, complexFinite_le_smearedDomain f y.2⟩
    exact h
  map_smul' r x := by
    apply Subtype.ext
    show complexSmearedField f ⟨(r • x).1, _⟩
      = r • complexSmearedField f ⟨x.1, _⟩
    have h := map_smul (complexSmearedField f).toFun r
      ⟨x.1, complexFinite_le_smearedDomain f x.2⟩
    simpa using h

/-- The momentum `π(f)` as an endomorphism of the
finite-support core. -/
noncomputable def esaCoreMomentum (f : ℕ →₀ ℝ) :
    ComplexCore →ₗ[ℂ] ComplexCore where
  toFun x := ⟨complexSmearedMomentum f
      ⟨x.1, complexFinite_le_smearedDomain f x.2⟩,
    complexSmearedMomentum_mem_finiteSupportDomain f x.2
      (complexFinite_le_smearedDomain f x.2)⟩
  map_add' x y := by
    apply Subtype.ext
    show complexSmearedMomentum f ⟨(x + y).1, _⟩
      = complexSmearedMomentum f ⟨x.1, _⟩
        + complexSmearedMomentum f ⟨y.1, _⟩
    have h := map_add (complexSmearedMomentum f).toFun
      ⟨x.1, complexFinite_le_smearedDomain f x.2⟩
      ⟨y.1, complexFinite_le_smearedDomain f y.2⟩
    exact h
  map_smul' r x := by
    apply Subtype.ext
    show complexSmearedMomentum f ⟨(r • x).1, _⟩
      = r • complexSmearedMomentum f ⟨x.1, _⟩
    have h := map_smul (complexSmearedMomentum f).toFun r
      ⟨x.1, complexFinite_le_smearedDomain f x.2⟩
    simpa using h

theorem esaCoreField_coe (f : ℕ →₀ ℝ) (x : ComplexCore) :
    (esaCoreField f x).1
      = complexSmearedField f
          ⟨x.1, complexFinite_le_smearedDomain f x.2⟩ :=
  rfl

theorem esaCoreMomentum_coe (f : ℕ →₀ ℝ) (x : ComplexCore) :
    (esaCoreMomentum f x).1
      = complexSmearedMomentum f
          ⟨x.1, complexFinite_le_smearedDomain f x.2⟩ :=
  rfl

/-- Generator identification as core endomorphisms, field:
`G(if) = i • φ(f)` on the core. -/
theorem weylGenerator_field_eq (f : ℕ →₀ ℝ) :
    weylGenerator (Complex.I • complexOfRealTest f)
      = Complex.I • esaCoreField f := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [weylGenerator_field_core]
  simp [esaCoreField_coe]

/-- Generator identification as core endomorphisms,
momentum: `G(-g/2) = i • π(g)` on the core. -/
theorem weylGenerator_momentum_eq (g : ℕ →₀ ℝ) :
    weylGenerator ((-1 / 2 : ℝ) • complexOfRealTest g)
      = Complex.I • esaCoreMomentum g := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [weylGenerator_momentum_core]
  simp [esaCoreMomentum_coe]

section AnalyticCore

variable {Tcore : ComplexCore →ₗ[ℂ] ComplexCore}
  {α0 : ℕ →₀ ℂ}

/-- Powers of the displacement generator are `iⁿ` times
powers of the core operator. -/
theorem weylGenerator_pow_eq_smul_pow
    (hgen : weylGenerator α0 = Complex.I • Tcore)
    (n : ℕ)
    (x : ComplexCore) :
    ((weylGenerator α0) ^ n) x
      = (Complex.I ^ n) • ((Tcore ^ n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, hgen]
    simp only [LinearMap.smul_apply, map_smul, smul_smul]
    rw [pow_succ']
    congr 1
    · ring
    · rw [pow_succ', Module.End.mul_apply]

/-- Norms of generator powers equal norms of core-operator
powers. -/
theorem norm_weylGenerator_pow_eq
    (hgen : weylGenerator α0 = Complex.I • Tcore)
    (n : ℕ)
    (x : ComplexCore) :
    ‖(((weylGenerator α0) ^ n) x).1‖
      = ‖((Tcore ^ n) x).1‖ := by
  rw [weylGenerator_pow_eq_smul_pow hgen]
  simp [norm_smul]

/-- **Analytic vectors.** Every finite-support core vector
is analytic for the core operator: for every real `t`,
`∑ₙ ‖Tⁿx‖ |t|ⁿ / n!` converges. This is the absolute
convergence of the ledger-365 displacement series at
parameter `t • α0`, transported along `G(α0) = iT`. -/
theorem summable_norm_core_pow_mul
    (hgen : weylGenerator α0 = Complex.I • Tcore)
    (x : ComplexCore)
    (t : ℝ) :
    Summable fun n => ‖((Tcore ^ n) x).1‖ * |t| ^ n
      / (Nat.factorial n : ℝ) := by
  have h := summable_norm_weylTerm (t • α0) x
  refine h.congr fun n => ?_
  rw [norm_weylTerm, weylGenerator_pow_real_smul]
  simp only [Submodule.coe_smul, norm_smul]
  rw [norm_weylGenerator_pow_eq hgen]
  simp [div_eq_mul_inv, mul_comm, mul_assoc]

/-- The displacement series on the core is the exponential
series of the core operator:
`W(tα0) x = ∑ₙ ((it)ⁿ / n!) • Tⁿx`. -/
theorem weylDisplacement_smul_eq_tsum_core_pow
    (hgen : weylGenerator α0 = Complex.I • Tcore)
    (x : ComplexCore) (t : ℝ) :
    weylDisplacement (t • α0) x.1
      = ∑' n, ((Complex.I * t) ^ n
          / ((Nat.factorial n : ℕ) : ℂ))
          • ((Tcore ^ n) x).1 := by
  rw [weylDisplacement_apply_core,
    weylDisplacementCore_apply]
  apply tsum_congr
  intro n
  unfold weylTerm
  rw [weylGenerator_pow_real_smul,
    weylGenerator_pow_eq_smul_pow hgen]
  simp only [Submodule.coe_smul, smul_smul]
  congr 1
  rw [div_eq_mul_inv, mul_pow]
  push_cast
  ring

/-- **Deficiency vanishing from analyticity.** If `w` is
orthogonal to `Ran(T + c)` on the core for `c = i` or
`c = -i`, then `w = 0`: for core `x`,
`⟨w, W(tα0)x⟩ = exp(±t)⟨w, x⟩` by the exponential series
and `⟨w, Tⁿx⟩ = (∓i)ⁿ⟨w, x⟩`, while unitarity bounds the
left side uniformly in `t`; hence `⟨w, x⟩ = 0` for all
core `x`, and the core is dense. -/
theorem eq_zero_of_orthogonal_core_shift
    (hgen : weylGenerator α0 = Complex.I • Tcore)
    {c : ℂ}
    (hc : c = Complex.I ∨ c = -Complex.I) {w : ComplexOccupationHilbert}
    (horth : ∀ x : ComplexCore,
      inner ℂ w ((Tcore x).1 + c • x.1) = 0) :
    w = 0 := by
  have hTx : ∀ z : ComplexCore,
      inner ℂ w (Tcore z).1 = -c * inner ℂ w z.1 := by
    intro z
    have hz := horth z
    rw [inner_add_right, inner_smul_right] at hz
    linear_combination hz
  have hpow : ∀ (n : ℕ) (x : ComplexCore),
      inner ℂ w ((Tcore ^ n) x).1
        = (-c) ^ n * inner ℂ w x.1 := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      have hstep : ((Tcore ^ (n + 1)) x)
          = Tcore ((Tcore ^ n) x) := by
        rw [pow_succ', Module.End.mul_apply]
      rw [hstep, hTx, ih, pow_succ]
      ring
  have hinner_core : ∀ x : ComplexCore,
      inner ℂ w x.1 = 0 := by
    intro x
    by_contra hxne
    -- The exponential identity at parameter `t`.
    have hexp : ∀ t : ℝ,
        inner ℂ w (weylDisplacement (t • α0) x.1)
          = Complex.exp (Complex.I * t * (-c))
            * inner ℂ w x.1 := by
      intro t
      rw [weylDisplacement_smul_eq_tsum_core_pow hgen,
        inner_tsum_right]
      · have hterm : ∀ n : ℕ,
            inner ℂ w
                (((Complex.I * t) ^ n
                    / ((Nat.factorial n : ℕ) : ℂ))
                  • ((Tcore ^ n) x).1)
              = ((Complex.I * t * (-c)) ^ n
                    / ((Nat.factorial n : ℕ) : ℂ))
                  * inner ℂ w x.1 := by
          intro n
          rw [inner_smul_right, hpow n x]
          rw [div_mul_eq_mul_div, mul_pow]
          ring
        rw [tsum_congr hterm, tsum_mul_right]
        congr 1
        rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
      · -- Summability of the exponential-series terms.
        apply Summable.of_norm
        have h := summable_norm_core_pow_mul hgen x t
        refine h.congr fun n => ?_
        rw [norm_smul]
        simp [norm_div, div_mul_eq_mul_div, mul_comm]
    -- Boundedness versus exponential growth.
    set A : ℝ := ‖w‖ * ‖x.1‖ with hA
    set d : ℝ := ‖inner ℂ w x.1‖ with hd
    have hdpos : 0 < d := norm_pos_iff.mpr hxne
    set s : ℝ := A / d + 1 with hs
    have hspos : 0 < s := by
      rw [hs]
      have : 0 ≤ A / d :=
        div_nonneg (by positivity) hdpos.le
      linarith
    have hexp_gt : A / d < Real.exp s := by
      have h1 : s + 1 ≤ Real.exp s :=
        Real.add_one_le_exp s
      rw [hs] at h1 ⊢
      linarith
    -- Choose the sign of `t` so the exponential is `exp s`.
    obtain ⟨t, ht⟩ : ∃ t : ℝ,
        Complex.I * t * (-c) = (s : ℂ) := by
      rcases hc with rfl | rfl
      · refine ⟨s, ?_⟩
        have hI : Complex.I * (s : ℂ) * (-Complex.I)
            = (s : ℂ) * (Complex.I * -Complex.I) := by
          ring
        rw [hI]
        simp
      · refine ⟨-s, ?_⟩
        have hI : Complex.I * ((-s : ℝ) : ℂ)
              * (-(-Complex.I))
            = (s : ℂ) * (Complex.I * -Complex.I) := by
          push_cast
          ring
        rw [hI]
        simp
    have hnorm_eq : ‖inner ℂ w
          (weylDisplacement (t • α0) x.1)‖
        = Real.exp s * d := by
      rw [hexp t, ht, ← Complex.ofReal_exp, norm_mul]
      simp [hd, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos s)]
    have hnorm_le : ‖inner ℂ w
          (weylDisplacement (t • α0) x.1)‖ ≤ A := by
      calc ‖inner ℂ w (weylDisplacement (t • α0) x.1)‖
          ≤ ‖w‖ * ‖weylDisplacement (t • α0) x.1‖ :=
            norm_inner_le_norm _ _
        _ = A := by
            rw [norm_weylDisplacement, hA]
    rw [hnorm_eq] at hnorm_le
    have hcontra : A < Real.exp s * d := by
      have h2 : A / d * d < Real.exp s * d :=
        mul_lt_mul_of_pos_right hexp_gt hdpos
      rwa [div_mul_cancel₀ A hdpos.ne'] at h2
    linarith
  have hw : w ∈ complexFiniteSupportDomainᗮ := by
    rw [Submodule.mem_orthogonal']
    intro u hu
    exact hinner_core ⟨u, hu⟩
  exact Dense.eq_zero_of_mem_orthogonal
    complexFiniteSupportDomain_dense hw

end AnalyticCore
/-! ## Deficiency ranges and essential self-adjointness
of `φ(f)` and `π(f)` -/

section HasCoreGeneric

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]
  {T : E →ₗ.[ℂ] E} {S : Submodule ℂ E}

/-- Restricting a symmetric operator to a submodule of its
domain keeps symmetry. -/
theorem domRestrict_isFormalAdjoint_self
    (hsym : T.IsFormalAdjoint T) :
    (T.domRestrict S).IsFormalAdjoint (T.domRestrict S) := by
  intro x y
  rw [LinearPMap.domRestrict_apply
      (x := x) (y := ⟨x.1, x.2.2⟩) rfl,
    LinearPMap.domRestrict_apply
      (x := y) (y := ⟨y.1, y.2.2⟩) rfl]
  exact hsym ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩

/-- The domain of a restriction to a dense submodule of
the domain is dense. -/
theorem dense_domRestrict_domain (hS : S ≤ T.domain)
    (hSdense : Dense (S : Set E)) :
    Dense ((T.domRestrict S).domain : Set E) := by
  rw [LinearPMap.domRestrict_domain, inf_eq_left.mpr hS]
  exact hSdense

/-- If the restriction of `T` to `S` and `T` itself are
both essentially self-adjoint, then `S` is a core for the
closure of `T`: the two adjoints coincide because
`T† ≤ (T|_S)†` by antitonicity and
`(T|_S)† = closure (T|_S) ≤ closure T = T†`. -/
theorem hasCore_closure_of_domRestrict_esa
    (hS : S ≤ T.domain) (hSdense : Dense (S : Set E))
    (hT : Dense (T.domain : Set E))
    (hsym : T.IsFormalAdjoint T)
    (hcore : (T.domRestrict S).closure
      = (T.domRestrict S)†)
    (hclosure : T.closure = T†) :
    T.closure.HasCore S := by
  have hdomRestrict_eq :
      (T.closure).domRestrict S = T.domRestrict S := by
    apply LinearPMap.dExt
    · rw [LinearPMap.domRestrict_domain,
        LinearPMap.domRestrict_domain,
        inf_eq_left.mpr (hS.trans T.le_closure.1),
        inf_eq_left.mpr hS]
    · intro x y hxy
      rw [LinearPMap.domRestrict_apply
          (f := T.closure) (x := x)
          (y := ⟨y.1, T.le_closure.1 y.2.2⟩) hxy,
        LinearPMap.domRestrict_apply
          (f := T) (x := y) (y := ⟨y.1, y.2.2⟩) rfl]
      exact (T.le_closure.2 (x := ⟨y.1, y.2.2⟩)
        (y := ⟨y.1, T.le_closure.1 y.2.2⟩) rfl).symm
  have hadj_eq : (T.domRestrict S)† = T† := by
    apply le_antisymm
    · calc (T.domRestrict S)†
          = (T.domRestrict S).closure := hcore.symm
        _ ≤ T.closure :=
            LinearPMap.IsClosable.closure_mono
              (symmetric_isClosableC hT hsym)
              LinearPMap.domRestrict_le
        _ = T† := hclosure
    · exact adjoint_antitoneC
        (dense_domRestrict_domain hS hSdense)
        LinearPMap.domRestrict_le
  refine ⟨hS.trans T.le_closure.1, ?_⟩
  rw [hdomRestrict_eq, hcore, hadj_eq, ← hclosure]

end HasCoreGeneric

/-- **Deficiency ranges of the field are dense.** For
`c = ±i`, `Ran(φ(f) + c)` is dense in the complex
occupation space: a vector orthogonal to it is orthogonal
to the core range, hence zero by analyticity. Both
deficiency indices of `φ(f)` vanish. -/
theorem dense_complexSmearedField_shiftRange
    (f : ℕ →₀ ℝ) {c : ℂ}
    (hc : c = Complex.I ∨ c = -Complex.I) :
    Dense ((pmapShiftRange (complexSmearedField f) c) :
      Set ComplexOccupationHilbert) := by
  apply dense_pmapShiftRange_of_orthogonal_eq_zero
  intro w hw
  apply eq_zero_of_orthogonal_core_shift
    (weylGenerator_field_eq f) hc
  intro x
  have h := hw ⟨x.1, complexFinite_le_smearedDomain f x.2⟩
  rwa [esaCoreField_coe]

/-- **Deficiency ranges of the momentum are dense.** For
`c = ±i`, `Ran(π(f) + c)` is dense; both deficiency
indices of `π(f)` vanish. -/
theorem dense_complexSmearedMomentum_shiftRange
    (f : ℕ →₀ ℝ) {c : ℂ}
    (hc : c = Complex.I ∨ c = -Complex.I) :
    Dense ((pmapShiftRange (complexSmearedMomentum f) c) :
      Set ComplexOccupationHilbert) := by
  apply dense_pmapShiftRange_of_orthogonal_eq_zero
  intro w hw
  apply eq_zero_of_orthogonal_core_shift
    (weylGenerator_momentum_eq f) hc
  intro x
  have h := hw ⟨x.1, complexFinite_le_smearedDomain f x.2⟩
  rwa [esaCoreMomentum_coe]

/-- Deficiency ranges of the field restricted to the
finite-support core are already dense. -/
theorem dense_complexSmearedField_domRestrict_shiftRange
    (f : ℕ →₀ ℝ) {c : ℂ}
    (hc : c = Complex.I ∨ c = -Complex.I) :
    Dense ((pmapShiftRange
      ((complexSmearedField f).domRestrict
        complexFiniteSupportDomain) c) :
      Set ComplexOccupationHilbert) := by
  apply dense_pmapShiftRange_of_orthogonal_eq_zero
  intro w hw
  apply eq_zero_of_orthogonal_core_shift
    (weylGenerator_field_eq f) hc
  intro x
  have h := hw ⟨x.1, ⟨x.2,
    complexFinite_le_smearedDomain f x.2⟩⟩
  exact h

/-- Deficiency ranges of the momentum restricted to the
finite-support core are already dense. -/
theorem dense_complexSmearedMomentum_domRestrict_shiftRange
    (f : ℕ →₀ ℝ) {c : ℂ}
    (hc : c = Complex.I ∨ c = -Complex.I) :
    Dense ((pmapShiftRange
      ((complexSmearedMomentum f).domRestrict
        complexFiniteSupportDomain) c) :
      Set ComplexOccupationHilbert) := by
  apply dense_pmapShiftRange_of_orthogonal_eq_zero
  intro w hw
  apply eq_zero_of_orthogonal_core_shift
    (weylGenerator_momentum_eq f) hc
  intro x
  have h := hw ⟨x.1, ⟨x.2,
    complexFinite_le_smearedDomain f x.2⟩⟩
  exact h

/-- **Essential self-adjointness of the complex field**
`φ(f)` for every finite-support real test sequence `f`:
`closure φ(f) = φ(f)†`. -/
theorem complexSmearedField_closure_eq_adjoint
    (f : ℕ →₀ ℝ) :
    (complexSmearedField f).closure
      = (complexSmearedField f)† :=
  closure_eq_adjoint_of_dense_shiftRanges
    (complexSmearedDomain_dense f)
    (complexSmearedField_isFormalAdjoint f)
    (dense_complexSmearedField_shiftRange f (Or.inl rfl))
    (dense_complexSmearedField_shiftRange f (Or.inr rfl))

/-- **Essential self-adjointness of the complex momentum**
`π(f)` for every finite-support real test sequence `f`:
`closure π(f) = π(f)†`. -/
theorem complexSmearedMomentum_closure_eq_adjoint
    (f : ℕ →₀ ℝ) :
    (complexSmearedMomentum f).closure
      = (complexSmearedMomentum f)† :=
  closure_eq_adjoint_of_dense_shiftRanges
    (complexSmearedDomain_dense f)
    (complexSmearedMomentum_isFormalAdjoint f)
    (dense_complexSmearedMomentum_shiftRange f (Or.inl rfl))
    (dense_complexSmearedMomentum_shiftRange f (Or.inr rfl))

/-- Essential self-adjointness of the field already on the
finite-support core. -/
theorem complexSmearedField_domRestrict_closure_eq_adjoint
    (f : ℕ →₀ ℝ) :
    ((complexSmearedField f).domRestrict
        complexFiniteSupportDomain).closure
      = ((complexSmearedField f).domRestrict
          complexFiniteSupportDomain)† :=
  closure_eq_adjoint_of_dense_shiftRanges
    (dense_domRestrict_domain
      (complexFinite_le_smearedDomain f)
      complexFiniteSupportDomain_dense)
    (domRestrict_isFormalAdjoint_self
      (complexSmearedField_isFormalAdjoint f))
    (dense_complexSmearedField_domRestrict_shiftRange f
      (Or.inl rfl))
    (dense_complexSmearedField_domRestrict_shiftRange f
      (Or.inr rfl))

/-- Essential self-adjointness of the momentum already on
the finite-support core. -/
theorem complexSmearedMomentum_domRestrict_closure_eq_adjoint
    (f : ℕ →₀ ℝ) :
    ((complexSmearedMomentum f).domRestrict
        complexFiniteSupportDomain).closure
      = ((complexSmearedMomentum f).domRestrict
          complexFiniteSupportDomain)† :=
  closure_eq_adjoint_of_dense_shiftRanges
    (dense_domRestrict_domain
      (complexFinite_le_smearedDomain f)
      complexFiniteSupportDomain_dense)
    (domRestrict_isFormalAdjoint_self
      (complexSmearedMomentum_isFormalAdjoint f))
    (dense_complexSmearedMomentum_domRestrict_shiftRange f
      (Or.inl rfl))
    (dense_complexSmearedMomentum_domRestrict_shiftRange f
      (Or.inr rfl))

/-- The closure of `φ(f)` is self-adjoint. -/
theorem complexSmearedField_closure_isSelfAdjoint
    (f : ℕ →₀ ℝ) :
    IsSelfAdjoint (complexSmearedField f).closure :=
  isSelfAdjoint_closure_of_esaC
    (complexSmearedDomain_dense f)
    (complexSmearedField_isFormalAdjoint f)
    (complexSmearedField_closure_eq_adjoint f)

/-- The closure of `π(f)` is self-adjoint. -/
theorem complexSmearedMomentum_closure_isSelfAdjoint
    (f : ℕ →₀ ℝ) :
    IsSelfAdjoint (complexSmearedMomentum f).closure :=
  isSelfAdjoint_closure_of_esaC
    (complexSmearedDomain_dense f)
    (complexSmearedMomentum_isFormalAdjoint f)
    (complexSmearedMomentum_closure_eq_adjoint f)

/-- Finite-support vectors are a core for `φ(f)`. -/
theorem complexSmearedField_closure_hasCore
    (f : ℕ →₀ ℝ) :
    (complexSmearedField f).closure.HasCore
      complexFiniteSupportDomain :=
  hasCore_closure_of_domRestrict_esa
    (complexFinite_le_smearedDomain f)
    complexFiniteSupportDomain_dense
    (complexSmearedDomain_dense f)
    (complexSmearedField_isFormalAdjoint f)
    (complexSmearedField_domRestrict_closure_eq_adjoint f)
    (complexSmearedField_closure_eq_adjoint f)

/-- Finite-support vectors are a core for `π(f)`. -/
theorem complexSmearedMomentum_closure_hasCore
    (f : ℕ →₀ ℝ) :
    (complexSmearedMomentum f).closure.HasCore
      complexFiniteSupportDomain :=
  hasCore_closure_of_domRestrict_esa
    (complexFinite_le_smearedDomain f)
    complexFiniteSupportDomain_dense
    (complexSmearedDomain_dense f)
    (complexSmearedMomentum_isFormalAdjoint f)
    (complexSmearedMomentum_domRestrict_closure_eq_adjoint f)
    (complexSmearedMomentum_closure_eq_adjoint f)

/-- The closure of `φ(f)` is closed (it is the adjoint). -/
theorem complexSmearedField_closure_isClosed
    (f : ℕ →₀ ℝ) :
    (complexSmearedField f).closure.IsClosed :=
  (symmetric_isClosableC (complexSmearedDomain_dense f)
    (complexSmearedField_isFormalAdjoint f)).closure_isClosed

/-- The closure of `π(f)` is closed. -/
theorem complexSmearedMomentum_closure_isClosed
    (f : ℕ →₀ ℝ) :
    (complexSmearedMomentum f).closure.IsClosed :=
  (symmetric_isClosableC (complexSmearedDomain_dense f)
    (complexSmearedMomentum_isFormalAdjoint f)).closure_isClosed

/-- Analyticity of core vectors for the field, stated
directly: `∑ₙ ‖φ(f)ⁿx‖ |t|ⁿ / n!` converges for every
core `x` and real `t`. -/
theorem summable_norm_esaCoreField_pow_mul
    (f : ℕ →₀ ℝ) (x : ComplexCore) (t : ℝ) :
    Summable fun n => ‖((esaCoreField f ^ n) x).1‖ * |t| ^ n
      / (Nat.factorial n : ℝ) :=
  summable_norm_core_pow_mul (weylGenerator_field_eq f) x t

/-- Analyticity of core vectors for the momentum. -/
theorem summable_norm_esaCoreMomentum_pow_mul
    (f : ℕ →₀ ℝ) (x : ComplexCore) (t : ℝ) :
    Summable fun n => ‖((esaCoreMomentum f ^ n) x).1‖ * |t| ^ n
      / (Nat.factorial n : ℝ) :=
  summable_norm_core_pow_mul (weylGenerator_momentum_eq f)
    x t

/-! ## Maximal-domain identification

The adjoint domain is exactly the maximal domain
`{y | formal T y ∈ ℓ²}`, with the formal coordinate
action, for `T = φ(f)` and `T = π(f)`. The pairing
identity is checked on basis singles, extended to the
finite-support core by finite decomposition, and then to
the weighted domain by graph approximation through the
core (`HasCore`). -/

section PairingExtension

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]
  {T : E →ₗ.[ℂ] E} {S : Submodule ℂ E}

/-- A pairing identity `⟨z, x⟩ = ⟨y, T x⟩` checked on a
core `S` extends to the whole domain of `T`, by graph
approximation through the core. -/
theorem pairing_extend_of_hasCore
    (hS : S ≤ T.domain) (hclos : T.IsClosable)
    (hcore : T.closure.HasCore S) {y z : E}
    (hpair : ∀ x : S,
      inner ℂ z x.1 = inner ℂ y (T ⟨x.1, hS x.2⟩))
    (x : T.domain) :
    inner ℂ z x.1 = inner ℂ y (T x) := by
  have hgraph : (x.1, T x) ∈ T.closure.graph := by
    have h := LinearPMap.mem_graph T.closure
      ⟨x.1, T.le_closure.1 x.2⟩
    rwa [← T.le_closure.2 (x := x)
      (y := ⟨x.1, T.le_closure.1 x.2⟩) rfl] at h
  have hclos' : ((T.closure).domRestrict S).IsClosable :=
    (hclos.closure_isClosed).isClosable.leIsClosable
      LinearPMap.domRestrict_le
  rw [← hcore.closure_eq,
    ← hclos'.graph_closure_eq_closure_graph] at hgraph
  have hset : (x.1, T x)
      ∈ closure (((T.closure).domRestrict S).graph :
          Set (E × E)) := by
    rw [← Submodule.topologicalClosure_coe]
    exact hgraph
  rw [mem_closure_iff_seq_limit] at hset
  obtain ⟨u, hu_mem, hu_lim⟩ := hset
  have hchoice : ∀ k, ∃ a :
      ((T.closure).domRestrict S).domain,
      a.1 = (u k).1
        ∧ (T.closure).domRestrict S a = (u k).2 := by
    intro k
    have h : u k ∈ ((T.closure).domRestrict S).graph :=
      hu_mem k
    rw [LinearPMap.mem_graph_iff] at h
    exact h
  choose a ha1 ha2 using hchoice
  have ha_lim : Tendsto (fun k => (a k).1) atTop (𝓝 x.1) := by
    have h := (continuous_fst.tendsto _).comp hu_lim
    simpa [ha1, Function.comp_def] using h
  have hTa_lim : Tendsto
      (fun k => (T.closure).domRestrict S (a k))
      atTop (𝓝 (T x)) := by
    have h := (continuous_snd.tendsto _).comp hu_lim
    simpa [ha2, Function.comp_def] using h
  have hlim1 : Tendsto (fun k => inner ℂ z (a k).1)
      atTop (𝓝 (inner ℂ z x.1)) :=
    (continuous_inner.tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds ha_lim)
  have hlim2 : Tendsto
      (fun k => inner ℂ y ((T.closure).domRestrict S (a k)))
      atTop (𝓝 (inner ℂ y (T x))) :=
    (continuous_inner.tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds hTa_lim)
  have heq : ∀ k, inner ℂ z (a k).1
      = inner ℂ y ((T.closure).domRestrict S (a k)) := by
    intro k
    have hval : (T.closure).domRestrict S (a k)
        = T ⟨(a k).1, hS (a k).2.1⟩ := by
      rw [LinearPMap.domRestrict_apply
          (x := a k)
          (y := ⟨(a k).1, T.le_closure.1 (hS (a k).2.1)⟩)
          rfl]
      exact (T.le_closure.2
        (x := ⟨(a k).1, hS (a k).2.1⟩)
        (y := ⟨(a k).1,
          T.le_closure.1 (hS (a k).2.1)⟩) rfl).symm
    rw [hval]
    exact hpair ⟨(a k).1, (a k).2.1⟩
  exact tendsto_nhds_unique hlim1
    (hlim2.congr (fun k => (heq k).symm))

end PairingExtension

/-- Pairing of the formal field formula against a basis
single: `⟨y, φ(f) e_c⟩ = conj (φ(f) y)_c`. -/
theorem inner_complexSmearedField_single
    (f : ℕ →₀ ℝ) (y : ComplexOccupationHilbert)
    (c : ℕ →₀ ℕ) :
    inner ℂ y (complexSmearedField f
        ⟨lp.single 2 c 1,
          complexSingle_mem_smearedDomain f c 1⟩)
      = (starRingEnd ℂ)
          (complexSmearedFieldFormula f y c) := by
  rw [complexSmearedField_eq_add,
    complexSmearedCreation_eq_sum_attach,
    complexSmearedAnnihilation_eq_sum_attach,
    inner_add_right, inner_sum, inner_sum]
  unfold complexSmearedFieldFormula
    complexSmearedCreationFormula
    complexSmearedAnnihilationFormula
  rw [map_add, map_sum, map_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib,
    ← Finset.sum_attach f.support
      (fun i => (starRingEnd ℂ)
          ((f i : ℂ) * complexCreationFormulaAt i y c)
        + (starRingEnd ℂ)
          ((f i : ℂ)
            * complexAnnihilationFormulaAt i y c))]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_right, inner_smul_right,
    complexCreationOperatorAt_single,
    complexAnnihilationOperatorAt_single,
    inner_smul_right, inner_smul_right]
  simp only [lp.inner_single_right]
  by_cases hc : c i.1 = 0
  · simp [complexCreationFormulaAt,
      complexAnnihilationFormulaAt, hc, RCLike.inner_apply]
  · simp [complexCreationFormulaAt,
      complexAnnihilationFormulaAt, hc, map_mul,
      Complex.conj_ofReal, RCLike.inner_apply]
    ring

/-- Pairing of the formal momentum formula against a basis
single: `⟨y, π(f) e_c⟩ = conj (π(f) y)_c`. -/
theorem inner_complexSmearedMomentum_single
    (f : ℕ →₀ ℝ) (y : ComplexOccupationHilbert)
    (c : ℕ →₀ ℕ) :
    inner ℂ y (complexSmearedMomentum f
        ⟨lp.single 2 c 1,
          complexSingle_mem_smearedDomain f c 1⟩)
      = (starRingEnd ℂ)
          (complexSmearedMomentumFormula f y c) := by
  rw [complexSmearedMomentum_eq,
    complexSmearedAnnihilation_eq_sum_attach,
    complexSmearedCreation_eq_sum_attach,
    inner_smul_right, inner_sub_right, inner_sum, inner_sum]
  unfold complexSmearedMomentumFormula
    complexSmearedCreationFormula
    complexSmearedAnnihilationFormula
  rw [map_mul, map_sub, map_sum, map_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_attach f.support
      (fun i => (starRingEnd ℂ) (-Complex.I / 2)
        * ((starRingEnd ℂ)
            ((f i : ℂ)
              * complexAnnihilationFormulaAt i y c)
          - (starRingEnd ℂ)
            ((f i : ℂ)
              * complexCreationFormulaAt i y c)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_right, inner_smul_right,
    complexCreationOperatorAt_single,
    complexAnnihilationOperatorAt_single,
    inner_smul_right, inner_smul_right]
  simp only [lp.inner_single_right]
  by_cases hc : c i.1 = 0
  · simp [complexCreationFormulaAt,
      complexAnnihilationFormulaAt, hc, RCLike.inner_apply,
      Complex.conj_ofNat]
    ring
  · simp [complexCreationFormulaAt,
      complexAnnihilationFormulaAt, hc, map_mul,
      Complex.conj_ofReal, RCLike.inner_apply,
      Complex.conj_ofNat]
    ring

/-- Adjoint coordinate formula for the field: the adjoint
acts by the formal coordinate formula. -/
theorem complexSmearedField_adjoint_apply_coord
    (f : ℕ →₀ ℝ) (y : (complexSmearedField f)†.domain)
    (c : ℕ →₀ ℕ) :
    (complexSmearedField f)† y c
      = complexSmearedFieldFormula f y.1 c := by
  have hform := LinearPMap.adjoint_isFormalAdjoint
    (complexSmearedDomain_dense f) y
    ⟨lp.single 2 c 1, complexSingle_mem_smearedDomain f c 1⟩
  rw [inner_complexSmearedField_single] at hform
  have hL : inner ℂ ((complexSmearedField f)† y)
        (lp.single 2 c 1)
      = (starRingEnd ℂ) ((complexSmearedField f)† y c) := by
    simp [lp.inner_single_right, RCLike.inner_apply]
  rw [hL] at hform
  exact (starRingEnd ℂ).injective hform

/-- Adjoint coordinate formula for the momentum. -/
theorem complexSmearedMomentum_adjoint_apply_coord
    (f : ℕ →₀ ℝ) (y : (complexSmearedMomentum f)†.domain)
    (c : ℕ →₀ ℕ) :
    (complexSmearedMomentum f)† y c
      = complexSmearedMomentumFormula f y.1 c := by
  have hform := LinearPMap.adjoint_isFormalAdjoint
    (complexSmearedDomain_dense f) y
    ⟨lp.single 2 c 1, complexSingle_mem_smearedDomain f c 1⟩
  rw [inner_complexSmearedMomentum_single] at hform
  have hL : inner ℂ ((complexSmearedMomentum f)† y)
        (lp.single 2 c 1)
      = (starRingEnd ℂ) ((complexSmearedMomentum f)† y c) := by
    simp [lp.inner_single_right, RCLike.inner_apply]
  rw [hL] at hform
  exact (starRingEnd ℂ).injective hform

/-- Pairing identity for the formal field formula on the
core, by finite decomposition into basis singles. -/
theorem complexSmearedFieldFormula_pairing_core
    (f : ℕ →₀ ℝ) (y : ComplexOccupationHilbert)
    (hy : Memℓp (complexSmearedFieldFormula f y) 2)
    (x : ComplexCore) :
    inner ℂ ⟨complexSmearedFieldFormula f y, hy⟩ x.1
      = inner ℂ y (esaCoreField f x).1 := by
  conv_lhs => rw [core_eq_sum_single x]
  have hcore_eq : (esaCoreField f x).1
      = ∑ c ∈ x.2.toFinset, x.1 c
          • complexSmearedField f
              ⟨lp.single 2 c 1,
                complexSingle_mem_smearedDomain f c 1⟩ := by
    have h1 : esaCoreField f x
        = ∑ c ∈ x.2.toFinset, x.1 c
            • esaCoreField f
                ⟨lp.single 2 c 1,
                  complexSingle_mem_finiteSupportDomain c 1⟩ := by
      have hx : x = ∑ c ∈ x.2.toFinset, x.1 c
          • (⟨lp.single 2 c 1,
              complexSingle_mem_finiteSupportDomain c 1⟩ :
              ComplexCore) := by
        apply Subtype.ext
        exact (core_eq_sum_single x).trans (by simp)
      conv_lhs => rw [hx]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro c _
      rw [map_smul]
    rw [h1]
    simp [esaCoreField_coe]
  rw [hcore_eq, inner_sum, inner_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [inner_smul_right, inner_smul_right,
    inner_complexSmearedField_single]
  simp [lp.inner_single_right, RCLike.inner_apply]

/-- Pairing identity for the formal momentum formula on
the core. -/
theorem complexSmearedMomentumFormula_pairing_core
    (f : ℕ →₀ ℝ) (y : ComplexOccupationHilbert)
    (hy : Memℓp (complexSmearedMomentumFormula f y) 2)
    (x : ComplexCore) :
    inner ℂ ⟨complexSmearedMomentumFormula f y, hy⟩ x.1
      = inner ℂ y (esaCoreMomentum f x).1 := by
  conv_lhs => rw [core_eq_sum_single x]
  have hcore_eq : (esaCoreMomentum f x).1
      = ∑ c ∈ x.2.toFinset, x.1 c
          • complexSmearedMomentum f
              ⟨lp.single 2 c 1,
                complexSingle_mem_smearedDomain f c 1⟩ := by
    have h1 : esaCoreMomentum f x
        = ∑ c ∈ x.2.toFinset, x.1 c
            • esaCoreMomentum f
                ⟨lp.single 2 c 1,
                  complexSingle_mem_finiteSupportDomain c 1⟩ := by
      have hx : x = ∑ c ∈ x.2.toFinset, x.1 c
          • (⟨lp.single 2 c 1,
              complexSingle_mem_finiteSupportDomain c 1⟩ :
              ComplexCore) := by
        apply Subtype.ext
        exact (core_eq_sum_single x).trans (by simp)
      conv_lhs => rw [hx]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro c _
      rw [map_smul]
    rw [h1]
    simp [esaCoreMomentum_coe]
  rw [hcore_eq, inner_sum, inner_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [inner_smul_right, inner_smul_right,
    inner_complexSmearedMomentum_single]
  simp [lp.inner_single_right, RCLike.inner_apply]

/-- **Maximal domain of the field.** `y ∈ D(φ(f)†)` iff
the formal formula `φ(f) y` is in `ℓ²`. -/
theorem mem_complexSmearedField_adjoint_domain_iff
    (f : ℕ →₀ ℝ) {y : ComplexOccupationHilbert} :
    y ∈ (complexSmearedField f)†.domain
      ↔ Memℓp (complexSmearedFieldFormula f y) 2 := by
  constructor
  · intro hy
    have h := lp.memℓp ((complexSmearedField f)† ⟨y, hy⟩)
    have hfun : complexSmearedFieldFormula f y
        = fun c => (complexSmearedField f)† ⟨y, hy⟩ c :=
      funext fun c =>
        (complexSmearedField_adjoint_apply_coord f
          ⟨y, hy⟩ c).symm
    rw [hfun]
    exact h
  · intro hy
    apply LinearPMap.mem_adjoint_domain_of_exists y
    refine ⟨⟨complexSmearedFieldFormula f y, hy⟩, fun x => ?_⟩
    exact pairing_extend_of_hasCore
      (complexFinite_le_smearedDomain f)
      (symmetric_isClosableC (complexSmearedDomain_dense f)
        (complexSmearedField_isFormalAdjoint f))
      (complexSmearedField_closure_hasCore f)
      (fun x =>
        complexSmearedFieldFormula_pairing_core f y hy x)
      x

/-- **Maximal domain of the momentum.** `y ∈ D(π(f)†)` iff
the formal formula `π(f) y` is in `ℓ²`. -/
theorem mem_complexSmearedMomentum_adjoint_domain_iff
    (f : ℕ →₀ ℝ) {y : ComplexOccupationHilbert} :
    y ∈ (complexSmearedMomentum f)†.domain
      ↔ Memℓp (complexSmearedMomentumFormula f y) 2 := by
  constructor
  · intro hy
    have h := lp.memℓp ((complexSmearedMomentum f)† ⟨y, hy⟩)
    have hfun : complexSmearedMomentumFormula f y
        = fun c => (complexSmearedMomentum f)† ⟨y, hy⟩ c :=
      funext fun c =>
        (complexSmearedMomentum_adjoint_apply_coord f
          ⟨y, hy⟩ c).symm
    rw [hfun]
    exact h
  · intro hy
    apply LinearPMap.mem_adjoint_domain_of_exists y
    refine ⟨⟨complexSmearedMomentumFormula f y, hy⟩,
      fun x => ?_⟩
    exact pairing_extend_of_hasCore
      (complexFinite_le_smearedDomain f)
      (symmetric_isClosableC (complexSmearedDomain_dense f)
        (complexSmearedMomentum_isFormalAdjoint f))
      (complexSmearedMomentum_closure_hasCore f)
      (fun x =>
        complexSmearedMomentumFormula_pairing_core
          f y hy x)
      x

/-- The adjoint of `φ(f)` acts by the formal formula on
the maximal domain. -/
theorem complexSmearedField_adjoint_apply
    (f : ℕ →₀ ℝ) {y : ComplexOccupationHilbert}
    (hy : y ∈ (complexSmearedField f)†.domain) :
    (complexSmearedField f)† ⟨y, hy⟩
      = ⟨complexSmearedFieldFormula f y,
          (mem_complexSmearedField_adjoint_domain_iff f).mp
            hy⟩ := by
  ext c
  exact complexSmearedField_adjoint_apply_coord f ⟨y, hy⟩ c

/-- The adjoint of `π(f)` acts by the formal formula on
the maximal domain. -/
theorem complexSmearedMomentum_adjoint_apply
    (f : ℕ →₀ ℝ) {y : ComplexOccupationHilbert}
    (hy : y ∈ (complexSmearedMomentum f)†.domain) :
    (complexSmearedMomentum f)† ⟨y, hy⟩
      = ⟨complexSmearedMomentumFormula f y,
          (mem_complexSmearedMomentum_adjoint_domain_iff
            f).mp hy⟩ := by
  ext c
  exact complexSmearedMomentum_adjoint_apply_coord f
    ⟨y, hy⟩ c

/-- The closure domain of `φ(f)` is the maximal domain. -/
theorem mem_complexSmearedField_closure_domain_iff
    (f : ℕ →₀ ℝ) {y : ComplexOccupationHilbert} :
    y ∈ (complexSmearedField f).closure.domain
      ↔ Memℓp (complexSmearedFieldFormula f y) 2 := by
  have hdom : (complexSmearedField f).closure.domain
      = (complexSmearedField f)†.domain :=
    congrArg LinearPMap.domain
      (complexSmearedField_closure_eq_adjoint f)
  rw [hdom]
  exact mem_complexSmearedField_adjoint_domain_iff f

/-- The closure domain of `π(f)` is the maximal domain. -/
theorem mem_complexSmearedMomentum_closure_domain_iff
    (f : ℕ →₀ ℝ) {y : ComplexOccupationHilbert} :
    y ∈ (complexSmearedMomentum f).closure.domain
      ↔ Memℓp (complexSmearedMomentumFormula f y) 2 := by
  have hdom : (complexSmearedMomentum f).closure.domain
      = (complexSmearedMomentum f)†.domain :=
    congrArg LinearPMap.domain
      (complexSmearedMomentum_closure_eq_adjoint f)
  rw [hdom]
  exact mem_complexSmearedMomentum_adjoint_domain_iff f

/-! ## Kills: weighted domains are not maximal

Essential self-adjointness, not self-adjointness on the
weighted domain, is the correct statement. At mode `0`
the embedded real-seat alternating witness
`(-1)^k/(k+1)` at even occupation `2k` lies in the
adjoint (maximal) domain of `φ₀` but outside the weighted
domain; its phase rotation `i^{c₀}` times the witness
does the same for `π₀`, since
`π₀(i^{c₀} v) = (1/2) i^{c₀} φ₀(v)` coordinatewise.
Hence `φ₀` and `π₀` on their weighted domains are
neither closed nor self-adjoint. -/

section KillGeneric

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]
  {T : E →ₗ.[ℂ] E}

/-- Kill: if the domain is a proper subset of the adjoint
domain and `closure T = T†`, then `T` is not closed. -/
theorem not_isClosed_of_domain_lt_adjoint
    (hclosure : T.closure = T†)
    (hlt : T.domain < T†.domain) : ¬ T.IsClosed := by
  intro h
  have heq : T = T† :=
    (closed_closure_eqC h).symm.trans hclosure
  have hdom : T.domain = T†.domain :=
    congrArg LinearPMap.domain heq
  rw [hdom] at hlt
  exact lt_irrefl _ hlt

/-- Kill: if the domain is a proper subset of the adjoint
domain, then `T` is not self-adjoint as stated. -/
theorem not_isSelfAdjoint_of_domain_lt_adjoint
    (hlt : T.domain < T†.domain) :
    ¬ IsSelfAdjoint T := by
  intro h
  have heq : T† = T := LinearPMap.isSelfAdjoint_def.mp h
  have hdom : T†.domain = T.domain :=
    congrArg LinearPMap.domain heq
  rw [← hdom] at hlt
  exact lt_irrefl _ hlt

end KillGeneric

/-- The embedded real witness is outside the complex
weighted domain at mode `0`. -/
theorem esaWitness_embed_not_mem_smearedDomain :
    realToComplexOccupation esaWitnessVec
      ∉ complexSmearedDomain (Finsupp.single 0 1) := by
  rw [realToComplex_mem_complexSmearedDomain_iff]
  intro h
  apply esaWitnessVec_not_mem_fieldDomain
  exact fieldDomainAt_zero ▸
    smearedDomain_le_fieldDomainAt (by simp) h

/-- The formal complex field formula at mode `0` applied
to the embedded real witness is in `ℓ²` (it is the
embedded real formula, by cancellation). -/
theorem memℓp_complexSmearedFieldFormula_esaWitness :
    Memℓp (complexSmearedFieldFormula
      (Finsupp.single 0 1)
      (realToComplexOccupation esaWitnessVec)) 2 := by
  have hfun : complexSmearedFieldFormula
        (Finsupp.single 0 1)
        (realToComplexOccupation esaWitnessVec)
      = fun c => ((smearedFieldFormula
          (Finsupp.single 0 1) esaWitnessVec c : ℝ) : ℂ) := by
    funext c
    rw [smearedFieldFormula_eq_add]
    unfold complexSmearedFieldFormula
      complexSmearedCreationFormula
      complexSmearedAnnihilationFormula
      smearedCreationFormula
      smearedAnnihilationFormula
    rw [Complex.ofReal_add, Complex.ofReal_sum,
      Complex.ofReal_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _
    · rw [complexCreationFormulaAt_embed]
      push_cast
      ring
    · rw [complexAnnihilationFormulaAt_embed]
      push_cast
      ring
  rw [hfun, memℓp_ofReal_iff]
  apply (mem_smearedField_adjoint_domain_iff _).mp
  rw [smearedField_single_one, fieldOperatorAt_zero]
  exact esaWitnessVec_mem_field_adjoint_domain

/-- Kill: the weighted domain of `φ₀` is a proper subset
of its adjoint (maximal) domain. -/
theorem complexSmearedField_single_zero_domain_lt_adjoint :
    (complexSmearedField (Finsupp.single 0 1)).domain
      < (complexSmearedField (Finsupp.single 0 1))†.domain := by
  apply lt_of_le_of_ne
  · exact ((complexSmearedField_isFormalAdjoint _).le_adjoint
      (complexSmearedDomain_dense _)).1
  · intro h
    apply esaWitness_embed_not_mem_smearedDomain
    have hmem : realToComplexOccupation esaWitnessVec
        ∈ (complexSmearedField (Finsupp.single 0 1))†.domain :=
      (mem_complexSmearedField_adjoint_domain_iff _).mpr
        memℓp_complexSmearedFieldFormula_esaWitness
    rw [← h] at hmem
    exact hmem

/-- Kill: `φ₀` on its weighted domain is not closed. -/
theorem complexSmearedField_single_zero_not_isClosed :
    ¬ (complexSmearedField (Finsupp.single 0 1)).IsClosed :=
  not_isClosed_of_domain_lt_adjoint
    (complexSmearedField_closure_eq_adjoint _)
    complexSmearedField_single_zero_domain_lt_adjoint

/-- Kill: `φ₀` on its weighted domain is not
self-adjoint. -/
theorem complexSmearedField_single_zero_not_isSelfAdjoint :
    ¬ IsSelfAdjoint
        (complexSmearedField (Finsupp.single 0 1)) :=
  not_isSelfAdjoint_of_domain_lt_adjoint
    complexSmearedField_single_zero_domain_lt_adjoint

/-- Phase-rotated witness for the momentum:
`i^{c₀}` times the embedded real alternating witness. -/
noncomputable def esaPhaseWitnessVec :
    ComplexOccupationHilbert :=
  ⟨fun c => Complex.I ^ (c 0)
      * (esaWitnessVec c : ℂ),
    memℓp_config_of_norm_le
      (lp.memℓp (realToComplexOccupation esaWitnessVec))
      (fun c => by
        simp [realToComplexOccupation_apply])⟩

theorem esaPhaseWitnessVec_apply (c : ℕ →₀ ℕ) :
    esaPhaseWitnessVec c
      = Complex.I ^ (c 0) * (esaWitnessVec c : ℂ) :=
  rfl

/-- The phase witness has the same coordinate norms as the
embedded real witness, so it is also outside the weighted
domain at mode `0`. -/
theorem esaPhaseWitness_not_mem_smearedDomain :
    esaPhaseWitnessVec
      ∉ complexSmearedDomain (Finsupp.single 0 1) := by
  intro h
  apply esaWitness_embed_not_mem_smearedDomain
  rw [mem_complexSmearedDomain_iff] at h ⊢
  refine memℓp_config_of_norm_le h fun c => ?_
  simp [esaPhaseWitnessVec_apply,
    realToComplexOccupation_apply, norm_mul]

/-- Coordinate identity: the formal momentum formula at
mode `0` on the phase witness is half the phase times
the formal field formula on the embedded real witness. -/
theorem complexSmearedMomentumFormula_esaPhaseWitness
    (c : ℕ →₀ ℕ) :
    complexSmearedMomentumFormula (Finsupp.single 0 1)
        esaPhaseWitnessVec c
      = (1 / 2) * Complex.I ^ (c 0)
          * complexSmearedFieldFormula
              (Finsupp.single 0 1)
              (realToComplexOccupation esaWitnessVec) c := by
  unfold complexSmearedMomentumFormula
    complexSmearedFieldFormula
    complexSmearedCreationFormula
    complexSmearedAnnihilationFormula
  simp only [Finsupp.support_single _ one_ne_zero,
    Finset.sum_singleton, Finsupp.single_eq_same,
    Complex.ofReal_one, one_mul]
  unfold complexCreationFormulaAt
    complexAnnihilationFormulaAt
  by_cases hc : c 0 = 0
  · simp [hc, esaPhaseWitnessVec_apply,
      realToComplexOccupation_apply, raiseAt_apply_self,
      pow_succ]
    linear_combination
      (-((esaWitnessVec (raiseAt 0 c) : ℂ)) / 2)
        * Complex.I_mul_I
  · obtain ⟨k, hk⟩ : ∃ k, c 0 = k + 1 :=
      ⟨c 0 - 1, by omega⟩
    have hlow : lowerAt 0 c 0 = k := by
      rw [lowerAt_apply_self, hk]
      omega
    have hraise : raiseAt 0 c 0 = k + 2 := by
      rw [raiseAt_apply_self, hk]
    rw [if_neg hc]
    simp only [esaPhaseWitnessVec_apply,
      realToComplexOccupation_apply, hlow, hraise, hk,
      pow_succ]
    rw [if_neg (by omega : ¬(k + 1 = 0))]
    have hI : Complex.I * Complex.I = -1 :=
      Complex.I_mul_I
    linear_combination
      (norm := ring_nf)
      (-(Complex.I ^ k * Complex.I
        * (Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) : ℂ)
        * (esaWitnessVec (raiseAt 0 c) : ℂ)) / 2) * hI

/-- The formal momentum formula at mode `0` applied to
the phase witness is in `ℓ²`. -/
theorem memℓp_complexSmearedMomentumFormula_esaPhaseWitness :
    Memℓp (complexSmearedMomentumFormula
      (Finsupp.single 0 1) esaPhaseWitnessVec) 2 := by
  refine memℓp_config_of_norm_le
    (memℓp_complexSmearedFieldFormula_esaWitness.const_mul
      (1 / 2 : ℂ)) fun c => ?_
  rw [complexSmearedMomentumFormula_esaPhaseWitness]
  simp [norm_mul, norm_div]

/-- Kill: the weighted domain of `π₀` is a proper subset
of its adjoint (maximal) domain. -/
theorem complexSmearedMomentum_single_zero_domain_lt_adjoint :
    (complexSmearedMomentum (Finsupp.single 0 1)).domain
      < (complexSmearedMomentum
          (Finsupp.single 0 1))†.domain := by
  apply lt_of_le_of_ne
  · exact ((complexSmearedMomentum_isFormalAdjoint _).le_adjoint
      (complexSmearedDomain_dense _)).1
  · intro h
    apply esaPhaseWitness_not_mem_smearedDomain
    have hmem : esaPhaseWitnessVec
        ∈ (complexSmearedMomentum
            (Finsupp.single 0 1))†.domain :=
      (mem_complexSmearedMomentum_adjoint_domain_iff _).mpr
        memℓp_complexSmearedMomentumFormula_esaPhaseWitness
    rw [← h] at hmem
    exact hmem

/-- Kill: `π₀` on its weighted domain is not closed. -/
theorem complexSmearedMomentum_single_zero_not_isClosed :
    ¬ (complexSmearedMomentum
        (Finsupp.single 0 1)).IsClosed :=
  not_isClosed_of_domain_lt_adjoint
    (complexSmearedMomentum_closure_eq_adjoint _)
    complexSmearedMomentum_single_zero_domain_lt_adjoint

/-- Kill: `π₀` on its weighted domain is not
self-adjoint. -/
theorem complexSmearedMomentum_single_zero_not_isSelfAdjoint :
    ¬ IsSelfAdjoint
        (complexSmearedMomentum (Finsupp.single 0 1)) :=
  not_isSelfAdjoint_of_domain_lt_adjoint
    complexSmearedMomentum_single_zero_domain_lt_adjoint

/-- Essential self-adjointness at every mode `i`, field:
`closure φᵢ = φᵢ†`, self-adjoint closure, finite-support
core. -/
theorem complexFieldOperatorAt_closure_eq_adjoint (i : ℕ) :
    (complexFieldOperatorAt i).closure
      = (complexFieldOperatorAt i)† := by
  rw [← complexSmearedField_single_one i]
  exact complexSmearedField_closure_eq_adjoint _

theorem complexFieldOperatorAt_closure_isSelfAdjoint
    (i : ℕ) :
    IsSelfAdjoint (complexFieldOperatorAt i).closure := by
  rw [← complexSmearedField_single_one i]
  exact complexSmearedField_closure_isSelfAdjoint _

theorem complexFieldOperatorAt_closure_hasCore (i : ℕ) :
    (complexFieldOperatorAt i).closure.HasCore
      complexFiniteSupportDomain := by
  rw [← complexSmearedField_single_one i]
  exact complexSmearedField_closure_hasCore _

/-- Essential self-adjointness at every mode `i`,
momentum: `closure πᵢ = πᵢ†`, self-adjoint closure,
finite-support core. -/
theorem complexMomentumOperatorAt_closure_eq_adjoint
    (i : ℕ) :
    (complexMomentumOperatorAt i).closure
      = (complexMomentumOperatorAt i)† := by
  rw [← complexSmearedMomentum_single_one i]
  exact complexSmearedMomentum_closure_eq_adjoint _

theorem complexMomentumOperatorAt_closure_isSelfAdjoint
    (i : ℕ) :
    IsSelfAdjoint (complexMomentumOperatorAt i).closure := by
  rw [← complexSmearedMomentum_single_one i]
  exact complexSmearedMomentum_closure_isSelfAdjoint _

theorem complexMomentumOperatorAt_closure_hasCore (i : ℕ) :
    (complexMomentumOperatorAt i).closure.HasCore
      complexFiniteSupportDomain := by
  rw [← complexSmearedMomentum_single_one i]
  exact complexSmearedMomentum_closure_hasCore _

/-- **Complex essential-self-adjointness seat pin.** For
finite-support real `f, g` with `f ≠ 0`: core vectors are
analytic for `φ(f)` and `π(g)`; both deficiency ranges of
each are dense (already from the core); `φ(f)` and `π(g)`
are essentially self-adjoint on their weighted domains
and on the finite-support core, with self-adjoint
closures, finite-support core, and maximal adjoint
domains; at mode `0` the weighted domains are proper
subsets of the maximal domains, so `φ₀`, `π₀` as stated
are neither closed nor self-adjoint; and `φ(f)`, `π(f)`
remain unbounded with no bounded everywhere-defined
extension and proper weighted domain. NO CLAIM, dials
1/4: this is not continuum QFT, not Yang--Mills, not
Clay; no Stone / functional-calculus identification of
the ledger-365 unitaries with exponentials of these
closures is claimed. -/
theorem complex_esa_seat_pin (f g : ℕ →₀ ℝ)
    (hf : f ≠ 0) :
    (∀ (x : ComplexCore) (t : ℝ),
        Summable fun n =>
          ‖((esaCoreField f ^ n) x).1‖ * |t| ^ n
            / (Nat.factorial n : ℝ))
      ∧ (∀ (x : ComplexCore) (t : ℝ),
          Summable fun n =>
            ‖((esaCoreMomentum g ^ n) x).1‖ * |t| ^ n
              / (Nat.factorial n : ℝ))
      ∧ Dense ((pmapShiftRange (complexSmearedField f)
            Complex.I) : Set ComplexOccupationHilbert)
      ∧ Dense ((pmapShiftRange (complexSmearedField f)
            (-Complex.I)) : Set ComplexOccupationHilbert)
      ∧ Dense ((pmapShiftRange (complexSmearedMomentum g)
            Complex.I) : Set ComplexOccupationHilbert)
      ∧ Dense ((pmapShiftRange (complexSmearedMomentum g)
            (-Complex.I)) : Set ComplexOccupationHilbert)
      ∧ (complexSmearedField f).closure
          = (complexSmearedField f)†
      ∧ (complexSmearedMomentum g).closure
          = (complexSmearedMomentum g)†
      ∧ IsSelfAdjoint (complexSmearedField f).closure
      ∧ IsSelfAdjoint (complexSmearedMomentum g).closure
      ∧ (complexSmearedField f).closure.HasCore
          complexFiniteSupportDomain
      ∧ (complexSmearedMomentum g).closure.HasCore
          complexFiniteSupportDomain
      ∧ (∀ y : ComplexOccupationHilbert,
          y ∈ (complexSmearedField f)†.domain
            ↔ Memℓp (complexSmearedFieldFormula f y) 2)
      ∧ (∀ y : ComplexOccupationHilbert,
          y ∈ (complexSmearedMomentum g)†.domain
            ↔ Memℓp (complexSmearedMomentumFormula g y) 2)
      ∧ (complexSmearedField (Finsupp.single 0 1)).domain
          < (complexSmearedField
              (Finsupp.single 0 1))†.domain
      ∧ (complexSmearedMomentum (Finsupp.single 0 1)).domain
          < (complexSmearedMomentum
              (Finsupp.single 0 1))†.domain
      ∧ ¬ (complexSmearedField
            (Finsupp.single 0 1)).IsClosed
      ∧ ¬ (complexSmearedMomentum
            (Finsupp.single 0 1)).IsClosed
      ∧ ¬ IsSelfAdjoint
            (complexSmearedField (Finsupp.single 0 1))
      ∧ ¬ IsSelfAdjoint
            (complexSmearedMomentum (Finsupp.single 0 1))
      ∧ (¬ ∃ C : ℝ, ∀ x : complexSmearedDomain f,
            ‖complexSmearedField f x‖ ≤ C * ‖x.1‖)
      ∧ (¬ ∃ C : ℝ, ∀ x : complexSmearedDomain f,
            ‖complexSmearedMomentum f x‖ ≤ C * ‖x.1‖)
      ∧ (¬ ∃ V : ComplexOccupationHilbert →L[ℂ]
              ComplexOccupationHilbert,
            ∀ x : complexSmearedDomain f,
              complexSmearedField f x = V x.1)
      ∧ (¬ ∃ V : ComplexOccupationHilbert →L[ℂ]
              ComplexOccupationHilbert,
            ∀ x : complexSmearedDomain f,
              complexSmearedMomentum f x = V x.1)
      ∧ complexSmearedDomain f ≠ ⊤ := by
  refine ⟨fun x t => summable_norm_esaCoreField_pow_mul f x t,
    fun x t => summable_norm_esaCoreMomentum_pow_mul g x t,
    dense_complexSmearedField_shiftRange f (Or.inl rfl),
    dense_complexSmearedField_shiftRange f (Or.inr rfl),
    dense_complexSmearedMomentum_shiftRange g (Or.inl rfl),
    dense_complexSmearedMomentum_shiftRange g (Or.inr rfl),
    complexSmearedField_closure_eq_adjoint f,
    complexSmearedMomentum_closure_eq_adjoint g,
    complexSmearedField_closure_isSelfAdjoint f,
    complexSmearedMomentum_closure_isSelfAdjoint g,
    complexSmearedField_closure_hasCore f,
    complexSmearedMomentum_closure_hasCore g,
    fun _ => mem_complexSmearedField_adjoint_domain_iff f,
    fun _ =>
      mem_complexSmearedMomentum_adjoint_domain_iff g,
    complexSmearedField_single_zero_domain_lt_adjoint,
    complexSmearedMomentum_single_zero_domain_lt_adjoint,
    complexSmearedField_single_zero_not_isClosed,
    complexSmearedMomentum_single_zero_not_isClosed,
    complexSmearedField_single_zero_not_isSelfAdjoint,
    complexSmearedMomentum_single_zero_not_isSelfAdjoint,
    complexSmearedField_unbounded_of_ne_zero hf,
    complexSmearedMomentum_unbounded_of_ne_zero hf,
    complexSmearedField_not_bounded_operator hf,
    complexSmearedMomentum_not_bounded_operator hf,
    complexSmearedDomain_ne_top_of_ne_zero hf⟩

end ThetLogos
