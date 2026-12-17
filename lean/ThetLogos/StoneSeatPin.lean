import ThetLogos.WeylUnitarySeatPin
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Stone identification at the complex occupation seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledger 364 (`ComplexWeylMomentumSeatPin`) built the complex
field `φ(f)` and momentum `π(f)` for finite-support real
test sequences, symmetric on their weighted domains and on
the finite-support core, with `[φ(f), π(g)] = i⟨f,g⟩` and
the kill that nonzero `φ(f)`, `π(f)` are unbounded with no
bounded extension. Ledger 365 (`WeylUnitarySeatPin`) built
the explicit Fock displacement unitaries `U(f) = W(i f)`,
`V(g) = W(-g/2)` on the whole complex occupation space,
with the Weyl relation, strong continuity in the scaling
parameter, and generator derivatives `iφ(f)`, `iπ(g)` on
the finite-support core. Its named frontier was exactly
this brick: the Stone identification of `U(f)`, `V(g)`
with `exp(i·closure φ(f))`, `exp(i·closure π(g))`, and
complex essential self-adjointness. This brick closes that
frontier at the finite-support seat, fence on its face.

Route: analytic vectors plus deficiency indices, not
cutoffs and not a quoted Stone theorem (Mathlib at this
pin has neither Stone's theorem nor an exponential for
unbounded operators, and none is smuggled in). Core
vectors are analytic for `φ(f)` and `π(g)`: the ledger-365
series `U(tf)x = ∑ₙ tⁿ (iφ(f))ⁿx / n!` converges
absolutely on the core, and likewise for `V`. If
`y ∈ D(φ(f)†)` satisfied `φ(f)†y = ±i·y`, pairing the
series against `y` gives `⟨y, U(tf)x⟩ = exp(±t)⟨y, x⟩`
for core `x`, which is unbounded in `t` unless
`⟨y, x⟩ = 0`; density of the core forces `y = 0`. So
both deficiency kernels vanish, the ranges of `φ(f) ± i`
and `π(g) ± i` on the core are dense, and the standard
graph argument gives essential self-adjointness:
`closure φ_core(f) = φ_core(f)†`, the closure is
self-adjoint (`IsSelfAdjoint`), the finite-support core
is a core (`LinearPMap.HasCore`) of the closure, and the
same holds with the weighted-domain operators `φ(f)`,
`π(g)` in place of the core restrictions — all four
closures/adjoints coincide. The Stone identification is
then proved in generator form, which is the form
available without unbounded functional calculus:
`t ↦ U(tf)` is a strongly continuous one-parameter
unitary group whose differentiability domain at `0` is
exactly `D(closure φ(f))`, with derivative
`i·closure φ(f)` there (and `U(tf)` preserves that
domain and commutes with `closure φ(f)`); likewise
`t ↦ V(tg)` for `π(g)`. On core vectors the group is
the absolutely convergent exponential series
`U(f)x = ∑ₙ (iφ(f))ⁿx / n!`,
`V(g)x = ∑ₙ (iπ(g))ⁿx / n!`.

Kills at full volume: for `f ≠ 0` the core restrictions
of `φ(f)` and `π(f)` are NOT closed and NOT self-adjoint
as stated — `U(f)Ω`, resp. `V(f)Ω`, lies in the closure
domain but outside the finite-support core, so essential
self-adjointness, not self-adjointness on the core, is
the correct statement; `φ(f)`, `π(f)` remain unbounded
with no bounded everywhere-defined extension (ledger
364), so these unitaries are still not formed by the
bounded-operator exponential, and the exponential series
does not terminate on the vacuum (infinitely many
nonzero coordinates, ledger 365).

FENCE ON ITS FACE: finite-support real test sequences at
the complexified completed occupation seat only. The
identification `U(f) = exp(i·closure φ(f))` is proved in
generator/series form; no literal unbounded-operator
exponential or spectral functional calculus is claimed,
because Mathlib has none at this pin — that remains
frontier as a *form*, not as a gap in the identification.
No `ℓ²` (non-finite-support) test sequences, no OS
bundle inhabited, no continuum spacetime field, no
represented-theory mass gap, NOT continuum
QFT/Yang--Mills/Clay. Euclidean covariance (E1) stands.
FRONTIER: literal unbounded functional calculus /
spectral theorem form of `exp(i·closure φ(f))`,
strictness of the weighted domains inside the closure
domains, `ℓ²` test sequences, OS bundle / continuum
represented field.
-/
open Filter Topology
open scoped LinearPMap ENNReal

namespace ThetLogos

/-! ## Generic complex unbounded-operator lemmas -/

section GenericStone

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]
  {T S : E →ₗ.[ℂ] E}

/-- The adjoint reverses extensions (dense domain),
complex seat. -/
theorem stone_adjoint_antitone
    (hT : Dense (T.domain : Set E)) (h : T ≤ S) :
    S† ≤ T† := by
  have hS : Dense (S.domain : Set E) :=
    Dense.mono (fun x hx => h.1 hx) hT
  refine ⟨fun y hy =>
    LinearPMap.mem_adjoint_domain_of_exists y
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

/-- A closed operator equals its closure, complex seat. -/
theorem stone_closed_closure_eq {T : E →ₗ.[ℂ] E}
    (h : T.IsClosed) : T.closure = T := by
  apply LinearPMap.eq_of_eq_graph
  rw [← h.isClosable.graph_closure_eq_closure_graph,
    h.submodule_topologicalClosure_eq]

/-- The closure of a symmetric densely defined operator
is contained in its adjoint, complex seat. -/
theorem stone_closure_le_adjoint
    (hT : Dense (T.domain : Set E))
    (hsym : T.IsFormalAdjoint T) : T.closure ≤ T† := by
  have hle : T ≤ T† := hsym.le_adjoint hT
  have hmono := LinearPMap.IsClosable.closure_mono
    (LinearPMap.adjoint_isClosed hT).isClosable hle
  rwa [stone_closed_closure_eq
    (LinearPMap.adjoint_isClosed hT)] at hmono

/-- A symmetric densely defined operator is closable,
complex seat. -/
theorem stone_isClosable_of_symmetric
    (hT : Dense (T.domain : Set E))
    (hsym : T.IsFormalAdjoint T) : T.IsClosable :=
  (LinearPMap.adjoint_isClosed hT).isClosable.leIsClosable
    (hsym.le_adjoint hT)

/-- The closure of a symmetric densely defined operator
is symmetric, complex seat. -/
theorem stone_closure_symmetric
    (hT : Dense (T.domain : Set E))
    (hsym : T.IsFormalAdjoint T) :
    T.closure.IsFormalAdjoint T.closure := by
  intro x y
  have hle : T.closure ≤ T† :=
    stone_closure_le_adjoint hT hsym
  have hy' : T.closure y = T† ⟨y.1, hle.1 y.2⟩ :=
    hle.2 rfl
  have hclos : T.IsClosable :=
    stone_isClosable_of_symmetric hT hsym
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
  have ha_lim : Tendsto (fun k => (a k).1) atTop
      (𝓝 x.1) := by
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
  have hlim2 : Tendsto (fun k => inner ℂ (a k).1
        (T.closure y))
      atTop (𝓝 (inner ℂ x.1 (T.closure y))) :=
    (continuous_inner.tendsto _).comp
      (ha_lim.prodMk_nhds tendsto_const_nhds)
  have heq : ∀ k, inner ℂ (T (a k)) y.1
      = inner ℂ (a k).1 (T.closure y) := by
    intro k
    have hform := LinearPMap.adjoint_isFormalAdjoint hT
      ⟨y.1, hle.1 y.2⟩ (a k)
    rw [← hy'] at hform
    calc inner ℂ (T (a k)) y.1
        = (starRingEnd ℂ) (inner ℂ y.1 (T (a k))) :=
          (inner_conj_symm _ _).symm
      _ = (starRingEnd ℂ)
            (inner ℂ (T.closure y) (a k).1) := by
          rw [hform]
      _ = inner ℂ (a k).1 (T.closure y) :=
          inner_conj_symm _ _
  exact tendsto_nhds_unique hlim1
    (hlim2.congr (fun k => (heq k).symm))

/-- Essential self-adjointness (`closure T = T†`) makes
the closure self-adjoint, complex seat. -/
theorem stone_isSelfAdjoint_closure_of_esa
    (hT : Dense (T.domain : Set E))
    (hsym : T.IsFormalAdjoint T)
    (hesa : T.closure = T†) :
    IsSelfAdjoint T.closure := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply le_antisymm
  · calc T.closure† ≤ T† :=
        stone_adjoint_antitone hT T.le_closure
      _ = T.closure := hesa.symm
  · have hdense : Dense (T.closure.domain : Set E) :=
      Dense.mono (fun x hx => T.le_closure.1 hx) hT
    exact (stone_closure_symmetric hT hsym).le_adjoint
      hdense

end GenericStone

/-! ## Stone group data: a symmetric core operator with a
strongly continuous unitary group generated by `iT` -/

/-- Data for the Stone identification: a densely defined
symmetric operator `T` preserving its domain (via
`coreEnd`), together with a strongly continuous
one-parameter unitary group `U` whose core vectors are
analytic with `U(t)x = ∑ₙ tⁿ (iT)ⁿx / n!` and whose
generator on the core is `iT`. -/
structure StoneGroupData (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] where
  /-- The symmetric core operator. -/
  T : E →ₗ.[ℂ] E
  /-- `T` as an endomorphism of its domain. -/
  coreEnd : T.domain →ₗ[ℂ] T.domain
  coreEnd_coe : ∀ x : T.domain, ((coreEnd x : T.domain) : E)
    = T x
  /-- The one-parameter unitary group. -/
  U : ℝ → (E →L[ℂ] E)
  dense_domain : Dense (T.domain : Set E)
  symmetric : T.IsFormalAdjoint T
  norm_U : ∀ (t : ℝ) (u : E), ‖U t u‖ = ‖u‖
  U_zero : ∀ u : E, U 0 u = u
  U_add : ∀ (s t : ℝ) (u : E),
    U (s + t) u = U s (U t u)
  U_adjoint_inner : ∀ (t : ℝ) (u v : E),
    inner ℂ (U t u) v = inner ℂ u (U (-t) v)
  continuous_U : ∀ u : E, Continuous fun t : ℝ => U t u
  deriv_zero_core : ∀ x : T.domain,
    HasDerivAt (fun t : ℝ => U t x.1)
      (Complex.I • T x) 0
  series : ∀ (t : ℝ) (x : T.domain),
    U t x.1 = ∑' n : ℕ,
      ((t : ℂ) ^ n * ((Nat.factorial n : ℂ))⁻¹)
        • (Complex.I ^ n
          • (((coreEnd ^ n) x : T.domain) : E))
  series_summable_norm : ∀ (t : ℝ) (x : T.domain),
    Summable fun n : ℕ =>
      ‖((t : ℂ) ^ n * ((Nat.factorial n : ℂ))⁻¹)
        • (Complex.I ^ n
          • (((coreEnd ^ n) x : T.domain) : E))‖

namespace StoneGroupData

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]
  (D : StoneGroupData E)

/-- `T` is closable. -/
theorem isClosable : D.T.IsClosable :=
  stone_isClosable_of_symmetric D.dense_domain
    D.symmetric

/-- `closure T ≤ T†`. -/
theorem closure_le_adjoint : D.T.closure ≤ D.T† :=
  stone_closure_le_adjoint D.dense_domain D.symmetric

/-- The closure is symmetric. -/
theorem closure_symmetric :
    D.T.closure.IsFormalAdjoint D.T.closure :=
  stone_closure_symmetric D.dense_domain D.symmetric

/-- Derivative of the group on core vectors at every
time: `(d/dt) U(t)x = U(t)(iTx)`. -/
theorem deriv_core (x : D.T.domain) (t0 : ℝ) :
    HasDerivAt (fun t : ℝ => D.U t x.1)
      (D.U t0 (Complex.I • D.T x)) t0 := by
  have hfun : (fun t : ℝ => D.U t x.1)
      = fun t : ℝ => D.U t0 (D.U (t - t0) x.1) := by
    funext t
    rw [← D.U_add]
    congr 2
    ring
  rw [hfun]
  have h := HasDerivAt.comp_sub_const t0 t0
    (by simpa using D.deriv_zero_core x)
  have h2 := ((D.U t0).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t0 h
  refine h2.congr_deriv ?_
  simp [ContinuousLinearMap.coe_coe]

/-- Analyticity on the core, norm form:
`∑ₙ ‖Tⁿx‖ / n!` converges (the `t = 1` series, the
factors `iⁿ` having norm one). -/
theorem summable_norm_iter_div_factorial
    (x : D.T.domain) :
    Summable fun n : ℕ =>
      ‖(((D.coreEnd ^ n) x : D.T.domain) : E)‖
        / (Nat.factorial n : ℝ) := by
  refine (D.series_summable_norm 1 x).congr fun n => ?_
  rw [norm_smul, norm_smul]
  simp [div_eq_mul_inv, mul_comm]

/-- Pairing the exponential series against an adjoint
eigenvector: if `T†y = (s·i)•y` with `s = ±1`, then
`⟨y, U(t)x⟩ = exp(s·t)⟨y, x⟩` on core vectors. -/
theorem inner_adjoint_eigenvector_series
    {s : ℝ} (hs : s = 1 ∨ s = -1)
    {y : D.T†.domain}
    (hy : D.T† y = ((s : ℂ) * Complex.I) • y.1)
    (t : ℝ) (x : D.T.domain) :
    inner ℂ y.1 (D.U t x.1)
      = (Real.exp (s * t) : ℂ) * inner ℂ y.1 x.1 := by
  have hs_sq : s * s = 1 := by
    rcases hs with rfl | rfl <;> norm_num
  -- `⟨y, Tⁿx⟩ = (-s·i)ⁿ ⟨y, x⟩`
  have hiter : ∀ n : ℕ,
      inner ℂ y.1 (((D.coreEnd ^ n) x : D.T.domain) : E)
        = (-(s : ℂ) * Complex.I) ^ n
          * inner ℂ y.1 x.1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : ((D.coreEnd ^ (n + 1)) x : D.T.domain)
          = D.coreEnd ((D.coreEnd ^ n) x) := by
        rw [pow_succ', Module.End.mul_apply]
      have hcoe : (((D.coreEnd ^ (n + 1)) x :
            D.T.domain) : E)
          = D.T ((D.coreEnd ^ n) x) := by
        rw [hstep]
        exact D.coreEnd_coe _
      have hform :=
        LinearPMap.adjoint_isFormalAdjoint
          D.dense_domain y ((D.coreEnd ^ n) x)
      rw [hy] at hform
      rw [hcoe, ← hform, inner_smul_left, ih, pow_succ']
      simp only [map_mul, Complex.conj_ofReal,
        Complex.conj_I]
      ring
  have hsumm : Summable fun n : ℕ =>
      inner ℂ y.1
        (((t : ℂ) ^ n * ((Nat.factorial n : ℂ))⁻¹)
          • (Complex.I ^ n
            • (((D.coreEnd ^ n) x : D.T.domain) : E))) := by
    refine Summable.of_norm_bounded
      (g := fun n => ‖y.1‖ *
        ‖((t : ℂ) ^ n * ((Nat.factorial n : ℂ))⁻¹)
          • (Complex.I ^ n
            • (((D.coreEnd ^ n) x : D.T.domain) : E))‖)
      ((D.series_summable_norm t x).mul_left _) fun n => ?_
    exact norm_inner_le_norm _ _
  rw [D.series t x]
  have hinner_tsum : inner ℂ y.1
        (∑' n : ℕ,
          ((t : ℂ) ^ n * ((Nat.factorial n : ℂ))⁻¹)
            • (Complex.I ^ n
              • (((D.coreEnd ^ n) x : D.T.domain) : E)))
      = ∑' n : ℕ, inner ℂ y.1
          (((t : ℂ) ^ n * ((Nat.factorial n : ℂ))⁻¹)
            • (Complex.I ^ n
              • (((D.coreEnd ^ n) x : D.T.domain) : E))) := by
    have h := (innerSL ℂ y.1).map_tsum
      (Summable.of_norm (D.series_summable_norm t x))
    simp only [innerSL_apply_apply] at h
    exact h
  rw [hinner_tsum]
  have hterm : ∀ n : ℕ,
      inner ℂ y.1
          (((t : ℂ) ^ n * ((Nat.factorial n : ℂ))⁻¹)
            • (Complex.I ^ n
              • (((D.coreEnd ^ n) x : D.T.domain) : E)))
        = (((s * t) ^ n / (Nat.factorial n : ℝ) : ℝ) : ℂ)
          * inner ℂ y.1 x.1 := by
    intro n
    rw [inner_smul_right, inner_smul_right, hiter n]
    have hfactor : Complex.I ^ n
          * (-(s : ℂ) * Complex.I) ^ n
        = (s : ℂ) ^ n := by
      rw [← mul_pow]
      have h1 : Complex.I * (-(s : ℂ) * Complex.I)
          = (s : ℂ) := by
        have hI : Complex.I * Complex.I = -1 :=
          Complex.I_mul_I
        linear_combination (-(s : ℂ)) * hI
      rw [h1]
    push_cast
    rw [div_eq_mul_inv]
    linear_combination
      ((t : ℂ) ^ n * ((Nat.factorial n : ℂ))⁻¹
        * inner ℂ y.1 x.1) * hfactor
  rw [tsum_congr hterm, tsum_mul_right]
  congr 1
  have hexp : Real.exp (s * t)
      = ∑' n : ℕ, (s * t) ^ n / (Nat.factorial n : ℝ) := by
    have h := congr_fun
      (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) (s * t)
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h
  rw [hexp, Complex.ofReal_tsum]

/-- **Deficiency kill**: both deficiency kernels vanish.
If `y ∈ D(T†)` and `T†y = (s·i)•y` with `s = ±1`, then
`y = 0`. The exponential `exp(s·t)` pairing against core
vectors is bounded by unitarity, forcing `⟨y, x⟩ = 0`
for every core `x`, and the core is dense. -/
theorem adjoint_eigenvector_eq_zero
    {s : ℝ} (hs : s = 1 ∨ s = -1)
    {y : D.T†.domain}
    (hy : D.T† y = ((s : ℂ) * Complex.I) • y.1) :
    y.1 = 0 := by
  have hcore : ∀ x : D.T.domain,
      inner ℂ y.1 x.1 = 0 := by
    intro x
    by_contra hne
    have hbound : ∀ t : ℝ,
        Real.exp (s * t) * ‖inner ℂ y.1 x.1‖
          ≤ ‖y.1‖ * ‖x.1‖ := by
      intro t
      have h := D.inner_adjoint_eigenvector_series
        hs hy t x
      have hnorm : ‖inner ℂ y.1 (D.U t x.1)‖
          ≤ ‖y.1‖ * ‖x.1‖ := by
        calc ‖inner ℂ y.1 (D.U t x.1)‖
            ≤ ‖y.1‖ * ‖D.U t x.1‖ :=
              norm_inner_le_norm _ _
          _ = ‖y.1‖ * ‖x.1‖ := by rw [D.norm_U]
      rw [h, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _)] at hnorm
      exact hnorm
    -- choose `t = s·T` with `T` large
    obtain ⟨T, hT⟩ := exists_nat_gt
      (‖y.1‖ * ‖x.1‖ / ‖inner ℂ y.1 x.1‖)
    have hpos : 0 < ‖inner ℂ y.1 x.1‖ :=
      norm_pos_iff.mpr hne
    have hTpos : (0 : ℝ) ≤ T := by positivity
    have hexp_ge : (T : ℝ) + 1 ≤ Real.exp T := by
      have h := Real.add_one_le_exp (T : ℝ)
      linarith
    have h1 := hbound (s * T)
    have hss : s * (s * T) = T := by
      rcases hs with rfl | rfl <;> ring
    rw [hss] at h1
    have h2 : (‖y.1‖ * ‖x.1‖
          / ‖inner ℂ y.1 x.1‖ + 1)
        * ‖inner ℂ y.1 x.1‖
        ≤ ‖y.1‖ * ‖x.1‖ := by
      refine le_trans ?_ h1
      apply mul_le_mul_of_nonneg_right _ hpos.le
      have hT' : ‖y.1‖ * ‖x.1‖
            / ‖inner ℂ y.1 x.1‖ < T := hT
      linarith
    rw [add_mul, div_mul_cancel₀ _ hpos.ne'] at h2
    linarith
  have hall : ∀ u : E, inner ℂ y.1 u = 0 := by
    intro u
    have hcont : Continuous fun v : E =>
        inner ℂ y.1 v := by fun_prop
    have hmem : u ∈ closure (D.T.domain : Set E) :=
      D.dense_domain u
    rw [mem_closure_iff_seq_limit] at hmem
    obtain ⟨u_seq, hu_mem, hu_lim⟩ := hmem
    have hlim : Tendsto (fun k => inner ℂ y.1 (u_seq k))
        atTop (𝓝 (inner ℂ y.1 u)) :=
      (hcont.tendsto u).comp hu_lim
    have hzero : (fun k => inner ℂ y.1 (u_seq k))
        = fun _ => 0 := by
      funext k
      exact hcore ⟨u_seq k, hu_mem k⟩
    rw [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hself := hall y.1
  rw [inner_self_eq_zero] at hself
  exact hself

end StoneGroupData

/-! ## Range density and essential self-adjointness -/

namespace StoneGroupData

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]
  (D : StoneGroupData E)

/-- The shifted core operator `x ↦ Tx + (s·i)x` as a
linear map from the core domain. -/
noncomputable def shifted (s : ℝ) :
    D.T.domain →ₗ[ℂ] E where
  toFun x := D.T x + ((s : ℂ) * Complex.I) • x.1
  map_add' x y := by
    simp only [← LinearPMap.toFun_eq_coe, map_add,
      Submodule.coe_add, smul_add]
    abel
  map_smul' r x := by
    simp only [← LinearPMap.toFun_eq_coe, map_smul,
      Submodule.coe_smul, smul_add, smul_smul]
    simp only [RingHom.id_apply,
      mul_comm ((s : ℂ) * Complex.I) r]

theorem shifted_apply (s : ℝ) (x : D.T.domain) :
    D.shifted s x
      = D.T x + ((s : ℂ) * Complex.I) • x.1 :=
  rfl

/-- Pythagorean estimate for the shift, `s = ±1`:
`‖Tx + (s·i)x‖² = ‖Tx‖² + ‖x‖²` on the core, by
symmetry. -/
theorem norm_shifted_sq {s : ℝ} (hs : s = 1 ∨ s = -1)
    (x : D.T.domain) :
    ‖D.shifted s x‖ ^ 2
      = ‖D.T x‖ ^ 2 + ‖x.1‖ ^ 2 := by
  have hs_norm : ‖((s : ℂ) * Complex.I)‖ = 1 := by
    rcases hs with rfl | rfl <;> simp
  have hsymm : inner ℂ (D.T x) x.1
      = inner ℂ x.1 (D.T x) := D.symmetric x x
  have hre : RCLike.re (inner ℂ (D.T x)
        (((s : ℂ) * Complex.I) • x.1)) = 0 := by
    show (inner ℂ (D.T x)
        (((s : ℂ) * Complex.I) • x.1)).re = 0
    rw [inner_smul_right]
    have hreal : (inner ℂ (D.T x) x.1).im = 0 := by
      have h := hsymm
      rw [← inner_conj_symm x.1 (D.T x)] at h
      have h2 := congrArg Complex.im h
      simp only [Complex.conj_im] at h2
      linarith
    have hdecomp : inner ℂ (D.T x) x.1
        = ((inner ℂ (D.T x) x.1).re : ℂ) := by
      apply Complex.ext <;> simp [hreal]
    rw [hdecomp]
    simp [Complex.mul_re, Complex.mul_im]
  rw [shifted_apply, norm_add_sq (𝕜 := ℂ), hre]
  simp only [norm_smul, hs_norm, one_mul]
  ring

theorem norm_le_norm_shifted {s : ℝ}
    (hs : s = 1 ∨ s = -1) (x : D.T.domain) :
    ‖x.1‖ ≤ ‖D.shifted s x‖ := by
  have h := D.norm_shifted_sq hs x
  have hle : ‖x.1‖ ^ 2 ≤ ‖D.shifted s x‖ ^ 2 := by
    rw [h]
    have : (0 : ℝ) ≤ ‖D.T x‖ ^ 2 := by positivity
    linarith
  have h2 := abs_le_of_sq_le_sq hle (norm_nonneg _)
  rwa [abs_of_nonneg (norm_nonneg _)] at h2

theorem norm_T_le_norm_shifted {s : ℝ}
    (hs : s = 1 ∨ s = -1) (x : D.T.domain) :
    ‖D.T x‖ ≤ ‖D.shifted s x‖ := by
  have h := D.norm_shifted_sq hs x
  have hle : ‖D.T x‖ ^ 2 ≤ ‖D.shifted s x‖ ^ 2 := by
    rw [h]
    have : (0 : ℝ) ≤ ‖x.1‖ ^ 2 := by positivity
    linarith
  have h2 := abs_le_of_sq_le_sq hle (norm_nonneg _)
  rwa [abs_of_nonneg (norm_nonneg _)] at h2

/-- **Range density**: the range of `T + (s·i)` on the
core is dense, for `s = ±1`. A vector orthogonal to the
range lies in `D(T†)` with `T†y = (s·i)•y`, hence
vanishes by the deficiency kill. -/
theorem dense_range_shifted {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    Dense (Set.range (D.shifted s)) := by
  have horth : (LinearMap.range (D.shifted s))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    rw [Submodule.mem_orthogonal] at hy
    have hkey : ∀ x : D.T.domain,
        inner ℂ (((s : ℂ) * Complex.I) • y) x.1
          = inner ℂ y (D.T x) := by
      intro x
      have h0 : inner ℂ (D.shifted s x) y = 0 :=
        hy _ ⟨x, rfl⟩
      rw [shifted_apply, inner_add_left,
        inner_smul_left] at h0
      simp only [map_mul, Complex.conj_ofReal,
        Complex.conj_I] at h0
      have h1 : inner ℂ y (D.T x)
          = (starRingEnd ℂ) (inner ℂ (D.T x) y) :=
        (inner_conj_symm _ _).symm
      rw [inner_smul_left]
      simp only [map_mul, Complex.conj_ofReal,
        Complex.conj_I]
      have h2 : inner ℂ (D.T x) y
          = -((s : ℂ) * (-Complex.I))
            * inner ℂ x.1 y := by
        linear_combination h0
      rw [h1, h2]
      simp only [map_mul, map_neg, Complex.conj_ofReal,
        Complex.conj_I]
      rw [← inner_conj_symm y x.1]
      ring
    have hy_adjoint : y ∈ D.T†.domain :=
      LinearPMap.mem_adjoint_domain_of_exists y
        ⟨((s : ℂ) * Complex.I) • y, hkey⟩
    have hy_eq : D.T† ⟨y, hy_adjoint⟩
        = ((s : ℂ) * Complex.I) • y :=
      LinearPMap.adjoint_apply_eq D.dense_domain _
        hkey
    have hy0 : y = 0 :=
      D.adjoint_eigenvector_eq_zero hs hy_eq
    simpa [hy0]
  have htop : (LinearMap.range
      (D.shifted s)).topologicalClosure = ⊤ := by
    have h := Submodule.orthogonal_eq_bot_iff
      (K := (LinearMap.range
        (D.shifted s)).topologicalClosure)
    rw [Submodule.orthogonal_closure, horth] at h
    exact h.mp rfl
  intro w
  have hw : w ∈ (LinearMap.range
      (D.shifted s)).topologicalClosure := by
    rw [htop]
    exact Submodule.mem_top
  have hrange : ((LinearMap.range (D.shifted s)) : Set E)
      = Set.range (D.shifted s) := by
    ext v
    simp [LinearMap.mem_range]
  rw [← hrange, ← Submodule.topologicalClosure_coe]
  exact hw

/-- Every vector is a limit of shifted core vectors. -/
theorem exists_seq_shifted_tendsto {s : ℝ}
    (hs : s = 1 ∨ s = -1) (w : E) :
    ∃ x : ℕ → D.T.domain,
      Tendsto (fun k => D.shifted s (x k)) atTop
        (𝓝 w) := by
  have hw : w ∈ closure (Set.range (D.shifted s)) :=
    D.dense_range_shifted hs w
  rw [mem_closure_iff_seq_limit] at hw
  obtain ⟨u, hu_mem, hu_lim⟩ := hw
  have hchoice : ∀ k, ∃ x : D.T.domain,
      D.shifted s x = u k := fun k => hu_mem k
  choose x hx using hchoice
  exact ⟨x, hu_lim.congr (fun k => (hx k).symm)⟩

/-- **Essential self-adjointness, graph form**: every
adjoint graph pair is a closure graph pair. -/
theorem adjoint_le_closure : D.T† ≤ D.T.closure := by
  have key : ∀ y : D.T†.domain,
      ∃ a : D.T.closure.domain,
        a.1 = y.1 ∧ D.T.closure a = D.T† y := by
    intro y
    obtain ⟨x, hx⟩ := D.exists_seq_shifted_tendsto
      (s := 1) (Or.inl rfl) (D.T† y + Complex.I • y.1)
    -- `x k` is Cauchy by the shift estimate
    have hcauchy_shifted :
        CauchySeq fun k => D.shifted 1 (x k) :=
      hx.cauchySeq
    have hcauchy_x : CauchySeq fun k => (x k).1 := by
      rw [Metric.cauchySeq_iff] at hcauchy_shifted ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy_shifted ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      have hdist := hN m hm n hn
      rw [dist_eq_norm] at hdist ⊢
      have hsub : (x m).1 - (x n).1
          = ((x m - x n : D.T.domain) : E) := by
        simp
      rw [hsub]
      refine lt_of_le_of_lt
        (D.norm_le_norm_shifted (Or.inl rfl)
          (x m - x n)) ?_
      have hmap : D.shifted 1 (x m - x n)
          = D.shifted 1 (x m) - D.shifted 1 (x n) :=
        map_sub _ _ _
      rw [hmap]
      exact hdist
    obtain ⟨xlim, hxlim⟩ :=
      cauchySeq_tendsto_of_complete hcauchy_x
    have hTx_lim : Tendsto (fun k => D.T (x k)) atTop
        (𝓝 (D.T† y + Complex.I • y.1
          - Complex.I • xlim)) := by
      have h1 : Tendsto (fun k => Complex.I • (x k).1)
          atTop (𝓝 (Complex.I • xlim)) :=
        Tendsto.const_smul hxlim _
      have h2 := hx.sub h1
      refine h2.congr fun k => ?_
      rw [shifted_apply]
      simp only [Complex.ofReal_one, one_mul]
      abel
    -- the limit pair is in the closure graph
    have hmem : (xlim, D.T† y + Complex.I • y.1
          - Complex.I • xlim)
        ∈ D.T.closure.graph := by
      rw [← D.isClosable.graph_closure_eq_closure_graph]
      have hset : (xlim, D.T† y + Complex.I • y.1
            - Complex.I • xlim)
          ∈ (D.T.graph.topologicalClosure :
            Set (E × E)) := by
        rw [Submodule.topologicalClosure_coe]
        apply mem_closure_of_tendsto
          (hxlim.prodMk_nhds hTx_lim)
        filter_upwards with k
        exact LinearPMap.mem_graph D.T (x k)
      exact hset
    rw [LinearPMap.mem_graph_iff] at hmem
    obtain ⟨a, ha1, ha2⟩ := hmem
    -- `z = y - xlim` is a deficiency eigenvector
    have ha_adjoint : a.1 ∈ D.T†.domain :=
      D.closure_le_adjoint.1 a.2
    have hz_mem : y.1 - xlim ∈ D.T†.domain := by
      have h := Submodule.sub_mem _ y.2 ha_adjoint
      rwa [ha1] at h
    have hz_eq : D.T† ⟨y.1 - xlim, hz_mem⟩
        = (((-1 : ℝ) : ℂ) * Complex.I)
          • (y.1 - xlim) := by
      have hsub_eq : (⟨y.1 - xlim, hz_mem⟩ :
            D.T†.domain)
          = y - ⟨a.1, ha_adjoint⟩ := by
        apply Subtype.ext
        simp [ha1]
      rw [hsub_eq]
      simp only [← LinearPMap.toFun_eq_coe]
      rw [map_sub]
      simp only [LinearPMap.toFun_eq_coe]
      have hclosure_val : D.T† ⟨a.1, ha_adjoint⟩
          = D.T.closure a :=
        (D.closure_le_adjoint.2 rfl).symm
      rw [hclosure_val, ha2]
      simp only [Complex.ofReal_neg, Complex.ofReal_one]
      module
    have hz0 : y.1 - xlim = 0 :=
      D.adjoint_eigenvector_eq_zero (Or.inr rfl) hz_eq
    have hx_eq : xlim = y.1 := by
      have h := sub_eq_zero.mp hz0
      exact h.symm
    refine ⟨a, ?_, ?_⟩
    · rw [ha1, hx_eq]
    · rw [ha2, hx_eq]
      abel
  refine ⟨fun y hy => ?_, fun {x y} hxy => ?_⟩
  · obtain ⟨a, ha1, -⟩ := key ⟨y, hy⟩
    have ha1' : a.1 = y := ha1
    rw [← ha1']
    exact a.2
  · obtain ⟨a, ha1, ha2⟩ := key x
    have haa : y = a :=
      Subtype.ext (hxy.symm.trans ha1.symm)
    rw [haa, ha2]

/-- **Essential self-adjointness**: `closure T = T†`. -/
theorem closure_eq_adjoint :
    D.T.closure = D.T† :=
  le_antisymm D.closure_le_adjoint D.adjoint_le_closure

/-- The closure is self-adjoint. -/
theorem isSelfAdjoint_closure :
    IsSelfAdjoint D.T.closure :=
  stone_isSelfAdjoint_closure_of_esa D.dense_domain
    D.symmetric D.closure_eq_adjoint

/-- The core domain is a core of the closure. -/
theorem hasCore_closure :
    D.T.closure.HasCore D.T.domain :=
  LinearPMap.closureHasCore D.T

/-- Extension form: any symmetric densely defined
extension `S` of `T` has the same closure and adjoint,
is essentially self-adjoint, and `T.domain` is a core
of `closure S`. -/
theorem closure_extension_eq {S : E →ₗ.[ℂ] E}
    (hTS : D.T ≤ S)
    (hSdense : Dense (S.domain : Set E))
    (hSsym : S.IsFormalAdjoint S) :
    S.closure = D.T.closure ∧ S.closure = S†
      ∧ IsSelfAdjoint S.closure
      ∧ S.closure.HasCore D.T.domain := by
  have hSclosable : S.IsClosable :=
    stone_isClosable_of_symmetric hSdense hSsym
  have h1 : D.T.closure ≤ S.closure :=
    hSclosable.closure_mono hTS
  have h2 : S.closure ≤ S† :=
    stone_closure_le_adjoint hSdense hSsym
  have h3 : S† ≤ D.T† :=
    stone_adjoint_antitone D.dense_domain hTS
  have h4 : D.T† = D.T.closure :=
    D.closure_eq_adjoint.symm
  have hclosure_eq : S.closure = D.T.closure :=
    le_antisymm (le_trans h2 (le_trans h3 h4.le)) h1
  have hesa : S.closure = S† :=
    le_antisymm h2
      (le_trans h3 (le_trans h4.le h1))
  refine ⟨hclosure_eq, hesa,
    stone_isSelfAdjoint_closure_of_esa hSdense hSsym
      hesa, ?_⟩
  constructor
  · intro v hv
    exact h1.1 (D.T.le_closure.1 hv)
  · have hdomrestrict :
        (S.closure.domRestrict D.T.domain) = D.T := by
      apply LinearPMap.ext
      · rw [LinearPMap.domRestrict_domain]
        exact inf_eq_left.mpr
          (fun v hv => h1.1 (D.T.le_closure.1 hv))
      · intro v hv hg
        have hval1 : S.closure.domRestrict D.T.domain
              ⟨v, hv⟩
            = S.closure ⟨v, h1.1
                (D.T.le_closure.1 hg)⟩ :=
          LinearPMap.domRestrict_apply rfl
        have hval2 : S.closure ⟨v, h1.1
              (D.T.le_closure.1 hg)⟩
            = S ⟨v, hTS.1 hg⟩ := by
          have h := S.le_closure.2
            (x := ⟨v, hTS.1 hg⟩)
            (y := ⟨v, h1.1 (D.T.le_closure.1 hg)⟩) rfl
          exact h.symm
        have hval3 : S ⟨v, hTS.1 hg⟩
            = D.T ⟨v, hg⟩ := by
          have h := hTS.2 (x := ⟨v, hg⟩)
            (y := ⟨v, hTS.1 hg⟩) rfl
          exact h.symm
        rw [hval1, hval2, hval3]
    rw [hdomrestrict, hclosure_eq]

end StoneGroupData

/-! ## Stone identification in generator form -/

namespace StoneGroupData

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]
  (D : StoneGroupData E)

/-- Derivative of the group on the closure domain:
`(d/dt) U(t)y = U(t)(i·closure T y)` for
`y ∈ D(closure T)`. Core approximants in graph norm,
derivatives converging uniformly by unitarity. -/
theorem deriv_closure (y : D.T.closure.domain)
    (t0 : ℝ) :
    HasDerivAt (fun t : ℝ => D.U t y.1)
      (D.U t0 (Complex.I • D.T.closure y)) t0 := by
  have hclos : D.T.IsClosable := D.isClosable
  have hmem : (y.1, D.T.closure y)
      ∈ closure (D.T.graph : Set (E × E)) := by
    have h := LinearPMap.mem_graph D.T.closure y
    rw [← hclos.graph_closure_eq_closure_graph] at h
    have hset : (y.1, D.T.closure y)
        ∈ (D.T.graph.topologicalClosure : Set (E × E)) :=
      h
    rwa [Submodule.topologicalClosure_coe] at hset
  rw [mem_closure_iff_seq_limit] at hmem
  obtain ⟨u, hu_mem, hu_lim⟩ := hmem
  have hchoice : ∀ k, ∃ a : D.T.domain,
      a.1 = (u k).1 ∧ D.T a = (u k).2 := by
    intro k
    have h : u k ∈ D.T.graph := hu_mem k
    rw [LinearPMap.mem_graph_iff] at h
    exact h
  choose a ha1 ha2 using hchoice
  have ha_lim : Tendsto (fun k => (a k).1) atTop
      (𝓝 y.1) := by
    have h := (continuous_fst.tendsto _).comp hu_lim
    simpa [ha1, Function.comp_def] using h
  have hTa_lim : Tendsto (fun k => D.T (a k)) atTop
      (𝓝 (D.T.closure y)) := by
    have h := (continuous_snd.tendsto _).comp hu_lim
    simpa [ha2, Function.comp_def] using h
  apply hasDerivAt_of_tendstoUniformly
    (f := fun k t => D.U t (a k).1)
    (f' := fun k t => D.U t (Complex.I • D.T (a k)))
    (g := fun t => D.U t y.1)
    (g' := fun t => D.U t (Complex.I • D.T.closure y))
    (l := atTop)
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hev : ∀ᶠ k in atTop,
        dist (D.T (a k)) (D.T.closure y) < ε :=
      hTa_lim.eventually (Metric.ball_mem_nhds _ hε)
    filter_upwards [hev] with k hk t
    rw [dist_eq_norm, ← map_sub, D.norm_U,
      ← smul_sub, norm_smul]
    simp only [Complex.norm_I, one_mul]
    rw [← dist_eq_norm]
    rwa [dist_comm]
  · filter_upwards with k t
    exact D.deriv_core (a k) t
  · intro t
    exact ((D.U t).continuous.tendsto y.1).comp ha_lim


/-- Testing a group derivative against core vectors:
if `(d/dt)|₀ U(t)y = z` then
`⟨-i·z, x⟩ = ⟨y, Tx⟩` for core `x`. -/
theorem adjoint_inner_of_hasDerivAt
    {y z : E}
    (hz : HasDerivAt (fun t : ℝ => D.U t y) z 0)
    (x : D.T.domain) :
    inner ℂ (-Complex.I • z) x.1
      = inner ℂ y (D.T x) := by
  have hderiv1 : HasDerivAt
      (fun t : ℝ => inner ℂ x.1 (D.U t y))
      (inner ℂ x.1 z) 0 := by
    have h := ((innerSL ℂ x.1).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      0 hz
    refine h.congr_deriv ?_
    simp [innerSL_apply_apply]
  have hfun : (fun t : ℝ => inner ℂ x.1 (D.U t y))
      = fun t : ℝ =>
        (starRingEnd ℂ) (inner ℂ y (D.U (-t) x.1)) := by
    funext t
    rw [← inner_conj_symm, D.U_adjoint_inner]
  have hderiv_neg : HasDerivAt
      (fun t : ℝ => D.U (-t) x.1)
      (-(Complex.I • D.T x)) 0 := by
    have h0 : HasDerivAt (fun t : ℝ => D.U t x.1)
        (Complex.I • D.T x) (-0) := by
      simpa using D.deriv_zero_core x
    have h := h0.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def] using h
  have hderiv2 : HasDerivAt
      (fun t : ℝ => inner ℂ y (D.U (-t) x.1))
      (inner ℂ y (-(Complex.I • D.T x))) 0 := by
    have h := ((innerSL ℂ y).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      0 hderiv_neg
    refine h.congr_deriv ?_
    simp [innerSL_apply_apply]
  have hderiv3 : HasDerivAt
      (fun t : ℝ =>
        (starRingEnd ℂ) (inner ℂ y (D.U (-t) x.1)))
      ((starRingEnd ℂ)
        (inner ℂ y (-(Complex.I • D.T x)))) 0 := by
    have h := HasDerivAt.star hderiv2
    simpa [Complex.star_def] using h
  rw [hfun] at hderiv1
  have heq : inner ℂ x.1 z
      = (starRingEnd ℂ)
          (inner ℂ y (-(Complex.I • D.T x))) :=
    hderiv1.unique hderiv3
  rw [inner_smul_left]
  simp only [map_neg, Complex.conj_I]
  rw [← inner_conj_symm z x.1, heq]
  simp only [inner_neg_right, inner_smul_right,
    map_mul, map_neg, Complex.conj_I, Complex.conj_conj]
  simp only [neg_neg, mul_neg, ← mul_assoc,
    Complex.I_mul_I]
  simp

/-- Differentiability at `0` characterizes the closure
domain: if `(d/dt)|₀ U(t)y = z` then `y ∈ D(closure T)`
and `z = i·closure T y`. Testing against core vectors
puts `y` in `D(T†)`, and essential self-adjointness
identifies `T†` with the closure. -/
theorem mem_closure_domain_of_hasDerivAt
    {y z : E}
    (hz : HasDerivAt (fun t : ℝ => D.U t y) z 0) :
    ∃ a : D.T.closure.domain,
      a.1 = y ∧ z = Complex.I • D.T.closure a := by
  have hy_adjoint : y ∈ D.T†.domain :=
    LinearPMap.mem_adjoint_domain_of_exists y
      ⟨-Complex.I • z,
        fun x => D.adjoint_inner_of_hasDerivAt hz x⟩
  have hy_closure : y ∈ D.T.closure.domain := by
    have h : y ∈ D.T†.domain := hy_adjoint
    rwa [← D.closure_eq_adjoint] at h
  refine ⟨⟨y, hy_closure⟩, rfl, ?_⟩
  have hval : D.T.closure ⟨y, hy_closure⟩
      = -Complex.I • z := by
    have h1 : D.T.closure ⟨y, hy_closure⟩
        = D.T† ⟨y, hy_adjoint⟩ :=
      D.closure_le_adjoint.2 rfl
    rw [h1]
    exact LinearPMap.adjoint_apply_eq D.dense_domain _
      (fun x => D.adjoint_inner_of_hasDerivAt hz x)
  rw [hval, smul_smul]
  simp

/-- **Stone generator characterization**: `y` is a
differentiability point of the group at `0` iff
`y ∈ D(closure T)`, and then the derivative is
`i·closure T y`. This is the Stone identification of
`U` as `exp(i·closure T)` in generator form. -/
theorem hasDerivAt_zero_iff_mem_closure_domain
    (y : E) :
    (∃ z : E, HasDerivAt (fun t : ℝ => D.U t y) z 0)
      ↔ y ∈ D.T.closure.domain := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨a, ha1, -⟩ :=
      D.mem_closure_domain_of_hasDerivAt hz
    rw [← ha1]
    exact a.2
  · intro hy
    exact ⟨Complex.I • D.T.closure ⟨y, hy⟩, by
      have h := D.deriv_closure ⟨y, hy⟩ 0
      rwa [D.U_zero] at h⟩

/-- The group preserves the closure domain and commutes
with the closure: `closure T (U(t)y) = U(t)(closure T y)`. -/
theorem closure_U (y : D.T.closure.domain) (t0 : ℝ) :
    ∃ a : D.T.closure.domain,
      a.1 = D.U t0 y.1
        ∧ D.T.closure a = D.U t0 (D.T.closure y) := by
  have hderiv : HasDerivAt
      (fun t : ℝ => D.U t (D.U t0 y.1))
      (D.U t0 (Complex.I • D.T.closure y)) 0 := by
    have hfun : (fun t : ℝ => D.U t (D.U t0 y.1))
        = fun t : ℝ => D.U (t + t0) y.1 := by
      funext t
      rw [D.U_add]
    rw [hfun]
    have h := D.deriv_closure y t0
    have h2 := HasDerivAt.comp_add_const 0 t0
      (by simpa using h)
    refine h2.congr_deriv ?_
    simp
  obtain ⟨a, ha1, ha2⟩ :=
    D.mem_closure_domain_of_hasDerivAt hderiv
  refine ⟨a, ha1, ?_⟩
  have h3 : Complex.I • D.T.closure a
      = Complex.I • D.U t0 (D.T.closure y) := by
    rw [← ha2, map_smul]
  have h4 := congrArg
    (fun v : E => Complex.I⁻¹ • v) h3
  simpa [smul_smul] using h4

end StoneGroupData

/-! ## Core field and momentum operators -/

/-- The field `φ(f)` as an endomorphism of the
finite-support core. -/
noncomputable def coreField (f : ℕ →₀ ℝ) :
    ComplexCore →ₗ[ℂ] ComplexCore :=
  ((complexSmearedField f).toFun.comp
    (Submodule.inclusion
      (complexFinite_le_smearedDomain f))).codRestrict
    complexFiniteSupportDomain
    (fun x => complexSmearedField_mem_finiteSupportDomain
      f x.2 (complexFinite_le_smearedDomain f x.2))

/-- The momentum `π(g)` as an endomorphism of the
finite-support core. -/
noncomputable def coreMomentum (g : ℕ →₀ ℝ) :
    ComplexCore →ₗ[ℂ] ComplexCore :=
  ((complexSmearedMomentum g).toFun.comp
    (Submodule.inclusion
      (complexFinite_le_smearedDomain g))).codRestrict
    complexFiniteSupportDomain
    (fun x =>
      complexSmearedMomentum_mem_finiteSupportDomain
        g x.2 (complexFinite_le_smearedDomain g x.2))

theorem coreField_coe (f : ℕ →₀ ℝ) (x : ComplexCore) :
    ((coreField f x : ComplexCore) :
        ComplexOccupationHilbert)
      = complexSmearedField f
          ⟨x.1, complexFinite_le_smearedDomain f x.2⟩ :=
  rfl

theorem coreMomentum_coe (g : ℕ →₀ ℝ)
    (x : ComplexCore) :
    ((coreMomentum g x : ComplexCore) :
        ComplexOccupationHilbert)
      = complexSmearedMomentum g
          ⟨x.1, complexFinite_le_smearedDomain g x.2⟩ :=
  rfl

/-- A core endomorphism as a partial operator with the
finite-support domain. -/
noncomputable def corePMapOf
    (L : ComplexCore →ₗ[ℂ] ComplexCore) :
    ComplexOccupationHilbert →ₗ.[ℂ]
      ComplexOccupationHilbert where
  domain := complexFiniteSupportDomain
  toFun :=
    { toFun := fun x => (L x).1
      map_add' := fun x y => by
        show (L (x + y)).1 = (L x).1 + (L y).1
        rw [map_add]
        rfl
      map_smul' := fun r x => by
        show (L (r • x)).1 = r • (L x).1
        rw [map_smul]
        rfl }

theorem corePMapOf_apply
    (L : ComplexCore →ₗ[ℂ] ComplexCore)
    (x : (corePMapOf L).domain) :
    corePMapOf L x = (L x).1 :=
  rfl

/-- The field `φ(f)` restricted to the finite-support
core, as a partial operator. -/
noncomputable def fieldCorePMap (f : ℕ →₀ ℝ) :
    ComplexOccupationHilbert →ₗ.[ℂ]
      ComplexOccupationHilbert :=
  corePMapOf (coreField f)

/-- The momentum `π(g)` restricted to the
finite-support core, as a partial operator. -/
noncomputable def momentumCorePMap (g : ℕ →₀ ℝ) :
    ComplexOccupationHilbert →ₗ.[ℂ]
      ComplexOccupationHilbert :=
  corePMapOf (coreMomentum g)

theorem fieldCorePMap_le (f : ℕ →₀ ℝ) :
    fieldCorePMap f ≤ complexSmearedField f :=
  ⟨complexFinite_le_smearedDomain f, fun {x y} hxy => by
    have h : (coreField f ⟨x.1, x.2⟩).1
        = complexSmearedField f y := by
      rw [coreField_coe]
      congr 1
      exact Subtype.ext hxy
    exact h⟩

theorem momentumCorePMap_le (g : ℕ →₀ ℝ) :
    momentumCorePMap g ≤ complexSmearedMomentum g :=
  ⟨complexFinite_le_smearedDomain g, fun {x y} hxy => by
    have h : (coreMomentum g ⟨x.1, x.2⟩).1
        = complexSmearedMomentum g y := by
      rw [coreMomentum_coe]
      congr 1
      exact Subtype.ext hxy
    exact h⟩

/-! ## Displacement Stone data -/

/-- Powers of the displacement generator on the core:
`G(α)ⁿ = iⁿ Lⁿ` when `G(α) = iL` on the core. -/
theorem weylGenerator_pow_eq_of_hgen
    (α : ℕ →₀ ℂ)
    (L : ComplexCore →ₗ[ℂ] ComplexCore)
    (hgen : ∀ x : ComplexCore,
      ((weylGenerator α x : ComplexCore) :
          ComplexOccupationHilbert)
        = Complex.I • (L x).1)
    (n : ℕ) (x : ComplexCore) :
    ((weylGenerator α) ^ n) x
      = Complex.I ^ n • ((L ^ n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ((weylGenerator α) ^ (n + 1)) x
        = weylGenerator α
            (((weylGenerator α) ^ n) x) := by
      rw [pow_succ', Module.End.mul_apply]
    have hgen' : weylGenerator α ((L ^ n) x)
        = Complex.I • ((L ^ (n + 1)) x) := by
      apply Subtype.ext
      rw [hgen]
      have hL : ((L ^ (n + 1)) x : ComplexCore)
          = L ((L ^ n) x) := by
        rw [pow_succ', Module.End.mul_apply]
      rw [hL]
      rfl
    rw [hstep, ih, map_smul, hgen', smul_smul,
      pow_succ']
    congr 1

/-- Stone group data from a displacement generator:
given `α` and a core endomorphism `L` with
`G(α) = iL` on the core and `L` symmetric for the core
inner product, the displacement group `t ↦ W(tα)` is
generated by `iL`. -/
noncomputable def displacementStoneData
    (α : ℕ →₀ ℂ)
    (L : ComplexCore →ₗ[ℂ] ComplexCore)
    (hgen : ∀ x : ComplexCore,
      ((weylGenerator α x : ComplexCore) :
          ComplexOccupationHilbert)
        = Complex.I • (L x).1)
    (hsym : ∀ x y : ComplexCore,
      inner ℂ (L x).1 y.1 = inner ℂ x.1 (L y).1) :
    StoneGroupData ComplexOccupationHilbert where
  T := corePMapOf L
  coreEnd := L
  coreEnd_coe := fun x => rfl
  U := fun t => weylDisplacementCLM (t • α)
  dense_domain := complexFiniteSupportDomain_dense
  symmetric := fun x y => hsym x y
  norm_U := fun t u => norm_weylDisplacement _ u
  U_zero := fun u => by
    show weylDisplacement ((0 : ℝ) • α) u = u
    simp [weylDisplacement_zero]
  U_add := fun s t u => by
    show weylDisplacement ((s + t) • α) u
      = weylDisplacement (s • α)
          (weylDisplacement (t • α) u)
    rw [add_smul, weylDisplacement_mul]
    have hinner : weylTestInner (s • α) (t • α)
        = ((s * t * weylNormSq α : ℝ) : ℂ) := by
      have hs' : s • α = (s : ℂ) • α := by
        ext i
        simp [Finsupp.smul_apply, smul_eq_mul]
      have ht' : t • α = (t : ℂ) • α := by
        ext i
        simp [Finsupp.smul_apply, smul_eq_mul]
      rw [hs', ht', weylTestInner_smul_left,
        weylTestInner_smul_right, weylTestInner_self]
      simp only [Complex.conj_ofReal]
      push_cast
      ring
    rw [hinner]
    simp
  U_adjoint_inner := fun t u v => by
    show inner ℂ (weylDisplacement (t • α) u) v
      = inner ℂ u (weylDisplacement ((-t) • α) v)
    rw [neg_smul]
    exact weylDisplacement_adjoint_inner _ u v
  continuous_U := fun u =>
    continuous_weylDisplacement_real_smul α u
  deriv_zero_core := fun x => by
    have h := hasDerivAt_weylDisplacement_real_smul_core
      α x 0
    refine h.congr_deriv ?_
    simp only [zero_smul, weylDisplacement_zero]
    rw [hgen x]
    rfl
  series := fun t x => by
    change weylDisplacement (t • α) x.1
      = ∑' n : ℕ,
        ((t : ℂ) ^ n * ((Nat.factorial n : ℂ))⁻¹)
          • (Complex.I ^ n
            • (((L ^ n) (⟨x.1, x.2⟩ : ComplexCore)).1))
    have h := weylDisplacement_real_smul_series t α
      (⟨x.1, x.2⟩ : ComplexCore)
    refine h.trans ?_
    apply tsum_congr
    intro n
    rw [weylGenerator_pow_eq_of_hgen α L hgen n]
    rfl
  series_summable_norm := fun t x => by
    change Summable fun n : ℕ =>
      ‖((t : ℂ) ^ n * ((Nat.factorial n : ℂ))⁻¹)
        • (Complex.I ^ n
          • (((L ^ n) (⟨x.1, x.2⟩ : ComplexCore)).1))‖
    refine (summable_norm_weylTerm (t • α)
      (⟨x.1, x.2⟩ : ComplexCore)).congr fun n => ?_
    unfold weylTerm
    rw [weylGenerator_pow_real_smul,
      weylGenerator_pow_eq_of_hgen α L hgen n]
    simp only [Submodule.coe_smul, norm_smul, norm_mul,
      norm_pow, norm_inv, Complex.norm_I,
      Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, one_pow, one_mul]
    ring

/-- Stone data for the field: `U(tf)` generated by
`iφ(f)` on the core. -/
noncomputable def fieldStoneData (f : ℕ →₀ ℝ) :
    StoneGroupData ComplexOccupationHilbert :=
  displacementStoneData
    (Complex.I • complexOfRealTest f) (coreField f)
    (fun x => by
      rw [weylGenerator_field_core, coreField_coe])
    (fun x y => by
      rw [coreField_coe, coreField_coe]
      exact complexSmearedField_symmetric f
        ⟨x.1, complexFinite_le_smearedDomain f x.2⟩
        ⟨y.1, complexFinite_le_smearedDomain f y.2⟩)

/-- Stone data for the momentum: `V(tg)` generated by
`iπ(g)` on the core. -/
noncomputable def momentumStoneData (g : ℕ →₀ ℝ) :
    StoneGroupData ComplexOccupationHilbert :=
  displacementStoneData
    ((-1 / 2 : ℝ) • complexOfRealTest g)
    (coreMomentum g)
    (fun x => by
      rw [weylGenerator_momentum_core, coreMomentum_coe])
    (fun x y => by
      rw [coreMomentum_coe, coreMomentum_coe]
      exact complexSmearedMomentum_symmetric g
        ⟨x.1, complexFinite_le_smearedDomain g x.2⟩
        ⟨y.1, complexFinite_le_smearedDomain g y.2⟩)

theorem fieldStoneData_T (f : ℕ →₀ ℝ) :
    (fieldStoneData f).T = fieldCorePMap f :=
  rfl

theorem momentumStoneData_T (g : ℕ →₀ ℝ) :
    (momentumStoneData g).T = momentumCorePMap g :=
  rfl

theorem fieldStoneData_coreEnd (f : ℕ →₀ ℝ) :
    (fieldStoneData f).coreEnd = coreField f :=
  rfl

theorem momentumStoneData_coreEnd (g : ℕ →₀ ℝ) :
    (momentumStoneData g).coreEnd = coreMomentum g :=
  rfl

theorem fieldStoneData_U (f : ℕ →₀ ℝ) (t : ℝ) :
    (fieldStoneData f).U t = weylFieldUnitary (t • f) := by
  apply ContinuousLinearMap.ext
  intro u
  show weylDisplacement
      (t • (Complex.I • complexOfRealTest f)) u
    = weylDisplacement
        (Complex.I • complexOfRealTest (t • f)) u
  congr 2
  rw [complexOfRealTest_real_smul]
  ext i
  simp [Finsupp.smul_apply, smul_eq_mul]
  ring

theorem momentumStoneData_U (g : ℕ →₀ ℝ) (t : ℝ) :
    (momentumStoneData g).U t
      = weylMomentumUnitary (t • g) := by
  apply ContinuousLinearMap.ext
  intro u
  show weylDisplacement
      (t • ((-1 / 2 : ℝ) • complexOfRealTest g)) u
    = weylDisplacement
        ((-1 / 2 : ℝ) • complexOfRealTest (t • g)) u
  congr 2
  rw [complexOfRealTest_real_smul, smul_comm]

/-! ## Essential self-adjointness of `φ(f)` and `π(g)` -/

/-- **Complex essential self-adjointness, field**:
`closure φ_core(f) = φ_core(f)†`, the closure is
self-adjoint, and the finite-support core is a core. -/
theorem field_essential_self_adjoint (f : ℕ →₀ ℝ) :
    (fieldCorePMap f).closure = (fieldCorePMap f)†
      ∧ IsSelfAdjoint (fieldCorePMap f).closure
      ∧ (fieldCorePMap f).closure.HasCore
          complexFiniteSupportDomain := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← fieldStoneData_T]
    exact (fieldStoneData f).closure_eq_adjoint
  · rw [← fieldStoneData_T]
    exact (fieldStoneData f).isSelfAdjoint_closure
  · rw [← fieldStoneData_T]
    exact (fieldStoneData f).hasCore_closure

/-- **Complex essential self-adjointness, momentum**:
`closure π_core(g) = π_core(g)†`, the closure is
self-adjoint, and the finite-support core is a core. -/
theorem momentum_essential_self_adjoint (g : ℕ →₀ ℝ) :
    (momentumCorePMap g).closure
        = (momentumCorePMap g)†
      ∧ IsSelfAdjoint (momentumCorePMap g).closure
      ∧ (momentumCorePMap g).closure.HasCore
          complexFiniteSupportDomain := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← momentumStoneData_T]
    exact (momentumStoneData g).closure_eq_adjoint
  · rw [← momentumStoneData_T]
    exact (momentumStoneData g).isSelfAdjoint_closure
  · rw [← momentumStoneData_T]
    exact (momentumStoneData g).hasCore_closure

/-- Weighted-domain field: `closure φ(f)` coincides
with `closure φ_core(f)` and with `φ(f)†`, is
self-adjoint, and the finite-support core is a core
of it. -/
theorem field_weighted_closure (f : ℕ →₀ ℝ) :
    (complexSmearedField f).closure
        = (fieldCorePMap f).closure
      ∧ (complexSmearedField f).closure
          = (complexSmearedField f)†
      ∧ IsSelfAdjoint (complexSmearedField f).closure
      ∧ (complexSmearedField f).closure.HasCore
          complexFiniteSupportDomain := by
  have h := (fieldStoneData f).closure_extension_eq (fieldCorePMap_le f)
    (complexSmearedDomain_dense f)
    (complexSmearedField_isFormalAdjoint f)
  exact h

/-- Weighted-domain momentum: `closure π(g)` coincides
with `closure π_core(g)` and with `π(g)†`, is
self-adjoint, and the finite-support core is a core
of it. -/
theorem momentum_weighted_closure (g : ℕ →₀ ℝ) :
    (complexSmearedMomentum g).closure
        = (momentumCorePMap g).closure
      ∧ (complexSmearedMomentum g).closure
          = (complexSmearedMomentum g)†
      ∧ IsSelfAdjoint (complexSmearedMomentum g).closure
      ∧ (complexSmearedMomentum g).closure.HasCore
          complexFiniteSupportDomain := by
  have h := (momentumStoneData g).closure_extension_eq
    (momentumCorePMap_le g)
    (complexSmearedDomain_dense g)
    (complexSmearedMomentum_isFormalAdjoint g)
  exact h

/-! ## Stone identification for `U(f)` and `V(g)` -/

/-- Exponential series on the core, field:
`U(f)x = ∑ₙ (iφ(f))ⁿx / n!` for finite-support `x`,
absolutely convergent. -/
theorem weylFieldUnitary_series_core (f : ℕ →₀ ℝ)
    (x : ComplexCore) :
    weylFieldUnitary f x.1
      = ∑' n : ℕ, ((Nat.factorial n : ℂ))⁻¹
          • (Complex.I ^ n
            • (((coreField f) ^ n) x).1) := by
  have h := (fieldStoneData f).series 1 x
  rw [fieldStoneData_U, fieldStoneData_coreEnd] at h
  simp only [one_smul, Complex.ofReal_one, one_pow,
    one_mul] at h
  exact h

/-- Exponential series on the core, momentum:
`V(g)x = ∑ₙ (iπ(g))ⁿx / n!` for finite-support `x`,
absolutely convergent. -/
theorem weylMomentumUnitary_series_core (g : ℕ →₀ ℝ)
    (x : ComplexCore) :
    weylMomentumUnitary g x.1
      = ∑' n : ℕ, ((Nat.factorial n : ℂ))⁻¹
          • (Complex.I ^ n
            • (((coreMomentum g) ^ n) x).1) := by
  have h := (momentumStoneData g).series 1 x
  rw [momentumStoneData_U, momentumStoneData_coreEnd] at h
  simp only [one_smul, Complex.ofReal_one, one_pow,
    one_mul] at h
  exact h

/-- Core vectors are analytic for `φ(f)`:
`∑ₙ ‖φ(f)ⁿx‖ / n!` converges. -/
theorem coreField_analytic (f : ℕ →₀ ℝ)
    (x : ComplexCore) :
    Summable fun n : ℕ =>
      ‖(((coreField f) ^ n) x).1‖
        / (Nat.factorial n : ℝ) :=
  (fieldStoneData f).summable_norm_iter_div_factorial x

/-- Core vectors are analytic for `π(g)`:
`∑ₙ ‖π(g)ⁿx‖ / n!` converges. -/
theorem coreMomentum_analytic (g : ℕ →₀ ℝ)
    (x : ComplexCore) :
    Summable fun n : ℕ =>
      ‖(((coreMomentum g) ^ n) x).1‖
        / (Nat.factorial n : ℝ) :=
  (momentumStoneData g).summable_norm_iter_div_factorial x

/-- **Stone identification, field, generator form**:
`y` is a differentiability point of `t ↦ U(tf)` at `0`
iff `y ∈ D(closure φ(f))`. -/
theorem weylFieldUnitary_hasDerivAt_zero_iff
    (f : ℕ →₀ ℝ) (y : ComplexOccupationHilbert) :
    (∃ z : ComplexOccupationHilbert,
        HasDerivAt (fun t : ℝ =>
          weylFieldUnitary (t • f) y) z 0)
      ↔ y ∈ (fieldCorePMap f).closure.domain := by
  have h := (fieldStoneData f).hasDerivAt_zero_iff_mem_closure_domain y
  rw [fieldStoneData_T] at h
  constructor
  · rintro ⟨z, hz⟩
    apply h.mp
    refine ⟨z, hz.congr_of_eventuallyEq ?_⟩
    · filter_upwards with t
      rw [fieldStoneData_U]
  · intro hy
    obtain ⟨z, hz⟩ := h.mpr hy
    refine ⟨z, hz.congr_of_eventuallyEq ?_⟩
    · filter_upwards with t
      rw [fieldStoneData_U]

/-- Derivative on the closure domain, field:
`(d/dt) U(tf)y = U(tf)(i·closure φ(f) y)` for
`y ∈ D(closure φ(f))`, every `t`. -/
theorem hasDerivAt_weylFieldUnitary_closure
    (f : ℕ →₀ ℝ)
    (y : (fieldCorePMap f).closure.domain) (t0 : ℝ) :
    HasDerivAt (fun t : ℝ =>
        weylFieldUnitary (t • f) y.1)
      (weylFieldUnitary (t0 • f)
        (Complex.I • (fieldCorePMap f).closure y)) t0 := by
  have h := (fieldStoneData f).deriv_closure y t0
  have hfun : (fun t : ℝ =>
        weylFieldUnitary (t • f) y.1)
      = fun t : ℝ => (fieldStoneData f).U t y.1 := by
    funext t
    rw [fieldStoneData_U]
  rw [hfun, ← fieldStoneData_U]
  exact h

/-- Derivative on the closure domain, momentum:
`(d/dt) V(tg)y = V(tg)(i·closure π(g) y)` for
`y ∈ D(closure π(g))`, every `t`. -/
theorem hasDerivAt_weylMomentumUnitary_closure
    (g : ℕ →₀ ℝ)
    (y : (momentumCorePMap g).closure.domain)
    (t0 : ℝ) :
    HasDerivAt (fun t : ℝ =>
        weylMomentumUnitary (t • g) y.1)
      (weylMomentumUnitary (t0 • g)
        (Complex.I • (momentumCorePMap g).closure y))
      t0 := by
  have h := (momentumStoneData g).deriv_closure y t0
  have hfun : (fun t : ℝ =>
        weylMomentumUnitary (t • g) y.1)
      = fun t : ℝ => (momentumStoneData g).U t y.1 := by
    funext t
    rw [momentumStoneData_U]
  rw [hfun, ← momentumStoneData_U]
  exact h

/-- **Stone identification, momentum, generator form**:
`y` is a differentiability point of `t ↦ V(tg)` at `0`
iff `y ∈ D(closure π(g))`. -/
theorem weylMomentumUnitary_hasDerivAt_zero_iff
    (g : ℕ →₀ ℝ) (y : ComplexOccupationHilbert) :
    (∃ z : ComplexOccupationHilbert,
        HasDerivAt (fun t : ℝ =>
          weylMomentumUnitary (t • g) y) z 0)
      ↔ y ∈ (momentumCorePMap g).closure.domain := by
  have h := (momentumStoneData g).hasDerivAt_zero_iff_mem_closure_domain y
  rw [momentumStoneData_T] at h
  constructor
  · rintro ⟨z, hz⟩
    apply h.mp
    refine ⟨z, hz.congr_of_eventuallyEq ?_⟩
    · filter_upwards with t
      rw [momentumStoneData_U]
  · intro hy
    obtain ⟨z, hz⟩ := h.mpr hy
    refine ⟨z, hz.congr_of_eventuallyEq ?_⟩
    · filter_upwards with t
      rw [momentumStoneData_U]

/-- `U(tf)` preserves `D(closure φ(f))` and commutes
with `closure φ(f)`. -/
theorem closure_field_U (f : ℕ →₀ ℝ)
    (y : (fieldCorePMap f).closure.domain) (t0 : ℝ) :
    ∃ a : (fieldCorePMap f).closure.domain,
      a.1 = weylFieldUnitary (t0 • f) y.1
        ∧ (fieldCorePMap f).closure a
          = weylFieldUnitary (t0 • f)
              ((fieldCorePMap f).closure y) := by
  obtain ⟨a, ha1, ha2⟩ := (fieldStoneData f).closure_U y t0
  refine ⟨⟨a.1, a.2⟩, ?_, ?_⟩
  · rw [ha1, fieldStoneData_U]
  · rw [show (fieldCorePMap f).closure ⟨a.1, a.2⟩
        = (fieldStoneData f).T.closure a from rfl,
      ha2, fieldStoneData_U]
    rfl

/-- `V(tg)` preserves `D(closure π(g))` and commutes
with `closure π(g)`. -/
theorem closure_momentum_U (g : ℕ →₀ ℝ)
    (y : (momentumCorePMap g).closure.domain)
    (t0 : ℝ) :
    ∃ a : (momentumCorePMap g).closure.domain,
      a.1 = weylMomentumUnitary (t0 • g) y.1
        ∧ (momentumCorePMap g).closure a
          = weylMomentumUnitary (t0 • g)
              ((momentumCorePMap g).closure y) := by
  obtain ⟨a, ha1, ha2⟩ := (momentumStoneData g).closure_U y t0
  refine ⟨⟨a.1, a.2⟩, ?_, ?_⟩
  · rw [ha1, momentumStoneData_U]
  · rw [show (momentumCorePMap g).closure ⟨a.1, a.2⟩
        = (momentumStoneData g).T.closure a from rfl,
      ha2, momentumStoneData_U]
    rfl

/-! ## Kills -/

theorem complexOfRealTest_ne_zero {f : ℕ →₀ ℝ}
    (hf : f ≠ 0) :
    Complex.I • complexOfRealTest f ≠ 0 := by
  intro hα
  apply hf
  ext i
  have h := congrFun (congrArg DFunLike.coe hα) i
  simp only [Finsupp.smul_apply, complexOfRealTest_apply,
    smul_eq_mul, Finsupp.zero_apply] at h
  have h2 : (f i : ℂ) = 0 := by
    rcases mul_eq_zero.mp h with hI | hfi
    · exact absurd hI Complex.I_ne_zero
    · exact hfi
  exact_mod_cast h2

/-- Kill: for `f ≠ 0`, the core field operator is not
closed — `U(f)Ω` is in the closure domain but outside
the finite-support core. Essential self-adjointness,
not self-adjointness on the core, is the correct
statement. -/
theorem fieldCorePMap_not_isClosed {f : ℕ →₀ ℝ}
    (hf : f ≠ 0) :
    ¬ (fieldCorePMap f).IsClosed := by
  intro hclosed
  obtain ⟨a, ha1, -⟩ := (fieldStoneData f).closure_U
    ⟨complexOccupationVacuum,
      (fieldCorePMap f).le_closure.1
        complexOccupationVacuum_mem_finiteSupportDomain⟩
    1
  have ha_mem : a.1 ∈ complexFiniteSupportDomain := by
    have hclosure_eq :
        (fieldCorePMap f).closure = fieldCorePMap f :=
      stone_closed_closure_eq hclosed
    have h2 : a.1 ∈ (fieldCorePMap f).closure.domain :=
      a.2
    rw [hclosure_eq] at h2
    exact h2
  rw [ha1, fieldStoneData_U] at ha_mem
  simp only [one_smul] at ha_mem
  rw [weylFieldUnitary_apply] at ha_mem
  exact weylDisplacement_vacuum_not_mem_finiteSupportDomain
    (complexOfRealTest_ne_zero hf) ha_mem

/-- Kill: for `f ≠ 0`, the core momentum operator is
not closed — `V(f)Ω` is in the closure domain but
outside the finite-support core. -/
theorem momentumCorePMap_not_isClosed {f : ℕ →₀ ℝ}
    (hf : f ≠ 0) :
    ¬ (momentumCorePMap f).IsClosed := by
  intro hclosed
  obtain ⟨a, ha1, -⟩ := (momentumStoneData f).closure_U
    ⟨complexOccupationVacuum,
      (momentumCorePMap f).le_closure.1
        complexOccupationVacuum_mem_finiteSupportDomain⟩
    1
  have ha_mem : a.1 ∈ complexFiniteSupportDomain := by
    have hclosure_eq :
        (momentumCorePMap f).closure
          = momentumCorePMap f :=
      stone_closed_closure_eq hclosed
    have h2 : a.1
        ∈ (momentumCorePMap f).closure.domain := a.2
    rw [hclosure_eq] at h2
    exact h2
  rw [ha1, momentumStoneData_U] at ha_mem
  simp only [one_smul] at ha_mem
  rw [weylMomentumUnitary_apply] at ha_mem
  apply weylDisplacement_vacuum_not_mem_finiteSupportDomain
    _ ha_mem
  intro hα
  apply hf
  ext i
  have h := congrFun (congrArg DFunLike.coe hα) i
  simp only [Finsupp.smul_apply, complexOfRealTest_apply,
    smul_eq_mul, Finsupp.zero_apply] at h
  have h2 : (f i : ℂ) = 0 := by
    rcases mul_eq_zero.mp h with h1 | hfi
    · norm_num at h1
    · exact hfi
  exact_mod_cast h2

/-- Kill: for `f ≠ 0`, the core field operator is not
self-adjoint as stated (self-adjoint operators are
closed); its closure is. -/
theorem fieldCorePMap_not_isSelfAdjoint {f : ℕ →₀ ℝ}
    (hf : f ≠ 0) :
    ¬ IsSelfAdjoint (fieldCorePMap f) :=
  fun h => fieldCorePMap_not_isClosed hf h.isClosed

/-- Kill: for `f ≠ 0`, the core momentum operator is
not self-adjoint as stated; its closure is. -/
theorem momentumCorePMap_not_isSelfAdjoint
    {f : ℕ →₀ ℝ} (hf : f ≠ 0) :
    ¬ IsSelfAdjoint (momentumCorePMap f) :=
  fun h => momentumCorePMap_not_isClosed hf h.isClosed

/-! ## Headline pin -/

/-- Headline pin, scoped fence on its face: for
finite-support real `f, g` with `f ≠ 0`, the field and
momentum are essentially self-adjoint on the
finite-support core and on their weighted domains
(closures self-adjoint, core a core), the Weyl
unitaries `U(f)`, `V(g)` are identified with
`exp(i·closure φ(f))`, `exp(i·closure π(g))` in
generator and core-series form, while the core
operators are not closed and not self-adjoint as
stated and `φ(f)`, `π(f)` remain unbounded with no
bounded everywhere-defined extension. NO CLAIM, dials
1/4: this is not continuum QFT, not Yang--Mills, not
Clay; no literal unbounded functional calculus, no
`ℓ²` test sequences, no OS bundle is claimed. -/
theorem stone_seat_pin (f g : ℕ →₀ ℝ) (hf : f ≠ 0) :
    (fieldCorePMap f).closure = (fieldCorePMap f)†
      ∧ IsSelfAdjoint (fieldCorePMap f).closure
      ∧ (momentumCorePMap g).closure
          = (momentumCorePMap g)†
      ∧ IsSelfAdjoint (momentumCorePMap g).closure
      ∧ (complexSmearedField f).closure
          = (complexSmearedField f)†
      ∧ (complexSmearedMomentum g).closure
          = (complexSmearedMomentum g)†
      ∧ (fieldCorePMap f).closure.HasCore
          complexFiniteSupportDomain
      ∧ (momentumCorePMap g).closure.HasCore
          complexFiniteSupportDomain
      ∧ (∀ y : ComplexOccupationHilbert,
          (∃ z : ComplexOccupationHilbert,
              HasDerivAt (fun t : ℝ =>
                weylFieldUnitary (t • f) y) z 0)
            ↔ y ∈ (fieldCorePMap f).closure.domain)
      ∧ (∀ y : ComplexOccupationHilbert,
          (∃ z : ComplexOccupationHilbert,
              HasDerivAt (fun t : ℝ =>
                weylMomentumUnitary (t • g) y) z 0)
            ↔ y ∈ (momentumCorePMap g).closure.domain)
      ∧ (∀ x : ComplexCore,
          weylFieldUnitary f x.1
            = ∑' n : ℕ, ((Nat.factorial n : ℂ))⁻¹
                • (Complex.I ^ n
                  • (((coreField f) ^ n) x).1))
      ∧ (∀ x : ComplexCore,
          weylMomentumUnitary g x.1
            = ∑' n : ℕ, ((Nat.factorial n : ℂ))⁻¹
                • (Complex.I ^ n
                  • (((coreMomentum g) ^ n) x).1))
      ∧ ¬ (fieldCorePMap f).IsClosed
      ∧ ¬ IsSelfAdjoint (fieldCorePMap f)
      ∧ ¬ (momentumCorePMap f).IsClosed
      ∧ ¬ IsSelfAdjoint (momentumCorePMap f)
      ∧ (¬ ∃ V : ComplexOccupationHilbert →L[ℂ]
              ComplexOccupationHilbert,
            ∀ x : complexSmearedDomain f,
              complexSmearedField f x = V x.1)
      ∧ (¬ ∃ V : ComplexOccupationHilbert →L[ℂ]
              ComplexOccupationHilbert,
            ∀ x : complexSmearedDomain f,
              complexSmearedMomentum f x = V x.1) := by
  refine ⟨(field_essential_self_adjoint f).1,
    (field_essential_self_adjoint f).2.1,
    (momentum_essential_self_adjoint g).1,
    (momentum_essential_self_adjoint g).2.1,
    (field_weighted_closure f).2.1,
    (momentum_weighted_closure g).2.1,
    (field_essential_self_adjoint f).2.2,
    (momentum_essential_self_adjoint g).2.2,
    fun y => weylFieldUnitary_hasDerivAt_zero_iff f y,
    fun y => weylMomentumUnitary_hasDerivAt_zero_iff g y,
    fun x => weylFieldUnitary_series_core f x,
    fun x => weylMomentumUnitary_series_core g x,
    fieldCorePMap_not_isClosed hf,
    fieldCorePMap_not_isSelfAdjoint hf,
    momentumCorePMap_not_isClosed hf,
    momentumCorePMap_not_isSelfAdjoint hf,
    complexSmearedField_not_bounded_operator hf,
    complexSmearedMomentum_not_bounded_operator hf⟩

end ThetLogos
