import ThetLogos.ProjectionValuedMeasureSeatPin
import Mathlib.MeasureTheory.Function.SimpleFuncDense

/-!
# Simple-to-Borel spectral integral limit at the diagonal seat

NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

## Where this sits (checked first, not duplicated)

* `SpectralBorelCalculusSeatPin.lean` defines the bounded
  Borel calculus `diagBorel a f = f(A)` at the diagonal seat
  `ℓ²(ℕ; ℂ)`, `A eₙ = aₙ eₙ`, proves the sharp norm
  `‖f(A)‖ = ⨆ n, ‖f (a n)‖`, and proves bounded pointwise
  convergence is strong convergence in the **contractive**
  form (sup bounds `1`).
* `ProjectionValuedMeasureSeatPin.lean` proves
  `diagPVM a S = P(S)` is a projection-valued measure at
  this seat (countable additivity in the strong topology)
  and identifies the simple-function integral
  `diagPVMSimpleIntegral a t c S = ∑ i ∈ t, c i • P(S i)`
  with `f(A)` for the simple function
  `f = ∑ i ∈ t, c i 1_{S i}`. Its named frontier includes:
  the passage from simple functions to general Borel `f`
  as an integral against a general `P`.

This brick is that passage **at the diagonal seat**, i.e.
the definition-by-limit of `∫ f dP` for bounded Borel
`f` and its identification with `f(A)`. The simple
approximants themselves are Mathlib's
`MeasureTheory.SimpleFunc.approxOn` (nearest-point simple
approximation inside the closed disc of radius `C`);
everything operator-side is proved here:

* **general bounded pointwise convergence is strong
  convergence**: uniformly bounded (`‖fₖ‖, ‖f‖ ≤ C`, any
  `C`, not only `C = 1`) Borel `fₖ → f` pointwise gives
  `fₖ(A) x → f(A) x` for every `x`, via a uniformly
  bounded form of the finite-support `3ε` argument;
* **simple integrals converge strongly to `f(A)`**: for
  any sequence of simple data whose simple functions are
  uniformly bounded by `C` and converge pointwise to a
  bounded Borel `f`, the PVM simple integrals
  `∫ fₖ dP` converge to `diagBorel a f = f(A)` for every
  vector `x`, with operator-norm bound `‖∫ fₖ dP‖ ≤ C`
  at every stage (no disjointness needed for this bound:
  it is the sup bound of the simple function itself) and
  `‖f(A)‖ ≤ C` at the limit; the strong limit is unique,
  so any such simple sequence defines the same integral;
* **existence**: every bounded Borel `f` (`‖f‖ ≤ C`,
  `0 ≤ C`) admits such a simple sequence, namely the
  canonical `approxOn` approximants written in PVM form
  `∑ z ∈ range φₖ, z • P(φₖ⁻¹' {z})`, each of norm `≤ C`,
  converging strongly to `f(A)`, hence also weakly
  (`⟪y, (∫ fₖ dP) x⟫ → ⟪y, f(A) x⟫`) and in vector norm;
* **uniform convergence does give norm convergence**:
  if `‖fₖ u - f u‖ ≤ εₖ` for all `u` with `εₖ → 0`,
  then `∫ fₖ dP → f(A)` in operator norm.

Kills at full volume: bounded pointwise convergence of
simple functions does **not** upgrade to operator-norm
convergence, so `∫ f dP` is a strong limit, not a norm
limit, in general. Concretely the simple functions
`1_{(-∞, k]}` are bounded by `1` and converge pointwise
to the bounded Borel constant `1`, their integrals
`P((-∞, k])` converge strongly to the identity for every
seat `a`, yet at the seat `a n = n` the residual
`‖1 - P((-∞, k])‖ = ‖P((k, ∞))‖ = 1` for every `k`: no
norm convergence, and the sup-norm gap of the functions
themselves stays `1` (at `u = k + 1`) while the strong
limit is exact. Uniform boundedness and pointwise
convergence buy strong convergence only.

FENCE ON ITS FACE: the diagonal spectral seat only —
`ℓ²(ℕ; ℂ)` with a real eigenvalue sequence `a`, where the
spectral theorem is explicit. This is **not** a general
spectral theorem, **not** a spectral integral
`∫ f(u) dP(u)` for a general unbounded self-adjoint
`LinearPMap`, and not a continuum statement. FRONTIER,
named not claimed: Mathlib at this pin has no spectral
measure / projection-valued measure and no Borel
functional calculus for general unbounded self-adjoint
operators, so the simple-to-Borel integral limit for a
general `A` (in particular the field/momentum operators
of the earlier seats) and the passage from this seat to
continuum spacetime fields remain frontier. No continuum
spacetime field, no OS bundle inhabited, no
represented-theory mass gap, NOT continuum
QFT/Yang--Mills/Clay. Euclidean covariance (E1) stands.
-/

open Filter Topology

namespace ThetLogos

/-! ## Uniformly bounded finite-support approximation -/

/-- The `3ε` argument with a uniform bound `C` in place of
contractivity: convergence on finite-support vectors, for
operator families uniformly bounded by `C`, extends to all
vectors. This generalises
`diagStone_tendsto_of_finite_approx` (the case `C = 1`). -/
theorem diagStone_tendsto_of_finite_approx_bounded
    {α : Type*} {l : Filter α} [NeBot l]
    {F : α → DiagStoneH →L[ℂ] DiagStoneH}
    {G : DiagStoneH →L[ℂ] DiagStoneH}
    {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ i y, ‖F i y‖ ≤ C * ‖y‖)
    (hG : ∀ y, ‖G y‖ ≤ C * ‖y‖)
    (hfin : ∀ y ∈ diagStoneFiniteSupport,
      Tendsto (fun i => F i y) l (𝓝 (G y)))
    (x : DiagStoneH) :
    Tendsto (fun i => F i x) l (𝓝 (G x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hC1 : (0 : ℝ) < C + 1 := by linarith
  set δ := ε / (3 * (C + 1)) with hδdef
  have hδ : 0 < δ :=
    div_pos hε (mul_pos (by norm_num) hC1)
  have hδε : (C + 1) * δ = ε / 3 := by
    rw [hδdef]
    field_simp
  have hδle : δ ≤ ε / 3 := by
    calc δ = 1 * δ := (one_mul δ).symm
      _ ≤ (C + 1) * δ :=
          mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε / 3 := hδε
  have hCδ : C * δ < ε / 3 := by
    calc C * δ < (C + 1) * δ :=
          mul_lt_mul_of_pos_right (by linarith) hδ
      _ = ε / 3 := hδε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
    (diagStone_tendsto_truncVec x)) δ hδ
  set y := diagStoneTruncVec x N with hy
  have hyx : dist y x < δ := hN N le_rfl
  have hfin' := (Metric.tendsto_nhds.mp
    (hfin y (diagStoneTruncVec_mem_finiteSupport x N)))
    δ hδ
  filter_upwards [hfin'] with i hi
  have hyx1 : ‖x - y‖ < δ := by
    rw [← dist_eq_norm, dist_comm]
    exact hyx
  have hyx2 : ‖y - x‖ < δ := by
    rw [← dist_eq_norm]
    exact hyx
  have h1 : dist (F i x) (F i y) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub]
    exact ((hF i (x - y)).trans
      (mul_le_mul_of_nonneg_left hyx1.le hC)).trans_lt hCδ
  have h3 : dist (G y) (G x) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub]
    exact ((hG (y - x)).trans
      (mul_le_mul_of_nonneg_left hyx2.le hC)).trans_lt hCδ
  have h2 : dist (F i y) (G y) ≤ ε / 3 :=
    hi.le.trans hδle
  have htri1 := dist_triangle (F i x) (F i y) (G x)
  have htri2 := dist_triangle (F i y) (G y) (G x)
  linarith

/-! ## Bounded pointwise convergence is strong convergence -/

/-- **Dominated convergence for the Borel calculus, general
bound**: bounded Borel `fₖ → f` pointwise with a uniform
sup bound `C` (any `C`, generalising the contractive form
`diagBorel_tendsto_of_pointwise`) gives strong convergence
`fₖ(A) x → f(A) x` for every `x`. -/
theorem diagBorel_tendsto_of_pointwise_bounded
    (a : ℕ → ℝ) {f : ℕ → ℝ → ℂ} {g : ℝ → ℂ} {C : ℝ}
    (hf : ∀ k, Measurable (f k)) (hg : Measurable g)
    (hbf : ∀ k u, ‖f k u‖ ≤ C)
    (hbg : ∀ u, ‖g u‖ ≤ C)
    (hlim : ∀ u : ℝ,
      Tendsto (fun k => f k u) atTop (𝓝 (g u)))
    (x : DiagStoneH) :
    Tendsto
      (fun k => diagBorel a (f k) (hf k) (hbf k) x)
      atTop
      (𝓝 (diagBorel a g hg hbg x)) := by
  refine diagStone_tendsto_of_finite_approx_bounded
    (F := fun k => diagBorel a (f k) (hf k) (hbf k))
    (G := diagBorel a g hg hbg)
    (C := max C 0) (le_max_right C 0) ?_ ?_ ?_ x
  · intro k y
    exact diagBorel_norm_apply_le a (hf k) (hbf k) y
  · intro y
    exact diagBorel_norm_apply_le a hg hbg y
  · rintro y ⟨s, hs⟩
    refine diagStone_tendsto_of_finite_support_coord
      (s := s) ?_ ?_ ?_
    · intro k n hn
      rw [diagBorel_apply_coord, hs n hn, mul_zero]
    · intro n hn
      rw [diagBorel_apply_coord, hs n hn, mul_zero]
    · intro n _
      rw [diagBorel_apply_coord]
      exact (hlim (a n)).mul_const (y n)

/-! ## Simple integrals: norm bound and strong limit -/

/-- Norm bound for a simple integral by the sup bound of
the simple function itself: `‖∫ f dP‖ ≤ C` whenever
`‖f u‖ ≤ C` for all `u`. No disjointness of the sets is
needed; this is the bounded Borel calculus bound through
`diagPVMSimpleIntegral_eq_diagBorel`. -/
theorem diagPVMSimpleIntegral_opNorm_le_of_function_bound
    {ι : Type*} (a : ℕ → ℝ) (t : Finset ι) (c : ι → ℂ)
    (S : ι → Set ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : Measurable (diagPVMSimpleFunction t c S))
    (hb : ∀ u : ℝ,
      ‖diagPVMSimpleFunction t c S u‖ ≤ C) :
    ‖diagPVMSimpleIntegral a t c S‖ ≤ C := by
  rw [diagPVMSimpleIntegral_eq_diagBorel a t c S hf hb]
  exact diagBorel_opNorm_le_of_bound a hf hb hC

/-- Vector form of the same bound:
`‖(∫ f dP) x‖ ≤ C * ‖x‖`. -/
theorem diagPVMSimpleIntegral_norm_apply_le_of_function_bound
    {ι : Type*} (a : ℕ → ℝ) (t : Finset ι) (c : ι → ℂ)
    (S : ι → Set ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : Measurable (diagPVMSimpleFunction t c S))
    (hb : ∀ u : ℝ,
      ‖diagPVMSimpleFunction t c S u‖ ≤ C)
    (x : DiagStoneH) :
    ‖diagPVMSimpleIntegral a t c S x‖ ≤ C * ‖x‖ := by
  rw [diagPVMSimpleIntegral_eq_diagBorel a t c S hf hb]
  refine (diagBorel_norm_apply_le a hf hb x).trans_eq ?_
  rw [max_eq_left hC]

/-- **Simple-to-Borel integral limit, strong form**: if the
simple functions `fₖ = ∑ i ∈ t k, c k i 1_{S k i}` are
uniformly bounded by `C` and converge pointwise to a
bounded Borel `f`, then the PVM simple integrals converge
strongly to `f(A)`: `(∫ fₖ dP) x → f(A) x` for every `x`.
This is the definition-by-limit of `∫ f dP` at the
diagonal seat, identified with the bounded Borel calculus. -/
theorem diagPVMSimpleIntegral_tendsto_diagBorel
    {ι : Type*} (a : ℕ → ℝ)
    {t : ℕ → Finset ι} {c : ℕ → ι → ℂ}
    {S : ℕ → ι → Set ℝ} {f : ℝ → ℂ} {C : ℝ}
    (hf : Measurable f) (hb : ∀ u : ℝ, ‖f u‖ ≤ C)
    (hS : ∀ k, ∀ i ∈ t k, MeasurableSet (S k i))
    (hbound : ∀ k u,
      ‖diagPVMSimpleFunction (t k) (c k) (S k) u‖ ≤ C)
    (hlim : ∀ u : ℝ,
      Tendsto
        (fun k => diagPVMSimpleFunction (t k) (c k) (S k) u)
        atTop (𝓝 (f u)))
    (x : DiagStoneH) :
    Tendsto
      (fun k => diagPVMSimpleIntegral a (t k) (c k) (S k) x)
      atTop
      (𝓝 (diagBorel a f hf hb x)) := by
  have heq : ∀ k,
      diagPVMSimpleIntegral a (t k) (c k) (S k)
        = diagBorel a
            (diagPVMSimpleFunction (t k) (c k) (S k))
            (diagPVMSimpleFunction_measurable
              (t k) (c k) (S k) (hS k))
            (hbound k) :=
    fun k => diagPVMSimpleIntegral_eq_diagBorel a
      (t k) (c k) (S k) _ _
  simp only [heq]
  exact diagBorel_tendsto_of_pointwise_bounded a
    (fun k => diagPVMSimpleFunction_measurable
      (t k) (c k) (S k) (hS k))
    hf hbound hb hlim x

/-- The strong limit of simple integrals is unique, hence
independent of the approximating simple sequence: any
operator `T` reached strongly by such a sequence is
`f(A)`. -/
theorem diagPVMSimpleIntegral_strong_limit_unique
    {ι : Type*} (a : ℕ → ℝ)
    {t : ℕ → Finset ι} {c : ℕ → ι → ℂ}
    {S : ℕ → ι → Set ℝ} {f : ℝ → ℂ} {C : ℝ}
    (hf : Measurable f) (hb : ∀ u : ℝ, ‖f u‖ ≤ C)
    (hS : ∀ k, ∀ i ∈ t k, MeasurableSet (S k i))
    (hbound : ∀ k u,
      ‖diagPVMSimpleFunction (t k) (c k) (S k) u‖ ≤ C)
    (hlim : ∀ u : ℝ,
      Tendsto
        (fun k => diagPVMSimpleFunction (t k) (c k) (S k) u)
        atTop (𝓝 (f u)))
    {T : DiagStoneH →L[ℂ] DiagStoneH}
    (hT : ∀ x : DiagStoneH,
      Tendsto
        (fun k => diagPVMSimpleIntegral a (t k) (c k) (S k) x)
        atTop (𝓝 (T x))) :
    T = diagBorel a f hf hb := by
  apply ContinuousLinearMap.ext
  intro x
  exact tendsto_nhds_unique (hT x)
    (diagPVMSimpleIntegral_tendsto_diagBorel a hf hb hS
      hbound hlim x)

/-- **Uniform convergence gives operator-norm convergence**
of the simple integrals: `‖fₖ - f‖ ≤ εₖ` everywhere with
`εₖ → 0` implies `∫ fₖ dP → f(A)` in operator norm.
Contrast the kill below: pointwise convergence alone
gives only strong convergence. -/
theorem diagPVMSimpleIntegral_tendsto_norm_of_uniform
    {ι : Type*} (a : ℕ → ℝ)
    {t : ℕ → Finset ι} {c : ℕ → ι → ℂ}
    {S : ℕ → ι → Set ℝ} {f : ℝ → ℂ} {ε : ℕ → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ u : ℝ, ‖f u‖ ≤ C)
    (hS : ∀ k, ∀ i ∈ t k, MeasurableSet (S k i))
    (hε : ∀ k, 0 ≤ ε k)
    (hεlim : Tendsto ε atTop (𝓝 0))
    (huniform : ∀ k u,
      ‖diagPVMSimpleFunction (t k) (c k) (S k) u - f u‖
        ≤ ε k) :
    Tendsto
      (fun k => diagPVMSimpleIntegral a (t k) (c k) (S k))
      atTop
      (𝓝 (diagBorel a f hf hb)) := by
  have hbound : ∀ k u,
      ‖diagPVMSimpleFunction (t k) (c k) (S k) u‖
        ≤ ε k + max C 0 := by
    intro k u
    calc ‖diagPVMSimpleFunction (t k) (c k) (S k) u‖
        = ‖(diagPVMSimpleFunction (t k) (c k) (S k) u
            - f u) + f u‖ := by rw [sub_add_cancel]
      _ ≤ ‖diagPVMSimpleFunction (t k) (c k) (S k) u
            - f u‖ + ‖f u‖ := norm_add_le _ _
      _ ≤ ε k + max C 0 :=
          add_le_add (huniform k u)
            ((hb u).trans (le_max_left C 0))
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_)
    hεlim
  have hmeas : ∀ k, Measurable
      (diagPVMSimpleFunction (t k) (c k) (S k)) :=
    fun k => diagPVMSimpleFunction_measurable
      (t k) (c k) (S k) (hS k)
  have hdiff :
      diagPVMSimpleIntegral a (t k) (c k) (S k)
        - diagBorel a f hf hb
      = diagBorel a
          (fun u =>
            diagPVMSimpleFunction (t k) (c k) (S k) u - f u)
          ((hmeas k).sub hf) (huniform k) := by
    rw [diagPVMSimpleIntegral_eq_diagBorel a (t k) (c k)
      (S k) (hmeas k) (hbound k),
      ← diagBorel_sub a (hmeas k) hf (hbound k) hb]
    exact diagBorel_ext_of_eqOn_range a fun _ => rfl
  rw [dist_eq_norm, hdiff]
  exact diagBorel_opNorm_le_of_bound a _ _ (hε k)

/-! ## Canonical simple approximants for bounded Borel `f` -/

/-- The canonical simple approximants to a bounded Borel
`f` with `‖f‖ ≤ C`: Mathlib's nearest-point simple
approximation inside the closed disc of radius `C`, so
every approximant is again bounded by `C`. -/
noncomputable def diagSpectralSimpleApprox
    {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (k : ℕ) : MeasureTheory.SimpleFunc ℝ ℂ :=
  MeasureTheory.SimpleFunc.approxOn f hf
    (Metric.closedBall (0 : ℂ) C) 0
    (Metric.mem_closedBall_self hC) k

theorem diagSpectralSimpleApprox_norm_le
    {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (k : ℕ) (u : ℝ) :
    ‖diagSpectralSimpleApprox hf hC k u‖ ≤ C := by
  have h : diagSpectralSimpleApprox hf hC k u
      ∈ Metric.closedBall (0 : ℂ) C :=
    MeasureTheory.SimpleFunc.approxOn_mem hf
      (Metric.mem_closedBall_self hC) k u
  rw [Metric.mem_closedBall, dist_zero_right] at h
  exact h

/-- The canonical approximants converge pointwise to `f`
at every `u`, given the bound `‖f u‖ ≤ C`. -/
theorem diagSpectralSimpleApprox_tendsto
    {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C) (u : ℝ) :
    Tendsto (fun k => diagSpectralSimpleApprox hf hC k u)
      atTop (𝓝 (f u)) := by
  show Tendsto (fun k =>
      MeasureTheory.SimpleFunc.approxOn f hf
        (Metric.closedBall (0 : ℂ) C) 0
        (Metric.mem_closedBall_self hC) k u)
    atTop (𝓝 (f u))
  apply MeasureTheory.SimpleFunc.tendsto_approxOn hf
  apply subset_closure
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hb u

/-- A simple function in PVM partition form: over its
finite range, `φ = ∑ z ∈ range φ, z 1_{φ⁻¹' {z}}`. -/
theorem diagPVMSimpleFunction_range_fiber
    (φ : MeasureTheory.SimpleFunc ℝ ℂ) (u : ℝ) :
    diagPVMSimpleFunction φ.range id
        (fun z => φ ⁻¹' {z}) u = φ u := by
  unfold diagPVMSimpleFunction
  refine (Finset.sum_eq_single (φ u) ?_ ?_).trans ?_
  · intro z _ hz
    have hu : u ∉ φ ⁻¹' {z} := by
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact fun h => hz h.symm
    simp [Set.indicator_of_notMem, hu]
  · intro h
    exact absurd
      (MeasureTheory.SimpleFunc.mem_range_self φ u) h
  · simp [Set.indicator_of_mem]

/-- The canonical simple integral approximating `f(A)`:
`∫ φₖ dP = ∑ z ∈ range φₖ, z • P(φₖ⁻¹' {z})` for the
canonical simple approximants `φₖ` to `f`. -/
noncomputable def diagSpectralIntegralApprox
    (a : ℕ → ℝ) {f : ℝ → ℂ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    DiagStoneH →L[ℂ] DiagStoneH :=
  diagPVMSimpleIntegral a
    (diagSpectralSimpleApprox hf hC k).range id
    (fun z => (diagSpectralSimpleApprox hf hC k) ⁻¹' {z})

/-- Each canonical simple integral is the Borel calculus
of the approximating simple function: `∫ φₖ dP = φₖ(A)`. -/
theorem diagSpectralIntegralApprox_eq_diagBorel
    (a : ℕ → ℝ) {f : ℝ → ℂ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    diagSpectralIntegralApprox a hf hC k
      = diagBorel a
          (⇑(diagSpectralSimpleApprox hf hC k))
          (diagSpectralSimpleApprox hf hC k).measurable
          (diagSpectralSimpleApprox_norm_le hf hC k) := by
  unfold diagSpectralIntegralApprox
  refine (diagPVMSimpleIntegral_eq_diagBorel (C := C)
    a _ _ _ ?_ ?_).trans ?_
  · exact diagPVMSimpleFunction_measurable _ _ _
      fun z _ =>
        (diagSpectralSimpleApprox hf hC k).measurableSet_fiber z
  · intro u
    rw [diagPVMSimpleFunction_range_fiber]
    exact diagSpectralSimpleApprox_norm_le hf hC k u
  · exact diagBorel_ext_of_eqOn_range a fun n =>
      diagPVMSimpleFunction_range_fiber _ (a n)

/-- **Norm bound at every stage**: `‖∫ φₖ dP‖ ≤ C`. -/
theorem diagSpectralIntegralApprox_opNorm_le
    (a : ℕ → ℝ) {f : ℝ → ℂ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    ‖diagSpectralIntegralApprox a hf hC k‖ ≤ C := by
  rw [diagSpectralIntegralApprox_eq_diagBorel a hf hC k]
  exact diagBorel_opNorm_le_of_bound a _ _ hC

theorem diagSpectralIntegralApprox_norm_apply_le
    (a : ℕ → ℝ) {f : ℝ → ℂ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (k : ℕ) (x : DiagStoneH) :
    ‖diagSpectralIntegralApprox a hf hC k x‖
      ≤ C * ‖x‖ :=
  ((diagSpectralIntegralApprox a hf hC k).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right
      (diagSpectralIntegralApprox_opNorm_le a hf hC k)
      (norm_nonneg x))

/-- **The simple-to-Borel integral limit**: the canonical
simple integrals converge strongly to `f(A)` for every
bounded Borel `f`: `(∫ φₖ dP) x → f(A) x` for every `x`.
Together with the norm bound `‖∫ φₖ dP‖ ≤ C` and
`‖f(A)‖ ≤ C`, this exhibits `∫ f dP = f(A)` as a strong
limit of simple integrals at the diagonal seat. -/
theorem diagSpectralIntegralApprox_tendsto
    (a : ℕ → ℝ) {f : ℝ → ℂ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ u : ℝ, ‖f u‖ ≤ C)
    (x : DiagStoneH) :
    Tendsto
      (fun k => diagSpectralIntegralApprox a hf hC k x)
      atTop
      (𝓝 (diagBorel a f hf hb x)) := by
  simp only [diagSpectralIntegralApprox_eq_diagBorel
    a hf hC]
  exact diagBorel_tendsto_of_pointwise_bounded a
    (fun k => (diagSpectralSimpleApprox hf hC k).measurable)
    hf
    (fun k => diagSpectralSimpleApprox_norm_le hf hC k)
    hb
    (fun u => diagSpectralSimpleApprox_tendsto hf hC hb u)
    x

/-- Weak form of the limit:
`⟪y, (∫ φₖ dP) x⟫ → ⟪y, f(A) x⟫`, the scalar-measure
integral `∫ f dμ_{y,x}` as a limit of simple integrals. -/
theorem diagSpectralIntegralApprox_tendsto_inner
    (a : ℕ → ℝ) {f : ℝ → ℂ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ u : ℝ, ‖f u‖ ≤ C)
    (x y : DiagStoneH) :
    Tendsto
      (fun k => inner ℂ y
        (diagSpectralIntegralApprox a hf hC k x))
      atTop
      (𝓝 (inner ℂ y (diagBorel a f hf hb x))) := by
  have h := ((innerSL ℂ y).continuous.tendsto _).comp
    (diagSpectralIntegralApprox_tendsto a hf hC hb x)
  simpa only [Function.comp_def, innerSL_apply_apply]
    using h

/-- Vector norms converge along the strong limit:
`‖(∫ φₖ dP) x‖ → ‖f(A) x‖`. -/
theorem diagSpectralIntegralApprox_tendsto_norm
    (a : ℕ → ℝ) {f : ℝ → ℂ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ u : ℝ, ‖f u‖ ≤ C)
    (x : DiagStoneH) :
    Tendsto
      (fun k => ‖diagSpectralIntegralApprox a hf hC k x‖)
      atTop
      (𝓝 ‖diagBorel a f hf hb x‖) :=
  (continuous_norm.tendsto _).comp
    (diagSpectralIntegralApprox_tendsto a hf hC hb x)

/-- **Existence, packaged**: every bounded Borel `f`
admits a sequence of simple data (finite range, values,
Borel fibres) whose simple functions are bounded by `C`,
converge pointwise to `f`, and whose PVM simple integrals
are bounded by `C` in operator norm and converge strongly
to `f(A)`. The spectral integral `∫ f dP` exists at the
diagonal seat as this strong limit and equals `f(A)`. -/
theorem diagSpectralIntegral_exists_simple_tendsto
    (a : ℕ → ℝ) {f : ℝ → ℂ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ u : ℝ, ‖f u‖ ≤ C) :
    ∃ (t : ℕ → Finset ℂ) (c : ℕ → ℂ → ℂ)
        (S : ℕ → ℂ → Set ℝ),
      (∀ k, ∀ i ∈ t k, MeasurableSet (S k i))
      ∧ (∀ k u,
          ‖diagPVMSimpleFunction (t k) (c k) (S k) u‖ ≤ C)
      ∧ (∀ u : ℝ,
          Tendsto
            (fun k =>
              diagPVMSimpleFunction (t k) (c k) (S k) u)
            atTop (𝓝 (f u)))
      ∧ (∀ k,
          ‖diagPVMSimpleIntegral a (t k) (c k) (S k)‖ ≤ C)
      ∧ ∀ x : DiagStoneH,
          Tendsto
            (fun k =>
              diagPVMSimpleIntegral a (t k) (c k) (S k) x)
            atTop
            (𝓝 (diagBorel a f hf hb x)) := by
  refine ⟨fun k => (diagSpectralSimpleApprox hf hC k).range,
    fun _ => id,
    fun k z => (diagSpectralSimpleApprox hf hC k) ⁻¹' {z},
    fun k z _ =>
      (diagSpectralSimpleApprox hf hC k).measurableSet_fiber z,
    fun k u => by
      rw [diagPVMSimpleFunction_range_fiber]
      exact diagSpectralSimpleApprox_norm_le hf hC k u,
    fun u => by
      simp only [diagPVMSimpleFunction_range_fiber]
      exact diagSpectralSimpleApprox_tendsto hf hC hb u,
    fun k => diagSpectralIntegralApprox_opNorm_le a hf hC k,
    fun x => diagSpectralIntegralApprox_tendsto a hf hC hb x⟩

/-! ## Kill: strong convergence is not norm convergence -/

/-- The truncation simple functions `1_{(-∞, k]}` converge
pointwise to the constant `1`, bounded by `1`. -/
theorem diagSpectralTruncation_simple_tendsto (u : ℝ) :
    Tendsto
      (fun k : ℕ => diagPVMSimpleFunction {()} (fun _ => 1)
        (fun _ => Set.Iic (k : ℝ)) u)
      atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt u
  refine tendsto_atTop_of_eventually_const (i₀ := N)
    fun k hk => ?_
  have hu : u ∈ Set.Iic (k : ℝ) := by
    simp only [Set.mem_Iic]
    exact hN.le.trans (by exact_mod_cast hk)
  simp [diagPVMSimpleFunction, Set.indicator_of_mem, hu]

/-- The truncation integrals converge **strongly** to the
identity at every seat `a`: `P((-∞, k]) x → x`. -/
theorem diagSpectralTruncation_strong (a : ℕ → ℝ)
    (x : DiagStoneH) :
    Tendsto
      (fun k : ℕ => diagPVMSimpleIntegral a {()}
        (fun _ => 1) (fun _ => Set.Iic (k : ℝ)) x)
      atTop (𝓝 x) := by
  have h := diagPVM_tendsto_of_eventually_mem a
    (fun k : ℕ => Set.Iic (k : ℝ)) Set.univ
    (fun u => by
      obtain ⟨N, hN⟩ := exists_nat_gt u
      refine eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
      constructor
      · intro _
        exact Set.mem_univ u
      · intro _
        simp only [Set.mem_Iic]
        exact hN.le.trans (by exact_mod_cast hk)) x
  rw [diagPVM_univ] at h
  simpa only [diagPVMSimpleIntegral_single_one,
    one_apply_eq_self] using h

/-- **Kill: the simple-to-Borel limit is strong, not norm.**
The simple functions `1_{(-∞, k]}` are bounded by `1` and
converge pointwise to the bounded Borel constant `1`,
their integrals converge strongly to the identity, yet at
the seat `a n = n` the operator-norm residual is exactly
`1` for every `k`, the integrals do not converge in
operator norm, and the sup-norm gap of the functions
stays `1`. Bounded pointwise convergence buys strong
convergence only; `∫ f dP` is not a norm limit in
general. -/
theorem diagSpectralIntegral_norm_convergence_kill :
    (∀ x : DiagStoneH,
      Tendsto
        (fun k : ℕ =>
          diagPVMSimpleIntegral (fun n : ℕ => (n : ℝ)) {()}
            (fun _ => 1) (fun _ => Set.Iic (k : ℝ)) x)
        atTop (𝓝 x))
    ∧ (∀ k : ℕ,
        ‖(1 : DiagStoneH →L[ℂ] DiagStoneH)
          - diagPVMSimpleIntegral (fun n : ℕ => (n : ℝ)) {()}
              (fun _ => 1) (fun _ => Set.Iic (k : ℝ))‖ = 1)
    ∧ ¬ Tendsto
        (fun k : ℕ =>
          diagPVMSimpleIntegral (fun n : ℕ => (n : ℝ)) {()}
            (fun _ => 1) (fun _ => Set.Iic (k : ℝ)))
        atTop (𝓝 1)
    ∧ ∀ k : ℕ, ∃ u : ℝ,
        ‖(1 : ℂ) - diagPVMSimpleFunction {()} (fun _ => 1)
            (fun _ => Set.Iic (k : ℝ)) u‖ = 1 := by
  have hres : ∀ k : ℕ,
      ‖(1 : DiagStoneH →L[ℂ] DiagStoneH)
        - diagPVMSimpleIntegral (fun n : ℕ => (n : ℝ)) {()}
            (fun _ => 1) (fun _ => Set.Iic (k : ℝ))‖ = 1 := by
    intro k
    rw [diagPVMSimpleIntegral_single_one,
      ← diagPVM_compl]
    apply diagPVM_opNorm_eq_one_of_mem
    refine ⟨k + 1, ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_Iic, not_le]
    exact_mod_cast Nat.lt_succ_self k
  refine ⟨fun x => diagSpectralTruncation_strong _ x,
    hres, ?_, ?_⟩
  · intro htend
    have hdiff : Tendsto (fun k : ℕ =>
        (1 : DiagStoneH →L[ℂ] DiagStoneH)
          - diagPVMSimpleIntegral (fun n : ℕ => (n : ℝ)) {()}
              (fun _ => 1) (fun _ => Set.Iic (k : ℝ)))
        atTop (𝓝 0) := by
      have h := (tendsto_const_nhds
        (x := (1 : DiagStoneH →L[ℂ] DiagStoneH))).sub htend
      simpa only [Pi.sub_apply, sub_self] using h
    have hnorm0 : Tendsto (fun k : ℕ =>
        ‖(1 : DiagStoneH →L[ℂ] DiagStoneH)
          - diagPVMSimpleIntegral (fun n : ℕ => (n : ℝ)) {()}
              (fun _ => 1) (fun _ => Set.Iic (k : ℝ))‖)
        atTop (𝓝 0) := by
      have h := (continuous_norm.tendsto 0).comp hdiff
      simpa only [Function.comp_def, norm_zero] using h
    simp only [hres] at hnorm0
    have h01 : (0 : ℝ) = 1 :=
      tendsto_nhds_unique hnorm0 tendsto_const_nhds
    norm_num at h01
  · intro k
    refine ⟨(k : ℝ) + 1, ?_⟩
    have hu : (k : ℝ) + 1 ∉ Set.Iic (k : ℝ) := by
      simp only [Set.mem_Iic, not_le]
      linarith
    simp [diagPVMSimpleFunction,
      Set.indicator_of_notMem, hu]

/-! ## The pin -/

/-- The simple-to-Borel spectral integral seat pin,
assembled: every bounded Borel `f` is a pointwise limit
of uniformly bounded simple functions whose PVM integrals
are norm-bounded by `C` and converge **strongly** to
`f(A)` with `‖f(A)‖ ≤ C`, the limit is unique, uniform
convergence would give norm convergence — and the kill:
bounded pointwise simple convergence does not in general
give operator-norm convergence (truncations of `1` at
`a n = n`, residual norm `1` throughout).
NO CLAIM, dials 1/4: diagonal seat only, no general
spectral theorem or general spectral integral claimed. -/
theorem diagSpectralIntegralBorel_seat_pin
    (a : ℕ → ℝ) {f : ℝ → ℂ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ u : ℝ, ‖f u‖ ≤ C) :
    (∃ (t : ℕ → Finset ℂ) (c : ℕ → ℂ → ℂ)
        (S : ℕ → ℂ → Set ℝ),
      (∀ k, ∀ i ∈ t k, MeasurableSet (S k i))
      ∧ (∀ k u,
          ‖diagPVMSimpleFunction (t k) (c k) (S k) u‖ ≤ C)
      ∧ (∀ u : ℝ,
          Tendsto
            (fun k =>
              diagPVMSimpleFunction (t k) (c k) (S k) u)
            atTop (𝓝 (f u)))
      ∧ (∀ k,
          ‖diagPVMSimpleIntegral a (t k) (c k) (S k)‖ ≤ C)
      ∧ ∀ x : DiagStoneH,
          Tendsto
            (fun k =>
              diagPVMSimpleIntegral a (t k) (c k) (S k) x)
            atTop
            (𝓝 (diagBorel a f hf hb x)))
    ∧ ‖diagBorel a f hf hb‖ ≤ C
    ∧ ¬ Tendsto
        (fun k : ℕ =>
          diagPVMSimpleIntegral (fun n : ℕ => (n : ℝ)) {()}
            (fun _ => 1) (fun _ => Set.Iic (k : ℝ)))
        atTop (𝓝 1) :=
  ⟨diagSpectralIntegral_exists_simple_tendsto a hf hC hb,
    diagBorel_opNorm_le_of_bound a hf hb hC,
    diagSpectralIntegral_norm_convergence_kill.2.2.1⟩

end ThetLogos
