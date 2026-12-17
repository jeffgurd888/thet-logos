import ThetLogos.GeneralSpectralIntegralSeatPin
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Unbounded spectral integral from abstract PVM axioms

NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

## Where this sits (checked first, not duplicated)

* `GeneralSpectralIntegralSeatPin.lean` builds, from the
  abstract projection-valued-measure axioms for `P : GenPVM H`
  alone, the **bounded** Borel integral `∫ f dP` for bounded
  Borel `f`, with its calculus, the exact scalar-measure norm
  identity `‖(∫ f dP) x‖² = ∫ u, ‖f u‖² ∂μₓ`, and the kill
  that bounded pointwise convergence is strong, not norm,
  convergence. Its named frontier includes, verbatim in
  substance: the unbounded-`f` integral as a `LinearPMap`
  from abstract `P`.
* `UnboundedBorelDomainSeatPin.lean` builds unbounded `f(A)`
  only at the diagonal seat `ℓ²(ℕ; ℂ)`, where the spectral
  theorem is explicit. It does not treat an abstract `P`.

This brick is exactly that frontier item: for an arbitrary
Borel `f : ℝ → ℂ` — **no boundedness hypothesis** — and an
abstract `P : GenPVM H`, the unbounded spectral integral
`∫ f dP` as a `LinearPMap`, constructed as the strong limit
of the bounded truncation integrals `∫ f_N dP`, where
`f_N = 1_{‖f‖ ≤ N} · f`. Proved here, from the PVM axioms
and the bounded integral alone:

* **the domain, exactly**: `x ∈ D(∫ f dP)` iff the
  truncation integrals converge, iff
  `Integrable (fun u => ‖f u‖^2) (P.scalarMeasure x)`, i.e.
  `∫ u, ‖f u‖² ∂μₓ < ∞`; the domain is dense, the operator
  is closed, `‖(∫ f dP) x‖² = ∫ u, ‖f u‖² ∂μₓ` on the
  domain, and the spectral truncations approximate in graph
  norm: `P(‖f‖ ≤ N) x → x` with
  `(∫ f dP) (P(‖f‖ ≤ N) x) = (∫ f_N dP) x → (∫ f dP) x`;
* **the adjoint conjugates the symbol**:
  `(∫ f dP)† = ∫ (conj ∘ f) dP` with maximal domain on both
  sides, so real-valued `f` gives a **self-adjoint**
  operator, and `f = fun u => (g u : ℂ)` for real Borel `g`
  likewise;
* **composition, both forms**: the pushforward
  `P_φ(S) = P(φ⁻¹' S)` is again a `GenPVM`, and for Borel
  `φ : ℝ → ℝ` and Borel `ψ : ℝ → ℂ`, both unbounded
  allowed, `∫ ψ dP_φ = ∫ (ψ ∘ φ) dP` as `LinearPMap`s —
  `ψ(φ(A)) = (ψ ∘ φ)(A)` at the abstract seat; and the
  product law: for `x ∈ D(∫ g dP)`,
  `(∫ g dP) x ∈ D(∫ f dP)` iff `x ∈ D(∫ (f * g) dP)`, with
  `(∫ f dP) ((∫ g dP) x) = (∫ (f * g) dP) x`. Sum and scalar
  multiples are extensions, with equality for nonzero
  scalars;
* commutation with every `P(S)` and with every bounded
  Borel integral, preserving the domain; the bounded
  calculus is recovered when `f` is bounded (domain `⊤`,
  agreement everywhere); the integral depends only on `f`,
  not on the measurability proof.

Kills at full volume: if `f` is **essentially unbounded
with respect to `P`** — for every `C` there is a Borel set
`S` with `P(S) ≠ 0` and `‖f‖ > C` on `S` — then `∫ f dP`
has **no bounded everywhere-defined extension** agreeing
on its domain, its domain is a proper dense subdomain, and
the zero scalar does not commute with the calculus:
`0 • ∫ f dP ≠ ∫ (0 * f) dP`, the left side keeping the
proper domain. Pointwise unboundedness of `f` alone does
**not** suffice for the kill: at the diagonal instance
`a n = 0` with `f = id`, `f` is unbounded on `ℝ` yet
`∫ f dP = 0` is bounded, because `P` sees only the seat.
At the diagonal instance `a n = n` with `f = id` the kill
is concrete: no bounded extension, proper domain. The
abstract integral at the diagonal instance is the earlier
diagonal unbounded calculus `diagBorelUnbounded a f`.

FENCE ON ITS FACE: this starts from a projection-valued
measure as **data**. It is **not** a spectral theorem: no
`P` is produced here from a general unbounded self-adjoint
operator, and Mathlib at this pin has no such theorem to
quote. FRONTIER, named not claimed: constructing `P`
(hence `∫ f(u) dP(u)`) from a general unbounded
self-adjoint `LinearPMap` — in particular the
field/momentum operators of the earlier seats — and the
passage to continuum spacetime fields remain frontier. No
continuum spacetime field, no OS bundle inhabited, no
represented-theory mass gap, NOT continuum
QFT/Yang--Mills/Clay. Euclidean covariance (E1) stands.
-/

open Filter Topology MeasureTheory
open scoped LinearPMap

namespace ThetLogos

variable {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]
variable (P : GenPVM H)

/-! ## Dominated-convergence helpers against `μₓ` -/

/-- Integrability of `‖g‖²` against `μₓ` for bounded Borel
`g` (the scalar measure is finite). -/
theorem gen_integrable_norm_sq_of_bounded {g : ℝ → ℂ}
    (hg : Measurable g) {C : ℝ} (hb : ∀ u : ℝ, ‖g u‖ ≤ C)
    (x : H) :
    Integrable (fun u => ‖g u‖ ^ 2) (P.scalarMeasure x) := by
  apply Integrable.of_bound
    ((hg.norm.pow_const 2).aestronglyMeasurable) (C ^ 2)
  apply ae_of_all
  intro u
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb u) 2

/-- Dominated convergence, difference form: if
`‖gₖ u - h u‖² ≤ B u` with `B` integrable against `μₓ`
and `gₖ → h` pointwise, then `∫ ‖gₖ - h‖² dμₓ → 0`. -/
theorem gen_tendsto_integral_norm_sq_sub_zero
    {g : ℕ → ℝ → ℂ} {h : ℝ → ℂ} {B : ℝ → ℝ} (x : H)
    (hg : ∀ k, Measurable (g k)) (hh : Measurable h)
    (hB : Integrable B (P.scalarMeasure x))
    (hbound : ∀ k u, ‖g k u - h u‖ ^ 2 ≤ B u)
    (hlim : ∀ u : ℝ,
      Tendsto (fun k => g k u) atTop (𝓝 (h u))) :
    Tendsto (fun k => ∫ u, ‖g k u - h u‖ ^ 2
        ∂(P.scalarMeasure x)) atTop (𝓝 0) := by
  have hDCT := tendsto_integral_of_dominated_convergence
    (μ := P.scalarMeasure x)
    (F := fun k u => ‖g k u - h u‖ ^ 2)
    (f := fun _ => (0 : ℝ)) B
    (fun k => (((hg k).sub hh).norm.pow_const 2)
      |>.aestronglyMeasurable)
    hB
    (fun k => ae_of_all _ fun u => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hbound k u)
    (ae_of_all _ fun u => by
      have hlim' := ((hlim u).sub
        (tendsto_const_nhds (x := h u))).norm.pow 2
      simpa using hlim')
  simpa using hDCT

/-- Dominated convergence, norm form: if `‖gₖ u‖² ≤ B u`
with `B` integrable against `μₓ` and `gₖ → h` pointwise,
then `∫ ‖gₖ‖² dμₓ → ∫ ‖h‖² dμₓ`. -/
theorem gen_tendsto_integral_norm_sq
    {g : ℕ → ℝ → ℂ} {h : ℝ → ℂ} {B : ℝ → ℝ} (x : H)
    (hg : ∀ k, Measurable (g k)) (_hh : Measurable h)
    (hB : Integrable B (P.scalarMeasure x))
    (hbound : ∀ k u, ‖g k u‖ ^ 2 ≤ B u)
    (hlim : ∀ u : ℝ,
      Tendsto (fun k => g k u) atTop (𝓝 (h u))) :
    Tendsto (fun k => ∫ u, ‖g k u‖ ^ 2
        ∂(P.scalarMeasure x)) atTop
      (𝓝 (∫ u, ‖h u‖ ^ 2 ∂(P.scalarMeasure x))) := by
  apply tendsto_integral_of_dominated_convergence
    (μ := P.scalarMeasure x)
    (F := fun k u => ‖g k u‖ ^ 2)
    (f := fun u => ‖h u‖ ^ 2) B
    (fun k => (((hg k).norm.pow_const 2)
      |>.aestronglyMeasurable))
    hB
    (fun k => ae_of_all _ fun u => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hbound k u)
    (ae_of_all _ fun u => (hlim u).norm.pow 2)

/-! ## Truncations of an arbitrary Borel symbol -/

/-- The truncation set `{u | ‖f u‖ ≤ N}`. -/
def genSpecTruncSet (f : ℝ → ℂ) (N : ℕ) : Set ℝ :=
  {u | ‖f u‖ ≤ (N : ℝ)}

/-- The truncation `f_N = 1_{‖f‖ ≤ N} · f` of a Borel
symbol: bounded by `N`, equal to `f` where `‖f‖ ≤ N`. -/
noncomputable def genSpecTrunc (f : ℝ → ℂ) (N : ℕ) : ℝ → ℂ :=
  (genSpecTruncSet f N).indicator f

theorem genSpecTruncSet_measurable {f : ℝ → ℂ}
    (hf : Measurable f) (N : ℕ) :
    MeasurableSet (genSpecTruncSet f N) :=
  hf.norm measurableSet_Iic

theorem genSpecTrunc_measurable {f : ℝ → ℂ}
    (hf : Measurable f) (N : ℕ) :
    Measurable (genSpecTrunc f N) :=
  hf.indicator (genSpecTruncSet_measurable hf N)

theorem genSpecTrunc_apply_of_le {f : ℝ → ℂ} {N : ℕ}
    {u : ℝ} (hu : ‖f u‖ ≤ (N : ℝ)) :
    genSpecTrunc f N u = f u :=
  Set.indicator_of_mem (s := genSpecTruncSet f N) hu f

theorem genSpecTrunc_apply_of_not_le {f : ℝ → ℂ} {N : ℕ}
    {u : ℝ} (hu : ¬ ‖f u‖ ≤ (N : ℝ)) :
    genSpecTrunc f N u = 0 :=
  Set.indicator_of_notMem (s := genSpecTruncSet f N) hu f

theorem genSpecTrunc_norm_le (f : ℝ → ℂ) (N : ℕ)
    (u : ℝ) : ‖genSpecTrunc f N u‖ ≤ (N : ℝ) := by
  by_cases hu : ‖f u‖ ≤ (N : ℝ)
  · rw [genSpecTrunc_apply_of_le hu]; exact hu
  · rw [genSpecTrunc_apply_of_not_le hu, norm_zero]
    exact Nat.cast_nonneg N

theorem genSpecTrunc_norm_le_norm (f : ℝ → ℂ) (N : ℕ)
    (u : ℝ) : ‖genSpecTrunc f N u‖ ≤ ‖f u‖ := by
  by_cases hu : ‖f u‖ ≤ (N : ℝ)
  · rw [genSpecTrunc_apply_of_le hu]
  · rw [genSpecTrunc_apply_of_not_le hu, norm_zero]
    exact norm_nonneg _

/-- Truncations converge pointwise to `f`. -/
theorem genSpecTrunc_tendsto (f : ℝ → ℂ) (u : ℝ) :
    Tendsto (fun N => genSpecTrunc f N u) atTop
      (𝓝 (f u)) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge ‖f u‖
  apply tendsto_atTop_of_eventually_const (i₀ := N₀)
  intro N hN
  apply genSpecTrunc_apply_of_le
  exact hN₀.trans (by exact_mod_cast hN)

/-- `‖f_N u‖²` is monotone in `N`. -/
theorem genSpecTrunc_norm_sq_mono (f : ℝ → ℂ) (u : ℝ) :
    Monotone fun N => ‖genSpecTrunc f N u‖ ^ 2 := by
  intro M N hMN
  show ‖genSpecTrunc f M u‖ ^ 2 ≤ ‖genSpecTrunc f N u‖ ^ 2
  by_cases hM : ‖f u‖ ≤ (M : ℝ)
  · have hN : ‖f u‖ ≤ (N : ℝ) :=
      hM.trans (by exact_mod_cast hMN)
    rw [genSpecTrunc_apply_of_le hM,
      genSpecTrunc_apply_of_le hN]
  · rw [genSpecTrunc_apply_of_not_le hM, norm_zero]
    exact pow_le_pow_left₀ le_rfl (norm_nonneg _) 2

/-- `‖f_N u - f u‖² ≤ ‖f u‖²`: the truncation error is
dominated by `‖f‖²` itself. -/
theorem genSpecTrunc_sub_norm_sq_le (f : ℝ → ℂ) (N : ℕ)
    (u : ℝ) :
    ‖genSpecTrunc f N u - f u‖ ^ 2 ≤ ‖f u‖ ^ 2 := by
  by_cases hu : ‖f u‖ ≤ (N : ℝ)
  · rw [genSpecTrunc_apply_of_le hu, sub_self, norm_zero]
    exact pow_le_pow_left₀ le_rfl (norm_nonneg _) 2
  · rw [genSpecTrunc_apply_of_not_le hu, zero_sub,
      norm_neg]

/-- Conjugation commutes with truncation. -/
theorem genSpecTrunc_conj (f : ℝ → ℂ) (N : ℕ) :
    genSpecTrunc (fun u => (starRingEnd ℂ) (f u)) N
      = fun u => (starRingEnd ℂ) (genSpecTrunc f N u) := by
  funext u
  by_cases hu : ‖f u‖ ≤ (N : ℝ)
  · have hu' : ‖(starRingEnd ℂ) (f u)‖ ≤ (N : ℝ) := by
      rwa [RCLike.norm_conj]
    rw [genSpecTrunc_apply_of_le
        (f := fun u => (starRingEnd ℂ) (f u)) hu',
      genSpecTrunc_apply_of_le hu]
  · have hu' : ¬ ‖(starRingEnd ℂ) (f u)‖ ≤ (N : ℝ) := by
      rwa [RCLike.norm_conj]
    rw [genSpecTrunc_apply_of_not_le
        (f := fun u => (starRingEnd ℂ) (f u)) hu',
      genSpecTrunc_apply_of_not_le hu]
    simp

/-- The bounded truncation integral `∫ f_N dP`. -/
noncomputable def genTruncIntegral {f : ℝ → ℂ}
    (hf : Measurable f) (N : ℕ) : H →L[ℂ] H :=
  genBorelIntegral P (genSpecTrunc_measurable hf N)
    (Nat.cast_nonneg N) (genSpecTrunc_norm_le f N)

theorem genTruncIntegral_norm_sq_apply {f : ℝ → ℂ}
    (hf : Measurable f) (N : ℕ) (x : H) :
    ‖genTruncIntegral P hf N x‖ ^ 2
      = ∫ u, ‖genSpecTrunc f N u‖ ^ 2
          ∂(P.scalarMeasure x) :=
  genBorelIntegral_norm_sq_eq_integral_scalar P _ _ _ x

theorem genTruncIntegral_sub_norm_sq {f : ℝ → ℂ}
    (hf : Measurable f) (M N : ℕ) (x : H) :
    ‖genTruncIntegral P hf M x
        - genTruncIntegral P hf N x‖ ^ 2
      = ∫ u, ‖genSpecTrunc f M u
          - genSpecTrunc f N u‖ ^ 2
          ∂(P.scalarMeasure x) :=
  genBorelIntegral_sub_norm_sq P _ _ _ _ _ _ x

/-! ## The unbounded integral and its domain -/

/-- The maximal domain of `∫ f dP`: those `x` for which
the truncation integrals converge. Characterised below as
`∫ u, ‖f u‖² ∂μₓ < ∞`. -/
def genUnboundedDom {f : ℝ → ℂ} (hf : Measurable f) :
    Submodule ℂ H where
  carrier := {x | ∃ y : H, Tendsto
    (fun N => genTruncIntegral P hf N x) atTop (𝓝 y)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨u + v, ?_⟩
    simpa [map_add] using hu.add hv
  smul_mem' := by
    rintro c x ⟨u, hu⟩
    refine ⟨c • u, ?_⟩
    simpa [map_smul] using hu.const_smul c

/-- **The unbounded spectral integral** `∫ f dP` of an
arbitrary Borel `f` against an abstract projection-valued
measure `P`, as a `LinearPMap` on its maximal domain:
the strong limit of the truncation integrals. -/
noncomputable def genUnboundedIntegral {f : ℝ → ℂ}
    (hf : Measurable f) : H →ₗ.[ℂ] H where
  domain := genUnboundedDom P hf
  toFun :=
    { toFun := fun x => Classical.choose x.2
      map_add' := fun x y => by
        apply tendsto_nhds_unique
          (Classical.choose_spec (x + y).2)
        have h := (Classical.choose_spec x.2).add
          (Classical.choose_spec y.2)
        refine h.congr (fun N => ?_)
        simp [map_add]
      map_smul' := fun c x => by
        apply tendsto_nhds_unique
          (Classical.choose_spec (c • x).2)
        have h := (Classical.choose_spec x.2).const_smul c
        refine h.congr (fun N => ?_)
        simp [map_smul] }

theorem genUnboundedIntegral_domain {f : ℝ → ℂ}
    (hf : Measurable f) :
    (genUnboundedIntegral P hf).domain
      = genUnboundedDom P hf := rfl

/-- The truncation integrals converge to `(∫ f dP) x` on
the domain, by construction. -/
theorem genUnboundedIntegral_tendsto_trunc {f : ℝ → ℂ}
    (hf : Measurable f)
    (x : (genUnboundedIntegral P hf).domain) :
    Tendsto (fun N => genTruncIntegral P hf N x.1) atTop
      (𝓝 (genUnboundedIntegral P hf x)) :=
  Classical.choose_spec x.2

theorem genUnboundedIntegral_mem_dom_iff {f : ℝ → ℂ}
    (hf : Measurable f) (x : H) :
    x ∈ (genUnboundedIntegral P hf).domain
      ↔ ∃ y : H, Tendsto
          (fun N => genTruncIntegral P hf N x) atTop
            (𝓝 y) := Iff.rfl

/-- A convergent truncation sequence identifies the value. -/
theorem genUnboundedIntegral_apply_eq_of_tendsto
    {f : ℝ → ℂ} (hf : Measurable f) {x y : H}
    (hx : x ∈ (genUnboundedIntegral P hf).domain)
    (h : Tendsto (fun N => genTruncIntegral P hf N x)
      atTop (𝓝 y)) :
    genUnboundedIntegral P hf ⟨x, hx⟩ = y :=
  tendsto_nhds_unique
    (genUnboundedIntegral_tendsto_trunc P hf ⟨x, hx⟩) h

/-- **Domain characterisation**: `x ∈ D(∫ f dP)` iff
`‖f‖²` is integrable against the scalar measure `μₓ`. -/
theorem genUnboundedIntegral_mem_dom_iff_integrable
    {f : ℝ → ℂ} (hf : Measurable f) (x : H) :
    x ∈ (genUnboundedIntegral P hf).domain
      ↔ Integrable (fun u => ‖f u‖ ^ 2)
          (P.scalarMeasure x) := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := hx
    -- The lintegrals of the truncations converge both to
    -- `ofReal ‖y‖²` and, by monotone convergence, to the
    -- lintegral of `‖f‖²`; hence the latter is finite.
    have hInt_trunc : ∀ N, Integrable
        (fun u => ‖genSpecTrunc f N u‖ ^ 2)
        (P.scalarMeasure x) := fun N =>
      gen_integrable_norm_sq_of_bounded P
        (genSpecTrunc_measurable hf N)
        (genSpecTrunc_norm_le f N) x
    have hlin_eq : ∀ N,
        (∫⁻ u, ENNReal.ofReal (‖genSpecTrunc f N u‖ ^ 2)
            ∂(P.scalarMeasure x))
          = ENNReal.ofReal (‖genTruncIntegral P hf N x‖ ^ 2) := by
      intro N
      rw [← ofReal_integral_eq_lintegral_ofReal
        (hInt_trunc N)
        (ae_of_all _ fun u => by positivity),
        genTruncIntegral_norm_sq_apply]
    have hlin_tendsto : Tendsto
        (fun N => ∫⁻ u,
          ENNReal.ofReal (‖genSpecTrunc f N u‖ ^ 2)
            ∂(P.scalarMeasure x)) atTop
        (𝓝 (ENNReal.ofReal (‖y‖ ^ 2))) := by
      simp only [hlin_eq]
      exact (ENNReal.continuous_ofReal.tendsto _).comp
        (hy.norm.pow 2)
    have hmono_tendsto : Tendsto
        (fun N => ∫⁻ u,
          ENNReal.ofReal (‖genSpecTrunc f N u‖ ^ 2)
            ∂(P.scalarMeasure x)) atTop
        (𝓝 (∫⁻ u, ENNReal.ofReal (‖f u‖ ^ 2)
            ∂(P.scalarMeasure x))) := by
      apply lintegral_tendsto_of_tendsto_of_monotone
      · intro N
        exact (ENNReal.measurable_ofReal.comp
          ((genSpecTrunc_measurable hf N).norm.pow_const
            2)).aemeasurable
      · apply ae_of_all
        intro u M N hMN
        exact ENNReal.ofReal_le_ofReal
          (genSpecTrunc_norm_sq_mono f u hMN)
      · apply ae_of_all
        intro u
        exact (ENNReal.continuous_ofReal.tendsto _).comp
          ((genSpecTrunc_tendsto f u).norm.pow 2)
    have hfin : (∫⁻ u, ENNReal.ofReal (‖f u‖ ^ 2)
        ∂(P.scalarMeasure x)) ≠ ⊤ := by
      rw [tendsto_nhds_unique hmono_tendsto
        hlin_tendsto]
      exact ENNReal.ofReal_ne_top
    exact (lintegral_ofReal_ne_top_iff_integrable
      (((hf.norm.pow_const 2)).aestronglyMeasurable)
      (ae_of_all _ fun u => by positivity)).mp hfin
  · intro hInt
    -- The truncation integrals are Cauchy: the difference
    -- identity plus dominated convergence against `μₓ`.
    have hDCT := gen_tendsto_integral_norm_sq_sub_zero P x
      (fun N => genSpecTrunc_measurable hf N) hf hInt
      (fun N u => genSpecTrunc_sub_norm_sq_le f N u)
      (fun u => genSpecTrunc_tendsto f u)
    have hCauchy : CauchySeq
        (fun N => genTruncIntegral P hf N x) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hDCT)
        (ε ^ 2 / 4) (by positivity)
      have hInt' : ∀ N, N₀ ≤ N →
          (∫ u, ‖genSpecTrunc f N u - f u‖ ^ 2
            ∂(P.scalarMeasure x)) < ε ^ 2 / 4 := by
        intro N hN
        have hdist := hN₀ N hN
        rwa [Real.dist_eq, sub_zero,
          abs_of_nonneg (integral_nonneg_of_ae
            (ae_of_all _ fun u => by positivity))]
          at hdist
      refine ⟨N₀, fun M hM N hN => ?_⟩
      have hdiff_sq :
          ‖genTruncIntegral P hf M x
            - genTruncIntegral P hf N x‖ ^ 2 < ε ^ 2 := by
        rw [genTruncIntegral_sub_norm_sq]
        calc (∫ u, ‖genSpecTrunc f M u
                - genSpecTrunc f N u‖ ^ 2
                ∂(P.scalarMeasure x))
            ≤ ∫ u, (2 * ‖genSpecTrunc f M u - f u‖ ^ 2
                + 2 * ‖genSpecTrunc f N u - f u‖ ^ 2)
                ∂(P.scalarMeasure x) := by
              apply integral_mono_ae
              · exact gen_integrable_norm_sq_of_bounded P
                  ((genSpecTrunc_measurable hf M).sub
                    (genSpecTrunc_measurable hf N))
                  (fun u => (norm_sub_le _ _).trans
                    (add_le_add (genSpecTrunc_norm_le f M u)
                      (genSpecTrunc_norm_le f N u))) x
              · have hmono : ∀ K, Integrable
                    (fun u => ‖genSpecTrunc f K u
                      - f u‖ ^ 2) (P.scalarMeasure x) :=
                  fun K => hInt.mono'
                    (((genSpecTrunc_measurable hf K).sub
                      hf).norm.pow_const 2
                      |>.aestronglyMeasurable)
                    (ae_of_all _ fun u => by
                      rw [Real.norm_of_nonneg
                        (by positivity)]
                      exact genSpecTrunc_sub_norm_sq_le
                        f K u)
                exact ((hmono M).const_mul 2).add
                  ((hmono N).const_mul 2)
              · apply ae_of_all
                intro u
                have htri :
                    ‖genSpecTrunc f M u
                      - genSpecTrunc f N u‖
                    ≤ ‖genSpecTrunc f M u - f u‖
                      + ‖genSpecTrunc f N u - f u‖ := by
                  have heq : genSpecTrunc f M u
                        - genSpecTrunc f N u
                      = (genSpecTrunc f M u - f u)
                        - (genSpecTrunc f N u - f u) := by
                    abel
                  rw [heq]
                  exact norm_sub_le _ _
                have hsq := mul_self_le_mul_self
                  (norm_nonneg _) htri
                nlinarith [hsq, sq_nonneg
                  (‖genSpecTrunc f M u - f u‖
                    - ‖genSpecTrunc f N u - f u‖)]
          _ = 2 * (∫ u, ‖genSpecTrunc f M u - f u‖ ^ 2
                ∂(P.scalarMeasure x))
              + 2 * (∫ u, ‖genSpecTrunc f N u - f u‖ ^ 2
                ∂(P.scalarMeasure x)) := by
              have hmono : ∀ K, Integrable
                  (fun u => ‖genSpecTrunc f K u
                    - f u‖ ^ 2) (P.scalarMeasure x) :=
                fun K => hInt.mono'
                  (((genSpecTrunc_measurable hf K).sub
                    hf).norm.pow_const 2
                    |>.aestronglyMeasurable)
                  (ae_of_all _ fun u => by
                    rw [Real.norm_of_nonneg
                      (by positivity)]
                    exact genSpecTrunc_sub_norm_sq_le
                      f K u)
              rw [integral_add ((hmono M).const_mul 2)
                ((hmono N).const_mul 2),
                integral_const_mul, integral_const_mul]
          _ < ε ^ 2 := by
              have hM' := hInt' M hM
              have hN' := hInt' N hN
              linarith
      rw [dist_eq_norm]
      have habs := abs_lt_of_sq_lt_sq hdiff_sq hε.le
      rwa [abs_of_nonneg (norm_nonneg _)] at habs
    obtain ⟨y, hy⟩ :=
      cauchySeq_tendsto_of_complete hCauchy
    exact ⟨y, hy⟩

/-- **Exact norm identity** on the domain:
`‖(∫ f dP) x‖² = ∫ u, ‖f u‖² ∂μₓ`. -/
theorem genUnboundedIntegral_norm_sq_apply {f : ℝ → ℂ}
    (hf : Measurable f)
    (x : (genUnboundedIntegral P hf).domain) :
    ‖genUnboundedIntegral P hf x‖ ^ 2
      = ∫ u, ‖f u‖ ^ 2 ∂(P.scalarMeasure x.1) := by
  have hInt : Integrable (fun u => ‖f u‖ ^ 2)
      (P.scalarMeasure x.1) :=
    (genUnboundedIntegral_mem_dom_iff_integrable P hf
      x.1).mp x.2
  have hleft : Tendsto
      (fun N => ‖genTruncIntegral P hf N x.1‖ ^ 2) atTop
      (𝓝 (‖genUnboundedIntegral P hf x‖ ^ 2)) :=
    (genUnboundedIntegral_tendsto_trunc P hf x).norm.pow 2
  have hright : Tendsto
      (fun N => ‖genTruncIntegral P hf N x.1‖ ^ 2) atTop
      (𝓝 (∫ u, ‖f u‖ ^ 2 ∂(P.scalarMeasure x.1))) := by
    refine (gen_tendsto_integral_norm_sq P x.1
      (fun N => genSpecTrunc_measurable hf N) hf hInt
      (fun N u => pow_le_pow_left₀ (norm_nonneg _)
        (genSpecTrunc_norm_le_norm f N u) 2)
      (fun u => genSpecTrunc_tendsto f u)).congr
      (fun N => ?_)
    rw [genTruncIntegral_norm_sq_apply]
  exact tendsto_nhds_unique hleft hright

/-! ## Spectral truncations: density and graph approximation -/

/-- Truncating then projecting: `(∫ f_M dP) (P(‖f‖ ≤ N) x)
= (∫ f_{min M N} dP) x`. -/
theorem genTruncIntegral_proj_truncSet {f : ℝ → ℂ}
    (hf : Measurable f) (M N : ℕ) (x : H) :
    genTruncIntegral P hf M
        (P.proj (genSpecTruncSet f N) x)
      = genTruncIntegral P hf (min M N) x := by
  have hS : MeasurableSet (genSpecTruncSet f N) :=
    genSpecTruncSet_measurable hf N
  have hind_bound : ∀ u : ℝ,
      ‖(genSpecTruncSet f N).indicator (fun _ => (1 : ℂ)) u‖
        ≤ 1 := by
    intro u
    by_cases hu : u ∈ genSpecTruncSet f N <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hu]
  have hmul := genBorelIntegral_mul P
    (genSpecTrunc_measurable hf M)
    (measurable_const.indicator hS)
    (Nat.cast_nonneg M) zero_le_one
    (genSpecTrunc_norm_le f M) hind_bound
  have hind : genBorelIntegral P
        (f := (genSpecTruncSet f N).indicator
          (fun _ => (1 : ℂ)))
        (measurable_const.indicator hS) zero_le_one
        hind_bound
      = P.proj (genSpecTruncSet f N) :=
    genBorelIntegral_indicator P hS
  have heq : genTruncIntegral P hf (min M N)
      = genTruncIntegral P hf M
        * P.proj (genSpecTruncSet f N) := by
    rw [← hind]
    unfold genTruncIntegral
    rw [← hmul]
    refine genBorelIntegral_congr P ?_
      (genSpecTrunc_measurable hf (min M N))
      (Nat.cast_nonneg (min M N))
      (genSpecTrunc_norm_le f (min M N))
      ((genSpecTrunc_measurable hf M).mul
        (measurable_const.indicator hS))
      (mul_nonneg (Nat.cast_nonneg M) zero_le_one)
      (fun u => by
        simp only [Pi.mul_apply, norm_mul]
        exact mul_le_mul (genSpecTrunc_norm_le f M u)
          (hind_bound u) (norm_nonneg _)
          (Nat.cast_nonneg M))
    funext u
    by_cases hmin : ‖f u‖ ≤ ((min M N : ℕ) : ℝ)
    · have hM : ‖f u‖ ≤ (M : ℝ) :=
        hmin.trans (by exact_mod_cast min_le_left M N)
      have hN : ‖f u‖ ≤ (N : ℝ) :=
        hmin.trans (by exact_mod_cast min_le_right M N)
      rw [genSpecTrunc_apply_of_le hmin]
      simp only [Pi.mul_apply, genSpecTrunc_apply_of_le hM,
        Set.indicator_of_mem (s := genSpecTruncSet f N) hN,
        mul_one]
    · rw [genSpecTrunc_apply_of_not_le hmin]
      by_cases hM : ‖f u‖ ≤ (M : ℝ)
      · have hN : ¬ ‖f u‖ ≤ (N : ℝ) := by
          intro hN
          apply hmin
          have hmin' : ‖f u‖ ≤ (min (M : ℝ) (N : ℝ)) :=
            le_min hM hN
          rw [Nat.cast_min]
          exact hmin'
        simp only [Pi.mul_apply,
          Set.indicator_of_notMem
            (s := genSpecTruncSet f N) hN, mul_zero]
      · simp only [Pi.mul_apply,
          genSpecTrunc_apply_of_not_le hM, zero_mul]
  have h := congrFun (congrArg DFunLike.coe heq) x
  simpa [mul_apply_eq_comp] using h.symm

/-- The truncation integrals at `P(‖f‖ ≤ N) x` are
eventually constant, with value `(∫ f_N dP) x`. -/
theorem genTruncIntegral_proj_truncSet_tendsto
    {f : ℝ → ℂ} (hf : Measurable f) (N : ℕ) (x : H) :
    Tendsto (fun M => genTruncIntegral P hf M
        (P.proj (genSpecTruncSet f N) x)) atTop
      (𝓝 (genTruncIntegral P hf N x)) := by
  apply tendsto_atTop_of_eventually_const (i₀ := N)
  intro M hM
  rw [genTruncIntegral_proj_truncSet, min_eq_right hM]

/-- Spectral truncation vectors are in the domain. -/
theorem genUnboundedIntegral_proj_truncSet_mem
    {f : ℝ → ℂ} (hf : Measurable f) (N : ℕ) (x : H) :
    P.proj (genSpecTruncSet f N) x
      ∈ (genUnboundedIntegral P hf).domain :=
  ⟨genTruncIntegral P hf N x,
    genTruncIntegral_proj_truncSet_tendsto P hf N x⟩

/-- `(∫ f dP) (P(‖f‖ ≤ N) x) = (∫ f_N dP) x`. -/
theorem genUnboundedIntegral_proj_truncSet_apply
    {f : ℝ → ℂ} (hf : Measurable f) (N : ℕ) (x : H)
    (hx : P.proj (genSpecTruncSet f N) x
      ∈ (genUnboundedIntegral P hf).domain) :
    genUnboundedIntegral P hf
        ⟨P.proj (genSpecTruncSet f N) x, hx⟩
      = genTruncIntegral P hf N x :=
  genUnboundedIntegral_apply_eq_of_tendsto P hf hx
    (genTruncIntegral_proj_truncSet_tendsto P hf N x)

/-- `P(‖f‖ ≤ N) x → x` for every `x`. -/
theorem genPVM_proj_truncSet_tendsto {f : ℝ → ℂ}
    (hf : Measurable f) (x : H) :
    Tendsto (fun N => P.proj (genSpecTruncSet f N) x)
      atTop (𝓝 x) := by
  have hDCT := gen_tendsto_integral_norm_sq_sub_zero P x
    (g := fun N => (genSpecTruncSet f N)ᶜ.indicator
      (fun _ => (1 : ℂ)))
    (h := fun _ => (0 : ℂ)) (B := fun _ => (1 : ℝ))
    (fun N => measurable_const.indicator
      (genSpecTruncSet_measurable hf N).compl)
    measurable_const (integrable_const 1)
    (fun N u => by
      by_cases hu : u ∈ (genSpecTruncSet f N)ᶜ <;>
        simp [Set.indicator_of_mem,
          Set.indicator_of_notMem, hu])
    (fun u => by
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge ‖f u‖
      apply tendsto_atTop_of_eventually_const (i₀ := N₀)
      intro N hN
      have hu : u ∈ genSpecTruncSet f N :=
        hN₀.trans (by exact_mod_cast hN)
      simp [Set.indicator_of_notMem, hu])
  have hnorm_sq : Tendsto
      (fun N => ‖x - P.proj (genSpecTruncSet f N) x‖ ^ 2)
      atTop (𝓝 0) := by
    refine hDCT.congr (fun N => ?_)
    have hcompl : P.proj (genSpecTruncSet f N)ᶜ x
        = x - P.proj (genSpecTruncSet f N) x := by
      rw [P.proj_compl (genSpecTruncSet_measurable hf N)]
      simp [sub_apply]
    rw [← hcompl, ← genBorelIntegral_indicator P
      (genSpecTruncSet_measurable hf N).compl,
      genBorelIntegral_norm_sq_eq_integral_scalar]
    apply integral_congr_ae
    apply ae_of_all
    intro u
    simp
  have hnorm : Tendsto
      (fun N => ‖x - P.proj (genSpecTruncSet f N) x‖)
      atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp
      hnorm_sq
    simpa only [Function.comp_def, Real.sqrt_zero,
      Real.sqrt_sq_eq_abs, abs_norm] using h
  rw [tendsto_iff_dist_tendsto_zero]
  refine hnorm.congr (fun N => ?_)
  rw [dist_eq_norm, norm_sub_rev]

/-- **The domain is dense.** -/
theorem genUnboundedIntegral_dense_dom {f : ℝ → ℂ}
    (hf : Measurable f) :
    Dense ((genUnboundedIntegral P hf).domain : Set H) := by
  intro x
  apply mem_closure_of_tendsto
    (genPVM_proj_truncSet_tendsto P hf x)
  apply Eventually.of_forall
  intro N
  exact genUnboundedIntegral_proj_truncSet_mem P hf N x

/-- **Graph approximation by spectral truncations**: for
`x` in the domain, `P(‖f‖ ≤ N) x → x` and
`(∫ f dP) (P(‖f‖ ≤ N) x) → (∫ f dP) x`. -/
theorem genUnboundedIntegral_graph_approx {f : ℝ → ℂ}
    (hf : Measurable f)
    (x : (genUnboundedIntegral P hf).domain) :
    Tendsto (fun N => P.proj (genSpecTruncSet f N) x.1)
        atTop (𝓝 x.1)
      ∧ Tendsto (fun N => genUnboundedIntegral P hf
          ⟨P.proj (genSpecTruncSet f N) x.1,
            genUnboundedIntegral_proj_truncSet_mem P hf N
              x.1⟩) atTop
          (𝓝 (genUnboundedIntegral P hf x)) := by
  refine ⟨genPVM_proj_truncSet_tendsto P hf x.1, ?_⟩
  refine (genUnboundedIntegral_tendsto_trunc P hf
    x).congr (fun N => ?_)
  rw [genUnboundedIntegral_proj_truncSet_apply]

/-! ## Congruence and the bounded calculus recovered -/

/-- The integral depends only on `f`, not on the
measurability proof. -/
theorem genUnboundedIntegral_congr {f g : ℝ → ℂ}
    (h : f = g) (hf : Measurable f) (hg : Measurable g) :
    genUnboundedIntegral P hf = genUnboundedIntegral P hg := by
  subst h
  rfl

/-- Bounded `f` is everywhere defined. -/
theorem genUnboundedIntegral_domain_eq_top_of_bounded
    {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C) :
    (genUnboundedIntegral P hf).domain = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro x
  rw [genUnboundedIntegral_mem_dom_iff_integrable]
  exact gen_integrable_norm_sq_of_bounded P hf hb x

/-- Bounded `f`: the unbounded integral agrees everywhere
with the bounded Borel integral of the previous brick. -/
theorem genUnboundedIntegral_apply_eq_of_bounded
    {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C) (x : H)
    (hx : x ∈ (genUnboundedIntegral P hf).domain) :
    genUnboundedIntegral P hf ⟨x, hx⟩
      = genBorelIntegral P hf hC hb x := by
  apply genUnboundedIntegral_apply_eq_of_tendsto P hf hx
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge C
  apply tendsto_atTop_of_eventually_const (i₀ := N₀)
  intro N hN
  have hCN : C ≤ (N : ℝ) :=
    hN₀.trans (by exact_mod_cast hN)
  have htrunc : genSpecTrunc f N = f := by
    funext u
    exact genSpecTrunc_apply_of_le ((hb u).trans hCN)
  have heq : genTruncIntegral P hf N
      = genBorelIntegral P hf hC hb :=
    genBorelIntegral_congr P htrunc _ _ _ _ _ _
  rw [heq]

/-! ## Commutation with projections and bounded integrals -/

/-- `P(S)` preserves the domain. -/
theorem genUnboundedIntegral_proj_mem_dom {f : ℝ → ℂ}
    (hf : Measurable f) {S : Set ℝ} (hS : MeasurableSet S)
    {x : H} (hx : x ∈ (genUnboundedIntegral P hf).domain) :
    P.proj S x ∈ (genUnboundedIntegral P hf).domain := by
  refine ⟨P.proj S (genUnboundedIntegral P hf ⟨x, hx⟩), ?_⟩
  have hlim := ((P.proj S).continuous.tendsto _).comp
    (genUnboundedIntegral_tendsto_trunc P hf ⟨x, hx⟩)
  refine hlim.congr (fun N => ?_)
  have hcomm := genBorelIntegral_commute_proj P
    (genSpecTrunc_measurable hf N) (Nat.cast_nonneg N)
    (genSpecTrunc_norm_le f N) hS
  have h := congrFun (congrArg DFunLike.coe hcomm) x
  simpa [mul_apply_eq_comp, genTruncIntegral] using h

/-- `(∫ f dP) (P(S) x) = P(S) ((∫ f dP) x)` on the domain. -/
theorem genUnboundedIntegral_proj_apply {f : ℝ → ℂ}
    (hf : Measurable f) {S : Set ℝ} (hS : MeasurableSet S)
    {x : H} (hx : x ∈ (genUnboundedIntegral P hf).domain)
    (hx' : P.proj S x
      ∈ (genUnboundedIntegral P hf).domain) :
    genUnboundedIntegral P hf ⟨P.proj S x, hx'⟩
      = P.proj S (genUnboundedIntegral P hf ⟨x, hx⟩) := by
  apply genUnboundedIntegral_apply_eq_of_tendsto P hf hx'
  have hlim := ((P.proj S).continuous.tendsto _).comp
    (genUnboundedIntegral_tendsto_trunc P hf ⟨x, hx⟩)
  refine hlim.congr (fun N => ?_)
  have hcomm := genBorelIntegral_commute_proj P
    (genSpecTrunc_measurable hf N) (Nat.cast_nonneg N)
    (genSpecTrunc_norm_le f N) hS
  have h := congrFun (congrArg DFunLike.coe hcomm) x
  simpa [mul_apply_eq_comp, genTruncIntegral] using h

/-- A bounded Borel integral preserves the domain. -/
theorem genUnboundedIntegral_bounded_mem_dom {f b : ℝ → ℂ}
    (hf : Measurable f) (hb : Measurable b) {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ u : ℝ, ‖b u‖ ≤ C)
    {x : H} (hx : x ∈ (genUnboundedIntegral P hf).domain) :
    genBorelIntegral P hb hC hbound x
      ∈ (genUnboundedIntegral P hf).domain := by
  refine ⟨genBorelIntegral P hb hC hbound
    (genUnboundedIntegral P hf ⟨x, hx⟩), ?_⟩
  have hlim := ((genBorelIntegral P hb hC
    hbound).continuous.tendsto _).comp
    (genUnboundedIntegral_tendsto_trunc P hf ⟨x, hx⟩)
  refine hlim.congr (fun N => ?_)
  have hmul1 := genBorelIntegral_mul P
    (genSpecTrunc_measurable hf N) hb
    (Nat.cast_nonneg N) hC (genSpecTrunc_norm_le f N)
    hbound
  have hmul2 := genBorelIntegral_mul P hb
    (genSpecTrunc_measurable hf N) hC
    (Nat.cast_nonneg N) hbound (genSpecTrunc_norm_le f N)
  have hcongr : genBorelIntegral P
        ((genSpecTrunc_measurable hf N).mul hb)
        (mul_nonneg (Nat.cast_nonneg N) hC)
        (fun u => by
          simp only [Pi.mul_apply, norm_mul]
          exact mul_le_mul (genSpecTrunc_norm_le f N u)
            (hbound u) (norm_nonneg _)
            (Nat.cast_nonneg N))
      = genBorelIntegral P
          (hb.mul (genSpecTrunc_measurable hf N))
          (mul_nonneg hC (Nat.cast_nonneg N))
          (fun u => by
            simp only [Pi.mul_apply, norm_mul]
            exact mul_le_mul (hbound u)
              (genSpecTrunc_norm_le f N u) (norm_nonneg _)
              hC) :=
    genBorelIntegral_congr P
      (funext fun u => mul_comm _ _) _ _ _ _ _ _
  have heq : genTruncIntegral P hf N
        * genBorelIntegral P hb hC hbound
      = genBorelIntegral P hb hC hbound
        * genTruncIntegral P hf N := by
    unfold genTruncIntegral
    rw [← hmul1, ← hmul2]
    exact hcongr
  have h := congrFun (congrArg DFunLike.coe heq) x
  simpa [mul_apply_eq_comp] using h.symm

/-- `(∫ f dP) ((∫ b dP) x) = (∫ b dP) ((∫ f dP) x)` for
bounded Borel `b` and `x` in the domain. -/
theorem genUnboundedIntegral_bounded_apply {f b : ℝ → ℂ}
    (hf : Measurable f) (hb : Measurable b) {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ u : ℝ, ‖b u‖ ≤ C)
    {x : H} (hx : x ∈ (genUnboundedIntegral P hf).domain)
    (hx' : genBorelIntegral P hb hC hbound x
      ∈ (genUnboundedIntegral P hf).domain) :
    genUnboundedIntegral P hf
        ⟨genBorelIntegral P hb hC hbound x, hx'⟩
      = genBorelIntegral P hb hC hbound
          (genUnboundedIntegral P hf ⟨x, hx⟩) := by
  apply genUnboundedIntegral_apply_eq_of_tendsto P hf hx'
  have hlim := ((genBorelIntegral P hb hC
    hbound).continuous.tendsto _).comp
    (genUnboundedIntegral_tendsto_trunc P hf ⟨x, hx⟩)
  refine hlim.congr (fun N => ?_)
  have hmul1 := genBorelIntegral_mul P
    (genSpecTrunc_measurable hf N) hb
    (Nat.cast_nonneg N) hC (genSpecTrunc_norm_le f N)
    hbound
  have hmul2 := genBorelIntegral_mul P hb
    (genSpecTrunc_measurable hf N) hC
    (Nat.cast_nonneg N) hbound (genSpecTrunc_norm_le f N)
  have hcongr : genBorelIntegral P
        ((genSpecTrunc_measurable hf N).mul hb)
        (mul_nonneg (Nat.cast_nonneg N) hC)
        (fun u => by
          simp only [Pi.mul_apply, norm_mul]
          exact mul_le_mul (genSpecTrunc_norm_le f N u)
            (hbound u) (norm_nonneg _)
            (Nat.cast_nonneg N))
      = genBorelIntegral P
          (hb.mul (genSpecTrunc_measurable hf N))
          (mul_nonneg hC (Nat.cast_nonneg N))
          (fun u => by
            simp only [Pi.mul_apply, norm_mul]
            exact mul_le_mul (hbound u)
              (genSpecTrunc_norm_le f N u) (norm_nonneg _)
              hC) :=
    genBorelIntegral_congr P
      (funext fun u => mul_comm _ _) _ _ _ _ _ _
  have heq : genTruncIntegral P hf N
        * genBorelIntegral P hb hC hbound
      = genBorelIntegral P hb hC hbound
        * genTruncIntegral P hf N := by
    unfold genTruncIntegral
    rw [← hmul1, ← hmul2]
    exact hcongr
  have h := congrFun (congrArg DFunLike.coe heq) x
  simpa [mul_apply_eq_comp] using h.symm

/-! ## Difference identities -/

/-- **Difference identity, bounded against unbounded**:
`‖(∫ b dP) x - (∫ f dP) x‖² = ∫ u, ‖b u - f u‖² ∂μₓ`
for bounded Borel `b` and `x` in the domain. -/
theorem genBounded_sub_unbounded_norm_sq {f b : ℝ → ℂ}
    (hf : Measurable f) (hb : Measurable b) {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ u : ℝ, ‖b u‖ ≤ C)
    (x : (genUnboundedIntegral P hf).domain) :
    ‖genBorelIntegral P hb hC hbound x.1
        - genUnboundedIntegral P hf x‖ ^ 2
      = ∫ u, ‖b u - f u‖ ^ 2 ∂(P.scalarMeasure x.1) := by
  have hInt : Integrable (fun u => ‖f u‖ ^ 2)
      (P.scalarMeasure x.1) :=
    (genUnboundedIntegral_mem_dom_iff_integrable P hf
      x.1).mp x.2
  have hleft : Tendsto
      (fun N => ‖genBorelIntegral P hb hC hbound x.1
        - genTruncIntegral P hf N x.1‖ ^ 2) atTop
      (𝓝 (‖genBorelIntegral P hb hC hbound x.1
        - genUnboundedIntegral P hf x‖ ^ 2)) :=
    ((tendsto_const_nhds.sub
      (genUnboundedIntegral_tendsto_trunc P hf
        x)).norm.pow 2)
  have hright : Tendsto
      (fun N => ‖genBorelIntegral P hb hC hbound x.1
        - genTruncIntegral P hf N x.1‖ ^ 2) atTop
      (𝓝 (∫ u, ‖b u - f u‖ ^ 2
        ∂(P.scalarMeasure x.1))) := by
    refine (gen_tendsto_integral_norm_sq P x.1
      (g := fun N u => b u - genSpecTrunc f N u)
      (h := fun u => b u - f u)
      (B := (fun _ => 2 * C ^ 2) + fun u => 2 * ‖f u‖ ^ 2)
      (fun N => hb.sub (genSpecTrunc_measurable hf N))
      (hb.sub hf)
      ((integrable_const (2 * C ^ 2)).add
        (hInt.const_mul 2))
      (fun N u => by
        show ‖b u - genSpecTrunc f N u‖ ^ 2
          ≤ 2 * C ^ 2 + 2 * ‖f u‖ ^ 2
        have htri : ‖b u - genSpecTrunc f N u‖
            ≤ C + ‖f u‖ :=
          (norm_sub_le _ _).trans (add_le_add (hbound u)
            (genSpecTrunc_norm_le_norm f N u))
        have hsq := pow_le_pow_left₀ (norm_nonneg _)
          htri 2
        have hC' : 0 ≤ C :=
          (norm_nonneg _).trans (hbound u)
        nlinarith [hsq, sq_nonneg (C - ‖f u‖),
          norm_nonneg (f u)])
      (fun u => tendsto_const_nhds.sub
        (genSpecTrunc_tendsto f u))).congr (fun N => ?_)
    unfold genTruncIntegral
    rw [genBorelIntegral_sub_norm_sq P hb
      (genSpecTrunc_measurable hf N) hC
      (Nat.cast_nonneg N) hbound
      (genSpecTrunc_norm_le f N) x.1]
  exact tendsto_nhds_unique hleft hright

/-- **Difference identity, unbounded against unbounded**:
`‖(∫ f dP) x - (∫ g dP) x‖² = ∫ u, ‖f u - g u‖² ∂μₓ`
for `x` in both domains. -/
theorem genUnbounded_sub_unbounded_norm_sq {f g : ℝ → ℂ}
    (hf : Measurable f) (hg : Measurable g) {x : H}
    (hxf : x ∈ (genUnboundedIntegral P hf).domain)
    (hxg : x ∈ (genUnboundedIntegral P hg).domain) :
    ‖genUnboundedIntegral P hf ⟨x, hxf⟩
        - genUnboundedIntegral P hg ⟨x, hxg⟩‖ ^ 2
      = ∫ u, ‖f u - g u‖ ^ 2 ∂(P.scalarMeasure x) := by
  have hIntf : Integrable (fun u => ‖f u‖ ^ 2)
      (P.scalarMeasure x) :=
    (genUnboundedIntegral_mem_dom_iff_integrable P hf
      x).mp hxf
  have hIntg : Integrable (fun u => ‖g u‖ ^ 2)
      (P.scalarMeasure x) :=
    (genUnboundedIntegral_mem_dom_iff_integrable P hg
      x).mp hxg
  have hleft : Tendsto
      (fun N => ‖genTruncIntegral P hf N x
        - genTruncIntegral P hg N x‖ ^ 2) atTop
      (𝓝 (‖genUnboundedIntegral P hf ⟨x, hxf⟩
        - genUnboundedIntegral P hg ⟨x, hxg⟩‖ ^ 2)) :=
    (((genUnboundedIntegral_tendsto_trunc P hf
      ⟨x, hxf⟩).sub
      (genUnboundedIntegral_tendsto_trunc P hg
        ⟨x, hxg⟩)).norm.pow 2)
  have hright : Tendsto
      (fun N => ‖genTruncIntegral P hf N x
        - genTruncIntegral P hg N x‖ ^ 2) atTop
      (𝓝 (∫ u, ‖f u - g u‖ ^ 2
        ∂(P.scalarMeasure x))) := by
    refine (gen_tendsto_integral_norm_sq P x
      (g := fun N u => genSpecTrunc f N u
        - genSpecTrunc g N u)
      (h := fun u => f u - g u)
      (B := (fun u => 2 * ‖f u‖ ^ 2) + fun u => 2 * ‖g u‖ ^ 2)
      (fun N => (genSpecTrunc_measurable hf N).sub
        (genSpecTrunc_measurable hg N))
      (hf.sub hg)
      ((hIntf.const_mul 2).add (hIntg.const_mul 2))
      (fun N u => by
        show ‖genSpecTrunc f N u - genSpecTrunc g N u‖ ^ 2
          ≤ 2 * ‖f u‖ ^ 2 + 2 * ‖g u‖ ^ 2
        have htri : ‖genSpecTrunc f N u
              - genSpecTrunc g N u‖
            ≤ ‖f u‖ + ‖g u‖ :=
          (norm_sub_le _ _).trans (add_le_add
            (genSpecTrunc_norm_le_norm f N u)
            (genSpecTrunc_norm_le_norm g N u))
        have hsq := pow_le_pow_left₀ (norm_nonneg _)
          htri 2
        nlinarith [hsq, sq_nonneg (‖f u‖ - ‖g u‖),
          norm_nonneg (f u), norm_nonneg (g u)])
      (fun u => (genSpecTrunc_tendsto f u).sub
        (genSpecTrunc_tendsto g u))).congr (fun N => ?_)
    unfold genTruncIntegral
    rw [genBorelIntegral_sub_norm_sq P
      (genSpecTrunc_measurable hf N)
      (genSpecTrunc_measurable hg N)
      (Nat.cast_nonneg N) (Nat.cast_nonneg N)
      (genSpecTrunc_norm_le f N)
      (genSpecTrunc_norm_le g N) x]
  exact tendsto_nhds_unique hleft hright

/-! ## Sum and scalar multiples -/

/-- The intersection of the domains is contained in the
domain of the sum. -/
theorem genUnboundedIntegral_mem_dom_add {f g : ℝ → ℂ}
    (hf : Measurable f) (hg : Measurable g) {x : H}
    (hxf : x ∈ (genUnboundedIntegral P hf).domain)
    (hxg : x ∈ (genUnboundedIntegral P hg).domain) :
    x ∈ (genUnboundedIntegral P (hf.add hg)).domain := by
  rw [genUnboundedIntegral_mem_dom_iff_integrable]
  have hIntf : Integrable (fun u => ‖f u‖ ^ 2)
      (P.scalarMeasure x) :=
    (genUnboundedIntegral_mem_dom_iff_integrable P hf
      x).mp hxf
  have hIntg : Integrable (fun u => ‖g u‖ ^ 2)
      (P.scalarMeasure x) :=
    (genUnboundedIntegral_mem_dom_iff_integrable P hg
      x).mp hxg
  refine ((hIntf.const_mul 2).add
    (hIntg.const_mul 2)).mono'
    ((((hf.add hg).norm.pow_const 2))
      |>.aestronglyMeasurable)
    (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  have htri : ‖f u + g u‖ ≤ ‖f u‖ + ‖g u‖ :=
    norm_add_le _ _
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [hsq, sq_nonneg (‖f u‖ - ‖g u‖),
    norm_nonneg (f u), norm_nonneg (g u)]

/-- `(∫ (f + g) dP) x = (∫ f dP) x + (∫ g dP) x` on the
intersection of the domains. -/
theorem genUnboundedIntegral_add_apply {f g : ℝ → ℂ}
    (hf : Measurable f) (hg : Measurable g) {x : H}
    (hxf : x ∈ (genUnboundedIntegral P hf).domain)
    (hxg : x ∈ (genUnboundedIntegral P hg).domain)
    (hxfg : x ∈ (genUnboundedIntegral P
      (hf.add hg)).domain) :
    genUnboundedIntegral P (hf.add hg) ⟨x, hxfg⟩
      = genUnboundedIntegral P hf ⟨x, hxf⟩
        + genUnboundedIntegral P hg ⟨x, hxg⟩ := by
  have hIntf : Integrable (fun u => ‖f u‖ ^ 2)
      (P.scalarMeasure x) :=
    (genUnboundedIntegral_mem_dom_iff_integrable P hf
      x).mp hxf
  have hIntg : Integrable (fun u => ‖g u‖ ^ 2)
      (P.scalarMeasure x) :=
    (genUnboundedIntegral_mem_dom_iff_integrable P hg
      x).mp hxg
  -- Approximate by the bounded integrals of `f_N + g_N`.
  have hbound_N : ∀ N u, ‖genSpecTrunc f N u
      + genSpecTrunc g N u‖ ≤ 2 * (N : ℝ) :=
    fun N u => (norm_add_le _ _).trans (by
      have := add_le_add (genSpecTrunc_norm_le f N u)
        (genSpecTrunc_norm_le g N u)
      linarith)
  have hInt_N : ∀ N, genBorelIntegral P
        ((genSpecTrunc_measurable hf N).add
          (genSpecTrunc_measurable hg N))
        (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))
        (hbound_N N) x
      = genTruncIntegral P hf N x
        + genTruncIntegral P hg N x := by
    intro N
    have hadd := genBorelIntegral_add P
      (genSpecTrunc_measurable hf N)
      (genSpecTrunc_measurable hg N)
      (Nat.cast_nonneg N) (Nat.cast_nonneg N)
      (genSpecTrunc_norm_le f N) (genSpecTrunc_norm_le g N)
    have hcongr : genBorelIntegral P
          ((genSpecTrunc_measurable hf N).add
            (genSpecTrunc_measurable hg N))
          (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))
          (hbound_N N)
        = genBorelIntegral P
            ((genSpecTrunc_measurable hf N).add
              (genSpecTrunc_measurable hg N))
            (add_nonneg (Nat.cast_nonneg N)
              (Nat.cast_nonneg N))
            (fun u => (norm_add_le _ _).trans
              (add_le_add (genSpecTrunc_norm_le f N u)
                (genSpecTrunc_norm_le g N u))) :=
      genBorelIntegral_independent P _ _ _ _ _ _
    rw [hcongr, hadd]
    simp [add_apply, genTruncIntegral]
  have hDCT := gen_tendsto_integral_norm_sq_sub_zero P x
    (g := fun N u => genSpecTrunc f N u
      + genSpecTrunc g N u)
    (h := fun u => (f + g) u)
    (B := (fun u => 2 * ‖f u‖ ^ 2) + fun u => 2 * ‖g u‖ ^ 2)
    (fun N => (genSpecTrunc_measurable hf N).add
      (genSpecTrunc_measurable hg N))
    (hf.add hg)
    ((hIntf.const_mul 2).add (hIntg.const_mul 2))
    (fun N u => by
      show ‖genSpecTrunc f N u + genSpecTrunc g N u
          - (f + g) u‖ ^ 2
        ≤ 2 * ‖f u‖ ^ 2 + 2 * ‖g u‖ ^ 2
      have heq : genSpecTrunc f N u + genSpecTrunc g N u
            - (f + g) u
          = (genSpecTrunc f N u - f u)
            + (genSpecTrunc g N u - g u) := by
        simp only [Pi.add_apply]
        abel
      rw [heq]
      have htri := norm_add_le (genSpecTrunc f N u - f u)
        (genSpecTrunc g N u - g u)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hf' := genSpecTrunc_sub_norm_sq_le f N u
      have hg' := genSpecTrunc_sub_norm_sq_le g N u
      nlinarith [hsq, sq_nonneg
        (‖genSpecTrunc f N u - f u‖
          - ‖genSpecTrunc g N u - g u‖),
        norm_nonneg (genSpecTrunc f N u - f u),
        norm_nonneg (genSpecTrunc g N u - g u)])
    (fun u => by
      simp only [Pi.add_apply]
      exact (genSpecTrunc_tendsto f u).add
        (genSpecTrunc_tendsto g u))
  have hnorm_sq : Tendsto
      (fun N => ‖genTruncIntegral P hf N x
          + genTruncIntegral P hg N x
          - genUnboundedIntegral P (hf.add hg)
            ⟨x, hxfg⟩‖ ^ 2) atTop (𝓝 0) := by
    refine hDCT.congr (fun N => ?_)
    rw [← hInt_N N, genBounded_sub_unbounded_norm_sq P
      (hf.add hg) _ _ _ ⟨x, hxfg⟩]
    simp only [Pi.add_apply]
  have hnorm_sq' : Tendsto
      (fun N => ‖genTruncIntegral P hf N x
          + genTruncIntegral P hg N x
          - genUnboundedIntegral P (hf.add hg)
            ⟨x, hxfg⟩‖ ^ 2) atTop
      (𝓝 (‖genUnboundedIntegral P hf ⟨x, hxf⟩
          + genUnboundedIntegral P hg ⟨x, hxg⟩
          - genUnboundedIntegral P (hf.add hg)
            ⟨x, hxfg⟩‖ ^ 2)) :=
    (((genUnboundedIntegral_tendsto_trunc P hf
      ⟨x, hxf⟩).add
      (genUnboundedIntegral_tendsto_trunc P hg
        ⟨x, hxg⟩)).sub tendsto_const_nhds).norm.pow 2
  have hzero : ‖genUnboundedIntegral P hf ⟨x, hxf⟩
        + genUnboundedIntegral P hg ⟨x, hxg⟩
        - genUnboundedIntegral P (hf.add hg)
          ⟨x, hxfg⟩‖ ^ 2 = 0 :=
    tendsto_nhds_unique hnorm_sq' hnorm_sq
  have : genUnboundedIntegral P hf ⟨x, hxf⟩
        + genUnboundedIntegral P hg ⟨x, hxg⟩
        - genUnboundedIntegral P (hf.add hg) ⟨x, hxfg⟩
      = 0 := by
    have h := pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)
      |>.mp hzero
    exact norm_eq_zero.mp h
  exact (sub_eq_zero.mp this).symm

/-- Sum is an extension: `∫ f dP + ∫ g dP ≤ ∫ (f + g) dP`
as `LinearPMap`s. -/
theorem genUnboundedIntegral_add_le {f g : ℝ → ℂ}
    (hf : Measurable f) (hg : Measurable g) :
    genUnboundedIntegral P hf + genUnboundedIntegral P hg
      ≤ genUnboundedIntegral P (hf.add hg) := by
  refine ⟨fun x hx => ?_, fun {x y} hxy => ?_⟩
  · exact genUnboundedIntegral_mem_dom_add P hf hg
      hx.1 hx.2
  · have hxfg : x.1 ∈ (genUnboundedIntegral P
        (hf.add hg)).domain :=
      genUnboundedIntegral_mem_dom_add P hf hg x.2.1 x.2.2
    have hadd : (genUnboundedIntegral P hf
          + genUnboundedIntegral P hg) x
        = genUnboundedIntegral P hf ⟨x.1, x.2.1⟩
          + genUnboundedIntegral P hg ⟨x.1, x.2.2⟩ :=
      LinearPMap.add_apply _ _ _
    rw [hadd, ← genUnboundedIntegral_add_apply P hf hg
      x.2.1 x.2.2 hxfg]
    congr 1
    exact Subtype.ext hxy

/-- Scalar multiples preserve the domain inclusion. -/
theorem genUnboundedIntegral_mem_dom_smul {f : ℝ → ℂ}
    (hf : Measurable f) (c : ℂ) {x : H}
    (hx : x ∈ (genUnboundedIntegral P hf).domain) :
    x ∈ (genUnboundedIntegral P
      (hf.const_smul c)).domain := by
  rw [genUnboundedIntegral_mem_dom_iff_integrable]
  have hInt : Integrable (fun u => ‖f u‖ ^ 2)
      (P.scalarMeasure x) :=
    (genUnboundedIntegral_mem_dom_iff_integrable P hf
      x).mp hx
  refine (hInt.const_mul (‖c‖ ^ 2)).mono'
    ((((hf.const_smul c).norm.pow_const 2))
      |>.aestronglyMeasurable)
    (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.smul_apply, norm_smul]
  rw [mul_pow]

/-- `(∫ (c • f) dP) x = c • (∫ f dP) x` on the domain. -/
theorem genUnboundedIntegral_smul_apply {f : ℝ → ℂ}
    (hf : Measurable f) (c : ℂ) {x : H}
    (hx : x ∈ (genUnboundedIntegral P hf).domain)
    (hx' : x ∈ (genUnboundedIntegral P
      (hf.const_smul c)).domain) :
    genUnboundedIntegral P (hf.const_smul c) ⟨x, hx'⟩
      = c • genUnboundedIntegral P hf ⟨x, hx⟩ := by
  have hInt : Integrable (fun u => ‖f u‖ ^ 2)
      (P.scalarMeasure x) :=
    (genUnboundedIntegral_mem_dom_iff_integrable P hf
      x).mp hx
  have hbound_N : ∀ N u,
      ‖c • genSpecTrunc f N u‖ ≤ ‖c‖ * (N : ℝ) :=
    fun N u => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left
        (genSpecTrunc_norm_le f N u) (norm_nonneg c)
  have hInt_N : ∀ N, genBorelIntegral P
        ((genSpecTrunc_measurable hf N).const_smul c)
        (mul_nonneg (norm_nonneg c) (Nat.cast_nonneg N))
        (hbound_N N) x
      = c • genTruncIntegral P hf N x := by
    intro N
    have hsmul := genBorelIntegral_smul P c
      (genSpecTrunc_measurable hf N) (Nat.cast_nonneg N)
      (genSpecTrunc_norm_le f N)
    rw [hsmul]
    simp [smul_apply, genTruncIntegral]
  have hDCT := gen_tendsto_integral_norm_sq_sub_zero P x
    (g := fun N u => c • genSpecTrunc f N u)
    (h := fun u => (c • f) u)
    (B := fun u => ‖c‖ ^ 2 * ‖f u‖ ^ 2)
    (fun N => (genSpecTrunc_measurable hf N).const_smul c)
    (hf.const_smul c)
    (hInt.const_mul (‖c‖ ^ 2))
    (fun N u => by
      have heq : c • genSpecTrunc f N u - (c • f) u
          = c • (genSpecTrunc f N u - f u) := by
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [heq, norm_smul, mul_pow]
      exact mul_le_mul_of_nonneg_left
        (genSpecTrunc_sub_norm_sq_le f N u) (by positivity))
    (fun u => by
      simp only [Pi.smul_apply]
      exact (genSpecTrunc_tendsto f u).const_smul c)
  have hnorm_sq : Tendsto
      (fun N => ‖c • genTruncIntegral P hf N x
          - genUnboundedIntegral P (hf.const_smul c)
            ⟨x, hx'⟩‖ ^ 2) atTop (𝓝 0) := by
    refine hDCT.congr (fun N => ?_)
    rw [← hInt_N N, genBounded_sub_unbounded_norm_sq P
      (hf.const_smul c) _ _ _ ⟨x, hx'⟩]
    simp only [Pi.smul_apply]
  have hnorm_sq' : Tendsto
      (fun N => ‖c • genTruncIntegral P hf N x
          - genUnboundedIntegral P (hf.const_smul c)
            ⟨x, hx'⟩‖ ^ 2) atTop
      (𝓝 (‖c • genUnboundedIntegral P hf ⟨x, hx⟩
          - genUnboundedIntegral P (hf.const_smul c)
            ⟨x, hx'⟩‖ ^ 2)) :=
    ((((genUnboundedIntegral_tendsto_trunc P hf
      ⟨x, hx⟩).const_smul c).sub
      tendsto_const_nhds).norm.pow 2)
  have hzero : ‖c • genUnboundedIntegral P hf ⟨x, hx⟩
        - genUnboundedIntegral P (hf.const_smul c)
          ⟨x, hx'⟩‖ ^ 2 = 0 :=
    tendsto_nhds_unique hnorm_sq' hnorm_sq
  have hsub : c • genUnboundedIntegral P hf ⟨x, hx⟩
        - genUnboundedIntegral P (hf.const_smul c) ⟨x, hx'⟩
      = 0 := by
    have h := pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)
      |>.mp hzero
    exact norm_eq_zero.mp h
  exact (sub_eq_zero.mp hsub).symm

/-- Scalar multiple is an extension:
`c • ∫ f dP ≤ ∫ (c • f) dP` as `LinearPMap`s. -/
theorem genUnboundedIntegral_smul_le {f : ℝ → ℂ}
    (hf : Measurable f) (c : ℂ) :
    c • genUnboundedIntegral P hf
      ≤ genUnboundedIntegral P (hf.const_smul c) := by
  refine ⟨fun x hx => ?_, fun {x y} hxy => ?_⟩
  · rw [LinearPMap.smul_domain] at hx
    exact genUnboundedIntegral_mem_dom_smul P hf c hx
  · have hx' : x.1 ∈ (genUnboundedIntegral P
        (hf.const_smul c)).domain :=
      genUnboundedIntegral_mem_dom_smul P hf c x.2
    rw [LinearPMap.smul_apply]
    show c • genUnboundedIntegral P hf ⟨x.1, x.2⟩
      = genUnboundedIntegral P (hf.const_smul c) y
    rw [← genUnboundedIntegral_smul_apply P hf c x.2 hx']
    congr 1
    exact Subtype.ext hxy

/-- For `c ≠ 0` the scalar multiple is an equality. -/
theorem genUnboundedIntegral_smul_eq_of_ne_zero
    {f : ℝ → ℂ} (hf : Measurable f) {c : ℂ} (hc : c ≠ 0) :
    c • genUnboundedIntegral P hf
      = genUnboundedIntegral P (hf.const_smul c) := by
  apply LinearPMap.eq_of_le_of_domain_eq
    (genUnboundedIntegral_smul_le P hf c)
  apply le_antisymm
  · intro x hx
    rw [LinearPMap.smul_domain] at hx
    exact genUnboundedIntegral_mem_dom_smul P hf c hx
  · intro x hx
    rw [LinearPMap.smul_domain]
    have hle := (genUnboundedIntegral_smul_le P
      (hf.const_smul c) c⁻¹).1
    rw [LinearPMap.smul_domain] at hle
    have hfun : c⁻¹ • (c • f) = f := by
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hop : genUnboundedIntegral P
          ((hf.const_smul c).const_smul c⁻¹)
        = genUnboundedIntegral P hf :=
      genUnboundedIntegral_congr P hfun _ _
    rw [hop] at hle
    exact hle hx

/-! ## Adjoint, self-adjointness, closedness -/

/-- The truncation integral of the conjugate symbol is
the adjoint of the truncation integral. -/
theorem genTruncIntegral_conj {f : ℝ → ℂ}
    (hf : Measurable f) (N : ℕ) :
    genTruncIntegral P
        (Complex.continuous_conj.measurable.comp hf) N
      = star (genTruncIntegral P hf N) := by
  unfold genTruncIntegral
  rw [← genBorelIntegral_conj P
    (genSpecTrunc_measurable hf N) (Nat.cast_nonneg N)
    (genSpecTrunc_norm_le f N)]
  refine genBorelIntegral_congr P ?_ _ _ _ _ _ _
  funext u
  exact congrFun (genSpecTrunc_conj f N) u

/-- The conjugate-symbol integral is a formal adjoint. -/
theorem genUnboundedIntegral_isFormalAdjoint_conj
    {f : ℝ → ℂ} (hf : Measurable f) :
    (genUnboundedIntegral P hf).IsFormalAdjoint
      (genUnboundedIntegral P
        (Complex.continuous_conj.measurable.comp hf)) := by
  intro x y
  have hseq : ∀ N, inner ℂ (genTruncIntegral P hf N x.1)
        y.1
      = inner ℂ x.1 (genTruncIntegral P
          (Complex.continuous_conj.measurable.comp hf)
          N y.1) := by
    intro N
    rw [genTruncIntegral_conj P hf N,
      ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hleft : Tendsto
      (fun N => inner ℂ (genTruncIntegral P hf N x.1)
        y.1) atTop
      (𝓝 (inner ℂ (genUnboundedIntegral P hf x) y.1)) := by
    have hcont : Continuous
        (fun v : H => inner ℂ v y.1) :=
      continuous_id.inner continuous_const
    exact (hcont.tendsto _).comp
      (genUnboundedIntegral_tendsto_trunc P hf x)
  have hright : Tendsto
      (fun N => inner ℂ (genTruncIntegral P hf N x.1)
        y.1) atTop
      (𝓝 (inner ℂ x.1 (genUnboundedIntegral P
          (Complex.continuous_conj.measurable.comp hf)
          y))) := by
    have hlim := ((innerSL ℂ x.1).continuous.tendsto _).comp
      (genUnboundedIntegral_tendsto_trunc P
        (Complex.continuous_conj.measurable.comp hf) y)
    refine hlim.congr (fun N => ?_)
    simp only [Function.comp_def, innerSL_apply_apply]
    exact (hseq N).symm
  exact tendsto_nhds_unique hleft hright

/-- **The adjoint conjugates the symbol**:
`(∫ f dP)† = ∫ (conj ∘ f) dP`, maximal domain both sides.
The reverse inclusion tests the adjoint against the
spectral truncation vectors `P(‖f‖ ≤ N) w`, reading off
`(∫ (conj ∘ f)_N dP) y = P(‖f‖ ≤ N) ((∫ f dP)† y)`. -/
theorem genUnboundedIntegral_adjoint_eq {f : ℝ → ℂ}
    (hf : Measurable f) :
    (genUnboundedIntegral P hf)†
      = genUnboundedIntegral P
          (Complex.continuous_conj.measurable.comp hf) := by
  apply le_antisymm
  · refine ⟨fun y hy => ?_, fun {y z} hyz => ?_⟩
    · -- `y` in the adjoint domain is in the conjugate
      -- domain, with value `(∫ f dP)† y`.
      have htrunc_eq : ∀ N, genTruncIntegral P
            (Complex.continuous_conj.measurable.comp hf)
            N y
          = P.proj (genSpecTruncSet f N)
              ((genUnboundedIntegral P hf)† ⟨y, hy⟩) := by
        intro N
        apply ext_inner_left ℂ
        intro w
        have h1 : inner ℂ w (genTruncIntegral P
              (Complex.continuous_conj.measurable.comp hf)
              N y)
            = inner ℂ (genTruncIntegral P hf N w) y := by
          rw [genTruncIntegral_conj P hf N,
            ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_right]
        have h2 : genTruncIntegral P hf N w
            = genUnboundedIntegral P hf
                ⟨P.proj (genSpecTruncSet f N) w,
                  genUnboundedIntegral_proj_truncSet_mem
                    P hf N w⟩ :=
          (genUnboundedIntegral_proj_truncSet_apply P hf
            N w _).symm
        have h3 := (LinearPMap.adjoint_isFormalAdjoint
          (genUnboundedIntegral_dense_dom P hf)).symm
          ⟨P.proj (genSpecTruncSet f N) w,
            genUnboundedIntegral_proj_truncSet_mem P hf
              N w⟩ ⟨y, hy⟩
        rw [h1, h2, h3]
        exact P.inner_proj_left
          (genSpecTruncSet_measurable hf N) w _
      refine ⟨(genUnboundedIntegral P hf)† ⟨y, hy⟩, ?_⟩
      refine (genPVM_proj_truncSet_tendsto P hf
        ((genUnboundedIntegral P hf)† ⟨y, hy⟩)).congr
        (fun N => ?_)
      rw [htrunc_eq N]
    · have hmem : y.1 ∈ (genUnboundedIntegral P
          (Complex.continuous_conj.measurable.comp
            hf)).domain := by
        have htrunc_eq : ∀ N, genTruncIntegral P
              (Complex.continuous_conj.measurable.comp hf)
              N y.1
            = P.proj (genSpecTruncSet f N)
                ((genUnboundedIntegral P hf)† y) := by
          intro N
          apply ext_inner_left ℂ
          intro w
          have h1 : inner ℂ w (genTruncIntegral P
                (Complex.continuous_conj.measurable.comp
                  hf) N y.1)
              = inner ℂ (genTruncIntegral P hf N w) y.1 := by
            rw [genTruncIntegral_conj P hf N,
              ContinuousLinearMap.star_eq_adjoint,
              ContinuousLinearMap.adjoint_inner_right]
          have h2 : genTruncIntegral P hf N w
              = genUnboundedIntegral P hf
                  ⟨P.proj (genSpecTruncSet f N) w,
                    genUnboundedIntegral_proj_truncSet_mem
                      P hf N w⟩ :=
            (genUnboundedIntegral_proj_truncSet_apply P
              hf N w _).symm
          have h3 := (LinearPMap.adjoint_isFormalAdjoint
            (genUnboundedIntegral_dense_dom P hf)).symm
            ⟨P.proj (genSpecTruncSet f N) w,
              genUnboundedIntegral_proj_truncSet_mem P hf
                N w⟩ y
          rw [h1, h2, h3]
          exact P.inner_proj_left
            (genSpecTruncSet_measurable hf N) w _
        refine ⟨(genUnboundedIntegral P hf)† y, ?_⟩
        refine (genPVM_proj_truncSet_tendsto P hf
          ((genUnboundedIntegral P hf)† y)).congr
          (fun N => ?_)
        rw [htrunc_eq N]
      have happly : genUnboundedIntegral P
            (Complex.continuous_conj.measurable.comp hf)
            ⟨y.1, hmem⟩
          = (genUnboundedIntegral P hf)† y := by
        apply genUnboundedIntegral_apply_eq_of_tendsto
        have htrunc_eq : ∀ N, genTruncIntegral P
              (Complex.continuous_conj.measurable.comp hf)
              N y.1
            = P.proj (genSpecTruncSet f N)
                ((genUnboundedIntegral P hf)† y) := by
          intro N
          apply ext_inner_left ℂ
          intro w
          have h1 : inner ℂ w (genTruncIntegral P
                (Complex.continuous_conj.measurable.comp
                  hf) N y.1)
              = inner ℂ (genTruncIntegral P hf N w) y.1 := by
            rw [genTruncIntegral_conj P hf N,
              ContinuousLinearMap.star_eq_adjoint,
              ContinuousLinearMap.adjoint_inner_right]
          have h2 : genTruncIntegral P hf N w
              = genUnboundedIntegral P hf
                  ⟨P.proj (genSpecTruncSet f N) w,
                    genUnboundedIntegral_proj_truncSet_mem
                      P hf N w⟩ :=
            (genUnboundedIntegral_proj_truncSet_apply P
              hf N w _).symm
          have h3 := (LinearPMap.adjoint_isFormalAdjoint
            (genUnboundedIntegral_dense_dom P hf)).symm
            ⟨P.proj (genSpecTruncSet f N) w,
              genUnboundedIntegral_proj_truncSet_mem P hf
                N w⟩ y
          rw [h1, h2, h3]
          exact P.inner_proj_left
            (genSpecTruncSet_measurable hf N) w _
        refine (genPVM_proj_truncSet_tendsto P hf
          ((genUnboundedIntegral P hf)† y)).congr
          (fun N => ?_)
        rw [htrunc_eq N]
      rw [← happly]
      congr 1
      exact Subtype.ext hyz
  · exact (genUnboundedIntegral_isFormalAdjoint_conj P
      hf).le_adjoint (genUnboundedIntegral_dense_dom P hf)

/-- **Real-valued `f` gives a self-adjoint operator.** -/
theorem genUnboundedIntegral_isSelfAdjoint_of_real
    {f : ℝ → ℂ} (hf : Measurable f)
    (hreal : ∀ u : ℝ, (starRingEnd ℂ) (f u) = f u) :
    IsSelfAdjoint (genUnboundedIntegral P hf) := by
  rw [LinearPMap.isSelfAdjoint_def,
    genUnboundedIntegral_adjoint_eq]
  exact genUnboundedIntegral_congr P (funext hreal) _ _

/-- A real Borel symbol, cast to `ℂ`, gives a
self-adjoint operator. -/
theorem genUnboundedIntegral_isSelfAdjoint_ofReal
    {g : ℝ → ℝ} (hg : Measurable g) :
    IsSelfAdjoint (genUnboundedIntegral P
      (Complex.measurable_ofReal.comp hg)) := by
  apply genUnboundedIntegral_isSelfAdjoint_of_real
  intro u
  simp

/-- Every unbounded spectral integral is closed: it is
the adjoint of the conjugate-symbol integral. -/
theorem genUnboundedIntegral_isClosed {f : ℝ → ℂ}
    (hf : Measurable f) :
    (genUnboundedIntegral P hf).IsClosed := by
  have heq : genUnboundedIntegral P hf
      = (genUnboundedIntegral P
          (Complex.continuous_conj.measurable.comp hf))† := by
    rw [genUnboundedIntegral_adjoint_eq]
    apply genUnboundedIntegral_congr
    funext u
    simp
  rw [heq]
  exact LinearPMap.adjoint_isClosed
    (genUnboundedIntegral_dense_dom P _)

/-! ## Composition I: the product law -/

/-- Bounded times unbounded is in the domain. -/
theorem genUnboundedIntegral_mem_dom_bounded_mul
    {b g : ℝ → ℂ} (hb : Measurable b) (hg : Measurable g)
    {C : ℝ} (hbound : ∀ u : ℝ, ‖b u‖ ≤ C) {x : H}
    (hx : x ∈ (genUnboundedIntegral P hg).domain) :
    x ∈ (genUnboundedIntegral P (hb.mul hg)).domain := by
  rw [genUnboundedIntegral_mem_dom_iff_integrable]
  have hInt : Integrable (fun u => ‖g u‖ ^ 2)
      (P.scalarMeasure x) :=
    (genUnboundedIntegral_mem_dom_iff_integrable P hg
      x).mp hx
  refine (hInt.const_mul (C ^ 2)).mono'
    ((((hb.mul hg).norm.pow_const 2))
      |>.aestronglyMeasurable)
    (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.mul_apply, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hbound u) 2)
    (by positivity)

/-- `(∫ (b * g) dP) x = (∫ b dP) ((∫ g dP) x)` for bounded
Borel `b` and `x` in the domain of `∫ g dP`. -/
theorem genUnboundedIntegral_bounded_mul_apply
    {b g : ℝ → ℂ} (hb : Measurable b) (hg : Measurable g)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ u : ℝ, ‖b u‖ ≤ C)
    {x : H} (hx : x ∈ (genUnboundedIntegral P hg).domain)
    (hx' : x ∈ (genUnboundedIntegral P
      (hb.mul hg)).domain) :
    genUnboundedIntegral P (hb.mul hg) ⟨x, hx'⟩
      = genBorelIntegral P hb hC hbound
          (genUnboundedIntegral P hg ⟨x, hx⟩) := by
  have hInt : Integrable (fun u => ‖g u‖ ^ 2)
      (P.scalarMeasure x) :=
    (genUnboundedIntegral_mem_dom_iff_integrable P hg
      x).mp hx
  have hbound_N : ∀ N u, ‖(b * genSpecTrunc g N) u‖
      ≤ C * (N : ℝ) :=
    fun N u => by
      simp only [Pi.mul_apply, norm_mul]
      exact mul_le_mul (hbound u)
        (genSpecTrunc_norm_le g N u) (norm_nonneg _) hC
  have hInt_N : ∀ N, genBorelIntegral P
        (hb.mul (genSpecTrunc_measurable hg N))
        (mul_nonneg hC (Nat.cast_nonneg N)) (hbound_N N) x
      = genBorelIntegral P hb hC hbound
          (genTruncIntegral P hg N x) := by
    intro N
    have hmul := genBorelIntegral_mul P hb
      (genSpecTrunc_measurable hg N) hC
      (Nat.cast_nonneg N) hbound (genSpecTrunc_norm_le g N)
    rw [hmul]
    simp [mul_apply_eq_comp, genTruncIntegral]
  have hDCT := gen_tendsto_integral_norm_sq_sub_zero P x
    (g := fun N u => b u * genSpecTrunc g N u)
    (h := fun u => (b * g) u)
    (B := fun u => C ^ 2 * ‖g u‖ ^ 2)
    (fun N => hb.mul (genSpecTrunc_measurable hg N))
    (hb.mul hg) (hInt.const_mul (C ^ 2))
    (fun N u => by
      have heq : b u * genSpecTrunc g N u - (b * g) u
          = b u * (genSpecTrunc g N u - g u) := by
        simp only [Pi.mul_apply]
        ring
      rw [heq, norm_mul, mul_pow]
      exact mul_le_mul
        (pow_le_pow_left₀ (norm_nonneg _) (hbound u) 2)
        (genSpecTrunc_sub_norm_sq_le g N u)
        (by positivity) (by positivity))
    (fun u => by
      simp only [Pi.mul_apply]
      exact tendsto_const_nhds.mul
        (genSpecTrunc_tendsto g u))
  have hnorm_sq : Tendsto
      (fun N => ‖genBorelIntegral P hb hC hbound
            (genTruncIntegral P hg N x)
          - genUnboundedIntegral P (hb.mul hg)
            ⟨x, hx'⟩‖ ^ 2) atTop (𝓝 0) := by
    refine hDCT.congr (fun N => ?_)
    rw [← hInt_N N, genBounded_sub_unbounded_norm_sq P
      (hb.mul hg) _ _ _ ⟨x, hx'⟩]
    simp only [Pi.mul_apply]
  have hnorm_sq' : Tendsto
      (fun N => ‖genBorelIntegral P hb hC hbound
            (genTruncIntegral P hg N x)
          - genUnboundedIntegral P (hb.mul hg)
            ⟨x, hx'⟩‖ ^ 2) atTop
      (𝓝 (‖genBorelIntegral P hb hC hbound
            (genUnboundedIntegral P hg ⟨x, hx⟩)
          - genUnboundedIntegral P (hb.mul hg)
            ⟨x, hx'⟩‖ ^ 2)) :=
    ((((genBorelIntegral P hb hC hbound).continuous.tendsto
      _).comp (genUnboundedIntegral_tendsto_trunc P hg
        ⟨x, hx⟩)).sub tendsto_const_nhds).norm.pow 2
  have hzero : ‖genBorelIntegral P hb hC hbound
        (genUnboundedIntegral P hg ⟨x, hx⟩)
      - genUnboundedIntegral P (hb.mul hg) ⟨x, hx'⟩‖ ^ 2
      = 0 :=
    tendsto_nhds_unique hnorm_sq' hnorm_sq
  have hsub : genBorelIntegral P hb hC hbound
        (genUnboundedIntegral P hg ⟨x, hx⟩)
      - genUnboundedIntegral P (hb.mul hg) ⟨x, hx'⟩
      = 0 := by
    have h := pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)
      |>.mp hzero
    exact norm_eq_zero.mp h
  exact (sub_eq_zero.mp hsub).symm

/-- Integrability from a monotone approximating sequence
with bounded integrals (monotone convergence). -/
theorem gen_integrable_norm_sq_of_monotone_bound
    {h : ℝ → ℂ} {hseq : ℕ → ℝ → ℂ} (x : H)
    (hh : Measurable h)
    (hseq_meas : ∀ N, Measurable (hseq N))
    (hInt_seq : ∀ N, Integrable
      (fun u => ‖hseq N u‖ ^ 2) (P.scalarMeasure x))
    (hmono : ∀ u, Monotone fun N => ‖hseq N u‖ ^ 2)
    (hlim : ∀ u, Tendsto (fun N => hseq N u) atTop
      (𝓝 (h u)))
    {K : ℝ} (hbound : ∀ N,
      (∫ u, ‖hseq N u‖ ^ 2 ∂(P.scalarMeasure x)) ≤ K) :
    Integrable (fun u => ‖h u‖ ^ 2) (P.scalarMeasure x) := by
  have hlin_eq : ∀ N,
      (∫⁻ u, ENNReal.ofReal (‖hseq N u‖ ^ 2)
          ∂(P.scalarMeasure x))
        = ENNReal.ofReal
            (∫ u, ‖hseq N u‖ ^ 2 ∂(P.scalarMeasure x)) := by
    intro N
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hInt_seq N) (ae_of_all _ fun u => by positivity)]
  have hmono_tendsto : Tendsto
      (fun N => ∫⁻ u, ENNReal.ofReal (‖hseq N u‖ ^ 2)
          ∂(P.scalarMeasure x)) atTop
      (𝓝 (∫⁻ u, ENNReal.ofReal (‖h u‖ ^ 2)
          ∂(P.scalarMeasure x))) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · intro N
      exact (ENNReal.measurable_ofReal.comp
        ((hseq_meas N).norm.pow_const 2)).aemeasurable
    · apply ae_of_all
      intro u M N hMN
      exact ENNReal.ofReal_le_ofReal (hmono u hMN)
    · apply ae_of_all
      intro u
      exact (ENNReal.continuous_ofReal.tendsto _).comp
        ((hlim u).norm.pow 2)
  have hle : (∫⁻ u, ENNReal.ofReal (‖h u‖ ^ 2)
        ∂(P.scalarMeasure x))
      ≤ ENNReal.ofReal K := by
    apply le_of_tendsto_of_tendsto hmono_tendsto
      tendsto_const_nhds
    apply Eventually.of_forall
    intro N
    show (∫⁻ u, ENNReal.ofReal (‖hseq N u‖ ^ 2)
        ∂(P.scalarMeasure x)) ≤ ENNReal.ofReal K
    rw [hlin_eq N]
    exact ENNReal.ofReal_le_ofReal (hbound N)
  have hfin : (∫⁻ u, ENNReal.ofReal (‖h u‖ ^ 2)
        ∂(P.scalarMeasure x)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  exact (lintegral_ofReal_ne_top_iff_integrable
    ((hh.norm.pow_const 2).aestronglyMeasurable)
    (ae_of_all _ fun u => by positivity)).mp hfin

/-- The scalar-measure identity along `∫ g dP`, truncated:
`∫ ‖f_N‖² dμ_{(∫ g dP) x} = ∫ ‖f_N * g‖² dμₓ`. -/
theorem gen_integral_trunc_norm_sq_unbounded_apply
    {f g : ℝ → ℂ} (hf : Measurable f) (hg : Measurable g)
    (N : ℕ) {x : H}
    (hx : x ∈ (genUnboundedIntegral P hg).domain) :
    (∫ u, ‖genSpecTrunc f N u‖ ^ 2
        ∂(P.scalarMeasure
          (genUnboundedIntegral P hg ⟨x, hx⟩)))
      = ∫ u, ‖(genSpecTrunc f N * g) u‖ ^ 2
          ∂(P.scalarMeasure x) := by
  have hmem : x ∈ (genUnboundedIntegral P
      ((genSpecTrunc_measurable hf N).mul hg)).domain :=
    genUnboundedIntegral_mem_dom_bounded_mul P
      (genSpecTrunc_measurable hf N) hg
      (genSpecTrunc_norm_le f N) hx
  calc (∫ u, ‖genSpecTrunc f N u‖ ^ 2
          ∂(P.scalarMeasure
            (genUnboundedIntegral P hg ⟨x, hx⟩)))
      = ‖genTruncIntegral P hf N
            (genUnboundedIntegral P hg ⟨x, hx⟩)‖ ^ 2 :=
        (genTruncIntegral_norm_sq_apply P hf N _).symm
    _ = ‖genUnboundedIntegral P
            ((genSpecTrunc_measurable hf N).mul hg)
            ⟨x, hmem⟩‖ ^ 2 := by
        rw [genUnboundedIntegral_bounded_mul_apply P
          (genSpecTrunc_measurable hf N) hg
          (Nat.cast_nonneg N) (genSpecTrunc_norm_le f N)
          hx hmem]
        rfl
    _ = ∫ u, ‖(genSpecTrunc f N * g) u‖ ^ 2
          ∂(P.scalarMeasure x) :=
        genUnboundedIntegral_norm_sq_apply P _ ⟨x, hmem⟩

/-- **Product domain law**: for `x ∈ D(∫ g dP)`,
`(∫ g dP) x ∈ D(∫ f dP)` iff `x ∈ D(∫ (f * g) dP)`. -/
theorem genUnboundedIntegral_mul_mem_dom_iff
    {f g : ℝ → ℂ} (hf : Measurable f) (hg : Measurable g)
    {x : H} (hxg : x ∈ (genUnboundedIntegral P hg).domain) :
    genUnboundedIntegral P hg ⟨x, hxg⟩
        ∈ (genUnboundedIntegral P hf).domain
      ↔ x ∈ (genUnboundedIntegral P (hf.mul hg)).domain := by
  constructor
  · intro hyf
    rw [genUnboundedIntegral_mem_dom_iff_integrable]
    have hInt_y : Integrable (fun u => ‖f u‖ ^ 2)
        (P.scalarMeasure
          (genUnboundedIntegral P hg ⟨x, hxg⟩)) :=
      (genUnboundedIntegral_mem_dom_iff_integrable P hf
        _).mp hyf
    have hInt_g : Integrable (fun u => ‖g u‖ ^ 2)
        (P.scalarMeasure x) :=
      (genUnboundedIntegral_mem_dom_iff_integrable P hg
        x).mp hxg
    refine gen_integrable_norm_sq_of_monotone_bound P x
      (hf.mul hg)
      (fun N => (genSpecTrunc_measurable hf N).mul hg)
      (fun N => by
        have hmem := genUnboundedIntegral_mem_dom_bounded_mul
          P (genSpecTrunc_measurable hf N) hg
          (genSpecTrunc_norm_le f N) hxg
        exact (genUnboundedIntegral_mem_dom_iff_integrable
          P _ x).mp hmem)
      (fun u M N hMN => by
        simp only [Pi.mul_apply, norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (genSpecTrunc_norm_sq_mono f u hMN)
          (by positivity))
      (fun u => by
        simp only [Pi.mul_apply]
        exact (genSpecTrunc_tendsto f u).mul
          tendsto_const_nhds)
      (K := ∫ u, ‖f u‖ ^ 2
        ∂(P.scalarMeasure
          (genUnboundedIntegral P hg ⟨x, hxg⟩)))
      (fun N => ?_)
    rw [← gen_integral_trunc_norm_sq_unbounded_apply P
      hf hg N hxg]
    apply integral_mono_ae
    · exact gen_integrable_norm_sq_of_bounded P
        (genSpecTrunc_measurable hf N)
        (genSpecTrunc_norm_le f N) _
    · exact hInt_y
    · apply ae_of_all
      intro u
      exact pow_le_pow_left₀ (norm_nonneg _)
        (genSpecTrunc_norm_le_norm f N u) 2
  · intro hxfg
    rw [genUnboundedIntegral_mem_dom_iff_integrable]
    have hInt_fg : Integrable (fun u => ‖(f * g) u‖ ^ 2)
        (P.scalarMeasure x) :=
      (genUnboundedIntegral_mem_dom_iff_integrable P
        (hf.mul hg) x).mp hxfg
    refine gen_integrable_norm_sq_of_monotone_bound P
      (genUnboundedIntegral P hg ⟨x, hxg⟩) hf
      (fun N => genSpecTrunc_measurable hf N)
      (fun N => gen_integrable_norm_sq_of_bounded P
        (genSpecTrunc_measurable hf N)
        (genSpecTrunc_norm_le f N) _)
      (fun u => genSpecTrunc_norm_sq_mono f u)
      (fun u => genSpecTrunc_tendsto f u)
      (K := ∫ u, ‖(f * g) u‖ ^ 2 ∂(P.scalarMeasure x))
      (fun N => ?_)
    rw [gen_integral_trunc_norm_sq_unbounded_apply P
      hf hg N hxg]
    apply integral_mono_ae
    · have hmem := genUnboundedIntegral_mem_dom_bounded_mul
        P (genSpecTrunc_measurable hf N) hg
        (genSpecTrunc_norm_le f N) hxg
      exact (genUnboundedIntegral_mem_dom_iff_integrable
        P _ x).mp hmem
    · exact hInt_fg
    · apply ae_of_all
      intro u
      simp only [Pi.mul_apply, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _)
          (genSpecTrunc_norm_le_norm f N u) 2)
        (by positivity)

/-- **Product law**: `(∫ (f * g) dP) x
= (∫ f dP) ((∫ g dP) x)` whenever either side is defined
(with `x ∈ D(∫ g dP)`). -/
theorem genUnboundedIntegral_mul_apply {f g : ℝ → ℂ}
    (hf : Measurable f) (hg : Measurable g) {x : H}
    (hxg : x ∈ (genUnboundedIntegral P hg).domain)
    (hyf : genUnboundedIntegral P hg ⟨x, hxg⟩
      ∈ (genUnboundedIntegral P hf).domain)
    (hxfg : x ∈ (genUnboundedIntegral P
      (hf.mul hg)).domain) :
    genUnboundedIntegral P (hf.mul hg) ⟨x, hxfg⟩
      = genUnboundedIntegral P hf
          ⟨genUnboundedIntegral P hg ⟨x, hxg⟩, hyf⟩ := by
  have hInt_fg : Integrable (fun u => ‖(f * g) u‖ ^ 2)
      (P.scalarMeasure x) :=
    (genUnboundedIntegral_mem_dom_iff_integrable P
      (hf.mul hg) x).mp hxfg
  have hmem_N : ∀ N, x ∈ (genUnboundedIntegral P
      ((genSpecTrunc_measurable hf N).mul hg)).domain :=
    fun N => genUnboundedIntegral_mem_dom_bounded_mul P
      (genSpecTrunc_measurable hf N) hg
      (genSpecTrunc_norm_le f N) hxg
  have hDCT := gen_tendsto_integral_norm_sq_sub_zero P x
    (g := fun N u => (genSpecTrunc f N * g) u)
    (h := fun u => (f * g) u)
    (B := fun u => ‖(f * g) u‖ ^ 2)
    (fun N => (genSpecTrunc_measurable hf N).mul hg)
    (hf.mul hg) hInt_fg
    (fun N u => by
      have heq : (genSpecTrunc f N * g) u - (f * g) u
          = (genSpecTrunc f N u - f u) * g u := by
        simp only [Pi.mul_apply]
        ring
      rw [heq, norm_mul, mul_pow]
      simp only [Pi.mul_apply, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (genSpecTrunc_sub_norm_sq_le f N u)
        (by positivity))
    (fun u => by
      simp only [Pi.mul_apply]
      exact (genSpecTrunc_tendsto f u).mul
        tendsto_const_nhds)
  have hnorm_sq : Tendsto
      (fun N => ‖genUnboundedIntegral P
            ((genSpecTrunc_measurable hf N).mul hg)
            ⟨x, hmem_N N⟩
          - genUnboundedIntegral P (hf.mul hg)
            ⟨x, hxfg⟩‖ ^ 2) atTop (𝓝 0) := by
    refine hDCT.congr (fun N => ?_)
    rw [genUnbounded_sub_unbounded_norm_sq P _ _
      (hmem_N N) hxfg]
  have hnorm_sq' : Tendsto
      (fun N => ‖genUnboundedIntegral P
            ((genSpecTrunc_measurable hf N).mul hg)
            ⟨x, hmem_N N⟩
          - genUnboundedIntegral P (hf.mul hg)
            ⟨x, hxfg⟩‖ ^ 2) atTop
      (𝓝 (‖genUnboundedIntegral P hf
            ⟨genUnboundedIntegral P hg ⟨x, hxg⟩, hyf⟩
          - genUnboundedIntegral P (hf.mul hg)
            ⟨x, hxfg⟩‖ ^ 2)) := by
    have hlim : Tendsto
        (fun N => genUnboundedIntegral P
            ((genSpecTrunc_measurable hf N).mul hg)
            ⟨x, hmem_N N⟩) atTop
        (𝓝 (genUnboundedIntegral P hf
            ⟨genUnboundedIntegral P hg ⟨x, hxg⟩, hyf⟩)) := by
      refine (genUnboundedIntegral_tendsto_trunc P hf
        ⟨genUnboundedIntegral P hg ⟨x, hxg⟩,
          hyf⟩).congr (fun N => ?_)
      rw [genUnboundedIntegral_bounded_mul_apply P
        (genSpecTrunc_measurable hf N) hg
        (Nat.cast_nonneg N) (genSpecTrunc_norm_le f N)
        hxg (hmem_N N)]
      rfl
    exact ((hlim.sub tendsto_const_nhds).norm.pow 2)
  have hzero : ‖genUnboundedIntegral P hf
        ⟨genUnboundedIntegral P hg ⟨x, hxg⟩, hyf⟩
      - genUnboundedIntegral P (hf.mul hg) ⟨x, hxfg⟩‖ ^ 2
      = 0 :=
    tendsto_nhds_unique hnorm_sq' hnorm_sq
  have hsub : genUnboundedIntegral P hf
        ⟨genUnboundedIntegral P hg ⟨x, hxg⟩, hyf⟩
      - genUnboundedIntegral P (hf.mul hg) ⟨x, hxfg⟩
      = 0 := by
    have h := pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)
      |>.mp hzero
    exact norm_eq_zero.mp h
  exact (sub_eq_zero.mp hsub).symm

/-! ## Composition II: pushforward, `ψ(φ(A)) = (ψ ∘ φ)(A)` -/

/-- The pushforward projection-valued measure
`P_φ(S) = P(φ⁻¹' S)` for Borel `φ : ℝ → ℝ`. -/
def genPVMComp {φ : ℝ → ℝ} (hφ : Measurable φ) :
    GenPVM H where
  proj S := P.proj (φ ⁻¹' S)
  proj_empty := by
    rw [Set.preimage_empty]
    exact P.proj_empty
  proj_univ := by
    rw [Set.preimage_univ]
    exact P.proj_univ
  proj_inter hS hT := by
    rw [Set.preimage_inter]
    exact P.proj_inter (hφ hS) (hφ hT)
  proj_selfAdjoint hS := P.proj_selfAdjoint (hφ hS)
  proj_hasSum hmeas hdisj x := by
    have h := P.proj_hasSum (fun k => hφ (hmeas k))
      (fun i j hij => Set.disjoint_left.mpr
        fun u hu hv => Set.disjoint_left.mp
          (hdisj i j hij) hu hv) x
    simpa [Set.preimage_iUnion] using h

theorem genPVMComp_proj {φ : ℝ → ℝ} (hφ : Measurable φ)
    (S : Set ℝ) :
    (genPVMComp P hφ).proj S = P.proj (φ ⁻¹' S) := rfl

/-- Simple integrals compose: `∫ s dP_φ = ∫ (s ∘ φ) dP`. -/
theorem genSimpleFuncIntegral_comp {φ : ℝ → ℝ}
    (hφ : Measurable φ)
    (s : MeasureTheory.SimpleFunc ℝ ℂ) :
    genSimpleFuncIntegral (genPVMComp P hφ) s
      = genSimpleFuncIntegral P (s.comp φ hφ) := by
  have hpart : GenPartition s.range
      (fun z => φ ⁻¹' (s ⁻¹' {z})) := by
    refine ⟨fun z _ => hφ (s.measurableSet_fiber z),
      fun z _ w _ hzw => Set.disjoint_left.mpr
        fun u hu hv => Set.disjoint_left.mp
          (show Disjoint (s ⁻¹' {z}) (s ⁻¹' {w}) from
            Set.disjoint_left.mpr fun v hv1 hv2 =>
              hzw (hv1.symm.trans hv2)) hu hv, ?_⟩
    apply Set.eq_univ_of_forall
    intro u
    exact Set.mem_iUnion₂.mpr
      ⟨s (φ u), s.mem_range_self (φ u), rfl⟩
  have h := genSimpleIntegral_eq_simpleFuncIntegral P
    (c := id) hpart (s.comp φ hφ) (fun u => by
      rw [genSimpleFunction_apply_of_mem hpart
        (s.mem_range_self (φ u))
        (show u ∈ φ ⁻¹' (s ⁻¹' {s (φ u)}) from rfl)]
      rfl)
  exact h

/-- Bounded integrals compose:
`∫ ψ dP_φ = ∫ (ψ ∘ φ) dP` for bounded Borel `ψ`. -/
theorem genBorelIntegral_comp {φ : ℝ → ℝ} {ψ : ℝ → ℂ}
    (hφ : Measurable φ) (hψ : Measurable ψ) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ u : ℝ, ‖ψ u‖ ≤ C) :
    genBorelIntegral (genPVMComp P hφ) hψ hC hb
      = genBorelIntegral P (hψ.comp hφ) hC
          (fun u => hb (φ u)) := by
  ext x
  have hleft := genBorelIntegral_tendsto_simpleApprox
    (genPVMComp P hφ) hψ hC hb x
  have hright := genBorelIntegral_tendsto_simple P
    (hψ.comp hφ) hC (fun u => hb (φ u))
    (φ := fun k => (genSpectralSimpleApprox hψ hC k).comp
      φ hφ)
    (fun k u => genSpectralSimpleApprox_norm_le hψ hC k
      (φ u))
    (fun u => genSpectralSimpleApprox_tendsto hψ hC hb
      (φ u)) x
  refine tendsto_nhds_unique hleft (hright.congr
    (fun k => ?_))
  rw [genSimpleFuncIntegral_comp]

/-- Truncation integrals compose. -/
theorem genTruncIntegral_comp {φ : ℝ → ℝ} {ψ : ℝ → ℂ}
    (hφ : Measurable φ) (hψ : Measurable ψ) (N : ℕ)
    (x : H) :
    genTruncIntegral (genPVMComp P hφ) hψ N x
      = genTruncIntegral P (hψ.comp hφ) N x := by
  have hcomp := genBorelIntegral_comp P hφ
    (genSpecTrunc_measurable hψ N) (Nat.cast_nonneg N)
    (genSpecTrunc_norm_le ψ N)
  have hcongr : genBorelIntegral P
        ((genSpecTrunc_measurable hψ N).comp hφ)
        (Nat.cast_nonneg N)
        (fun u => genSpecTrunc_norm_le ψ N (φ u))
      = genTruncIntegral P (hψ.comp hφ) N := by
    refine genBorelIntegral_congr P ?_ _ _ _ _ _ _
    funext u
    simp only [Function.comp_apply]
    by_cases hu : ‖ψ (φ u)‖ ≤ (N : ℝ)
    · have hu' : ‖(ψ ∘ φ) u‖ ≤ (N : ℝ) := hu
      rw [genSpecTrunc_apply_of_le hu,
        genSpecTrunc_apply_of_le hu']
      rfl
    · have hu' : ¬ ‖(ψ ∘ φ) u‖ ≤ (N : ℝ) := hu
      rw [genSpecTrunc_apply_of_not_le hu,
        genSpecTrunc_apply_of_not_le hu']
  have h := congrFun (congrArg DFunLike.coe
    (hcomp.trans hcongr)) x
  exact h

/-- **Composition law**: for Borel `φ : ℝ → ℝ` and Borel
`ψ : ℝ → ℂ`, both unbounded allowed,
`∫ ψ dP_φ = ∫ (ψ ∘ φ) dP` as `LinearPMap`s — in operator
form, `ψ(φ(A)) = (ψ ∘ φ)(A)` at the abstract seat, where
`P_φ` is the spectral measure of `φ(A)`. -/
theorem genUnboundedIntegral_comp {φ : ℝ → ℝ}
    {ψ : ℝ → ℂ} (hφ : Measurable φ) (hψ : Measurable ψ) :
    genUnboundedIntegral (genPVMComp P hφ) hψ
      = genUnboundedIntegral P (hψ.comp hφ) := by
  refine LinearPMap.ext ?_ (fun {x} hx hx' => ?_)
  · apply Submodule.ext
    intro x
    simp only [genUnboundedIntegral_mem_dom_iff]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, hy.congr (fun N =>
        genTruncIntegral_comp P hφ hψ N x)⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, hy.congr (fun N =>
        (genTruncIntegral_comp P hφ hψ N x).symm)⟩
  · exact tendsto_nhds_unique
      (genUnboundedIntegral_tendsto_trunc
        (genPVMComp P hφ) hψ ⟨x, hx⟩)
      ((genUnboundedIntegral_tendsto_trunc P
        (hψ.comp hφ) ⟨x, hx'⟩).congr (fun N =>
          (genTruncIntegral_comp P hφ hψ N x).symm))

/-! ## Kills: no bounded extension, proper domain -/

/-- `f` is **essentially unbounded with respect to `P`**:
arbitrarily large values on sets the measure sees. -/
def GenPVM.EssentiallyUnbounded (P : GenPVM H)
    (f : ℝ → ℂ) : Prop :=
  ∀ C : ℝ, ∃ S : Set ℝ, MeasurableSet S ∧ P.proj S ≠ 0
    ∧ ∀ u ∈ S, C < ‖f u‖

/-- **Kill: essential unboundedness forbids a bounded
extension.** If `∫ f dP` agreed on its domain with a
bounded everywhere-defined `B`, testing against the
spectral truncation vectors `P(S ∩ (‖f‖ ≤ N)) w` on a set
`S` where `‖f‖ > ‖B‖ + 1` and `P(S) ≠ 0` would give
`(‖B‖ + 1)‖x‖ ≤ ‖(∫ f dP) x‖ = ‖B x‖ ≤ ‖B‖‖x‖` for a
nonzero `x`. -/
theorem genUnboundedIntegral_no_bounded_extension
    {f : ℝ → ℂ} (hf : Measurable f)
    (hub : P.EssentiallyUnbounded f) :
    ¬ ∃ B : H →L[ℂ] H,
      ∀ x : (genUnboundedIntegral P hf).domain, B x.1
        = genUnboundedIntegral P hf x := by
  rintro ⟨B, hB⟩
  obtain ⟨S, hS, hne, hubS⟩ := hub (‖B‖ + 1)
  obtain ⟨w, hw⟩ : ∃ w : H, P.proj S w ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (ContinuousLinearMap.ext h)
  have hind_bound : ∀ u : ℝ,
      ‖S.indicator (fun _ => (1 : ℂ)) u‖ ≤ 1 := by
    intro u
    by_cases hu : u ∈ S <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hu]
  -- The truncation vectors `P(S ∩ (‖f‖ ≤ N)) w` converge
  -- to `P(S) w ≠ 0`, so some one of them is nonzero.
  have hlim : Tendsto
      (fun N => P.proj (S ∩ genSpecTruncSet f N) w)
      atTop (𝓝 (P.proj S w)) := by
    have hcomp : ∀ N, P.proj (S ∩ genSpecTruncSet f N) w
        = P.proj S (P.proj (genSpecTruncSet f N) w) := by
      intro N
      have hmul := P.proj_inter hS
        (genSpecTruncSet_measurable hf N)
      have h := congrFun (congrArg DFunLike.coe hmul) w
      simpa [mul_apply_eq_comp] using h
    refine ((P.proj S).continuous.tendsto _).comp
      (genPVM_proj_truncSet_tendsto P hf w) |>.congr
      (fun N => (hcomp N).symm)
  obtain ⟨N, hN⟩ : ∃ N, P.proj (S ∩ genSpecTruncSet f N) w
      ≠ 0 :=
    (hlim.eventually_ne hw).exists
  set xN := P.proj (S ∩ genSpecTruncSet f N) w with hxN
  have hxN_eq : xN
      = P.proj (genSpecTruncSet f N) (P.proj S w) := by
    have hmul := P.proj_inter
      (genSpecTruncSet_measurable hf N) hS
    rw [Set.inter_comm] at hmul
    have h := congrFun (congrArg DFunLike.coe hmul) w
    simpa [mul_apply_eq_comp] using h
  have hxN_mem : xN ∈ (genUnboundedIntegral P hf).domain := by
    rw [hxN_eq]
    exact genUnboundedIntegral_proj_truncSet_mem P hf N _
  have hTx : genUnboundedIntegral P hf ⟨xN, hxN_mem⟩
      = genBorelIntegral P
          ((genSpecTrunc_measurable hf N).mul
            (measurable_const.indicator hS))
          (mul_nonneg (Nat.cast_nonneg N) zero_le_one)
          (fun u => by
            simp only [Pi.mul_apply, norm_mul]
            exact mul_le_mul (genSpecTrunc_norm_le f N u)
              (hind_bound u) (norm_nonneg _)
              (Nat.cast_nonneg N)) w := by
    have h1 : genUnboundedIntegral P hf ⟨xN, hxN_mem⟩
        = genTruncIntegral P hf N (P.proj S w) :=
      genUnboundedIntegral_apply_eq_of_tendsto P hf hxN_mem
        (by rw [hxN_eq]
            exact genTruncIntegral_proj_truncSet_tendsto P
              hf N _)
    have hmul := genBorelIntegral_mul P
      (genSpecTrunc_measurable hf N)
      (measurable_const.indicator hS)
      (Nat.cast_nonneg N) zero_le_one
      (genSpecTrunc_norm_le f N) hind_bound
    have hind : genBorelIntegral P
          (f := S.indicator (fun _ => (1 : ℂ)))
          (measurable_const.indicator hS) zero_le_one
          hind_bound
        = P.proj S :=
      genBorelIntegral_indicator P hS
    calc genUnboundedIntegral P hf ⟨xN, hxN_mem⟩
        = genTruncIntegral P hf N (P.proj S w) := h1
      _ = (genBorelIntegral P
            (genSpecTrunc_measurable hf N)
            (Nat.cast_nonneg N)
            (genSpecTrunc_norm_le f N)
          * genBorelIntegral P
            (measurable_const.indicator hS) zero_le_one
            hind_bound) w := by
          rw [hind]
          simp [mul_apply_eq_comp, genTruncIntegral]
      _ = genBorelIntegral P
            ((genSpecTrunc_measurable hf N).mul
              (measurable_const.indicator hS))
            (mul_nonneg (Nat.cast_nonneg N) zero_le_one)
            (fun u => by
              simp only [Pi.mul_apply, norm_mul]
              exact mul_le_mul (genSpecTrunc_norm_le f N u)
                (hind_bound u) (norm_nonneg _)
                (Nat.cast_nonneg N)) w :=
          congrFun (congrArg DFunLike.coe hmul.symm) w
  have hnormTx : ‖genUnboundedIntegral P hf
        ⟨xN, hxN_mem⟩‖ ^ 2
      = ∫ u, ‖(genSpecTrunc f N
          * S.indicator (fun _ => (1 : ℂ))) u‖ ^ 2
          ∂(P.scalarMeasure w) := by
    rw [hTx, genBorelIntegral_norm_sq_eq_integral_scalar]
  have hnormxN : ‖xN‖ ^ 2
      = ∫ u, ‖(S ∩ genSpecTruncSet f N).indicator
            (fun _ => (1 : ℂ)) u‖ ^ 2
          ∂(P.scalarMeasure w) := by
    have hind : genBorelIntegral P
          (f := (S ∩ genSpecTruncSet f N).indicator
            (fun _ => (1 : ℂ)))
          (measurable_const.indicator
            (hS.inter (genSpecTruncSet_measurable hf N)))
          zero_le_one
          (fun u => by
            by_cases hu : u ∈ S ∩ genSpecTruncSet f N <;>
              simp [Set.indicator_of_mem,
                Set.indicator_of_notMem, hu])
        = P.proj (S ∩ genSpecTruncSet f N) :=
      genBorelIntegral_indicator P
        (hS.inter (genSpecTruncSet_measurable hf N))
    rw [hxN, ← hind,
      genBorelIntegral_norm_sq_eq_integral_scalar]
  have hlower : (‖B‖ + 1) ^ 2 * ‖xN‖ ^ 2
      ≤ ‖genUnboundedIntegral P hf ⟨xN, hxN_mem⟩‖ ^ 2 := by
    rw [hnormTx, hnormxN, ← integral_const_mul]
    apply integral_mono_ae
    · exact (gen_integrable_norm_sq_of_bounded P
        (C := (1 : ℝ))
        (measurable_const.indicator
          (hS.inter (genSpecTruncSet_measurable hf N)))
        (fun u => by
          by_cases hu : u ∈ S ∩ genSpecTruncSet f N <;>
            simp [Set.indicator_of_mem,
              Set.indicator_of_notMem, hu]) w).const_mul _
    · exact gen_integrable_norm_sq_of_bounded P
        ((genSpecTrunc_measurable hf N).mul
          (measurable_const.indicator hS))
        (fun u => by
          simp only [Pi.mul_apply, norm_mul]
          exact mul_le_mul (genSpecTrunc_norm_le f N u)
            (hind_bound u) (norm_nonneg _)
            (Nat.cast_nonneg N)) w
    · apply ae_of_all
      intro u
      by_cases hu : u ∈ S ∩ genSpecTruncSet f N
      · have hu' := hu
        obtain ⟨huS, huN⟩ := hu
        simp only [Set.indicator_of_mem hu', norm_one,
          one_pow, mul_one, Pi.mul_apply,
          Set.indicator_of_mem huS, norm_one,
          mul_one]
        rw [genSpecTrunc_apply_of_le huN]
        exact pow_le_pow_left₀ (by positivity)
          (hubS u huS).le 2
      · simp only [Set.indicator_of_notMem hu, norm_zero,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero]
        positivity
  have hupper : ‖genUnboundedIntegral P hf
        ⟨xN, hxN_mem⟩‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖xN‖ ^ 2 := by
    have hle := B.le_opNorm xN
    have hBx : B xN = genUnboundedIntegral P hf
        ⟨xN, hxN_mem⟩ := hB ⟨xN, hxN_mem⟩
    rw [hBx] at hle
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rwa [mul_pow] at hsq
  have hpos : 0 < ‖xN‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr hN) 2
  have hlt : ‖B‖ ^ 2 * ‖xN‖ ^ 2
      < (‖B‖ + 1) ^ 2 * ‖xN‖ ^ 2 := by
    apply mul_lt_mul_of_pos_right _ hpos
    nlinarith [norm_nonneg B]
  linarith

/-- **Kill: the domain is proper.** Everywhere defined
plus closed (adjoint) would be a bounded extension. -/
theorem genUnboundedIntegral_domain_ne_top
    {f : ℝ → ℂ} (hf : Measurable f)
    (hub : P.EssentiallyUnbounded f) :
    (genUnboundedIntegral P hf).domain ≠ ⊤ := by
  intro hdom
  set L : H →ₗ[ℂ] H :=
    (genUnboundedIntegral P hf).toFun.comp
      (LinearEquiv.ofTop _ hdom).symm.toLinearMap with hL
  have hLapply : ∀ x : H,
      ∀ hx : x ∈ (genUnboundedIntegral P hf).domain,
      L x = genUnboundedIntegral P hf ⟨x, hx⟩ := by
    intro x hx
    have hsub : (LinearEquiv.ofTop _ hdom).symm x
        = ⟨x, hx⟩ :=
      Subtype.ext rfl
    simp [hL, hsub]
  have hgraph : IsClosed
      (L.graph : Set (H × H)) := by
    have hset : (L.graph : Set (H × H))
        = ((genUnboundedIntegral P hf).graph :
            Set (H × H)) := by
      ext ⟨x, y⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff,
        LinearPMap.mem_graph_iff]
      constructor
      · intro hy
        refine ⟨⟨x, hdom.symm ▸ Submodule.mem_top⟩, rfl,
          ?_⟩
        rw [hy, hLapply]
      · rintro ⟨z, hz1, hz2⟩
        change z.1 = x at hz1
        rw [← hz2, ← hz1, hLapply]
    rw [hset]
    exact genUnboundedIntegral_isClosed P hf
  refine genUnboundedIntegral_no_bounded_extension P hf
    hub ⟨ContinuousLinearMap.ofIsClosedGraph hgraph,
      fun x => ?_⟩
  rw [ContinuousLinearMap.coeFn_ofIsClosedGraph]
  exact hLapply x.1 x.2

/-- **Kill: the zero scalar does not commute with the
calculus** in the essentially unbounded case:
`0 • ∫ f dP` keeps the proper domain `D(∫ f dP)`, while
`∫ ((0 : ℂ) * f) dP` is everywhere defined. -/
theorem genUnboundedIntegral_zero_smul_ne
    {f : ℝ → ℂ} (hf : Measurable f)
    (hub : P.EssentiallyUnbounded f) :
    (0 : ℂ) • genUnboundedIntegral P hf
      ≠ genUnboundedIntegral P (hf.const_mul (0 : ℂ)) := by
  intro heq
  have hdom := congrArg LinearPMap.domain heq
  rw [LinearPMap.smul_domain] at hdom
  refine genUnboundedIntegral_domain_ne_top P hf hub ?_
  rw [hdom]
  exact genUnboundedIntegral_domain_eq_top_of_bounded P
    (C := (0 : ℝ)) (hf.const_mul (0 : ℂ))
    (fun u => by simp)

/-! ## The diagonal instance -/

/-- At the diagonal instance the abstract truncation
integral is the diagonal bounded calculus. -/
theorem genTruncIntegral_diag (a : ℕ → ℝ) {f : ℝ → ℂ}
    (hf : Measurable f) (N : ℕ) :
    genTruncIntegral (diagGenPVM a) hf N
      = diagBorel a (genSpecTrunc f N)
          (genSpecTrunc_measurable hf N)
          (genSpecTrunc_norm_le f N) :=
  genBorelIntegral_diag_eq_diagBorel a _ _ _

/-- **At the diagonal instance the abstract unbounded
integral is the earlier diagonal unbounded calculus**:
`∫ f d(diagPVM a) = diagBorelUnbounded a f`. -/
theorem genUnboundedIntegral_diag_eq (a : ℕ → ℝ)
    {f : ℝ → ℂ} (hf : Measurable f) :
    genUnboundedIntegral (diagGenPVM a) hf
      = diagBorelUnbounded a f hf := by
  have hdom : ∀ x : DiagStoneH,
      x ∈ (genUnboundedIntegral (diagGenPVM a) hf).domain
        ↔ x ∈ (diagBorelUnbounded a f hf).domain := by
    intro x
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y, fun n => ?_⟩
      have hcoord : Tendsto
          (fun N => genSpecTrunc f N (a n) * x n) atTop
          (𝓝 (y n)) := by
        have h := ((diagStoneCoord n).continuous.tendsto
          _).comp hy
        refine h.congr (fun N => ?_)
        simp only [Function.comp_def, diagStoneCoord_apply]
        rw [genTruncIntegral_diag, diagBorel_apply_coord]
      have hlim : Tendsto
          (fun N => genSpecTrunc f N (a n) * x n) atTop
          (𝓝 (f (a n) * x n)) :=
        (genSpecTrunc_tendsto f (a n)).mul
          tendsto_const_nhds
      exact tendsto_nhds_unique hcoord hlim
    · intro hx
      set y := diagBorelUnbounded a f hf ⟨x, hx⟩ with hy
      refine ⟨y, ?_⟩
      have hsum : Summable fun n => ‖f (a n) * x n‖ ^ 2 :=
        (diagBorelUnbounded_mem_dom_iff_summable a f hf
          x).mp hx
      have hnorm_sq : Tendsto
          (fun N => ‖genTruncIntegral (diagGenPVM a) hf N
            x - y‖ ^ 2) atTop (𝓝 0) := by
        have htsum := tendsto_tsum_of_dominated_convergence
          (f := fun N n => ‖genSpecTrunc f N (a n) * x n
            - f (a n) * x n‖ ^ 2)
          (bound := fun n => ‖f (a n) * x n‖ ^ 2)
          hsum
          (g := fun _ => (0 : ℝ))
          (fun n => by
            have hlim : Tendsto
                (fun N => genSpecTrunc f N (a n) * x n)
                atTop (𝓝 (f (a n) * x n)) :=
              (genSpecTrunc_tendsto f (a n)).mul
                tendsto_const_nhds
            have h := (hlim.sub
              (tendsto_const_nhds
                (x := f (a n) * x n))).norm.pow 2
            simpa using h)
          (Eventually.of_forall fun N n => by
            rw [Real.norm_of_nonneg (by positivity)]
            have hle := genSpecTrunc_sub_norm_sq_le f N
              (a n)
            have heq : ‖genSpecTrunc f N (a n) * x n
                  - f (a n) * x n‖ ^ 2
                = ‖genSpecTrunc f N (a n) - f (a n)‖ ^ 2
                  * ‖x n‖ ^ 2 := by
              rw [← sub_mul, norm_mul, mul_pow]
            rw [heq]
            have heq2 : ‖f (a n) * x n‖ ^ 2
                = ‖f (a n)‖ ^ 2 * ‖x n‖ ^ 2 := by
              rw [norm_mul, mul_pow]
            rw [heq2]
            exact mul_le_mul_of_nonneg_right hle
              (by positivity))
        have hkey : Tendsto
            (fun N => ‖genTruncIntegral (diagGenPVM a) hf N
              x - y‖ ^ 2) atTop
            (𝓝 (∑' _n : ℕ, (0 : ℝ))) :=
          htsum.congr (fun N => by
            rw [diagStone_norm_sq]
            apply tsum_congr
            intro n
            have hycoord : y n = f (a n) * x n := by
              rw [hy, diagBorelUnbounded_apply_coord]
            rw [genTruncIntegral_diag]
            simp only [lp.coeFn_sub, Pi.sub_apply,
              diagBorel_apply_coord, hycoord])
        simpa using hkey
      have hnorm : Tendsto
          (fun N => ‖genTruncIntegral (diagGenPVM a) hf N
            x - y‖) atTop (𝓝 0) := by
        have h := (Real.continuous_sqrt.tendsto 0).comp
          hnorm_sq
        simpa only [Function.comp_def, Real.sqrt_zero,
          Real.sqrt_sq_eq_abs, abs_norm] using h
      exact tendsto_iff_dist_tendsto_zero.mpr
        (hnorm.congr (fun N => (dist_eq_norm _ _).symm))
  refine LinearPMap.ext (Submodule.ext fun x =>
    hdom x) (fun {x} hx hx' => ?_)
  apply genUnboundedIntegral_apply_eq_of_tendsto
    (diagGenPVM a) hf hx
  have hxdiag : x ∈ (diagBorelUnbounded a f hf).domain :=
    (hdom x).mp hx
  have hmem : x ∈ (genUnboundedIntegral (diagGenPVM a)
      hf).domain := hx
  -- The truncation sequence converges to the diagonal
  -- value, by the `(←)` direction of `hdom` applied to
  -- the diagonal operator's own value.
  have hconv : Tendsto
      (fun N => genTruncIntegral (diagGenPVM a) hf N x)
      atTop (𝓝 (diagBorelUnbounded a f hf
        ⟨x, hxdiag⟩)) := by
    have h := (hdom x).mpr hxdiag
    obtain ⟨y, hy⟩ := h
    have hy_eq : y = diagBorelUnbounded a f hf
        ⟨x, hxdiag⟩ := by
      ext n
      have hcoord : Tendsto
          (fun N => genSpecTrunc f N (a n) * x n) atTop
          (𝓝 (y n)) := by
        have h2 := ((diagStoneCoord n).continuous.tendsto
          _).comp hy
        refine h2.congr (fun N => ?_)
        simp only [Function.comp_def, diagStoneCoord_apply]
        rw [genTruncIntegral_diag, diagBorel_apply_coord]
      have hlim : Tendsto
          (fun N => genSpecTrunc f N (a n) * x n) atTop
          (𝓝 (f (a n) * x n)) :=
        (genSpecTrunc_tendsto f (a n)).mul
          tendsto_const_nhds
      have h1 : y n = f (a n) * x n :=
        tendsto_nhds_unique hcoord hlim
      rw [h1, diagBorelUnbounded_apply_coord]
    rwa [hy_eq] at hy
  exact hconv

/-- At the diagonal seat `a n = n`, the identity function
is essentially unbounded with respect to `diagPVM a`. -/
theorem diagGenPVM_id_essentiallyUnbounded :
    (diagGenPVM fun n : ℕ => (n : ℝ)).EssentiallyUnbounded
      (fun u : ℝ => (u : ℂ)) := by
  intro C
  refine ⟨Set.Ioi (max C 0), measurableSet_Ioi, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt (max C 0)
    have hnorm : ‖(diagGenPVM fun n : ℕ => (n : ℝ)).proj
        (Set.Ioi (max C 0))‖ = 1 :=
      diagPVM_opNorm_eq_one_of_mem _ ⟨N, hN⟩
    intro hzero
    rw [hzero] at hnorm
    simp at hnorm
  · intro u hu
    simp only [Set.mem_Ioi] at hu
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (le_trans (le_max_right C 0) hu.le)]
    exact lt_of_le_of_lt (le_max_left C 0) hu

/-- **Concrete kills at the diagonal seat**: for
`a n = n` and `f = id`, the abstract integral
`∫ id d(diagPVM a) = diagStoneOp a` has no bounded
extension and a proper domain; while pointwise
unboundedness alone does not kill: at the constant seat
`a n = 0`, the same unbounded `id` integrates to the
**zero** operator, which has the bounded extension `0`. -/
theorem genUnboundedIntegral_diag_id_kills :
    (¬ ∃ B : DiagStoneH →L[ℂ] DiagStoneH,
      ∀ x : (genUnboundedIntegral
          (diagGenPVM fun n : ℕ => (n : ℝ))
          (Complex.measurable_ofReal.comp
            measurable_id)).domain, B x.1
        = genUnboundedIntegral
            (diagGenPVM fun n : ℕ => (n : ℝ))
            (Complex.measurable_ofReal.comp
              measurable_id) x)
    ∧ (genUnboundedIntegral
        (diagGenPVM fun n : ℕ => (n : ℝ))
        (Complex.measurable_ofReal.comp
          measurable_id)).domain ≠ ⊤
    ∧ ∃ B : DiagStoneH →L[ℂ] DiagStoneH,
        ∀ x : (genUnboundedIntegral
            (diagGenPVM fun _ : ℕ => (0 : ℝ))
            (Complex.measurable_ofReal.comp
              measurable_id)).domain, B x.1
          = genUnboundedIntegral
              (diagGenPVM fun _ : ℕ => (0 : ℝ))
              (Complex.measurable_ofReal.comp
                measurable_id) x := by
  refine ⟨?_, ?_, ?_⟩
  · exact genUnboundedIntegral_no_bounded_extension
      (diagGenPVM fun n : ℕ => (n : ℝ)) _
      diagGenPVM_id_essentiallyUnbounded
  · exact genUnboundedIntegral_domain_ne_top
      (diagGenPVM fun n : ℕ => (n : ℝ)) _
      diagGenPVM_id_essentiallyUnbounded
  · refine ⟨0, fun x => ?_⟩
    have hTx : genUnboundedIntegral
          (diagGenPVM fun _ : ℕ => (0 : ℝ))
          (Complex.measurable_ofReal.comp measurable_id)
          x = 0 :=
      genUnboundedIntegral_apply_eq_of_tendsto _ _ x.2
        (tendsto_const_nhds.congr (fun N => by
          ext n
          rw [genTruncIntegral_diag, diagBorel_apply_coord]
          have h0 : ‖(Complex.ofReal ∘ id) (0 : ℝ)‖
              ≤ (N : ℝ) := by simp
          have htrunc : genSpecTrunc
                (fun u : ℝ => (u : ℂ)) N (0 : ℝ) = 0 := by
            rw [genSpecTrunc_apply_of_le (by simp)]
            simp
          simp [htrunc]))
    rw [hTx]
    rfl

/-! ## The pin -/

/-- The unbounded spectral integral seat pin, assembled:
from the abstract PVM axioms alone, every Borel `f`
has an unbounded integral `∫ f dP` as a `LinearPMap`
whose domain is exactly `{x | ∫ ‖f‖² dμₓ < ∞}`, dense
and closed, with the exact norm identity, the adjoint
conjugating the symbol (self-adjoint for real `f`), both
composition laws (pushforward and product), the bounded
calculus recovered, and the kills: essential
unboundedness forbids a bounded extension and forces a
proper domain, with concrete diagonal instances.
NO CLAIM, dials 1/4: `P` is data here, no spectral
theorem producing `P` from a general self-adjoint
operator is claimed. -/
theorem unboundedSpectralIntegral_seat_pin (P : GenPVM H)
    {f : ℝ → ℂ} (hf : Measurable f) :
    (∀ x : H, x ∈ (genUnboundedIntegral P hf).domain
      ↔ Integrable (fun u => ‖f u‖ ^ 2)
          (P.scalarMeasure x))
    ∧ Dense ((genUnboundedIntegral P hf).domain : Set H)
    ∧ (genUnboundedIntegral P hf).IsClosed
    ∧ (∀ x : (genUnboundedIntegral P hf).domain,
        ‖genUnboundedIntegral P hf x‖ ^ 2
          = ∫ u, ‖f u‖ ^ 2 ∂(P.scalarMeasure x.1))
    ∧ (genUnboundedIntegral P hf)†
        = genUnboundedIntegral P
            (Complex.continuous_conj.measurable.comp hf)
    ∧ (∀ {g : ℝ → ℂ} (hg : Measurable g)
        (_hreal : ∀ u : ℝ, (starRingEnd ℂ) (g u) = g u),
        IsSelfAdjoint (genUnboundedIntegral P hg))
    ∧ (∀ {φ : ℝ → ℝ} {ψ : ℝ → ℂ} (hφ : Measurable φ)
        (hψ : Measurable ψ),
        genUnboundedIntegral (genPVMComp P hφ) hψ
          = genUnboundedIntegral P (hψ.comp hφ))
    ∧ (∀ {g : ℝ → ℂ} (hg : Measurable g) {x : H}
        (hxg : x ∈ (genUnboundedIntegral P hg).domain),
        (genUnboundedIntegral P hg ⟨x, hxg⟩
            ∈ (genUnboundedIntegral P hf).domain
          ↔ x ∈ (genUnboundedIntegral P
              (hf.mul hg)).domain)
        ∧ ∀ (hyf : genUnboundedIntegral P hg ⟨x, hxg⟩
            ∈ (genUnboundedIntegral P hf).domain)
          (hxfg : x ∈ (genUnboundedIntegral P
            (hf.mul hg)).domain),
          genUnboundedIntegral P (hf.mul hg) ⟨x, hxfg⟩
            = genUnboundedIntegral P hf
                ⟨genUnboundedIntegral P hg ⟨x, hxg⟩, hyf⟩)
    ∧ (∀ {C : ℝ} (hC : 0 ≤ C)
        (hb : ∀ u : ℝ, ‖f u‖ ≤ C),
        (genUnboundedIntegral P hf).domain = ⊤
        ∧ ∀ (x : H)
          (hx : x ∈ (genUnboundedIntegral P hf).domain),
          genUnboundedIntegral P hf ⟨x, hx⟩
            = genBorelIntegral P hf hC hb x)
    ∧ (P.EssentiallyUnbounded f →
        (¬ ∃ B : H →L[ℂ] H,
          ∀ x : (genUnboundedIntegral P hf).domain,
            B x.1 = genUnboundedIntegral P hf x)
        ∧ (genUnboundedIntegral P hf).domain ≠ ⊤)
    ∧ genUnboundedIntegral (diagGenPVM fun n : ℕ => (n : ℝ))
        (Complex.measurable_ofReal.comp measurable_id)
        = diagStoneOp (fun n : ℕ => (n : ℝ))
    ∧ (¬ ∃ B : DiagStoneH →L[ℂ] DiagStoneH,
        ∀ x : (genUnboundedIntegral
            (diagGenPVM fun n : ℕ => (n : ℝ))
            (Complex.measurable_ofReal.comp
              measurable_id)).domain, B x.1
          = genUnboundedIntegral
              (diagGenPVM fun n : ℕ => (n : ℝ))
              (Complex.measurable_ofReal.comp
                measurable_id) x) :=
  ⟨fun x => genUnboundedIntegral_mem_dom_iff_integrable
      P hf x,
    genUnboundedIntegral_dense_dom P hf,
    genUnboundedIntegral_isClosed P hf,
    fun x => genUnboundedIntegral_norm_sq_apply P hf x,
    genUnboundedIntegral_adjoint_eq P hf,
    fun hg hreal =>
      genUnboundedIntegral_isSelfAdjoint_of_real P hg
        hreal,
    fun hφ hψ => genUnboundedIntegral_comp P hφ hψ,
    fun hg x hxg => ⟨
      genUnboundedIntegral_mul_mem_dom_iff P hf hg hxg,
      fun hyf hxfg =>
        genUnboundedIntegral_mul_apply P hf hg hxg hyf
          hxfg⟩,
    fun hC hb => ⟨
      genUnboundedIntegral_domain_eq_top_of_bounded P hf
        hb,
      fun x hx =>
        genUnboundedIntegral_apply_eq_of_bounded P hf hC
          hb x hx⟩,
    fun hub => ⟨
      genUnboundedIntegral_no_bounded_extension P hf hub,
      genUnboundedIntegral_domain_ne_top P hf hub⟩,
    by
      have heq := genUnboundedIntegral_diag_eq
        (fun n : ℕ => (n : ℝ))
        (f := fun u : ℝ => (u : ℂ))
        (Complex.measurable_ofReal.comp measurable_id)
      rw [heq]
      exact diagBorelUnboundedReal_id _,
    genUnboundedIntegral_diag_id_kills.1⟩

end ThetLogos
