import ThetLogos.StoneSeatPin
import ThetLogos.L2TestSequenceSeatPin

/-!
# Stone / Weyl / essential self-adjointness at `ℓ²` smearing
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

The `ℓ²` test-sequence brick built `φ(f)`, `π(f)` for real
`f ∈ ℓ²(ℕ; ℝ)` on the finite-particle domain, symmetric,
with the CCR as literal compositions, and named its
frontier: complex essential self-adjointness at `ℓ²`
smearing, the Stone identification, and Weyl unitaries at
`ℓ²` smearing. The Stone brick closed exactly that
frontier at finite-support smearing, via analytic vectors
on the finite-support core plus deficiency indices, packaged
as `StoneGroupData`. This brick closes the `ℓ²` frontier
by the same route, one level up: finite-particle vectors
are analytic for `φ(f)` and `π(f)` at every real `ℓ²` `f`,
because the sector estimates
`‖φ(f)x‖, ‖π(f)x‖ ≤ 2√(M+1)‖f‖‖x‖` on the sector
`SupportedLE M` iterate to
`∑ₙ rⁿ‖φ(f)ⁿx‖/n! < ∞` for every `r`. The exponential
series `U(t)x = ∑ₙ tⁿ(iφ(f))ⁿx/n!` on the finite-particle
domain preserves inner products (antidiagonal coefficient
cancellation, symmetry only), extends by density to a
strongly continuous one-parameter unitary group on the
whole complex occupation space, and likewise
`V(t)x = ∑ₙ tⁿ(iπ(f))ⁿx/n!`. Feeding this group into the
Stone brick's `StoneGroupData` machinery gives, at `ℓ²`
smearing: essential self-adjointness
`closure φ(f) = φ(f)†` and `closure π(f) = π(f)†` on the
finite-particle domain, the closures self-adjoint, the
finite-particle domain a core of both closures, the Stone
identification in generator form (differentiability of
`t ↦ U(t)y` at `0` iff `y ∈ D(closure φ(f))`, derivative
`i·closure φ(f)` there, group preserves the closure domain
and commutes with the closure), and the Weyl unitaries
`U(f) := U(1)`, `V(f) := V(1)` at `ℓ²` smearing with
their exponential series on finite-particle vectors.

The generic step is isolated as `AnalyticStoneData`: a
densely defined symmetric operator whose domain vectors
are analytic at every radius carries a Stone group by the
series route. No quoted Stone theorem and no unbounded
functional calculus is smuggled in; the identification is
in generator/series form, exactly as at finite support.

Kills at full volume: `ℓ²` smearing does not tame the
operators — for `f ≠ 0` in `ℓ²`, `φ(f)` and `π(f)` remain
unbounded on the finite-particle domain with no bounded
everywhere-defined extension, so these unitaries are still
not formed by the bounded-operator exponential; the
finite-particle domain is still proper, and the
finite-support core is still not preserved by `ℓ²`
smearing (`φ(geomTest)Ω` lies outside it), so the
finite-particle domain, not the core, is the domain that
carries the `ℓ²` operators and their analytic vectors.

FENCE ON ITS FACE: real `ℓ²` test sequences at the
complexified completed occupation seat only, operators on
the finite-particle domain, Stone identification in
generator/series form. No literal unbounded-operator
exponential or spectral functional calculus is claimed,
because Mathlib has none at this pin — that remains
frontier as a *form*, not as a gap in the identification.
No cross Weyl relation `U(f)V(g) = e^{-i⟨f,g⟩}V(g)U(f)`
or additivity in the test sequence is claimed here, no
strictness of the finite-particle domain inside the
closure domains is claimed, no OS bundle inhabited, no
continuum spacetime field, no represented-theory mass
gap, NOT continuum QFT/Yang--Mills/Clay. Euclidean
covariance (E1) stands.
FRONTIER: literal unbounded functional calculus /
spectral theorem form of `exp(i·closure φ(f))`, cross
Weyl relation and test-sequence additivity at `ℓ²`
smearing, strictness of the finite-particle domain inside
the closure domains, OS bundle / continuum represented
field.
-/
open Filter Topology
open scoped LinearPMap ENNReal

namespace ThetLogos

/-! ## Analytic vectors carry a Stone group

A densely defined symmetric operator all of whose domain
vectors are analytic at every radius: the exponential
series on the domain is isometric, extends to a strongly
continuous unitary group, and is a `StoneGroupData`. -/

/-- Data for the analytic-vector Stone construction: a
densely defined symmetric operator `T` preserving its
domain (via `coreEnd`), every domain vector analytic at
every radius. -/
structure AnalyticStoneData (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] where
  /-- The symmetric operator. -/
  T : E →ₗ.[ℂ] E
  /-- `T` as an endomorphism of its domain. -/
  coreEnd : T.domain →ₗ[ℂ] T.domain
  coreEnd_coe : ∀ x : T.domain,
    ((coreEnd x : T.domain) : E) = T x
  dense_domain : Dense (T.domain : Set E)
  symmetric : T.IsFormalAdjoint T
  analytic : ∀ (r : ℝ) (x : T.domain),
    Summable fun n : ℕ => |r| ^ n
      * ‖(((coreEnd ^ n) x : T.domain) : E)‖
      / (Nat.factorial n : ℝ)

namespace AnalyticStoneData

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]
  (D : AnalyticStoneData E)

/-- The `n`-th term of the exponential series
`∑ₙ tⁿ (iT)ⁿx / n!` on the domain. -/
noncomputable def term (t : ℝ) (x : D.T.domain)
    (n : ℕ) : E :=
  ((t : ℂ) ^ n * ((Nat.factorial n : ℂ))⁻¹)
    • (Complex.I ^ n
      • (((D.coreEnd ^ n) x : D.T.domain) : E))

theorem term_eq_smul (t : ℝ) (x : D.T.domain)
    (n : ℕ) :
    D.term t x n
      = (((t : ℂ) ^ n * ((Nat.factorial n : ℂ))⁻¹)
          * Complex.I ^ n)
        • (((D.coreEnd ^ n) x : D.T.domain) : E) := by
  rw [term, smul_smul]

theorem norm_term (t : ℝ) (x : D.T.domain) (n : ℕ) :
    ‖D.term t x n‖ = |t| ^ n
      * ‖(((D.coreEnd ^ n) x : D.T.domain) : E)‖
      / (Nat.factorial n : ℝ) := by
  rw [term, norm_smul, norm_smul]
  simp only [norm_mul, norm_pow, norm_inv,
    Complex.norm_I, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs, one_pow,
    one_mul]
  rw [div_eq_mul_inv]
  ring

theorem summable_norm_term (t : ℝ) (x : D.T.domain) :
    Summable fun n : ℕ => ‖D.term t x n‖ := by
  refine (D.analytic t x).congr fun n => ?_
  rw [D.norm_term]

theorem summable_term (t : ℝ) (x : D.T.domain) :
    Summable (D.term t x) :=
  Summable.of_norm (D.summable_norm_term t x)

/-- The exponential series on the domain, as a linear map
into the completed space. -/
noncomputable def seriesMap (t : ℝ) :
    D.T.domain →ₗ[ℂ] E where
  toFun x := ∑' n, D.term t x n
  map_add' x y := by
    rw [← Summable.tsum_add (D.summable_term t x)
      (D.summable_term t y)]
    apply tsum_congr
    intro n
    have h : (D.coreEnd ^ n) (x + y)
        = (D.coreEnd ^ n) x + (D.coreEnd ^ n) y :=
      map_add _ _ _
    rw [term, term, term, h]
    simp only [Submodule.coe_add, smul_add]
  map_smul' r x := by
    simp only [RingHom.id_apply]
    rw [← (D.summable_term t x).tsum_const_smul r]
    apply tsum_congr
    intro n
    have h : (D.coreEnd ^ n) (r • x)
        = r • (D.coreEnd ^ n) x :=
      map_smul _ _ _
    rw [term, term, h]
    simp only [Submodule.coe_smul]
    module

theorem seriesMap_apply (t : ℝ) (x : D.T.domain) :
    D.seriesMap t x = ∑' n, D.term t x n :=
  rfl

/-- Symmetry moves powers across the inner product. -/
theorem inner_pow (m n : ℕ) (x y : D.T.domain) :
    inner ℂ (((D.coreEnd ^ m) x : D.T.domain) : E)
        (((D.coreEnd ^ n) y : D.T.domain) : E)
      = inner ℂ x.1
          (((D.coreEnd ^ (m + n)) y : D.T.domain) : E) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    have hstep : ((D.coreEnd ^ (m + 1)) x : D.T.domain)
        = D.coreEnd ((D.coreEnd ^ m) x) := by
      rw [pow_succ', Module.End.mul_apply]
    have hsym := D.symmetric ((D.coreEnd ^ m) x)
      ((D.coreEnd ^ n) y)
    rw [← D.coreEnd_coe ((D.coreEnd ^ m) x),
      ← D.coreEnd_coe ((D.coreEnd ^ n) y)] at hsym
    have hpow : D.coreEnd ((D.coreEnd ^ n) y)
        = (D.coreEnd ^ (n + 1)) y := by
      rw [pow_succ', Module.End.mul_apply]
    rw [hpow] at hsym
    rw [hstep, hsym, ih (n + 1),
      show m + (n + 1) = m + 1 + n from by omega]

/-- Inner product of two series terms, coefficients
factored for antidiagonal grouping. -/
theorem inner_term (s t : ℝ) (x y : D.T.domain)
    (m n : ℕ) :
    inner ℂ (D.term s x m) (D.term t y n)
      = ((-1 : ℂ) ^ m * (s : ℂ) ^ m * (t : ℂ) ^ n
          / ((Nat.factorial m : ℂ)
            * (Nat.factorial n : ℂ)))
        * (Complex.I ^ (m + n)
          * inner ℂ x.1
              (((D.coreEnd ^ (m + n)) y : D.T.domain)
                : E)) := by
  rw [D.term_eq_smul, D.term_eq_smul, inner_smul_left,
    inner_smul_right, D.inner_pow]
  have hconj : (starRingEnd ℂ)
        (((s : ℂ) ^ m * ((Nat.factorial m : ℂ))⁻¹)
          * Complex.I ^ m)
      = ((s : ℂ) ^ m * ((Nat.factorial m : ℂ))⁻¹)
          * (-Complex.I) ^ m := by
    simp only [map_mul, map_pow, map_inv₀,
      Complex.conj_ofReal, Complex.conj_natCast,
      Complex.conj_I]
  rw [hconj]
  have hneg : (-Complex.I) ^ m
      = (-1 : ℂ) ^ m * Complex.I ^ m := by
    rw [← mul_pow]
    congr 1
    ring
  rw [hneg, pow_add]
  have hm : ((Nat.factorial m : ℂ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hn : ((Nat.factorial n : ℂ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp
  ring

/-- Binomial coefficient identity on the antidiagonal:
`∑_{m+n=k} sᵐtⁿ/(m!n!) = (s+t)ᵏ/k!`. -/
theorem antidiagonal_binom_coeff (s t : ℝ) (k : ℕ) :
    ∑ p ∈ Finset.antidiagonal k,
        (s : ℂ) ^ p.1 * (t : ℂ) ^ p.2
          / ((Nat.factorial p.1 : ℂ)
            * (Nat.factorial p.2 : ℂ))
      = ((s + t : ℝ) : ℂ) ^ k / (Nat.factorial k : ℂ) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun m n => (s : ℂ) ^ m * (t : ℂ) ^ n
      / ((Nat.factorial m : ℂ)
        * (Nat.factorial n : ℂ)))]
  have hterm : ∀ m ∈ Finset.range (k + 1),
      (s : ℂ) ^ m * (t : ℂ) ^ (k - m)
          / ((Nat.factorial m : ℂ)
            * (Nat.factorial (k - m) : ℂ))
        = ((Nat.factorial k : ℂ))⁻¹
            * ((k.choose m : ℂ)
              * ((s : ℂ) ^ m * (t : ℂ) ^ (k - m))) := by
    intro m hm
    have hmk : m ≤ k := Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hm)
    have hfact : (k.choose m : ℂ)
          * (Nat.factorial m : ℂ)
          * (Nat.factorial (k - m) : ℂ)
        = (Nat.factorial k : ℂ) := by
      exact_mod_cast
        Nat.choose_mul_factorial_mul_factorial hmk
    have hne : ((Nat.factorial m : ℂ)
        * (Nat.factorial (k - m) : ℂ)) ≠ 0 :=
      mul_ne_zero
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
        (Nat.cast_ne_zero.mpr
          (Nat.factorial_ne_zero (k - m)))
    rw [div_eq_iff hne]
    have hkne : ((Nat.factorial k : ℂ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp
    linear_combination
      (-((s : ℂ) ^ m * (t : ℂ) ^ (k - m))) * hfact
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum : ∑ m ∈ Finset.range (k + 1),
        (k.choose m : ℂ)
          * ((s : ℂ) ^ m * (t : ℂ) ^ (k - m))
      = ((s + t : ℝ) : ℂ) ^ k := by
    rw [Complex.ofReal_add, add_pow]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [hsum, div_eq_mul_inv, mul_comm]

omit [CompleteSpace E] in
/-- Inner product against a series on the right,
generic Hilbert space form. -/
theorem inner_tsum_right_gen {v : E} {f : ℕ → E}
    (hf : Summable f) :
    inner ℂ v (∑' n, f n)
      = ∑' n, inner ℂ v (f n) := by
  have h := (innerSL ℂ v).map_tsum hf
  simpa [innerSL_apply_apply] using h

omit [CompleteSpace E] in
/-- Inner product against a series on the left,
generic Hilbert space form. -/
theorem inner_tsum_left_gen {v : E} {f : ℕ → E}
    (hf : Summable f) :
    inner ℂ (∑' n, f n) v
      = ∑' n, inner ℂ (f n) v := by
  have h1 : inner ℂ (∑' n, f n) v
      = (starRingEnd ℂ) (inner ℂ v (∑' n, f n)) := by
    rw [← inner_conj_symm]
  rw [h1, inner_tsum_right_gen hf, Complex.conj_tsum]
  apply tsum_congr
  intro n
  rw [← inner_conj_symm]
  simp

/-- Inner product of two exponential series, grouped by
total degree on the antidiagonal. -/
theorem inner_seriesMap_seriesMap (s t : ℝ)
    (x y : D.T.domain) :
    inner ℂ (D.seriesMap s x) (D.seriesMap t y)
      = ∑' k : ℕ,
          (∑ p ∈ Finset.antidiagonal k,
              (-1 : ℂ) ^ p.1 * (s : ℂ) ^ p.1
                * (t : ℂ) ^ p.2
                / ((Nat.factorial p.1 : ℂ)
                  * (Nat.factorial p.2 : ℂ)))
            * (Complex.I ^ k
              * inner ℂ x.1
                  (((D.coreEnd ^ k) y : D.T.domain)
                    : E)) := by
  set F : ℕ × ℕ → ℂ := fun p =>
    inner ℂ (D.term s x p.1) (D.term t y p.2) with hF
  have hsummF : Summable F := by
    apply Summable.of_norm_bounded
      (g := fun p : ℕ × ℕ =>
        ‖D.term s x p.1‖ * ‖D.term t y p.2‖)
    · exact Summable.mul_of_nonneg
        (f := fun n => ‖D.term s x n‖)
        (g := fun n => ‖D.term t y n‖)
        (D.summable_norm_term s x)
        (D.summable_norm_term t y)
        (fun n => norm_nonneg _) (fun n => norm_nonneg _)
    · intro p
      exact norm_inner_le_norm _ _
  have hexpand : inner ℂ (D.seriesMap s x)
        (D.seriesMap t y)
      = ∑' p : ℕ × ℕ, F p := by
    rw [D.seriesMap_apply, D.seriesMap_apply,
      inner_tsum_left_gen (D.summable_term s x)]
    have hcong : (∑' m, inner ℂ (D.term s x m)
          (∑' n, D.term t y n))
        = ∑' m, ∑' n, F (m, n) := by
      apply tsum_congr
      intro m
      rw [inner_tsum_right_gen (D.summable_term t y)]
    rw [hcong, ← hsummF.tsum_prod'
      (fun m => by
        apply Summable.of_norm_bounded
          (g := fun n =>
            ‖D.term s x m‖ * ‖D.term t y n‖)
        · exact (D.summable_norm_term t y).mul_left _
        · intro n
          exact norm_inner_le_norm _ _)]
  rw [hexpand,
    ← Equiv.tsum_eq
        Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd F]
  have hsigma := Summable.tsum_sigma'
    (fun k => Summable.of_finite)
    (hsummF.comp_injective
      (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd).injective)
  rw [show (∑' c : (n : ℕ) × ↥(Finset.antidiagonal n),
        F (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd c))
      = ∑' k, ∑' q : ↥(Finset.antidiagonal k),
          F (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd ⟨k, q⟩)
      from hsigma]
  apply tsum_congr
  intro k
  rw [tsum_fintype]
  have hattach : (∑ b : ↥(Finset.antidiagonal k),
        F (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
          ⟨k, b⟩))
      = ∑ p ∈ Finset.antidiagonal k, F p :=
    Finset.sum_attach _ _
  rw [hattach, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hpk : p.1 + p.2 = k :=
    Finset.mem_antidiagonal.mp hp
  show F p = _
  rw [hF]
  simp only
  rw [D.inner_term, hpk]

/-- The exponential series preserves inner products on
the domain: antidiagonal cancellation. -/
theorem inner_seriesMap (t : ℝ) (x y : D.T.domain) :
    inner ℂ (D.seriesMap t x) (D.seriesMap t y)
      = inner ℂ x.1 y.1 := by
  rw [D.inner_seriesMap_seriesMap]
  have hgroup : ∀ k : ℕ,
      (∑ p ∈ Finset.antidiagonal k,
          (-1 : ℂ) ^ p.1 * (t : ℂ) ^ p.1
            * (t : ℂ) ^ p.2
            / ((Nat.factorial p.1 : ℂ)
              * (Nat.factorial p.2 : ℂ)))
        * (Complex.I ^ k
          * inner ℂ x.1
              (((D.coreEnd ^ k) y : D.T.domain) : E))
      = if k = 0 then inner ℂ x.1 y.1 else 0 := by
    intro k
    have hcoeff : (∑ p ∈ Finset.antidiagonal k,
          (-1 : ℂ) ^ p.1 * (t : ℂ) ^ p.1
            * (t : ℂ) ^ p.2
            / ((Nat.factorial p.1 : ℂ)
              * (Nat.factorial p.2 : ℂ)))
        = (t : ℂ) ^ k
          * (if k = 0 then 1 else 0) := by
      rw [← antidiagonal_weyl_coeff k, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      have hpk : p.1 + p.2 = k :=
        Finset.mem_antidiagonal.mp hp
      rw [← hpk, pow_add]
      ring
    rw [hcoeff]
    by_cases hk : k = 0
    · subst hk
      simp
    · simp [hk]
  rw [tsum_congr hgroup, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [hk]

theorem norm_seriesMap (t : ℝ) (x : D.T.domain) :
    ‖D.seriesMap t x‖ = ‖x.1‖ := by
  have h := D.inner_seriesMap t x x
  have h1 : ((‖D.seriesMap t x‖ ^ 2 : ℝ) : ℂ)
      = ((‖x.1‖ ^ 2 : ℝ) : ℂ) := by
    have e1 := inner_self_eq_norm_sq_to_K
      (𝕜 := ℂ) (D.seriesMap t x)
    have e2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x.1
    rw [h] at e1
    rw [Complex.ofReal_pow, Complex.ofReal_pow]
    exact e1.symm.trans e2
  have hsq : ‖D.seriesMap t x‖ ^ 2 = ‖x.1‖ ^ 2 := by
    exact_mod_cast h1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · have hnn1 := norm_nonneg (D.seriesMap t x)
    have hnn2 := norm_nonneg x.1
    linarith

theorem denseRange_subtype :
    DenseRange (D.T.domain.subtype :
      D.T.domain → E) := by
  rw [DenseRange, Submodule.coe_subtype,
    Subtype.range_coe_subtype]
  exact D.dense_domain

/-- The exponential series extended by density to a
linear isometry of the whole space. -/
noncomputable def unitary (t : ℝ) : E →ₗᵢ[ℂ] E :=
  (D.seriesMap t).extendOfIsometry
    (e := D.T.domain.subtype) D.denseRange_subtype
    (fun x => D.norm_seriesMap t x)

theorem unitary_apply_domain (t : ℝ) (x : D.T.domain) :
    D.unitary t x.1 = D.seriesMap t x :=
  LinearMap.extendOfIsometry_eq _ _ _ x

/-- The one-parameter group as continuous linear maps. -/
noncomputable def U (t : ℝ) : E →L[ℂ] E :=
  (D.unitary t).toContinuousLinearMap

theorem U_apply_domain (t : ℝ) (x : D.T.domain) :
    D.U t x.1 = D.seriesMap t x :=
  D.unitary_apply_domain t x

theorem U_apply (t : ℝ) (u : E) :
    D.U t u = D.unitary t u :=
  rfl

theorem norm_U (t : ℝ) (u : E) :
    ‖D.U t u‖ = ‖u‖ :=
  LinearIsometry.norm_map _ u

theorem seriesMap_zero (x : D.T.domain) :
    D.seriesMap 0 x = x.1 := by
  rw [D.seriesMap_apply, tsum_eq_single 0]
  · simp [term]
  · intro n hn
    simp [term, hn]

theorem U_zero (u : E) : D.U 0 u = u := by
  have heq := D.denseRange_subtype.equalizer
    (g := fun u => D.U 0 u) (h := fun u => u)
    (D.U 0).continuous continuous_id
    (by
      funext x
      simp only [Function.comp_apply,
        Submodule.coe_subtype]
      rw [D.U_apply_domain, D.seriesMap_zero])
  exact congrFun heq u

/-- Adjoint relation on the domain, termwise. -/
theorem inner_seriesMap_adjoint (t : ℝ)
    (x y : D.T.domain) :
    inner ℂ (D.seriesMap t x) y.1
      = inner ℂ x.1 (D.seriesMap (-t) y) := by
  rw [D.seriesMap_apply, D.seriesMap_apply,
    inner_tsum_left_gen (D.summable_term t x),
    inner_tsum_right_gen (D.summable_term (-t) y)]
  apply tsum_congr
  intro n
  rw [D.term_eq_smul, D.term_eq_smul, inner_smul_left,
    inner_smul_right]
  have hpow : inner ℂ
        (((D.coreEnd ^ n) x : D.T.domain) : E) y.1
      = inner ℂ x.1
          (((D.coreEnd ^ n) y : D.T.domain) : E) := by
    have h := D.inner_pow n 0 x y
    simpa using h
  rw [hpow]
  have hconj : (starRingEnd ℂ)
        (((t : ℂ) ^ n * ((Nat.factorial n : ℂ))⁻¹)
          * Complex.I ^ n)
      = (((-t : ℝ) : ℂ) ^ n
          * ((Nat.factorial n : ℂ))⁻¹)
          * Complex.I ^ n := by
    simp only [map_mul, map_pow, map_inv₀,
      Complex.conj_ofReal, Complex.conj_natCast,
      Complex.conj_I]
    have h1 : (-Complex.I) ^ n
        = (-1 : ℂ) ^ n * Complex.I ^ n := by
      rw [← mul_pow]
      congr 1
      ring
    rw [h1, show ((-t : ℝ) : ℂ) = -(t : ℂ) by
      push_cast; ring, neg_pow]
    ring
  rw [hconj]

theorem U_adjoint_inner (t : ℝ) (u v : E) :
    inner ℂ (D.U t u) v = inner ℂ u (D.U (-t) v) := by
  have step1 : ∀ y : D.T.domain, ∀ u : E,
      inner ℂ (D.U t u) y.1
        = inner ℂ u (D.U (-t) y.1) := by
    intro y
    have heq := D.denseRange_subtype.equalizer
      (g := fun u => inner ℂ (D.U t u) y.1)
      (h := fun u => inner ℂ u (D.U (-t) y.1))
      (by fun_prop) (by fun_prop)
      (by
        funext x
        simp only [Function.comp_apply,
          Submodule.coe_subtype]
        rw [D.U_apply_domain, D.U_apply_domain]
        exact D.inner_seriesMap_adjoint t x y)
    intro u
    exact congrFun heq u
  have heq := D.denseRange_subtype.equalizer
    (g := fun v => inner ℂ (D.U t u) v)
    (h := fun v => inner ℂ u (D.U (-t) v))
    (by fun_prop) (by fun_prop)
    (by
      funext y
      simp only [Function.comp_apply,
        Submodule.coe_subtype]
      exact step1 y u)
  exact congrFun heq v

/-- Group law on the domain, by pairing against domain
vectors and antidiagonal grouping. -/
theorem U_add_domain (s t : ℝ) (x : D.T.domain) :
    D.U (s + t) x.1 = D.U s (D.U t x.1) := by
  have hpair : ∀ y : D.T.domain,
      inner ℂ y.1 (D.U (s + t) x.1)
        = inner ℂ y.1 (D.U s (D.U t x.1)) := by
    intro y
    have hright : inner ℂ y.1 (D.U s (D.U t x.1))
        = inner ℂ (D.seriesMap (-s) y)
            (D.seriesMap t x) := by
      have h := D.U_adjoint_inner (-s) y.1 (D.U t x.1)
      rw [neg_neg] at h
      rw [← h, D.U_apply_domain, D.U_apply_domain]
    rw [hright, D.U_apply_domain,
      D.inner_seriesMap_seriesMap]
    rw [D.seriesMap_apply,
      inner_tsum_right_gen (D.summable_term (s + t) x)]
    apply tsum_congr
    intro k
    have hcoeff : (∑ p ∈ Finset.antidiagonal k,
          (-1 : ℂ) ^ p.1 * ((-s : ℝ) : ℂ) ^ p.1
            * (t : ℂ) ^ p.2
            / ((Nat.factorial p.1 : ℂ)
              * (Nat.factorial p.2 : ℂ)))
        = ((s + t : ℝ) : ℂ) ^ k
            / (Nat.factorial k : ℂ) := by
      rw [← antidiagonal_binom_coeff s t k]
      apply Finset.sum_congr rfl
      intro p _
      have h1 : (-1 : ℂ) ^ p.1 * ((-s : ℝ) : ℂ) ^ p.1
          = (s : ℂ) ^ p.1 := by
        rw [show ((-s : ℝ) : ℂ) = -(s : ℂ) by
          push_cast; ring, ← mul_pow]
        congr 1
        ring
      rw [h1]
    rw [hcoeff, D.term_eq_smul, inner_smul_right]
    rw [div_eq_mul_inv]
    ring
  have hdiff : ∀ y : D.T.domain,
      inner ℂ y.1
          (D.U (s + t) x.1 - D.U s (D.U t x.1)) = 0 := by
    intro y
    rw [inner_sub_right, hpair y, sub_self]
  have heq := D.denseRange_subtype.equalizer
    (g := fun v => inner ℂ v
      (D.U (s + t) x.1 - D.U s (D.U t x.1)))
    (h := fun _ => (0 : ℂ))
    (by fun_prop) continuous_const
    (by
      funext y
      simp only [Function.comp_apply,
        Submodule.coe_subtype]
      exact hdiff y)
  have hself := congrFun heq
    (D.U (s + t) x.1 - D.U s (D.U t x.1))
  have hzero : D.U (s + t) x.1 - D.U s (D.U t x.1) = 0 :=
    (inner_self_eq_zero (𝕜 := ℂ)).mp hself
  exact sub_eq_zero.mp hzero

theorem U_add (s t : ℝ) (u : E) :
    D.U (s + t) u = D.U s (D.U t u) := by
  have heq := D.denseRange_subtype.equalizer
    (g := fun u => D.U (s + t) u)
    (h := fun u => D.U s (D.U t u))
    (D.U (s + t)).continuous
    ((D.U s).continuous.comp (D.U t).continuous)
    (by
      funext x
      simp only [Function.comp_apply,
        Submodule.coe_subtype]
      exact D.U_add_domain s t x)
  exact congrFun heq u

/-- Strong continuity on domain vectors: dominated
convergence of the exponential series. -/
theorem continuous_U_domain (x : D.T.domain) :
    Continuous fun t : ℝ => D.U t x.1 := by
  rw [continuous_iff_continuousAt]
  intro t0
  have hfun : (fun t : ℝ => D.U t x.1)
      = fun t : ℝ => ∑' n, D.term t x n := by
    funext t
    rw [D.U_apply_domain, D.seriesMap_apply]
  rw [hfun]
  apply tendsto_tsum_of_dominated_convergence
    (bound := fun n : ℕ => (|t0| + 1) ^ n
      * ‖(((D.coreEnd ^ n) x : D.T.domain) : E)‖
      / (Nat.factorial n : ℝ))
  · refine (D.analytic (|t0| + 1) x).congr fun n => ?_
    rw [abs_of_nonneg (by positivity)]
  · intro n
    apply Continuous.tendsto
    unfold term
    fun_prop
  · filter_upwards [Metric.ball_mem_nhds t0
        (show (0 : ℝ) < 1 by norm_num)] with t ht n
    rw [D.norm_term]
    have htbound : |t| ≤ |t0| + 1 := by
      have hdist : dist t t0 < 1 := ht
      rw [dist_eq_norm, Real.norm_eq_abs] at hdist
      have h1 : |t| ≤ |t0| + |t - t0| := by
        calc |t| = |t0 + (t - t0)| := by ring_nf
          _ ≤ |t0| + |t - t0| := abs_add_le _ _
      linarith
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    apply mul_le_mul_of_nonneg_right _
      (norm_nonneg _)
    exact pow_le_pow_left₀ (abs_nonneg t) htbound n

/-- Strong continuity on the whole space, by density and
unitarity. -/
theorem continuous_U (u : E) :
    Continuous fun t : ℝ => D.U t u := by
  rw [Metric.continuous_iff]
  intro t0 ε hε
  obtain ⟨y, hy_mem, hy_dist⟩ :=
    Metric.mem_closure_iff.mp
      (D.dense_domain u) (ε / 3) (by linarith)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuous_iff.mp
    (D.continuous_U_domain ⟨y, hy_mem⟩) t0 (ε / 3)
    (by linarith)
  refine ⟨δ, hδpos, fun t ht => ?_⟩
  have hdist_y : dist u y < ε / 3 := hy_dist
  have h1 : dist (D.U t u) (D.U t y) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub, D.norm_U,
      ← dist_eq_norm]
    exact hdist_y
  have h2 : dist (D.U t y) (D.U t0 y) < ε / 3 :=
    hδ t ht
  have h3 : dist (D.U t0 y) (D.U t0 u) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub, D.norm_U,
      ← dist_eq_norm, dist_comm]
    exact hdist_y
  have htri := dist_triangle (D.U t u) (D.U t y)
    (D.U t0 u)
  have htri2 := dist_triangle (D.U t y) (D.U t0 y)
    (D.U t0 u)
  linarith

/-- Generator derivative on domain vectors at `0`:
termwise differentiation of the exponential series by
dominated convergence of the slope series. -/
theorem deriv_zero_domain (x : D.T.domain) :
    HasDerivAt (fun t : ℝ => D.U t x.1)
      (Complex.I • D.T x) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope : ∀ t : ℝ, t ≠ 0 →
      slope (fun t : ℝ => D.U t x.1) 0 t
        = ∑' n : ℕ,
            (((t : ℂ) ^ n
                * ((Nat.factorial (n + 1) : ℂ))⁻¹)
              * Complex.I ^ (n + 1))
              • (((D.coreEnd ^ (n + 1)) x
                  : D.T.domain) : E) := by
    intro t ht
    rw [slope, D.U_apply_domain, D.U_zero,
      D.seriesMap_apply,
      (D.summable_term t x).tsum_eq_zero_add]
    have hterm0 : D.term t x 0 = x.1 := by
      simp [term]
    rw [hterm0, vsub_eq_sub, add_sub_cancel_left,
      sub_zero]
    have hsumm : Summable fun n : ℕ =>
        D.term t x (n + 1) :=
      (summable_nat_add_iff 1).mpr (D.summable_term t x)
    rw [← hsumm.tsum_const_smul (t⁻¹ : ℝ)]
    apply tsum_congr
    intro n
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ),
      D.term_eq_smul, smul_smul]
    congr 1
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    push_cast
    rw [pow_succ (t : ℂ) n]
    have hinv : (t : ℂ)⁻¹ * (t : ℂ) = 1 :=
      inv_mul_cancel₀ ht'
    linear_combination
      ((t : ℂ) ^ n * ((Nat.factorial (n + 1) : ℂ))⁻¹
        * Complex.I ^ (n + 1)) * hinv
  have hlim : Tendsto
      (fun t : ℝ => ∑' n : ℕ,
        (((t : ℂ) ^ n
            * ((Nat.factorial (n + 1) : ℂ))⁻¹)
          * Complex.I ^ (n + 1))
          • (((D.coreEnd ^ (n + 1)) x
              : D.T.domain) : E))
      (𝓝[≠] 0) (𝓝 (Complex.I • D.T x)) := by
    have htarget : Complex.I • D.T x
        = ∑' n : ℕ,
            ((((0 : ℝ) : ℂ) ^ n
                * ((Nat.factorial (n + 1) : ℂ))⁻¹)
              * Complex.I ^ (n + 1))
              • (((D.coreEnd ^ (n + 1)) x
                  : D.T.domain) : E) := by
      rw [tsum_eq_single 0]
      · simp [← D.coreEnd_coe]
      · intro n hn
        simp [hn]
    rw [htarget]
    apply tendsto_tsum_of_dominated_convergence
      (bound := fun n : ℕ =>
        ‖(((D.coreEnd ^ (n + 1)) x : D.T.domain)
            : E)‖
          / (Nat.factorial (n + 1) : ℝ))
    · have h := D.analytic 1 x
      rw [← summable_nat_add_iff 1] at h
      refine h.congr fun n => ?_
      simp
    · intro n
      have hcont : Continuous fun t : ℝ =>
          (((t : ℂ) ^ n
              * ((Nat.factorial (n + 1) : ℂ))⁻¹)
            * Complex.I ^ (n + 1))
            • (((D.coreEnd ^ (n + 1)) x
                : D.T.domain) : E) := by
        fun_prop
      exact (hcont.tendsto 0).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
          (Metric.ball_mem_nhds (0 : ℝ)
            (show (0 : ℝ) < 1 by norm_num))]
        with t ht n
      have htbound : |t| ≤ 1 := by
        have hdist : dist t 0 < 1 := ht
        rw [dist_zero_right, Real.norm_eq_abs] at hdist
        exact hdist.le
      rw [norm_smul]
      have hcoeff : ‖(((t : ℂ) ^ n
              * ((Nat.factorial (n + 1) : ℂ))⁻¹)
            * Complex.I ^ (n + 1))‖
          = |t| ^ n / (Nat.factorial (n + 1) : ℝ) := by
        simp only [norm_mul, norm_pow, norm_inv,
          Complex.norm_I, Complex.norm_natCast,
          Complex.norm_real, Real.norm_eq_abs, one_pow,
          mul_one]
        rw [div_eq_mul_inv]
      rw [hcoeff, div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc |t| ^ n
            * ‖(((D.coreEnd ^ (n + 1)) x
                : D.T.domain) : E)‖
          ≤ 1 * ‖(((D.coreEnd ^ (n + 1)) x
                : D.T.domain) : E)‖ :=
            mul_le_mul_of_nonneg_right
              (pow_le_one₀ (abs_nonneg t) htbound)
              (norm_nonneg _)
        _ = ‖(((D.coreEnd ^ (n + 1)) x
                : D.T.domain) : E)‖ := one_mul _
  refine Tendsto.congr' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hslope t ht).symm

/-- The analytic-vector construction is a Stone group
in the Stone brick's sense. -/
noncomputable def toStoneGroupData :
    StoneGroupData E where
  T := D.T
  coreEnd := D.coreEnd
  coreEnd_coe := D.coreEnd_coe
  U := D.U
  dense_domain := D.dense_domain
  symmetric := D.symmetric
  norm_U := D.norm_U
  U_zero := D.U_zero
  U_add := D.U_add
  U_adjoint_inner := D.U_adjoint_inner
  continuous_U := D.continuous_U
  deriv_zero_core := D.deriv_zero_domain
  series := fun t x => by
    rw [D.U_apply_domain, D.seriesMap_apply]
    apply tsum_congr
    intro n
    rfl
  series_summable_norm := fun t x => by
    refine (D.summable_norm_term t x).congr fun n => ?_
    rfl

theorem toStoneGroupData_T :
    D.toStoneGroupData.T = D.T :=
  rfl

theorem toStoneGroupData_U (t : ℝ) :
    D.toStoneGroupData.U t = D.U t :=
  rfl

end AnalyticStoneData

/-! ## Finite-particle vectors are analytic at `ℓ²`
smearing

Sector estimates iterate: each application of `φ(f)` or
`π(f)` raises the sector by one and costs
`sectorConst M * ‖f‖`, so finite-particle vectors are
analytic at every radius. -/

/-- The field `φ(f)`, `f ∈ ℓ²`, as an endomorphism of
the finite-particle domain. -/
noncomputable def l2FieldEnd (f : L2Test) :
    finiteParticleDomain →ₗ[ℂ] finiteParticleDomain where
  toFun x := ⟨l2Field f x,
    l2Field_mem_finiteParticleDomain f x.2⟩
  map_add' x y :=
    Subtype.ext (map_add (l2Field f).toFun x y)
  map_smul' r x :=
    Subtype.ext (map_smul (l2Field f).toFun r x)

/-- The momentum `π(f)`, `f ∈ ℓ²`, as an endomorphism
of the finite-particle domain. -/
noncomputable def l2MomentumEnd (f : L2Test) :
    finiteParticleDomain →ₗ[ℂ] finiteParticleDomain where
  toFun x := ⟨l2Momentum f x,
    l2Momentum_mem_finiteParticleDomain f x.2⟩
  map_add' x y :=
    Subtype.ext (map_add (l2Momentum f).toFun x y)
  map_smul' r x :=
    Subtype.ext (map_smul (l2Momentum f).toFun r x)

theorem l2FieldEnd_coe (f : L2Test)
    (x : finiteParticleDomain) :
    ((l2FieldEnd f x : finiteParticleDomain) :
        ComplexOccupationHilbert)
      = l2Field f x :=
  rfl

theorem l2MomentumEnd_coe (f : L2Test)
    (x : finiteParticleDomain) :
    ((l2MomentumEnd f x : finiteParticleDomain) :
        ComplexOccupationHilbert)
      = l2Momentum f x :=
  rfl

/-- Analyticity from sector estimates: an endomorphism
of the finite-particle domain raising the sector by one
with sector cost `sectorConst M * C` has every
finite-particle vector analytic at every radius. -/
theorem summable_analytic_of_sector
    {L : finiteParticleDomain →ₗ[ℂ]
      finiteParticleDomain}
    {C : ℝ} (hC : 0 ≤ C)
    (hsupp : ∀ (M : ℕ) (x : finiteParticleDomain),
      SupportedLE M x.1 → SupportedLE (M + 1) (L x).1)
    (hnorm : ∀ (M : ℕ) (x : finiteParticleDomain),
      SupportedLE M x.1
        → ‖(L x).1‖ ≤ sectorConst M * C * ‖x.1‖)
    (r : ℝ) (x : finiteParticleDomain) :
    Summable fun n : ℕ => |r| ^ n
      * ‖(((L ^ n) x : finiteParticleDomain) :
          ComplexOccupationHilbert)‖
      / (Nat.factorial n : ℝ) := by
  obtain ⟨M, hM⟩ := x.2
  have hsupp_pow : ∀ n : ℕ,
      SupportedLE (M + n) (((L ^ n) x :
        finiteParticleDomain) :
        ComplexOccupationHilbert) := by
    intro n
    induction n with
    | zero => simpa using hM
    | succ n ih =>
      have hstep : (L ^ (n + 1)) x = L ((L ^ n) x) := by
        rw [pow_succ', Module.End.mul_apply]
      rw [hstep]
      have h := hsupp (M + n) ((L ^ n) x) ih
      have heq : M + n + 1 = M + (n + 1) := by ring
      rwa [heq] at h
  have hnorm_step : ∀ n : ℕ,
      ‖(((L ^ (n + 1)) x : finiteParticleDomain) :
          ComplexOccupationHilbert)‖
        ≤ sectorConst (M + n) * C
          * ‖(((L ^ n) x : finiteParticleDomain) :
              ComplexOccupationHilbert)‖ := by
    intro n
    have hstep : (L ^ (n + 1)) x = L ((L ^ n) x) := by
      rw [pow_succ', Module.End.mul_apply]
    rw [hstep]
    exact hnorm (M + n) ((L ^ n) x) (hsupp_pow n)
  apply summable_of_ratio_norm_eventually_le
    (r := 1 / 2) (by norm_num)
  have hev := eventually_genBound_sqrt_le
    (2 * |r| * C)
    (mul_nonneg (mul_nonneg (by norm_num)
      (abs_nonneg r)) hC) M
  filter_upwards [hev] with n hn
  have hnn : ∀ k : ℕ, 0 ≤ |r| ^ k
      * ‖(((L ^ k) x : finiteParticleDomain) :
          ComplexOccupationHilbert)‖
      / (Nat.factorial k : ℝ) := by
    intro k
    apply div_nonneg _ (by positivity)
    exact mul_nonneg (pow_nonneg (abs_nonneg r) k)
      (norm_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (hnn (n + 1)), abs_of_nonneg (hnn n)]
  have hfact : ((Nat.factorial (n + 1) : ℕ) : ℝ)
      = (n + 1) * (Nat.factorial n : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hfact]
  have hpos : (0 : ℝ)
      < (n + 1) * (Nat.factorial n : ℝ) := by
    positivity
  rw [div_le_iff₀ hpos]
  have hsec : sectorConst (M + n)
      = 2 * Real.sqrt ((M : ℝ) + n + 1) := by
    rw [sectorConst]
    congr 2
    push_cast
    ring
  calc |r| ^ (n + 1)
        * ‖(((L ^ (n + 1)) x : finiteParticleDomain) :
            ComplexOccupationHilbert)‖
      ≤ |r| ^ (n + 1)
          * (sectorConst (M + n) * C
            * ‖(((L ^ n) x : finiteParticleDomain) :
                ComplexOccupationHilbert)‖) :=
        mul_le_mul_of_nonneg_left (hnorm_step n)
          (pow_nonneg (abs_nonneg r) _)
    _ = (|r| ^ n
          * ‖(((L ^ n) x : finiteParticleDomain) :
              ComplexOccupationHilbert)‖)
          * ((2 * |r| * C)
            * Real.sqrt ((M : ℝ) + n + 1)) := by
        rw [hsec, pow_succ]
        ring
    _ ≤ (|r| ^ n
          * ‖(((L ^ n) x : finiteParticleDomain) :
              ComplexOccupationHilbert)‖)
          * ((n + 1) / 2) :=
        mul_le_mul_of_nonneg_left hn
          (mul_nonneg (pow_nonneg (abs_nonneg r) n)
            (norm_nonneg _))
    _ = 1 / 2 * (|r| ^ n
          * ‖(((L ^ n) x : finiteParticleDomain) :
              ComplexOccupationHilbert)‖
          / (Nat.factorial n : ℝ))
          * ((n + 1) * (Nat.factorial n : ℝ)) := by
        field_simp

/-- Finite-particle vectors are analytic for `φ(f)` at
every radius, `f ∈ ℓ²`. -/
theorem l2Field_analytic (f : L2Test) (r : ℝ)
    (x : finiteParticleDomain) :
    Summable fun n : ℕ => |r| ^ n
      * ‖(((l2FieldEnd f ^ n) x : finiteParticleDomain) :
          ComplexOccupationHilbert)‖
      / (Nat.factorial n : ℝ) :=
  summable_analytic_of_sector (L := l2FieldEnd f)
    (C := ‖f‖) (norm_nonneg f)
    (fun _M _x hx => supportedLE_l2Field f hx)
    (fun _M _x hx => norm_l2Field_le f hx) r x

/-- Finite-particle vectors are analytic for `π(f)` at
every radius, `f ∈ ℓ²`. -/
theorem l2Momentum_analytic (f : L2Test) (r : ℝ)
    (x : finiteParticleDomain) :
    Summable fun n : ℕ => |r| ^ n
      * ‖(((l2MomentumEnd f ^ n) x :
          finiteParticleDomain) :
          ComplexOccupationHilbert)‖
      / (Nat.factorial n : ℝ) :=
  summable_analytic_of_sector (L := l2MomentumEnd f)
    (C := ‖f‖) (norm_nonneg f)
    (fun _M _x hx => supportedLE_l2Momentum f hx)
    (fun _M _x hx => norm_l2Momentum_le f hx) r x

/-! ## Stone data at `ℓ²` smearing -/

/-- Analytic Stone data for the field `φ(f)`, `f ∈ ℓ²`,
on the finite-particle domain. -/
noncomputable def l2FieldAnalyticData (f : L2Test) :
    AnalyticStoneData ComplexOccupationHilbert where
  T := l2Field f
  coreEnd := l2FieldEnd f
  coreEnd_coe := fun _x => rfl
  dense_domain := finiteParticleDomain_dense
  symmetric := l2Field_isFormalAdjoint f
  analytic := l2Field_analytic f

/-- Analytic Stone data for the momentum `π(f)`,
`f ∈ ℓ²`, on the finite-particle domain. -/
noncomputable def l2MomentumAnalyticData (f : L2Test) :
    AnalyticStoneData ComplexOccupationHilbert where
  T := l2Momentum f
  coreEnd := l2MomentumEnd f
  coreEnd_coe := fun _x => rfl
  dense_domain := finiteParticleDomain_dense
  symmetric := l2Momentum_isFormalAdjoint f
  analytic := l2Momentum_analytic f

/-- Stone group data for `φ(f)` at `ℓ²` smearing. -/
noncomputable def l2FieldStoneData (f : L2Test) :
    StoneGroupData ComplexOccupationHilbert :=
  (l2FieldAnalyticData f).toStoneGroupData

/-- Stone group data for `π(f)` at `ℓ²` smearing. -/
noncomputable def l2MomentumStoneData (f : L2Test) :
    StoneGroupData ComplexOccupationHilbert :=
  (l2MomentumAnalyticData f).toStoneGroupData

/-- The field unitary group at `ℓ²` smearing:
`U(t) = exp(i t φ(f))` in generator/series form. -/
noncomputable def l2FieldGroup (f : L2Test) (t : ℝ) :
    ComplexOccupationHilbert →L[ℂ]
      ComplexOccupationHilbert :=
  (l2FieldStoneData f).U t

/-- The momentum unitary group at `ℓ²` smearing:
`V(t) = exp(i t π(f))` in generator/series form. -/
noncomputable def l2MomentumGroup (f : L2Test) (t : ℝ) :
    ComplexOccupationHilbert →L[ℂ]
      ComplexOccupationHilbert :=
  (l2MomentumStoneData f).U t

/-- The Weyl field unitary `U(f)` at `ℓ²` smearing. -/
noncomputable def l2WeylFieldUnitary (f : L2Test) :
    ComplexOccupationHilbert →L[ℂ]
      ComplexOccupationHilbert :=
  l2FieldGroup f 1

/-- The Weyl momentum unitary `V(f)` at `ℓ²`
smearing. -/
noncomputable def l2WeylMomentumUnitary (f : L2Test) :
    ComplexOccupationHilbert →L[ℂ]
      ComplexOccupationHilbert :=
  l2MomentumGroup f 1

/-! ## Essential self-adjointness at `ℓ²` smearing -/

/-- **Complex essential self-adjointness at `ℓ²`
smearing, field**: `closure φ(f) = φ(f)†`, the closure
is self-adjoint, and the finite-particle domain is a
core. -/
theorem l2Field_essential_self_adjoint (f : L2Test) :
    (l2Field f).closure = (l2Field f)†
      ∧ IsSelfAdjoint (l2Field f).closure
      ∧ (l2Field f).closure.HasCore
          finiteParticleDomain :=
  ⟨(l2FieldStoneData f).closure_eq_adjoint,
    (l2FieldStoneData f).isSelfAdjoint_closure,
    (l2FieldStoneData f).hasCore_closure⟩

/-- **Complex essential self-adjointness at `ℓ²`
smearing, momentum**: `closure π(f) = π(f)†`, the
closure is self-adjoint, and the finite-particle domain
is a core. -/
theorem l2Momentum_essential_self_adjoint (f : L2Test) :
    (l2Momentum f).closure = (l2Momentum f)†
      ∧ IsSelfAdjoint (l2Momentum f).closure
      ∧ (l2Momentum f).closure.HasCore
          finiteParticleDomain :=
  ⟨(l2MomentumStoneData f).closure_eq_adjoint,
    (l2MomentumStoneData f).isSelfAdjoint_closure,
    (l2MomentumStoneData f).hasCore_closure⟩

/-! ## The unitary groups at `ℓ²` smearing -/

theorem norm_l2FieldGroup (f : L2Test) (t : ℝ)
    (u : ComplexOccupationHilbert) :
    ‖l2FieldGroup f t u‖ = ‖u‖ :=
  (l2FieldStoneData f).norm_U t u

theorem norm_l2MomentumGroup (f : L2Test) (t : ℝ)
    (u : ComplexOccupationHilbert) :
    ‖l2MomentumGroup f t u‖ = ‖u‖ :=
  (l2MomentumStoneData f).norm_U t u

theorem l2FieldGroup_zero (f : L2Test)
    (u : ComplexOccupationHilbert) :
    l2FieldGroup f 0 u = u :=
  (l2FieldStoneData f).U_zero u

theorem l2MomentumGroup_zero (f : L2Test)
    (u : ComplexOccupationHilbert) :
    l2MomentumGroup f 0 u = u :=
  (l2MomentumStoneData f).U_zero u

theorem l2FieldGroup_add (f : L2Test) (s t : ℝ)
    (u : ComplexOccupationHilbert) :
    l2FieldGroup f (s + t) u
      = l2FieldGroup f s (l2FieldGroup f t u) :=
  (l2FieldStoneData f).U_add s t u

theorem l2MomentumGroup_add (f : L2Test) (s t : ℝ)
    (u : ComplexOccupationHilbert) :
    l2MomentumGroup f (s + t) u
      = l2MomentumGroup f s (l2MomentumGroup f t u) :=
  (l2MomentumStoneData f).U_add s t u

theorem l2FieldGroup_adjoint_inner (f : L2Test)
    (t : ℝ) (u v : ComplexOccupationHilbert) :
    inner ℂ (l2FieldGroup f t u) v
      = inner ℂ u (l2FieldGroup f (-t) v) :=
  (l2FieldStoneData f).U_adjoint_inner t u v

theorem l2MomentumGroup_adjoint_inner (f : L2Test)
    (t : ℝ) (u v : ComplexOccupationHilbert) :
    inner ℂ (l2MomentumGroup f t u) v
      = inner ℂ u (l2MomentumGroup f (-t) v) :=
  (l2MomentumStoneData f).U_adjoint_inner t u v

theorem continuous_l2FieldGroup (f : L2Test)
    (u : ComplexOccupationHilbert) :
    Continuous fun t : ℝ => l2FieldGroup f t u :=
  (l2FieldStoneData f).continuous_U u

theorem continuous_l2MomentumGroup (f : L2Test)
    (u : ComplexOccupationHilbert) :
    Continuous fun t : ℝ => l2MomentumGroup f t u :=
  (l2MomentumStoneData f).continuous_U u

/-- Exponential series for the field group on
finite-particle vectors, absolutely convergent. -/
theorem l2FieldGroup_series (f : L2Test) (t : ℝ)
    (x : finiteParticleDomain) :
    l2FieldGroup f t x.1
      = ∑' n : ℕ,
          ((t : ℂ) ^ n * ((Nat.factorial n : ℂ))⁻¹)
            • (Complex.I ^ n
              • (((l2FieldEnd f ^ n) x :
                  finiteParticleDomain) :
                  ComplexOccupationHilbert)) :=
  (l2FieldStoneData f).series t x

/-- Exponential series for the momentum group on
finite-particle vectors, absolutely convergent. -/
theorem l2MomentumGroup_series (f : L2Test) (t : ℝ)
    (x : finiteParticleDomain) :
    l2MomentumGroup f t x.1
      = ∑' n : ℕ,
          ((t : ℂ) ^ n * ((Nat.factorial n : ℂ))⁻¹)
            • (Complex.I ^ n
              • (((l2MomentumEnd f ^ n) x :
                  finiteParticleDomain) :
                  ComplexOccupationHilbert)) :=
  (l2MomentumStoneData f).series t x

/-- Exponential series for the Weyl field unitary
`U(f)` at `ℓ²` smearing on finite-particle vectors:
`U(f)x = ∑ₙ (iφ(f))ⁿx / n!`. -/
theorem l2WeylFieldUnitary_series (f : L2Test)
    (x : finiteParticleDomain) :
    l2WeylFieldUnitary f x.1
      = ∑' n : ℕ, ((Nat.factorial n : ℂ))⁻¹
          • (Complex.I ^ n
            • (((l2FieldEnd f ^ n) x :
                finiteParticleDomain) :
                ComplexOccupationHilbert)) := by
  have h := l2FieldGroup_series f 1 x
  simpa [l2WeylFieldUnitary] using h

/-- Exponential series for the Weyl momentum unitary
`V(f)` at `ℓ²` smearing on finite-particle vectors:
`V(f)x = ∑ₙ (iπ(f))ⁿx / n!`. -/
theorem l2WeylMomentumUnitary_series (f : L2Test)
    (x : finiteParticleDomain) :
    l2WeylMomentumUnitary f x.1
      = ∑' n : ℕ, ((Nat.factorial n : ℂ))⁻¹
          • (Complex.I ^ n
            • (((l2MomentumEnd f ^ n) x :
                finiteParticleDomain) :
                ComplexOccupationHilbert)) := by
  have h := l2MomentumGroup_series f 1 x
  simpa [l2WeylMomentumUnitary] using h

/-- Finite-particle vectors are analytic for `φ(f)`:
`∑ₙ ‖φ(f)ⁿx‖ / n!` converges. -/
theorem l2FieldEnd_analytic (f : L2Test)
    (x : finiteParticleDomain) :
    Summable fun n : ℕ =>
      ‖(((l2FieldEnd f ^ n) x : finiteParticleDomain) :
          ComplexOccupationHilbert)‖
        / (Nat.factorial n : ℝ) :=
  (l2FieldStoneData f).summable_norm_iter_div_factorial x

/-- Finite-particle vectors are analytic for `π(f)`:
`∑ₙ ‖π(f)ⁿx‖ / n!` converges. -/
theorem l2MomentumEnd_analytic (f : L2Test)
    (x : finiteParticleDomain) :
    Summable fun n : ℕ =>
      ‖(((l2MomentumEnd f ^ n) x :
          finiteParticleDomain) :
          ComplexOccupationHilbert)‖
        / (Nat.factorial n : ℝ) :=
  (l2MomentumStoneData f).summable_norm_iter_div_factorial
    x

/-! ## Stone identification at `ℓ²` smearing -/

/-- **Stone identification, field, generator form**:
`y` is a differentiability point of `t ↦ U(t)y` at `0`
iff `y ∈ D(closure φ(f))`, `f ∈ ℓ²`. -/
theorem l2FieldGroup_hasDerivAt_zero_iff (f : L2Test)
    (y : ComplexOccupationHilbert) :
    (∃ z : ComplexOccupationHilbert,
        HasDerivAt (fun t : ℝ => l2FieldGroup f t y)
          z 0)
      ↔ y ∈ (l2Field f).closure.domain :=
  (l2FieldStoneData f).hasDerivAt_zero_iff_mem_closure_domain
    y

/-- **Stone identification, momentum, generator form**:
`y` is a differentiability point of `t ↦ V(t)y` at `0`
iff `y ∈ D(closure π(f))`, `f ∈ ℓ²`. -/
theorem l2MomentumGroup_hasDerivAt_zero_iff
    (f : L2Test) (y : ComplexOccupationHilbert) :
    (∃ z : ComplexOccupationHilbert,
        HasDerivAt (fun t : ℝ => l2MomentumGroup f t y)
          z 0)
      ↔ y ∈ (l2Momentum f).closure.domain :=
  (l2MomentumStoneData f).hasDerivAt_zero_iff_mem_closure_domain
    y

/-- Derivative on the closure domain, field:
`(d/dt) U(t)y = U(t)(i·closure φ(f) y)`. -/
theorem hasDerivAt_l2FieldGroup_closure (f : L2Test)
    (y : (l2Field f).closure.domain) (t0 : ℝ) :
    HasDerivAt (fun t : ℝ => l2FieldGroup f t y.1)
      (l2FieldGroup f t0
        (Complex.I • (l2Field f).closure y)) t0 :=
  (l2FieldStoneData f).deriv_closure y t0

/-- Derivative on the closure domain, momentum:
`(d/dt) V(t)y = V(t)(i·closure π(f) y)`. -/
theorem hasDerivAt_l2MomentumGroup_closure
    (f : L2Test)
    (y : (l2Momentum f).closure.domain) (t0 : ℝ) :
    HasDerivAt (fun t : ℝ => l2MomentumGroup f t y.1)
      (l2MomentumGroup f t0
        (Complex.I • (l2Momentum f).closure y)) t0 :=
  (l2MomentumStoneData f).deriv_closure y t0

/-- `U(t)` preserves `D(closure φ(f))` and commutes
with `closure φ(f)`, `f ∈ ℓ²`. -/
theorem closure_l2Field_group (f : L2Test)
    (y : (l2Field f).closure.domain) (t0 : ℝ) :
    ∃ a : (l2Field f).closure.domain,
      a.1 = l2FieldGroup f t0 y.1
        ∧ (l2Field f).closure a
          = l2FieldGroup f t0
              ((l2Field f).closure y) :=
  (l2FieldStoneData f).closure_U y t0

/-- `V(t)` preserves `D(closure π(f))` and commutes
with `closure π(f)`, `f ∈ ℓ²`. -/
theorem closure_l2Momentum_group (f : L2Test)
    (y : (l2Momentum f).closure.domain) (t0 : ℝ) :
    ∃ a : (l2Momentum f).closure.domain,
      a.1 = l2MomentumGroup f t0 y.1
        ∧ (l2Momentum f).closure a
          = l2MomentumGroup f t0
              ((l2Momentum f).closure y) :=
  (l2MomentumStoneData f).closure_U y t0


/-! ## Inverses, adjoints, unitarity -/

theorem l2FieldGroup_neg_apply (f : L2Test) (t : ℝ)
    (u : ComplexOccupationHilbert) :
    l2FieldGroup f (-t) (l2FieldGroup f t u) = u := by
  rw [← l2FieldGroup_add]
  simp [l2FieldGroup_zero]

theorem l2FieldGroup_apply_neg (f : L2Test) (t : ℝ)
    (u : ComplexOccupationHilbert) :
    l2FieldGroup f t (l2FieldGroup f (-t) u) = u := by
  rw [← l2FieldGroup_add]
  simp [l2FieldGroup_zero]

theorem l2MomentumGroup_neg_apply (f : L2Test) (t : ℝ)
    (u : ComplexOccupationHilbert) :
    l2MomentumGroup f (-t) (l2MomentumGroup f t u)
      = u := by
  rw [← l2MomentumGroup_add]
  simp [l2MomentumGroup_zero]

theorem l2MomentumGroup_apply_neg (f : L2Test) (t : ℝ)
    (u : ComplexOccupationHilbert) :
    l2MomentumGroup f t (l2MomentumGroup f (-t) u)
      = u := by
  rw [← l2MomentumGroup_add]
  simp [l2MomentumGroup_zero]

theorem l2FieldGroup_adjoint (f : L2Test) (t : ℝ) :
    ContinuousLinearMap.adjoint (l2FieldGroup f t)
      = l2FieldGroup f (-t) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  have h := l2FieldGroup_adjoint_inner f (-t) u v
  rw [neg_neg] at h
  exact h.symm

theorem l2MomentumGroup_adjoint (f : L2Test) (t : ℝ) :
    ContinuousLinearMap.adjoint (l2MomentumGroup f t)
      = l2MomentumGroup f (-t) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  have h := l2MomentumGroup_adjoint_inner f (-t) u v
  rw [neg_neg] at h
  exact h.symm

/-- The field group at `ℓ²` smearing is unitary. -/
theorem l2FieldGroup_mem_unitary (f : L2Test) (t : ℝ) :
    l2FieldGroup f t
      ∈ unitary (ComplexOccupationHilbert →L[ℂ]
          ComplexOccupationHilbert) := by
  rw [Unitary.mem_iff,
    ContinuousLinearMap.star_eq_adjoint,
    l2FieldGroup_adjoint]
  constructor
  · apply ContinuousLinearMap.ext
    intro u
    simp only [mul_apply_eq_comp,
      one_apply_eq_self]
    exact l2FieldGroup_neg_apply f t u
  · apply ContinuousLinearMap.ext
    intro u
    simp only [mul_apply_eq_comp,
      one_apply_eq_self]
    exact l2FieldGroup_apply_neg f t u

/-- The momentum group at `ℓ²` smearing is unitary. -/
theorem l2MomentumGroup_mem_unitary (f : L2Test)
    (t : ℝ) :
    l2MomentumGroup f t
      ∈ unitary (ComplexOccupationHilbert →L[ℂ]
          ComplexOccupationHilbert) := by
  rw [Unitary.mem_iff,
    ContinuousLinearMap.star_eq_adjoint,
    l2MomentumGroup_adjoint]
  constructor
  · apply ContinuousLinearMap.ext
    intro u
    simp only [mul_apply_eq_comp,
      one_apply_eq_self]
    exact l2MomentumGroup_neg_apply f t u
  · apply ContinuousLinearMap.ext
    intro u
    simp only [mul_apply_eq_comp,
      one_apply_eq_self]
    exact l2MomentumGroup_apply_neg f t u

/-- The Weyl field unitary at `ℓ²` smearing is a
unitary operator. -/
theorem l2WeylFieldUnitary_mem_unitary (f : L2Test) :
    l2WeylFieldUnitary f
      ∈ unitary (ComplexOccupationHilbert →L[ℂ]
          ComplexOccupationHilbert) :=
  l2FieldGroup_mem_unitary f 1

/-- The Weyl momentum unitary at `ℓ²` smearing is a
unitary operator. -/
theorem l2WeylMomentumUnitary_mem_unitary (f : L2Test) :
    l2WeylMomentumUnitary f
      ∈ unitary (ComplexOccupationHilbert →L[ℂ]
          ComplexOccupationHilbert) :=
  l2MomentumGroup_mem_unitary f 1


/-! ## Kills: the groups move the vacuum -/

/-- Kill: for `f ≠ 0` in `ℓ²` the field group is
nontrivial on the vacuum — its generator derivative
there is `iφ(f)Ω ≠ 0`, so `U(t)Ω ≠ Ω` for some
`t ≠ 0`. The exponential series does not collapse. -/
theorem exists_l2FieldGroup_vacuum_ne {f : L2Test}
    (hf : f ≠ 0) :
    ∃ t : ℝ, t ≠ 0
      ∧ l2FieldGroup f t complexOccupationVacuum
          ≠ complexOccupationVacuum := by
  by_contra h
  push Not at h
  have hconst : ∀ t : ℝ,
      l2FieldGroup f t complexOccupationVacuum
        = complexOccupationVacuum := by
    intro t
    by_cases ht : t = 0
    · subst ht
      exact l2FieldGroup_zero f _
    · exact h t ht
  have hderiv := (l2FieldStoneData f).deriv_zero_core
    ⟨complexOccupationVacuum,
      supportedLE_mem_finiteParticleDomain
        supportedLE_vacuum⟩
  have hzero : HasDerivAt
      (fun t : ℝ => l2FieldGroup f t
        complexOccupationVacuum) 0 0 := by
    have hfun : (fun t : ℝ => l2FieldGroup f t
          complexOccupationVacuum)
        = fun _ => complexOccupationVacuum :=
      funext hconst
    rw [hfun]
    exact hasDerivAt_const 0 _
  have heq : Complex.I • l2Field f
        ⟨complexOccupationVacuum,
          supportedLE_mem_finiteParticleDomain
            supportedLE_vacuum⟩ = 0 :=
    hderiv.unique hzero
  have hnorm : ‖l2Field f
        ⟨complexOccupationVacuum,
          supportedLE_mem_finiteParticleDomain
            supportedLE_vacuum⟩‖ ≠ 0 := by
    intro hz
    have hsq := norm_sq_l2Field_vacuum f
    rw [hz] at hsq
    simp only [ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at hsq
    have hpos := l2TestInner_pos_of_ne_zero hf
    linarith
  apply hnorm
  have h1 : ‖Complex.I • l2Field f
        ⟨complexOccupationVacuum,
          supportedLE_mem_finiteParticleDomain
            supportedLE_vacuum⟩‖
      = ‖l2Field f
          ⟨complexOccupationVacuum,
            supportedLE_mem_finiteParticleDomain
              supportedLE_vacuum⟩‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
  rw [heq] at h1
  simpa using h1.symm

/-- Kill: for `f ≠ 0` in `ℓ²` the momentum group is
nontrivial on the vacuum — its generator derivative
there is `iπ(f)Ω ≠ 0`, so `V(t)Ω ≠ Ω` for some
`t ≠ 0`. -/
theorem exists_l2MomentumGroup_vacuum_ne {f : L2Test}
    (hf : f ≠ 0) :
    ∃ t : ℝ, t ≠ 0
      ∧ l2MomentumGroup f t complexOccupationVacuum
          ≠ complexOccupationVacuum := by
  by_contra h
  push Not at h
  have hconst : ∀ t : ℝ,
      l2MomentumGroup f t complexOccupationVacuum
        = complexOccupationVacuum := by
    intro t
    by_cases ht : t = 0
    · subst ht
      exact l2MomentumGroup_zero f _
    · exact h t ht
  have hderiv := (l2MomentumStoneData f).deriv_zero_core
    ⟨complexOccupationVacuum,
      supportedLE_mem_finiteParticleDomain
        supportedLE_vacuum⟩
  have hzero : HasDerivAt
      (fun t : ℝ => l2MomentumGroup f t
        complexOccupationVacuum) 0 0 := by
    have hfun : (fun t : ℝ => l2MomentumGroup f t
          complexOccupationVacuum)
        = fun _ => complexOccupationVacuum :=
      funext hconst
    rw [hfun]
    exact hasDerivAt_const 0 _
  have heq : Complex.I • l2Momentum f
        ⟨complexOccupationVacuum,
          supportedLE_mem_finiteParticleDomain
            supportedLE_vacuum⟩ = 0 :=
    hderiv.unique hzero
  have hnorm : ‖l2Momentum f
        ⟨complexOccupationVacuum,
          supportedLE_mem_finiteParticleDomain
            supportedLE_vacuum⟩‖ ≠ 0 := by
    intro hz
    have hsq := norm_sq_l2Momentum_vacuum f
    rw [hz] at hsq
    simp only [ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at hsq
    have hpos := l2TestInner_pos_of_ne_zero hf
    linarith
  apply hnorm
  have h1 : ‖Complex.I • l2Momentum f
        ⟨complexOccupationVacuum,
          supportedLE_mem_finiteParticleDomain
            supportedLE_vacuum⟩‖
      = ‖l2Momentum f
          ⟨complexOccupationVacuum,
            supportedLE_mem_finiteParticleDomain
              supportedLE_vacuum⟩‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
  rw [heq] at h1
  simpa using h1.symm

/-! ## The pin -/

/-- **Stone / Weyl / ESA at `ℓ²` smearing seat pin.**
For `f, g ∈ ℓ²` with `f ≠ 0`: `φ(f)` and `π(g)` are
essentially self-adjoint on the finite-particle domain
with self-adjoint closures and the finite-particle
domain as a core; the Weyl unitaries `U(f)`, `V(g)`
exist at `ℓ²` smearing as strongly continuous unitary
groups with exponential series on finite-particle
vectors; the Stone identification holds in generator
form; and `ℓ²` smearing does not tame the operators —
no bounded everywhere-defined extension, the domain
proper, the core not preserved. NO CLAIM, dials 1/4. -/
theorem l2_stone_weyl_seat_pin (f g : L2Test)
    (hf : f ≠ 0) :
    (l2Field f).closure = (l2Field f)†
      ∧ IsSelfAdjoint (l2Field f).closure
      ∧ (l2Momentum g).closure = (l2Momentum g)†
      ∧ IsSelfAdjoint (l2Momentum g).closure
      ∧ (l2Field f).closure.HasCore
          finiteParticleDomain
      ∧ (l2Momentum g).closure.HasCore
          finiteParticleDomain
      ∧ (∀ y : ComplexOccupationHilbert,
          (∃ z : ComplexOccupationHilbert,
              HasDerivAt (fun t : ℝ =>
                l2FieldGroup f t y) z 0)
            ↔ y ∈ (l2Field f).closure.domain)
      ∧ (∀ y : ComplexOccupationHilbert,
          (∃ z : ComplexOccupationHilbert,
              HasDerivAt (fun t : ℝ =>
                l2MomentumGroup g t y) z 0)
            ↔ y ∈ (l2Momentum g).closure.domain)
      ∧ (∀ x : finiteParticleDomain,
          l2WeylFieldUnitary f x.1
            = ∑' n : ℕ, ((Nat.factorial n : ℂ))⁻¹
                • (Complex.I ^ n
                  • (((l2FieldEnd f ^ n) x :
                      finiteParticleDomain) :
                      ComplexOccupationHilbert)))
      ∧ (∀ x : finiteParticleDomain,
          l2WeylMomentumUnitary g x.1
            = ∑' n : ℕ, ((Nat.factorial n : ℂ))⁻¹
                • (Complex.I ^ n
                  • (((l2MomentumEnd g ^ n) x :
                      finiteParticleDomain) :
                      ComplexOccupationHilbert)))
      ∧ (∀ (s t : ℝ) (u : ComplexOccupationHilbert),
          l2FieldGroup f (s + t) u
            = l2FieldGroup f s (l2FieldGroup f t u)
          ∧ ‖l2FieldGroup f t u‖ = ‖u‖
          ∧ Continuous fun t : ℝ =>
              l2FieldGroup f t u)
      ∧ (¬ ∃ V : ComplexOccupationHilbert →L[ℂ]
              ComplexOccupationHilbert,
            ∀ x : finiteParticleDomain,
              l2Field f x = V x.1)
      ∧ (¬ ∃ V : ComplexOccupationHilbert →L[ℂ]
              ComplexOccupationHilbert,
            ∀ x : finiteParticleDomain,
              l2Momentum f x = V x.1)
      ∧ finiteParticleDomain ≠ ⊤
      ∧ l2Field geomTest
          ⟨complexOccupationVacuum,
            supportedLE_mem_finiteParticleDomain
              supportedLE_vacuum⟩
          ∉ complexFiniteSupportDomain := by
  refine ⟨(l2Field_essential_self_adjoint f).1,
    (l2Field_essential_self_adjoint f).2.1,
    (l2Momentum_essential_self_adjoint g).1,
    (l2Momentum_essential_self_adjoint g).2.1,
    (l2Field_essential_self_adjoint f).2.2,
    (l2Momentum_essential_self_adjoint g).2.2,
    fun y => l2FieldGroup_hasDerivAt_zero_iff f y,
    fun y => l2MomentumGroup_hasDerivAt_zero_iff g y,
    fun x => l2WeylFieldUnitary_series f x,
    fun x => l2WeylMomentumUnitary_series g x,
    fun s t u => ⟨l2FieldGroup_add f s t u,
      norm_l2FieldGroup f t u,
      continuous_l2FieldGroup f u⟩,
    l2Field_not_bounded_operator hf,
    l2Momentum_not_bounded_operator hf,
    finiteParticleDomain_ne_top,
    l2Field_geomTest_vacuum_not_mem_core⟩

end ThetLogos
