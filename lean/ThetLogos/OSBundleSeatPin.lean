import ThetLogos.WeylUnitarySeatPin

/-!
# OS bundle pieces at the finite Weyl seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledger 364 (`ComplexWeylMomentumSeatPin`) built the complex
field/momentum and ledger 365 (`WeylUnitarySeatPin`, integrating
separately) built the displacement unitary `W(α)`, the field
unitary `U(f) = W(i f)` and momentum unitary `V(g) = W(-g/2)`
for finite-support test sequences, with coherent vacuum
coordinate `exp(-‖α‖²/2)`. This brick reads the
Osterwalder--Schrader bundle off that Weyl generating
functional at finite level, fence on its face. The generating
functional is

  `Z(α) = ⟨Ω, W(α)Ω⟩ = exp(-‖α‖²/2)`,

with field/momentum forms `exp(-⟨f,f⟩/2)` and
`exp(-⟨g,g⟩/8)` in the ledger-364 normalization. Proved here,
each in finite form only:

* Regularity/growth (finite E0): `Z` is a positive real in
  `(0,1]`, `Z(0) = 1`, `Z(α) = 1 ↔ α = 0`, `|1 - Z(α)| ≤
  ‖α‖²/2`, scaling `t ↦ Z(tα)` is differentiable with
  derivative `-(t‖α‖²) Z(tα)` and the stated growth bounds;
  field/momentum one-point derivatives vanish and second
  derivatives are `-⟨f,f⟩` / `-⟨g,g⟩/4`, matching the
  ledger-364 two-point functions with the generating sign.
* Reflection positivity (finite E2): the coherent Gram form
  `∑ᵢⱼ conj(cᵢ) cⱼ ⟨W(αᵢ)Ω, W(αⱼ)Ω⟩` is a squared norm,
  hence a nonnegative real; in generating form the summand
  is `exp(i Im⟨αᵢ,αⱼ⟩) Z(αⱼ - αᵢ)` (positive-definite
  kernel); the reflected diagonal
  `⟨W(-α)Ω, W(α)Ω⟩ = Z(α + α)` is a nonnegative real, and
  conjugation of the test sequence (the ledger-364
  reflection shadow: fixes `φ`, negates `π`) leaves `Z`
  invariant.
* Euclidean covariance (finite E1 shadow): `Z` is invariant
  under permutations of modes, under unit-modulus phase
  rotation of the test sequence, under test-sequence
  conjugation, and the field generating functional is
  invariant under any real test transformation preserving
  `⟨f,f⟩`. Permutation symmetry (finite E3 shadow) is the
  same statement read on the Gram kernel.
* Vacuum uniqueness (finite form): a vector in every
  one-mode domain annihilated by every `aᵢ` is a scalar
  multiple of `Ω`; a unit such vector is a unit-modulus
  phase times `Ω`; `W(α)Ω = Ω ↔ α = 0`; a coherent
  eigenvector is determined by its vacuum coordinate.
* Cluster property (finite E4): for disjointly supported
  (more generally orthogonal) test sequences,
  `Z(α + β) = Z(α) Z(β)`, the Weyl product on the vacuum
  has no phase, coherent inner products factorize, field
  and momentum generating functionals factorize over
  orthogonal real tests, and `Z(tα) → 0` as `t → ∞` for
  `α ≠ 0`, so disjoint coherent overlaps cluster to `0`
  under far scaling of one factor.

Kills at full volume: scaling by `2` is NOT a covariance
(`Z(2α) ≠ Z(α)` for `α ≠ 0`), so finite covariance is not
covariance under all linear maps; `Z` does not determine
the test sequence (`Z(-α) = Z(α)`, `-α ≠ α`); factorization
fails without separation (`Z(α + α) ≠ Z(α)²` for `α ≠ 0`,
the Gaussian defect at zero separation); vacuum uniqueness
fails without normalization (`2Ω` and `-Ω` are annihilated
unit/scalar counterexamples to the unnormalized statement);
and this generating functional is Gaussian — its second
derivative is exactly the two-point function and the
factorization above is the free-field one, so nothing here
is a non-Gaussian/interacting witness.

FENCE ON ITS FACE: finite-support test sequences at the
complexified completed occupation seat only. This is NOT an
inhabitant of the continuum `OSBundle` (Schwinger
distributions on `ℝ⁴ⁿ`), and finite pieces do NOT imply
continuum OS: no spacetime points, no `O(4)` Euclidean
motions of points (mode permutations are not Euclidean
covariance), no positive-time Schwartz algebra reflection
positivity, no tempered growth in Schwartz seminorms, no
clustering as spacetime separation `T → ∞`, no reconstructed
Hilbert space / spectral condition / vacuum uniqueness in
the continuum sense, no analytic continuation or OS
reconstruction, no interacting measure, NOT continuum
QFT/Yang--Mills/Clay. Euclidean covariance (E1) stands.
FRONTIER: continuum Schwinger distributions and each E0--E4
clause at spacetime level, OS reconstruction (analytic
continuation + Wightman pin), interacting/non-Gaussian
inhabitant, `ℓ²` test sequences, complex essential
self-adjointness and the Stone identification of the Weyl
unitaries, continuum represented field.
-/
open Filter Topology

namespace ThetLogos

/-! ## Norm-squared calculus for test sequences -/

theorem weylNormSq_eq_sum_of_subset {α : ℕ →₀ ℂ}
    {s : Finset ℕ} (hα : α.support ⊆ s) :
    weylNormSq α = ∑ i ∈ s, ‖α i‖ ^ 2 := by
  unfold weylNormSq
  apply Finset.sum_subset hα
  intro i _ hi
  simp [Finsupp.notMem_support_iff.mp hi]

theorem weylNormSq_smul_complex (c : ℂ) (α : ℕ →₀ ℂ) :
    weylNormSq (c • α) = ‖c‖ ^ 2 * weylNormSq α := by
  rw [weylNormSq_eq_sum_of_subset Finsupp.support_smul,
    weylNormSq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Finsupp.smul_apply, smul_eq_mul, norm_mul, mul_pow]

theorem weylNormSq_real_smul (t : ℝ) (α : ℕ →₀ ℂ) :
    weylNormSq (t • α) = t ^ 2 * weylNormSq α := by
  have h : t • α = (t : ℂ) • α := by
    ext i
    simp [Finsupp.smul_apply, smul_eq_mul]
  rw [h, weylNormSq_smul_complex]
  simp [Complex.norm_real, sq_abs]

theorem weylNormSq_neg (α : ℕ →₀ ℂ) :
    weylNormSq (-α) = weylNormSq α := by
  have h : (-α) = (-1 : ℂ) • α := by
    ext i
    simp
  rw [h, weylNormSq_smul_complex]
  simp

theorem weylNormSq_complexOfRealTest (f : ℕ →₀ ℝ) :
    weylNormSq (complexOfRealTest f) = testInner f f := by
  have h := weylTestInner_self (complexOfRealTest f)
  rw [weylTestInner_complexOfRealTest] at h
  exact_mod_cast h.symm

theorem weylTestInner_eq_zero_of_disjoint_support
    {α β : ℕ →₀ ℂ}
    (h : Disjoint α.support β.support) :
    weylTestInner α β = 0 := by
  unfold weylTestInner
  apply Finset.sum_eq_zero
  intro i hi
  have hiβ : i ∉ β.support :=
    fun hb => Finset.disjoint_left.mp h hi hb
  simp [Finsupp.notMem_support_iff.mp hiβ]

theorem weylNormSq_add_of_re_inner_eq_zero
    {α β : ℕ →₀ ℂ}
    (h : (weylTestInner α β).re = 0) :
    weylNormSq (α + β)
      = weylNormSq α + weylNormSq β := by
  rw [weylNormSq_add, h]
  ring

theorem weylNormSq_add_of_disjoint_support
    {α β : ℕ →₀ ℂ}
    (h : Disjoint α.support β.support) :
    weylNormSq (α + β)
      = weylNormSq α + weylNormSq β :=
  weylNormSq_add_of_re_inner_eq_zero (by
    rw [weylTestInner_eq_zero_of_disjoint_support h]
    simp)

/-- Test-sequence conjugation, the finite reflection shadow:
ledger 364 conjugation fixes `φ` and negates `π`; on test
sequences it is pointwise conjugation. -/
noncomputable def osReflectTest (α : ℕ →₀ ℂ) : ℕ →₀ ℂ :=
  α.mapRange (starRingEnd ℂ) (by simp)

theorem osReflectTest_apply (α : ℕ →₀ ℂ) (i : ℕ) :
    osReflectTest α i = (starRingEnd ℂ) (α i) := by
  simp [osReflectTest]

theorem osReflectTest_involutive :
    Function.Involutive osReflectTest := by
  intro α
  ext i
  simp [osReflectTest_apply]

theorem weylNormSq_osReflectTest (α : ℕ →₀ ℂ) :
    weylNormSq (osReflectTest α) = weylNormSq α := by
  have hsub : (osReflectTest α).support ⊆ α.support := by
    intro i hi
    rw [Finsupp.mem_support_iff, osReflectTest_apply] at hi
    rw [Finsupp.mem_support_iff]
    exact fun h0 => hi (by simp [h0])
  rw [weylNormSq_eq_sum_of_subset hsub, weylNormSq]
  apply Finset.sum_congr rfl
  intro i _
  simp [osReflectTest_apply]

/-- Permutation of modes: the finite covariance action. -/
noncomputable def osPermTest (σ : Equiv.Perm ℕ)
    (α : ℕ →₀ ℂ) : ℕ →₀ ℂ :=
  Finsupp.equivMapDomain σ α

theorem osPermTest_apply (σ : Equiv.Perm ℕ)
    (α : ℕ →₀ ℂ) (i : ℕ) :
    osPermTest σ α (σ i) = α i := by
  simp [osPermTest, Finsupp.equivMapDomain_apply]

theorem weylNormSq_osPermTest (σ : Equiv.Perm ℕ)
    (α : ℕ →₀ ℂ) :
    weylNormSq (osPermTest σ α) = weylNormSq α := by
  have hsub : (osPermTest σ α).support
      ⊆ α.support.image σ := by
    intro j hj
    rw [Finsupp.mem_support_iff] at hj
    have hj' : osPermTest σ α j ≠ 0 := hj
    have hα : α (σ.symm j) ≠ 0 := by
      have h := osPermTest_apply σ α (σ.symm j)
      rw [Equiv.apply_symm_apply] at h
      rw [← h]
      exact hj'
    exact Finset.mem_image.mpr
      ⟨σ.symm j, Finsupp.mem_support_iff.mpr hα,
        Equiv.apply_symm_apply σ j⟩
  rw [weylNormSq_eq_sum_of_subset hsub, weylNormSq,
    Finset.sum_image (fun x _ y _ hxy =>
      σ.injective hxy)]
  apply Finset.sum_congr rfl
  intro i _
  rw [osPermTest_apply]

theorem weylTestInner_osPermTest (σ : Equiv.Perm ℕ)
    (α β : ℕ →₀ ℂ) :
    weylTestInner (osPermTest σ α) (osPermTest σ β)
      = weylTestInner α β := by
  have hsub : (osPermTest σ α).support
      ⊆ α.support.image σ := by
    intro j hj
    rw [Finsupp.mem_support_iff] at hj
    have hα : α (σ.symm j) ≠ 0 := by
      have h := osPermTest_apply σ α (σ.symm j)
      rw [Equiv.apply_symm_apply] at h
      rw [← h]
      exact hj
    exact Finset.mem_image.mpr
      ⟨σ.symm j, Finsupp.mem_support_iff.mpr hα,
        Equiv.apply_symm_apply σ j⟩
  rw [weylTestInner_eq_sum_of_subset hsub, weylTestInner,
    Finset.sum_image (fun x _ y _ hxy =>
      σ.injective hxy)]
  apply Finset.sum_congr rfl
  intro i _
  rw [osPermTest_apply, osPermTest_apply]

/-! ## The generating functional -/

/-- Weyl generating functional `Z(α) = ⟨Ω, W(α)Ω⟩`. -/
noncomputable def osGen (α : ℕ →₀ ℂ) : ℂ :=
  inner ℂ complexOccupationVacuum
    (weylDisplacement α complexOccupationVacuum)

/-- Field generating functional `⟨Ω, U(f)Ω⟩`. -/
noncomputable def osFieldGen (f : ℕ →₀ ℝ) : ℂ :=
  inner ℂ complexOccupationVacuum
    (weylFieldUnitary f complexOccupationVacuum)

/-- Momentum generating functional `⟨Ω, V(g)Ω⟩`. -/
noncomputable def osMomentumGen (g : ℕ →₀ ℝ) : ℂ :=
  inner ℂ complexOccupationVacuum
    (weylMomentumUnitary g complexOccupationVacuum)

theorem osGen_eq_exp (α : ℕ →₀ ℂ) :
    osGen α
      = Complex.exp (-(weylNormSq α / 2 : ℂ)) := by
  unfold osGen
  rw [inner_vacuum_apply,
    weylDisplacement_vacuum_apply_zero]

theorem osGen_eq_ofReal_exp (α : ℕ →₀ ℂ) :
    osGen α
      = ((Real.exp (-(weylNormSq α / 2)) : ℝ) : ℂ) := by
  rw [osGen_eq_exp, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem osFieldGen_eq_osGen (f : ℕ →₀ ℝ) :
    osFieldGen f
      = osGen (Complex.I • complexOfRealTest f) :=
  rfl

theorem osMomentumGen_eq_osGen (g : ℕ →₀ ℝ) :
    osMomentumGen g
      = osGen ((-1 / 2 : ℝ) • complexOfRealTest g) :=
  rfl

theorem weylNormSq_field_test (f : ℕ →₀ ℝ) :
    weylNormSq (Complex.I • complexOfRealTest f)
      = testInner f f := by
  rw [weylNormSq_smul_complex,
    weylNormSq_complexOfRealTest]
  simp

theorem weylNormSq_momentum_test (g : ℕ →₀ ℝ) :
    weylNormSq ((-1 / 2 : ℝ) • complexOfRealTest g)
      = testInner g g / 4 := by
  rw [weylNormSq_real_smul,
    weylNormSq_complexOfRealTest]
  ring

theorem osFieldGen_eq_exp (f : ℕ →₀ ℝ) :
    osFieldGen f
      = ((Real.exp (-(testInner f f / 2)) : ℝ) : ℂ) := by
  rw [osFieldGen_eq_osGen, osGen_eq_ofReal_exp,
    weylNormSq_field_test]

theorem osMomentumGen_eq_exp (g : ℕ →₀ ℝ) :
    osMomentumGen g
      = ((Real.exp (-(testInner g g / 8)) : ℝ) : ℂ) := by
  rw [osMomentumGen_eq_osGen, osGen_eq_ofReal_exp,
    weylNormSq_momentum_test]
  congr 2
  ring

/-! ## Regularity and growth (finite E0) -/

theorem osGen_zero : osGen 0 = 1 := by
  rw [osGen_eq_ofReal_exp]
  simp [weylNormSq]

theorem osFieldGen_zero : osFieldGen 0 = 1 := by
  rw [osFieldGen_eq_exp]
  simp [testInner]

theorem osMomentumGen_zero : osMomentumGen 0 = 1 := by
  rw [osMomentumGen_eq_exp]
  simp [testInner]

theorem osGen_re (α : ℕ →₀ ℂ) :
    (osGen α).re = Real.exp (-(weylNormSq α / 2)) := by
  rw [osGen_eq_ofReal_exp]
  simp only [Complex.ofReal_re]

theorem osGen_im (α : ℕ →₀ ℂ) : (osGen α).im = 0 := by
  rw [osGen_eq_ofReal_exp]
  simp only [Complex.ofReal_im]

theorem osGen_re_pos (α : ℕ →₀ ℂ) : 0 < (osGen α).re := by
  rw [osGen_re]
  exact Real.exp_pos _

theorem norm_osGen (α : ℕ →₀ ℂ) :
    ‖osGen α‖ = Real.exp (-(weylNormSq α / 2)) := by
  rw [osGen_eq_ofReal_exp]
  simp only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

theorem norm_osGen_le_one (α : ℕ →₀ ℂ) :
    ‖osGen α‖ ≤ 1 := by
  rw [norm_osGen]
  apply Real.exp_le_one_iff.mpr
  have h := weylNormSq_nonneg α
  linarith

theorem osGen_re_le_one (α : ℕ →₀ ℂ) :
    (osGen α).re ≤ 1 := by
  rw [osGen_re]
  apply Real.exp_le_one_iff.mpr
  have h := weylNormSq_nonneg α
  linarith

theorem osGen_ne_zero (α : ℕ →₀ ℂ) : osGen α ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  rw [osGen_re] at hre
  simp only [Complex.zero_re] at hre
  exact (Real.exp_pos _).ne' hre

theorem osGen_eq_one_iff {α : ℕ →₀ ℂ} :
    osGen α = 1 ↔ α = 0 := by
  constructor
  · intro h
    have hre := congrArg Complex.re h
    rw [osGen_re] at hre
    simp only [Complex.one_re] at hre
    have hexp : Real.exp (-(weylNormSq α / 2))
        = Real.exp 0 := by
      rw [hre]
      simp
    have harg := Real.exp_injective hexp
    have hnorm : weylNormSq α = 0 := by linarith
    exact weylNormSq_eq_zero_iff.mp hnorm
  · intro h
    rw [h]
    exact osGen_zero

theorem osGen_re_lt_one_of_ne_zero {α : ℕ →₀ ℂ}
    (hα : α ≠ 0) : (osGen α).re < 1 := by
  rw [osGen_re]
  apply Real.exp_lt_one_iff.mpr
  have h := weylNormSq_pos_of_ne_zero hα
  linarith

/-- Growth/regularity modulus at the origin:
`|1 - Z(α)| ≤ ‖α‖²/2`. -/
theorem norm_one_sub_osGen_le (α : ℕ →₀ ℂ) :
    ‖1 - osGen α‖ ≤ weylNormSq α / 2 := by
  have hform : (1 : ℂ) - osGen α
      = ((1 - Real.exp (-(weylNormSq α / 2)) : ℝ) : ℂ) := by
    rw [osGen_eq_ofReal_exp]
    push_cast
    ring
  rw [hform]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  have hnn := weylNormSq_nonneg α
  have hexp_le : Real.exp (-(weylNormSq α / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have habs : 0 ≤ 1 - Real.exp (-(weylNormSq α / 2)) := by
    linarith [Real.exp_pos (-(weylNormSq α / 2))]
  rw [abs_of_nonneg habs]
  have h := Real.add_one_le_exp (-(weylNormSq α / 2))
  linarith

theorem osGen_neg (α : ℕ →₀ ℂ) :
    osGen (-α) = osGen α := by
  rw [osGen_eq_ofReal_exp, osGen_eq_ofReal_exp,
    weylNormSq_neg]

theorem osGen_real_smul (t : ℝ) (α : ℕ →₀ ℂ) :
    osGen (t • α)
      = ((Real.exp (-(t ^ 2 * weylNormSq α / 2)) : ℝ)
          : ℂ) := by
  rw [osGen_eq_ofReal_exp, weylNormSq_real_smul]

/-- Generic Gaussian scaling derivative, the regularity
engine: for `c ≥ 0`, `t ↦ exp(-t²c/2)` differentiates to
`-(tc) exp(-t²c/2)`. -/
theorem hasDerivAt_gaussian_scaling (c : ℝ) (t : ℝ) :
    HasDerivAt
      (fun t : ℝ =>
        ((Real.exp (-(t ^ 2 * c / 2)) : ℝ) : ℂ))
      (-((t * c : ℝ) : ℂ)
        * ((Real.exp (-(t ^ 2 * c / 2)) : ℝ) : ℂ)) t := by
  have hreal : HasDerivAt
      (fun t : ℝ => Real.exp (-(t ^ 2 * c / 2)))
      (-(t * c) * Real.exp (-(t ^ 2 * c / 2))) t := by
    have hinner : HasDerivAt
        (fun t : ℝ => -(t ^ 2 * c / 2)) (-(t * c)) t := by
      have h := ((hasDerivAt_pow 2 t).mul_const c).div_const 2
      have hneg := h.neg
      refine hneg.congr_deriv ?_
      ring
    have h := (Real.hasDerivAt_exp _).comp t hinner
    refine h.congr_deriv ?_
    ring
  have h := hreal.ofReal_comp
  refine h.congr_deriv ?_
  push_cast
  ring

theorem hasDerivAt_osGen_real_smul (α : ℕ →₀ ℂ)
    (t : ℝ) :
    HasDerivAt (fun t : ℝ => osGen (t • α))
      (-((t * weylNormSq α : ℝ) : ℂ) * osGen (t • α)) t := by
  have hfun : (fun t : ℝ => osGen (t • α))
      = fun t : ℝ =>
        ((Real.exp (-(t ^ 2 * weylNormSq α / 2)) : ℝ)
          : ℂ) :=
    funext fun t => osGen_real_smul t α
  rw [hfun]
  refine (hasDerivAt_gaussian_scaling
    (weylNormSq α) t).congr_deriv ?_
  rw [osGen_real_smul]

theorem continuous_osGen_real_smul (α : ℕ →₀ ℂ) :
    Continuous fun t : ℝ => osGen (t • α) :=
  continuous_iff_continuousAt.mpr
    fun t => (hasDerivAt_osGen_real_smul α t).continuousAt

theorem hasDerivAt_osGen_real_smul_zero (α : ℕ →₀ ℂ) :
    HasDerivAt (fun t : ℝ => osGen (t • α)) 0 0 := by
  have h := hasDerivAt_osGen_real_smul α 0
  simpa using h

/-- Derivative growth bound, crude form. -/
theorem norm_osGen_deriv_le (α : ℕ →₀ ℂ) (t : ℝ) :
    ‖-((t * weylNormSq α : ℝ) : ℂ) * osGen (t • α)‖
      ≤ |t| * weylNormSq α := by
  rw [norm_mul, norm_neg]
  have h1 : ‖((t * weylNormSq α : ℝ) : ℂ)‖
      = |t| * weylNormSq α := by
    simp [Complex.norm_real, abs_mul,
      abs_of_nonneg (weylNormSq_nonneg α)]
  rw [h1]
  calc |t| * weylNormSq α * ‖osGen (t • α)‖
      ≤ |t| * weylNormSq α * 1 := by
        apply mul_le_mul_of_nonneg_left
          (norm_osGen_le_one _)
        exact mul_nonneg (abs_nonneg _)
          (weylNormSq_nonneg α)
    _ = |t| * weylNormSq α := mul_one _

/-- Derivative growth bound, decay form: away from the
origin the derivative decays like `2/|t|`. -/
theorem norm_osGen_deriv_le_of_ne_zero
    (α : ℕ →₀ ℂ) {t : ℝ} (ht : t ≠ 0) :
    ‖-((t * weylNormSq α : ℝ) : ℂ) * osGen (t • α)‖
      ≤ 2 / |t| := by
  by_cases hα : α = 0
  · subst hα
    simp [weylNormSq, div_nonneg, abs_nonneg]
  · have hB := weylNormSq_pos_of_ne_zero hα
    rw [norm_mul, norm_neg]
    have h1 : ‖((t * weylNormSq α : ℝ) : ℂ)‖
        = |t| * weylNormSq α := by
      simp [Complex.norm_real, abs_mul,
        abs_of_nonneg (weylNormSq_nonneg α)]
    rw [h1, norm_osGen, weylNormSq_real_smul]
    have hy : (0:ℝ) < t ^ 2 * weylNormSq α / 2 := by
      positivity
    have hexp : Real.exp (-(t ^ 2 * weylNormSq α / 2))
        ≤ 2 / (t ^ 2 * weylNormSq α) := by
      have hle : t ^ 2 * weylNormSq α / 2
          ≤ Real.exp (t ^ 2 * weylNormSq α / 2) := by
        have h := Real.add_one_le_exp
          (t ^ 2 * weylNormSq α / 2)
        linarith
      rw [Real.exp_neg]
      calc (Real.exp (t ^ 2 * weylNormSq α / 2))⁻¹
          ≤ (t ^ 2 * weylNormSq α / 2)⁻¹ := by
            apply inv_anti₀ hy hle
        _ = 2 / (t ^ 2 * weylNormSq α) := by
            field_simp
    calc |t| * weylNormSq α
          * Real.exp (-(t ^ 2 * weylNormSq α / 2))
        ≤ |t| * weylNormSq α
            * (2 / (t ^ 2 * weylNormSq α)) := by
          apply mul_le_mul_of_nonneg_left hexp
          positivity
      _ = 2 / |t| := by
          field_simp
          rw [sq_abs]

/-! ## Field/momentum generating derivatives:
one-point vanishes, two-point is the second derivative -/

theorem osFieldGen_real_smul (t : ℝ) (f : ℕ →₀ ℝ) :
    osFieldGen (t • f)
      = ((Real.exp (-(t ^ 2 * testInner f f / 2)) : ℝ)
          : ℂ) := by
  rw [osFieldGen_eq_exp]
  congr 2
  have h : testInner (t • f) (t • f)
      = t ^ 2 * testInner f f := by
    rw [testInner_eq_sum_union (t • f) (t • f)
        (s := f.support) ?_,
      testInner_eq_sum_union f f (s := f.support)
        (Finset.Subset.refl _), Finset.mul_sum]
    · apply Finset.sum_congr rfl
      intro i _
      simp [Finsupp.smul_apply, smul_eq_mul]
      ring
    · intro i hi
      rw [Finsupp.mem_support_iff] at hi ⊢
      intro h0
      apply hi
      simp [Finsupp.smul_apply, smul_eq_mul, h0]
  rw [h]

theorem osMomentumGen_real_smul (t : ℝ) (g : ℕ →₀ ℝ) :
    osMomentumGen (t • g)
      = ((Real.exp
          (-(t ^ 2 * (testInner g g / 4) / 2)) : ℝ) : ℂ) := by
  rw [osMomentumGen_eq_exp]
  congr 2
  have h : testInner (t • g) (t • g)
      = t ^ 2 * testInner g g := by
    rw [testInner_eq_sum_union (t • g) (t • g)
        (s := g.support) ?_,
      testInner_eq_sum_union g g (s := g.support)
        (Finset.Subset.refl _), Finset.mul_sum]
    · apply Finset.sum_congr rfl
      intro i _
      simp [Finsupp.smul_apply, smul_eq_mul]
      ring
    · intro i hi
      rw [Finsupp.mem_support_iff] at hi ⊢
      intro h0
      apply hi
      simp [Finsupp.smul_apply, smul_eq_mul, h0]
  rw [h]
  ring

theorem hasDerivAt_osFieldGen_smul (f : ℕ →₀ ℝ)
    (t : ℝ) :
    HasDerivAt (fun t : ℝ => osFieldGen (t • f))
      (-((t * testInner f f : ℝ) : ℂ)
        * osFieldGen (t • f)) t := by
  have hfun : (fun t : ℝ => osFieldGen (t • f))
      = fun t : ℝ =>
        ((Real.exp (-(t ^ 2 * testInner f f / 2)) : ℝ)
          : ℂ) :=
    funext fun t => osFieldGen_real_smul t f
  rw [hfun]
  refine (hasDerivAt_gaussian_scaling
    (testInner f f) t).congr_deriv ?_
  rw [osFieldGen_real_smul]

theorem hasDerivAt_osMomentumGen_smul (g : ℕ →₀ ℝ)
    (t : ℝ) :
    HasDerivAt (fun t : ℝ => osMomentumGen (t • g))
      (-((t * (testInner g g / 4) : ℝ) : ℂ)
        * osMomentumGen (t • g)) t := by
  have hfun : (fun t : ℝ => osMomentumGen (t • g))
      = fun t : ℝ =>
        ((Real.exp
            (-(t ^ 2 * (testInner g g / 4) / 2)) : ℝ)
          : ℂ) :=
    funext fun t => osMomentumGen_real_smul t g
  rw [hfun]
  refine (hasDerivAt_gaussian_scaling
    (testInner g g / 4) t).congr_deriv ?_
  rw [osMomentumGen_real_smul]

/-- One-point function vanishes: first derivative at zero. -/
theorem hasDerivAt_osFieldGen_zero (f : ℕ →₀ ℝ) :
    HasDerivAt (fun t : ℝ => osFieldGen (t • f)) 0 0 := by
  have h := hasDerivAt_osFieldGen_smul f 0
  simpa using h

theorem hasDerivAt_osMomentumGen_zero (g : ℕ →₀ ℝ) :
    HasDerivAt (fun t : ℝ => osMomentumGen (t • g)) 0 0 := by
  have h := hasDerivAt_osMomentumGen_smul g 0
  simpa using h

/-- Two-point function as second derivative: field form
`-⟨f,f⟩`, the ledger-364 `⟨Ω, φ(f)φ(f)Ω⟩ = ⟨f,f⟩` with
the generating-functional sign. -/
theorem hasDerivAt_deriv_osFieldGen_zero (f : ℕ →₀ ℝ) :
    HasDerivAt
      (deriv fun t : ℝ => osFieldGen (t • f))
      (-(testInner f f : ℂ)) 0 := by
  have hderiv_eq :
      (deriv fun t : ℝ => osFieldGen (t • f))
        = fun t : ℝ =>
          -((t * testInner f f : ℝ) : ℂ)
            * osFieldGen (t • f) :=
    funext fun t =>
      (hasDerivAt_osFieldGen_smul f t).deriv
  rw [hderiv_eq]
  have h1 : HasDerivAt
      (fun t : ℝ => -((t * testInner f f : ℝ) : ℂ))
      (-(testInner f f : ℂ)) 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).mul_const
      (testInner f f)).ofReal_comp.neg
    refine h.congr_deriv ?_
    push_cast
    ring
  have h2 := hasDerivAt_osFieldGen_zero f
  have hprod := h1.mul h2
  refine hprod.congr_deriv ?_
  simp [osFieldGen_zero]

/-- Two-point function as second derivative: momentum form
`-⟨g,g⟩/4`, matching ledger-364
`⟨Ω, π(g)π(g)Ω⟩ = ⟨g,g⟩/4` with sign. -/
theorem hasDerivAt_deriv_osMomentumGen_zero
    (g : ℕ →₀ ℝ) :
    HasDerivAt
      (deriv fun t : ℝ => osMomentumGen (t • g))
      (-((testInner g g / 4 : ℝ) : ℂ)) 0 := by
  have hderiv_eq :
      (deriv fun t : ℝ => osMomentumGen (t • g))
        = fun t : ℝ =>
          -((t * (testInner g g / 4) : ℝ) : ℂ)
            * osMomentumGen (t • g) :=
    funext fun t =>
      (hasDerivAt_osMomentumGen_smul g t).deriv
  rw [hderiv_eq]
  have h1 : HasDerivAt
      (fun t : ℝ =>
        -((t * (testInner g g / 4) : ℝ) : ℂ))
      (-((testInner g g / 4 : ℝ) : ℂ)) 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).mul_const
      (testInner g g / 4)).ofReal_comp.neg
    refine h.congr_deriv ?_
    push_cast
    ring
  have h2 := hasDerivAt_osMomentumGen_zero g
  have hprod := h1.mul h2
  refine hprod.congr_deriv ?_
  simp [osMomentumGen_zero]

theorem norm_osFieldGen_le_one (f : ℕ →₀ ℝ) :
    ‖osFieldGen f‖ ≤ 1 := by
  rw [osFieldGen_eq_osGen]
  exact norm_osGen_le_one _

theorem norm_osMomentumGen_le_one (g : ℕ →₀ ℝ) :
    ‖osMomentumGen g‖ ≤ 1 := by
  rw [osMomentumGen_eq_osGen]
  exact norm_osGen_le_one _

/-! ## Coherent inner product and reflection positivity
(finite E2) -/

/-- Coherent overlap in generating form:
`⟨W(α)Ω, W(β)Ω⟩ = exp(i Im⟨α,β⟩) Z(β - α)`. -/
theorem inner_coherent_vacuum (α β : ℕ →₀ ℂ) :
    inner ℂ (weylDisplacement α complexOccupationVacuum)
        (weylDisplacement β complexOccupationVacuum)
      = Complex.exp
            (Complex.I * (weylTestInner α β).im)
          * osGen (β - α) := by
  rw [weylDisplacement_adjoint_inner α
    complexOccupationVacuum
    (weylDisplacement β complexOccupationVacuum),
    weylDisplacement_mul]
  rw [inner_smul_right]
  have hgen : inner ℂ complexOccupationVacuum
        (weylDisplacement (-α + β)
          complexOccupationVacuum)
      = osGen (β - α) := by
    have harg : -α + β = β - α := by abel
    rw [harg]
    rfl
  rw [hgen, weylTestInner_neg_left]
  congr 1
  congr 1
  simp

theorem norm_inner_coherent_vacuum (α β : ℕ →₀ ℂ) :
    ‖inner ℂ
        (weylDisplacement α complexOccupationVacuum)
        (weylDisplacement β complexOccupationVacuum)‖
      = Real.exp (-(weylNormSq (β - α) / 2)) := by
  rw [inner_coherent_vacuum, norm_mul, norm_osGen]
  have hphase : ‖Complex.exp
      (Complex.I * (weylTestInner α β).im)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [hphase, one_mul]

theorem inner_coherent_vacuum_self (α : ℕ →₀ ℂ) :
    inner ℂ (weylDisplacement α complexOccupationVacuum)
        (weylDisplacement α complexOccupationVacuum)
      = 1 := by
  rw [weylDisplacement_inner]
  exact complexInner_vacuum_self

/-- Reflected diagonal is a nonnegative real:
`⟨W(-α)Ω, W(α)Ω⟩ = Z(α + α)`. -/
theorem inner_reflected_coherent_vacuum (α : ℕ →₀ ℂ) :
    inner ℂ (weylDisplacement (-α)
        complexOccupationVacuum)
        (weylDisplacement α complexOccupationVacuum)
      = osGen (α + α) := by
  rw [inner_coherent_vacuum]
  have him : (weylTestInner (-α) α).im = 0 := by
    rw [weylTestInner_neg_left, weylTestInner_self]
    simp
  have harg : α - -α = α + α := by abel
  rw [him, harg]
  simp

theorem inner_reflected_coherent_vacuum_nonneg
    (α : ℕ →₀ ℂ) :
    0 ≤ (inner ℂ (weylDisplacement (-α)
        complexOccupationVacuum)
        (weylDisplacement α
          complexOccupationVacuum)).re
      ∧ (inner ℂ (weylDisplacement (-α)
          complexOccupationVacuum)
          (weylDisplacement α
            complexOccupationVacuum)).im = 0 := by
  rw [inner_reflected_coherent_vacuum]
  exact ⟨le_of_lt (osGen_re_pos _), osGen_im _⟩

/-- Reflection positivity, finite Gram form: for any finite
family of test sequences and coefficients, the reflected
Gram sum is a squared norm, hence a nonnegative real. This
is the finite shadow of E2; it is not positive-time Schwartz
reflection positivity. -/
theorem os_reflectionPositive_gram
    {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (α : ι → ℕ →₀ ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∑ i ∈ s, ∑ j ∈ s,
        (starRingEnd ℂ) (c i) * c j
          * inner ℂ
              (weylDisplacement (α i)
                complexOccupationVacuum)
              (weylDisplacement (α j)
                complexOccupationVacuum))
        = (r : ℂ) := by
  refine ⟨(inner ℂ
        (∑ i ∈ s, c i
          • weylDisplacement (α i)
              complexOccupationVacuum)
        (∑ i ∈ s, c i
          • weylDisplacement (α i)
              complexOccupationVacuum)).re,
    by simpa using inner_self_nonneg (𝕜 := ℂ),
    ?_⟩
  refine Eq.trans (b := inner ℂ
      (∑ i ∈ s, c i
        • weylDisplacement (α i) complexOccupationVacuum)
      (∑ i ∈ s, c i
        • weylDisplacement (α i)
            complexOccupationVacuum)) ?_ ?_
  · rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_smul_left, inner_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_smul_right]
    ring
  · have him := inner_self_im (𝕜 := ℂ)
      (∑ i ∈ s, c i
        • weylDisplacement (α i) complexOccupationVacuum)
    apply Complex.ext
    · simp
    · simpa using him

/-- Positive-definiteness of the generating kernel:
the Gram sum in `Z` form is a nonnegative real. -/
theorem osGen_positiveDefinite
    {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (α : ι → ℕ →₀ ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∑ i ∈ s, ∑ j ∈ s,
        (starRingEnd ℂ) (c i) * c j
          * (Complex.exp
              (Complex.I
                * (weylTestInner (α i) (α j)).im)
            * osGen (α j - α i)))
        = (r : ℂ) := by
  obtain ⟨r, hr, hsum⟩ :=
    os_reflectionPositive_gram s c α
  refine ⟨r, hr, ?_⟩
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_coherent_vacuum]

/-- Reflected Gram form: the reflected family
`W(-αᵢ)Ω` has positive semidefinite Gram form. The mixed
pairing `W(-αᵢ)Ω` against `W(αⱼ)Ω` is NOT positive
semidefinite in general — see the kill
`mixed_reflected_gram_not_psd` below; reflection positivity
is a Gram form, not a cross form. -/
theorem os_reflectionPositive_reflected_gram
    {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (α : ι → ℕ →₀ ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∑ i ∈ s, ∑ j ∈ s,
        (starRingEnd ℂ) (c i) * c j
          * inner ℂ
              (weylDisplacement (-α i)
                complexOccupationVacuum)
              (weylDisplacement (-α j)
                complexOccupationVacuum))
        = (r : ℂ) := by
  refine ⟨(inner ℂ
        (∑ i ∈ s, c i
          • weylDisplacement (-α i)
              complexOccupationVacuum)
        (∑ i ∈ s, c i
          • weylDisplacement (-α i)
              complexOccupationVacuum)).re,
    by simpa using inner_self_nonneg (𝕜 := ℂ),
    ?_⟩
  refine Eq.trans (b := inner ℂ
      (∑ i ∈ s, c i
        • weylDisplacement (-α i)
            complexOccupationVacuum)
      (∑ i ∈ s, c i
        • weylDisplacement (-α i)
            complexOccupationVacuum)) ?_ ?_
  · rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_smul_left, inner_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_smul_right]
    ring
  · have him := inner_self_im (𝕜 := ℂ)
      (∑ i ∈ s, c i
        • weylDisplacement (-α i)
            complexOccupationVacuum)
    apply Complex.ext
    · simp
    · simpa using him

/-- Kill: the mixed reflected cross form
`∑ᵢⱼ conj(cᵢ) cⱼ ⟨W(-αᵢ)Ω, W(αⱼ)Ω⟩` is not positive
semidefinite. With `α = (a, -a)`, `c = (1, -1)`, `a ≠ 0`
the sum is `2 Z(a + a) - 2 < 0`. Reflection positivity
cannot be stated as a cross form between reflected and
unreflected families; the Gram form above is the correct
finite statement. -/
theorem mixed_reflected_gram_not_psd
    {a : ℕ →₀ ℂ} (ha : a ≠ 0) :
    ¬ ∃ r : ℝ, 0 ≤ r ∧
      (∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ,
        (starRingEnd ℂ) (![1, -1] i : ℂ) * ![1, -1] j
          * inner ℂ
              (weylDisplacement (-![a, -a] i)
                complexOccupationVacuum)
              (weylDisplacement (![a, -a] j)
                complexOccupationVacuum))
        = (r : ℂ) := by
  rintro ⟨r, hr, hsum⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two] at hsum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, neg_neg] at hsum
  have h11 : inner ℂ
        (weylDisplacement (-a) complexOccupationVacuum)
        (weylDisplacement a complexOccupationVacuum)
      = osGen (a + a) :=
    inner_reflected_coherent_vacuum a
  have h12 : inner ℂ
        (weylDisplacement (-a) complexOccupationVacuum)
        (weylDisplacement (-a) complexOccupationVacuum)
      = 1 := inner_coherent_vacuum_self (-a)
  have h21 : inner ℂ
        (weylDisplacement a complexOccupationVacuum)
        (weylDisplacement a complexOccupationVacuum)
      = 1 := inner_coherent_vacuum_self a
  have h22 : inner ℂ
        (weylDisplacement a complexOccupationVacuum)
        (weylDisplacement (-a) complexOccupationVacuum)
      = osGen (a + a) := by
    have h := inner_reflected_coherent_vacuum (-a)
    rw [neg_neg] at h
    rw [h]
    have harg : -a + -a = -(a + a) := by abel
    rw [harg, osGen_neg]
  rw [h11, h12, h21, h22] at hsum
  have hre := congrArg Complex.re hsum
  simp [osGen_re] at hre
  have hlt : Real.exp (-(weylNormSq (a + a) / 2)) < 1 := by
    rw [← osGen_re]
    exact osGen_re_lt_one_of_ne_zero (α := a + a) (by
      intro h0
      apply ha
      ext i
      have hi := congrFun (congrArg DFunLike.coe h0) i
      simp only [Finsupp.add_apply, Finsupp.coe_zero,
        Pi.zero_apply] at hi ⊢
      have h2 : (2 : ℂ) * a i = 0 := by
        linear_combination hi
      simpa using h2)
  nlinarith

theorem osGen_osReflectTest (α : ℕ →₀ ℂ) :
    osGen (osReflectTest α) = osGen α := by
  rw [osGen_eq_ofReal_exp, osGen_eq_ofReal_exp,
    weylNormSq_osReflectTest]

/-! ## Euclidean covariance, finite shadow (E1/E3) -/

theorem osGen_osPermTest (σ : Equiv.Perm ℕ)
    (α : ℕ →₀ ℂ) :
    osGen (osPermTest σ α) = osGen α := by
  rw [osGen_eq_ofReal_exp, osGen_eq_ofReal_exp,
    weylNormSq_osPermTest]

theorem osGen_unit_phase_smul {u : ℂ} (hu : ‖u‖ = 1)
    (α : ℕ →₀ ℂ) :
    osGen (u • α) = osGen α := by
  rw [osGen_eq_ofReal_exp, osGen_eq_ofReal_exp,
    weylNormSq_smul_complex, hu]
  simp

/-- Gram kernel is permutation covariant: permuting all
modes leaves every coherent overlap unchanged (finite
E1/E3 shadow). -/
theorem inner_coherent_osPermTest (σ : Equiv.Perm ℕ)
    (α β : ℕ →₀ ℂ) :
    inner ℂ
        (weylDisplacement (osPermTest σ α)
          complexOccupationVacuum)
        (weylDisplacement (osPermTest σ β)
          complexOccupationVacuum)
      = inner ℂ
          (weylDisplacement α complexOccupationVacuum)
          (weylDisplacement β
            complexOccupationVacuum) := by
  rw [inner_coherent_vacuum, inner_coherent_vacuum,
    weylTestInner_osPermTest]
  congr 1
  have hsub : osPermTest σ β - osPermTest σ α
      = osPermTest σ (β - α) := by
    ext i
    by_cases hi : ∃ j, σ j = i
    · obtain ⟨j, rfl⟩ := hi
      simp [Finsupp.sub_apply, osPermTest_apply]
    · have h1 : osPermTest σ β i = 0 := by
        by_contra hne
        apply hi
        exact ⟨σ.symm i, Equiv.apply_symm_apply σ i⟩
      have h2 : osPermTest σ α i = 0 := by
        by_contra hne
        apply hi
        exact ⟨σ.symm i, Equiv.apply_symm_apply σ i⟩
      have h3 : osPermTest σ (β - α) i = 0 := by
        by_contra hne
        apply hi
        exact ⟨σ.symm i, Equiv.apply_symm_apply σ i⟩
      simp [Finsupp.sub_apply, h1, h2, h3]
  rw [hsub, osGen_osPermTest]

/-- Field covariance under any real test transformation
preserving `⟨f,f⟩` (the finite orthogonal group shadow). -/
theorem osFieldGen_covariant_of_preserves
    (T : (ℕ →₀ ℝ) → (ℕ →₀ ℝ))
    (hT : ∀ f, testInner (T f) (T f) = testInner f f)
    (f : ℕ →₀ ℝ) :
    osFieldGen (T f) = osFieldGen f := by
  rw [osFieldGen_eq_exp, osFieldGen_eq_exp, hT]

theorem osMomentumGen_covariant_of_preserves
    (T : (ℕ →₀ ℝ) → (ℕ →₀ ℝ))
    (hT : ∀ f, testInner (T f) (T f) = testInner f f)
    (f : ℕ →₀ ℝ) :
    osMomentumGen (T f) = osMomentumGen f := by
  rw [osMomentumGen_eq_exp, osMomentumGen_eq_exp, hT]

theorem osFieldGen_neg (f : ℕ →₀ ℝ) :
    osFieldGen (-f) = osFieldGen f := by
  apply osFieldGen_covariant_of_preserves
    (fun f => -f) _ f
  intro g
  rw [testInner_eq_sum_union (-g) (-g)
      (s := g.support) ?_,
    testInner_eq_sum_union g g (s := g.support)
      (Finset.Subset.refl _)]
  · apply Finset.sum_congr rfl
    intro i _
    simp
  · intro i hi
    rwa [Finsupp.support_neg] at hi

/-! ## Vacuum uniqueness, finite form -/

theorem complexOccupationVacuum_mem_fieldDomainAt
    (i : ℕ) :
    complexOccupationVacuum ∈ complexFieldDomainAt i :=
  complexFinite_le_fieldDomainAt i
    complexOccupationVacuum_mem_finiteSupportDomain

theorem complexOccupationVacuum_apply_zero :
    complexOccupationVacuum 0 = 1 := by
  have h := inner_vacuum_apply complexOccupationVacuum
  rw [complexInner_vacuum_self] at h
  exact h.symm

theorem annihilation_smul_vacuum (c : ℂ) (i : ℕ) :
    complexAnnihilationOperatorAt i
        ⟨c • complexOccupationVacuum,
          Submodule.smul_mem _ c
            (complexOccupationVacuum_mem_fieldDomainAt
              i)⟩
      = 0 := by
  have hsub : (⟨c • complexOccupationVacuum,
        Submodule.smul_mem _ c
          (complexOccupationVacuum_mem_fieldDomainAt i)⟩
      : complexFieldDomainAt i)
      = c • ⟨complexOccupationVacuum,
          complexOccupationVacuum_mem_fieldDomainAt i⟩ :=
    Subtype.ext rfl
  rw [hsub]
  have h := map_smul
    (complexAnnihilationOperatorAt i).toFun c
    ⟨complexOccupationVacuum,
      complexOccupationVacuum_mem_fieldDomainAt i⟩
  rw [show complexAnnihilationOperatorAt i
        (c • ⟨complexOccupationVacuum,
          complexOccupationVacuum_mem_fieldDomainAt i⟩)
      = (complexAnnihilationOperatorAt i).toFun
          (c • ⟨complexOccupationVacuum,
            complexOccupationVacuum_mem_fieldDomainAt
              i⟩) from rfl, h,
    show (complexAnnihilationOperatorAt i).toFun
        ⟨complexOccupationVacuum,
          complexOccupationVacuum_mem_fieldDomainAt i⟩
      = 0 from
      complexAnnihilationOperatorAt_vacuum i _,
    smul_zero]

/-- Vacuum uniqueness, finite form: annihilated by every
mode implies scalar multiple of the vacuum. -/
theorem eq_smul_vacuum_of_annihilated
    {y : ComplexOccupationHilbert}
    (hy_mem : ∀ i, y ∈ complexFieldDomainAt i)
    (hy : ∀ i, complexAnnihilationOperatorAt i
        ⟨y, hy_mem i⟩ = 0) :
    y = (y 0) • complexOccupationVacuum := by
  apply coherent_eq_of_apply_zero_eq
    (γ := 0) hy_mem _ _ _ _
  · intro i
    rw [hy i]
    simp
  · intro i
    exact Submodule.smul_mem _ _
      (complexOccupationVacuum_mem_fieldDomainAt i)
  · intro i
    rw [annihilation_smul_vacuum]
    simp
  · simp [complexOccupationVacuum_apply_zero]

/-- Unit annihilated vectors are exactly phases of the
vacuum. -/
theorem eq_phase_smul_vacuum_of_annihilated_unit
    {y : ComplexOccupationHilbert}
    (hy_mem : ∀ i, y ∈ complexFieldDomainAt i)
    (hy : ∀ i, complexAnnihilationOperatorAt i
        ⟨y, hy_mem i⟩ = 0)
    (hunit : ‖y‖ = 1) :
    ∃ c : ℂ, ‖c‖ = 1
      ∧ y = c • complexOccupationVacuum := by
  refine ⟨y 0, ?_,
    eq_smul_vacuum_of_annihilated hy_mem hy⟩
  have h := eq_smul_vacuum_of_annihilated hy_mem hy
  rw [h, norm_smul, complexOccupationVacuum_norm,
    mul_one] at hunit
  exact hunit

theorem weylDisplacement_vacuum_eq_vacuum_iff
    {α : ℕ →₀ ℂ} :
    weylDisplacement α complexOccupationVacuum
        = complexOccupationVacuum
      ↔ α = 0 := by
  constructor
  · intro h
    have hgen : osGen α = 1 := by
      unfold osGen
      rw [h]
      exact complexInner_vacuum_self
    exact osGen_eq_one_iff.mp hgen
  · intro h
    rw [h]
    exact weylDisplacement_zero _

/-- Coherent uniqueness read through the generating
functional: vacuum coordinate `Z(γ)` pins the coherent
eigenvector to `W(γ)Ω`. -/
theorem eq_weylDisplacement_vacuum_of_coherent
    {γ : ℕ →₀ ℂ} {y : ComplexOccupationHilbert}
    (hy_mem : ∀ i, y ∈ complexFieldDomainAt i)
    (hy : ∀ i, complexAnnihilationOperatorAt i
        ⟨y, hy_mem i⟩ = γ i • y)
    (h0 : y 0 = osGen γ) :
    y = weylDisplacement γ complexOccupationVacuum := by
  apply coherent_eq_of_apply_zero_eq hy_mem hy
    (fun i =>
      weylDisplacement_vacuum_mem_fieldDomainAt γ i)
    (fun i => weylDisplacement_vacuum_annihilation γ i)
  rw [h0]
  unfold osGen
  rw [inner_vacuum_apply]

/-! ## Cluster property, finite form (E4) -/

theorem osGen_add_of_re_inner_eq_zero
    {α β : ℕ →₀ ℂ}
    (h : (weylTestInner α β).re = 0) :
    osGen (α + β) = osGen α * osGen β := by
  rw [osGen_eq_ofReal_exp, osGen_eq_ofReal_exp,
    osGen_eq_ofReal_exp,
    weylNormSq_add_of_re_inner_eq_zero h,
    ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

theorem osGen_add_of_disjoint_support
    {α β : ℕ →₀ ℂ}
    (h : Disjoint α.support β.support) :
    osGen (α + β) = osGen α * osGen β :=
  osGen_add_of_re_inner_eq_zero (by
    rw [weylTestInner_eq_zero_of_disjoint_support h]
    simp)

theorem weylDisplacement_mul_vacuum_of_disjoint
    {α β : ℕ →₀ ℂ}
    (h : Disjoint α.support β.support) :
    weylDisplacement α
        (weylDisplacement β complexOccupationVacuum)
      = weylDisplacement (α + β)
          complexOccupationVacuum := by
  rw [weylDisplacement_mul,
    weylTestInner_eq_zero_of_disjoint_support h]
  simp

theorem inner_coherent_factor_of_disjoint
    {α β : ℕ →₀ ℂ}
    (h : Disjoint α.support β.support) :
    inner ℂ (weylDisplacement α complexOccupationVacuum)
        (weylDisplacement β complexOccupationVacuum)
      = osGen α * osGen β := by
  rw [inner_coherent_vacuum,
    weylTestInner_eq_zero_of_disjoint_support h]
  simp only [Complex.zero_im, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, one_mul]
  have hnorm : weylNormSq (β - α)
      = weylNormSq β + weylNormSq α := by
    have hdisj : Disjoint β.support (-α).support := by
      rw [Finsupp.support_neg]
      exact h.symm
    have hsub : β - α = β + (-α) := by abel
    rw [hsub,
      weylNormSq_add_of_disjoint_support hdisj,
      weylNormSq_neg]
  rw [osGen_eq_ofReal_exp, osGen_eq_ofReal_exp,
    osGen_eq_ofReal_exp, hnorm,
    ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

theorem weylTestInner_field_tests (f g : ℕ →₀ ℝ) :
    weylTestInner (Complex.I • complexOfRealTest f)
        (Complex.I • complexOfRealTest g)
      = (testInner f g : ℂ) := by
  rw [weylTestInner_smul_left, weylTestInner_smul_right,
    weylTestInner_complexOfRealTest]
  simp only [Complex.conj_I]
  linear_combination
    -(testInner f g : ℂ) * Complex.I_mul_I

/-- Field cluster factorization over orthogonal tests. -/
theorem osFieldGen_add_of_testInner_eq_zero
    {f g : ℕ →₀ ℝ} (h : testInner f g = 0) :
    osFieldGen (f + g)
      = osFieldGen f * osFieldGen g := by
  have harg : Complex.I • complexOfRealTest (f + g)
      = Complex.I • complexOfRealTest f
        + Complex.I • complexOfRealTest g := by
    rw [complexOfRealTest_add, smul_add]
  rw [osFieldGen_eq_osGen, osFieldGen_eq_osGen,
    osFieldGen_eq_osGen, harg]
  apply osGen_add_of_re_inner_eq_zero
  rw [weylTestInner_field_tests, h]
  simp

theorem weylTestInner_momentum_tests (f g : ℕ →₀ ℝ) :
    weylTestInner ((-1 / 2 : ℝ) • complexOfRealTest f)
        ((-1 / 2 : ℝ) • complexOfRealTest g)
      = ((testInner f g / 4 : ℝ) : ℂ) := by
  have hsmul : ∀ h : ℕ →₀ ℝ,
      (-1 / 2 : ℝ) • complexOfRealTest h
        = ((-1 / 2 : ℝ) : ℂ) • complexOfRealTest h := by
    intro h
    ext i
    simp [Finsupp.smul_apply, smul_eq_mul]
  rw [hsmul f, hsmul g, weylTestInner_smul_left,
    weylTestInner_smul_right,
    weylTestInner_complexOfRealTest]
  push_cast
  simp only [map_div₀, Complex.conj_ofReal, map_neg,
    map_one, map_ofNat]
  ring

/-- Momentum cluster factorization over orthogonal tests. -/
theorem osMomentumGen_add_of_testInner_eq_zero
    {f g : ℕ →₀ ℝ} (h : testInner f g = 0) :
    osMomentumGen (f + g)
      = osMomentumGen f * osMomentumGen g := by
  have harg : (-1 / 2 : ℝ) • complexOfRealTest (f + g)
      = (-1 / 2 : ℝ) • complexOfRealTest f
        + (-1 / 2 : ℝ) • complexOfRealTest g := by
    rw [complexOfRealTest_add, smul_add]
  rw [osMomentumGen_eq_osGen, osMomentumGen_eq_osGen,
    osMomentumGen_eq_osGen, harg]
  apply osGen_add_of_re_inner_eq_zero
  rw [weylTestInner_momentum_tests, h]
  simp

/-- Cluster decay under far scaling: `Z(tα) → 0`. -/
theorem tendsto_osGen_real_smul_atTop
    {α : ℕ →₀ ℂ} (hα : α ≠ 0) :
    Tendsto (fun t : ℝ => osGen (t • α)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hB := weylNormSq_pos_of_ne_zero hα
  have hnorm_eq : ∀ t : ℝ, ‖osGen (t • α)‖
      = Real.exp (-(t ^ 2 * weylNormSq α / 2)) := by
    intro t
    rw [norm_osGen, weylNormSq_real_smul]
  simp only [hnorm_eq]
  apply squeeze_zero_norm' (a := fun t : ℝ =>
    Real.exp (-t))
  · filter_upwards [eventually_ge_atTop
      (2 / weylNormSq α)] with t ht
    have htpos : 0 ≤ t := le_trans
      (by positivity : (0:ℝ) ≤ 2 / weylNormSq α) ht
    rw [Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hle : t ≤ t ^ 2 * weylNormSq α / 2 := by
      have h := mul_le_mul_of_nonneg_left ht htpos
      have h2 := mul_le_mul_of_nonneg_right h
        (le_of_lt hB)
      have heq : t * (2 / weylNormSq α) * weylNormSq α
          = t * 2 := by
        field_simp
      rw [heq] at h2
      nlinarith
    linarith
  · exact Real.tendsto_exp_neg_atTop_nhds_zero

theorem tendsto_osFieldGen_smul_atTop
    {f : ℕ →₀ ℝ} (hf : f ≠ 0) :
    Tendsto (fun t : ℝ => osFieldGen (t • f))
      atTop (𝓝 0) := by
  have hfun : (fun t : ℝ => osFieldGen (t • f))
      = fun t : ℝ =>
        osGen (t • (Complex.I • complexOfRealTest f)) := by
    funext t
    rw [osFieldGen_eq_osGen, complexOfRealTest_real_smul]
    congr 1
    ext i
    simp [Finsupp.smul_apply, smul_eq_mul]
    ring
  rw [hfun]
  apply tendsto_osGen_real_smul_atTop
  intro h0
  apply hf
  ext i
  have hi := congrFun (congrArg DFunLike.coe h0) i
  simp [Finsupp.smul_apply, smul_eq_mul,
    complexOfRealTest_apply] at hi
  exact_mod_cast hi

theorem tendsto_osMomentumGen_smul_atTop
    {g : ℕ →₀ ℝ} (hg : g ≠ 0) :
    Tendsto (fun t : ℝ => osMomentumGen (t • g))
      atTop (𝓝 0) := by
  have hfun : (fun t : ℝ => osMomentumGen (t • g))
      = fun t : ℝ =>
        osGen (t • ((-1 / 2 : ℝ)
          • complexOfRealTest g)) := by
    funext t
    rw [osMomentumGen_eq_osGen,
      complexOfRealTest_real_smul, smul_comm]
  rw [hfun]
  apply tendsto_osGen_real_smul_atTop
  intro h0
  apply hg
  ext i
  have hi := congrFun (congrArg DFunLike.coe h0) i
  simp [Finsupp.smul_apply, smul_eq_mul,
    complexOfRealTest_apply] at hi
  exact_mod_cast hi

/-- Disjoint coherent overlap clusters to zero under far
scaling of one factor. -/
theorem tendsto_inner_coherent_disjoint_smul_atTop
    {α β : ℕ →₀ ℂ} (hβ : β ≠ 0)
    (hdisj : Disjoint α.support β.support) :
    Tendsto
      (fun t : ℝ =>
        inner ℂ
          (weylDisplacement α complexOccupationVacuum)
          (weylDisplacement (t • β)
            complexOccupationVacuum))
      atTop (𝓝 0) := by
  have hfun : ∀ t : ℝ,
      inner ℂ
          (weylDisplacement α complexOccupationVacuum)
          (weylDisplacement (t • β)
            complexOccupationVacuum)
        = osGen α * osGen (t • β) := by
    intro t
    apply inner_coherent_factor_of_disjoint
    apply Disjoint.mono_right _ hdisj
    intro i hi
    rw [Finsupp.mem_support_iff] at hi ⊢
    intro h0
    apply hi
    simp [Finsupp.smul_apply, smul_eq_mul, h0]
  simp only [hfun]
  have h := (tendsto_osGen_real_smul_atTop hβ).const_mul
    (osGen α)
  simpa using h

/-! ## Kills, at full volume -/

/-- Kill: scaling by `2` is not a covariance. Finite
covariance is not covariance under all linear maps, and
a fortiori not continuum Euclidean covariance. -/
theorem osGen_two_smul_ne_of_ne_zero
    {α : ℕ →₀ ℂ} (hα : α ≠ 0) :
    osGen ((2 : ℂ) • α) ≠ osGen α := by
  intro h
  have hre := congrArg Complex.re h
  rw [osGen_re, osGen_re, weylNormSq_smul_complex] at hre
  simp only [Complex.norm_two] at hre
  have hB := weylNormSq_pos_of_ne_zero hα
  have hexp : Real.exp (-(2 ^ 2 * weylNormSq α / 2))
      = Real.exp (-(weylNormSq α / 2)) := hre
  have harg := Real.exp_injective hexp
  nlinarith

/-- Kill: `Z` does not determine the test sequence; sign
(and phase) information is invisible to the generating
functional alone. -/
theorem osGen_not_injective_of_ne_zero
    {α : ℕ →₀ ℂ} (hα : α ≠ 0) :
    osGen (-α) = osGen α ∧ -α ≠ α := by
  refine ⟨osGen_neg α, ?_⟩
  intro h
  apply hα
  ext i
  have hi := congrFun (congrArg DFunLike.coe h) i
  simp only [Finsupp.neg_apply, Finsupp.coe_zero,
    Pi.zero_apply] at hi ⊢
  have h2 : (2 : ℂ) * α i = 0 := by
    linear_combination -hi
  simpa using h2

/-- Kill: factorization fails without separation. The
Gaussian defect `Z(α+α) ≠ Z(α)²` at zero separation is
exactly why cluster needs disjointness/orthogonality or
far separation; finite cluster does not imply continuum
clustering. -/
theorem osGen_add_self_ne_sq_of_ne_zero
    {α : ℕ →₀ ℂ} (hα : α ≠ 0) :
    osGen (α + α) ≠ osGen α * osGen α := by
  intro h
  have hre := congrArg Complex.re h
  have hnorm : weylNormSq (α + α)
      = 4 * weylNormSq α := by
    have h2 : α + α = (2 : ℂ) • α := by
      ext i
      simp
      ring
    rw [h2, weylNormSq_smul_complex]
    simp only [Complex.norm_two]
    ring
  rw [osGen_re, hnorm] at hre
  have hprod : (osGen α * osGen α).re
      = Real.exp (-(weylNormSq α)) := by
    rw [osGen_eq_ofReal_exp, ← Complex.ofReal_mul,
      ← Real.exp_add]
    simp only [Complex.ofReal_re]
    congr 1
    ring
  rw [hprod] at hre
  have hB := weylNormSq_pos_of_ne_zero hα
  have harg := Real.exp_injective hre
  nlinarith

/-- Kill: vacuum uniqueness fails without normalization —
`2Ω` is annihilated by every mode but is not `Ω`. -/
theorem two_smul_vacuum_annihilated_ne :
    (∀ i, complexAnnihilationOperatorAt i
        ⟨(2 : ℂ) • complexOccupationVacuum,
          Submodule.smul_mem _ _
            (complexOccupationVacuum_mem_fieldDomainAt
              i)⟩ = 0)
      ∧ (2 : ℂ) • complexOccupationVacuum
        ≠ complexOccupationVacuum := by
  refine ⟨fun i => annihilation_smul_vacuum 2 i, ?_⟩
  intro h
  have hnorm := congrArg Norm.norm h
  rw [norm_smul, complexOccupationVacuum_norm] at hnorm
  simp at hnorm

/-- Kill: unit vacuum uniqueness fails without the phase —
`-Ω` is a unit annihilated vector distinct from `Ω`. -/
theorem neg_vacuum_annihilated_unit_ne :
    (∀ i, complexAnnihilationOperatorAt i
        ⟨(-1 : ℂ) • complexOccupationVacuum,
          Submodule.smul_mem _ _
            (complexOccupationVacuum_mem_fieldDomainAt
              i)⟩ = 0)
      ∧ ‖(-1 : ℂ) • complexOccupationVacuum‖ = 1
      ∧ (-1 : ℂ) • complexOccupationVacuum
        ≠ complexOccupationVacuum := by
  refine ⟨fun i => annihilation_smul_vacuum (-1) i,
    by simp [norm_smul, complexOccupationVacuum_norm],
    ?_⟩
  intro h
  have hcoord := congrArg
    (fun v : ComplexOccupationHilbert => v (0 : ℕ →₀ ℕ)) h
  simp [complexOccupationVacuum_apply_zero] at hcoord
  norm_num at hcoord

/-- Kill: the generating functional is not identically
one and not constant on nonzero tests; regularity does
not trivialize the theory, and equally this Gaussian
functional carries no non-Gaussian witness. -/
theorem osGen_not_const_one {α : ℕ →₀ ℂ}
    (hα : α ≠ 0) : osGen α ≠ 1 :=
  fun h => hα (osGen_eq_one_iff.mp h)

/-! ## Headline pin -/

/-- Headline pin, scoped fence on its face: finite OS
bundle pieces from the Weyl generating functional —
regularity/growth, reflection-positivity Gram form,
mode-permutation covariance, vacuum uniqueness up to
phase, disjoint cluster factorization and far-scaling
decay — with scaling and zero-separation kills. NO CLAIM,
dials 1/4: this is not a continuum `OSBundle` inhabitant,
not OS reconstruction, not continuum QFT/Yang--Mills/Clay,
and no interacting/non-Gaussian content is claimed. -/
theorem os_bundle_seat_pin
    {α β : ℕ →₀ ℂ} (hα : α ≠ 0)
    (hdisj : Disjoint α.support β.support)
    (f : ℕ →₀ ℝ) :
    osGen 0 = 1
      ∧ (∀ γ, ‖osGen γ‖ ≤ 1)
      ∧ (∀ γ, (osGen γ).im = 0 ∧ 0 < (osGen γ).re)
      ∧ (∀ (s : Finset ℕ) (c : ℕ → ℂ)
          (γ : ℕ → ℕ →₀ ℂ),
          ∃ r : ℝ, 0 ≤ r ∧
            (∑ i ∈ s, ∑ j ∈ s,
              (starRingEnd ℂ) (c i) * c j
                * inner ℂ
                    (weylDisplacement (γ i)
                      complexOccupationVacuum)
                    (weylDisplacement (γ j)
                      complexOccupationVacuum))
              = (r : ℂ))
      ∧ (∀ σ : Equiv.Perm ℕ, osGen (osPermTest σ α)
          = osGen α)
      ∧ HasDerivAt (fun t : ℝ => osFieldGen (t • f)) 0 0
      ∧ HasDerivAt
          (deriv fun t : ℝ => osFieldGen (t • f))
          (-(testInner f f : ℂ)) 0
      ∧ (∀ (y : ComplexOccupationHilbert)
          (hymem : ∀ i, y ∈ complexFieldDomainAt i),
          (∀ i, complexAnnihilationOperatorAt i
              ⟨y, hymem i⟩ = 0) →
          y = (y 0) • complexOccupationVacuum)
      ∧ osGen (α + β) = osGen α * osGen β
      ∧ Tendsto (fun t : ℝ => osGen (t • α))
          atTop (𝓝 0)
      ∧ osGen ((2 : ℂ) • α) ≠ osGen α
      ∧ osGen (α + α) ≠ osGen α * osGen α := by
  refine ⟨osGen_zero, fun γ => norm_osGen_le_one γ,
    fun γ => ⟨osGen_im γ, osGen_re_pos γ⟩,
    fun s c γ => os_reflectionPositive_gram s c γ,
    fun σ => osGen_osPermTest σ α,
    hasDerivAt_osFieldGen_zero f,
    hasDerivAt_deriv_osFieldGen_zero f,
    fun y hymem hy =>
      eq_smul_vacuum_of_annihilated hymem hy,
    osGen_add_of_disjoint_support hdisj,
    tendsto_osGen_real_smul_atTop hα,
    osGen_two_smul_ne_of_ne_zero hα,
    osGen_add_self_ne_sq_of_ne_zero hα⟩

end ThetLogos
