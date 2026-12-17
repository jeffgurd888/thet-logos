import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# ThetLogos.SpectralStoneFiniteSeatPin — Stone's theorem, spectral
exponential form, finite-dimensional seat

NO CLAIM, dials 1/4, moved 0. Zero sorry.

## Where this sits (checked first, not duplicated)

* `StoneFiniteDim2.lean` (`stone_finiteDim`) is the **converse**
  direction in finite dimensions: a strongly continuous unitary
  group is diagonalized, with a skew-adjoint generator read off
  from continuous characters. It does not form `exp (i t A)` from a
  self-adjoint `A`, and it is not imported here (it is not in the
  root import; this brick builds on Mathlib directly and packages
  its output in exactly the shape `stone_finiteDim` consumes:
  `spectralStoneEquiv_add`, `spectralStoneEquiv_continuous_apply`).
* `StoneSeatPin.lean` is the unbounded/core seat (closure,
  essential self-adjointness of field/momentum cores); untouched.
* `AnalyticSemigroup.lean` owns the bounded complex-time
  exponential semigroup `cexpSemigroup` with no self-adjointness,
  no unitarity, and no spectral diagonal form.
* Mathlib already owns `NormedSpace.exp_mem_unitary_of_mem_skewAdjoint`
  and the finite-dimensional spectral theorem
  (`LinearMap.IsSymmetric.eigenvectorBasis`); both are consumed,
  not reproved.

## What is proved here (forward direction)

For a bounded operator `A : H →L[ℂ] H` on a Hilbert space `H`
(`CompleteSpace H` is explicit; in the finite-dimensional section
it is redundant, finite-dimensional spaces being complete),
`spectralStoneU A t = exp (t • (i • A)) = exp (i t A)`
(`spectralStoneU_eq_exp_smul`):

* group law `U(s+t) = U(s) * U(t)`, `U(0) = 1`, inverses,
  commutation with `A`, strong continuity — no self-adjointness
  needed for these;
* generator derivative on the **whole space**: operator form
  `U'(t) = (i•A) * U(t)`, orbit form `(d/dt) U(t) x = i•A (U(t) x)`,
  and at `0` the generator `i•A` is recovered from every orbit;
* eigenvector phase: `A v = a • v` with `a : ℝ` gives
  `U(t) v = exp (i t a) • v` (series form of the spectral calculus,
  via `exp_apply_eigenvector`);
* if `A` is self-adjoint: `star (U t) = U (-t)`, `U(t)` is unitary,
  norm- and inner-product-preserving, spectrum on the unit circle,
  and the continuous-functional-calculus forms
  `U(t) = cfc Complex.exp ((i t) • A)`
  `= cfc (fun z => Complex.exp ((i t) * z)) A`;
* finite-dimensional spectral diagonal form
  (`spectralStone_finite_capstone`): an orthonormal basis of
  eigenvectors with real eigenvalues `λᵢ` diagonalizes every
  `U(t)` with phases `exp (i t λᵢ)`, with coordinate and sum
  formulas for `U(t) x`;
* uniqueness, three ways: the whole group determines `A`
  (`spectralStoneU_generator_unique`); orbit ODE uniqueness
  (`v' = i•A v`, `v 0 = x` forces `v t = U(t) x`, whole space, no
  domain restriction); operator ODE uniqueness as its corollary.

## Kills, at full volume

* Self-adjointness cannot be dropped: on `ℂ`, `A = i • 1` gives
  `U(1) 1 = exp (-1) • 1`, not unitary
  (`spectralStoneU_not_unitary_exhibit`). Equivalently
  `i•A ∈ skewAdjoint ↔ IsSelfAdjoint A`
  (`spectralStone_generator_skew_iff`).
* One time does not determine the generator: on `ℂ`, `A = 0` and
  `B = (2π) • 1` are both self-adjoint with `U_A(1) = U_B(1)`,
  yet `A ≠ B` (`spectralStoneU_single_time_not_unique`).

## Frontier (named, not claimed)

Infinite-dimensional Stone's theorem for **unbounded**
self-adjoint generators remains frontier: no densely defined
generator, no domain, no spectral measure / Borel functional
calculus, and no converse (strongly continuous unitary group ⇒
unbounded self-adjoint generator) is proved here. The bounded
seat above is exactly where the exponential series, the
derivative on the whole space, and (in finite dimensions) the
eigenbasis diagonal form are available; none of that is
continuum QFT / Yang–Mills / Clay.
-/

namespace ThetLogos

open Complex
open scoped InnerProductSpace InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}

/-- The Stone unitary group of a bounded operator `A`, in spectral
exponential form: `U(t) = exp (t • (i • A)) = exp (i t A)`. -/
noncomputable def spectralStoneU (A : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  NormedSpace.exp (t • (Complex.I • A))

theorem spectralStoneU_eq_exp_smul (t : ℝ) :
    spectralStoneU A t = NormedSpace.exp ((Complex.I * (t : ℂ)) • A) := by
  unfold spectralStoneU
  congr 1
  rw [← smul_assoc]
  congr 1
  simp [Complex.real_smul, mul_comm]

theorem spectralStoneU_zero : spectralStoneU A 0 = 1 := by
  simp [spectralStoneU]

theorem spectralStoneU_add (s t : ℝ) :
    spectralStoneU A (s + t) = spectralStoneU A s * spectralStoneU A t := by
  haveI : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ _
  unfold spectralStoneU
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute
    (((Commute.refl (Complex.I • A)).smul_right t).smul_left s)

theorem spectralStoneU_add_apply (s t : ℝ) (x : H) :
    spectralStoneU A (s + t) x = spectralStoneU A s (spectralStoneU A t x) := by
  rw [spectralStoneU_add, mul_apply_eq_comp]

theorem spectralStoneU_neg_mul (t : ℝ) :
    spectralStoneU A (-t) * spectralStoneU A t = 1 := by
  rw [← spectralStoneU_add, neg_add_cancel, spectralStoneU_zero]

theorem spectralStoneU_mul_neg (t : ℝ) :
    spectralStoneU A t * spectralStoneU A (-t) = 1 := by
  rw [← spectralStoneU_add, add_neg_cancel, spectralStoneU_zero]

theorem spectralStoneU_commute (s t : ℝ) :
    Commute (spectralStoneU A s) (spectralStoneU A t) := by
  rw [Commute, SemiconjBy, ← spectralStoneU_add, ← spectralStoneU_add, add_comm]

theorem commute_spectralStoneU (t : ℝ) : Commute A (spectralStoneU A t) := by
  unfold spectralStoneU
  exact ((Commute.refl A).smul_right Complex.I |>.smul_right t).exp_right

theorem spectralStoneU_apply_A (t : ℝ) (x : H) :
    spectralStoneU A t (A x) = A (spectralStoneU A t x) := by
  have h := (commute_spectralStoneU (A := A) t).eq
  have hx := congrFun (congrArg DFunLike.coe h) x
  simpa [mul_apply_eq_comp] using hx.symm

theorem spectralStoneU_hasDerivAt (t : ℝ) :
    HasDerivAt (spectralStoneU A) ((Complex.I • A) * spectralStoneU A t) t :=
  hasDerivAt_exp_smul_const' (Complex.I • A) t

theorem spectralStoneU_hasDerivAt_zero :
    HasDerivAt (spectralStoneU A) (Complex.I • A) 0 := by
  simpa [spectralStoneU_zero] using spectralStoneU_hasDerivAt (A := A) 0

omit [CompleteSpace H] in
theorem hasDerivAt_clm_apply_const {c : ℝ → H →L[ℂ] H} {c' : H →L[ℂ] H}
    {t : ℝ} (hc : HasDerivAt c c' t) (x : H) :
    HasDerivAt (fun s => c s x) (c' x) t := by
  have hev : HasFDerivAt (fun F : H →L[ℂ] H => F x)
      ((ContinuousLinearMap.apply ℂ H x).restrictScalars ℝ) (c t) :=
    ((ContinuousLinearMap.apply ℂ H x).restrictScalars ℝ).hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt t hev hc

theorem hasDerivAt_clm_apply_curve {c : ℝ → H →L[ℂ] H} {c' : H →L[ℂ] H}
    {v : ℝ → H} {v' : H} {s : ℝ}
    (hc : HasDerivAt c c' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun u => c u (v u)) (c' (v s) + c s v') s := by
  let B : (H →L[ℂ] H) →L[ℝ] H →L[ℝ] H :=
    ((ContinuousLinearMap.apply ℂ (E := H) H).flip).bilinearRestrictScalars ℝ
  have hB : ∀ (F : H →L[ℂ] H) (x : H), B F x = F x := fun F x => rfl
  have hcB := B.hasFDerivAt.comp s hc.hasFDerivAt
  have h := (hcB.clm_apply hv.hasFDerivAt).hasDerivAt
  simpa [hB, add_comm] using h

theorem spectralStoneU_orbit_hasDerivAt (t : ℝ) (x : H) :
    HasDerivAt (fun s => spectralStoneU A s x)
      (Complex.I • A (spectralStoneU A t x)) t := by
  have h := hasDerivAt_clm_apply_const (spectralStoneU_hasDerivAt (A := A) t) x
  simpa [mul_apply_eq_comp] using h

theorem spectralStoneU_orbit_hasDerivAt_zero (x : H) :
    HasDerivAt (fun s => spectralStoneU A s x) (Complex.I • A x) 0 := by
  simpa [spectralStoneU_zero] using spectralStoneU_orbit_hasDerivAt (A := A) 0 x

theorem spectralStoneU_continuous : Continuous (spectralStoneU A) :=
  continuous_iff_continuousAt.mpr
    fun t => (spectralStoneU_hasDerivAt (A := A) t).continuousAt

theorem spectralStoneU_continuous_apply (x : H) :
    Continuous fun t => spectralStoneU A t x :=
  continuous_iff_continuousAt.mpr
    fun t => (spectralStoneU_orbit_hasDerivAt (A := A) t x).continuousAt

/-- Exponential of a bounded operator on an eigenvector is the scalar
exponential of the eigenvalue (series form of the spectral calculus). -/
theorem exp_apply_eigenvector {B : H →L[ℂ] H} {μ : ℂ} {v : H}
    (hv : B v = μ • v) : NormedSpace.exp B v = Complex.exp μ • v := by
  have hsum := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B).mapL
    (ContinuousLinearMap.apply ℂ H v)
  have hpow : ∀ n : ℕ, (B ^ n) v = μ ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp]
        simp only [ih, map_smul, hv, smul_smul, pow_succ]
  have hterm : ∀ n : ℕ,
      (ContinuousLinearMap.apply ℂ H v) (((n.factorial : ℂ))⁻¹ • B ^ n)
        = (((n.factorial : ℂ))⁻¹ * μ ^ n) • v := by
    intro n
    simp [hpow n, smul_smul]
  have hsum2 : HasSum (fun n : ℕ => (((n.factorial : ℂ))⁻¹ * μ ^ n) • v)
      (NormedSpace.exp B v) := by
    simpa only [hterm, ContinuousLinearMap.apply_apply] using hsum
  have hscalar : HasSum (fun n : ℕ => (((n.factorial : ℂ))⁻¹ * μ ^ n) • v)
      (Complex.exp μ • v) := by
    have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) μ).smul_const v
    simpa [smul_eq_mul, ← Complex.exp_eq_exp_ℂ] using hs
  exact hsum2.unique hscalar

/-- On a real-eigenvalue eigenvector, `U(t)` acts by the phase
`exp (i t a)`: the spectral form of Stone's theorem at one mode. -/
theorem spectralStoneU_eigenvector_phase {a : ℝ} {v : H}
    (hv : A v = (a : ℂ) • v) (t : ℝ) :
    spectralStoneU A t v = Complex.exp (Complex.I * t * a) • v := by
  rw [spectralStoneU_eq_exp_smul]
  have hB : ((Complex.I * (t : ℂ)) • A) v = (Complex.I * t * a) • v := by
    rw [smul_apply, hv, smul_smul]
  exact exp_apply_eigenvector hB

section SelfAdjoint

attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus

theorem spectralStoneU_star (hA : IsSelfAdjoint A) (t : ℝ) :
    star (spectralStoneU A t) = spectralStoneU A (-t) := by
  rw [spectralStoneU_eq_exp_smul, spectralStoneU_eq_exp_smul, NormedSpace.star_exp]
  congr 1
  rw [star_smul, hA.star_eq]
  congr 1
  simp

theorem spectralStoneU_mem_unitary (hA : IsSelfAdjoint A) (t : ℝ) :
    spectralStoneU A t ∈ unitary (H →L[ℂ] H) := by
  haveI : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [spectralStoneU_eq_exp_smul]
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  have hI : (Complex.I * (t : ℂ)) ∈ skewAdjoint ℂ :=
    skewAdjoint.mem_iff.mpr (by simp)
  exact IsSelfAdjoint.smul_mem_skewAdjoint hI hA

theorem spectralStoneU_norm_map (hA : IsSelfAdjoint A) (t : ℝ) (x : H) :
    ‖spectralStoneU A t x‖ = ‖x‖ :=
  (spectralStoneU A t).norm_map_of_mem_unitary
    (spectralStoneU_mem_unitary hA t) x

theorem spectralStoneU_inner_map_map (hA : IsSelfAdjoint A) (t : ℝ) (x y : H) :
    ⟪spectralStoneU A t x, spectralStoneU A t y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (spectralStoneU A t).inner_map_map_of_mem_unitary
    (spectralStoneU_mem_unitary hA t) x y

theorem spectralStoneU_spectrum_norm_eq_one (hA : IsSelfAdjoint A) (t : ℝ)
    {z : ℂ} (hz : z ∈ spectrum ℂ (spectralStoneU A t)) : ‖z‖ = 1 :=
  spectrum.norm_eq_one_of_unitary (spectralStoneU_mem_unitary hA t) hz

theorem spectralStoneU_adjoint (hA : IsSelfAdjoint A) (t : ℝ) :
    (spectralStoneU A t)† = spectralStoneU A (-t) := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact spectralStoneU_star hA t

theorem spectralStoneU_cfc_exp (hA : IsSelfAdjoint A) (t : ℝ) :
    spectralStoneU A t = cfc Complex.exp ((Complex.I * (t : ℂ)) • A) := by
  rw [spectralStoneU_eq_exp_smul,
    CFC.complex_exp_eq_normedSpace_exp (hA.isStarNormal.smul _)]

theorem spectralStoneU_cfc_spectral (hA : IsSelfAdjoint A) (t : ℝ) :
    spectralStoneU A t
      = cfc (fun z : ℂ => Complex.exp ((Complex.I * (t : ℂ)) * z)) A := by
  have hcomp := cfc_comp_smul (Complex.I * (t : ℂ)) Complex.exp A
    Complex.continuous_exp.continuousOn hA.isStarNormal
  rw [spectralStoneU_cfc_exp hA t, ← hcomp]
  congr 1

/-- `U(t)` packaged as a linear isometry equivalence: the exact shape
consumed by the converse finite-dimensional Stone theorem
(`stone_finiteDim` in `StoneFiniteDim2.lean`). -/
noncomputable def spectralStoneEquiv (hA : IsSelfAdjoint A) (t : ℝ) : H ≃ₗᵢ[ℂ] H :=
  Unitary.linearIsometryEquiv ⟨spectralStoneU A t, spectralStoneU_mem_unitary hA t⟩

theorem spectralStoneEquiv_apply (hA : IsSelfAdjoint A) (t : ℝ) (x : H) :
    spectralStoneEquiv hA t x = spectralStoneU A t x := rfl

theorem spectralStoneEquiv_add (hA : IsSelfAdjoint A) (s t : ℝ) :
    spectralStoneEquiv hA (s + t)
      = (spectralStoneEquiv hA s).trans (spectralStoneEquiv hA t) := by
  ext x
  show spectralStoneU A (s + t) x = spectralStoneU A t (spectralStoneU A s x)
  rw [add_comm s t, spectralStoneU_add_apply]

theorem spectralStoneEquiv_continuous_apply (hA : IsSelfAdjoint A) (x : H) :
    Continuous fun t => spectralStoneEquiv hA t x :=
  spectralStoneU_continuous_apply x

end SelfAdjoint

/-- The generator `i • A` is skew-adjoint iff `A` is self-adjoint:
self-adjointness is exactly the unitarity hypothesis. -/
theorem spectralStone_generator_skew_iff :
    (Complex.I • A) ∈ skewAdjoint (H →L[ℂ] H) ↔ IsSelfAdjoint A := by
  constructor
  · intro h
    rw [skewAdjoint.mem_iff, star_smul] at h
    simp only [Complex.star_def, Complex.conj_I] at h
    have h2 := congrArg (fun X : H →L[ℂ] H => Complex.I • X) h
    simp only [smul_smul, smul_neg] at h2
    have hI : Complex.I * (-Complex.I) = 1 := by simp
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    rw [hI, hI2] at h2
    exact isSelfAdjoint_iff.mpr (by simpa using h2)
  · intro hA
    have hI : Complex.I ∈ skewAdjoint ℂ := skewAdjoint.mem_iff.mpr (by simp)
    exact IsSelfAdjoint.smul_mem_skewAdjoint hI hA

section FiniteDimensional

variable [FiniteDimensional ℂ H]

/-- Spectral diagonal form: in the eigenvector orthonormal basis of a
self-adjoint `A` (Mathlib spectral theorem), `U(t)` is diagonal with
phases `exp (i t λᵢ)`, `λᵢ ∈ ℝ`. -/
theorem spectralStoneU_eigenvectorBasis_apply (hA : IsSelfAdjoint A) (t : ℝ)
    (i : Fin (Module.finrank ℂ H)) :
    spectralStoneU A t
        ((hA.isSymmetric.eigenvectorBasis rfl) i)
      = Complex.exp
          (Complex.I * t * (hA.isSymmetric.eigenvalues rfl i)) •
        ((hA.isSymmetric.eigenvectorBasis rfl) i) :=
  spectralStoneU_eigenvector_phase
    (hA.isSymmetric.apply_eigenvectorBasis rfl i) t

theorem spectralStoneU_repr_apply (hA : IsSelfAdjoint A) (t : ℝ) (x : H)
    (i : Fin (Module.finrank ℂ H)) :
    ((hA.isSymmetric.eigenvectorBasis rfl).repr (spectralStoneU A t x)).ofLp i
      = Complex.exp (Complex.I * t * (hA.isSymmetric.eigenvalues rfl i))
        * ((hA.isSymmetric.eigenvectorBasis rfl).repr x).ofLp i := by
  set b := hA.isSymmetric.eigenvectorBasis rfl with hb
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply]
  have h := spectralStoneU_inner_map_map hA (-t)
    ((b i)) (spectralStoneU A t x)
  -- ⟪U(-t) (b i), U(-t) (U t x)⟫ = ⟪b i, U t x⟫ and U(-t)(U t x) = x
  have hcomp : spectralStoneU A (-t) (spectralStoneU A t x) = x := by
    rw [← spectralStoneU_add_apply, neg_add_cancel, spectralStoneU_zero]
    rfl
  rw [hcomp] at h
  rw [← h, spectralStoneU_eigenvectorBasis_apply hA (-t) i]
  simp only [inner_smul_left]
  congr 1
  rw [← exp_conj]
  congr 1
  simp

theorem spectralStoneU_apply_eq_sum (hA : IsSelfAdjoint A) (t : ℝ) (x : H) :
    spectralStoneU A t x
      = ∑ i, Complex.exp
            (Complex.I * t * (hA.isSymmetric.eigenvalues rfl i)) •
          (⟪(hA.isSymmetric.eigenvectorBasis rfl) i, x⟫_ℂ •
            (hA.isSymmetric.eigenvectorBasis rfl) i) := by
  set b := hA.isSymmetric.eigenvectorBasis rfl with hb
  conv_lhs => rw [← b.sum_repr (spectralStoneU A t x)]
  apply Finset.sum_congr rfl
  intro i _
  rw [spectralStoneU_repr_apply hA t x i, OrthonormalBasis.repr_apply_apply,
    smul_smul]

/-- **Finite-dimensional Stone theorem, spectral exponential form
(capstone).** For self-adjoint `A` on a finite-dimensional `H` there
is an orthonormal basis diagonalizing both `A` (real eigenvalues) and
every `U(t) = exp (i t A)` (phases), `U(t)` is unitary, the group law
holds, and the generator is recovered by differentiating every orbit
at `0` — on the whole space, no domain restriction. -/
theorem spectralStone_finite_capstone (hA : IsSelfAdjoint A) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H)
      (lam : Fin (Module.finrank ℂ H) → ℝ),
      (∀ i, A (b i) = (lam i : ℂ) • b i) ∧
      (∀ t i, spectralStoneU A t (b i)
        = Complex.exp (Complex.I * t * lam i) • b i) ∧
      (∀ t, spectralStoneU A t ∈ unitary (H →L[ℂ] H)) ∧
      (∀ s t, spectralStoneU A (s + t)
        = spectralStoneU A s * spectralStoneU A t) ∧
      (∀ x : H, HasDerivAt (fun s => spectralStoneU A s x)
        (Complex.I • A x) 0) :=
  ⟨hA.isSymmetric.eigenvectorBasis rfl, hA.isSymmetric.eigenvalues rfl,
    fun i => hA.isSymmetric.apply_eigenvectorBasis rfl i,
    fun t i => spectralStoneU_eigenvectorBasis_apply hA t i,
    fun t => spectralStoneU_mem_unitary hA t,
    fun s t => spectralStoneU_add s t,
    fun x => spectralStoneU_orbit_hasDerivAt_zero x⟩

end FiniteDimensional

theorem spectralStoneU_neg_hasDerivAt (s : ℝ) :
    HasDerivAt (fun u => spectralStoneU A (-u))
      (-((Complex.I • A) * spectralStoneU A (-s))) s := by
  have hfun : (fun u => spectralStoneU A (-u))
      = fun u : ℝ => NormedSpace.exp (u • (-(Complex.I • A))) := by
    funext u
    unfold spectralStoneU
    rw [neg_smul, smul_neg]
  rw [hfun]
  have h := hasDerivAt_exp_smul_const' (-(Complex.I • A)) s
  have hexp : NormedSpace.exp (s • (-(Complex.I • A)))
      = spectralStoneU A (-s) := by
    unfold spectralStoneU
    rw [neg_smul, smul_neg]
  rw [hexp] at h
  simpa [neg_mul] using h

section Uniqueness

/-- Generator uniqueness: the whole group `t ↦ U(t)` determines `A`
(no self-adjointness needed; differentiate at `0`). -/
theorem spectralStoneU_generator_unique
    (h : ∀ t, spectralStoneU A t = spectralStoneU B t) : A = B := by
  have hfun : spectralStoneU A = spectralStoneU B := funext h
  have hd := (spectralStoneU_hasDerivAt_zero (A := A)).unique
    (hfun ▸ spectralStoneU_hasDerivAt_zero (A := B))
  -- hd : I • A = I • B
  have := congrArg (fun X : H →L[ℂ] H => Complex.I⁻¹ • X) hd
  simpa [smul_smul] using this

/-- ODE uniqueness at the orbit level, whole space (no domain
restriction in finite/bounded seat): `v' = i•A v`, `v 0 = x` forces
`v t = U(t) x`. -/
theorem spectralStoneU_orbit_ode_unique {v : ℝ → H} {x : H}
    (hv : ∀ t, HasDerivAt v (Complex.I • A (v t)) t) (hv0 : v 0 = x)
    (t : ℝ) : v t = spectralStoneU A t x := by
  set w : ℝ → H := fun s => spectralStoneU A (-s) (v s) with hw
  have hUneg : ∀ s, HasDerivAt (fun u => spectralStoneU A (-u))
      (-((Complex.I • A) * spectralStoneU A (-s))) s :=
    fun s => spectralStoneU_neg_hasDerivAt s
  have hwderiv : ∀ s, HasDerivAt w 0 s := by
    intro s
    have h := hasDerivAt_clm_apply_curve (hUneg s) (hv s)
    have hzero : (-((Complex.I • A) * spectralStoneU A (-s))) (v s)
        + spectralStoneU A (-s) (Complex.I • A (v s)) = 0 := by
      simp only [neg_apply, mul_apply_eq_comp, smul_apply]
      rw [map_smul, spectralStoneU_apply_A]
      exact neg_add_cancel _
    have h' : HasDerivAt w
        ((-((Complex.I • A) * spectralStoneU A (-s))) (v s)
          + spectralStoneU A (-s) (Complex.I • A (v s))) s := h
    rwa [hzero] at h'
  have hconst : ∀ s, w s = w 0 := by
    intro s
    exact is_const_of_deriv_eq_zero
      (fun u => (hwderiv u).differentiableAt)
      (fun u => (hwderiv u).deriv) s 0
  have hwt : spectralStoneU A (-t) (v t) = x := by
    have h := hconst t
    simpa [hw, hv0, spectralStoneU_zero] using h
  calc v t = spectralStoneU A t (spectralStoneU A (-t) (v t)) := by
          rw [← spectralStoneU_add_apply, add_neg_cancel, spectralStoneU_zero]
          rfl
    _ = spectralStoneU A t x := by rw [hwt]

/-- ODE uniqueness at the operator level: any differentiable
`V : ℝ → (H →L[ℂ] H)` with `V' = (i•A) * V` and `V 0 = 1` is `U`
(orbit uniqueness applied at every vector). -/
theorem spectralStoneU_ode_unique {V : ℝ → H →L[ℂ] H}
    (hV : ∀ t, HasDerivAt V ((Complex.I • A) * V t) t) (hV0 : V 0 = 1)
    (t : ℝ) : V t = spectralStoneU A t := by
  ext x
  apply spectralStoneU_orbit_ode_unique (x := x) _ _ t
  · intro s
    have h := hasDerivAt_clm_apply_const (hV s) x
    simpa [mul_apply_eq_comp] using h
  · rw [hV0]
    rfl

end Uniqueness

section Kills

/-- **Kill: self-adjointness cannot be dropped.** On `ℂ`, the
skew-adjoint generator `A = i • 1` gives `U(1) 1 = exp (-1) • 1`,
of norm `exp (-1) ≠ 1`; `U(1)` is not unitary. -/
theorem spectralStoneU_not_unitary_exhibit :
    spectralStoneU (Complex.I • (1 : ℂ →L[ℂ] ℂ)) 1
      ∉ unitary (ℂ →L[ℂ] ℂ) := by
  intro h
  have hnorm := (spectralStoneU (Complex.I • (1 : ℂ →L[ℂ] ℂ)) 1).norm_map_of_mem_unitary
    h (1 : ℂ)
  have hB : ((Complex.I * ((1 : ℝ) : ℂ)) • (Complex.I • (1 : ℂ →L[ℂ] ℂ))) (1 : ℂ)
      = (-1 : ℂ) • (1 : ℂ) := by
    simp [smul_smul]
  have hU : spectralStoneU (Complex.I • (1 : ℂ →L[ℂ] ℂ)) 1 (1 : ℂ)
      = Complex.exp (-1) • (1 : ℂ) := by
    rw [spectralStoneU_eq_exp_smul]
    exact exp_apply_eigenvector hB
  rw [hU] at hnorm
  simp only [norm_smul, norm_one, mul_one, Complex.norm_exp] at hnorm
  simp at hnorm

/-- **Kill: one time does not determine the generator.** On `ℂ`,
`A = 0` and `B = (2π) • 1` are both self-adjoint and
`U_A(1) = U_B(1) = 1`, yet `A ≠ B`. Uniqueness needs the whole
group (or the derivative at `0`), as in
`spectralStoneU_generator_unique`. -/
theorem spectralStoneU_single_time_not_unique :
    IsSelfAdjoint (0 : ℂ →L[ℂ] ℂ)
      ∧ IsSelfAdjoint (((2 * Real.pi : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ))
      ∧ spectralStoneU (0 : ℂ →L[ℂ] ℂ) 1
          = spectralStoneU (((2 * Real.pi : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)) 1
      ∧ (0 : ℂ →L[ℂ] ℂ) ≠ ((2 * Real.pi : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
  refine ⟨IsSelfAdjoint.zero (ℂ →L[ℂ] ℂ), ?_, ?_, ?_⟩
  · exact IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) (IsSelfAdjoint.one (ℂ →L[ℂ] ℂ))
  · apply ContinuousLinearMap.ext
    intro x
    have hv : (((2 * Real.pi : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)) x
        = ((2 * Real.pi : ℝ) : ℂ) • x := by simp
    have hphase := spectralStoneU_eigenvector_phase hv 1
    have hexp : Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : Complex.I * ((1 : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)
          = 2 * Real.pi * Complex.I := by
        push_cast
        ring
      rw [harg]
      exact Complex.exp_two_pi_mul_I
    rw [hphase, hexp]
    simp [spectralStoneU]
  · intro h
    have hx := congrFun (congrArg DFunLike.coe h) (1 : ℂ)
    simp at hx

end Kills

end ThetLogos
