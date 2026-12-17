import Mathlib.Tactic
import ThetLogos.InfiniteOSCompletionSeatPin
import ThetLogos.SemigroupGeneration

/-!
# StoneGeneratorCompletionSeatPin — contraction-semigroup
# generator shadow on the completed OS quotient

Census at lane start: 21,338 strict / 1,021 modules.
NO CLAIM, dials 1/4, moved 0. Zero sorry.
Parent integration owns any census/root update.

`InfiniteOSCompletionSeatPin` completed the RP quotient and
extended a symmetric positive contracting transfer to the
completion, explicitly with "no generator or spectral claim
attached", naming the Stone generator of a reconstructed
translation group as FRONTIER. `SemigroupCore` /
`SemigroupGeneration` built the real `C0Semigroup` dialect,
its generator, resolvent specification, Yosida approximants,
Lumer--Phillips and contraction Hille--Yosida, on real Banach
spaces. This brick seats the finite, bounded shadow between
them and fences exactly where it stops:

* The shadow generator. For a contraction `S` on a complex
  Hilbert space `H` (in particular the completed OS quotient
  transfer), the realified difference `A = S - 1` is a bounded
  operator, `‖A‖ ≤ 2`, and `expSemigroup A` is a contraction
  `C0Semigroup` (real dialect, same underlying space) whose
  generator domain is all of `H` and whose generator value is
  `S u - u` everywhere. The discrete iterates `S^[n]` are
  contractions and obey the discrete semigroup law; on the
  completed OS quotient they agree with the embedded quotient
  iterates, and the shadow generator on an embedded point is
  the embedded quotient difference.
* Resolvent / Hille--Yosida finite pieces. For every `λ > 0`
  the Neumann series `R(λ) = c • ∑' n, (c • S)^n`,
  `c = (λ+1)⁻¹`, is the resolvent of the shadow generator:
  it satisfies `ResolventSpec` for the shadow semigroup and
  `HasResolventAt` for `A` on the top submodule, with the
  Hille--Yosida power bounds `‖R(λ)^n‖ ≤ (λ⁻¹)^n` for all `n`.
  The finite partial sums are explicit finite pieces:
  `((λ+1) • 1 - S) * R_N(λ) = 1 - (c • S)^N`, the remainder
  has norm at most `c^N`, `R_N(λ) → R(λ)`, and every partial
  sum already obeys `‖R_N(λ)‖ ≤ λ⁻¹`. Dissipativity
  `λ‖u‖ ≤ ‖λ • u - A u‖` holds, so contraction
  Hille--Yosida applies to the shadow generator and returns a
  contraction semigroup with generator domain `⊤` and values
  `A u`. The Yosida approximants `A_λ = λ • (λ • R(λ) - 1)`
  obey `λ • R(λ) u → u`, `A_λ u → A u` as `λ → ∞`, and
  `exp (t • A_λ)` is a contraction for `t ≥ 0`.
* Kills at full volume. (i) The shadow interpolation is not
  the discrete transfer: for `S = 0` the shadow semigroup at
  time `1` is `e⁻¹ • 1 ≠ 0 = S`, and no bounded generator at
  all has `exp` equal to `0` at time `1` — a bounded
  exponential is a unit, so a transfer that kills vectors is
  not the time-one map of any bounded-generator semigroup,
  and there is no bounded logarithm / bounded Hamiltonian
  for it. (ii) `λ > 0` is essential: for `S = 1` there is no
  resolvent at `λ = 0`. (iii) Contraction is essential: for
  `S = 2 • 1` there is no resolvent at `λ = 1`. (iv) The
  unbounded diagonal multiplier on finite-support sequences
  still has no bounded extension to the completion, so no
  bounded generator shadow seats it; an everywhere-defined
  bounded generator is exactly what the unbounded case
  refuses.

FENCE ON ITS FACE: this is the bounded difference shadow
`A = S - 1` of an already-given contraction on an
already-completed space, in the real semigroup dialect. It
is NOT Stone's theorem, NOT the Osterwalder--Schrader
reconstruction theorem, and claims no continuum
reconstruction: no Schwinger distributions, no E0--E4 at
spacetime level, no positive-time algebra, no analytic
continuation, no Wightman functions, no reconstructed
Hamiltonian `H ≥ 0` with `S = e^{-H}`, no spectral theorem
for an unbounded self-adjoint generator, no identification
of `exp (t (S - 1))` with Euclidean time translation of a
continuum theory, no interacting inhabitant, NOT continuum
QFT/Yang--Mills/Clay. The integer-time transfer does not
determine a continuous generator, and nothing here promotes
the shadow to one.
FRONTIER: a self-adjoint (possibly unbounded) Hamiltonian
with `S = e^{-H}` on the completed quotient, Stone
generation for a reconstructed unitary group, spacetime
E0--E4 for an actual Schwinger family, analytic
continuation, the Wightman pin, an interacting inhabitant.
-/

namespace ThetLogos

open Filter
open scoped Topology

section ShadowGenerator

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The bounded generator shadow of a contraction `S` on a
complex Hilbert space: the realified difference `S - 1`.
This is a finite difference, not a logarithm and not a
Hamiltonian. -/
noncomputable def stoneShadowGen (S : H →L[ℂ] H) :
    H →L[ℝ] H :=
  S.restrictScalars ℝ - 1

/-- The contraction `C0Semigroup` (real dialect) generated
by the bounded shadow `S - 1`. -/
noncomputable def stoneShadowSemigroup (S : H →L[ℂ] H) :
    C0Semigroup H :=
  expSemigroup (stoneShadowGen S)

theorem stoneShadowGen_apply (S : H →L[ℂ] H) (u : H) :
    stoneShadowGen S u = S u - u := by
  simp [stoneShadowGen]

/-- A pointwise contraction has operator norm at most `1`
after realification. -/
theorem stoneShadow_restrictScalars_norm_le_one
    (S : H →L[ℂ] H) (hS : ∀ u, ‖S u‖ ≤ ‖u‖) :
    ‖S.restrictScalars ℝ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun u => by simpa using hS u)

theorem stoneShadowGen_norm_le_two (S : H →L[ℂ] H)
    (hS : ∀ u, ‖S u‖ ≤ ‖u‖) :
    ‖stoneShadowGen S‖ ≤ 2 := by
  calc ‖stoneShadowGen S‖
      ≤ ‖S.restrictScalars ℝ‖ + ‖(1 : H →L[ℝ] H)‖ :=
        norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add
        (stoneShadow_restrictScalars_norm_le_one S hS)
        norm_one_le_clm
    _ = 2 := by norm_num

theorem stoneShadowSemigroup_toFun_zero (S : H →L[ℂ] H) :
    (stoneShadowSemigroup S).toFun 0 = 1 :=
  (stoneShadowSemigroup S).map_zero

theorem stoneShadowSemigroup_toFun_add (S : H →L[ℂ] H)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (stoneShadowSemigroup S).toFun (s + t)
      = ((stoneShadowSemigroup S).toFun s).comp
          ((stoneShadowSemigroup S).toFun t) :=
  (stoneShadowSemigroup S).map_add s t hs ht

theorem stoneShadowSemigroup_strongly_continuous
    (S : H →L[ℂ] H) (u : H) :
    ContinuousOn
      (fun t => (stoneShadowSemigroup S).toFun t u)
      (Set.Ici 0) :=
  (stoneShadowSemigroup S).strongly_continuous u

/-- Every vector is in the shadow generator domain, with
value the finite difference `S u - u`. -/
theorem stoneShadowSemigroup_hasGen (S : H →L[ℂ] H)
    (u : H) :
    (stoneShadowSemigroup S).HasGen u (S u - u) := by
  have h := expSemigroup_hasGen (stoneShadowGen S) u
  rwa [stoneShadowGen_apply] at h

theorem stoneShadowSemigroup_genDom (S : H →L[ℂ] H) :
    (stoneShadowSemigroup S).genDom = ⊤ :=
  expSemigroup_genDom _

theorem stoneShadowSemigroup_genVal_apply
    (S : H →L[ℂ] H) (u : H)
    (hu : u ∈ (stoneShadowSemigroup S).genDom) :
    (stoneShadowSemigroup S).genVal hu = S u - u :=
  (stoneShadowSemigroup S).hasGen_unique
    ((stoneShadowSemigroup S).hasGen_genVal hu)
    (stoneShadowSemigroup_hasGen S u)

theorem stoneShadowSemigroup_generator_apply
    (S : H →L[ℂ] H) (u : H)
    (hu : u ∈ (stoneShadowSemigroup S).genDom) :
    (stoneShadowSemigroup S).generator ⟨u, hu⟩
      = S u - u :=
  stoneShadowSemigroup_genVal_apply S u hu

/-- The shadow semigroup is a contraction semigroup:
`exp (t (S - 1)) = exp (t S) * exp (-t)` at norm level. -/
theorem stoneShadowSemigroup_opNorm_le_one
    (S : H →L[ℂ] H) (hS : ∀ u, ‖S u‖ ≤ ‖u‖)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖(stoneShadowSemigroup S).toFun t‖ ≤ 1 := by
  have hdecomp : t • stoneShadowGen S
      = t • S.restrictScalars ℝ
        + (-t) • (1 : H →L[ℝ] H) := by
    show t • (S.restrictScalars ℝ - 1) = _
    module
  have hcomm : Commute (t • S.restrictScalars ℝ)
      ((-t) • (1 : H →L[ℝ] H)) := by
    have e1 : (t • S.restrictScalars ℝ)
        * ((-t) • (1 : H →L[ℝ] H))
        = (-t) • (t • S.restrictScalars ℝ) := by
      rw [Algebra.mul_smul_comm, mul_one]
    have e2 : ((-t) • (1 : H →L[ℝ] H))
        * (t • S.restrictScalars ℝ)
        = (-t) • (t • S.restrictScalars ℝ) := by
      rw [Algebra.smul_mul_assoc, one_mul]
    exact e1.trans e2.symm
  have hexp : (stoneShadowSemigroup S).toFun t
      = NormedSpace.exp (t • S.restrictScalars ℝ)
        * NormedSpace.exp ((-t) • (1 : H →L[ℝ] H)) := by
    show NormedSpace.exp (t • stoneShadowGen S) = _
    letI : NormedAlgebra ℚ (H →L[ℝ] H) :=
      NormedAlgebra.restrictScalars ℚ ℝ _
    rw [hdecomp, NormedSpace.exp_add_of_commute hcomm]
  rw [hexp]
  calc ‖NormedSpace.exp (t • S.restrictScalars ℝ)
        * NormedSpace.exp ((-t) • (1 : H →L[ℝ] H))‖
      ≤ ‖NormedSpace.exp (t • S.restrictScalars ℝ)‖
        * ‖NormedSpace.exp ((-t) • (1 : H →L[ℝ] H))‖ :=
        norm_mul_le _ _
    _ ≤ Real.exp t * Real.exp (-t) := by
        apply mul_le_mul _ (norm_exp_smul_one_le _)
          (norm_nonneg _) (Real.exp_pos _).le
        refine le_trans (norm_exp_le _)
          (Real.exp_le_exp.mpr ?_)
        calc ‖t • S.restrictScalars ℝ‖
            = t * ‖S.restrictScalars ℝ‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
          _ ≤ t * 1 := mul_le_mul_of_nonneg_left
              (stoneShadow_restrictScalars_norm_le_one S hS) ht
          _ = t := mul_one _
    _ = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem stoneShadowSemigroup_apply_norm_le
    (S : H →L[ℂ] H) (hS : ∀ u, ‖S u‖ ≤ ‖u‖)
    {t : ℝ} (ht : 0 ≤ t) (u : H) :
    ‖(stoneShadowSemigroup S).toFun t u‖ ≤ ‖u‖ :=
  le_trans
    ((stoneShadowSemigroup S).toFun t |>.le_opNorm u)
    (by
      calc ‖(stoneShadowSemigroup S).toFun t‖ * ‖u‖
          ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right
              (stoneShadowSemigroup_opNorm_le_one S hS ht)
              (norm_nonneg _)
        _ = ‖u‖ := one_mul _)

/-- Discrete iterates of the contraction are contractions. -/
theorem stoneShadow_iterate_norm_le (S : H →L[ℂ] H)
    (hS : ∀ u, ‖S u‖ ≤ ‖u‖) (n : ℕ) (u : H) :
    ‖S^[n] u‖ ≤ ‖u‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans (hS _) ih

/-- Discrete semigroup law for the iterates. -/
theorem stoneShadow_iterate_add (S : H →L[ℂ] H)
    (m n : ℕ) (u : H) :
    S^[m + n] u = S^[m] (S^[n] u) := by
  rw [Function.iterate_add_apply]

/-! ## Resolvent and Hille--Yosida finite pieces -/

/-- The shadow generator as a linear map on the top
submodule, in the `SemigroupGeneration` dialect. -/
noncomputable def stoneShadowGenLin (S : H →L[ℂ] H) :
    (⊤ : Submodule ℝ H) →ₗ[ℝ] H where
  toFun := fun x => stoneShadowGen S x.1
  map_add' := fun x y => by
    simp [map_add]
  map_smul' := fun c x => by
    simp [map_smul]

theorem stoneShadowGenLin_apply (S : H →L[ℂ] H)
    (x : (⊤ : Submodule ℝ H)) :
    stoneShadowGenLin S x = S x.1 - x.1 := by
  show stoneShadowGen S x.1 = _
  rw [stoneShadowGen_apply]

/-- Neumann-series resolvent of the shadow generator at
`λ`: `R(λ) = (λ+1)⁻¹ • ∑' n, ((λ+1)⁻¹ • S)^n`. The series
is the resolvent for `λ > 0` and contraction `S`; at other
parameters nothing is claimed. Note the parameter range is
all `λ > 0`, not merely `λ > ‖S - 1‖`, because the series
is built from the contraction `S` itself. -/
noncomputable def stoneShadowResolvent (S : H →L[ℂ] H)
    (lam : ℝ) : H →L[ℝ] H :=
  (lam + 1)⁻¹ • ∑' n : ℕ,
    ((lam + 1)⁻¹ • S.restrictScalars ℝ) ^ n

/-- Finite partial sums of the Neumann resolvent: the
explicit finite pieces. -/
noncomputable def stoneShadowResolventPartial
    (S : H →L[ℂ] H) (lam : ℝ) (N : ℕ) : H →L[ℝ] H :=
  (lam + 1)⁻¹ • ∑ n ∈ Finset.range N,
    ((lam + 1)⁻¹ • S.restrictScalars ℝ) ^ n

/-- Yosida approximant of the shadow generator. -/
noncomputable def stoneShadowYosida (S : H →L[ℂ] H)
    (lam : ℝ) : H →L[ℝ] H :=
  yosidaApprox (stoneShadowSemigroup S) lam
    (stoneShadowResolvent S lam)

theorem stoneShadow_smul_norm_le (S : H →L[ℂ] H)
    (hS : ∀ u, ‖S u‖ ≤ ‖u‖) {lam : ℝ} (hlam : 0 < lam) :
    ‖(lam + 1)⁻¹ • S.restrictScalars ℝ‖ ≤ (lam + 1)⁻¹ := by
  have hc : (0:ℝ) ≤ (lam + 1)⁻¹ := by positivity
  calc ‖(lam + 1)⁻¹ • S.restrictScalars ℝ‖
      = (lam + 1)⁻¹ * ‖S.restrictScalars ℝ‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    _ ≤ (lam + 1)⁻¹ * 1 := mul_le_mul_of_nonneg_left
        (stoneShadow_restrictScalars_norm_le_one S hS) hc
    _ = (lam + 1)⁻¹ := mul_one _

theorem stoneShadow_smul_norm_lt_one (S : H →L[ℂ] H)
    (hS : ∀ u, ‖S u‖ ≤ ‖u‖) {lam : ℝ} (hlam : 0 < lam) :
    ‖(lam + 1)⁻¹ • S.restrictScalars ℝ‖ < 1 := by
  refine lt_of_le_of_lt
    (stoneShadow_smul_norm_le S hS hlam) ?_
  rw [inv_lt_one_iff₀]
  right
  linarith

theorem stoneShadow_summable_pow (S : H →L[ℂ] H)
    (hS : ∀ u, ‖S u‖ ≤ ‖u‖) {lam : ℝ} (hlam : 0 < lam) :
    Summable (fun n : ℕ =>
      ((lam + 1)⁻¹ • S.restrictScalars ℝ) ^ n) :=
  summable_geometric_of_norm_lt_one
    (stoneShadow_smul_norm_lt_one S hS hlam)

/-- Key pointwise algebra: `λ • u - A u` is `(λ+1)` times
`(1 - (λ+1)⁻¹ • S) u`. -/
theorem stoneShadow_lam_sub_gen (S : H →L[ℂ] H)
    {lam : ℝ} (hlam : 0 < lam) (u : H) :
    lam • u - stoneShadowGen S u
      = (lam + 1) • ((1 - (lam + 1)⁻¹
          • S.restrictScalars ℝ) u) := by
  have hne : lam + 1 ≠ 0 := by positivity
  have h1 : (lam + 1) • ((lam + 1)⁻¹ • S u) = S u := by
    rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
  simp only [stoneShadowGen_apply, sub_apply, smul_apply,
    one_apply_eq_self]
  show lam • u - (S u - u)
    = (lam + 1) • (u - (lam + 1)⁻¹ • S u)
  rw [smul_sub, h1]
  module

/-- The Neumann resolvent satisfies the algebraic
resolvent specification for the shadow semigroup at every
`λ > 0`. -/
theorem stoneShadowResolvent_spec (S : H →L[ℂ] H)
    (hS : ∀ u, ‖S u‖ ≤ ‖u‖) {lam : ℝ} (hlam : 0 < lam) :
    ResolventSpec (stoneShadowSemigroup S) lam
      (stoneShadowResolvent S lam) := by
  have hne : lam + 1 ≠ 0 := by positivity
  have hsumm := stoneShadow_summable_pow S hS hlam
  have hG1 : (∑' n : ℕ,
        ((lam + 1)⁻¹ • S.restrictScalars ℝ) ^ n)
      * (1 - (lam + 1)⁻¹ • S.restrictScalars ℝ) = 1 :=
    hsumm.tsum_pow_mul_one_sub
  have hG2 : (1 - (lam + 1)⁻¹ • S.restrictScalars ℝ)
      * (∑' n : ℕ,
        ((lam + 1)⁻¹ • S.restrictScalars ℝ) ^ n) = 1 :=
    hsumm.one_sub_mul_tsum_pow
  have hgen : ∀ u (hu : u ∈
        (stoneShadowSemigroup S).genDom),
      (stoneShadowSemigroup S).genVal hu = S u - u :=
    fun u hu => stoneShadowSemigroup_genVal_apply S u hu
  constructor
  · intro u hu
    have harg : lam • u
        - (stoneShadowSemigroup S).genVal hu
        = (lam + 1) • ((1 - (lam + 1)⁻¹
            • S.restrictScalars ℝ) u) := by
      rw [hgen u hu]
      have := stoneShadow_lam_sub_gen S hlam u
      rwa [stoneShadowGen_apply] at this
    rw [harg]
    show stoneShadowResolvent S lam _ = u
    simp only [stoneShadowResolvent,
      smul_apply, map_smul]
    rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
    have hmul : ∀ (P Q : H →L[ℝ] H) (z : H),
        (P * Q) z = P (Q z) := fun P Q z => rfl
    rw [← hmul, hG1]
    rfl
  · intro y
    refine ⟨?_, ?_⟩
    · rw [stoneShadowSemigroup_genDom]
      exact Submodule.mem_top
    · rw [hgen _ _]
      have hRy : stoneShadowResolvent S lam y
          = (lam + 1)⁻¹ • ((∑' n : ℕ,
              ((lam + 1)⁻¹ • S.restrictScalars ℝ) ^ n) y) := by
        simp [stoneShadowResolvent]
      have hkey : (1 - (lam + 1)⁻¹ • S.restrictScalars ℝ)
          (stoneShadowResolvent S lam y)
          = (lam + 1)⁻¹ • y := by
        rw [hRy, map_smul]
        congr 1
        have hmul : ∀ (P Q : H →L[ℝ] H) (z : H),
            (P * Q) z = P (Q z) := fun P Q z => rfl
        rw [← hmul, hG2]
        rfl
      have h := stoneShadow_lam_sub_gen S hlam
        (stoneShadowResolvent S lam y)
      rw [hkey, stoneShadowGen_apply, smul_smul,
        mul_inv_cancel₀ hne, one_smul] at h
      exact h

/-- The same resolvent in the `HasResolventAt` dialect for
the shadow generator on the top submodule. -/
theorem stoneShadowResolvent_hasResolventAt
    (S : H →L[ℂ] H) (hS : ∀ u, ‖S u‖ ≤ ‖u‖)
    {lam : ℝ} (hlam : 0 < lam) :
    HasResolventAt ⊤ (stoneShadowGenLin S) lam
      (stoneShadowResolvent S lam) := by
  have hspec := stoneShadowResolvent_spec S hS hlam
  constructor
  · intro x
    have hx : (x : H) ∈ (stoneShadowSemigroup S).genDom := by
      rw [stoneShadowSemigroup_genDom]
      exact Submodule.mem_top
    have h1 := hspec.1 (x : H) hx
    have hgen : (stoneShadowSemigroup S).genVal hx
        = S (x : H) - (x : H) :=
      stoneShadowSemigroup_genVal_apply S (x : H) hx
    rw [lamSub_apply, stoneShadowGenLin_apply, ← hgen]
    exact h1
  · intro y
    obtain ⟨hmem, hres⟩ := hspec.2 y
    refine ⟨Submodule.mem_top, ?_⟩
    have hgen : (stoneShadowSemigroup S).genVal
          (show stoneShadowResolvent S lam y ∈
            (stoneShadowSemigroup S).genDom from
            (hspec.2 y).1)
        = S (stoneShadowResolvent S lam y)
          - stoneShadowResolvent S lam y :=
      stoneShadowSemigroup_genVal_apply S _ (hspec.2 y).1
    rw [lamSub_apply, stoneShadowGenLin_apply, ← hgen]
    exact hres

/-- Hille--Yosida bound at `n = 1`: `‖R(λ)‖ ≤ λ⁻¹`. -/
theorem stoneShadowResolvent_norm_le (S : H →L[ℂ] H)
    (hS : ∀ u, ‖S u‖ ≤ ‖u‖) {lam : ℝ} (hlam : 0 < lam) :
    ‖stoneShadowResolvent S lam‖ ≤ lam⁻¹ := by
  have hc0 : (0:ℝ) ≤ (lam + 1)⁻¹ := by positivity
  have hc1 : (lam + 1)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right; linarith
  have hnormpow : ∀ n : ℕ,
      ‖((lam + 1)⁻¹ • S.restrictScalars ℝ) ^ n‖
        ≤ ((lam + 1)⁻¹) ^ n := fun n =>
    le_trans (norm_pow_le_clm _ n)
      (pow_le_pow_left₀ (norm_nonneg _)
        (stoneShadow_smul_norm_le S hS hlam) n)
  have hsumm_norm : Summable (fun n : ℕ =>
      ‖((lam + 1)⁻¹ • S.restrictScalars ℝ) ^ n‖) :=
    summable_norm_geometric_of_norm_lt_one
      (stoneShadow_smul_norm_lt_one S hS hlam)
  have hsumm_c : Summable (fun n : ℕ =>
      ((lam + 1)⁻¹) ^ n) :=
    summable_geometric_of_lt_one hc0 hc1
  calc ‖stoneShadowResolvent S lam‖
      ≤ (lam + 1)⁻¹ * ‖∑' n : ℕ,
          ((lam + 1)⁻¹ • S.restrictScalars ℝ) ^ n‖ := by
        rw [stoneShadowResolvent, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg hc0]
    _ ≤ (lam + 1)⁻¹ * ∑' n : ℕ, ((lam + 1)⁻¹) ^ n := by
        apply mul_le_mul_of_nonneg_left _ hc0
        exact le_trans
          (norm_tsum_le_tsum_norm hsumm_norm)
          (hsumm_norm.tsum_le_tsum hnormpow hsumm_c)
    _ = lam⁻¹ := by
        rw [tsum_geometric_of_lt_one hc0 hc1]
        field_simp
        rw [add_sub_cancel_right, div_self hlam.ne']

/-- Hille--Yosida power bounds at every `n`. -/
theorem stoneShadowResolvent_pow_norm_le
    (S : H →L[ℂ] H) (hS : ∀ u, ‖S u‖ ≤ ‖u‖)
    {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    ‖(stoneShadowResolvent S lam) ^ n‖ ≤ (lam⁻¹) ^ n :=
  le_trans (norm_pow_le_clm _ n)
    (pow_le_pow_left₀ (norm_nonneg _)
      (stoneShadowResolvent_norm_le S hS hlam) n)

/-- Dissipativity of the shadow generator in resolvent-bound
form. -/
theorem stoneShadowGen_dissBound (S : H →L[ℂ] H)
    (hS : ∀ u, ‖S u‖ ≤ ‖u‖) :
    DissBound ⊤ (stoneShadowGenLin S) := by
  intro lam hlam x
  have h1 := (stoneShadowResolvent_hasResolventAt S hS
    hlam).1 x
  have hnorm : ‖(x : H)‖
      ≤ lam⁻¹ * ‖lamSub ⊤ (stoneShadowGenLin S) lam x‖ := by
    calc ‖(x : H)‖
        = ‖stoneShadowResolvent S lam
            (lamSub ⊤ (stoneShadowGenLin S) lam x)‖ := by
          rw [h1]
      _ ≤ ‖stoneShadowResolvent S lam‖
          * ‖lamSub ⊤ (stoneShadowGenLin S) lam x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ lam⁻¹
          * ‖lamSub ⊤ (stoneShadowGenLin S) lam x‖ :=
          mul_le_mul_of_nonneg_right
            (stoneShadowResolvent_norm_le S hS hlam)
            (norm_nonneg _)
  have h2 : lam * ‖(x : H)‖
      ≤ lam * (lam⁻¹
          * ‖lamSub ⊤ (stoneShadowGenLin S) lam x‖) :=
    mul_le_mul_of_nonneg_left hnorm hlam.le
  rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul,
    lamSub_apply, stoneShadowGenLin_apply] at h2
  exact h2

/-- Contraction Hille--Yosida applied to the shadow
generator: some contraction semigroup has generator domain
`⊤` and generator values `S u - u`. (The shadow semigroup
above is such a semigroup by direct construction; this is
the generation-theorem route to the same seat, and no
identification beyond the generator data is claimed.) -/
theorem stoneShadow_hille_yosida (S : H →L[ℂ] H)
    (hS : ∀ u, ‖S u‖ ≤ ‖u‖) :
    ∃ U : C0Semigroup H,
      (∀ t : ℝ, 0 ≤ t → ‖U.toFun t‖ ≤ 1)
      ∧ U.genDom = ⊤
      ∧ ∀ x : (⊤ : Submodule ℝ H),
          U.HasGen (x : H) (S (x : H) - (x : H)) := by
  obtain ⟨U, hU1, hU2, hU3⟩ := hille_yosida_contraction
    ⊤ (stoneShadowGenLin S)
    (by simp [Dense, Submodule.top_coe])
    (stoneShadowResolvent S)
    (fun lam hlam =>
      stoneShadowResolvent_hasResolventAt S hS hlam)
    (fun lam hlam n =>
      stoneShadowResolvent_pow_norm_le S hS hlam n)
  exact ⟨U, hU1, hU2, fun x => by
    have := hU3 x
    rwa [stoneShadowGenLin_apply] at this⟩

/-- Finite-piece identity: the partial Neumann sum inverts
`(λ+1) • 1 - S` up to the explicit remainder
`((λ+1)⁻¹ • S)^N`. -/
theorem stoneShadowResolventPartial_mul (S : H →L[ℂ] H)
    {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    ((lam + 1) • (1 : H →L[ℝ] H) - S.restrictScalars ℝ)
      * stoneShadowResolventPartial S lam N
      = 1 - ((lam + 1)⁻¹ • S.restrictScalars ℝ) ^ N := by
  have hne : lam + 1 ≠ 0 := by positivity
  have hfact : (lam + 1) • (1 : H →L[ℝ] H)
        - S.restrictScalars ℝ
      = (lam + 1) • (1 - (lam + 1)⁻¹
          • S.restrictScalars ℝ) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hne, one_smul]
  rw [hfact, stoneShadowResolventPartial,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    smul_smul, mul_inv_cancel₀ hne, one_smul]
  exact mul_neg_geom_sum _ N

/-- The finite-piece remainder decays geometrically. -/
theorem stoneShadowResolventPartial_remainder_norm_le
    (S : H →L[ℂ] H) (hS : ∀ u, ‖S u‖ ≤ ‖u‖)
    {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    ‖((lam + 1)⁻¹ • S.restrictScalars ℝ) ^ N‖
      ≤ ((lam + 1)⁻¹) ^ N :=
  le_trans (norm_pow_le_clm _ N)
    (pow_le_pow_left₀ (norm_nonneg _)
      (stoneShadow_smul_norm_le S hS hlam) N)

/-- Every finite partial sum already obeys the
Hille--Yosida bound `‖R_N(λ)‖ ≤ λ⁻¹`. -/
theorem stoneShadowResolventPartial_norm_le
    (S : H →L[ℂ] H) (hS : ∀ u, ‖S u‖ ≤ ‖u‖)
    {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    ‖stoneShadowResolventPartial S lam N‖ ≤ lam⁻¹ := by
  have hc0 : (0:ℝ) ≤ (lam + 1)⁻¹ := by positivity
  have hc1 : (lam + 1)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right; linarith
  have hsumm_c : Summable (fun n : ℕ =>
      ((lam + 1)⁻¹) ^ n) :=
    summable_geometric_of_lt_one hc0 hc1
  calc ‖stoneShadowResolventPartial S lam N‖
      ≤ (lam + 1)⁻¹ * ∑ n ∈ Finset.range N,
          ((lam + 1)⁻¹) ^ n := by
        rw [stoneShadowResolventPartial, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg hc0]
        apply mul_le_mul_of_nonneg_left _ hc0
        refine le_trans (norm_sum_le _ _) ?_
        apply Finset.sum_le_sum
        intro n _
        exact stoneShadowResolventPartial_remainder_norm_le
          S hS hlam n
    _ ≤ (lam + 1)⁻¹ * ∑' n : ℕ, ((lam + 1)⁻¹) ^ n := by
        apply mul_le_mul_of_nonneg_left _ hc0
        exact hsumm_c.sum_le_tsum (Finset.range N)
          (fun n _ => by positivity)
    _ = lam⁻¹ := by
        rw [tsum_geometric_of_lt_one hc0 hc1]
        field_simp
        rw [add_sub_cancel_right, div_self hlam.ne']

/-- Finite pieces converge to the resolvent. -/
theorem stoneShadowResolventPartial_tendsto
    (S : H →L[ℂ] H) (hS : ∀ u, ‖S u‖ ≤ ‖u‖)
    {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun N : ℕ =>
        stoneShadowResolventPartial S lam N)
      atTop (𝓝 (stoneShadowResolvent S lam)) := by
  have h := (stoneShadow_summable_pow S hS
    hlam).hasSum.tendsto_sum_nat
  have h2 := h.const_smul (lam + 1)⁻¹
  simpa [stoneShadowResolventPartial,
    stoneShadowResolvent] using h2

/-- `λ • R(λ) u → u` as `λ → ∞`. -/
theorem stoneShadowResolvent_smul_tendsto
    (S : H →L[ℂ] H) (hS : ∀ u, ‖S u‖ ≤ ‖u‖) (u : H) :
    Tendsto (fun lam : ℝ =>
        lam • stoneShadowResolvent S lam u)
      atTop (𝓝 u) := by
  have hdiff : ∀ lam : ℝ, 0 < lam →
      lam • stoneShadowResolvent S lam u - u
        = stoneShadowResolvent S lam
            (stoneShadowGen S u) := by
    intro lam hlam
    have hspec := stoneShadowResolvent_spec S hS hlam
    have hu : u ∈ (stoneShadowSemigroup S).genDom := by
      rw [stoneShadowSemigroup_genDom]
      exact Submodule.mem_top
    have h1 := resolvent_apply_gen
      (stoneShadowSemigroup S) lam
      (stoneShadowResolvent S lam) hspec hu
    rw [stoneShadowSemigroup_genVal_apply S u hu,
      ← stoneShadowGen_apply] at h1
    exact h1.symm
  have hnorm : Tendsto (fun lam : ℝ =>
        stoneShadowResolvent S lam (stoneShadowGen S u))
      atTop (𝓝 0) := by
    have htop : Tendsto (fun lam : ℝ =>
          lam⁻¹ * ‖stoneShadowGen S u‖) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul
        (tendsto_const_nhds (x := ‖stoneShadowGen S u‖))
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds htop
    · filter_upwards with lam
      exact norm_nonneg _
    · filter_upwards [eventually_gt_atTop 0] with lam hlam
      calc ‖stoneShadowResolvent S lam
            (stoneShadowGen S u)‖
          ≤ ‖stoneShadowResolvent S lam‖
            * ‖stoneShadowGen S u‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ lam⁻¹ * ‖stoneShadowGen S u‖ :=
            mul_le_mul_of_nonneg_right
              (stoneShadowResolvent_norm_le S hS hlam)
              (norm_nonneg _)
  have hsub : Tendsto (fun lam : ℝ =>
        lam • stoneShadowResolvent S lam u - u)
      atTop (𝓝 0) := by
    apply hnorm.congr'
    filter_upwards [eventually_gt_atTop 0] with lam hlam
    exact (hdiff lam hlam).symm
  have hfin := hsub.add (tendsto_const_nhds (x := u))
  simpa only [sub_add_cancel, zero_add] using hfin

/-- Yosida approximants converge to the shadow generator
at every vector (the domain is everything). -/
theorem stoneShadowYosida_tendsto (S : H →L[ℂ] H)
    (hS : ∀ u, ‖S u‖ ≤ ‖u‖) (u : H) :
    Tendsto (fun lam : ℝ => stoneShadowYosida S lam u)
      atTop (𝓝 (S u - u)) := by
  have hu : u ∈ (stoneShadowSemigroup S).genDom := by
    rw [stoneShadowSemigroup_genDom]
    exact Submodule.mem_top
  have h := yosidaApprox_tendsto (stoneShadowSemigroup S)
    (stoneShadowResolvent S)
    (fun lam hlam => stoneShadowResolvent_spec S hS hlam)
    (fun z => stoneShadowResolvent_smul_tendsto S hS z) hu
  rw [stoneShadowSemigroup_genVal_apply S u hu] at h
  exact h

theorem stoneShadowYosida_apply (S : H →L[ℂ] H)
    (lam : ℝ) (u : H) :
    stoneShadowYosida S lam u
      = lam • (lam • stoneShadowResolvent S lam u - u) :=
  yosidaApprox_apply _ _ _ _

/-- Exponentials of Yosida approximants are contractions. -/
theorem stoneShadowYosida_exp_opNorm_le (S : H →L[ℂ] H)
    (hS : ∀ u, ‖S u‖ ≤ ‖u‖) {lam : ℝ} (hlam : 0 < lam)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • stoneShadowYosida S lam)‖ ≤ 1 := by
  have h := exp_yosidaA_opNorm_le (stoneShadowResolvent S)
    (fun mu hmu => stoneShadowResolvent_norm_le S hS hmu)
    hlam ht
  rwa [yosidaA_eq_yosidaApprox] at h

end ShadowGenerator

/-! ## The completed OS quotient seat -/

section CompletedOSShadow

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  (F : OSComplexRPForm E) (T : E →ₗ[ℂ] E)
  (hT : ∀ x y, F.form (T x) y = F.form x (T y))
  (hpos : ∀ x, 0 ≤ (F.form x (T x)).re)
  (hcontr : ∀ x, (F.form (T x) (T x)).re
    ≤ (F.form x x).re)

/-- Shadow generator on an embedded quotient point is the
embedded quotient difference. -/
theorem osShadowGen_apply_embed
    (a : OSQuotientPreHilbert F) :
    stoneShadowGen (osCompletedQuotientTransfer F T hT hcontr)
        (osEmbed _ a)
      = osEmbed _ (osQuotientTransfer F T hT a - a) := by
  rw [stoneShadowGen_apply,
    osCompletedQuotientTransfer_embed, ← map_sub]

/-- Discrete iterates of the completed transfer agree with
the embedded quotient iterates. -/
theorem osShadow_iterate_embed (n : ℕ)
    (a : OSQuotientPreHilbert F) :
    (osCompletedQuotientTransfer F T hT hcontr)^[n]
        (osEmbed _ a)
      = osEmbed _ ((osQuotientTransfer F T hT)^[n] a) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih,
        osCompletedQuotientTransfer_embed]

/-- The shadow semigroup of the completed OS transfer is a
contraction semigroup on the completed quotient. -/
theorem osShadowSemigroup_opNorm_le_one {t : ℝ}
    (ht : 0 ≤ t) :
    ‖(stoneShadowSemigroup
        (osCompletedQuotientTransfer F T hT hcontr)).toFun
          t‖ ≤ 1 :=
  stoneShadowSemigroup_opNorm_le_one _
    (osCompletedQuotientTransfer_contraction F T hT hcontr)
    ht

/-- Every completed point has shadow generator value the
finite difference of the completed transfer. -/
theorem osShadowSemigroup_hasGen
    (u : OSCompletion (OSQuotientPreHilbert F)) :
    (stoneShadowSemigroup
        (osCompletedQuotientTransfer F T hT hcontr)).HasGen
      u (osCompletedQuotientTransfer F T hT hcontr u - u) :=
  stoneShadowSemigroup_hasGen _ u

/-- Resolvent specification for the completed OS shadow at
every `λ > 0`, with Hille--Yosida power bounds. -/
theorem osShadowResolvent_spec {lam : ℝ} (hlam : 0 < lam) :
    ResolventSpec
        (stoneShadowSemigroup
          (osCompletedQuotientTransfer F T hT hcontr)) lam
        (stoneShadowResolvent
          (osCompletedQuotientTransfer F T hT hcontr) lam)
      ∧ ∀ n : ℕ,
          ‖(stoneShadowResolvent
              (osCompletedQuotientTransfer F T hT hcontr)
                lam) ^ n‖ ≤ (lam⁻¹) ^ n :=
  ⟨stoneShadowResolvent_spec _
      (osCompletedQuotientTransfer_contraction F T hT hcontr)
      hlam,
    fun n => stoneShadowResolvent_pow_norm_le _
      (osCompletedQuotientTransfer_contraction F T hT hcontr)
      hlam n⟩

/-- Contraction Hille--Yosida for the completed OS shadow
generator. -/
theorem osShadow_hille_yosida :
    ∃ U : C0Semigroup
        (OSCompletion (OSQuotientPreHilbert F)),
      (∀ t : ℝ, 0 ≤ t → ‖U.toFun t‖ ≤ 1)
      ∧ U.genDom = ⊤
      ∧ ∀ x : (⊤ : Submodule ℝ
            (OSCompletion (OSQuotientPreHilbert F))),
          U.HasGen (x : OSCompletion
              (OSQuotientPreHilbert F))
            (osCompletedQuotientTransfer F T hT hcontr
                (x : OSCompletion
                  (OSQuotientPreHilbert F))
              - (x : OSCompletion
                  (OSQuotientPreHilbert F))) :=
  stoneShadow_hille_yosida _
    (osCompletedQuotientTransfer_contraction F T hT hcontr)

end CompletedOSShadow

/-! ## Kills -/

section Kills

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

/-- A bounded-generator semigroup at time `1` is a unit in
the operator algebra. -/
theorem expSemigroup_one_isUnit (A : H →L[ℝ] H) :
    IsUnit ((expSemigroup A).toFun 1) := by
  show IsUnit (NormedSpace.exp ((1 : ℝ) • A))
  letI : NormedAlgebra ℚ (H →L[ℝ] H) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  exact NormedSpace.isUnit_exp _

/-- KILL: no bounded generator has exponential `0` at time
`1`. A transfer that kills vectors is not the time-one map
of a bounded-generator semigroup; there is no bounded
logarithm / bounded Hamiltonian for it. -/
theorem no_bounded_generator_exp_eq_zero :
    ¬ ∃ A : H →L[ℝ] H, (expSemigroup A).toFun 1 = 0 := by
  rintro ⟨A, hA⟩
  have hunit := expSemigroup_one_isUnit (H := H) A
  rw [hA] at hunit
  obtain ⟨u, hu⟩ := hunit
  have h10 : (1 : H →L[ℝ] H) = 0 := by
    have h := u.mul_inv
    rw [hu, zero_mul] at h
    exact h.symm
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have happ := congrFun (congrArg DFunLike.coe h10) x
  simp at happ
  exact hx happ

/-- KILL, concrete: the shadow semigroup of the zero
transfer at time `1` is `e⁻¹ • 1`, not the discrete
transfer `0`. The shadow interpolation is not the discrete
semigroup. -/
theorem stoneShadowSemigroup_zero_apply (u : H) :
    (stoneShadowSemigroup (0 : H →L[ℂ] H)).toFun 1 u
      = Real.exp (-1) • u := by
  have hgen : stoneShadowGen (0 : H →L[ℂ] H)
      = (-1 : ℝ) • (1 : H →L[ℝ] H) := by
    ext v
    simp [stoneShadowGen_apply]
  show NormedSpace.exp
      ((1 : ℝ) • stoneShadowGen (0 : H →L[ℂ] H)) u = _
  rw [hgen]
  have hsmul : (1 : ℝ) • ((-1 : ℝ) • (1 : H →L[ℝ] H))
      = (-1 : ℝ) • (1 : H →L[ℝ] H) := by module
  rw [hsmul, exp_smul_one_real]
  simp

theorem stoneShadowSemigroup_zero_ne_zero :
    (stoneShadowSemigroup (0 : H →L[ℂ] H)).toFun 1 ≠ 0 := by
  intro h0
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have happ := congrFun (congrArg DFunLike.coe h0) x
  rw [stoneShadowSemigroup_zero_apply] at happ
  simp only [zero_apply] at happ
  exact smul_ne_zero (Real.exp_ne_zero (-1)) hx happ

/-- KILL: `λ > 0` is essential. For `S = 1` the shadow
generator is `0` and there is no resolvent at `λ = 0`. -/
theorem stoneShadow_no_resolvent_zero_of_one :
    ¬ ∃ R : H →L[ℝ] H,
        ResolventSpec (stoneShadowSemigroup (1 : H →L[ℂ] H))
          0 R := by
  rintro ⟨R, hR⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hmem : x ∈ (stoneShadowSemigroup
      (1 : H →L[ℂ] H)).genDom := by
    rw [stoneShadowSemigroup_genDom]
    exact Submodule.mem_top
  have h1 := hR.1 x hmem
  rw [stoneShadowSemigroup_genVal_apply] at h1
  simp at h1
  exact hx h1.symm

/-- KILL: contraction is essential. For `S = 2 • 1` there
is no resolvent at `λ = 1`, since `λ - (S - 1) = 0`. -/
theorem stoneShadow_no_resolvent_one_of_two :
    ¬ ∃ R : H →L[ℝ] H,
        ResolventSpec
          (stoneShadowSemigroup ((2 : ℂ) • (1 : H →L[ℂ] H)))
          1 R := by
  rintro ⟨R, hR⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hmem : x ∈ (stoneShadowSemigroup
      ((2 : ℂ) • (1 : H →L[ℂ] H))).genDom := by
    rw [stoneShadowSemigroup_genDom]
    exact Submodule.mem_top
  have h1 := hR.1 x hmem
  rw [stoneShadowSemigroup_genVal_apply] at h1
  have hSx : ((2 : ℂ) • (1 : H →L[ℂ] H)) x = (2 : ℂ) • x := by
    simp
  rw [hSx] at h1
  have harg : (1 : ℝ) • x - ((2 : ℂ) • x - x) = 0 := by
    have h2 : (2 : ℂ) • x = x + x := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul,
        one_smul]
    rw [h2, one_smul]
    abel
  rw [harg, map_zero] at h1
  exact hx h1.symm

/-- KILL: the unbounded diagonal multiplier on
finite-support sequences has no bounded extension to the
completion, so no bounded generator shadow seats it. An
everywhere-defined bounded generator is exactly what the
unbounded case refuses. -/
theorem stoneShadow_unbounded_no_bounded_extension :
    ¬ ∃ B : OSCompletion osFiniteSupport →L[ℂ]
        OSCompletion osFiniteSupport,
      ∀ x, B (osEmbed osFiniteSupport x)
        = osEmbed osFiniteSupport (osDiagUnbounded x) :=
  osDiagUnbounded_no_extension

end Kills

/-! ## Pin -/

/-- Pin: completed OS quotient contraction transfer, its
bounded shadow generator and contraction semigroup,
Neumann resolvent with finite pieces and Hille--Yosida
power bounds, Yosida convergence, finite-dimensional
completion adding nothing, and the unbounded-extension
kill. NOT Stone's theorem, NOT OS reconstruction, no
continuum claim; see the header fence. NO CLAIM, dials
1/4, moved 0. -/
theorem stone_generator_completion_seat_pin
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (F : OSComplexRPForm E) (T : E →ₗ[ℂ] E)
    (hT : ∀ x y, F.form (T x) y = F.form x (T y))
    (hpos : ∀ x, 0 ≤ (F.form x (T x)).re)
    (hcontr : ∀ x, (F.form (T x) (T x)).re
      ≤ (F.form x x).re)
    (a : OSQuotientPreHilbert F)
    (u : OSCompletion (OSQuotientPreHilbert F))
    {lam : ℝ} (hlam : 0 < lam) {t : ℝ} (ht : 0 ≤ t)
    (N n : ℕ) {m : ℕ} (G : OSComplexRPForm (Fin m → ℂ)) :
    (‖osCompletedQuotientTransfer F T hT hcontr u‖ ≤ ‖u‖)
    ∧ (0 ≤ (inner ℂ u
        (osCompletedQuotientTransfer F T hT hcontr
          u)).re)
    ∧ (∀ v, inner ℂ
          (osCompletedQuotientTransfer F T hT hcontr u) v
        = inner ℂ u
            (osCompletedQuotientTransfer F T hT hcontr v))
    ∧ (stoneShadowGen
          (osCompletedQuotientTransfer F T hT hcontr)
          (osEmbed _ a)
        = osEmbed _ (osQuotientTransfer F T hT a - a))
    ∧ ((osCompletedQuotientTransfer F T hT hcontr)^[n]
          (osEmbed _ a)
        = osEmbed _ ((osQuotientTransfer F T hT)^[n] a))
    ∧ (‖(stoneShadowSemigroup
          (osCompletedQuotientTransfer F T hT hcontr)).toFun
            t‖ ≤ 1)
    ∧ ((stoneShadowSemigroup
          (osCompletedQuotientTransfer F T hT hcontr)).HasGen
        u (osCompletedQuotientTransfer F T hT hcontr u - u))
    ∧ ((stoneShadowSemigroup
          (osCompletedQuotientTransfer F T hT hcontr)).genDom
        = ⊤)
    ∧ ResolventSpec
        (stoneShadowSemigroup
          (osCompletedQuotientTransfer F T hT hcontr)) lam
        (stoneShadowResolvent
          (osCompletedQuotientTransfer F T hT hcontr) lam)
    ∧ (∀ k : ℕ,
        ‖(stoneShadowResolvent
            (osCompletedQuotientTransfer F T hT hcontr)
              lam) ^ k‖ ≤ (lam⁻¹) ^ k)
    ∧ (((lam + 1) • (1 : OSCompletion
            (OSQuotientPreHilbert F) →L[ℝ] OSCompletion
            (OSQuotientPreHilbert F))
          - (osCompletedQuotientTransfer F T hT hcontr).restrictScalars ℝ)
        * stoneShadowResolventPartial
            (osCompletedQuotientTransfer F T hT hcontr)
            lam N
        = 1 - ((lam + 1)⁻¹
            • (osCompletedQuotientTransfer F T hT hcontr).restrictScalars ℝ) ^ N)
    ∧ (‖stoneShadowResolventPartial
          (osCompletedQuotientTransfer F T hT hcontr)
          lam N‖ ≤ lam⁻¹)
    ∧ Tendsto (fun N : ℕ => stoneShadowResolventPartial
          (osCompletedQuotientTransfer F T hT hcontr)
          lam N)
        atTop (𝓝 (stoneShadowResolvent
          (osCompletedQuotientTransfer F T hT hcontr) lam))
    ∧ Tendsto (fun mu : ℝ => stoneShadowYosida
          (osCompletedQuotientTransfer F T hT hcontr) mu u)
        atTop (𝓝 (osCompletedQuotientTransfer F T hT hcontr
          u - u))
    ∧ Function.Surjective (osEmbed (OSQuotientPreHilbert G))
    ∧ (¬ ∃ B : OSCompletion osFiniteSupport →L[ℂ]
          OSCompletion osFiniteSupport,
        ∀ x, B (osEmbed osFiniteSupport x)
          = osEmbed osFiniteSupport (osDiagUnbounded x)) := by
  have hS := osCompletedQuotientTransfer_contraction
    F T hT hcontr
  have hfin : FiniteDimensional ℂ
      (OSQuotientPreHilbert G) :=
    inferInstanceAs
      (FiniteDimensional ℂ ((Fin m → ℂ) ⧸ G.radical))
  exact ⟨hS u,
    osCompletedQuotientTransfer_pos F T hT hcontr hpos u,
    fun v => osCompletedQuotientTransfer_symmetric F T hT
      hcontr u v,
    osShadowGen_apply_embed F T hT hcontr a,
    osShadow_iterate_embed F T hT hcontr n a,
    osShadowSemigroup_opNorm_le_one F T hT hcontr ht,
    osShadowSemigroup_hasGen F T hT hcontr u,
    stoneShadowSemigroup_genDom _,
    (osShadowResolvent_spec F T hT hcontr hlam).1,
    (osShadowResolvent_spec F T hT hcontr hlam).2,
    stoneShadowResolventPartial_mul _ hlam N,
    stoneShadowResolventPartial_norm_le _ hS hlam N,
    stoneShadowResolventPartial_tendsto _ hS hlam,
    stoneShadowYosida_tendsto _ hS u,
    @osEmbed_surjective_of_finiteDimensional _ _ _ hfin,
    stoneShadow_unbounded_no_bounded_extension⟩

end ThetLogos
