import ThetLogos.WilsonCharacterExpansionSeatPin
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Complex.Basic

/-!
# CompactCharacterExpansionSeatPin — abstract compact-group
character expansion hypotheses, transfer positivity, and the
sign / completeness kills

**NO CLAIM. Dials 1/4, moved 0. Separate lane file: not imported
into the root, not committed, not pushed, no census change.
Zero sorry target.**

## The seat, stated exactly

`PeterWeylCharacterSeatPin` pins the finite-group shadow and
`WilsonCharacterExpansionSeatPin` derives a nonnegative finite
expansion for a polynomial Wilson crossing weight. This file
states the **abstract compact-group hypotheses** those finite
seats point at, and proves exactly what follows from them —
no more. The data are:

* a compact topological group `G` and an index type `ι`
  (the would-be irreducible labels; no irreducibility, no
  orthogonality, and no Peter–Weyl theorem is assumed or proved);
* real coefficients `coeff : ι → ℝ`, **summable**;
* features `feature i : G → ℂ`, each a **continuous
  one-dimensional unitary character** in the sense of
  `IsUnitaryChar` (multiplicative, `feature i 1 = 1`,
  `feature i g⁻¹ = conj (feature i g)`), hence `‖feature i g‖ = 1`.

The weight is the absolutely convergent expansion
`weight g = ∑' i, (coeff i : ℂ) * feature i g` and the
transfer kernel is `transferKernel x y = weight (x⁻¹ * y)`.
Two further hypotheses are isolated as separate predicates,
because they do different work:

* **Sign**: `∀ i, 0 ≤ coeff i`. This is the positivity input.
* **Completeness** (`IsSummablyComplete`): every continuous
  class function on `G` admits a summable complex-coefficient
  expansion in the features. This is the coverage input: it
  says the family reaches every class weight. It is stated in
  the exact-representation summable sense used here, which is
  stronger than Peter–Weyl density in `L²` or uniform
  approximation by matrix coefficients; no equivalence with
  those is claimed.

## What is proved

* The weight is a continuous class function, Hermitian
  (`weight g⁻¹ = conj (weight g)`), normalized by
  `weight 1 = ((∑' i, coeff i : ℝ) : ℂ)`, and bounded by
  `∑' i, |coeff i|`. The transfer kernel is continuous on
  `G × G`, Hermitian, has constant diagonal `weight 1`, and
  has the exact expansion
  `transferKernel x y = ∑' i, coeff i * conj (feature i x)
  * feature i y`.
* **Exact finite-point quadratic form, no sign needed**: for
  any finite points `x k` and weights `a k`,
  `∑ k, ∑ l, conj (a k) * transferKernel (x k) (x l) * a l`
  is exactly the real cast of
  `∑' i, coeff i * ‖∑ l, feature i (x l) * a l‖ ^ 2`.
* **Transfer positivity from the sign**: under
  `∀ i, 0 ≤ coeff i` that quadratic form is positive
  semidefinite (real part nonnegative, imaginary part zero),
  for every finite point configuration; on a finite group it
  specializes to `kernelQuadForm` of the previous seats.
  Finite truncations of the expansion are likewise PSD under
  the sign. Completeness is **not** used for positivity of a
  represented kernel — it is coverage, not positivity — and
  the theorem statements show this on their face.

## Kills, on the face

* **Sign kill (load-bearing for positivity)**: on
  `G = Multiplicative (ZMod 2)` with the complete feature
  family `{1, sign}` and coefficients `(2, -1)`, the weight
  `2 - sign` is pointwise strictly positive (`1` at the
  identity, `3` at the nontrivial element), the expansion is
  exact and summable and the family is complete — yet the
  transfer quadratic form on `(1, -1)` is exactly `-4`.
  Dropping the sign, every other hypothesis standing,
  destroys transfer positivity. Pointwise positivity of the
  weight does not substitute for the coefficient sign.
* **Completeness kill (load-bearing for coverage)**: on the
  same group with the trivial feature alone and coefficient
  `1`, the sign hypothesis holds and every represented kernel
  is PSD, but the family is not complete: the sign character
  is a continuous class function with no expansion in the
  trivial feature, even though its own transfer kernel is
  PSD (it is represented once the sign feature is admitted).
  Dropping completeness does not break positivity of what is
  represented; it breaks the route's coverage of class
  weights, which is exactly the work completeness does.

## Fence / frontier

This is an **abstract hypothesis seat**: the expansion is
assumed as data, not derived. Nothing here proves
Peter–Weyl completeness for a compact group, produces a
nonnegative character expansion of the exponential Wilson
weight `exp (β * Re tr ρ (U_p))`, treats matrix coefficients
of higher-dimensional representations (the features are
one-dimensional characters, so they factor through the
abelianization), or integrates against Haar measure: the
positivity proved is finite-point kernel positivity, and the
`L²(G, Haar)` transfer-operator statement, reflection
positivity assembly, continuum Yang–Mills, Osterwalder–
Schrader, and any mass-gap statement remain FRONTIER, not
claimed or implied. Compactness of `G` is part of the seat
(it is where Peter–Weyl and Haar would supply the data);
the transfer argument itself consumes only summability,
unitarity, continuity, and — for positivity — the sign.
-/

namespace ThetLogos

open Finset

section CompactData

variable {G ι : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- Abstract compact-group character expansion data: summable
real coefficients and continuous one-dimensional unitary
characters on a compact topological group. Neither the sign
nor completeness is bundled here; they are separate hypotheses
with separate jobs (see the header and the kills). -/
structure CompactCharData (G ι : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] where
  coeff : ι → ℝ
  feature : ι → G → ℂ
  coeff_summable : Summable coeff
  feature_char : ∀ i, IsUnitaryChar (feature i)
  feature_continuous : ∀ i, Continuous (feature i)

namespace CompactCharData

variable (E : CompactCharData G ι)

/-- The expanded weight `∑' i, coeff i * feature i g`. -/
noncomputable def weight (g : G) : ℂ :=
  ∑' i, (E.coeff i : ℂ) * E.feature i g

/-- The transfer kernel `K x y = weight (x⁻¹ * y)`. -/
noncomputable def transferKernel (x y : G) : ℂ :=
  E.weight (x⁻¹ * y)

/-- Unitarity in norm form: every feature has norm `1`
everywhere. -/
theorem feature_norm (i : ι) (g : G) : ‖E.feature i g‖ = 1 := by
  have h := (E.feature_char i).mul_conj g
  have hnorm : ‖E.feature i g‖ ^ 2 = 1 := by
    have := congrArg Norm.norm h
    simp only [norm_mul, Complex.norm_conj, norm_one] at this
    rw [← this, sq]
  rcases sq_eq_one_iff.mp hnorm with h1 | h1
  · exact h1
  · have := norm_nonneg (E.feature i g)
    linarith

/-- Absolute summability of the expansion terms at every
point: the terms are bounded by `|coeff i|`. -/
theorem summable_term (g : G) :
    Summable fun i => (E.coeff i : ℂ) * E.feature i g := by
  apply Summable.of_norm_bounded E.coeff_summable.abs
  intro i
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    E.feature_norm i g, mul_one]

theorem weight_hasSum (g : G) :
    HasSum (fun i => (E.coeff i : ℂ) * E.feature i g)
      (E.weight g) :=
  (E.summable_term g).hasSum

/-- The weight is continuous: uniform convergence by the
summable bound `|coeff i|` (Weierstrass M-test form). -/
theorem continuous_weight : Continuous E.weight := by
  apply continuous_tsum
  · intro i
    exact continuous_const.mul (E.feature_continuous i)
  · exact E.coeff_summable.abs
  · intro i g
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      E.feature_norm i g, mul_one]

/-- Normalization: the weight at the identity is the cast of
the total coefficient mass. -/
theorem weight_one :
    E.weight 1 = ((∑' i, E.coeff i : ℝ) : ℂ) := by
  unfold weight
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro i
  rw [(E.feature_char i).one, mul_one]

/-- The weight is Hermitian: inversion is conjugation. -/
theorem weight_inv (g : G) :
    E.weight g⁻¹ = (starRingEnd ℂ) (E.weight g) := by
  unfold weight
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro i
  rw [(E.feature_char i).inv g, map_mul, Complex.conj_ofReal]

/-- The weight is a class function: conjugation invariance,
the gauge invariance of a character expansion. -/
theorem weight_conj (a g : G) :
    E.weight (a * g * a⁻¹) = E.weight g := by
  unfold weight
  apply tsum_congr
  intro i
  rw [(E.feature_char i).conj a g]

/-- Sup bound on the weight by the total absolute coefficient
mass. -/
theorem norm_weight_le (g : G) :
    ‖E.weight g‖ ≤ ∑' i, |E.coeff i| := by
  unfold weight
  calc ‖∑' i, (E.coeff i : ℂ) * E.feature i g‖
      ≤ ∑' i, ‖(E.coeff i : ℂ) * E.feature i g‖ :=
        norm_tsum_le_tsum_norm (by
          apply Summable.of_norm_bounded E.coeff_summable.abs
          intro i
          rw [Real.norm_eq_abs,
            abs_of_nonneg (norm_nonneg _), norm_mul,
            Complex.norm_real, Real.norm_eq_abs,
            E.feature_norm i g, mul_one])
    _ = ∑' i, |E.coeff i| := by
        apply tsum_congr
        intro i
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          E.feature_norm i g, mul_one]

/-- Under the sign, the normalization is a nonnegative real. -/
theorem weight_one_nonneg (hc : ∀ i, 0 ≤ E.coeff i) :
    0 ≤ (E.weight 1).re ∧ (E.weight 1).im = 0 := by
  rw [E.weight_one]
  exact ⟨by rw [Complex.ofReal_re]; exact tsum_nonneg hc,
    Complex.ofReal_im _⟩

/-- The crossing identity for a feature: the point where
unitarity turns the weight expansion into a Gram kernel. -/
theorem feature_crossing (i : ι) (x y : G) :
    E.feature i (x⁻¹ * y)
      = (starRingEnd ℂ) (E.feature i x) * E.feature i y := by
  rw [(E.feature_char i).mul x⁻¹ y, (E.feature_char i).inv x]

/-- Summability of the kernel expansion terms. -/
theorem summable_kernel_term (x y : G) :
    Summable fun i => (E.coeff i : ℂ)
      * (starRingEnd ℂ) (E.feature i x) * E.feature i y := by
  apply Summable.of_norm_bounded E.coeff_summable.abs
  intro i
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_conj, E.feature_norm i x, E.feature_norm i y,
    mul_one, mul_one]

/-- **Exact kernel expansion**: the transfer kernel is the
coefficient-weighted Gram sum over features. -/
theorem transferKernel_eq_tsum (x y : G) :
    E.transferKernel x y
      = ∑' i, (E.coeff i : ℂ)
          * (starRingEnd ℂ) (E.feature i x) * E.feature i y := by
  unfold transferKernel weight
  apply tsum_congr
  intro i
  rw [E.feature_crossing i x y]
  ring

theorem transferKernel_hasSum (x y : G) :
    HasSum (fun i => (E.coeff i : ℂ)
        * (starRingEnd ℂ) (E.feature i x) * E.feature i y)
      (E.transferKernel x y) := by
  rw [E.transferKernel_eq_tsum x y]
  exact (E.summable_kernel_term x y).hasSum

/-- The transfer kernel is jointly continuous on `G × G`. -/
theorem continuous_transferKernel :
    Continuous fun p : G × G => E.transferKernel p.1 p.2 := by
  unfold transferKernel
  exact E.continuous_weight.comp
    (continuous_fst.inv.mul continuous_snd)

/-- Constant diagonal: the normalization at every point. -/
theorem transferKernel_diag (x : G) :
    E.transferKernel x x = ((∑' i, E.coeff i : ℝ) : ℂ) := by
  unfold transferKernel
  rw [inv_mul_cancel, E.weight_one]

/-- The transfer kernel is Hermitian, with no sign hypothesis. -/
theorem transferKernel_hermitian (x y : G) :
    (starRingEnd ℂ) (E.transferKernel x y)
      = E.transferKernel y x := by
  unfold transferKernel
  rw [← E.weight_inv (x⁻¹ * y)]
  congr 1
  group

/-! ## Transfer positivity: exact form first, then the sign -/

/-- Summability of the real quadratic-form terms, by the bound
`|coeff i| * (∑ l, ‖a l‖) ^ 2`. -/
theorem summable_quad_term {κ : Type*} [Fintype κ]
    (x : κ → G) (a : κ → ℂ) :
    Summable fun i => E.coeff i
      * ‖∑ l, E.feature i (x l) * a l‖ ^ 2 := by
  apply Summable.of_norm_bounded
    (g := fun i => |E.coeff i| * (∑ l, ‖a l‖) ^ 2)
  · exact E.coeff_summable.abs.mul_right _
  · intro i
    have hS : ‖∑ l, E.feature i (x l) * a l‖ ≤ ∑ l, ‖a l‖ := by
      calc ‖∑ l, E.feature i (x l) * a l‖
          ≤ ∑ l, ‖E.feature i (x l) * a l‖ :=
            norm_sum_le _ _
        _ = ∑ l, ‖a l‖ := by
            apply Finset.sum_congr rfl
            intro l _
            rw [norm_mul, E.feature_norm i (x l), one_mul]
    rw [Real.norm_eq_abs, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hS 2

/-- **Exact finite-point quadratic form.** No sign hypothesis:
the transfer quadratic form at finitely many points is exactly
the coefficient-weighted sum of squared feature pairings, as a
real cast. The sign is needed only for the inequality. -/
theorem quadForm_finite_eq {κ : Type*} [Fintype κ]
    (x : κ → G) (a : κ → ℂ) :
    (∑ k, ∑ l, (starRingEnd ℂ) (a k)
        * E.transferKernel (x k) (x l) * a l)
      = ((∑' i, E.coeff i
          * ‖∑ l, E.feature i (x l) * a l‖ ^ 2 : ℝ) : ℂ) := by
  have hterm : ∀ i : ι,
      (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * ((E.coeff i : ℂ)
            * (starRingEnd ℂ) (E.feature i (x k))
            * E.feature i (x l)) * a l)
        = ((E.coeff i
            * ‖∑ l, E.feature i (x l) * a l‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    have hconj : (starRingEnd ℂ) (∑ l, E.feature i (x l) * a l)
        = ∑ k, (starRingEnd ℂ) (E.feature i (x k))
            * (starRingEnd ℂ) (a k) := by
      simp [map_sum, map_mul]
    have hprod : (starRingEnd ℂ) (∑ l, E.feature i (x l) * a l)
          * (∑ l, E.feature i (x l) * a l)
        = ∑ k, ∑ l, (starRingEnd ℂ) (a k)
            * ((starRingEnd ℂ) (E.feature i (x k))
              * E.feature i (x l)) * a l := by
      rw [hconj, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
    calc (∑ k, ∑ l, (starRingEnd ℂ) (a k)
            * ((E.coeff i : ℂ)
              * (starRingEnd ℂ) (E.feature i (x k))
              * E.feature i (x l)) * a l)
        = (E.coeff i : ℂ)
            * ((starRingEnd ℂ) (∑ l, E.feature i (x l) * a l)
              * (∑ l, E.feature i (x l) * a l)) := by
          rw [hprod, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l _
          ring
      _ = ((E.coeff i
            * ‖∑ l, E.feature i (x l) * a l‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.conj_mul' (∑ l, E.feature i (x l) * a l)]
          push_cast
          ring
  have hsumm : ∀ k : κ, ∀ l : κ,
      Summable fun i => (starRingEnd ℂ) (a k)
        * ((E.coeff i : ℂ)
          * (starRingEnd ℂ) (E.feature i (x k))
          * E.feature i (x l)) * a l := by
    intro k l
    exact ((E.summable_kernel_term (x k) (x l)).mul_left _).mul_right _
  calc (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * E.transferKernel (x k) (x l) * a l)
      = ∑ k, ∑ l, ∑' i, (starRingEnd ℂ) (a k)
          * ((E.coeff i : ℂ)
            * (starRingEnd ℂ) (E.feature i (x k))
            * E.feature i (x l)) * a l := by
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        rw [E.transferKernel_eq_tsum (x k) (x l),
          ← tsum_mul_left, ← tsum_mul_right]
    _ = ∑' i, ∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * ((E.coeff i : ℂ)
            * (starRingEnd ℂ) (E.feature i (x k))
            * E.feature i (x l)) * a l := by
        rw [Summable.tsum_finsetSum
          (s := Finset.univ) (f := fun k i => ∑ l,
            (starRingEnd ℂ) (a k)
              * ((E.coeff i : ℂ)
                * (starRingEnd ℂ) (E.feature i (x k))
                * E.feature i (x l)) * a l)
          (fun k _ => summable_sum fun l _ => hsumm k l)]
        apply Finset.sum_congr rfl
        intro k _
        rw [Summable.tsum_finsetSum
          (fun l _ => hsumm k l)]
    _ = ∑' i, ((E.coeff i
          * ‖∑ l, E.feature i (x l) * a l‖ ^ 2 : ℝ) : ℂ) :=
        tsum_congr hterm
    _ = ((∑' i, E.coeff i
          * ‖∑ l, E.feature i (x l) * a l‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]

/-- **Transfer positivity from the sign.** With nonnegative
coefficients the transfer kernel is positive semidefinite at
every finite point configuration. Completeness is not assumed
and not used: positivity is the sign's work. -/
theorem quadForm_finite_nonneg (hc : ∀ i, 0 ≤ E.coeff i)
    {κ : Type*} [Fintype κ] (x : κ → G) (a : κ → ℂ) :
    0 ≤ (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * E.transferKernel (x k) (x l) * a l).re
      ∧ (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * E.transferKernel (x k) (x l) * a l).im = 0 := by
  rw [E.quadForm_finite_eq x a]
  constructor
  · rw [Complex.ofReal_re]
    exact tsum_nonneg fun i =>
      mul_nonneg (hc i) (pow_nonneg (norm_nonneg _) _)
  · rw [Complex.ofReal_im]

/-- Finite-group specialization: the exact quadratic form in
the `kernelQuadForm` language of the previous seats. -/
theorem kernelQuadForm_eq [Fintype G] (F : G → ℂ) :
    kernelQuadForm E.transferKernel F
      = ((∑' i, E.coeff i
          * ‖∑ y, E.feature i y * F y‖ ^ 2 : ℝ) : ℂ) :=
  E.quadForm_finite_eq id F

/-- Finite-group specialization of transfer positivity. -/
theorem kernelQuadForm_nonneg [Fintype G]
    (hc : ∀ i, 0 ≤ E.coeff i) (F : G → ℂ) :
    0 ≤ (kernelQuadForm E.transferKernel F).re
      ∧ (kernelQuadForm E.transferKernel F).im = 0 :=
  E.quadForm_finite_nonneg hc id F

/-! ## Finite truncations -/

/-- The finite truncation of the transfer kernel to a finset
of labels. -/
noncomputable def partialKernel (s : Finset ι) (x y : G) : ℂ :=
  ∑ i ∈ s, (E.coeff i : ℂ)
    * (starRingEnd ℂ) (E.feature i x) * E.feature i y

/-- Exact quadratic form of a truncation: the finite analogue
of `quadForm_finite_eq`. -/
theorem partialKernel_quadForm_finite_eq (s : Finset ι)
    {κ : Type*} [Fintype κ] (x : κ → G) (a : κ → ℂ) :
    (∑ k, ∑ l, (starRingEnd ℂ) (a k)
        * E.partialKernel s (x k) (x l) * a l)
      = ((∑ i ∈ s, E.coeff i
          * ‖∑ l, E.feature i (x l) * a l‖ ^ 2 : ℝ) : ℂ) := by
  have hterm : ∀ i : ι,
      (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * ((E.coeff i : ℂ)
            * (starRingEnd ℂ) (E.feature i (x k))
            * E.feature i (x l)) * a l)
        = ((E.coeff i
            * ‖∑ l, E.feature i (x l) * a l‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    have hconj : (starRingEnd ℂ) (∑ l, E.feature i (x l) * a l)
        = ∑ k, (starRingEnd ℂ) (E.feature i (x k))
            * (starRingEnd ℂ) (a k) := by
      simp [map_sum, map_mul]
    have hprod : (starRingEnd ℂ) (∑ l, E.feature i (x l) * a l)
          * (∑ l, E.feature i (x l) * a l)
        = ∑ k, ∑ l, (starRingEnd ℂ) (a k)
            * ((starRingEnd ℂ) (E.feature i (x k))
              * E.feature i (x l)) * a l := by
      rw [hconj, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
    calc (∑ k, ∑ l, (starRingEnd ℂ) (a k)
            * ((E.coeff i : ℂ)
              * (starRingEnd ℂ) (E.feature i (x k))
              * E.feature i (x l)) * a l)
        = (E.coeff i : ℂ)
            * ((starRingEnd ℂ) (∑ l, E.feature i (x l) * a l)
              * (∑ l, E.feature i (x l) * a l)) := by
          rw [hprod, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l _
          ring
      _ = ((E.coeff i
            * ‖∑ l, E.feature i (x l) * a l‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.conj_mul' (∑ l, E.feature i (x l) * a l)]
          push_cast
          ring
  calc (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * E.partialKernel s (x k) (x l) * a l)
      = ∑ k, ∑ l, ∑ i ∈ s, (starRingEnd ℂ) (a k)
          * ((E.coeff i : ℂ)
            * (starRingEnd ℂ) (E.feature i (x k))
            * E.feature i (x l)) * a l := by
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        unfold partialKernel
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ k, ∑ i ∈ s, ∑ l, (starRingEnd ℂ) (a k)
          * ((E.coeff i : ℂ)
            * (starRingEnd ℂ) (E.feature i (x k))
            * E.feature i (x l)) * a l :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ i ∈ s, ∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * ((E.coeff i : ℂ)
            * (starRingEnd ℂ) (E.feature i (x k))
            * E.feature i (x l)) * a l :=
        Finset.sum_comm
    _ = ∑ i ∈ s, ((E.coeff i
          * ‖∑ l, E.feature i (x l) * a l‖ ^ 2 : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun i _ => hterm i
    _ = ((∑ i ∈ s, E.coeff i
          * ‖∑ l, E.feature i (x l) * a l‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]

/-- Truncations are PSD under the sign, at every finite stage:
positivity does not wait for the limit. -/
theorem partialKernel_quadForm_finite_nonneg
    (hc : ∀ i, 0 ≤ E.coeff i) (s : Finset ι)
    {κ : Type*} [Fintype κ] (x : κ → G) (a : κ → ℂ) :
    0 ≤ (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * E.partialKernel s (x k) (x l) * a l).re
      ∧ (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * E.partialKernel s (x k) (x l) * a l).im = 0 := by
  rw [E.partialKernel_quadForm_finite_eq s x a]
  constructor
  · rw [Complex.ofReal_re]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (hc i) (pow_nonneg (norm_nonneg _) _)
  · rw [Complex.ofReal_im]

/-! ## Completeness: the coverage hypothesis -/

/-- **Completeness, in the summable exact-representation
sense**: every continuous class function admits a summable
complex-coefficient expansion in the features. This is the
hypothesis that the family reaches every class weight; it is
not used for positivity of a represented kernel (see
`quadForm_finite_nonneg`, which does not assume it), and it
is stronger than Peter–Weyl density — no equivalence is
claimed. -/
def IsSummablyComplete : Prop :=
  ∀ w : G → ℂ, Continuous w
    → (∀ a g : G, w (a * g * a⁻¹) = w g)
    → ∃ c' : ι → ℂ, Summable c'
        ∧ ∀ g : G, w g = ∑' i, c' i * E.feature i g

/-- Coverage plus a nonnegative represented expansion gives
transfer positivity for the represented weight. The proof
uses only the represented expansion and its sign;
completeness is what guarantees a representation exists for
an arbitrary class weight, and the kill below shows that
guarantee fails without it. -/
theorem quadForm_nonneg_of_represented
    (w : G → ℂ) (c' : ι → ℝ) (hc' : Summable c')
    (hcsign : ∀ i, 0 ≤ c' i)
    (hw : ∀ g : G, w g = ∑' i, (c' i : ℂ) * E.feature i g)
    {κ : Type*} [Fintype κ] (x : κ → G) (a : κ → ℂ) :
    0 ≤ (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * w ((x k)⁻¹ * x l) * a l).re
      ∧ (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * w ((x k)⁻¹ * x l) * a l).im = 0 := by
  let E' : CompactCharData G ι :=
    { E with coeff := c', coeff_summable := hc' }
  have hkernel : ∀ u v : G,
      w (u⁻¹ * v) = E'.transferKernel u v := by
    intro u v
    rw [hw (u⁻¹ * v)]
    rfl
  simp only [hkernel]
  exact E'.quadForm_finite_nonneg hcsign x a

end CompactCharData

end CompactData

/-! ## Kills: concrete counterexamples on `Multiplicative (ZMod 2)` -/

section Kills

/-- Summability over a finite index type. -/
theorem summable_of_fintype {α β : Type*} [Fintype α]
    [AddCommMonoid β] [TopologicalSpace β] (f : α → β) :
    Summable f :=
  ⟨∑ i, f i, hasSum_fintype f⟩

/-- The trivial character is a unitary character. -/
theorem isUnitaryChar_one
    {G : Type*} [Group G] :
    IsUnitaryChar (fun _ : G => (1 : ℂ)) :=
  ⟨rfl, fun _ _ => by simp, fun _ => by simp⟩

/-- Data with the trivial feature alone, coefficient `1`:
sign holds, completeness fails. -/
noncomputable def trivialCharData :
    CompactCharData (Multiplicative (ZMod 2)) Unit where
  coeff := fun _ => 1
  feature := fun _ _ => 1
  coeff_summable := summable_of_fintype _
  feature_char := fun _ => isUnitaryChar_one
  feature_continuous := fun _ => continuous_const

/-- Data with the sign feature alone, coefficient `1`. -/
noncomputable def signCharData :
    CompactCharData (Multiplicative (ZMod 2)) Unit where
  coeff := fun _ => 1
  feature := fun _ => wilsonSignChar
  coeff_summable := summable_of_fintype _
  feature_char := fun _ => wilsonSignChar_isUnitaryChar
  feature_continuous := fun _ => continuous_of_discreteTopology

/-- Coefficients `(2, -1)` for the sign kill. -/
def twoCharCoeff : Fin 2 → ℝ := ![2, -1]

/-- Features `{1, sign}` for the sign kill: the complete
family on `Multiplicative (ZMod 2)`. -/
def twoCharFeature :
    Fin 2 → Multiplicative (ZMod 2) → ℂ :=
  ![fun _ => 1, wilsonSignChar]

/-- Data with the complete family `{1, sign}` and
coefficients `(2, -1)`: completeness holds, sign fails. -/
noncomputable def twoCharData :
    CompactCharData (Multiplicative (ZMod 2)) (Fin 2) where
  coeff := twoCharCoeff
  feature := twoCharFeature
  coeff_summable := summable_of_fintype _
  feature_char := by
    intro i
    fin_cases i
    · exact isUnitaryChar_one
    · exact wilsonSignChar_isUnitaryChar
  feature_continuous := fun _ => continuous_of_discreteTopology

theorem twoCharData_weight (g : Multiplicative (ZMod 2)) :
    twoCharData.weight g = 2 - wilsonSignChar g := by
  unfold CompactCharData.weight
  rw [tsum_fintype, Fin.sum_univ_two]
  simp [twoCharData, twoCharCoeff, twoCharFeature]
  ring

/-- The family `{1, sign}` is complete on
`Multiplicative (ZMod 2)`: every function, in particular
every continuous class function, is a finite combination. -/
theorem twoCharData_isSummablyComplete :
    twoCharData.IsSummablyComplete := by
  intro w _ _
  refine ⟨![(w 1 + w (Multiplicative.ofAdd 1)) / 2,
    (w 1 - w (Multiplicative.ofAdd 1)) / 2],
    summable_of_fintype _, ?_⟩
  intro g
  rw [tsum_fintype, Fin.sum_univ_two]
  rcases wilsonSignChar_cases g with rfl | rfl <;>
    simp [twoCharData, twoCharFeature, wilsonSignChar,
      show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide] <;>
    ring

/-- **Kill: the coefficient sign cannot be dropped.**
The family is complete, the expansion is exact and summable,
and the weight `2 - sign` is pointwise strictly positive —
but the coefficient of the sign feature is `-1` and the
transfer quadratic form on `(1, -1)` is exactly `-4`.
Every hypothesis except the sign stands, and transfer
positivity fails. -/
theorem compactChar_kill_sign :
    twoCharData.IsSummablyComplete
      ∧ twoCharData.coeff 1 = -1
      ∧ (∀ g : Multiplicative (ZMod 2),
          0 < (twoCharData.weight g).re
            ∧ (twoCharData.weight g).im = 0)
      ∧ kernelQuadForm twoCharData.transferKernel
          (fun x => if x = 1 then (1 : ℂ) else -1) = -4 := by
  refine ⟨twoCharData_isSummablyComplete, by
    simp [twoCharData, twoCharCoeff], ?_, ?_⟩
  · intro g
    rw [twoCharData_weight]
    rcases wilsonSignChar_cases g with rfl | rfl <;>
      norm_num [wilsonSignChar,
        show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide]
  · unfold kernelQuadForm CompactCharData.transferKernel
    simp only [wilsonSum_zmod2, twoCharData_weight]
    norm_num [wilsonSignChar,
      show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide,
      show (Multiplicative.ofAdd (1 : ZMod 2))⁻¹
        = Multiplicative.ofAdd 1 by decide,
      show Multiplicative.ofAdd (1 : ZMod 2)
        * Multiplicative.ofAdd 1 = 1 by decide]

theorem signCharData_weight :
    signCharData.weight = wilsonSignChar := by
  funext g
  unfold CompactCharData.weight
  simp [signCharData]

/-- **Kill: completeness cannot be dropped for coverage.**
With the trivial feature alone the sign holds, yet the
family is not complete: the sign character is a continuous
class function with no expansion in the trivial feature —
even though its transfer kernel is PSD, as the sign-feature
data show. Positivity of represented kernels survives
without completeness; coverage of class weights does not. -/
theorem compactChar_kill_completeness :
    (∀ i, 0 ≤ trivialCharData.coeff i)
      ∧ Continuous wilsonSignChar
      ∧ (∀ a g : Multiplicative (ZMod 2),
          wilsonSignChar (a * g * a⁻¹) = wilsonSignChar g)
      ∧ ¬ trivialCharData.IsSummablyComplete
      ∧ signCharData.weight = wilsonSignChar
      ∧ ∀ F : Multiplicative (ZMod 2) → ℂ,
          0 ≤ (kernelQuadForm signCharData.transferKernel F).re
            ∧ (kernelQuadForm signCharData.transferKernel F).im
              = 0 := by
  refine ⟨fun _ => by simp [trivialCharData],
    continuous_of_discreteTopology,
    fun a g => wilsonSignChar_isUnitaryChar.conj a g, ?_,
    signCharData_weight, fun F =>
      signCharData.kernelQuadForm_nonneg
        (fun _ => by simp [signCharData]) F⟩
  intro hcomplete
  obtain ⟨c', _, hc'⟩ := hcomplete wilsonSignChar
    continuous_of_discreteTopology
    (fun a g => wilsonSignChar_isUnitaryChar.conj a g)
  have h1 := hc' 1
  have h2 := hc' (Multiplicative.ofAdd 1)
  simp [trivialCharData, wilsonSignChar,
    show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide]
    at h1 h2
  rw [← h1] at h2
  norm_num at h2

end Kills

end ThetLogos
