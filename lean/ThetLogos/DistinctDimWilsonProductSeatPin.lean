import ThetLogos.DistinctRepWilsonProductSeatPin

/-!
# DistinctDimWilsonProductSeatPin — distinct dimensions per
plaquette, direct-sum total trace, Gram transfer PSD, and
the kill of dimension / coupling pooling

**NO CLAIM. Dials 1/4, moved 0. Separate lane file: not imported
into the root, not committed, not pushed, no census change.
Zero sorry target.**

This closes, at the finite seat, the frontier named in
`DistinctRepWilsonProductSeatPin`: "All representations share
one finite index type `α` (one dimension); distinct dimensions
per plaquette … remain FRONTIER".

Here plaquette `p` carries its own finite index type `α p`
(its own dimension `card (α p)`, varying with `p`) and its own
representation `ρ p : UnitaryMatrixRep G (α p)`. There is no
common index type to pool into. The product weight is

`W g = ∏ p, exp (β p * Re (tr (ρ p) g))`.

Its exponent is the real part of the **direct-sum total
trace**

`T g = ∑ p, (β p : ℂ) * tr (ρ p) g`,

the trace of the (formal) direct sum `⊕ p, ρ p`, weighted
plaquette by plaquette. At the identity `T` sees the
**direct-sum dimension** `∑ p, card (α p)` — a sum of
dimensions, never a common dimension times a count, and
never a maximum. The direct-sum trace itself has Gram
crossing with Gram features indexed by the disjoint union
`Σ p, α p × α p`: the direct sum, at the level of features,
is exactly a disjoint union, not a tensor product and not a
pooling.

## What is proved

* Factorisation, exponent form, and `W = expWilsonWeight 1 T`.
* Direct-sum trace: `⊕`-trace at coupling `1`, its value at
  the identity is the direct-sum dimension, and its crossing
  is a Gram kernel over the disjoint-union feature type.
* Tensor Gram products of per-plaquette features, weighted
  total-trace and conjugate total-trace Gram crossing at the
  per-plaquette sign, and Gram crossing of every exponential
  feature of `T`.
* **Transfer positivity (PSD)** of the distinct-dimension
  kernel at every finite point configuration and in
  `kernelQuadForm` form, consuming each plaquette's own
  sign `∀ p, 0 ≤ β p` — no pooled hypothesis.
* Pointwise strict positivity, the identity value
  `exp (∑ p, β p * card (α p))`, two-sided bounds with the
  **weighted dimension** `∑ p, β p * card (α p)` in place of
  any pooled `S * card α`, Hermitian symmetry, `β = 0`
  normalisation, and negation reciprocity.

## Kills, on the face

* **Pooled-sign kill (load-bearing)**: plaquettes of
  dimension `1` (the sign representation, trace `sign`) and
  dimension `2` (`diag (sign, sign)`, trace `2 * sign`), with
  couplings `(1, -1)`: the pooled coupling is `0 ≥ 0`, yet
  the transfer quadratic form on `F = (1, -1)` is exactly
  `2 * exp (-1) - 2 * exp 1 < 0`. Dimensions differ, traces
  move by different amounts (`2` versus `4`), and signs do
  not pool.
* **Dimension-pooling kill**: at couplings `(1, 1)` the
  weight at the identity is `exp 3`, the exponential of the
  direct-sum dimension `1 + 2`. It is neither `exp 2` (both
  plaquettes at the smaller dimension, or the maximum
  dimension alone) nor `exp 4` (both at the larger
  dimension). A distinct-dimension product does not pool
  its dimensions to a common one.

## Fence / frontier

Finite plaquette families, each factor at the same crossing
element; products over distinct (unshared) links with their
own crossing variables, reflection positivity for the
interacting lattice measure assembled from such products,
the continuum limit, Osterwalder–Schrader reconstruction,
and the Yang–Mills mass gap remain FRONTIER, none claimed
or implied.
-/

namespace ThetLogos

open Finset

section DistinctDim

variable {G P : Type} [Group G] [Fintype P] [DecidableEq P]
  {α : P → Type} [∀ p, Fintype (α p)] [∀ p, DecidableEq (α p)]

/-! ## The distinct-dimension product weight -/

/-- The distinct-dimension product weight: plaquette `p`
evaluated in its own representation on its own index type
`α p`, all at the same link variable `g`. -/
noncomputable def distinctDimWeight (β : P → ℝ)
    (ρ : ∀ p, UnitaryMatrixRep G (α p)) (g : G) : ℂ :=
  ∏ p, hdWilsonWeight (β p) (ρ p) g

/-- Its transfer kernel `K x y = W (x⁻¹ * y)`. -/
noncomputable def distinctDimKernel (β : P → ℝ)
    (ρ : ∀ p, UnitaryMatrixRep G (α p)) (x y : G) : ℂ :=
  distinctDimWeight β ρ (x⁻¹ * y)

/-- The direct-sum total trace: the coupling-weighted sum of
the per-plaquette traces, each trace taken in its own
dimension. -/
def distinctDimTotalTrace (β : P → ℝ)
    (ρ : ∀ p, UnitaryMatrixRep G (α p)) (g : G) : ℂ :=
  ∑ p, (β p : ℂ) * (ρ p).trace g

/-- The unweighted direct-sum trace `∑ p, tr (ρ p) g`: the
trace of the direct sum `⊕ p, ρ p`. -/
def directSumTrace (ρ : ∀ p, UnitaryMatrixRep G (α p))
    (g : G) : ℂ :=
  ∑ p, (ρ p).trace g

/-- The direct-sum dimension `∑ p, card (α p)`. -/
def directSumDim (α : P → Type) [∀ p, Fintype (α p)] : ℝ :=
  ∑ p, (Fintype.card (α p) : ℝ)

/-- The weighted dimension `∑ p, β p * card (α p)`: the
exponent scale at the identity, and the two-sided bound
scale. It replaces any pooled `S * card α`. -/
def weightedDim (β : P → ℝ) (α : P → Type)
    [∀ p, Fintype (α p)] : ℝ :=
  ∑ p, β p * (Fintype.card (α p) : ℝ)

/-- The kernel is the product of the per-plaquette transfer
kernels at the same crossing element. -/
theorem distinctDimKernel_eq_prod (β : P → ℝ)
    (ρ : ∀ p, UnitaryMatrixRep G (α p)) (x y : G) :
    distinctDimKernel β ρ x y
      = ∏ p, hdWilsonKernel (β p) (ρ p) x y :=
  Finset.prod_congr rfl fun _p _ => rfl

/-- **Exponent form**: the product weight is the real
exponential of the summed per-plaquette exponents, each in
its own dimension. -/
theorem distinctDimWeight_eq_exp_sum (β : P → ℝ)
    (ρ : ∀ p, UnitaryMatrixRep G (α p)) (g : G) :
    distinctDimWeight β ρ g
      = ((Real.exp (∑ p, β p * ((ρ p).trace g).re) : ℝ) : ℂ) := by
  unfold distinctDimWeight hdWilsonWeight expWilsonWeight
  rw [← Complex.ofReal_prod, ← Real.exp_sum]

/-- The real part of the direct-sum total trace is the
summed exponent. -/
theorem distinctDimTotalTrace_re (β : P → ℝ)
    (ρ : ∀ p, UnitaryMatrixRep G (α p)) (g : G) :
    (distinctDimTotalTrace β ρ g).re
      = ∑ p, β p * ((ρ p).trace g).re := by
  unfold distinctDimTotalTrace
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Complex.mul_re]
  simp

/-- **The product weight is the exponential Wilson weight of
the direct-sum total trace at coupling `1`.** -/
theorem distinctDimWeight_eq_expWilsonWeight_totalTrace
    (β : P → ℝ) (ρ : ∀ p, UnitaryMatrixRep G (α p)) (g : G) :
    distinctDimWeight β ρ g
      = expWilsonWeight 1 (distinctDimTotalTrace β ρ) g := by
  rw [distinctDimWeight_eq_exp_sum]
  unfold expWilsonWeight
  rw [distinctDimTotalTrace_re]
  congr 2
  ring

/-- The direct-sum trace is the total trace at the constant
coupling family `1`. -/
theorem directSumTrace_eq_totalTrace_one
    (ρ : ∀ p, UnitaryMatrixRep G (α p)) (g : G) :
    directSumTrace ρ g
      = distinctDimTotalTrace (fun _ : P => (1 : ℝ)) ρ g := by
  unfold directSumTrace distinctDimTotalTrace
  apply Finset.sum_congr rfl
  intro p _
  simp

/-- The direct-sum trace at the identity is the direct-sum
dimension: each plaquette contributes its own dimension. -/
theorem directSumTrace_one (ρ : ∀ p, UnitaryMatrixRep G (α p)) :
    directSumTrace ρ 1 = (directSumDim α : ℂ) := by
  unfold directSumTrace directSumDim
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [unitaryRep_trace_one]
  simp

/-- The weighted total trace at the identity is the weighted
dimension. -/
theorem distinctDimTotalTrace_one (β : P → ℝ)
    (ρ : ∀ p, UnitaryMatrixRep G (α p)) :
    distinctDimTotalTrace β ρ 1 = (weightedDim β α : ℂ) := by
  unfold distinctDimTotalTrace weightedDim
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [unitaryRep_trace_one]
  push_cast
  ring

/-- Pointwise strict positivity for every coupling family. -/
theorem distinctDimWeight_pos (β : P → ℝ)
    (ρ : ∀ p, UnitaryMatrixRep G (α p)) (g : G) :
    0 < (distinctDimWeight β ρ g).re
      ∧ (distinctDimWeight β ρ g).im = 0 := by
  rw [distinctDimWeight_eq_exp_sum]
  exact ⟨by rw [Complex.ofReal_re]; exact Real.exp_pos _,
    Complex.ofReal_im _⟩

/-- The product weight at the identity:
`exp (∑ p, β p * card (α p))` — the weighted dimension,
with a different dimension under each coupling. -/
theorem distinctDimWeight_one (β : P → ℝ)
    (ρ : ∀ p, UnitaryMatrixRep G (α p)) :
    distinctDimWeight β ρ 1
      = ((Real.exp (weightedDim β α) : ℝ) : ℂ) := by
  rw [distinctDimWeight_eq_exp_sum]
  congr 2
  unfold weightedDim
  apply Finset.sum_congr rfl
  intro p _
  rw [unitaryRep_trace_one]
  simp

/-- At the zero coupling family the product weight is `1`. -/
theorem distinctDimWeight_zero
    (ρ : ∀ p, UnitaryMatrixRep G (α p)) (g : G) :
    distinctDimWeight (fun _ : P => (0 : ℝ)) ρ g = 1 := by
  rw [distinctDimWeight_eq_exp_sum]
  simp

/-- Negating every coupling reciprocates the product weight. -/
theorem distinctDimWeight_neg (β : P → ℝ)
    (ρ : ∀ p, UnitaryMatrixRep G (α p)) (g : G) :
    distinctDimWeight (fun p => -β p) ρ g
      = (distinctDimWeight β ρ g)⁻¹ := by
  rw [distinctDimWeight_eq_exp_sum, distinctDimWeight_eq_exp_sum]
  have hsum : (∑ p, -β p * ((ρ p).trace g).re)
      = -(∑ p, β p * ((ρ p).trace g).re) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsum, Real.exp_neg]
  push_cast
  rfl

/-- Inversion invariance of the product weight. -/
theorem distinctDimWeight_inv (β : P → ℝ)
    (ρ : ∀ p, UnitaryMatrixRep G (α p)) (g : G) :
    distinctDimWeight β ρ g⁻¹ = distinctDimWeight β ρ g := by
  rw [distinctDimWeight_eq_exp_sum, distinctDimWeight_eq_exp_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro p _
  rw [unitaryRep_trace_re_inv]

/-- Two-sided bound at the per-plaquette sign, with the
weighted dimension as scale: if every `β p ≥ 0`, then
`exp (-weightedDim β) ≤ W g ≤ exp (weightedDim β)` (real
part), from `|tr (ρ p) g| ≤ card (α p)` plaquette by
plaquette, each with its own dimension. -/
theorem distinctDimWeight_re_mem {β : P → ℝ}
    (hβ : ∀ p, 0 ≤ β p) (ρ : ∀ p, UnitaryMatrixRep G (α p))
    (g : G) :
    Real.exp (-(weightedDim β α))
        ≤ (distinctDimWeight β ρ g).re
      ∧ (distinctDimWeight β ρ g).re
        ≤ Real.exp (weightedDim β α) := by
  have habs : |(∑ p, β p * ((ρ p).trace g).re)|
      ≤ weightedDim β α := by
    calc |(∑ p, β p * ((ρ p).trace g).re)|
        ≤ ∑ p, |β p * ((ρ p).trace g).re| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p, β p * (Fintype.card (α p) : ℝ) := by
          apply Finset.sum_le_sum
          intro p _
          rw [abs_mul, abs_of_nonneg (hβ p)]
          apply mul_le_mul_of_nonneg_left _ (hβ p)
          exact le_trans (Complex.abs_re_le_norm _)
            ((ρ p).trace_norm_le g)
      _ = weightedDim β α := rfl
  rw [distinctDimWeight_eq_exp_sum, Complex.ofReal_re]
  exact ⟨Real.exp_le_exp.mpr (by
      have h := (abs_le.mp habs).1
      linarith),
    Real.exp_le_exp.mpr (le_trans (le_abs_self _) habs)⟩

/-- Constant diagonal of the distinct-dimension kernel:
`K x x = exp (weightedDim β)`. -/
theorem distinctDimKernel_diag (β : P → ℝ)
    (ρ : ∀ p, UnitaryMatrixRep G (α p)) (x : G) :
    distinctDimKernel β ρ x x
      = ((Real.exp (weightedDim β α) : ℝ) : ℂ) := by
  unfold distinctDimKernel
  rw [inv_mul_cancel]
  exact distinctDimWeight_one β ρ

/-- The distinct-dimension kernel is Hermitian. -/
theorem distinctDimKernel_hermitian (β : P → ℝ)
    (ρ : ∀ p, UnitaryMatrixRep G (α p)) (x y : G) :
    (starRingEnd ℂ) (distinctDimKernel β ρ x y)
      = distinctDimKernel β ρ y x := by
  have harg : y⁻¹ * x = (x⁻¹ * y)⁻¹ := by group
  have h := distinctDimWeight_pos β ρ (x⁻¹ * y)
  obtain ⟨z, hz⟩ : ∃ z : ℝ,
      distinctDimWeight β ρ (x⁻¹ * y) = (z : ℂ) := by
    refine ⟨(distinctDimWeight β ρ (x⁻¹ * y)).re, ?_⟩
    rw [← Complex.re_add_im (distinctDimWeight β ρ (x⁻¹ * y)),
      h.2]
    simp
  unfold distinctDimKernel
  rw [harg, distinctDimWeight_inv, hz, Complex.conj_ofReal]

end DistinctDim

/-! ## Direct-sum Gram crossing and transfer positivity -/

section DistinctDimGram

variable {G P : Type} [Group G] [Fintype P] [DecidableEq P]
  {α : P → Type} [∀ p, Fintype (α p)] [∀ p, DecidableEq (α p)]

/-- **Direct-sum Gram crossing**: the crossing of the
direct-sum trace is the Gram kernel whose features are
indexed by the disjoint union `Σ p, α p × α p` — the direct
sum seen at feature level. Each block contributes its own
matrix entries, in its own dimension; no block is embedded
into another block's index type. -/
theorem directSumTrace_crossing_gram
    (ρ : ∀ p, UnitaryMatrixRep G (α p)) (x y : G) :
    directSumTrace ρ (x⁻¹ * y)
      = hdGramKernel (fun (s : Σ p, α p × α p) (z : G) =>
          (ρ s.1).mat z s.2.1 s.2.2) x y := by
  have hterm : ∀ p, (ρ p).trace (x⁻¹ * y)
      = ∑ s : α p × α p, (starRingEnd ℂ) ((ρ p).mat x s.1 s.2)
          * (ρ p).mat y s.1 s.2 :=
    fun p => (ρ p).trace_crossing_gram x y
  unfold directSumTrace hdGramKernel
  rw [Finset.sum_congr rfl (fun p _ => hterm p)]
  exact (Fintype.sum_sigma (fun (s : Σ p, α p × α p) =>
    (starRingEnd ℂ) ((ρ s.1).mat x s.2.1 s.2.2)
      * (ρ s.1).mat y s.2.1 s.2.2)).symm

/-- Hence the direct-sum trace has Gram crossing, with the
disjoint-union feature type as its Gram index. -/
theorem directSumTrace_hasGramCrossing
    (ρ : ∀ p, UnitaryMatrixRep G (α p)) :
    HasGramCrossing (directSumTrace ρ) :=
  ⟨Σ p, α p × α p, inferInstance,
    fun (s : Σ p, α p × α p) (z : G) =>
      (ρ s.1).mat z s.2.1 s.2.2,
    fun x y => directSumTrace_crossing_gram ρ x y⟩

/-- The product feature of a family of exponent labels:
the tensor product over plaquettes of the per-plaquette
exponential trace features, dimensions varying. -/
def distinctDimFeature (ρ : ∀ p, UnitaryMatrixRep G (α p))
    (q : P → ℕ × ℕ) : G → ℂ :=
  fun g => ∏ p, hdFeature (ρ p) (q p) g

/-- **Tensor Gram product**: every product feature has Gram
crossing, by the finite-product Gram closure applied to the
per-plaquette features. -/
theorem distinctDimFeature_hasGramCrossing
    (ρ : ∀ p, UnitaryMatrixRep G (α p)) (q : P → ℕ × ℕ) :
    HasGramCrossing (distinctDimFeature ρ q) :=
  gramCrossing_prod (fun p => hdFeature_hasGramCrossing (ρ p) (q p))

/-- **Gram crossing of the weighted direct-sum total
trace**, at the per-plaquette sign: a finite sum of
per-plaquette traces, each with Gram crossing in its own
dimension, scaled by its own nonnegative coupling. -/
theorem distinctDimTotalTrace_hasGramCrossing {β : P → ℝ}
    (hβ : ∀ p, 0 ≤ β p) (ρ : ∀ p, UnitaryMatrixRep G (α p)) :
    HasGramCrossing (distinctDimTotalTrace β ρ) :=
  gramCrossing_finset_sum Finset.univ (fun p _ =>
    gramCrossing_smul_nonneg (hβ p)
      ⟨α p × α p, inferInstance,
        fun (s : α p × α p) (z : G) => (ρ p).mat z s.1 s.2,
        fun x y => (ρ p).trace_crossing_gram x y⟩)

/-- **Gram crossing of the conjugate weighted total trace**,
at the per-plaquette sign. -/
theorem conjDistinctDimTotalTrace_hasGramCrossing
    {β : P → ℝ} (hβ : ∀ p, 0 ≤ β p)
    (ρ : ∀ p, UnitaryMatrixRep G (α p)) :
    HasGramCrossing
      (fun g => (starRingEnd ℂ) (distinctDimTotalTrace β ρ g)) := by
  have hfun : (fun g => (starRingEnd ℂ)
        (distinctDimTotalTrace β ρ g))
      = (fun g => ∑ p, (β p : ℂ)
          * (starRingEnd ℂ) ((ρ p).trace g)) := by
    funext g
    unfold distinctDimTotalTrace
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [map_mul, Complex.conj_ofReal]
  rw [hfun]
  exact gramCrossing_finset_sum Finset.univ (fun p _ =>
    gramCrossing_smul_nonneg (hβ p)
      ⟨α p × α p, inferInstance,
        fun (s : α p × α p) (z : G) =>
          (starRingEnd ℂ) ((ρ p).mat z s.1 s.2),
        fun x y => (ρ p).conj_trace_crossing_gram x y⟩)

/-- **Every exponential feature of the direct-sum total
trace has Gram crossing**, at the per-plaquette sign. -/
theorem distinctDimTotalTraceFeature_hasGramCrossing
    {β : P → ℝ} (hβ : ∀ p, 0 ≤ β p)
    (ρ : ∀ p, UnitaryMatrixRep G (α p)) (p : ℕ × ℕ) :
    HasGramCrossing
      (expWilsonFeature (distinctDimTotalTrace β ρ) p) :=
  gramCrossing_mul
    (gramCrossing_pow
      (distinctDimTotalTrace_hasGramCrossing hβ ρ) p.1)
    (gramCrossing_pow
      (conjDistinctDimTotalTrace_hasGramCrossing hβ ρ) p.2)

/-- **Transfer positivity (PSD) of the distinct-dimension
product kernel**, at every finite point configuration,
whenever **every** plaquette coupling is nonnegative. No
pooled hypothesis suffices — see the pooled-sign kill. The
proof is the abstract Gram transfer theorem applied to the
exponential series of the direct-sum total trace at
coupling `1`. -/
theorem distinctDimKernel_quadForm_nonneg {β : P → ℝ}
    (hβ : ∀ p, 0 ≤ β p) (ρ : ∀ p, UnitaryMatrixRep G (α p))
    {κ : Type*} [Fintype κ] (x : κ → G) (a : κ → ℂ) :
    0 ≤ (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * distinctDimKernel β ρ (x k) (x l) * a l).re
      ∧ (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * distinctDimKernel β ρ (x k) (x l) * a l).im = 0 :=
  quadForm_nonneg_of_gram_expansion
    (fun x y => distinctDimKernel β ρ x y)
    (expWilsonCoeff 1) (expWilsonFeature (distinctDimTotalTrace β ρ))
    (expWilsonCoeff_nonneg (by norm_num))
    (fun p => distinctDimTotalTraceFeature_hasGramCrossing hβ ρ p)
    (fun x y => by
      have h : distinctDimKernel β ρ x y
          = expWilsonWeight 1 (distinctDimTotalTrace β ρ)
              (x⁻¹ * y) :=
        distinctDimWeight_eq_expWilsonWeight_totalTrace β ρ _
      rw [h]
      exact expWilsonWeight_hasSum 1 _ _)
    x a

/-- Finite-group specialization in `kernelQuadForm` form. -/
theorem distinctDimKernel_kernelQuadForm_nonneg [Fintype G]
    {β : P → ℝ} (hβ : ∀ p, 0 ≤ β p)
    (ρ : ∀ p, UnitaryMatrixRep G (α p)) (F : G → ℂ) :
    0 ≤ (kernelQuadForm (distinctDimKernel β ρ) F).re
      ∧ (kernelQuadForm (distinctDimKernel β ρ) F).im = 0 := by
  have h := distinctDimKernel_quadForm_nonneg hβ ρ id F
  simpa only [kernelQuadForm, id] using h

end DistinctDimGram

/-! ## Kills: concrete counterexamples, dimensions `1` and `2` -/

section Kills

/-- The one-dimensional sign representation of
`Multiplicative (ZMod 2)` on `Fin 1`: trace `sign`, moving
by `2` between the two points. -/
def signRep1 :
    UnitaryMatrixRep (Multiplicative (ZMod 2)) (Fin 1) where
  mat := fun g _ _ => wilsonSignChar g
  one_ax := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [wilsonSignChar]
  mul_ax := by
    intro a b i j
    fin_cases i <;> fin_cases j <;>
      simp [wilsonSignChar_isUnitaryChar.mul a b]
  inv_ax := by
    intro g i j
    fin_cases i <;> fin_cases j <;>
      simp [wilsonSignChar_isUnitaryChar.inv g, conj_wilsonSignChar]

theorem signRep1_trace (g : Multiplicative (ZMod 2)) :
    signRep1.trace g = wilsonSignChar g := by
  unfold UnitaryMatrixRep.trace signRep1
  simp

theorem signRep1_trace_re_one :
    (signRep1.trace 1).re = 1 := by
  rw [signRep1_trace]
  have hsgn : wilsonSignChar (1 : Multiplicative (ZMod 2)) = 1 := by
    simp [wilsonSignChar]
  rw [hsgn]
  simp

theorem signRep1_trace_re_nontrivial :
    (signRep1.trace (Multiplicative.ofAdd 1)).re = -1 := by
  rw [signRep1_trace]
  norm_num [wilsonSignChar,
    show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide]

/-- The kill dimension family: dimension `1` on `false`,
dimension `2` on `true`. Distinct dimensions, by
construction. -/
def killDim : Bool → Type
  | false => Fin 1
  | true => Fin 2

instance : ∀ b : Bool, Fintype (killDim b)
  | false => inferInstanceAs (Fintype (Fin 1))
  | true => inferInstanceAs (Fintype (Fin 2))

instance : ∀ b : Bool, DecidableEq (killDim b)
  | false => inferInstanceAs (DecidableEq (Fin 1))
  | true => inferInstanceAs (DecidableEq (Fin 2))

/-- The kill representation family: the sign representation
in dimension `1`, `diag (sign, sign)` in dimension `2`. -/
def killRep : ∀ b : Bool,
    UnitaryMatrixRep (Multiplicative (ZMod 2)) (killDim b)
  | false => signRep1
  | true => twistRep

theorem killDim_card : directSumDim killDim = 3 := by
  have h2 : Fintype.card (killDim true) = 2 := rfl
  have h1 : Fintype.card (killDim false) = 1 := rfl
  unfold directSumDim
  rw [Fintype.sum_bool, h2, h1]
  norm_num

theorem distinctDimWeight_kill (β : Bool → ℝ)
    (g : Multiplicative (ZMod 2)) :
    distinctDimWeight β killRep g
      = ((Real.exp (β true * (twistRep.trace g).re
          + β false * (signRep1.trace g).re) : ℝ) : ℂ) := by
  rw [distinctDimWeight_eq_exp_sum, Fintype.sum_bool]
  rfl

/-- Weight of the pooled-sign family `(1, -1)` at the
identity: exponent `1 * 1 + (-1) * 2 = -1`. -/
theorem distinctDimWeight_pooledSign_one :
    distinctDimWeight (fun b : Bool => if b then (-1 : ℝ) else 1)
        killRep 1 = ((Real.exp (-1) : ℝ) : ℂ) := by
  rw [distinctDimWeight_kill, signRep1_trace_re_one,
    twistRep_trace_re_one]
  norm_num

/-- Weight of the pooled-sign family `(1, -1)` at the
nontrivial element: exponent `1 * (-1) + (-1) * (-2) = 1`. -/
theorem distinctDimWeight_pooledSign_nontrivial :
    distinctDimWeight (fun b : Bool => if b then (-1 : ℝ) else 1)
        killRep (Multiplicative.ofAdd 1)
      = ((Real.exp 1 : ℝ) : ℂ) := by
  rw [distinctDimWeight_kill, signRep1_trace_re_nontrivial,
    twistRep_trace_re_nontrivial]
  norm_num

/-- **Kill (pooled sign, load-bearing): pooling is false
across distinct dimensions.** The family `(1, -1)` over
plaquettes of dimensions `1` and `2` has pooled coupling
`0 ≥ 0` and a negative second plaquette; its transfer
quadratic form on `F = (1, -1)` is exactly
`2 * exp (-1) - 2 * exp 1 < 0`. The traces move by `2`
versus `4`, so signs do not pool; transfer positivity
consumes the per-plaquette sign
(`distinctDimKernel_quadForm_nonneg`), which this family
violates. -/
theorem distinctDim_kill_pooled_sign :
    (∑ b : Bool, (if b then (-1 : ℝ) else 1)) = 0
      ∧ (if true then (-1 : ℝ) else 1) < 0
      ∧ kernelQuadForm
          (distinctDimKernel (fun b : Bool =>
            if b then (-1 : ℝ) else 1) killRep)
          (fun x => if x = 1 then (1 : ℂ) else -1)
        = ((2 * Real.exp (-1) - 2 * Real.exp 1 : ℝ) : ℂ)
      ∧ (kernelQuadForm
          (distinctDimKernel (fun b : Bool =>
            if b then (-1 : ℝ) else 1) killRep)
          (fun x => if x = 1 then (1 : ℂ) else -1)).re < 0 := by
  have hquad : kernelQuadForm
        (distinctDimKernel (fun b : Bool =>
          if b then (-1 : ℝ) else 1) killRep)
        (fun x => if x = 1 then (1 : ℂ) else -1)
      = ((2 * Real.exp (-1) - 2 * Real.exp 1 : ℝ) : ℂ) := by
    unfold kernelQuadForm
    simp only [wilsonSum_zmod2]
    norm_num [distinctDimKernel, distinctDimWeight_pooledSign_one,
      distinctDimWeight_pooledSign_nontrivial,
      show (Multiplicative.ofAdd (1 : ZMod 2))⁻¹
        = Multiplicative.ofAdd 1 by decide,
      show Multiplicative.ofAdd (1 : ZMod 2)
        * Multiplicative.ofAdd 1 = 1 by decide]
    ring_nf
  refine ⟨by rw [Fintype.sum_bool]; norm_num, by norm_num,
    hquad, ?_⟩
  rw [hquad, Complex.ofReal_re]
  have hgt : Real.exp (-1) < Real.exp 1 :=
    Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-- **Kill (dimension pooling): the dimension of a
distinct-dimension product is the direct-sum dimension.**
At couplings `(1, 1)` over dimensions `1` and `2`, the
weight at the identity is `exp 3 = exp (1 + 2)`: neither
`exp 2` (a common dimension `1`, or the maximum dimension
alone) nor `exp 4` (a common dimension `2`). Dimensions
sum over the direct sum; they do not pool to a common
dimension. -/
theorem distinctDim_kill_dimension_pooling :
    distinctDimWeight (fun _ : Bool => (1 : ℝ)) killRep 1
        = ((Real.exp 3 : ℝ) : ℂ)
      ∧ distinctDimWeight (fun _ : Bool => (1 : ℝ)) killRep 1
        ≠ ((Real.exp 2 : ℝ) : ℂ)
      ∧ distinctDimWeight (fun _ : Bool => (1 : ℝ)) killRep 1
        ≠ ((Real.exp 4 : ℝ) : ℂ) := by
  have h3 : distinctDimWeight (fun _ : Bool => (1 : ℝ))
        killRep 1 = ((Real.exp 3 : ℝ) : ℂ) := by
    rw [distinctDimWeight_one]
    have hw : weightedDim (fun _ : Bool => (1 : ℝ)) killDim
        = 3 := by
      have h2 : Fintype.card (killDim true) = 2 := rfl
      have h1 : Fintype.card (killDim false) = 1 := rfl
      unfold weightedDim
      rw [Fintype.sum_bool, h2, h1]
      norm_num
    rw [hw]
  refine ⟨h3, ?_, ?_⟩
  · rw [h3]
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re] at hre
    have hlt : Real.exp 2 < Real.exp 3 :=
      Real.exp_lt_exp.mpr (by norm_num)
    rw [hre] at hlt
    exact lt_irrefl _ hlt
  · rw [h3]
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re] at hre
    have hlt : Real.exp 3 < Real.exp 4 :=
      Real.exp_lt_exp.mpr (by norm_num)
    rw [hre] at hlt
    exact lt_irrefl _ hlt

end Kills

end ThetLogos
