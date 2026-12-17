import ThetLogos.SharedLinkWilsonProductSeatPin

/-!
# DistinctRepWilsonProductSeatPin — distinct representations
per plaquette, tensor Gram products, transfer PSD, and the
kill of shared-link pooling misuse

**NO CLAIM. Dials 1/4, moved 0. Separate lane file: not imported
into the root, not committed, not pushed, no census change.
Zero sorry target.**

This closes, at the finite seat, the frontier named in
`SharedLinkWilsonProductSeatPin`: "Distinct representations
per plaquette … remain FRONTIER". The shared-link seat assumed
**one** representation `ρ` for every plaquette, and its whole
content was that couplings then pool: the product is one
exponential Wilson weight at the pooled coupling `∑ p, β p`,
and transfer positivity consumes only the pooled sign.

Here each plaquette `p` carries its **own** representation
`ρ p` (all on the same finite index type `α`, so dimensions
agree; the representations themselves are arbitrary and
distinct). The product weight is

`W g = ∏ p, exp (β p * Re (tr (ρ p) g))
     = exp (∑ p, β p * Re (tr (ρ p) g))`.

There is no single trace and no pooled coupling: the exponent
is the real part of the **total trace**
`T g = ∑ p, (β p : ℂ) * tr (ρ p) g`, and `W` is the
exponential Wilson weight of `T` at coupling `1`.

## What is proved

* **Factorisation and exponent form**: the weight is the
  product of the per-plaquette weights, its kernel is the
  product of the per-plaquette kernels, and the weight is
  `exp` of the summed exponent — *not* of a pooled coupling
  times one trace.
* **Tensor Gram products**: finite products of Gram-crossing
  features have Gram crossing (tensor-product features), so
  every product feature
  `Φ q g = ∏ p, (tr (ρ p) g) ^ (q p).1 * (conj (tr (ρ p) g)) ^ (q p).2`
  has Gram crossing.
* **Weighted total-trace Gram crossing**: for
  `∀ p, 0 ≤ β p`, both `T` and `conj T` have Gram crossing,
  with features `√(β p) * (ρ p) · ·` resp. their conjugates —
  the tensor Gram seat of the weighted sum. Hence every
  exponential feature of `T` has Gram crossing.
* **Transfer positivity at the per-plaquette sign**: for
  `∀ p, 0 ≤ β p` (every plaquette, individually), the
  distinct-rep transfer kernel is PSD at every finite point
  configuration and in `kernelQuadForm` form on a finite
  group, by the abstract Gram transfer theorem applied to
  the exponential series of `T` at coupling `1`, whose
  coefficients are nonnegative.
* Pointwise strict positivity for every coupling family,
  the diagonal / identity values, two-sided exponential
  bounds at the per-plaquette sign, Hermitian symmetry,
  `β = 0` normalisation, and negation reciprocity.

## Kills, on the face

* **Pooled-sign kill (load-bearing, the pooling misuse)**:
  on `Fin 2` plaquettes with reps `diag (1, sign)` and
  `diag (sign, sign)`, the family `β = (1, -1)` has pooled
  coupling `∑ β = 0 ≥ 0` — the shared-link criterion, misused
  here, would pronounce the kernel PSD — yet the transfer
  quadratic form on `F = (1, -1)` is exactly
  `2 - 2 * exp 2 < 0`. For distinct representations signs do
  **not** pool: transfer positivity consumes each
  plaquette's own sign, because each plaquette's trace moves
  by a different amount (`2` versus `4` between the two
  points of `Multiplicative (ZMod 2)`).
* **Distinct ≠ shared kill**: for `β = (1, 1)` the distinct
  weight at the nontrivial element is `exp (-2)`, while the
  shared-link pooled weight of `diag (1, sign)` at pooled
  coupling `2` is `1`. A distinct-rep product is not a
  shared-link product of any one of its factors at the
  pooled coupling.

## Fence / frontier

All representations share one finite index type `α` (one
dimension); distinct dimensions per plaquette, products over
distinct (unshared) links with their own crossing variables,
reflection positivity for the interacting lattice measure
assembled from such products, the continuum limit,
Osterwalder–Schrader reconstruction, and the Yang–Mills mass
gap remain FRONTIER, none claimed or implied.
-/

namespace ThetLogos

open Finset

section DistinctRep

variable {G α P : Type} [Group G] [Fintype α] [DecidableEq α]
  [Fintype P]

/-! ## Gram crossing is closed under finite products -/

omit [Fintype P] in
/-- **Finite products of Gram-crossing features have Gram
crossing**, over any finset, by induction through the product
step `gramCrossing_mul`. The Gram features are the iterated
tensor-product features. -/
theorem gramCrossing_finset_prod [DecidableEq P] {Φ : P → G → ℂ}
    (s : Finset P)
    (h : ∀ i ∈ s, HasGramCrossing (Φ i)) :
    HasGramCrossing (fun g => ∏ i ∈ s, Φ i g) := by
  revert h
  induction s using Finset.induction with
  | empty =>
      intro _
      simpa using gramCrossing_one (G := G)
  | insert a s ha ih =>
      intro h
      have ha' : HasGramCrossing (Φ a) :=
        h a (Finset.mem_insert_self a s)
      have ih' : HasGramCrossing (fun g => ∏ i ∈ s, Φ i g) :=
        ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      have hfun : (fun g => ∏ i ∈ insert a s, Φ i g)
          = (fun g => Φ a g * ∏ i ∈ s, Φ i g) :=
        funext fun g => Finset.prod_insert ha
      rw [hfun]
      exact gramCrossing_mul ha' ih'

/-- Finite products over the whole finite index type. -/
theorem gramCrossing_prod [DecidableEq P] {Φ : P → G → ℂ}
    (h : ∀ i, HasGramCrossing (Φ i)) :
    HasGramCrossing (fun g => ∏ i, Φ i g) :=
  gramCrossing_finset_prod Finset.univ
    (fun i _ => h i)

/-! ## The distinct-rep product weight -/

/-- The distinct-rep product weight: a finite product of
exponential Wilson weights, plaquette `p` evaluated in its
own representation `ρ p`, all at the same link variable `g`. -/
noncomputable def distinctRepWeight (β : P → ℝ)
    (ρ : P → UnitaryMatrixRep G α) (g : G) : ℂ :=
  ∏ p, hdWilsonWeight (β p) (ρ p) g

/-- Its transfer kernel `K x y = W (x⁻¹ * y)`. -/
noncomputable def distinctRepKernel (β : P → ℝ)
    (ρ : P → UnitaryMatrixRep G α) (x y : G) : ℂ :=
  distinctRepWeight β ρ (x⁻¹ * y)

/-- The total trace: the coupling-weighted sum of the
per-plaquette traces. Its real part is the exponent of the
product weight. It is a sum of traces of *different*
representations — not the trace of one representation, and
not a pooled coupling times one trace. -/
def totalTrace (β : P → ℝ) (ρ : P → UnitaryMatrixRep G α)
    (g : G) : ℂ :=
  ∑ p, (β p : ℂ) * (ρ p).trace g

/-- The kernel is the product of the per-plaquette transfer
kernels at the same crossing element. -/
theorem distinctRepKernel_eq_prod (β : P → ℝ)
    (ρ : P → UnitaryMatrixRep G α) (x y : G) :
    distinctRepKernel β ρ x y
      = ∏ p, hdWilsonKernel (β p) (ρ p) x y :=
  Finset.prod_congr rfl fun _p _ => rfl

/-- **Exponent form**: the product weight is the real
exponential of the summed per-plaquette exponents. -/
theorem distinctRepWeight_eq_exp_sum (β : P → ℝ)
    (ρ : P → UnitaryMatrixRep G α) (g : G) :
    distinctRepWeight β ρ g
      = ((Real.exp (∑ p, β p * ((ρ p).trace g).re) : ℝ) : ℂ) := by
  unfold distinctRepWeight hdWilsonWeight expWilsonWeight
  rw [← Complex.ofReal_prod, ← Real.exp_sum]

/-- The real part of the total trace is the summed exponent:
`Re (T g) = ∑ p, β p * Re (tr (ρ p) g)`, since each `β p`
is real. -/
theorem totalTrace_re (β : P → ℝ) (ρ : P → UnitaryMatrixRep G α)
    (g : G) :
    (totalTrace β ρ g).re = ∑ p, β p * ((ρ p).trace g).re := by
  unfold totalTrace
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Complex.mul_re]
  simp

/-- **The product weight is the exponential Wilson weight of
the total trace at coupling `1`**: `W = exp (Re T)`. The
couplings live inside `T`, one per representation; nothing
is pooled onto a single trace. -/
theorem distinctRepWeight_eq_expWilsonWeight_totalTrace
    (β : P → ℝ) (ρ : P → UnitaryMatrixRep G α) (g : G) :
    distinctRepWeight β ρ g
      = expWilsonWeight 1 (totalTrace β ρ) g := by
  rw [distinctRepWeight_eq_exp_sum]
  unfold expWilsonWeight
  rw [totalTrace_re]
  congr 2
  ring

/-- Pointwise strict positivity for every coupling family:
the weight is a real exponential. (This does not give
transfer positivity — see the pooled-sign kill.) -/
theorem distinctRepWeight_pos (β : P → ℝ)
    (ρ : P → UnitaryMatrixRep G α) (g : G) :
    0 < (distinctRepWeight β ρ g).re
      ∧ (distinctRepWeight β ρ g).im = 0 := by
  rw [distinctRepWeight_eq_exp_sum]
  exact ⟨by rw [Complex.ofReal_re]; exact Real.exp_pos _,
    Complex.ofReal_im _⟩

/-- The product weight at the identity:
`exp (∑ p, β p * card α)` — every plaquette contributes its
own coupling times the common dimension. -/
theorem distinctRepWeight_one (β : P → ℝ)
    (ρ : P → UnitaryMatrixRep G α) :
    distinctRepWeight β ρ 1
      = ((Real.exp (∑ p, β p * Fintype.card α) : ℝ) : ℂ) := by
  rw [distinctRepWeight_eq_exp_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro p _
  rw [unitaryRep_trace_one]
  simp

/-- At the zero coupling family the product weight is `1`. -/
theorem distinctRepWeight_zero
    (ρ : P → UnitaryMatrixRep G α) (g : G) :
    distinctRepWeight (fun _ : P => (0 : ℝ)) ρ g = 1 := by
  rw [distinctRepWeight_eq_exp_sum]
  simp

/-- Negating every coupling reciprocates the product weight. -/
theorem distinctRepWeight_neg (β : P → ℝ)
    (ρ : P → UnitaryMatrixRep G α) (g : G) :
    distinctRepWeight (fun p => -β p) ρ g
      = (distinctRepWeight β ρ g)⁻¹ := by
  rw [distinctRepWeight_eq_exp_sum, distinctRepWeight_eq_exp_sum]
  have hsum : (∑ p, -β p * ((ρ p).trace g).re)
      = -(∑ p, β p * ((ρ p).trace g).re) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsum, Real.exp_neg]
  push_cast
  rfl

/-- Inversion invariance of the product weight, from
inversion invariance of each `Re tr (ρ p)`. -/
theorem distinctRepWeight_inv (β : P → ℝ)
    (ρ : P → UnitaryMatrixRep G α) (g : G) :
    distinctRepWeight β ρ g⁻¹ = distinctRepWeight β ρ g := by
  rw [distinctRepWeight_eq_exp_sum, distinctRepWeight_eq_exp_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro p _
  rw [unitaryRep_trace_re_inv]

/-- Two-sided bound at the per-plaquette sign: if every
`β p ≥ 0` and `S = ∑ p, β p`, then
`exp (-S * card α) ≤ W g ≤ exp (S * card α)` (real part),
from `|tr (ρ p) g| ≤ card α` plaquette by plaquette. -/
theorem distinctRepWeight_re_mem {β : P → ℝ}
    (hβ : ∀ p, 0 ≤ β p) (ρ : P → UnitaryMatrixRep G α) (g : G) :
    Real.exp (-(∑ p, β p) * Fintype.card α)
        ≤ (distinctRepWeight β ρ g).re
      ∧ (distinctRepWeight β ρ g).re
        ≤ Real.exp ((∑ p, β p) * Fintype.card α) := by
  have habs : |(∑ p, β p * ((ρ p).trace g).re)|
      ≤ (∑ p, β p) * Fintype.card α := by
    calc |(∑ p, β p * ((ρ p).trace g).re)|
        ≤ ∑ p, |β p * ((ρ p).trace g).re| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p, β p * Fintype.card α := by
          apply Finset.sum_le_sum
          intro p _
          rw [abs_mul, abs_of_nonneg (hβ p)]
          apply mul_le_mul_of_nonneg_left _ (hβ p)
          exact le_trans (Complex.abs_re_le_norm _)
            ((ρ p).trace_norm_le g)
      _ = (∑ p, β p) * Fintype.card α := by rw [Finset.sum_mul]
  rw [distinctRepWeight_eq_exp_sum, Complex.ofReal_re]
  exact ⟨Real.exp_le_exp.mpr (by
      have h := (abs_le.mp habs).1
      linarith),
    Real.exp_le_exp.mpr (le_trans (le_abs_self _) habs)⟩

/-- Constant diagonal of the distinct-rep kernel:
`K x x = exp (∑ p, β p * card α)`. -/
theorem distinctRepKernel_diag (β : P → ℝ)
    (ρ : P → UnitaryMatrixRep G α) (x : G) :
    distinctRepKernel β ρ x x
      = ((Real.exp (∑ p, β p * Fintype.card α) : ℝ) : ℂ) := by
  unfold distinctRepKernel
  rw [inv_mul_cancel]
  exact distinctRepWeight_one β ρ

/-- The distinct-rep kernel is Hermitian. -/
theorem distinctRepKernel_hermitian (β : P → ℝ)
    (ρ : P → UnitaryMatrixRep G α) (x y : G) :
    (starRingEnd ℂ) (distinctRepKernel β ρ x y)
      = distinctRepKernel β ρ y x := by
  have harg : y⁻¹ * x = (x⁻¹ * y)⁻¹ := by group
  have h := distinctRepWeight_pos β ρ (x⁻¹ * y)
  obtain ⟨z, hz⟩ : ∃ z : ℝ,
      distinctRepWeight β ρ (x⁻¹ * y) = (z : ℂ) := by
    refine ⟨(distinctRepWeight β ρ (x⁻¹ * y)).re, ?_⟩
    rw [← Complex.re_add_im (distinctRepWeight β ρ (x⁻¹ * y)),
      h.2]
    simp
  unfold distinctRepKernel
  rw [harg, distinctRepWeight_inv, hz, Complex.conj_ofReal]

end DistinctRep

section TensorGram

variable {G α P : Type} [Group G] [Fintype α] [DecidableEq α]
  [Fintype P]

/-- The product feature of a family of exponent labels
`q : P → ℕ × ℕ`:
`Φ q g = ∏ p, hdFeature (ρ p) (q p) g`, the tensor product
over plaquettes of the per-plaquette exponential trace
features. -/
def distinctFeature (ρ : P → UnitaryMatrixRep G α)
    (q : P → ℕ × ℕ) : G → ℂ :=
  fun g => ∏ p, hdFeature (ρ p) (q p) g

/-- **Tensor Gram product**: every product feature has Gram
crossing. Each factor has Gram crossing by
`hdFeature_hasGramCrossing`, and finite products of
Gram-crossing features have Gram crossing with
tensor-product features (`gramCrossing_prod`). -/
theorem distinctFeature_hasGramCrossing [DecidableEq P]
    (ρ : P → UnitaryMatrixRep G α) (q : P → ℕ × ℕ) :
    HasGramCrossing (distinctFeature ρ q) :=
  gramCrossing_prod (fun p => hdFeature_hasGramCrossing (ρ p) (q p))

/-! ## Weighted total-trace Gram crossing -/

/-- **Gram crossing of a sum of two features**, with
disjoint-union (sum-type) Gram features. -/
theorem gramCrossing_add {Φ Ψ : G → ℂ}
    (hΦ : HasGramCrossing Φ) (hΨ : HasGramCrossing Ψ) :
    HasGramCrossing (fun g => Φ g + Ψ g) := by
  obtain ⟨S, hS, ψ, hψ⟩ := hΦ
  obtain ⟨T, hT, φ, hφ⟩ := hΨ
  refine ⟨S ⊕ T, inferInstance, Sum.elim ψ φ, fun x y => ?_⟩
  show Φ (x⁻¹ * y) + Ψ (x⁻¹ * y) = _
  rw [hψ x y, hφ x y]
  unfold hdGramKernel
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]

/-- The constant `0` feature has Gram crossing. -/
theorem gramCrossing_zero :
    HasGramCrossing (fun _ : G => (0 : ℂ)) := by
  refine ⟨Unit, inferInstance, fun _ _ => 0, fun x y => ?_⟩
  simp [hdGramKernel]

omit [Fintype P] in
/-- **Gram crossing is closed under finite sums**, over any
finset, by induction through `gramCrossing_add`. -/
theorem gramCrossing_finset_sum [DecidableEq P] {Φ : P → G → ℂ}
    (s : Finset P) (h : ∀ i ∈ s, HasGramCrossing (Φ i)) :
    HasGramCrossing (fun g => ∑ i ∈ s, Φ i g) := by
  revert h
  induction s using Finset.induction with
  | empty =>
      intro _
      simpa using gramCrossing_zero (G := G)
  | insert a s ha ih =>
      intro h
      have ha' : HasGramCrossing (Φ a) :=
        h a (Finset.mem_insert_self a s)
      have ih' : HasGramCrossing (fun g => ∑ i ∈ s, Φ i g) :=
        ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      have hfun : (fun g => ∑ i ∈ insert a s, Φ i g)
          = (fun g => Φ a g + ∑ i ∈ s, Φ i g) :=
        funext fun g => Finset.sum_insert ha
      rw [hfun]
      exact gramCrossing_add ha' ih'

/-- **Gram crossing is closed under scaling by a nonnegative
real**, with features scaled by `√c`. This is where a
per-plaquette sign is consumed: a negative coupling has no
real square root, and no pooled substitute exists (see the
pooled-sign kill). -/
theorem gramCrossing_smul_nonneg {Φ : G → ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hΦ : HasGramCrossing Φ) :
    HasGramCrossing (fun g => (c : ℂ) * Φ g) := by
  obtain ⟨S, hS, ψ, hψ⟩ := hΦ
  refine ⟨S, hS, fun s z => ((Real.sqrt c : ℝ) : ℂ) * ψ s z,
    fun x y => ?_⟩
  have hsqrt : ((Real.sqrt c : ℝ) : ℂ) * ((Real.sqrt c : ℝ) : ℂ)
      = (c : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  show (c : ℂ) * Φ (x⁻¹ * y) = _
  rw [hψ x y]
  unfold hdGramKernel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  calc (c : ℂ) * ((starRingEnd ℂ) (ψ s x) * ψ s y)
      = (((Real.sqrt c : ℝ) : ℂ) * ((Real.sqrt c : ℝ) : ℂ))
        * ((starRingEnd ℂ) (ψ s x) * ψ s y) := by rw [hsqrt]
    _ = (starRingEnd ℂ) (((Real.sqrt c : ℝ) : ℂ) * ψ s x)
        * (((Real.sqrt c : ℝ) : ℂ) * ψ s y) := by
        rw [map_mul, Complex.conj_ofReal]
        ring

/-- **Gram crossing of the weighted total trace**, at the
per-plaquette sign `∀ p, 0 ≤ β p`: the total trace is a
finite sum of per-plaquette traces, each with Gram crossing
by `UnitaryMatrixRep.trace_crossing_gram`, scaled by its
own nonnegative coupling. -/
theorem totalTrace_hasGramCrossing [DecidableEq P] {β : P → ℝ}
    (hβ : ∀ p, 0 ≤ β p) (ρ : P → UnitaryMatrixRep G α) :
    HasGramCrossing (totalTrace β ρ) :=
  gramCrossing_finset_sum Finset.univ (fun p _ =>
    gramCrossing_smul_nonneg (hβ p)
      ⟨α × α, inferInstance,
        fun (s : α × α) (z : G) => (ρ p).mat z s.1 s.2,
        fun x y => (ρ p).trace_crossing_gram x y⟩)

/-- **Gram crossing of the conjugate weighted total trace**,
at the per-plaquette sign: conjugation distributes over the
sum and fixes each real coupling, and each conjugate trace
has Gram crossing by
`UnitaryMatrixRep.conj_trace_crossing_gram`. -/
theorem conjTotalTrace_hasGramCrossing [DecidableEq P]
    {β : P → ℝ} (hβ : ∀ p, 0 ≤ β p)
    (ρ : P → UnitaryMatrixRep G α) :
    HasGramCrossing (fun g => (starRingEnd ℂ) (totalTrace β ρ g)) := by
  have hfun : (fun g => (starRingEnd ℂ) (totalTrace β ρ g))
      = (fun g => ∑ p, (β p : ℂ)
          * (starRingEnd ℂ) ((ρ p).trace g)) := by
    funext g
    unfold totalTrace
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [map_mul, Complex.conj_ofReal]
  rw [hfun]
  exact gramCrossing_finset_sum Finset.univ (fun p _ =>
    gramCrossing_smul_nonneg (hβ p)
      ⟨α × α, inferInstance,
        fun (s : α × α) (z : G) =>
          (starRingEnd ℂ) ((ρ p).mat z s.1 s.2),
        fun x y => (ρ p).conj_trace_crossing_gram x y⟩)

/-- **Every exponential feature of the total trace has Gram
crossing**, at the per-plaquette sign: the total trace and
its conjugate have Gram crossing, and Gram crossing is
closed under powers and products (`gramCrossing_pow` /
`gramCrossing_mul`, the tensor Gram calculus). -/
theorem totalTraceFeature_hasGramCrossing [DecidableEq P]
    {β : P → ℝ}
    (hβ : ∀ p, 0 ≤ β p) (ρ : P → UnitaryMatrixRep G α)
    (p : ℕ × ℕ) :
    HasGramCrossing (expWilsonFeature (totalTrace β ρ) p) :=
  gramCrossing_mul
    (gramCrossing_pow (totalTrace_hasGramCrossing hβ ρ) p.1)
    (gramCrossing_pow (conjTotalTrace_hasGramCrossing hβ ρ) p.2)

/-! ## Transfer positivity at the per-plaquette sign -/

/-- **Transfer positivity of the distinct-rep product
kernel**, at every finite point configuration, whenever
**every** plaquette coupling is nonnegative. No pooled
hypothesis suffices — see the pooled-sign kill. The proof
is the abstract Gram transfer theorem applied to the
exponential series of the total trace at coupling `1`:
its coefficients `expWilsonCoeff 1` are nonnegative, and
its features have Gram crossing by the tensor Gram seat. -/
theorem distinctRepKernel_quadForm_nonneg [DecidableEq P]
    {β : P → ℝ}
    (hβ : ∀ p, 0 ≤ β p) (ρ : P → UnitaryMatrixRep G α)
    {κ : Type*} [Fintype κ] (x : κ → G) (a : κ → ℂ) :
    0 ≤ (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * distinctRepKernel β ρ (x k) (x l) * a l).re
      ∧ (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * distinctRepKernel β ρ (x k) (x l) * a l).im = 0 :=
  quadForm_nonneg_of_gram_expansion
    (fun x y => distinctRepKernel β ρ x y)
    (expWilsonCoeff 1) (expWilsonFeature (totalTrace β ρ))
    (expWilsonCoeff_nonneg (by norm_num))
    (fun p => totalTraceFeature_hasGramCrossing hβ ρ p)
    (fun x y => by
      have h : distinctRepKernel β ρ x y
          = expWilsonWeight 1 (totalTrace β ρ) (x⁻¹ * y) :=
        distinctRepWeight_eq_expWilsonWeight_totalTrace β ρ _
      rw [h]
      exact expWilsonWeight_hasSum 1 _ _)
    x a

/-- Finite-group specialization in `kernelQuadForm` form. -/
theorem distinctRepKernel_kernelQuadForm_nonneg [Fintype G]
    [DecidableEq P] {β : P → ℝ} (hβ : ∀ p, 0 ≤ β p)
    (ρ : P → UnitaryMatrixRep G α) (F : G → ℂ) :
    0 ≤ (kernelQuadForm (distinctRepKernel β ρ) F).re
      ∧ (kernelQuadForm (distinctRepKernel β ρ) F).im = 0 := by
  have h := distinctRepKernel_quadForm_nonneg hβ ρ id F
  simpa only [kernelQuadForm, id] using h

end TensorGram

/-! ## Kills: concrete counterexamples -/

section Kills

/-- The representation `diag (sign, sign)` of
`Multiplicative (ZMod 2)`: trace `2 * sign`, which moves by
`4` between the two points, unlike `diag (1, sign)`, whose
trace moves by `2`. That mismatch is what pooling cannot
see. -/
def twistRep :
    UnitaryMatrixRep (Multiplicative (ZMod 2)) (Fin 2) where
  mat := fun g i j =>
    if i = j then wilsonSignChar g else 0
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

theorem twistRep_trace (g : Multiplicative (ZMod 2)) :
    twistRep.trace g = 2 * wilsonSignChar g := by
  unfold UnitaryMatrixRep.trace twistRep
  simp

/-- The two-plaquette distinct family: plaquette `0` carries
`diag (1, sign)`, plaquette `1` carries `diag (sign, sign)`. -/
def distinctTwoRep : Fin 2 → UnitaryMatrixRep
    (Multiplicative (ZMod 2)) (Fin 2) :=
  fun p => if p = 0 then diagTwoRep else twistRep

theorem distinctRepWeight_twoRep (β : Fin 2 → ℝ)
    (g : Multiplicative (ZMod 2)) :
    distinctRepWeight β distinctTwoRep g
      = ((Real.exp (β 0 * (diagTwoRep.trace g).re
          + β 1 * (twistRep.trace g).re) : ℝ) : ℂ) := by
  have h0 : distinctTwoRep 0 = diagTwoRep := by
    simp [distinctTwoRep]
  have h1 : distinctTwoRep 1 = twistRep := by
    simp [distinctTwoRep]
  rw [distinctRepWeight_eq_exp_sum, Fin.sum_univ_two, h0, h1]

theorem diagTwoRep_trace_re_one :
    (diagTwoRep.trace 1).re = 2 := by
  have htr : diagTwoRep.trace 1 = 2 := by
    rw [diagTwoRep_trace]
    have hsgn : wilsonSignChar (1 : Multiplicative (ZMod 2)) = 1 := by
      simp [wilsonSignChar]
    rw [hsgn]
    norm_num
  rw [htr]
  simp

theorem diagTwoRep_trace_re_nontrivial :
    (diagTwoRep.trace (Multiplicative.ofAdd 1)).re = 0 := by
  rw [diagTwoRep_trace]
  norm_num [wilsonSignChar,
    show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide]

theorem twistRep_trace_re_one :
    (twistRep.trace 1).re = 2 := by
  have htr : twistRep.trace 1 = 2 := by
    rw [twistRep_trace]
    have hsgn : wilsonSignChar (1 : Multiplicative (ZMod 2)) = 1 := by
      simp [wilsonSignChar]
    rw [hsgn]
    norm_num
  rw [htr]
  simp

theorem twistRep_trace_re_nontrivial :
    (twistRep.trace (Multiplicative.ofAdd 1)).re = -2 := by
  rw [twistRep_trace]
  norm_num [wilsonSignChar,
    show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide]

/-- Weight of the pooled-sign family `(1, -1)` at the
identity: exponent `1 * 2 + (-1) * 2 = 0`. -/
theorem distinctWeight_pooledSign_one :
    distinctRepWeight (fun p : Fin 2 => if p = 0 then (1 : ℝ)
        else -1) distinctTwoRep 1 = 1 := by
  rw [distinctRepWeight_twoRep, diagTwoRep_trace_re_one,
    twistRep_trace_re_one]
  norm_num

/-- Weight of the pooled-sign family `(1, -1)` at the
nontrivial element: exponent `1 * 0 + (-1) * (-2) = 2`. -/
theorem distinctWeight_pooledSign_nontrivial :
    distinctRepWeight (fun p : Fin 2 => if p = 0 then (1 : ℝ)
        else -1) distinctTwoRep (Multiplicative.ofAdd 1)
      = ((Real.exp 2 : ℝ) : ℂ) := by
  rw [distinctRepWeight_twoRep, diagTwoRep_trace_re_nontrivial,
    twistRep_trace_re_nontrivial]
  norm_num

/-- **Kill (pooled sign, load-bearing): shared pooling
misused on distinct representations is false.** The family
`β = (1, -1)` over `distinctTwoRep` has pooled coupling
`∑ β = 0 ≥ 0` and a negative second plaquette; the
distinct-rep transfer quadratic form on `F = (1, -1)` is
exactly `2 - 2 * exp 2 < 0`. The shared-link pooling
criterion does not transfer to distinct representations:
their traces move by different amounts (`2` vs `4`), so
signs do not pool. Transfer positivity here consumes the
per-plaquette sign (`distinctRepKernel_quadForm_nonneg`),
which this family violates. -/
theorem distinct_kill_pooled_sign :
    (∑ p : Fin 2, (if p = 0 then (1 : ℝ) else -1)) = 0
      ∧ (if (1 : Fin 2) = 0 then (1 : ℝ) else -1) < 0
      ∧ kernelQuadForm
          (distinctRepKernel (fun p : Fin 2 =>
            if p = 0 then (1 : ℝ) else -1) distinctTwoRep)
          (fun x => if x = 1 then (1 : ℂ) else -1)
        = ((2 - 2 * Real.exp 2 : ℝ) : ℂ)
      ∧ (kernelQuadForm
          (distinctRepKernel (fun p : Fin 2 =>
            if p = 0 then (1 : ℝ) else -1) distinctTwoRep)
          (fun x => if x = 1 then (1 : ℂ) else -1)).re < 0 := by
  have hquad : kernelQuadForm
        (distinctRepKernel (fun p : Fin 2 =>
          if p = 0 then (1 : ℝ) else -1) distinctTwoRep)
        (fun x => if x = 1 then (1 : ℂ) else -1)
      = ((2 - 2 * Real.exp 2 : ℝ) : ℂ) := by
    unfold kernelQuadForm
    simp only [wilsonSum_zmod2]
    norm_num [distinctRepKernel, distinctWeight_pooledSign_one,
      distinctWeight_pooledSign_nontrivial,
      show (Multiplicative.ofAdd (1 : ZMod 2))⁻¹
        = Multiplicative.ofAdd 1 by decide,
      show Multiplicative.ofAdd (1 : ZMod 2)
        * Multiplicative.ofAdd 1 = 1 by decide]
    ring_nf
  refine ⟨by norm_num [Fin.sum_univ_two], by norm_num, hquad, ?_⟩
  rw [hquad, Complex.ofReal_re]
  have hgt : (1 : ℝ) < Real.exp 2 :=
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-- **Kill (distinct ≠ shared): a distinct-rep product is
not the shared-link product of one factor at the pooled
coupling.** For `β = (1, 1)` over `distinctTwoRep`, the
distinct weight at the nontrivial element is `exp (-2)`
(exponent `1 * 0 + 1 * (-2)`), while the shared-link weight
of `diag (1, sign)` alone at the pooled coupling `2` is
`1`. -/
theorem distinct_kill_not_shared_pooled :
    distinctRepWeight (fun _ : Fin 2 => (1 : ℝ)) distinctTwoRep
        (Multiplicative.ofAdd 1)
      = ((Real.exp (-2) : ℝ) : ℂ)
      ∧ sharedLinkWeight (P := Fin 2) (fun _ => (1 : ℝ))
          diagTwoRep (Multiplicative.ofAdd 1) = 1
      ∧ distinctRepWeight (fun _ : Fin 2 => (1 : ℝ)) distinctTwoRep
          (Multiplicative.ofAdd 1)
        ≠ sharedLinkWeight (P := Fin 2) (fun _ => (1 : ℝ))
          diagTwoRep (Multiplicative.ofAdd 1) := by
  have hdist : distinctRepWeight (fun _ : Fin 2 => (1 : ℝ))
        distinctTwoRep (Multiplicative.ofAdd 1)
      = ((Real.exp (-2) : ℝ) : ℂ) := by
    rw [distinctRepWeight_twoRep, diagTwoRep_trace_re_nontrivial,
      twistRep_trace_re_nontrivial]
    norm_num
  have hsum : (∑ _p : Fin 2, (1 : ℝ)) = 2 := by simp
  have hshared : sharedLinkWeight (P := Fin 2) (fun _ => (1 : ℝ))
        diagTwoRep (Multiplicative.ofAdd 1) = 1 := by
    rw [sharedLinkWeight_eq_total, hsum]
    exact hdWilsonWeight_diagTwo_nontrivial 2
  refine ⟨hdist, hshared, ?_⟩
  rw [hdist, hshared]
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.one_re] at hre
  have hlt : Real.exp (-2) < 1 := by
    calc Real.exp (-2) < Real.exp 0 :=
          Real.exp_lt_exp.mpr (by norm_num)
      _ = 1 := Real.exp_zero
  rw [hre] at hlt
  exact lt_irrefl _ hlt

end Kills

end ThetLogos
