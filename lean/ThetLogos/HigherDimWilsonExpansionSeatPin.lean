import ThetLogos.ExponentialWilsonExpansionSeatPin

/-!
# HigherDimWilsonExpansionSeatPin — matrix-coefficient
exponential expansion, abstract Gram hypotheses, transfer PSD

**NO CLAIM. Dials 1/4, moved 0. Separate lane file: not
imported into the root, not committed, not pushed, no census
change. Zero sorry target.**

This closes, at the abstract-hypothesis seat, the frontier
named in `ExponentialWilsonExpansionSeatPin`: passing from
one-dimensional characters to the exponential Wilson weight
`exp (β * Re tr ρ (U_p))` for a higher-dimensional
representation `ρ` of a compact gauge group. The
one-dimensional proof does not extend verbatim, for a reason
proved below as a kill: a single matrix coefficient of a
higher-dimensional representation is in general **not** a
one-dimensional unitary character, and it does not satisfy
the one-dimensional crossing identity. What replaces it is
the **Gram crossing**: for a unitary matrix representation
`ρ`, the trace kernel splits as a finite Gram sum over all
matrix entries,

`tr ρ (x⁻¹ * y) = ∑ (k, i), conj (ρ x k i) * ρ y k i`,

and every monomial in `tr ρ` and `conj (tr ρ)` is again a
finite Gram kernel (products and powers of Gram kernels are
Gram kernels, with tensor-product features). That is the
matrix-coefficient replacement for the character crossing
used in the one-dimensional seats.

## The seat, stated exactly

* `UnitaryMatrixRep G α`: a finite-dimensional unitary
  representation in matrix form. `α` is a finite type (the
  dimension index set), `mat g i j` are the matrix entries,
  `mat 1` is the identity matrix, `mat (a * b)` is the matrix
  product of `mat a` and `mat b`, and
  `mat g⁻¹ i j = conj (mat g j i)` (unitary inversion is
  conjugate transpose). No continuity, no compactness, and
  no irreducibility is assumed: the finite-point transfer
  argument consumes only these algebraic unitarity axioms,
  exactly as the compact seat consumed only summability,
  unitarity, continuity, and the sign.
* The Wilson weight of the representation is
  `w g = exp (β * Re (tr ρ g))`, with the **unnormalized**
  trace `tr ρ g = ∑ i, ρ g i i`, whose modulus is bounded by
  the dimension `card α` (each matrix entry has norm at
  most `1`, by unitarity).
* The exponential series is the one from the
  one-dimensional seat, applied to the function `tr ρ`
  (the series identity needs no unitarity and no
  multiplicativity of the trace):
  `w g = ∑' p : ℕ × ℕ, c p * (tr ρ g) ^ p.1
      * (conj (tr ρ g)) ^ p.2`
  with `c = expWilsonCoeff β`.

## What is proved

* **Abstract transfer under Gram hypotheses**: for any
  index type, any real coefficients, and any features whose
  crossing kernels are finite Gram kernels, a pointwise
  `HasSum` expansion of a kernel `K` gives the exact
  `tsum` formula for every finite-point quadratic form of
  `K`; and if moreover every coefficient is nonnegative,
  every such quadratic form is positive semidefinite. The
  sign is the only positivity input; the Gram hypothesis is
  the only crossing input. Neither is bundled into the
  expansion hypothesis, so the kills can separate them.
* **Gram calculus**: a Gram kernel has exact quadratic form
  a sum of squared norms, hence is PSD; pointwise products
  and powers of Gram kernels are Gram kernels.
* **Unitarity consequences for `ρ`**: every matrix entry
  has norm at most `1`; `|tr ρ g| ≤ card α`; the trace
  kernel and the conjugate-trace kernel are Gram kernels
  (features: the matrix entries, resp. their conjugates);
  hence every exponential feature
  `Φ (m, n) g = (tr ρ g) ^ m * (conj (tr ρ g)) ^ n`
  has Gram crossing kernel.
* **Exponential transfer positivity**: for `β ≥ 0` the
  transfer kernel `K x y = exp (β * Re tr ρ (x⁻¹ * y))`
  is positive semidefinite at every finite point
  configuration, and on a finite group its
  `kernelQuadForm` is PSD. The sign input is derived, not
  assumed: `β ≥ 0` gives nonnegative exponential
  coefficients termwise (`expWilsonCoeff_nonneg`).

## Kills, on the face

* **One-dimensional-only kill (load-bearing)**: the trace
  of the two-dimensional representation
  `ρ₂ = diag (1, sign)` on `Multiplicative (ZMod 2)` is
  `1 + sign`, with `tr ρ₂ 1 = 2 ≠ 1`, so the trace is **not**
  a one-dimensional unitary character and the
  one-dimensional seat cannot be applied to it directly;
  nevertheless it is a sum of diagonal matrix coefficients
  and the Gram seat above does apply. Higher-dimensional
  matrix coefficients are not one-dimensional characters
  in disguise.
* **Sign kill (load-bearing)**: for the same `ρ₂`, every
  `β < 0` gives the exponential coefficient
  `c (1, 0) = β / 2 < 0`, the weight is still pointwise
  strictly positive, and the transfer quadratic form on
  `F = (1, -1)` is exactly `2 * exp (2 * β) - 2 < 0`
  (the `2` is `tr ρ₂ 1`, the dimension). Pointwise
  positivity of the exponential weight does not imply
  transfer positivity in higher dimensions either;
  `β ≥ 0` is essential, and it is exactly the coefficient
  sign of the one-dimensional seat.
* **No-gap kill**: at `β = 0` the kernel is the constant
  `1` kernel for every representation, and its quadratic
  form vanishes on the nonzero sign observable on
  `Multiplicative (ZMod 2)`. Transfer positivity here
  gives no coercivity constant and no spectral gap.

## Fence / frontier

The representation is finite-dimensional and given in
matrix form with algebraic unitarity axioms; no
Peter–Weyl decomposition into irreducibles is produced
(the trace features repeat, are not grouped by irreducible
label, and no coefficient extraction is claimed), no
continuity or Haar integration is used or proved, and the
positivity proved is finite-point / finite-group kernel
positivity of the crossing kernel of one plaquette factor
built from one representation. Products over plaquettes
with shared links, reflection positivity for the
interacting lattice measure, the continuum limit,
Osterwalder–Schrader reconstruction, and the Yang–Mills
mass gap remain FRONTIER, none claimed or implied.
-/

namespace ThetLogos

open Finset

/-! ## Gram kernels: the matrix-coefficient crossing -/

section GramKernel

variable {G S T : Type} [Fintype S] [Fintype T]

/-- The finite Gram kernel of a family of scalar features
`ψ : S → G → ℂ`: `K x y = ∑ s, conj (ψ s x) * ψ s y`.
Matrix coefficients of a unitary representation produce
kernels of exactly this shape, with `S` the entry index
set; a one-dimensional character is the case `S = Unit`. -/
def hdGramKernel (ψ : S → G → ℂ) (x y : G) : ℂ :=
  ∑ s, (starRingEnd ℂ) (ψ s x) * ψ s y

/-- Exact finite-point quadratic form of a Gram kernel:
a sum of squared feature pairings, as a real cast.
No sign hypothesis is needed for the identity. -/
theorem gramKernel_quad_finite_eq (ψ : S → G → ℂ)
    {κ : Type*} [Fintype κ] (x : κ → G) (a : κ → ℂ) :
    (∑ k, ∑ l, (starRingEnd ℂ) (a k)
        * hdGramKernel ψ (x k) (x l) * a l)
      = ((∑ s, ‖∑ l, ψ s (x l) * a l‖ ^ 2 : ℝ) : ℂ) := by
  have hterm : ∀ s : S,
      (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * ((starRingEnd ℂ) (ψ s (x k)) * ψ s (x l)) * a l)
        = ((‖∑ l, ψ s (x l) * a l‖ ^ 2 : ℝ) : ℂ) := by
    intro s
    have hconj : (starRingEnd ℂ) (∑ l, ψ s (x l) * a l)
        = ∑ k, (starRingEnd ℂ) (ψ s (x k))
            * (starRingEnd ℂ) (a k) := by
      simp [map_sum, map_mul]
    have hprod : (starRingEnd ℂ) (∑ l, ψ s (x l) * a l)
          * (∑ l, ψ s (x l) * a l)
        = ∑ k, ∑ l, (starRingEnd ℂ) (a k)
            * ((starRingEnd ℂ) (ψ s (x k)) * ψ s (x l)) * a l := by
      rw [hconj, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
    calc (∑ k, ∑ l, (starRingEnd ℂ) (a k)
            * ((starRingEnd ℂ) (ψ s (x k)) * ψ s (x l)) * a l)
        = (starRingEnd ℂ) (∑ l, ψ s (x l) * a l)
            * (∑ l, ψ s (x l) * a l) :=
          hprod.symm
      _ = ((‖∑ l, ψ s (x l) * a l‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.conj_mul' (∑ l, ψ s (x l) * a l)]
          push_cast
          ring
  calc (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * hdGramKernel ψ (x k) (x l) * a l)
      = ∑ k, ∑ l, ∑ s, (starRingEnd ℂ) (a k)
          * ((starRingEnd ℂ) (ψ s (x k)) * ψ s (x l)) * a l := by
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        unfold hdGramKernel
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ k, ∑ s, ∑ l, (starRingEnd ℂ) (a k)
          * ((starRingEnd ℂ) (ψ s (x k)) * ψ s (x l)) * a l :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ s, ∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * ((starRingEnd ℂ) (ψ s (x k)) * ψ s (x l)) * a l :=
        Finset.sum_comm
    _ = ∑ s, ((‖∑ l, ψ s (x l) * a l‖ ^ 2 : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun s _ => hterm s
    _ = ((∑ s, ‖∑ l, ψ s (x l) * a l‖ ^ 2 : ℝ) : ℂ) :=
        (Complex.ofReal_sum _ _).symm

/-- A Gram kernel is positive semidefinite at every finite
point configuration: its quadratic form is a nonnegative
real. This is the positivity that matrix-coefficient
crossing supplies, replacing the character crossing of the
one-dimensional seats. -/
theorem gramKernel_quad_finite_nonneg (ψ : S → G → ℂ)
    {κ : Type*} [Fintype κ] (x : κ → G) (a : κ → ℂ) :
    0 ≤ (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * hdGramKernel ψ (x k) (x l) * a l).re
      ∧ (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * hdGramKernel ψ (x k) (x l) * a l).im = 0 := by
  rw [gramKernel_quad_finite_eq]
  constructor
  · rw [Complex.ofReal_re]
    exact Finset.sum_nonneg fun s _ =>
      pow_nonneg (norm_nonneg _) _
  · rw [Complex.ofReal_im]

/-- Pointwise product of two Gram kernels is a Gram kernel,
with tensor-product features. This is the Schur product
step for matrix coefficients: products of matrix
coefficients are matrix coefficients of tensor products. -/
theorem hdGramKernel_mul (ψ : S → G → ℂ) (φ : T → G → ℂ)
    (x y : G) :
    hdGramKernel ψ x y * hdGramKernel φ x y
      = hdGramKernel (fun p : S × T => ψ p.1 * φ p.2) x y := by
  unfold hdGramKernel
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  simp only [Pi.mul_apply, map_mul]
  ring

/-- Powers of a Gram kernel are Gram kernels, by induction
through the product step. The feature index type and the
features are built along the induction, uniformly in the
points. -/
theorem gramKernel_pow (ψ : S → G → ℂ) (n : ℕ) :
    ∃ (T : Type) (_ : Fintype T) (φ : T → G → ℂ),
      ∀ x y : G, (hdGramKernel ψ x y) ^ n = hdGramKernel φ x y := by
  -- index types are in `Type` throughout this file, so the
  -- tensor-product index types built here stay in `Type`
  induction n with
  | zero =>
      refine ⟨Unit, inferInstance, fun _ _ => 1, fun x y => ?_⟩
      simp [hdGramKernel]
  | succ n ih =>
      obtain ⟨T, hT, φ, hφ⟩ := ih
      refine ⟨T × S, inferInstance,
        fun p => φ p.1 * ψ p.2, fun x y => ?_⟩
      rw [pow_succ, hφ x y, hdGramKernel_mul]

end GramKernel

/-! ## Abstract transfer: summable expansion plus Gram
crossing plus sign -/

section AbstractGramTransfer

variable {G ι : Type} [Group G]

/-- The crossing hypothesis for one feature, isolated:
the kernel `x y ↦ Φ (x⁻¹ * y)` of the feature is a finite
Gram kernel. One-dimensional unitary characters satisfy
the stronger pointwise identity with a single feature;
matrix coefficients satisfy exactly this. -/
def HasGramCrossing (Φ : G → ℂ) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (ψ : S → G → ℂ),
    ∀ x y : G, Φ (x⁻¹ * y) = hdGramKernel ψ x y

/-- Exact `tsum` formula for a finite-point quadratic form
under a pointwise `HasSum` expansion hypothesis. No sign
and no Gram hypothesis: this is pure finite-sum / `tsum`
interchange, the finite points being what makes it cheap. -/
theorem quadForm_eq_tsum_of_hasSum
    (K : G → G → ℂ) (c : ι → ℝ) (Φ : ι → G → ℂ)
    (hK : ∀ x y : G, HasSum
      (fun i => (c i : ℂ) * Φ i (x⁻¹ * y)) (K x y))
    {κ : Type*} [Fintype κ] (x : κ → G) (a : κ → ℂ) :
    (∑ k, ∑ l, (starRingEnd ℂ) (a k) * K (x k) (x l) * a l)
      = ∑' i, (c i : ℂ) * (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * Φ i ((x k)⁻¹ * x l) * a l) := by
  have hsumm : ∀ k l : κ, Summable
      (fun i => (starRingEnd ℂ) (a k)
        * ((c i : ℂ) * Φ i ((x k)⁻¹ * x l)) * a l) :=
    fun k l => ((hK (x k) (x l)).summable.mul_left _).mul_right _
  have hpair : ∀ k l : κ,
      (starRingEnd ℂ) (a k) * K (x k) (x l) * a l
        = ∑' i, (starRingEnd ℂ) (a k)
            * ((c i : ℂ) * Φ i ((x k)⁻¹ * x l)) * a l := by
    intro k l
    rw [← (hK (x k) (x l)).tsum_eq, ← tsum_mul_left,
      ← tsum_mul_right]
  calc (∑ k, ∑ l, (starRingEnd ℂ) (a k) * K (x k) (x l) * a l)
      = ∑ k, ∑ l, ∑' i, (starRingEnd ℂ) (a k)
          * ((c i : ℂ) * Φ i ((x k)⁻¹ * x l)) * a l :=
        Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun l _ => hpair k l
    _ = ∑ k, ∑' i, ∑ l, (starRingEnd ℂ) (a k)
          * ((c i : ℂ) * Φ i ((x k)⁻¹ * x l)) * a l :=
        Finset.sum_congr rfl fun k _ =>
          (Summable.tsum_finsetSum (fun l _ => hsumm k l)).symm
    _ = ∑' i, ∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * ((c i : ℂ) * Φ i ((x k)⁻¹ * x l)) * a l :=
        (Summable.tsum_finsetSum
          (fun k _ => summable_sum fun l _ => hsumm k l)).symm
    _ = ∑' i, (c i : ℂ) * (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * Φ i ((x k)⁻¹ * x l) * a l) := by
        apply tsum_congr
        intro i
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        ring

/-- **Abstract transfer positivity under Gram hypotheses.**
A kernel with a pointwise summable expansion in features
with Gram crossing, and nonnegative real coefficients, is
positive semidefinite at every finite point configuration.
Completeness / coverage is not assumed and not used: the
Gram hypothesis does the crossing work, the sign does the
positivity work, and the kills show each is load-bearing
in its own seat. -/
theorem quadForm_nonneg_of_gram_expansion
    (K : G → G → ℂ) (c : ι → ℝ) (Φ : ι → G → ℂ)
    (hc : ∀ i, 0 ≤ c i)
    (hgram : ∀ i, HasGramCrossing (Φ i))
    (hK : ∀ x y : G, HasSum
      (fun i => (c i : ℂ) * Φ i (x⁻¹ * y)) (K x y))
    {κ : Type*} [Fintype κ] (x : κ → G) (a : κ → ℂ) :
    0 ≤ (∑ k, ∑ l, (starRingEnd ℂ) (a k) * K (x k) (x l) * a l).re
      ∧ (∑ k, ∑ l, (starRingEnd ℂ) (a k) * K (x k) (x l) * a l).im
        = 0 := by
  have hterm : ∀ i : ι, ∃ r : ℝ, 0 ≤ r
      ∧ (c i : ℂ) * (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * Φ i ((x k)⁻¹ * x l) * a l) = (r : ℂ) := by
    intro i
    obtain ⟨S, hS, ψ, hψ⟩ := hgram i
    have hquad : (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * Φ i ((x k)⁻¹ * x l) * a l)
        = ((∑ s, ‖∑ l, ψ s (x l) * a l‖ ^ 2 : ℝ) : ℂ) := by
      have hcong : (∑ k, ∑ l, (starRingEnd ℂ) (a k)
            * Φ i ((x k)⁻¹ * x l) * a l)
          = ∑ k, ∑ l, (starRingEnd ℂ) (a k)
              * hdGramKernel ψ (x k) (x l) * a l :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl
          fun l _ => by rw [hψ (x k) (x l)]
      rw [hcong]
      exact @gramKernel_quad_finite_eq G S hS ψ κ _ x a
    refine ⟨c i * ∑ s, ‖∑ l, ψ s (x l) * a l‖ ^ 2,
      mul_nonneg (hc i) (Finset.sum_nonneg fun s _ =>
        pow_nonneg (norm_nonneg _) _), ?_⟩
    rw [hquad]
    push_cast
    ring
  choose r hr_nonneg hr_eq using hterm
  have hhas : HasSum
      (fun i => (c i : ℂ) * (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * Φ i ((x k)⁻¹ * x l) * a l))
      (∑ k, ∑ l, (starRingEnd ℂ) (a k) * K (x k) (x l) * a l) := by
    have hsumm : ∀ k l : κ, Summable
        (fun i => (starRingEnd ℂ) (a k)
          * ((c i : ℂ) * Φ i ((x k)⁻¹ * x l)) * a l) :=
      fun k l => ((hK (x k) (x l)).summable.mul_left _).mul_right _
    have hsumm' : Summable
        (fun i => ∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * ((c i : ℂ) * Φ i ((x k)⁻¹ * x l)) * a l) :=
      summable_sum fun k _ => summable_sum fun l _ => hsumm k l
    have hfun : (fun i => (c i : ℂ)
          * (∑ k, ∑ l, (starRingEnd ℂ) (a k)
            * Φ i ((x k)⁻¹ * x l) * a l))
        = (fun i => ∑ k, ∑ l, (starRingEnd ℂ) (a k)
            * ((c i : ℂ) * Φ i ((x k)⁻¹ * x l)) * a l) := by
      funext i
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
    have heq := quadForm_eq_tsum_of_hasSum K c Φ hK x a
    rw [heq, hfun]
    exact hsumm'.hasSum
  -- Work through the real and imaginary parts separately,
  -- via the cast form of each term.
  have hcast : ∀ i, (c i : ℂ) * (∑ k, ∑ l, (starRingEnd ℂ) (a k)
        * Φ i ((x k)⁻¹ * x l) * a l) = ((r i : ℝ) : ℂ) :=
    fun i => hr_eq i
  have hre : HasSum r
      (∑ k, ∑ l, (starRingEnd ℂ) (a k) * K (x k) (x l) * a l).re := by
    have h := hhas.mapL (Complex.reCLM)
    refine h.congr_fun (fun i => ?_)
    rw [hcast i]
    simp
  have him : HasSum (fun _ : ι => (0 : ℝ))
      (∑ k, ∑ l, (starRingEnd ℂ) (a k) * K (x k) (x l) * a l).im := by
    have h := hhas.mapL (Complex.imCLM)
    refine h.congr_fun (fun i => ?_)
    rw [hcast i]
    simp
  refine ⟨?_, ?_⟩
  · rw [← hre.tsum_eq]
    exact tsum_nonneg hr_nonneg
  · have h0 := him.unique hasSum_zero
    exact h0

end AbstractGramTransfer

/-! ## Unitary matrix representations and their trace -/

section UnitaryRep

variable {G α : Type} [Group G] [Fintype α] [DecidableEq α]

/-- A finite-dimensional unitary representation in matrix
form: `mat g i j` are the entries of `ρ g`, matrix
multiplication is representation multiplication, and
inversion is conjugate transpose. Only these algebraic
unitarity axioms are assumed; continuity, compactness,
and irreducibility are not. -/
structure UnitaryMatrixRep (G α : Type) [Group G] [Fintype α]
    [DecidableEq α] where
  mat : G → α → α → ℂ
  one_ax : ∀ i j, mat 1 i j = if i = j then 1 else 0
  mul_ax : ∀ a b : G, ∀ i j, mat (a * b) i j
    = ∑ k, mat a i k * mat b k j
  inv_ax : ∀ g : G, ∀ i j, mat g⁻¹ i j
    = (starRingEnd ℂ) (mat g j i)

namespace UnitaryMatrixRep

variable (ρ : UnitaryMatrixRep G α)

/-- The (unnormalized) trace `tr ρ g = ∑ i, ρ g i i`, the
higher-dimensional analogue of the one-dimensional
character value. It is a sum of diagonal matrix
coefficients, not in general a character. -/
def trace (g : G) : ℂ :=
  ∑ i, ρ.mat g i i

/-- Every matrix entry of a unitary representation has
norm at most `1`: its squared norm is one term of the
row-norm sum `∑ k, ‖ρ g i k‖ ^ 2 = 1` coming from
`ρ g * ρ g⁻¹ = ρ 1 = I`. -/
theorem entry_norm_le_one (g : G) (i j : α) :
    ‖ρ.mat g i j‖ ≤ 1 := by
  have hterm : ∀ k : α, ρ.mat g i k * ρ.mat g⁻¹ k i
      = ((‖ρ.mat g i k‖ ^ 2 : ℝ) : ℂ) := by
    intro k
    rw [ρ.inv_ax, mul_comm]
    exact_mod_cast Complex.conj_mul' (ρ.mat g i k)
  have hsum : (∑ k, ((‖ρ.mat g i k‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    have h := ρ.mul_ax g g⁻¹ i i
    rw [mul_inv_cancel, ρ.one_ax] at h
    simp only [ite_true] at h
    rw [Finset.sum_congr rfl (fun k _ => hterm k)] at h
    exact h.symm
  have hreal : (∑ k, ‖ρ.mat g i k‖ ^ 2) = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    exact hsum
  have hle : ‖ρ.mat g i j‖ ^ 2 ≤ 1 := by
    rw [← hreal]
    exact Finset.single_le_sum
      (fun k _ => pow_nonneg (norm_nonneg _) _) (Finset.mem_univ j)
  by_contra hlt
  push_neg at hlt
  have h3 : (0 : ℝ) < (‖ρ.mat g i j‖ - 1) * (‖ρ.mat g i j‖ + 1) :=
    mul_pos (by linarith) (by
      linarith [norm_nonneg (ρ.mat g i j)])
  nlinarith [hle, h3]

/-- The trace is bounded by the dimension:
`|tr ρ g| ≤ card α`. Contrast the one-dimensional case,
where the bound is `1`. -/
theorem trace_norm_le (g : G) :
    ‖ρ.trace g‖ ≤ (Fintype.card α : ℝ) := by
  calc ‖ρ.trace g‖ ≤ ∑ i, ‖ρ.mat g i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : α, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => ρ.entry_norm_le_one g i i
    _ = (Fintype.card α : ℝ) := by simp

/-- **Trace crossing is a Gram sum over all matrix
entries**: `tr ρ (x⁻¹ * y) = ∑ (k, i), conj (ρ x k i)
* ρ y k i`. This is the matrix-coefficient replacement
for the one-dimensional crossing identity
`χ (x⁻¹ * y) = conj (χ x) * χ y`, which a single matrix
coefficient does not satisfy. -/
theorem trace_crossing_gram (x y : G) :
    ρ.trace (x⁻¹ * y)
      = hdGramKernel (fun (s : α × α) (z : G) =>
          ρ.mat z s.1 s.2) x y := by
  have hterm : ∀ i : α, ρ.mat (x⁻¹ * y) i i
      = ∑ k, (starRingEnd ℂ) (ρ.mat x k i) * ρ.mat y k i := by
    intro i
    rw [ρ.mul_ax]
    apply Finset.sum_congr rfl
    intro k _
    rw [ρ.inv_ax]
  unfold trace hdGramKernel
  rw [Finset.sum_congr rfl (fun i _ => hterm i),
    Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- The conjugate trace kernel is likewise a Gram kernel,
with conjugate matrix entries as features. -/
theorem conj_trace_crossing_gram (x y : G) :
    (starRingEnd ℂ) (ρ.trace (x⁻¹ * y))
      = hdGramKernel (fun (s : α × α) (z : G) =>
          (starRingEnd ℂ) (ρ.mat z s.1 s.2)) x y := by
  rw [ρ.trace_crossing_gram x y]
  unfold hdGramKernel
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [map_mul, RCLike.conj_conj]

end UnitaryMatrixRep

end UnitaryRep

/-! ## The exponential trace weight: series, Gram features,
transfer positivity -/

section HigherDimExp

variable {G α : Type} [Group G] [Fintype α] [DecidableEq α]

/-- The exponential feature of the trace:
`Φ (m, n) g = (tr ρ g) ^ m * (conj (tr ρ g)) ^ n`, i.e.
the `expWilsonFeature` of the trace function. -/
def hdFeature (ρ : UnitaryMatrixRep G α) (p : ℕ × ℕ) :
    G → ℂ :=
  expWilsonFeature ρ.trace p

/-- The higher-dimensional exponential Wilson weight
`exp (β * Re (tr ρ g))`, i.e. the `expWilsonWeight` of
the trace function. -/
noncomputable def hdWilsonWeight (β : ℝ)
    (ρ : UnitaryMatrixRep G α) (g : G) : ℂ :=
  expWilsonWeight β ρ.trace g

/-- Its transfer kernel `K x y = w (x⁻¹ * y)`. -/
noncomputable def hdWilsonKernel (β : ℝ)
    (ρ : UnitaryMatrixRep G α) (x y : G) : ℂ :=
  hdWilsonWeight β ρ (x⁻¹ * y)

/-- Every exponential trace feature has Gram crossing:
its crossing kernel is a finite Gram kernel, built from
the trace Gram kernel and the conjugate-trace Gram kernel
by the product / power Gram calculus. The features are
sums of products of matrix coefficients — matrix
coefficients of tensor powers of `ρ` and `ρ̄`. -/
theorem hdFeature_hasGramCrossing (ρ : UnitaryMatrixRep G α)
    (p : ℕ × ℕ) :
    HasGramCrossing (hdFeature ρ p) := by
  obtain ⟨T₁, hT₁, φ₁, hφ₁⟩ :=
    gramKernel_pow (fun (s : α × α) (z : G) =>
      ρ.mat z s.1 s.2) p.1
  obtain ⟨T₂, hT₂, φ₂, hφ₂⟩ :=
    gramKernel_pow (fun (s : α × α) (z : G) =>
      (starRingEnd ℂ) (ρ.mat z s.1 s.2)) p.2
  refine ⟨T₁ × T₂, inferInstance,
    fun q => φ₁ q.1 * φ₂ q.2, fun x y => ?_⟩
  unfold hdFeature expWilsonFeature
  rw [ρ.conj_trace_crossing_gram x y, ρ.trace_crossing_gram x y,
    hφ₁ x y, hφ₂ x y]
  exact hdGramKernel_mul φ₁ φ₂ x y

/-- The exponential series for the trace weight, in
`HasSum` form at a crossing point: the series identity of
the one-dimensional seat applied to the trace function
(it needs no unitarity and no multiplicativity of the
trace). -/
theorem hdWilsonKernel_hasSum (β : ℝ)
    (ρ : UnitaryMatrixRep G α) (x y : G) :
    HasSum (fun p : ℕ × ℕ => (expWilsonCoeff β p : ℂ)
        * hdFeature ρ p (x⁻¹ * y))
      (hdWilsonKernel β ρ x y) :=
  expWilsonWeight_hasSum β ρ.trace (x⁻¹ * y)

/-- Exact `tsum` formula for the finite-point quadratic
form of the higher-dimensional exponential transfer
kernel, every real `β`. No sign is needed for the
identity. -/
theorem hdWilsonKernel_quadForm_eq (β : ℝ)
    (ρ : UnitaryMatrixRep G α)
    {κ : Type*} [Fintype κ] (x : κ → G) (a : κ → ℂ) :
    (∑ k, ∑ l, (starRingEnd ℂ) (a k)
        * hdWilsonKernel β ρ (x k) (x l) * a l)
      = ∑' p : ℕ × ℕ, (expWilsonCoeff β p : ℂ)
          * (∑ k, ∑ l, (starRingEnd ℂ) (a k)
            * hdFeature ρ p ((x k)⁻¹ * x l) * a l) :=
  quadForm_eq_tsum_of_hasSum _ _ _
    (fun x y => hdWilsonKernel_hasSum β ρ x y) x a

/-- **Transfer positivity of the higher-dimensional
exponential Wilson kernel for `β ≥ 0`**, at every finite
point configuration. The sign input is derived
(`β ≥ 0` gives nonnegative exponential coefficients);
the crossing input is the Gram crossing of the trace
features, not a one-dimensional character identity. -/
theorem hdWilsonKernel_quadForm_nonneg {β : ℝ} (hβ : 0 ≤ β)
    (ρ : UnitaryMatrixRep G α)
    {κ : Type*} [Fintype κ] (x : κ → G) (a : κ → ℂ) :
    0 ≤ (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * hdWilsonKernel β ρ (x k) (x l) * a l).re
      ∧ (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * hdWilsonKernel β ρ (x k) (x l) * a l).im = 0 :=
  quadForm_nonneg_of_gram_expansion _ _ _
    (expWilsonCoeff_nonneg hβ)
    (fun p => hdFeature_hasGramCrossing ρ p)
    (fun x y => hdWilsonKernel_hasSum β ρ x y) x a

/-- Finite-group specialization of transfer positivity,
in the `kernelQuadForm` language of the previous seats. -/
theorem hdWilsonKernel_kernelQuadForm_nonneg [Fintype G]
    {β : ℝ} (hβ : 0 ≤ β) (ρ : UnitaryMatrixRep G α)
    (F : G → ℂ) :
    0 ≤ (kernelQuadForm (hdWilsonKernel β ρ) F).re
      ∧ (kernelQuadForm (hdWilsonKernel β ρ) F).im = 0 := by
  have h := hdWilsonKernel_quadForm_nonneg hβ ρ id F
  simpa only [kernelQuadForm, id] using h

end HigherDimExp

end ThetLogos

namespace ThetLogos

/-! ## Kills: concrete counterexamples -/

section Kills

/-- The sign character takes real values `±1`, so it is
equal to its own conjugate. -/
theorem conj_wilsonSignChar (g : Multiplicative (ZMod 2)) :
    (starRingEnd ℂ) (wilsonSignChar g) = wilsonSignChar g := by
  rcases wilsonSignChar_cases g with rfl | rfl <;>
    simp [wilsonSignChar,
      show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide]

/-- The two-dimensional representation `diag (1, sign)` of
`Multiplicative (ZMod 2)`: a genuine higher-dimensional
unitary representation whose trace is `1 + sign`. -/
def diagTwoRep :
    UnitaryMatrixRep (Multiplicative (ZMod 2)) (Fin 2) where
  mat := fun g i j =>
    if i = j then ![1, wilsonSignChar g] i else 0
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

theorem diagTwoRep_trace (g : Multiplicative (ZMod 2)) :
    diagTwoRep.trace g = 1 + wilsonSignChar g := by
  unfold UnitaryMatrixRep.trace diagTwoRep
  simp [Fin.sum_univ_two]

/-- **Kill: higher-dimensional traces are not
one-dimensional characters.** The trace of `diag (1, sign)`
takes the value `2` at the identity, so it is not a
one-dimensional unitary character, and the one-dimensional
seat cannot be applied to it. It is a sum of diagonal
matrix coefficients, and the Gram seat above is the one
that applies. -/
theorem hd_kill_trace_not_unitary_char :
    ¬ IsUnitaryChar diagTwoRep.trace := by
  intro h
  have h2 : diagTwoRep.trace 1 = 2 := by
    rw [diagTwoRep_trace]
    have hsgn : wilsonSignChar 1 = 1 := by simp [wilsonSignChar]
    rw [hsgn]
    norm_num
  rw [h.one] at h2
  norm_num at h2

theorem hdWilsonWeight_diagTwo_one (β : ℝ) :
    hdWilsonWeight β diagTwoRep 1
      = ((Real.exp (2 * β) : ℝ) : ℂ) := by
  unfold hdWilsonWeight expWilsonWeight
  rw [diagTwoRep_trace]
  have hsgn : wilsonSignChar 1 = 1 := by simp [wilsonSignChar]
  have hre : ((1 : ℂ) + 1).re = 2 := by
    simp only [Complex.add_re, Complex.one_re]
    norm_num
  rw [hsgn, hre]
  congr 1
  congr 1
  ring

theorem hdWilsonWeight_diagTwo_nontrivial (β : ℝ) :
    hdWilsonWeight β diagTwoRep (Multiplicative.ofAdd 1) = 1 := by
  unfold hdWilsonWeight expWilsonWeight
  rw [diagTwoRep_trace]
  norm_num [wilsonSignChar,
    show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide]

/-- **Kill: the coupling sign cannot be dropped in higher
dimensions.** For `diag (1, sign)` and every `β < 0`: the
exponential coefficient `c (1, 0) = β / 2` is negative,
the weight is still pointwise strictly positive, and the
transfer quadratic form on `F = (1, -1)` is exactly
`2 * exp (2 * β) - 2 < 0`, where the `2` is the trace at
the identity, i.e. the dimension. -/
theorem hd_kill_beta_neg {β : ℝ} (hβ : β < 0) :
    expWilsonCoeff β (1, 0) < 0
      ∧ (∀ g : Multiplicative (ZMod 2),
          0 < (hdWilsonWeight β diagTwoRep g).re)
      ∧ kernelQuadForm (hdWilsonKernel β diagTwoRep)
          (fun x => if x = 1 then (1 : ℂ) else -1)
        = ((2 * Real.exp (2 * β) - 2 : ℝ) : ℂ)
      ∧ (kernelQuadForm (hdWilsonKernel β diagTwoRep)
          (fun x => if x = 1 then (1 : ℂ) else -1)).re < 0 := by
  have hquad : kernelQuadForm (hdWilsonKernel β diagTwoRep)
        (fun x => if x = 1 then (1 : ℂ) else -1)
      = ((2 * Real.exp (2 * β) - 2 : ℝ) : ℂ) := by
    unfold kernelQuadForm
    simp only [wilsonSum_zmod2]
    norm_num [hdWilsonKernel, hdWilsonWeight_diagTwo_one,
      hdWilsonWeight_diagTwo_nontrivial,
      show (Multiplicative.ofAdd (1 : ZMod 2))⁻¹
        = Multiplicative.ofAdd 1 by decide,
      show Multiplicative.ofAdd (1 : ZMod 2)
        * Multiplicative.ofAdd 1 = 1 by decide]
    ring_nf
  refine ⟨by rw [expWilsonCoeff_one_zero]; linarith,
    fun g => (expWilsonWeight_pos β diagTwoRep.trace g).1,
    hquad, ?_⟩
  rw [hquad, Complex.ofReal_re]
  have hlt : Real.exp (2 * β) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- **Kill: transfer positivity gives no gap.** At
`β = 0` the higher-dimensional kernel is the constant `1`
kernel for every representation; on `diag (1, sign)` its
quadratic form vanishes on the nonzero sign observable,
so no positive coercivity constant exists. -/
theorem hd_kill_no_gap :
    ¬ ∃ ε : ℝ, 0 < ε
      ∧ ∀ F : Multiplicative (ZMod 2) → ℂ,
        ε * (∑ x, ‖F x‖ ^ 2)
          ≤ (kernelQuadForm
              (hdWilsonKernel 0 diagTwoRep) F).re := by
  rintro ⟨ε, hε, h⟩
  have h1 := h (fun x => if x = 1 then (1 : ℂ) else -1)
  have hquad : kernelQuadForm (hdWilsonKernel 0 diagTwoRep)
        (fun x => if x = 1 then (1 : ℂ) else -1) = 0 := by
    unfold kernelQuadForm
    simp only [wilsonSum_zmod2]
    norm_num [hdWilsonKernel, hdWilsonWeight,
      expWilsonWeight_zero_beta]
  rw [hquad] at h1
  simp only [Complex.zero_re, wilsonSum_zmod2] at h1
  norm_num at h1
  nlinarith

end Kills

end ThetLogos
