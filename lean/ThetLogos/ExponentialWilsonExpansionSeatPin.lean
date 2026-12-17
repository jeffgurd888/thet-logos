import ThetLogos.CompactCharacterExpansionSeatPin
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# ExponentialWilsonExpansionSeatPin — the exponential Wilson
weight `exp (β * Re χ)` as a nonnegative character series,
finite / compact one-dimensional seat, transfer positivity

**NO CLAIM. Dials 1/4, moved 0. Separate lane file: not imported
into the root, not committed, not pushed, no census change.
Zero sorry target.**

This closes, at the one-dimensional seat, the frontier named in
`WilsonCharacterExpansionSeatPin` ("passing from this polynomial
seat to the exponential weight … remains FRONTIER") and in
`CompactCharacterExpansionSeatPin` (which *assumed* a summable
nonnegative expansion and did not produce one for
`exp (β * Re tr ρ (U_p))`). Here the expansion is *derived*.

## The seat, stated exactly

`G` is a compact topological group (a finite group with its
discrete topology is the finite special case, and the
finite-point quadratic form needs no finiteness at all), and
`χ : G → ℂ` is a **continuous one-dimensional unitary
character** (`IsUnitaryChar`: multiplicative, `χ 1 = 1`,
`χ g⁻¹ = conj (χ g)`, hence `‖χ g‖ = 1`). The exponential
Wilson weight and its transfer kernel are

`w g = exp (β * Re (χ g))`,   `K x y = w (x⁻¹ * y)`,

the one-dimensional analogue of `exp (β * Re tr ρ (U_p))` with
the normalized trace `Re χ`.

## What is proved

* **Exact series, every real `β`, no unitarity needed for the
  identity**: since `β * Re z = (β/2) * z + (β/2) * conj z` in
  `ℂ`, the exponential series of the two summands multiply to

  `w g = ∑' p : ℕ × ℕ, c p * Φ p g`,

  with coefficients and features
  `c (m, n) = ((β/2) ^ m / m !) * ((β/2) ^ n / n !)`
  `          = (β/2) ^ (m + n) / (m ! * n !)`,
  `Φ (m, n) g = (χ g) ^ m * (conj (χ g)) ^ n`.
  The coefficient family is summable for every real `β`
  (absolute bound by the `|β|` family), with total mass
  `∑' p, c p = exp β`.
* **Nonnegative coefficients iff `β ≥ 0`**:
  `(∀ p, 0 ≤ c p) ↔ 0 ≤ β`. The forward direction is the
  single coefficient `c (1, 0) = β / 2`; the backward direction
  is termwise. The coupling sign is exactly the coefficient
  sign — neither weaker nor stronger.
* Each feature `Φ p` is a continuous one-dimensional unitary
  character, so `(c, Φ)` is `CompactCharData` and `w` is its
  weight, `K` its transfer kernel. Hence the **exact**
  finite-point quadratic form
  `∑ k l, conj (a k) * K (x k) (x l) * a l
     = ((∑' p, c p * ‖∑ l, Φ p (x l) * a l‖ ^ 2 : ℝ) : ℂ)`
  for every real `β`, and for **`β ≥ 0` transfer positivity**:
  the quadratic form is positive semidefinite at every finite
  point configuration, and on a finite group
  `kernelQuadForm K F` is PSD. Finite truncations of the
  series are PSD at every stage when `β ≥ 0`.
* **Finite products of plaquettes**: the product of two
  represented weights is represented (index product,
  coefficient product, feature product), so
  `exp (β₁ * Re (χ₁ g)) * exp (β₂ * Re (χ₂ g))` has PSD
  transfer kernel when `β₁, β₂ ≥ 0`; in particular `N`
  identical plaquettes, `w ^ N = exp ((N * β) * Re χ)`, are
  PSD when `β ≥ 0`.
* The weight is strictly positive pointwise for every real
  `β`, continuous, a class function, inversion invariant,
  `w 1 = exp β`, `w = 1` at `β = 0`, `β ↦ -β` reciprocates
  it, and `exp (-|β|) ≤ w g ≤ exp |β|` from `|Re (χ g)| ≤ 1`.

## Kills, on the face

* **Beta-sign kill (load-bearing)**: on
  `G = Multiplicative (ZMod 2)` with the sign character, for
  **every** `β < 0` the coefficient `c (1, 0) = β / 2` is
  negative, the weight is still pointwise strictly positive,
  and the transfer quadratic form on `F = (1, -1)` is exactly
  `2 * exp β - 2 * exp (-β) < 0` (at `β = -log 2`: exactly
  `-3`). Pointwise positivity of the exponential weight does
  **not** imply transfer positivity; `β ≥ 0` is essential,
  and by the iff above it is exactly the coefficient sign.
* **Duplicate-feature kill**: `Φ (m + 1, n + 1) = Φ (m, n)`
  because `χ g * conj (χ g) = 1`. The features are not
  orthonormal and the coefficients are not intrinsic;
  grouping by `m - n` (the irreducible characters of the
  abelianization) is a further step not taken here, and
  coefficient extraction needs that extra input, exactly as
  in the polynomial seat.
* **No-gap kill**: at `β = 0` the kernel is the constant `1`
  kernel and its quadratic form vanishes on the nonzero sign
  observable. Transfer positivity here gives no coercivity
  constant and no spectral gap.
* **Unitarity kill**: for the constant `χ = 2` (not unitary)
  the crossing identity `Φ (x⁻¹ * y) = conj (Φ x) * Φ y`
  already fails (`2 ≠ 4`), so the Gram identification — not
  the series identity, which needs no unitarity — is where
  unitarity is consumed.

## Fence / frontier

One-dimensional characters only: `χ` factors through the
abelianization, so this is **not** `exp (β * Re tr ρ (U_p))`
for a higher-dimensional representation `ρ` of a nonabelian
compact gauge group, not an irreducible-character (Peter–Weyl)
decomposition — the features repeat and are not grouped by
irreducible label — and not Haar-`L²` transfer-operator
theory. The positivity proved is finite-point / finite-group
kernel positivity of the crossing kernel of one (or finitely
many, by product) one-dimensional plaquette factor(s). The
full lattice assembly — many plaquettes with shared links,
reflection positivity across a plane for the interacting
measure, continuum limit, Osterwalder–Schrader reconstruction,
Yang–Mills mass gap — remains FRONTIER, none claimed or
implied.
-/

namespace ThetLogos

open Finset
open scoped Nat

section ExpWilsonSeries

variable {G : Type*} [Group G]

/-- Series coefficient of the exponential Wilson weight:
`c (m, n) = ((β/2) ^ m / m !) * ((β/2) ^ n / n !)`. -/
noncomputable def expWilsonCoeff (β : ℝ) (p : ℕ × ℕ) : ℝ :=
  ((β / 2) ^ p.1 / p.1 !) * ((β / 2) ^ p.2 / p.2 !)

/-- Series feature: `Φ (m, n) g = (χ g) ^ m * (conj (χ g)) ^ n`. -/
def expWilsonFeature (χ : G → ℂ) (p : ℕ × ℕ) (g : G) : ℂ :=
  (χ g) ^ p.1 * ((starRingEnd ℂ) (χ g)) ^ p.2

/-- The exponential Wilson weight `exp (β * Re (χ g))`, as a
complex number via the real cast. -/
noncomputable def expWilsonWeight (β : ℝ) (χ : G → ℂ) (g : G) : ℂ :=
  ((Real.exp (β * (χ g).re) : ℝ) : ℂ)

/-- The transfer (crossing) kernel `K x y = w (x⁻¹ * y)`. -/
noncomputable def expWilsonKernel (β : ℝ) (χ : G → ℂ) (x y : G) : ℂ :=
  expWilsonWeight β χ (x⁻¹ * y)

/-! ## Coefficients: closed form, sign, summability -/

/-- Closed form of the coefficient:
`c (m, n) = (β/2) ^ (m + n) / (m ! * n !)`. -/
theorem expWilsonCoeff_eq (β : ℝ) (p : ℕ × ℕ) :
    expWilsonCoeff β p
      = (β / 2) ^ (p.1 + p.2) / (p.1 ! * p.2 ! : ℕ) := by
  unfold expWilsonCoeff
  rw [pow_add, Nat.cast_mul]
  ring

theorem expWilsonCoeff_zero_zero (β : ℝ) :
    expWilsonCoeff β (0, 0) = 1 := by
  simp [expWilsonCoeff]

theorem expWilsonCoeff_one_zero (β : ℝ) :
    expWilsonCoeff β (1, 0) = β / 2 := by
  simp [expWilsonCoeff]

theorem expWilsonCoeff_zero_one (β : ℝ) :
    expWilsonCoeff β (0, 1) = β / 2 := by
  simp [expWilsonCoeff]

theorem expWilsonCoeff_one_one (β : ℝ) :
    expWilsonCoeff β (1, 1) = (β / 2) ^ 2 := by
  simp [expWilsonCoeff, sq]

/-- **Nonnegative coefficients from `β ≥ 0`**, termwise. -/
theorem expWilsonCoeff_nonneg {β : ℝ} (hβ : 0 ≤ β) (p : ℕ × ℕ) :
    0 ≤ expWilsonCoeff β p := by
  unfold expWilsonCoeff
  apply mul_nonneg <;>
    exact div_nonneg (pow_nonneg (by linarith) _)
      (Nat.cast_nonneg _)

/-- **The coefficient sign is exactly the coupling sign**:
all coefficients are nonnegative iff `β ≥ 0`. The single
coefficient `c (1, 0) = β / 2` already forces the sign. -/
theorem expWilsonCoeff_nonneg_iff (β : ℝ) :
    (∀ p : ℕ × ℕ, 0 ≤ expWilsonCoeff β p) ↔ 0 ≤ β := by
  constructor
  · intro h
    have h10 := h (1, 0)
    rw [expWilsonCoeff_one_zero] at h10
    linarith
  · intro hβ p
    exact expWilsonCoeff_nonneg hβ p

/-- The `|β|` coefficient family is summable: product of two
nonnegative exponential series. -/
theorem expWilsonCoeff_abs_summable (β : ℝ) :
    Summable (expWilsonCoeff |β|) := by
  have hfac : ∀ n : ℕ, 0 ≤ (|β| / 2) ^ n / n ! := fun n =>
    div_nonneg (pow_nonneg (by positivity) _) (Nat.cast_nonneg _)
  exact (Real.summable_pow_div_factorial (|β| / 2)).mul_of_nonneg
    (Real.summable_pow_div_factorial (|β| / 2))
    (fun n => hfac n) (fun n => hfac n)

/-- **Coefficient summability for every real `β`**, by the
`|β|` bound. No sign hypothesis. -/
theorem expWilsonCoeff_summable (β : ℝ) :
    Summable (expWilsonCoeff β) := by
  apply Summable.of_norm_bounded (expWilsonCoeff_abs_summable β)
  intro p
  unfold expWilsonCoeff
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_div, abs_pow,
    abs_pow, Nat.abs_cast, Nat.abs_cast]
  have h1 : |β / 2| = |β| / 2 := by
    rw [abs_div]
    norm_num
  rw [h1]

/-- Total coefficient mass: `∑' p, c p = exp β`, every real
`β`. (At the identity this is `w 1 = exp β`.) -/
theorem expWilsonCoeff_tsum (β : ℝ) :
    ∑' p : ℕ × ℕ, expWilsonCoeff β p = Real.exp β := by
  have hsum : HasSum (fun n : ℕ => (β / 2) ^ n / n !)
      (Real.exp (β / 2)) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (β / 2 : ℝ)
    rwa [← Real.exp_eq_exp_ℝ] at h
  have hprod := hsum.mul hsum (expWilsonCoeff_summable β)
  have h2 : Real.exp (β / 2) * Real.exp (β / 2) = Real.exp β := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h2] at hprod
  exact hprod.tsum_eq

/-! ## Features are unitary characters -/

theorem expWilsonFeature_one {χ : G → ℂ} (hχ : IsUnitaryChar χ)
    (p : ℕ × ℕ) :
    expWilsonFeature χ p 1 = 1 := by
  simp [expWilsonFeature, hχ.one]

theorem expWilsonFeature_mul {χ : G → ℂ} (hχ : IsUnitaryChar χ)
    (p : ℕ × ℕ) (a b : G) :
    expWilsonFeature χ p (a * b)
      = expWilsonFeature χ p a * expWilsonFeature χ p b := by
  unfold expWilsonFeature
  rw [hχ.mul a b, map_mul, mul_pow, mul_pow]
  ring

theorem expWilsonFeature_inv {χ : G → ℂ} (hχ : IsUnitaryChar χ)
    (p : ℕ × ℕ) (g : G) :
    expWilsonFeature χ p g⁻¹
      = (starRingEnd ℂ) (expWilsonFeature χ p g) := by
  unfold expWilsonFeature
  rw [hχ.inv g, map_mul, map_pow, map_pow, RCLike.conj_conj]

/-- Each series feature is a one-dimensional unitary
character. -/
theorem expWilsonFeature_isUnitaryChar {χ : G → ℂ}
    (hχ : IsUnitaryChar χ) (p : ℕ × ℕ) :
    IsUnitaryChar (expWilsonFeature χ p) :=
  ⟨expWilsonFeature_one hχ p, expWilsonFeature_mul hχ p,
    expWilsonFeature_inv hχ p⟩

/-- **Duplicate features**: `Φ (m + 1, n + 1) = Φ (m, n)`,
because `χ g * conj (χ g) = 1`. The features repeat; they are
not an orthonormal irreducible family and the coefficients
are not intrinsic without grouping. -/
theorem expWilsonFeature_succ_succ {χ : G → ℂ}
    (hχ : IsUnitaryChar χ) (m n : ℕ) :
    expWilsonFeature χ (m + 1, n + 1) = expWilsonFeature χ (m, n) := by
  funext g
  unfold expWilsonFeature
  simp only [pow_succ]
  have h := hχ.mul_conj g
  calc (χ g) ^ m * χ g
        * (((starRingEnd ℂ) (χ g)) ^ n * (starRingEnd ℂ) (χ g))
      = ((χ g) ^ m * ((starRingEnd ℂ) (χ g)) ^ n)
          * (χ g * (starRingEnd ℂ) (χ g)) := by ring
    _ = (χ g) ^ m * ((starRingEnd ℂ) (χ g)) ^ n := by
          rw [h, mul_one]

/-! ## The series identity -/

omit [Group G] in
/-- One series term as a product of two exponential-series
terms. Pure algebra. -/
theorem expWilson_term_eq (β : ℝ) (χ : G → ℂ) (g : G) (p : ℕ × ℕ) :
    (expWilsonCoeff β p : ℂ) * expWilsonFeature χ p g
      = ((((β / 2 : ℝ) : ℂ) * χ g) ^ p.1 / p.1 !)
        * ((((β / 2 : ℝ) : ℂ) * (starRingEnd ℂ) (χ g)) ^ p.2
            / p.2 !) := by
  unfold expWilsonCoeff expWilsonFeature
  push_cast
  rw [mul_pow, mul_pow]
  ring

/-- Norm summability of one complex exponential series. -/
theorem summable_norm_pow_div_factorial_complex (w : ℂ) :
    Summable fun n : ℕ => ‖w ^ n / (n ! : ℂ)‖ := by
  have heq : (fun n : ℕ => ‖w ^ n / (n ! : ℂ)‖)
      = fun n : ℕ => ‖w‖ ^ n / (n ! : ℝ) := by
    funext n
    rw [norm_div, norm_pow, norm_natCast]
  rw [heq]
  exact Real.summable_pow_div_factorial ‖w‖

omit [Group G] in
/-- Absolute summability of the series terms at every point,
every real `β`, no unitarity: product of two exponential
series. -/
theorem expWilson_summable_term (β : ℝ) (χ : G → ℂ) (g : G) :
    Summable fun p : ℕ × ℕ => (expWilsonCoeff β p : ℂ)
      * expWilsonFeature χ p g := by
  have hsumm : Summable (fun p : ℕ × ℕ =>
      ((((β / 2 : ℝ) : ℂ) * χ g) ^ p.1 / (p.1 ! : ℂ))
        * ((((β / 2 : ℝ) : ℂ) * (starRingEnd ℂ) (χ g)) ^ p.2
            / (p.2 ! : ℂ))) :=
    summable_mul_of_summable_norm
      (f := fun m : ℕ => (((β / 2 : ℝ) : ℂ) * χ g) ^ m / (m ! : ℂ))
      (g := fun n : ℕ => (((β / 2 : ℝ) : ℂ)
        * (starRingEnd ℂ) (χ g)) ^ n / (n ! : ℂ))
      (summable_norm_pow_div_factorial_complex _)
      (summable_norm_pow_div_factorial_complex _)
  exact (summable_congr (expWilson_term_eq β χ g)).mpr hsumm

omit [Group G] in
/-- **Exact character series for the exponential Wilson
weight**, for every real `β` and every `χ` whatsoever:
unitarity is not used for the identity, only
`β * Re z = (β/2) * z + (β/2) * conj z` and the product of
the two exponential series. Unitarity is consumed later, at
the Gram / transfer step. -/
theorem expWilsonWeight_eq_tsum (β : ℝ) (χ : G → ℂ) (g : G) :
    expWilsonWeight β χ g
      = ∑' p : ℕ × ℕ, (expWilsonCoeff β p : ℂ)
          * expWilsonFeature χ p g := by
  have hsum1 : HasSum
      (fun m : ℕ => ((((β / 2 : ℝ) : ℂ) * χ g) ^ m / (m ! : ℂ)))
      (Complex.exp (((β / 2 : ℝ) : ℂ) * χ g)) := by
    have h := NormedSpace.expSeries_div_hasSum_exp
      (((β / 2 : ℝ) : ℂ) * χ g)
    rwa [← Complex.exp_eq_exp_ℂ] at h
  have hsum2 : HasSum
      (fun n : ℕ => ((((β / 2 : ℝ) : ℂ)
          * (starRingEnd ℂ) (χ g)) ^ n / (n ! : ℂ)))
      (Complex.exp (((β / 2 : ℝ) : ℂ)
        * (starRingEnd ℂ) (χ g))) := by
    have h := NormedSpace.expSeries_div_hasSum_exp
      (((β / 2 : ℝ) : ℂ) * (starRingEnd ℂ) (χ g))
    rwa [← Complex.exp_eq_exp_ℂ] at h
  have hsumm : Summable (fun p : ℕ × ℕ =>
      ((((β / 2 : ℝ) : ℂ) * χ g) ^ p.1 / (p.1 ! : ℂ))
        * ((((β / 2 : ℝ) : ℂ) * (starRingEnd ℂ) (χ g)) ^ p.2
            / (p.2 ! : ℂ))) :=
    summable_mul_of_summable_norm
      (f := fun m : ℕ => (((β / 2 : ℝ) : ℂ) * χ g) ^ m / (m ! : ℂ))
      (g := fun n : ℕ => (((β / 2 : ℝ) : ℂ)
        * (starRingEnd ℂ) (χ g)) ^ n / (n ! : ℂ))
      (summable_norm_pow_div_factorial_complex _)
      (summable_norm_pow_div_factorial_complex _)
  have hprod := hsum1.mul hsum2 hsumm
  rw [tsum_congr (expWilson_term_eq β χ g), hprod.tsum_eq,
    ← Complex.exp_add]
  have harg : ((β / 2 : ℝ) : ℂ) * χ g
        + ((β / 2 : ℝ) : ℂ) * (starRingEnd ℂ) (χ g)
      = ((β * (χ g).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp; ring
  rw [harg, ← Complex.ofReal_exp]
  rfl

omit [Group G] in
/-- HasSum form of the series identity. -/
theorem expWilsonWeight_hasSum (β : ℝ) (χ : G → ℂ) (g : G) :
    HasSum (fun p : ℕ × ℕ => (expWilsonCoeff β p : ℂ)
        * expWilsonFeature χ p g)
      (expWilsonWeight β χ g) := by
  rw [expWilsonWeight_eq_tsum]
  exact (expWilson_summable_term β χ g).hasSum

/-! ## The weight itself: sign, invariance, bounds -/

/-- Unitarity in norm form. -/
theorem IsUnitaryChar.norm_eq_one {χ : G → ℂ} (hχ : IsUnitaryChar χ)
    (g : G) :
    ‖χ g‖ = 1 := by
  have h := hχ.mul_conj g
  have h2 : ‖χ g‖ ^ 2 = 1 := by
    have := congrArg Norm.norm h
    simp only [norm_mul, Complex.norm_conj, norm_one] at this
    rw [← this, sq]
  rcases sq_eq_one_iff.mp h2 with h1 | h1
  · exact h1
  · have := norm_nonneg (χ g)
    linarith

omit [Group G] in
/-- Pointwise strict positivity, every real `β`: the weight
is a real exponential. Contrast the beta-sign kill — this
does not give transfer positivity. -/
theorem expWilsonWeight_pos (β : ℝ) (χ : G → ℂ) (g : G) :
    0 < (expWilsonWeight β χ g).re
      ∧ (expWilsonWeight β χ g).im = 0 := by
  unfold expWilsonWeight
  exact ⟨by rw [Complex.ofReal_re]; exact Real.exp_pos _,
    Complex.ofReal_im _⟩

/-- Normalization at the identity: `w 1 = exp β`. -/
theorem expWilsonWeight_one (β : ℝ) {χ : G → ℂ}
    (hχ : IsUnitaryChar χ) :
    expWilsonWeight β χ 1 = ((Real.exp β : ℝ) : ℂ) := by
  unfold expWilsonWeight
  rw [hχ.one]
  simp

omit [Group G] in
/-- At zero coupling the weight is identically `1`. -/
theorem expWilsonWeight_zero_beta (χ : G → ℂ) (g : G) :
    expWilsonWeight 0 χ g = 1 := by
  simp [expWilsonWeight]

omit [Group G] in
/-- Flipping the coupling sign reciprocates the weight. -/
theorem expWilsonWeight_neg_beta (β : ℝ) (χ : G → ℂ) (g : G) :
    expWilsonWeight (-β) χ g = (expWilsonWeight β χ g)⁻¹ := by
  unfold expWilsonWeight
  rw [show -β * (χ g).re = -(β * (χ g).re) by ring, Real.exp_neg]
  push_cast
  rfl

/-- Inversion invariance. -/
theorem expWilsonWeight_inv (β : ℝ) {χ : G → ℂ}
    (hχ : IsUnitaryChar χ) (g : G) :
    expWilsonWeight β χ g⁻¹ = expWilsonWeight β χ g := by
  unfold expWilsonWeight
  rw [hχ.inv g]
  simp

/-- Conjugation (gauge) invariance: the weight is a class
function. -/
theorem expWilsonWeight_conj (β : ℝ) {χ : G → ℂ}
    (hχ : IsUnitaryChar χ) (a g : G) :
    expWilsonWeight β χ (a * g * a⁻¹) = expWilsonWeight β χ g := by
  unfold expWilsonWeight
  rw [hχ.conj a g]

/-- Two-sided bound from `|Re (χ g)| ≤ 1`:
`exp (-|β|) ≤ w g ≤ exp |β|` (real part; imaginary part
zero). -/
theorem expWilsonWeight_re_mem (β : ℝ) {χ : G → ℂ}
    (hχ : IsUnitaryChar χ) (g : G) :
    Real.exp (-|β|) ≤ (expWilsonWeight β χ g).re
      ∧ (expWilsonWeight β χ g).re ≤ Real.exp |β| := by
  have hre : |(χ g).re| ≤ 1 := by
    calc |(χ g).re| ≤ ‖χ g‖ := Complex.abs_re_le_norm _
      _ = 1 := hχ.norm_eq_one g
  have hle : β * (χ g).re ≤ |β| := by
    calc β * (χ g).re ≤ |β * (χ g).re| := le_abs_self _
      _ = |β| * |(χ g).re| := abs_mul β _
      _ ≤ |β| * 1 :=
          mul_le_mul_of_nonneg_left hre (abs_nonneg β)
      _ = |β| := mul_one _
  have habs : |β * (χ g).re| ≤ |β| := by
    calc |β * (χ g).re| = |β| * |(χ g).re| := abs_mul β _
      _ ≤ |β| * 1 :=
          mul_le_mul_of_nonneg_left hre (abs_nonneg β)
      _ = |β| := mul_one _
  have hge : -|β| ≤ β * (χ g).re := (abs_le.mp habs).1
  unfold expWilsonWeight
  rw [Complex.ofReal_re]
  exact ⟨Real.exp_le_exp.mpr hge, Real.exp_le_exp.mpr hle⟩

omit [Group G] in
/-- `N` identical plaquettes: `w ^ N = exp ((N * β) * Re χ)`. -/
theorem expWilsonWeight_pow (β : ℝ) (χ : G → ℂ) (g : G) (N : ℕ) :
    (expWilsonWeight β χ g) ^ N
      = expWilsonWeight (N * β) χ g := by
  unfold expWilsonWeight
  rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
  congr 2
  ring

omit [Group G] in
/-- Continuity of the weight from continuity of `χ`. -/
theorem expWilsonWeight_continuous [TopologicalSpace G] (β : ℝ)
    {χ : G → ℂ}
    (hcont : Continuous χ) :
    Continuous (expWilsonWeight β χ) := by
  unfold expWilsonWeight
  exact Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_re.comp hcont)))

/-- Constant diagonal of the transfer kernel. -/
theorem expWilsonKernel_diag (β : ℝ) {χ : G → ℂ}
    (hχ : IsUnitaryChar χ) (x : G) :
    expWilsonKernel β χ x x = ((Real.exp β : ℝ) : ℂ) := by
  unfold expWilsonKernel
  rw [inv_mul_cancel, expWilsonWeight_one β hχ]

/-- The transfer kernel is Hermitian, every real `β`. -/
theorem expWilsonKernel_hermitian (β : ℝ) {χ : G → ℂ}
    (hχ : IsUnitaryChar χ) (x y : G) :
    (starRingEnd ℂ) (expWilsonKernel β χ x y)
      = expWilsonKernel β χ y x := by
  have h2 : (χ (y⁻¹ * x)).re = (χ (x⁻¹ * y)).re := by
    have h3 : y⁻¹ * x = (x⁻¹ * y)⁻¹ := by group
    rw [h3, hχ.inv (x⁻¹ * y)]
    simp
  unfold expWilsonKernel expWilsonWeight
  rw [h2, Complex.conj_ofReal]

end ExpWilsonSeries

/-! ## Compact / finite seat: the data, and transfer positivity -/

section ExpWilsonCompact

variable {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- The exponential Wilson expansion as `CompactCharData`:
the abstract hypotheses of `CompactCharacterExpansionSeatPin`
are here *derived* — summable coefficients, continuous
unitary features — for every real `β`. The sign hypothesis
is separate, and is exactly `β ≥ 0`
(`expWilsonCoeff_nonneg_iff`). -/
noncomputable def expWilsonData (β : ℝ) (χ : G → ℂ)
    (hχ : IsUnitaryChar χ) (hcont : Continuous χ) :
    CompactCharData G (ℕ × ℕ) where
  coeff := expWilsonCoeff β
  feature := expWilsonFeature χ
  coeff_summable := expWilsonCoeff_summable β
  feature_char := expWilsonFeature_isUnitaryChar hχ
  feature_continuous := fun p => by
    unfold expWilsonFeature
    exact (hcont.pow p.1).mul
      ((Complex.continuous_conj.comp hcont).pow p.2)

/-- The data's weight is the exponential Wilson weight. -/
theorem expWilsonData_weight (β : ℝ) (χ : G → ℂ)
    (hχ : IsUnitaryChar χ) (hcont : Continuous χ) (g : G) :
    (expWilsonData β χ hχ hcont).weight g
      = expWilsonWeight β χ g :=
  (expWilsonWeight_eq_tsum β χ g).symm

/-- The data's transfer kernel is the exponential Wilson
transfer kernel. -/
theorem expWilsonData_transferKernel (β : ℝ) (χ : G → ℂ)
    (hχ : IsUnitaryChar χ) (hcont : Continuous χ) :
    (expWilsonData β χ hχ hcont).transferKernel
      = expWilsonKernel β χ := by
  funext x y
  unfold CompactCharData.transferKernel expWilsonKernel
  rw [expWilsonData_weight]

/-- **Exact finite-point quadratic form**, every real `β`:
the coefficient-weighted sum of squared feature pairings.
No sign hypothesis is needed for the identity. -/
theorem expWilsonKernel_quadForm_finite_eq (β : ℝ) (χ : G → ℂ)
    (hχ : IsUnitaryChar χ) (hcont : Continuous χ)
    {κ : Type*} [Fintype κ] (x : κ → G) (a : κ → ℂ) :
    (∑ k, ∑ l, (starRingEnd ℂ) (a k)
        * expWilsonKernel β χ (x k) (x l) * a l)
      = ((∑' p : ℕ × ℕ, expWilsonCoeff β p
          * ‖∑ l, expWilsonFeature χ p (x l) * a l‖ ^ 2 : ℝ) : ℂ) := by
  have h := (expWilsonData β χ hχ hcont).quadForm_finite_eq x a
  rwa [expWilsonData_transferKernel] at h

/-- **Transfer positivity of the exponential Wilson kernel
for `β ≥ 0`**, at every finite point configuration on a
compact group (in particular every finite group). The sign
input is derived: `β ≥ 0` gives nonnegative coefficients
termwise. -/
theorem expWilsonKernel_quadForm_finite_nonneg {β : ℝ}
    (hβ : 0 ≤ β) (χ : G → ℂ)
    (hχ : IsUnitaryChar χ) (hcont : Continuous χ)
    {κ : Type*} [Fintype κ] (x : κ → G) (a : κ → ℂ) :
    0 ≤ (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * expWilsonKernel β χ (x k) (x l) * a l).re
      ∧ (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * expWilsonKernel β χ (x k) (x l) * a l).im = 0 := by
  have h := (expWilsonData β χ hχ hcont).quadForm_finite_nonneg
    (expWilsonCoeff_nonneg hβ) x a
  rwa [expWilsonData_transferKernel] at h

/-- Finite truncations of the series are PSD at every stage
when `β ≥ 0`: positivity does not wait for the limit. -/
theorem expWilson_partialKernel_quadForm_finite_nonneg {β : ℝ}
    (hβ : 0 ≤ β) (χ : G → ℂ)
    (hχ : IsUnitaryChar χ) (hcont : Continuous χ)
    (s : Finset (ℕ × ℕ))
    {κ : Type*} [Fintype κ] (x : κ → G) (a : κ → ℂ) :
    0 ≤ (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * (∑ p ∈ s, (expWilsonCoeff β p : ℂ)
              * (starRingEnd ℂ) (expWilsonFeature χ p (x k))
              * expWilsonFeature χ p (x l)) * a l).re
      ∧ (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * (∑ p ∈ s, (expWilsonCoeff β p : ℂ)
              * (starRingEnd ℂ) (expWilsonFeature χ p (x k))
              * expWilsonFeature χ p (x l)) * a l).im = 0 :=
  (expWilsonData β χ hχ hcont).partialKernel_quadForm_finite_nonneg
    (expWilsonCoeff_nonneg hβ) s x a

/-- Finite-group specialization: exact quadratic form in
the `kernelQuadForm` language of the previous seats. -/
theorem expWilsonKernel_kernelQuadForm_eq [Fintype G] (β : ℝ)
    (χ : G → ℂ) (hχ : IsUnitaryChar χ) (hcont : Continuous χ)
    (F : G → ℂ) :
    kernelQuadForm (expWilsonKernel β χ) F
      = ((∑' p : ℕ × ℕ, expWilsonCoeff β p
          * ‖∑ y, expWilsonFeature χ p y * F y‖ ^ 2 : ℝ) : ℂ) := by
  have h := (expWilsonData β χ hχ hcont).kernelQuadForm_eq F
  rwa [expWilsonData_transferKernel] at h

/-- Finite-group specialization of transfer positivity. -/
theorem expWilsonKernel_kernelQuadForm_nonneg [Fintype G]
    {β : ℝ} (hβ : 0 ≤ β) (χ : G → ℂ)
    (hχ : IsUnitaryChar χ) (hcont : Continuous χ) (F : G → ℂ) :
    0 ≤ (kernelQuadForm (expWilsonKernel β χ) F).re
      ∧ (kernelQuadForm (expWilsonKernel β χ) F).im = 0 := by
  have h := (expWilsonData β χ hχ hcont).kernelQuadForm_nonneg
    (expWilsonCoeff_nonneg hβ) F
  rwa [expWilsonData_transferKernel] at h

/-- `N` identical plaquettes are transfer positive when
`β ≥ 0`, via `w ^ N = exp ((N * β) * Re χ)` and `N * β ≥ 0`. -/
theorem expWilsonKernel_pow_quadForm_finite_nonneg {β : ℝ}
    (hβ : 0 ≤ β) (χ : G → ℂ)
    (hχ : IsUnitaryChar χ) (hcont : Continuous χ) (N : ℕ)
    {κ : Type*} [Fintype κ] (x : κ → G) (a : κ → ℂ) :
    0 ≤ (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * (expWilsonWeight β χ ((x k)⁻¹ * x l)) ^ N * a l).re
      ∧ (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * (expWilsonWeight β χ ((x k)⁻¹ * x l)) ^ N * a l).im
        = 0 := by
  have h := expWilsonKernel_quadForm_finite_nonneg
    (β := N * β) (mul_nonneg (Nat.cast_nonneg N) hβ) χ hχ hcont x a
  simpa only [expWilsonKernel, expWilsonWeight_pow] using h

end ExpWilsonCompact

/-! ## Finite products of represented weights -/

section ProductData

variable {G ι κ : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- Product of two one-dimensional unitary characters. -/
theorem isUnitaryChar_mul_fun {u v : G → ℂ}
    (hu : IsUnitaryChar u) (hv : IsUnitaryChar v) :
    IsUnitaryChar (fun g => u g * v g) := by
  refine ⟨by show u 1 * v 1 = 1; rw [hu.one, hv.one, mul_one], ?_, ?_⟩
  · intro a b
    show u (a * b) * v (a * b) = (u a * v a) * (u b * v b)
    rw [hu.mul a b, hv.mul a b]
    ring
  · intro g
    show u g⁻¹ * v g⁻¹ = (starRingEnd ℂ) (u g * v g)
    rw [hu.inv g, hv.inv g, map_mul]

/-- Norm summability of represented-weight terms. -/
theorem CompactCharData.summable_norm_term
    (E : CompactCharData G ι) (g : G) :
    Summable fun i => ‖(E.coeff i : ℂ) * E.feature i g‖ := by
  apply Summable.of_norm_bounded E.coeff_summable.abs
  intro i
  simp [E.feature_norm i g, Real.norm_eq_abs]

/-- Product of two represented weights: index product,
coefficient product, feature product. This is the finite
plaquette-product step. -/
noncomputable def CompactCharData.mul
    (E : CompactCharData G ι) (F : CompactCharData G κ) :
    CompactCharData G (ι × κ) where
  coeff := fun p => E.coeff p.1 * F.coeff p.2
  feature := fun p g => E.feature p.1 g * F.feature p.2 g
  coeff_summable :=
    summable_mul_of_summable_norm
      (f := E.coeff) (g := F.coeff)
      (by simpa [Real.norm_eq_abs] using E.coeff_summable.abs)
      (by simpa [Real.norm_eq_abs] using F.coeff_summable.abs)
  feature_char := fun p =>
    isUnitaryChar_mul_fun (E.feature_char p.1) (F.feature_char p.2)
  feature_continuous := fun p =>
    (E.feature_continuous p.1).mul (F.feature_continuous p.2)

/-- The product data's weight is the product of the weights. -/
theorem CompactCharData.mul_weight
    (E : CompactCharData G ι) (F : CompactCharData G κ) (g : G) :
    (E.mul F).weight g = E.weight g * F.weight g := by
  have hterm : ∀ p : ι × κ,
      ((E.coeff p.1 * F.coeff p.2 : ℝ) : ℂ)
          * (E.feature p.1 g * F.feature p.2 g)
        = ((E.coeff p.1 : ℂ) * E.feature p.1 g)
          * ((F.coeff p.2 : ℂ) * F.feature p.2 g) := by
    intro p
    push_cast
    ring
  unfold CompactCharData.weight CompactCharData.mul
  simp only
  rw [tsum_congr hterm]
  exact (tsum_mul_tsum_of_summable_norm
    (f := fun i => (E.coeff i : ℂ) * E.feature i g)
    (g := fun j => (F.coeff j : ℂ) * F.feature j g)
    (E.summable_norm_term g) (F.summable_norm_term g)).symm

/-- Product of two represented weights with nonnegative
coefficients has PSD transfer kernel at every finite point
configuration. -/
theorem CompactCharData.mul_quadForm_finite_nonneg
    (E : CompactCharData G ι) (F : CompactCharData G κ)
    (hE : ∀ i, 0 ≤ E.coeff i) (hF : ∀ j, 0 ≤ F.coeff j)
    {ν : Type*} [Fintype ν] (x : ν → G) (a : ν → ℂ) :
    0 ≤ (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * (E.weight ((x k)⁻¹ * x l)
            * F.weight ((x k)⁻¹ * x l)) * a l).re
      ∧ (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * (E.weight ((x k)⁻¹ * x l)
            * F.weight ((x k)⁻¹ * x l)) * a l).im = 0 := by
  have h := (E.mul F).quadForm_finite_nonneg
    (fun p => mul_nonneg (hE p.1) (hF p.2)) x a
  simpa only [CompactCharData.transferKernel,
    CompactCharData.mul_weight] using h

/-- **Two exponential plaquette factors**: for
`β₁, β₂ ≥ 0` the product weight
`exp (β₁ * Re (χ₁ g)) * exp (β₂ * Re (χ₂ g))` has PSD
transfer kernel. Iterating gives any finite plaquette
product at this seat. -/
theorem expWilson_mul_quadForm_finite_nonneg
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (χ₁ χ₂ : G → ℂ)
    (hχ₁ : IsUnitaryChar χ₁) (hχ₂ : IsUnitaryChar χ₂)
    (hc₁ : Continuous χ₁) (hc₂ : Continuous χ₂)
    {ν : Type*} [Fintype ν] (x : ν → G) (a : ν → ℂ) :
    0 ≤ (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * (expWilsonWeight β₁ χ₁ ((x k)⁻¹ * x l)
            * expWilsonWeight β₂ χ₂ ((x k)⁻¹ * x l)) * a l).re
      ∧ (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * (expWilsonWeight β₁ χ₁ ((x k)⁻¹ * x l)
            * expWilsonWeight β₂ χ₂ ((x k)⁻¹ * x l)) * a l).im
        = 0 := by
  have h := CompactCharData.mul_quadForm_finite_nonneg
    (expWilsonData β₁ χ₁ hχ₁ hc₁) (expWilsonData β₂ χ₂ hχ₂ hc₂)
    (expWilsonCoeff_nonneg hβ₁) (expWilsonCoeff_nonneg hβ₂) x a
  simpa only [expWilsonData_weight] using h

end ProductData

/-! ## Kills: concrete counterexamples -/

section Kills

/-- **Kill: the beta sign cannot be dropped.** Sign
character, every `β < 0`: the coefficient `c (1, 0) = β / 2`
is negative, the weight is still pointwise strictly
positive, and the transfer quadratic form on `F = (1, -1)`
is exactly `2 * exp β - 2 * exp (-β) < 0`. Pointwise
positivity does not imply transfer positivity; `β ≥ 0` is
essential, and it is exactly the coefficient sign
(`expWilsonCoeff_nonneg_iff`). -/
theorem expWilson_kill_beta_neg {β : ℝ} (hβ : β < 0) :
    expWilsonCoeff β (1, 0) < 0
      ∧ (∀ g : Multiplicative (ZMod 2),
          0 < (expWilsonWeight β wilsonSignChar g).re)
      ∧ kernelQuadForm (expWilsonKernel β wilsonSignChar)
          (fun x => if x = 1 then (1 : ℂ) else -1)
        = ((2 * Real.exp β - 2 * Real.exp (-β) : ℝ) : ℂ)
      ∧ (kernelQuadForm (expWilsonKernel β wilsonSignChar)
          (fun x => if x = 1 then (1 : ℂ) else -1)).re < 0 := by
  have hquad : kernelQuadForm (expWilsonKernel β wilsonSignChar)
        (fun x => if x = 1 then (1 : ℂ) else -1)
      = ((2 * Real.exp β - 2 * Real.exp (-β) : ℝ) : ℂ) := by
    unfold kernelQuadForm
    simp only [wilsonSum_zmod2]
    norm_num [expWilsonKernel, expWilsonWeight, wilsonSignChar,
      show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide,
      show (Multiplicative.ofAdd (1 : ZMod 2))⁻¹
        = Multiplicative.ofAdd 1 by decide,
      show Multiplicative.ofAdd (1 : ZMod 2)
        * Multiplicative.ofAdd 1 = 1 by decide]
    ring_nf
  refine ⟨by rw [expWilsonCoeff_one_zero]; linarith,
    fun g => (expWilsonWeight_pos β wilsonSignChar g).1,
    hquad, ?_⟩
  rw [hquad, Complex.ofReal_re]
  have hlt : Real.exp β < Real.exp (-β) :=
    Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- **Kill, exact value**: at `β = -log 2` the transfer
quadratic form above is exactly `-3`. -/
theorem expWilson_kill_beta_neg_log_two :
    expWilsonCoeff (-Real.log 2) (1, 0) < 0
      ∧ kernelQuadForm
          (expWilsonKernel (-Real.log 2) wilsonSignChar)
          (fun x => if x = 1 then (1 : ℂ) else -1) = -3 := by
  have hlog : (0 : ℝ) < Real.log 2 :=
    Real.log_pos (by norm_num)
  have h := expWilson_kill_beta_neg (β := -Real.log 2) (by linarith)
  refine ⟨h.1, ?_⟩
  rw [h.2.2.1]
  norm_num [Real.exp_neg,
    Real.exp_log (show (0 : ℝ) < 2 by norm_num)]

/-- **Kill: transfer positivity gives no gap.** At `β = 0`
the kernel is the constant `1` kernel; its quadratic form
vanishes on the nonzero sign observable, so no positive
coercivity constant exists. -/
theorem expWilson_kill_no_gap :
    ¬ ∃ ε : ℝ, 0 < ε
      ∧ ∀ F : Multiplicative (ZMod 2) → ℂ,
        ε * (∑ x, ‖F x‖ ^ 2)
          ≤ (kernelQuadForm
              (expWilsonKernel 0 wilsonSignChar) F).re := by
  rintro ⟨ε, hε, h⟩
  have h1 := h (fun x => if x = 1 then (1 : ℂ) else -1)
  have hquad : kernelQuadForm
        (expWilsonKernel 0 wilsonSignChar)
        (fun x => if x = 1 then (1 : ℂ) else -1) = 0 := by
    unfold kernelQuadForm
    simp only [wilsonSum_zmod2]
    norm_num [expWilsonKernel, expWilsonWeight_zero_beta]
  rw [hquad] at h1
  simp only [Complex.zero_re, wilsonSum_zmod2] at h1
  norm_num at h1
  nlinarith

/-- **Kill: unitarity cannot be dropped** from the crossing
identity. The constant `χ = 2` has a perfectly good series
(the identity needs no unitarity), but
`Φ (x⁻¹ * y) = 2 ≠ 4 = conj (Φ x) * Φ y`, so the Gram
identification fails without unitarity. -/
theorem expWilson_kill_nonunitary :
    expWilsonFeature (G := Unit) (fun _ => (2 : ℂ)) (1, 0) (1⁻¹ * 1)
      ≠ (starRingEnd ℂ)
          (expWilsonFeature (G := Unit) (fun _ => (2 : ℂ)) (1, 0) 1)
        * expWilsonFeature (G := Unit) (fun _ => (2 : ℂ)) (1, 0) 1 := by
  simp only [expWilsonFeature, pow_one, pow_zero, mul_one]
  intro h
  have hre := congrArg Complex.re h
  simp at hre

/-- **Kill: features repeat, coefficients are not
intrinsic.** For every unitary `χ`, `Φ (1, 1) = Φ (0, 0)`
(the constant `1` feature), so the family is not orthonormal
and no coefficient extraction is possible without grouping
by irreducible label. -/
theorem expWilson_kill_duplicate_features {G : Type*} [Group G]
    {χ : G → ℂ} (hχ : IsUnitaryChar χ) :
    expWilsonFeature χ (1, 1) = expWilsonFeature χ (0, 0) := by
  have h := expWilsonFeature_succ_succ hχ 0 0
  simpa using h

end Kills

end ThetLogos
