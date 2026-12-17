import ThetLogos.PeterWeylCharacterSeatPin

/-!
# WilsonCharacterExpansionSeatPin — nonnegative character expansion
of a finite Wilson crossing weight, and transfer positivity

**NO CLAIM. Dials 1/4, moved 0. Separate lane file: not imported
into the root, not committed, not pushed, no census change.
Zero sorry target.**

## The seat, stated exactly

`G` is a **finite** group and `J` a finite family of crossing
plaquettes. Each plaquette carries a **one-dimensional unitary
character** `χ j : G → ℂ` (multiplicative, `χ j 1 = 1`,
`χ j g⁻¹ = conj (χ j g)`) and a real coupling `κ j`. The finite
Wilson-type crossing weight is the symmetrized plaquette product

`w g = ∏ j, (1 + κ j * χ j g) * (1 + κ j * conj (χ j g))`.

Per plaquette this is `1 + κ j ^ 2 + 2 * κ j * Re (χ j g)`, i.e.
`(1 + κ j) ^ 2 - 2 * κ j * (1 - Re (χ j g))`: a finite polynomial
in the normalized Wilson trace `Re (χ j g)`, decreasing in the
Wilson density `1 - Re (χ j g)` when `κ j ≥ 0`. With `J = Fin N`
and constant data it is the `N`-th power of one plaquette factor.

## What is proved

* **Exact finite character expansion, no sign or unitarity
  needed for the algebra**: expanding both products,
  `w g = ∑ p : Finset J × Finset J, c p * Φ p g`, where
  `Φ (S, T) g = (∏ j ∈ S, χ j g) * (∏ j ∈ T, conj (χ j g))`
  is again a one-dimensional unitary character and
  `c (S, T) = (∏ j ∈ S, κ j) * (∏ j ∈ T, κ j)`.
* **Nonnegative coefficients**: `κ j ≥ 0` for all `j` gives
  `c p ≥ 0` for every `p`. This is the sign the Peter–Weyl seat
  (`PeterWeylCharacterSeatPin`) needs and does not itself supply
  for a Wilson weight; here, at this finite polynomial seat, it
  is derived, not assumed.
* **Transfer kernel is the Peter–Weyl Gram kernel**: for the
  crossing kernel `K x y = w (x⁻¹ * y)`, unitarity gives
  `Φ p (x⁻¹ * y) = conj (Φ p x) * Φ p y`, hence
  `K = charExpansionKernel c Φ` exactly. Therefore the
  quadratic form is exactly
  `∑ p, c p * ‖∑ y, Φ p y * F y‖ ^ 2` (as a real cast), and for
  `κ ≥ 0` it is positive semidefinite: real part nonnegative,
  imaginary part zero. The kernel is Hermitian, its diagonal is
  the constant `∏ j, (1 + κ j) ^ 2`, and `w` itself is a squared
  norm, hence pointwise nonnegative for every real `κ`.
* `w` is invariant under inversion and conjugation (gauge
  invariance at this seat), `w 1 = ∏ j, (1 + κ j) ^ 2`, and at
  zero coupling `w = 1`. Under the extra hypothesis that the
  features `Φ p` are orthonormal for `charPairing`, the
  Peter–Weyl extraction theorem recovers `c p` as the pairing
  of `w` against `Φ p`.

## Kills, on the face

* **Sign kill (load-bearing)**: on `G = Multiplicative (ZMod 2)`
  with the sign character, one plaquette, and coupling
  `κ = -2`, the weight is still pointwise nonnegative
  (`1` at the identity, `9` at the nontrivial element), the
  expansion coefficient `c ({*}, ∅) = -2` is negative, and the
  transfer quadratic form on `F = (1, -1)` is exactly `-16`.
  Pointwise positivity of a crossing weight does **not** imply
  transfer positivity; the nonnegative-coefficient sign is
  essential.
* **Unitarity kill**: with the constant `χ = 2` (not unitary,
  not multiplicative) the crossing identity
  `Φ (x⁻¹ * y) = conj (Φ x) * Φ y` already fails (`2 ≠ 4`), so
  the Gram identification is not formal algebra alone.
* **Duplicate-feature kill**: for the trivial character the
  features `Φ ({*}, ∅)` and `Φ (∅, {*})` are the same function,
  so the features are not orthonormal in general and the
  coefficients are not intrinsic without that extra hypothesis
  (compare the duplicate-feature kill in the Peter–Weyl seat).
* **No-gap kill**: at zero coupling the transfer kernel is the
  constant `1` kernel, whose quadratic form vanishes on the
  nonzero sign observable; transfer positivity here gives no
  coercivity constant and no spectral gap.

## Fence / frontier

Finite group, one-dimensional unitary characters only (so the
characters factor through the abelianization; no nonabelian
fundamental trace), and a finite **polynomial** Wilson-type
weight. This is **not** the exponential Wilson weight
`exp (β * Re tr ρ (U_p))` for a compact gauge group, not an
irreducible-character decomposition (the `Φ p` may repeat and
need not be irreducible or orthonormal), and not Peter–Weyl
completeness. Passing from this polynomial seat to the
exponential weight — infinite series, or grouping exponents on
a finite group — and to matrix coefficients of higher-dimensional
representations remains FRONTIER, exactly where
`PeterWeylCharacterSeatPin` and `LatticePositivity` leave it.
No continuum Yang–Mills, Osterwalder–Schrader, or mass-gap
statement is made or implied.
-/

namespace ThetLogos

open Finset

section UnitaryChar

variable {G : Type*} [Group G]

/-- A one-dimensional unitary character of a group: multiplicative,
normalized at `1`, and inversion is conjugation. -/
def IsUnitaryChar (χ : G → ℂ) : Prop :=
  χ 1 = 1 ∧ (∀ a b : G, χ (a * b) = χ a * χ b)
    ∧ ∀ g : G, χ g⁻¹ = (starRingEnd ℂ) (χ g)

theorem IsUnitaryChar.one {χ : G → ℂ} (hχ : IsUnitaryChar χ) :
    χ 1 = 1 :=
  hχ.1

theorem IsUnitaryChar.mul {χ : G → ℂ} (hχ : IsUnitaryChar χ)
    (a b : G) :
    χ (a * b) = χ a * χ b :=
  hχ.2.1 a b

theorem IsUnitaryChar.inv {χ : G → ℂ} (hχ : IsUnitaryChar χ)
    (g : G) :
    χ g⁻¹ = (starRingEnd ℂ) (χ g) :=
  hχ.2.2 g

/-- Unitarity in algebraic form: `χ g * conj (χ g) = 1`. -/
theorem IsUnitaryChar.mul_conj {χ : G → ℂ} (hχ : IsUnitaryChar χ)
    (g : G) :
    χ g * (starRingEnd ℂ) (χ g) = 1 := by
  rw [← hχ.inv g, ← hχ.mul g g⁻¹, mul_inv_cancel, hχ.one]

theorem IsUnitaryChar.ne_zero {χ : G → ℂ} (hχ : IsUnitaryChar χ)
    (g : G) :
    χ g ≠ 0 := by
  intro h
  have := hχ.mul_conj g
  rw [h] at this
  simp at this

/-- Characters are class functions: conjugation invariance, the
gauge invariance of a one-dimensional trace. -/
theorem IsUnitaryChar.conj {χ : G → ℂ} (hχ : IsUnitaryChar χ)
    (h g : G) :
    χ (h * g * h⁻¹) = χ g := by
  rw [hχ.mul (h * g) h⁻¹, hχ.mul h g, hχ.inv h]
  calc χ h * χ g * (starRingEnd ℂ) (χ h)
      = χ g * (χ h * (starRingEnd ℂ) (χ h)) := by ring
    _ = χ g := by rw [hχ.mul_conj h, mul_one]

end UnitaryChar

section WilsonCrossing

variable {G J : Type*} [Group G] [Fintype G] [Fintype J]
  [DecidableEq J]

/-- Expansion coefficient of the subset pair `p = (S, T)`:
the product of the couplings over `S` and over `T`. -/
def wilsonCrossCoeff (κ : J → ℝ) (p : Finset J × Finset J) : ℝ :=
  (∏ j ∈ p.1, κ j) * ∏ j ∈ p.2, κ j

/-- Expansion feature of the subset pair `p = (S, T)`: the product
of the characters over `S` times the product of their conjugates
over `T`. -/
def wilsonCrossFeature (χ : J → G → ℂ) (p : Finset J × Finset J)
    (g : G) : ℂ :=
  (∏ j ∈ p.1, χ j g) * ∏ j ∈ p.2, (starRingEnd ℂ) (χ j g)

/-- The finite Wilson-type crossing weight: the product over
crossing plaquettes of the symmetrized factor
`(1 + κ j * χ j g) * (1 + κ j * conj (χ j g))`. -/
def wilsonCrossWeight (κ : J → ℝ) (χ : J → G → ℂ) (g : G) : ℂ :=
  ∏ j, (1 + (κ j : ℂ) * χ j g)
    * (1 + (κ j : ℂ) * (starRingEnd ℂ) (χ j g))

/-- The transfer (crossing) kernel of the weight:
`K x y = w (x⁻¹ * y)`. -/
def wilsonTransferKernel (κ : J → ℝ) (χ : J → G → ℂ)
    (x y : G) : ℂ :=
  wilsonCrossWeight κ χ (x⁻¹ * y)

/-! ## The expansion: exact algebra, then the sign -/

omit [Fintype G] [Group G] [DecidableEq J] in
/-- **Finite character expansion of the Wilson crossing weight.**
Expanding both plaquette products gives a finite sum over subset
pairs, with the coefficients and features above. No sign or
unitarity hypothesis is used: this step is pure algebra. -/
theorem wilsonCrossWeight_eq_expansion (κ : J → ℝ) (χ : J → G → ℂ)
    (g : G) :
    wilsonCrossWeight κ χ g
      = ∑ p : Finset J × Finset J,
          (wilsonCrossCoeff κ p : ℂ) * wilsonCrossFeature χ p g := by
  have hpow : (Finset.univ : Finset J).powerset = Finset.univ := by
    ext S
    simp
  have hexp : ∀ f : J → ℂ,
      (∏ j, (1 + f j)) = ∑ S : Finset J, ∏ j ∈ S, f j := by
    intro f
    rw [Finset.prod_one_add, hpow]
  unfold wilsonCrossWeight
  rw [Finset.prod_mul_distrib, hexp, hexp, Finset.sum_mul_sum,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro T _
  simp only [wilsonCrossCoeff, wilsonCrossFeature,
    Finset.prod_mul_distrib, Complex.ofReal_mul, Complex.ofReal_prod]
  ring

omit [Fintype G] [Fintype J] [DecidableEq J] in
/-- **Nonnegative coefficients from nonnegative couplings.**
This is the sign input the Peter–Weyl Gram criterion consumes,
here derived from `κ ≥ 0`. -/
theorem wilsonCrossCoeff_nonneg {κ : J → ℝ} (hκ : ∀ j, 0 ≤ κ j)
    (p : Finset J × Finset J) :
    0 ≤ wilsonCrossCoeff κ p :=
  mul_nonneg (Finset.prod_nonneg fun j _ => hκ j)
    (Finset.prod_nonneg fun j _ => hκ j)

/-! ## Features are unitary characters -/

omit [Fintype G] [Fintype J] [DecidableEq J] in
theorem wilsonCrossFeature_one {χ : J → G → ℂ}
    (hχ : ∀ j, IsUnitaryChar (χ j)) (p : Finset J × Finset J) :
    wilsonCrossFeature χ p 1 = 1 := by
  simp [wilsonCrossFeature, (hχ _).one]

omit [Fintype G] [Fintype J] [DecidableEq J] in
theorem wilsonCrossFeature_mul {χ : J → G → ℂ}
    (hχ : ∀ j, IsUnitaryChar (χ j)) (p : Finset J × Finset J)
    (a b : G) :
    wilsonCrossFeature χ p (a * b)
      = wilsonCrossFeature χ p a * wilsonCrossFeature χ p b := by
  have h1 : (∏ j ∈ p.1, χ j (a * b))
      = (∏ j ∈ p.1, χ j a) * ∏ j ∈ p.1, χ j b := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (hχ j).mul a b
  have h2 : (∏ j ∈ p.2, (starRingEnd ℂ) (χ j (a * b)))
      = (∏ j ∈ p.2, (starRingEnd ℂ) (χ j a))
        * ∏ j ∈ p.2, (starRingEnd ℂ) (χ j b) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [(hχ j).mul a b, map_mul]
  unfold wilsonCrossFeature
  rw [h1, h2]
  ring

omit [Fintype G] [Fintype J] [DecidableEq J] in
theorem wilsonCrossFeature_inv {χ : J → G → ℂ}
    (hχ : ∀ j, IsUnitaryChar (χ j)) (p : Finset J × Finset J)
    (g : G) :
    wilsonCrossFeature χ p g⁻¹
      = (starRingEnd ℂ) (wilsonCrossFeature χ p g) := by
  simp only [wilsonCrossFeature, map_mul, map_prod,
    RCLike.conj_conj]
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    exact (hχ j).inv g
  · apply Finset.prod_congr rfl
    intro j _
    rw [(hχ j).inv g, RCLike.conj_conj]

omit [Fintype G] [Fintype J] [DecidableEq J] in
/-- Each expansion feature is itself a one-dimensional unitary
character. -/
theorem wilsonCrossFeature_isUnitaryChar {χ : J → G → ℂ}
    (hχ : ∀ j, IsUnitaryChar (χ j)) (p : Finset J × Finset J) :
    IsUnitaryChar (wilsonCrossFeature χ p) :=
  ⟨wilsonCrossFeature_one hχ p, wilsonCrossFeature_mul hχ p,
    wilsonCrossFeature_inv hχ p⟩

omit [Fintype G] [Fintype J] [DecidableEq J] in
/-- The crossing identity for a feature: the point where
unitarity enters the Gram identification. -/
theorem wilsonCrossFeature_crossing {χ : J → G → ℂ}
    (hχ : ∀ j, IsUnitaryChar (χ j)) (p : Finset J × Finset J)
    (x y : G) :
    wilsonCrossFeature χ p (x⁻¹ * y)
      = (starRingEnd ℂ) (wilsonCrossFeature χ p x)
        * wilsonCrossFeature χ p y := by
  rw [wilsonCrossFeature_mul hχ p x⁻¹ y,
    wilsonCrossFeature_inv hχ p x]

/-! ## Transfer kernel = Peter–Weyl Gram kernel, hence PSD -/

omit [Fintype G] [DecidableEq J] in
/-- **The transfer kernel is exactly the Peter–Weyl expansion
kernel** of `PeterWeylCharacterSeatPin`, with the derived
coefficients and features. -/
theorem wilsonTransferKernel_eq_charExpansionKernel
    (κ : J → ℝ) {χ : J → G → ℂ} (hχ : ∀ j, IsUnitaryChar (χ j)) :
    wilsonTransferKernel κ χ
      = charExpansionKernel (wilsonCrossCoeff κ)
          (wilsonCrossFeature χ) := by
  funext x y
  unfold wilsonTransferKernel charExpansionKernel
  rw [wilsonCrossWeight_eq_expansion]
  apply Finset.sum_congr rfl
  intro p _
  rw [wilsonCrossFeature_crossing hχ p x y]
  ring

omit [DecidableEq J] in
/-- **Transfer quadratic form, exact**: the coefficient-weighted
sum of squared feature pairings. No sign hypothesis is needed
for the identity. -/
theorem wilsonTransferKernel_quadForm_eq
    (κ : J → ℝ) {χ : J → G → ℂ} (hχ : ∀ j, IsUnitaryChar (χ j))
    (F : G → ℂ) :
    kernelQuadForm (wilsonTransferKernel κ χ) F
      = ((∑ p : Finset J × Finset J, wilsonCrossCoeff κ p
          * ‖∑ y, wilsonCrossFeature χ p y * F y‖ ^ 2 : ℝ) : ℂ) := by
  rw [wilsonTransferKernel_eq_charExpansionKernel κ hχ]
  exact charExpansionKernel_quadForm_eq _ _ _

omit [DecidableEq J] in
/-- **Transfer positivity from the nonnegative character
expansion.** For nonnegative couplings the crossing kernel is
positive semidefinite, via the Peter–Weyl Gram criterion. -/
theorem wilsonTransferKernel_quadForm_nonneg
    {κ : J → ℝ} (hκ : ∀ j, 0 ≤ κ j)
    {χ : J → G → ℂ} (hχ : ∀ j, IsUnitaryChar (χ j)) (F : G → ℂ) :
    0 ≤ (kernelQuadForm (wilsonTransferKernel κ χ) F).re
      ∧ (kernelQuadForm (wilsonTransferKernel κ χ) F).im = 0 := by
  rw [wilsonTransferKernel_eq_charExpansionKernel κ hχ]
  exact charExpansionKernel_quadForm_nonneg _
    (wilsonCrossFeature χ) (wilsonCrossCoeff_nonneg hκ) F

omit [Fintype G] [DecidableEq J] in
/-- The transfer kernel is Hermitian. -/
theorem wilsonTransferKernel_hermitian
    (κ : J → ℝ) {χ : J → G → ℂ} (hχ : ∀ j, IsUnitaryChar (χ j))
    (x y : G) :
    (starRingEnd ℂ) (wilsonTransferKernel κ χ x y)
      = wilsonTransferKernel κ χ y x := by
  rw [wilsonTransferKernel_eq_charExpansionKernel κ hχ]
  exact charExpansionKernel_hermitian _ _ x y

/-! ## The weight itself: trace form, sign, invariance -/

omit [Fintype G] in
/-- One plaquette factor in Wilson trace form:
`1 + κ ^ 2 + 2 * κ * Re (χ g)`, as a real cast. -/
theorem wilsonCrossFactor_eq_traceForm {κ : ℝ} {χ : G → ℂ}
    (hχ : IsUnitaryChar χ) (g : G) :
    (1 + (κ : ℂ) * χ g)
        * (1 + (κ : ℂ) * (starRingEnd ℂ) (χ g))
      = ((1 + κ ^ 2 + 2 * κ * (χ g).re : ℝ) : ℂ) := by
  have hsum : χ g + (starRingEnd ℂ) (χ g)
      = ((2 * (χ g).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
      ring
    · simp
  have hexp : (1 + (κ : ℂ) * χ g)
        * (1 + (κ : ℂ) * (starRingEnd ℂ) (χ g))
      = 1 + (κ : ℂ) * (χ g + (starRingEnd ℂ) (χ g))
        + (κ : ℂ) ^ 2 * (χ g * (starRingEnd ℂ) (χ g)) := by ring
  rw [hexp, hχ.mul_conj g, hsum]
  push_cast
  ring

omit [Fintype G] [DecidableEq J] in
/-- The weight is the cast of the real product of plaquette trace
forms. -/
theorem wilsonCrossWeight_eq_ofReal_prod
    (κ : J → ℝ) {χ : J → G → ℂ} (hχ : ∀ j, IsUnitaryChar (χ j))
    (g : G) :
    wilsonCrossWeight κ χ g
      = ((∏ j, (1 + κ j ^ 2 + 2 * κ j * (χ j g).re) : ℝ) : ℂ) := by
  unfold wilsonCrossWeight
  rw [Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun j _ =>
    wilsonCrossFactor_eq_traceForm (hχ j) g

omit [Fintype G] [DecidableEq J] in
/-- The same weight in Wilson-density form: each factor is
`(1 + κ j) ^ 2 - 2 * κ j * (1 - Re (χ j g))`, so at nonnegative
coupling the factor decreases as the Wilson density
`1 - Re (χ j g)` grows. -/
theorem wilsonCrossWeight_eq_densityForm
    (κ : J → ℝ) {χ : J → G → ℂ} (hχ : ∀ j, IsUnitaryChar (χ j))
    (g : G) :
    wilsonCrossWeight κ χ g
      = ((∏ j, ((1 + κ j) ^ 2
          - 2 * κ j * (1 - (χ j g).re)) : ℝ) : ℂ) := by
  rw [wilsonCrossWeight_eq_ofReal_prod κ hχ g]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  ring

omit [Fintype G] [Group G] [DecidableEq J] in
/-- The weight is a squared norm, for every real coupling: pointwise
positivity is not where the coupling sign lives. -/
theorem wilsonCrossWeight_eq_normSq
    (κ : J → ℝ) (χ : J → G → ℂ) (g : G) :
    wilsonCrossWeight κ χ g
      = ((‖∏ j, (1 + (κ j : ℂ) * χ j g)‖ ^ 2 : ℝ) : ℂ) := by
  have hconjprod : (∏ j, (1 + (κ j : ℂ)
        * (starRingEnd ℂ) (χ j g)))
      = (starRingEnd ℂ) (∏ j, (1 + (κ j : ℂ) * χ j g)) := by
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro j _
    simp [map_add, map_mul, Complex.conj_ofReal]
  unfold wilsonCrossWeight
  rw [Finset.prod_mul_distrib, hconjprod, mul_comm,
    Complex.conj_mul']
  push_cast
  ring

omit [Fintype G] [Group G] [DecidableEq J] in
/-- Pointwise nonnegativity of the weight, for every real
coupling — contrast the sign kill below. -/
theorem wilsonCrossWeight_nonneg
    (κ : J → ℝ) (χ : J → G → ℂ) (g : G) :
    0 ≤ (wilsonCrossWeight κ χ g).re
      ∧ (wilsonCrossWeight κ χ g).im = 0 := by
  rw [wilsonCrossWeight_eq_normSq]
  exact ⟨by rw [Complex.ofReal_re]; positivity,
    Complex.ofReal_im _⟩

omit [Fintype G] [DecidableEq J] in
/-- Normalization at the identity. -/
theorem wilsonCrossWeight_one
    (κ : J → ℝ) {χ : J → G → ℂ} (hχ : ∀ j, IsUnitaryChar (χ j)) :
    wilsonCrossWeight κ χ 1
      = ((∏ j, (1 + κ j) ^ 2 : ℝ) : ℂ) := by
  unfold wilsonCrossWeight
  rw [Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [(hχ j).one]
  simp
  ring

omit [Fintype G] [Group G] [DecidableEq J] in
/-- At zero coupling the weight is identically `1`. -/
theorem wilsonCrossWeight_zero_coupling (χ : J → G → ℂ) (g : G) :
    wilsonCrossWeight (fun _ => 0) χ g = 1 := by
  simp [wilsonCrossWeight]

omit [Fintype G] [DecidableEq J] in
/-- Inversion invariance of the weight. -/
theorem wilsonCrossWeight_inv
    (κ : J → ℝ) {χ : J → G → ℂ} (hχ : ∀ j, IsUnitaryChar (χ j))
    (g : G) :
    wilsonCrossWeight κ χ g⁻¹ = wilsonCrossWeight κ χ g := by
  unfold wilsonCrossWeight
  apply Finset.prod_congr rfl
  intro j _
  rw [(hχ j).inv g]
  have hcc : (starRingEnd ℂ) ((starRingEnd ℂ) (χ j g)) = χ j g :=
    RCLike.conj_conj _
  rw [hcc]
  ring

omit [Fintype G] [DecidableEq J] in
/-- Conjugation (gauge) invariance of the weight. -/
theorem wilsonCrossWeight_conj
    (κ : J → ℝ) {χ : J → G → ℂ} (hχ : ∀ j, IsUnitaryChar (χ j))
    (h g : G) :
    wilsonCrossWeight κ χ (h * g * h⁻¹)
      = wilsonCrossWeight κ χ g := by
  unfold wilsonCrossWeight
  apply Finset.prod_congr rfl
  intro j _
  rw [(hχ j).conj h g]

omit [Fintype G] [DecidableEq J] in
/-- The transfer kernel diagonal is the constant normalization. -/
theorem wilsonTransferKernel_diag
    (κ : J → ℝ) {χ : J → G → ℂ} (hχ : ∀ j, IsUnitaryChar (χ j))
    (x : G) :
    wilsonTransferKernel κ χ x x
      = ((∏ j, (1 + κ j) ^ 2 : ℝ) : ℂ) := by
  unfold wilsonTransferKernel
  rw [inv_mul_cancel, wilsonCrossWeight_one κ hχ]

omit [DecidableEq J] in
/-- Trace of the transfer kernel: group order times the diagonal
normalization. -/
theorem wilsonTransferKernel_trace
    (κ : J → ℝ) {χ : J → G → ℂ} (hχ : ∀ j, IsUnitaryChar (χ j)) :
    ∑ x : G, wilsonTransferKernel κ χ x x
      = (Nat.card G : ℂ) * ((∏ j, (1 + κ j) ^ 2 : ℝ) : ℂ) := by
  rw [Finset.sum_congr rfl (fun x _ =>
    wilsonTransferKernel_diag κ hχ x), Finset.sum_const,
    Finset.card_univ, Fintype.card_eq_nat_card, nsmul_eq_mul]

omit [Group G] [Fintype G] in
/-- Constant-data specialization: `N` identical crossing
plaquettes give the `N`-th power of one symmetrized factor. -/
theorem wilsonCrossWeight_pow (N : ℕ) (κ : ℝ) (χ : G → ℂ) (g : G) :
    wilsonCrossWeight (J := Fin N) (fun _ => κ) (fun _ => χ) g
      = ((1 + (κ : ℂ) * χ g)
          * (1 + (κ : ℂ) * (starRingEnd ℂ) (χ g))) ^ N := by
  simp [wilsonCrossWeight, Finset.prod_const, Finset.card_univ]

/-- Coefficient extraction under the extra orthonormality
hypothesis, via the Peter–Weyl seat. The hypothesis is essential:
see the duplicate-feature kill. -/
theorem wilsonCrossCoeff_eq_pairing_of_orthonormal
    (κ : J → ℝ) (χ : J → G → ℂ)
    (horth : ∀ p q : Finset J × Finset J,
      charPairing (wilsonCrossFeature χ p) (wilsonCrossFeature χ q)
        = if p = q then 1 else 0)
    (p : Finset J × Finset J) :
    charPairing (wilsonCrossWeight κ χ) (wilsonCrossFeature χ p)
      = (wilsonCrossCoeff κ p : ℂ) := by
  have hfun : wilsonCrossWeight κ χ
      = fun g => ∑ q : Finset J × Finset J,
          (wilsonCrossCoeff κ q : ℂ) * wilsonCrossFeature χ q g :=
    funext fun g => wilsonCrossWeight_eq_expansion κ χ g
  rw [hfun]
  exact charExpansion_coeff_eq_pairing _ _ horth p

end WilsonCrossing

/-! ## Kills: concrete finite counterexamples -/

/-- The sign character of `Multiplicative (ZMod 2)`. -/
def wilsonSignChar : Multiplicative (ZMod 2) → ℂ :=
  fun g => if g = 1 then 1 else -1

theorem wilsonSignChar_cases (g : Multiplicative (ZMod 2)) :
    g = 1 ∨ g = Multiplicative.ofAdd 1 := by
  fin_cases g
  · left
    decide
  · right
    rfl

theorem wilsonSignChar_isUnitaryChar :
    IsUnitaryChar wilsonSignChar := by
  refine ⟨by simp [wilsonSignChar], ?_, ?_⟩
  · intro a b
    rcases wilsonSignChar_cases a with rfl | rfl <;>
      rcases wilsonSignChar_cases b with rfl | rfl <;>
      norm_num [wilsonSignChar,
        show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide,
        show Multiplicative.ofAdd (1 : ZMod 2)
          * Multiplicative.ofAdd 1 = 1 by decide]
  · intro g
    rcases wilsonSignChar_cases g with rfl | rfl <;>
      norm_num [wilsonSignChar,
        show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide,
        show (Multiplicative.ofAdd (1 : ZMod 2))⁻¹
          = Multiplicative.ofAdd 1 by decide]

/-- Summation over `Multiplicative (ZMod 2)` as its two points. -/
theorem wilsonSum_zmod2 {α : Type*} [AddCommMonoid α]
    (f : Multiplicative (ZMod 2) → α) :
    ∑ x, f x = f 1 + f (Multiplicative.ofAdd 1) := by
  rw [show (Finset.univ : Finset (Multiplicative (ZMod 2)))
      = {1, Multiplicative.ofAdd 1} by decide,
    Finset.sum_pair (by decide)]

/-- **Kill: the coupling sign cannot be dropped.** One plaquette,
sign character, coupling `κ = -2`: the expansion coefficient
`c ({*}, ∅)` is `-2`, the weight is still pointwise nonnegative,
and the transfer quadratic form on `F = (1, -1)` is exactly
`-16`. Pointwise positivity does not imply transfer positivity;
the nonnegative-coefficient sign is load-bearing. -/
theorem wilsonCross_kill_sign :
    wilsonCrossCoeff (fun _ : Unit => (-2 : ℝ))
        ({Unit.unit}, ∅) = -2
      ∧ (∀ g : Multiplicative (ZMod 2),
          0 ≤ (wilsonCrossWeight (fun _ : Unit => (-2 : ℝ))
            (fun _ => wilsonSignChar) g).re)
      ∧ kernelQuadForm
          (wilsonTransferKernel (fun _ : Unit => (-2 : ℝ))
            (fun _ => wilsonSignChar))
          (fun x => if x = 1 then (1 : ℂ) else -1) = -16 := by
  refine ⟨by simp [wilsonCrossCoeff],
    fun g => (wilsonCrossWeight_nonneg _ _ g).1, ?_⟩
  unfold kernelQuadForm
  simp only [wilsonSum_zmod2]
  norm_num [wilsonTransferKernel, wilsonCrossWeight, wilsonSignChar]

/-- **Kill: unitarity cannot be dropped** from the crossing
identity. The constant `χ = 2` expands algebraically like
everything else, but `Φ (x⁻¹ * y) = 2 ≠ 4 = conj (Φ x) * Φ y`,
so the Gram identification fails without unitarity. -/
theorem wilsonCross_kill_nonunitary :
    wilsonCrossFeature (G := Unit) (J := Unit)
        (fun _ _ => (2 : ℂ)) ({Unit.unit}, ∅) (1⁻¹ * 1)
      ≠ (starRingEnd ℂ)
          (wilsonCrossFeature (G := Unit) (J := Unit)
            (fun _ _ => (2 : ℂ)) ({Unit.unit}, ∅) 1)
        * wilsonCrossFeature (G := Unit) (J := Unit)
            (fun _ _ => (2 : ℂ)) ({Unit.unit}, ∅) 1 := by
  simp only [wilsonCrossFeature, Finset.prod_singleton,
    Finset.prod_empty, mul_one, map_ofNat]
  norm_num

/-- **Kill: features need not be orthonormal, coefficients are
not intrinsic.** For the trivial character, the features indexed
by `({*}, ∅)` and `(∅, {*})` are the same function, so the
orthonormality hypothesis in coefficient extraction cannot be
removed in general. -/
theorem wilsonCross_kill_duplicate_features :
    wilsonCrossFeature (G := Multiplicative (ZMod 2)) (J := Unit)
        (fun _ _ => (1 : ℂ)) ({Unit.unit}, ∅)
      = wilsonCrossFeature (G := Multiplicative (ZMod 2)) (J := Unit)
          (fun _ _ => (1 : ℂ)) (∅, {Unit.unit}) := by
  funext g
  simp [wilsonCrossFeature]

/-- **Kill: transfer positivity gives no gap.** At zero coupling
the transfer kernel is the constant `1` kernel; its quadratic
form vanishes on the nonzero sign observable, so no positive
coercivity constant exists. -/
theorem wilsonCross_kill_no_gap :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ F : Multiplicative (ZMod 2) → ℂ,
        ε * (∑ x, ‖F x‖ ^ 2)
          ≤ (kernelQuadForm
              (wilsonTransferKernel (fun _ : Unit => (0 : ℝ))
                (fun _ => wilsonSignChar)) F).re := by
  rintro ⟨ε, hε, h⟩
  have h1 := h (fun x => if x = 1 then (1 : ℂ) else -1)
  have hquad : kernelQuadForm
        (wilsonTransferKernel (fun _ : Unit => (0 : ℝ))
          (fun _ => wilsonSignChar))
        (fun x => if x = 1 then (1 : ℂ) else -1) = 0 := by
    unfold kernelQuadForm
    simp only [wilsonSum_zmod2]
    norm_num [wilsonTransferKernel, wilsonCrossWeight_zero_coupling]
  rw [hquad] at h1
  simp only [Complex.zero_re, wilsonSum_zmod2] at h1
  norm_num at h1
  nlinarith

end ThetLogos
