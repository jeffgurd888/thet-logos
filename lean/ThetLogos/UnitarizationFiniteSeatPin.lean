import ThetLogos.CompactHaarMeasureSeatPin
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
# UnitarizationFiniteSeatPin — finite-dimensional unitarization
by averaging an inner product over the group: finite groups
outright (counting average), compact groups via the genuine
normalized Haar measure of `CompactHaarMeasureSeatPin`;
the shear kill: a noncompact (infinite) group with a
representation admitting no invariant inner product at all

**NO CLAIM. Dials 1/4, moved 0. Separate lane file: not imported
into the root, not committed, not pushed, no census change.
Zero sorry target.**

## What is new here, against the previous seats

`CompactHaarMeasureSeatPin` (ledger 422) built the genuine
normalized Haar probability measure on a compact group and its
`L²` pairing, and said on its face: *"the `conj = inv`
hypothesis is not removable for an arbitrary representation's
character in Mathlib's current API (no unitarization theorem
is available there), and it is not hidden."* This file proves
the unitarization theorem in-tree, in the finite-dimensional
seat where it is elementary and complete:

* **Finite groups (the headline).** For a finite group `G`, a
  finite-dimensional complex representation
  `ρ : G →* (ι → ℂ) →ₗ[ℂ] (ι → ℂ)` (`ι` a fintype, so
  `ι → ℂ` is the finite-dimensional seat), and the standard
  inner product `stdInner x y = ∑ i, x i * conj (y i)`, the
  **averaged form**
  `avgInner ρ x y = |G|⁻¹ ∑ g, stdInner (ρ g x) (ρ g y)`
  is again a genuine inner product — sesquilinear,
  conjugate-symmetric, positive definite — and it is
  **invariant**: `avgInner ρ (ρ h x) (ρ h y) = avgInner ρ x y`.
  Invariance is one reindexing of a finite sum
  (`Equiv.mulRight`); positive definiteness is one term of the
  sum: the `g = 1` term is `stdInner x x` itself, every term
  is a nonnegative real, and a sum of nonnegative reals with
  one strictly positive term is strictly positive. Hence
  every `ρ h` is a unitary operator for `avgInner`: every
  finite-dimensional representation of a finite group is
  unitarizable, outright, no hypothesis on `ρ` at all.
  Sanity checks included: if `ρ` is already unitary for
  `stdInner`, averaging returns `stdInner` unchanged; for the
  trivial representation the average is `stdInner`.

* **Compact groups (Haar form).** The same average with the
  finite sum replaced by the integral against `haarSeatProb G`
  (ledger 422) is sesquilinear, conjugate-symmetric,
  positive definite and invariant, for a **right action**
  `R : G → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)` — hypotheses on the face:
  `R 1 = 1`, `R (a * b) = R b ∘ R a`, and continuity of
  `g ↦ R g x` in the product topology. The right-action form
  is stated deliberately: invariance of the average consumes
  exactly **left** invariance of Haar measure
  (`haarProb_integral_mul_left`), via the substitution
  `g ↦ h * g`. No right invariance / unimodularity of Haar
  measure is smuggled in — Mathlib does not provide it as an
  instance, and this file does not assert it. Positive
  definiteness is the compact analogue of the `g = 1` term:
  the integrand is continuous, equals `‖x‖²`-mass at `g = 1`,
  and a continuous nonnegative function with zero Haar
  integral vanishes everywhere (Haar positivity on the
  nonempty open set where it is nonzero).

## Kills, on the face

* **Noncompact / no-invariant-form kill (the shear).** The
  averaging theorem is a finite/compact phenomenon, and the
  obstruction is not a failure of technique: the unipotent
  shear representation of `ℤ` — `shearPow n x =
  ![x 0 + n * x 1, x 1]`, proved here to satisfy the group
  law `shearPow (m + n) = shearPow m ∘ shearPow n` — admits
  **no invariant positive-definite sesquilinear form at
  all**. The proof is two lines of algebra: invariance at
  the pair `(e₀, e₁)`, where `shear e₀ = e₀` and
  `shear e₁ = e₀ + e₁`, plus right additivity of any
  sesquilinear form, force `B e₀ e₀ = 0`, contradicting
  positive definiteness at `e₀ ≠ 0`. `ℤ` is infinite and
  noncompact; no averaging — finite, Haar, or otherwise —
  can produce a form that does not exist.
* **Infinite counting-average kill.** The finite proof's
  normalization has no infinite analogue: the constant
  function `1` is not summable over `ℤ`
  (`kill_constant_one_not_summable_int`), so the counting
  average `|G|⁻¹ ∑ g` cannot even be formed for an infinite
  group. Finiteness (or compactness, which makes Haar total
  mass finite) is load-bearing, not decorative.

## Fence

Finite-dimensional seat only: `ι → ℂ` with `ι` a fintype, and
for the compact case a continuous action on that seat.
Nothing here unitarizes infinite-dimensional representations
(no invariant inner product need exist there, and complete
reducibility can fail), treats noncompact groups beyond the
shear kill, proves complete reducibility / Maschke as a
separate statement, or is a continuum Yang–Mills,
Osterwalder–Schrader, or mass-gap statement. Those remain
FRONTIER. NOT QFT/Yang–Mills/Clay.
-/

namespace ThetLogos

open Finset MeasureTheory
open scoped ENNReal

/-! ## The standard inner product on the finite-dimensional seat -/

section StdInner

variable {ι : Type*} [Fintype ι]

/-- The standard inner product on the finite-dimensional seat
`ι → ℂ`: `∑ i, x i * conj (y i)`, linear in the first slot,
conjugate-linear in the second. -/
def stdInner (x y : ι → ℂ) : ℂ :=
  ∑ i, x i * (starRingEnd ℂ) (y i)

theorem stdInner_apply (x y : ι → ℂ) :
    stdInner x y = ∑ i, x i * (starRingEnd ℂ) (y i) := rfl

theorem stdInner_add_left (x₁ x₂ y : ι → ℂ) :
    stdInner (x₁ + x₂) y = stdInner x₁ y + stdInner x₂ y := by
  simp only [stdInner, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem stdInner_smul_left (c : ℂ) (x y : ι → ℂ) :
    stdInner (c • x) y = c * stdInner x y := by
  simp only [stdInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem stdInner_add_right (x y₁ y₂ : ι → ℂ) :
    stdInner x (y₁ + y₂) = stdInner x y₁ + stdInner x y₂ := by
  simp only [stdInner, Pi.add_apply, map_add, mul_add,
    Finset.sum_add_distrib]

theorem stdInner_smul_right (c : ℂ) (x y : ι → ℂ) :
    stdInner x (c • y) = (starRingEnd ℂ) c * stdInner x y := by
  simp only [stdInner, Pi.smul_apply, smul_eq_mul, map_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem stdInner_conj_symm (x y : ι → ℂ) :
    stdInner y x = (starRingEnd ℂ) (stdInner x y) := by
  simp only [stdInner, map_sum, map_mul, Complex.conj_conj, mul_comm]

/-- The self-pairing is the cast of a nonnegative real: the sum
of squared norms of the coordinates. -/
theorem stdInner_self (x : ι → ℂ) :
    stdInner x x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  rw [stdInner_apply, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by
    exact_mod_cast RCLike.mul_conj (x i)

theorem stdInner_self_nonneg (x : ι → ℂ) :
    0 ≤ (stdInner x x).re := by
  rw [stdInner_self, Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ => pow_nonneg (norm_nonneg _) _

theorem stdInner_self_eq_zero_iff (x : ι → ℂ) :
    stdInner x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [stdInner_self] at h
    have hsum : (∑ i, ‖x i‖ ^ 2 : ℝ) = 0 := by exact_mod_cast h
    have hterm : ∀ i ∈ (Finset.univ : Finset ι), ‖x i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        fun i _ => pow_nonneg (norm_nonneg _) _).mp hsum
    funext i
    have := hterm i (Finset.mem_univ i)
    simp only [pow_eq_zero_iff two_ne_zero, norm_eq_zero] at this
    exact this
  · intro h
    rw [h]
    simp [stdInner]

theorem stdInner_self_pos_of_ne {x : ι → ℂ} (hx : x ≠ 0) :
    0 < (∑ i, ‖x i‖ ^ 2 : ℝ) := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hx (funext hcon)
  exact Finset.sum_pos' (fun j _ => pow_nonneg (norm_nonneg _) _)
    ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.mpr hi) 2⟩

end StdInner

/-! ## The package predicates: sesquilinear, invariant, positive
definite — stated once, used for both the finite and the Haar
average -/

section Predicates

variable {G ι : Type*} [Fintype ι]

/-- A sesquilinear form on the seat: additive and homogeneous
in the first slot, additive and conjugate-homogeneous in the
second, conjugate-symmetric. -/
def IsSesquilinearForm (B : (ι → ℂ) → (ι → ℂ) → ℂ) : Prop :=
  (∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y) ∧
  (∀ c x y, B (c • x) y = c * B x y) ∧
  (∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂) ∧
  (∀ c x y, B x (c • y) = (starRingEnd ℂ) c * B x y) ∧
  (∀ x y, B y x = (starRingEnd ℂ) (B x y))

/-- Invariance of a form under an action `A` of `G` on the
seat: every operator of the action is unitary for `B`. -/
def IsInvariantForm (A : G → (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (B : (ι → ℂ) → (ι → ℂ) → ℂ) : Prop :=
  ∀ h x y, B ((A h) x) ((A h) y) = B x y

/-- Positive definiteness, in the form this file proves it:
the self-pairing of a nonzero vector is a strictly positive
real number (zero imaginary part, positive real part). -/
def IsPosDefForm (B : (ι → ℂ) → (ι → ℂ) → ℂ) : Prop :=
  ∀ x, x ≠ 0 → (B x x).im = 0 ∧ 0 < (B x x).re

theorem stdInner_isSesquilinear : IsSesquilinearForm (stdInner (ι := ι)) :=
  ⟨stdInner_add_left, stdInner_smul_left, stdInner_add_right,
    stdInner_smul_right, stdInner_conj_symm⟩

end Predicates

/-! ## Finite groups: the counting average unitarizes every
finite-dimensional representation -/

section FiniteAverage

variable {G : Type*} [Group G] [Fintype G] {ι : Type*} [Fintype ι]

/-- The **averaged inner product** over a finite group:
`|G|⁻¹ ∑ g, stdInner (ρ g x) (ρ g y)`. -/
noncomputable def avgInner (ρ : G →* (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (x y : ι → ℂ) : ℂ :=
  ((Fintype.card G : ℂ))⁻¹ * ∑ g, stdInner ((ρ g) x) ((ρ g) y)

/-- The real self-mass of the average: the normalized sum of
squared norms along the orbit. -/
noncomputable def avgSq (ρ : G →* (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (x : ι → ℂ) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ g, ∑ i, ‖(ρ g) x i‖ ^ 2

theorem avgInner_add_left (ρ : G →* (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (x₁ x₂ y : ι → ℂ) :
    avgInner ρ (x₁ + x₂) y = avgInner ρ x₁ y + avgInner ρ x₂ y := by
  simp only [avgInner, map_add, stdInner_add_left,
    Finset.sum_add_distrib, mul_add]

theorem avgInner_smul_left (ρ : G →* (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (c : ℂ) (x y : ι → ℂ) :
    avgInner ρ (c • x) y = c * avgInner ρ x y := by
  simp only [avgInner, map_smul, stdInner_smul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem avgInner_add_right (ρ : G →* (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (x y₁ y₂ : ι → ℂ) :
    avgInner ρ x (y₁ + y₂) = avgInner ρ x y₁ + avgInner ρ x y₂ := by
  simp only [avgInner, map_add, stdInner_add_right,
    Finset.sum_add_distrib, mul_add]

theorem avgInner_smul_right (ρ : G →* (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (c : ℂ) (x y : ι → ℂ) :
    avgInner ρ x (c • y) = (starRingEnd ℂ) c * avgInner ρ x y := by
  simp only [avgInner, map_smul, stdInner_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem avgInner_conj_symm (ρ : G →* (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (x y : ι → ℂ) :
    avgInner ρ y x = (starRingEnd ℂ) (avgInner ρ x y) := by
  unfold avgInner
  rw [map_mul, map_sum]
  have hc : (starRingEnd ℂ) ((Fintype.card G : ℂ))⁻¹
      = ((Fintype.card G : ℂ))⁻¹ := by simp
  rw [hc]
  congr 1
  exact Finset.sum_congr rfl fun g _ => stdInner_conj_symm _ _

theorem avgInner_isSesquilinear (ρ : G →* (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) :
    IsSesquilinearForm (avgInner ρ) :=
  ⟨avgInner_add_left ρ, avgInner_smul_left ρ, avgInner_add_right ρ,
    avgInner_smul_right ρ, avgInner_conj_symm ρ⟩

/-- **Invariance of the finite average** — the heart of
unitarization. One reindexing of the finite sum by right
multiplication: `(ρ g) (ρ h ·) = ρ (g * h) ·`. -/
theorem avgInner_invariant (ρ : G →* (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (h : G) (x y : ι → ℂ) :
    avgInner ρ ((ρ h) x) ((ρ h) y) = avgInner ρ x y := by
  unfold avgInner
  congr 1
  have hterm : ∀ g : G, stdInner ((ρ g) ((ρ h) x)) ((ρ g) ((ρ h) y))
      = stdInner ((ρ (g * h)) x) ((ρ (g * h)) y) := by
    intro g
    rw [map_mul]
    rfl
  rw [Finset.sum_congr rfl fun g _ => hterm g]
  exact Finset.sum_bijective (fun g : G => g * h)
    (Function.bijective_iff_has_inverse.mpr
      ⟨fun g => g * h⁻¹, fun g => by simp [mul_assoc],
        fun g => by simp [mul_assoc]⟩)
    (fun i => by simp)
    (fun a _ => rfl)

theorem avgInner_isInvariant (ρ : G →* (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) :
    IsInvariantForm (fun g => ρ g) (avgInner ρ) :=
  fun h x y => avgInner_invariant ρ h x y

/-- The self-pairing of the average is the cast of its real
self-mass. -/
theorem avgInner_self (ρ : G →* (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) (x : ι → ℂ) :
    avgInner ρ x x = ((avgSq ρ x : ℝ) : ℂ) := by
  unfold avgInner avgSq
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum]
  congr 1
  exact Finset.sum_congr rfl fun g _ => stdInner_self _

theorem avgSq_nonneg (ρ : G →* (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) (x : ι → ℂ) :
    0 ≤ avgSq ρ x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun g _ =>
      Finset.sum_nonneg fun i _ => pow_nonneg (norm_nonneg _) _)

/-- **Positive definiteness of the finite average.** The
`g = 1` term of the sum is `stdInner x x` itself, since
`ρ 1 = 1`; every term is nonnegative; one strictly positive
term makes the sum strictly positive. -/
theorem avgSq_pos_of_ne (ρ : G →* (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    {x : ι → ℂ} (hx : x ≠ 0) : 0 < avgSq ρ x := by
  have hterm : (∑ i, ‖x i‖ ^ 2 : ℝ)
      ≤ ∑ g, ∑ i, ‖(ρ g) x i‖ ^ 2 := by
    have h1 : (∑ i, ‖(ρ (1 : G)) x i‖ ^ 2 : ℝ)
        ≤ ∑ g, ∑ i, ‖(ρ g) x i‖ ^ 2 :=
      Finset.single_le_sum (s := (Finset.univ : Finset G))
        (f := fun g => ∑ i, ‖(ρ g) x i‖ ^ 2)
        (fun g _ => Finset.sum_nonneg fun i _ =>
          pow_nonneg (norm_nonneg _) _)
        (Finset.mem_univ 1)
    have hρ1 : ∀ i, (ρ (1 : G)) x i = x i := by
      intro i
      have : (ρ (1 : G)) x = x := by
        rw [map_one]; rfl
      rw [this]
    simp only [hρ1] at h1
    exact h1
  have hpos : 0 < (∑ i, ‖x i‖ ^ 2 : ℝ) := stdInner_self_pos_of_ne hx
  have hcard : (0 : ℝ) < Fintype.card G :=
    Nat.cast_pos.mpr Fintype.card_pos
  exact mul_pos (inv_pos.mpr hcard) (lt_of_lt_of_le hpos hterm)

theorem avgSq_eq_zero_iff (ρ : G →* (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (x : ι → ℂ) : avgSq ρ x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    exact (avgSq_pos_of_ne ρ hx).ne' h
  · intro h
    rw [h]
    simp [avgSq]

theorem avgInner_self_eq_zero_iff (ρ : G →* (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (x : ι → ℂ) : avgInner ρ x x = 0 ↔ x = 0 := by
  rw [avgInner_self]
  constructor
  · intro h
    have : avgSq ρ x = 0 := by exact_mod_cast h
    exact (avgSq_eq_zero_iff ρ x).mp this
  · intro h
    rw [(avgSq_eq_zero_iff ρ x).mpr h]
    exact Complex.ofReal_zero

theorem avgInner_isPosDef (ρ : G →* (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) :
    IsPosDefForm (avgInner ρ) := by
  intro x hx
  rw [avgInner_self, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, avgSq_pos_of_ne ρ hx⟩

/-- **UNITARIZATION, finite groups, outright.** Every
finite-dimensional complex representation of a finite group
admits an invariant inner product: the averaged form is
sesquilinear, invariant (every `ρ h` is unitary for it), and
positive definite. No hypothesis on `ρ`. -/
theorem unitarization_finite (ρ : G →* (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) :
    ∃ B : (ι → ℂ) → (ι → ℂ) → ℂ,
      IsSesquilinearForm B ∧ IsInvariantForm (fun g => ρ g) B ∧
        IsPosDefForm B :=
  ⟨avgInner ρ, avgInner_isSesquilinear ρ, avgInner_isInvariant ρ,
    avgInner_isPosDef ρ⟩

/-- Sanity check: averaging a representation that is already
unitary for the standard form returns the standard form. -/
theorem avgInner_eq_stdInner_of_unitary
    (ρ : G →* (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hU : ∀ g x y, stdInner ((ρ g) x) ((ρ g) y) = stdInner x y)
    (x y : ι → ℂ) :
    avgInner ρ x y = stdInner x y := by
  unfold avgInner
  rw [Finset.sum_congr rfl fun g _ => hU g x y, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card G : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')
  field_simp

/-- Sanity check: for the trivial representation the average
is the standard form. -/
theorem avgInner_one (x y : ι → ℂ) :
    avgInner (1 : G →* (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) x y = stdInner x y :=
  avgInner_eq_stdInner_of_unitary 1 (fun g x y => by
    simp) x y

end FiniteAverage

/-! ## Compact groups: the Haar average -/

section CompactAverage

variable {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] {ι : Type*} [Fintype ι]

/-- The **Haar-averaged inner product** on a compact group:
the integral of the standard pairing along the orbit, against
the normalized Haar probability measure of
`CompactHaarMeasureSeatPin`. -/
noncomputable def haarAvgInner (R : G → (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (x y : ι → ℂ) : ℂ :=
  ∫ g, stdInner ((R g) x) ((R g) y) ∂(haarSeatProb G)

/-- The real self-mass of the Haar average. -/
noncomputable def haarAvgSq (R : G → (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (x : ι → ℂ) : ℝ :=
  ∫ g, ∑ i, ‖(R g) x i‖ ^ 2 ∂(haarSeatProb G)

/-- Continuity of the orbit pairing, from continuity of the
orbit maps in the product topology: evaluation at a
coordinate is continuous, and `stdInner` is a finite sum of
products of coordinates and conjugates. -/
theorem continuous_stdInner_orbit
    (R : G → (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hR : ∀ x, Continuous fun g => (R g) x) (x y : ι → ℂ) :
    Continuous fun g => stdInner ((R g) x) ((R g) y) := by
  unfold stdInner
  apply continuous_finset_sum
  intro i _
  exact ((continuous_apply i).comp (hR x)).mul
    (((continuous_apply i).comp (hR y)).star)

theorem haarAvgInner_integrable
    (R : G → (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hR : ∀ x, Continuous fun g => (R g) x) (x y : ι → ℂ) :
    Integrable (fun g => stdInner ((R g) x) ((R g) y))
      (haarSeatProb G) :=
  integrable_of_continuous (continuous_stdInner_orbit R hR x y)

theorem continuous_normSq_orbit_sum
    (R : G → (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hR : ∀ x, Continuous fun g => (R g) x) (x : ι → ℂ) :
    Continuous fun g => ∑ i, ‖(R g) x i‖ ^ 2 := by
  apply continuous_finset_sum
  intro i _
  exact (((continuous_apply i).comp (hR x)).norm).pow 2

theorem haarAvgInner_add_left
    (R : G → (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hR : ∀ x, Continuous fun g => (R g) x)
    (x₁ x₂ y : ι → ℂ) :
    haarAvgInner R (x₁ + x₂) y
      = haarAvgInner R x₁ y + haarAvgInner R x₂ y := by
  unfold haarAvgInner
  rw [← integral_add (haarAvgInner_integrable R hR x₁ y)
    (haarAvgInner_integrable R hR x₂ y)]
  exact integral_congr_ae (ae_of_all _ fun g => by
    show stdInner ((R g) (x₁ + x₂)) ((R g) y)
        = stdInner ((R g) x₁) ((R g) y) + stdInner ((R g) x₂) ((R g) y)
    rw [map_add, stdInner_add_left])

theorem haarAvgInner_smul_left
    (R : G → (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hR : ∀ x, Continuous fun g => (R g) x)
    (c : ℂ) (x y : ι → ℂ) :
    haarAvgInner R (c • x) y = c * haarAvgInner R x y := by
  unfold haarAvgInner
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun g => by
    show stdInner ((R g) (c • x)) ((R g) y)
        = c * stdInner ((R g) x) ((R g) y)
    rw [map_smul, stdInner_smul_left])

theorem haarAvgInner_add_right
    (R : G → (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hR : ∀ x, Continuous fun g => (R g) x)
    (x y₁ y₂ : ι → ℂ) :
    haarAvgInner R x (y₁ + y₂)
      = haarAvgInner R x y₁ + haarAvgInner R x y₂ := by
  unfold haarAvgInner
  rw [← integral_add (haarAvgInner_integrable R hR x y₁)
    (haarAvgInner_integrable R hR x y₂)]
  exact integral_congr_ae (ae_of_all _ fun g => by
    show stdInner ((R g) x) ((R g) (y₁ + y₂))
        = stdInner ((R g) x) ((R g) y₁) + stdInner ((R g) x) ((R g) y₂)
    rw [map_add, stdInner_add_right])

theorem haarAvgInner_smul_right
    (R : G → (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hR : ∀ x, Continuous fun g => (R g) x)
    (c : ℂ) (x y : ι → ℂ) :
    haarAvgInner R x (c • y)
      = (starRingEnd ℂ) c * haarAvgInner R x y := by
  unfold haarAvgInner
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun g => by
    show stdInner ((R g) x) ((R g) (c • y))
        = (starRingEnd ℂ) c * stdInner ((R g) x) ((R g) y)
    rw [map_smul, stdInner_smul_right])

theorem haarAvgInner_conj_symm
    (R : G → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) (x y : ι → ℂ) :
    haarAvgInner R y x = (starRingEnd ℂ) (haarAvgInner R x y) := by
  unfold haarAvgInner
  rw [← integral_conj]
  exact integral_congr_ae (ae_of_all _ fun g => stdInner_conj_symm _ _)

theorem haarAvgInner_isSesquilinear
    (R : G → (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hR : ∀ x, Continuous fun g => (R g) x) :
    IsSesquilinearForm (haarAvgInner R) :=
  ⟨haarAvgInner_add_left R hR, haarAvgInner_smul_left R hR,
    haarAvgInner_add_right R hR, haarAvgInner_smul_right R hR,
    haarAvgInner_conj_symm R⟩

/-- **Invariance of the Haar average.** The action is a right
action (`R (a * b) = R b ∘ R a`, hypothesis on the face), so
invariance consumes exactly the **left** invariance of Haar
measure: the integrand at `g`, applied after `R h`, is the
integrand at `h * g`. No right invariance of Haar measure is
used or asserted. -/
theorem haarAvgInner_invariant
    (R : G → (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hRmul : ∀ a b, R (a * b) = (R b) * (R a))
    (h : G) (x y : ι → ℂ) :
    haarAvgInner R ((R h) x) ((R h) y) = haarAvgInner R x y := by
  have hterm : ∀ g : G, stdInner ((R g) ((R h) x)) ((R g) ((R h) y))
      = stdInner ((R (h * g)) x) ((R (h * g)) y) := by
    intro g
    have hcomp : (R g) ((R h) x) = (R (h * g)) x := by
      rw [hRmul h g]; rfl
    have hcomp' : (R g) ((R h) y) = (R (h * g)) y := by
      rw [hRmul h g]; rfl
    rw [hcomp, hcomp']
  unfold haarAvgInner
  rw [integral_congr_ae (ae_of_all _ fun g => hterm g)]
  exact haarProb_integral_mul_left
    (fun u => stdInner ((R u) x) ((R u) y)) h

theorem haarAvgInner_self
    (R : G → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) (x : ι → ℂ) :
    haarAvgInner R x x = ((haarAvgSq R x : ℝ) : ℂ) := by
  unfold haarAvgInner haarAvgSq
  rw [integral_congr_ae (Filter.Eventually.of_forall fun g =>
    stdInner_self _)]
  exact integral_ofReal

theorem haarAvgSq_nonneg
    (R : G → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) (x : ι → ℂ) :
    0 ≤ haarAvgSq R x :=
  integral_nonneg_of_ae (ae_of_all _ fun g =>
    Finset.sum_nonneg fun i _ => pow_nonneg (norm_nonneg _) _)

/-- **Positive definiteness of the Haar average** — the
compact analogue of the finite `g = 1` term: the integrand is
continuous and strictly positive at `g = 1` (where `R 1 = 1`),
so if its Haar integral were zero it would vanish a.e.,
hence everywhere by Haar positivity on the nonempty open set
where it is nonzero — contradiction. -/
theorem haarAvgSq_pos_of_ne
    (R : G → (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hR : ∀ x, Continuous fun g => (R g) x)
    (hR1 : R 1 = 1)
    {x : ι → ℂ} (hx : x ≠ 0) : 0 < haarAvgSq R x := by
  rcases (haarAvgSq_nonneg R x).eq_or_lt with h0 | hpos
  · exfalso
    have hcont : Continuous fun g => ∑ i, ‖(R g) x i‖ ^ 2 :=
      continuous_normSq_orbit_sum R hR x
    have hint : Integrable (fun g => ∑ i, ‖(R g) x i‖ ^ 2)
        (haarSeatProb G) :=
      hcont.integrable_of_hasCompactSupport
        (isCompact_univ.of_isClosed_subset isClosed_closure
          (Set.subset_univ _))
    have hae : ∀ᵐ g ∂(haarSeatProb G), (∑ i, ‖(R g) x i‖ ^ 2) = 0 :=
      (integral_eq_zero_iff_of_nonneg
        (fun g => Finset.sum_nonneg fun i _ =>
          pow_nonneg (norm_nonneg _) _) hint).mp h0.symm
    have hopen : IsOpen {g : G | (∑ i, ‖(R g) x i‖ ^ 2) ≠ 0} :=
      isOpen_compl_singleton.preimage hcont
    have hne : (∑ i, ‖(R (1 : G)) x i‖ ^ 2) ≠ 0 := by
      have h1 : ∀ i, (R (1 : G)) x i = x i := by
        intro i
        have hx1 : (R (1 : G)) x = x := by rw [hR1]; rfl
        rw [hx1]
      simp only [h1]
      exact (Finset.sum_pos' (fun j _ => pow_nonneg (norm_nonneg _) _)
        ⟨(Classical.choose (show ∃ i, x i ≠ 0 from by
          by_contra hcon
          push_neg at hcon
          exact hx (funext hcon))),
          Finset.mem_univ _,
          pow_pos (norm_pos_iff.mpr (Classical.choose_spec
            (show ∃ i, x i ≠ 0 from by
              by_contra hcon
              push_neg at hcon
              exact hx (funext hcon)))) 2⟩).ne'
    have hpos' : 0 < haarSeatProb G {g : G | (∑ i, ‖(R g) x i‖ ^ 2) ≠ 0} :=
      hopen.measure_pos _ ⟨1, hne⟩
    have hzero : haarSeatProb G {g : G | (∑ i, ‖(R g) x i‖ ^ 2) ≠ 0} = 0 :=
      ae_iff.mp hae
    exact (ne_of_gt hpos') hzero
  · exact hpos

theorem haarAvgInner_isPosDef
    (R : G → (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hR : ∀ x, Continuous fun g => (R g) x)
    (hR1 : R 1 = 1) :
    IsPosDefForm (haarAvgInner R) := by
  intro x hx
  rw [haarAvgInner_self, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, haarAvgSq_pos_of_ne R hR hR1 hx⟩

/-- **UNITARIZATION, compact groups, Haar form.** A continuous
finite-dimensional right action of a compact group on the
seat admits an invariant inner product: the Haar-averaged
form is sesquilinear, invariant, and positive definite.
Hypotheses on the face: `R 1 = 1`, the right-action law
`R (a * b) = R b ∘ R a`, and continuity of the orbit maps.
Left invariance of Haar measure is the only invariance of
the measure that is consumed. -/
theorem unitarization_compact
    (R : G → (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hR : ∀ x, Continuous fun g => (R g) x)
    (hR1 : R 1 = 1)
    (hRmul : ∀ a b, R (a * b) = (R b) * (R a)) :
    ∃ B : (ι → ℂ) → (ι → ℂ) → ℂ,
      IsSesquilinearForm B ∧ IsInvariantForm R B ∧ IsPosDefForm B :=
  ⟨haarAvgInner R, haarAvgInner_isSesquilinear R hR,
    fun h x y => haarAvgInner_invariant R hRmul h x y,
    haarAvgInner_isPosDef R hR hR1⟩

end CompactAverage

/-! ## Kills: the shear (no invariant form at all) and the
infinite counting average (not summable) -/

section Kills

/-- The shear at level `1`: `![x 0 + x 1, x 1]` on `ℂ²`. -/
def shear (x : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![x 0 + x 1, x 1]

/-- The unipotent `ℤ`-family of shears:
`shearPow n x = ![x 0 + n * x 1, x 1]`. -/
def shearPow (n : ℤ) (x : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![x 0 + (n : ℂ) * x 1, x 1]

theorem shearPow_zero (x : Fin 2 → ℂ) : shearPow 0 x = x := by
  funext i
  fin_cases i <;> simp [shearPow]

theorem shearPow_one (x : Fin 2 → ℂ) : shearPow 1 x = shear x := by
  funext i
  fin_cases i <;> simp [shearPow, shear]

/-- The shears form a genuine representation of `ℤ`:
`shearPow (m + n) = shearPow m ∘ shearPow n`. -/
theorem shearPow_add (m n : ℤ) (x : Fin 2 → ℂ) :
    shearPow (m + n) x = shearPow m (shearPow n x) := by
  funext i
  fin_cases i <;> simp [shearPow, Int.cast_add, add_mul] <;> ring

/-- The first basis vector of `ℂ²`. -/
def unitE0 : Fin 2 → ℂ := ![1, 0]

/-- The second basis vector of `ℂ²`. -/
def unitE1 : Fin 2 → ℂ := ![0, 1]

theorem unitE0_ne_zero : unitE0 ≠ 0 := by
  intro h
  have : unitE0 0 = (0 : Fin 2 → ℂ) 0 := by rw [h]
  simp [unitE0] at this

theorem shear_unitE0 : shear unitE0 = unitE0 := by
  funext i
  fin_cases i <;> simp [shear, unitE0, unitE1]

theorem shear_unitE1 : shear unitE1 = unitE0 + unitE1 := by
  funext i
  fin_cases i <;> simp [shear, unitE0, unitE1]

/-- **KILL: the shear admits no invariant positive-definite
sesquilinear form.** Only three hypotheses on `B` are used —
right additivity (part of sesquilinearity), nonvanishing of
`B x x` for `x ≠ 0` (part of positive definiteness), and
invariance under the shear — and they are already
inconsistent: invariance at `(e₀, e₁)` gives
`B e₀ (e₀ + e₁) = B e₀ e₁`, right additivity expands the left
side to `B e₀ e₀ + B e₀ e₁`, hence `B e₀ e₀ = 0`,
contradicting nonvanishing at `e₀ ≠ 0`. The `ℤ`-representation
generated by the shear is therefore not unitarizable by any
form, averaged or otherwise: the finite/compact hypothesis
of the unitarization theorems is load-bearing. -/
theorem kill_shear_no_invariant_posdef :
    ¬ ∃ B : (Fin 2 → ℂ) → (Fin 2 → ℂ) → ℂ,
      (∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂) ∧
      (∀ x, x ≠ 0 → B x x ≠ 0) ∧
      (∀ x y, B (shear x) (shear y) = B x y) := by
  rintro ⟨B, hadd, hpos, hinv⟩
  have h := hinv unitE0 unitE1
  rw [shear_unitE0, shear_unitE1, hadd] at h
  have h00 : B unitE0 unitE0 = 0 := by
    have h' : B unitE0 unitE0 + B unitE0 unitE1 = 0 + B unitE0 unitE1 := by
      rw [zero_add]; exact h
    exact add_right_cancel h'
  exact hpos unitE0 unitE0_ne_zero h00

/-- **KILL: the counting average cannot be formed over an
infinite group.** The constant function `1` is not summable
over `ℤ`, so there is no `|G|⁻¹ ∑ g` for infinite `G`:
finiteness — or compactness, which makes Haar mass finite —
is what the averaging proofs consume. -/
theorem kill_constant_one_not_summable_int :
    ¬ Summable (fun _ : ℤ => (1 : ℝ)) := by
  intro h
  have h0 := h.tendsto_cofinite_zero
  have h10 : (1 : ℝ) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds h0
  exact one_ne_zero h10

end Kills

end ThetLogos
