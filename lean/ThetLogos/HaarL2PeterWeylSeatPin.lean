import ThetLogos.CompactPeterWeylCompletenessSeatPin

/-!
# HaarL2PeterWeylSeatPin — concrete Haar `L²` on a finite group:
Peter–Weyl completeness in the delta basis, character
extraction through the Haar pairing, exact density, and the
infinite-group kills

**NO CLAIM. Dials 1/4, moved 0. Separate lane file: not imported
into the root, not committed, not pushed, no census change.
Zero sorry target.**

## The seat, stated exactly

The compact seat (`CompactPeterWeylCompletenessSeatPin`) assumed
a pairing and summable completeness as hypotheses and never
constructed Haar measure. For a **finite** group `G` everything
is concrete and this file constructs it:

* the normalized Haar average
  `haarAvg f = |G|⁻¹ ∑ g, f g` — proved left invariant, right
  invariant, and inversion invariant, with `haarAvg 1 = 1`;
* the counting pairing `countingL2Inner f ψ = ∑ g, f g * conj (ψ g)`
  and the Haar `L²` pairing
  `haarL2Inner f ψ = |G|⁻¹ * countingL2Inner f ψ`, proved
  conjugate-symmetric, linear in the first slot, conjugate-linear
  in the second, and positive definite
  (`haarL2Inner f f = 0 ↔ f = 0`, over the real norm-square sum);
* the **delta basis** `deltaFun a = (if · = a then 1 else 0)`:
  counting-orthonormal exactly, Haar-orthonormal up to the
  explicit factor `|G|⁻¹` (the normalization is tracked, not
  hidden).

## Peter–Weyl completeness, concrete (finite group)

* **Completeness**: every `f : G → ℂ` is *exactly* the finite
  expansion `f = ∑ a, f a • deltaFun a`. No hypothesis on `f`,
  no limit, no class-function restriction — on a finite group
  the delta basis spans everything, and this is proved, not
  assumed.
* **Extraction**: the delta coefficient is read off by the
  pairings themselves: `countingL2Inner f (deltaFun a) = f a`
  and `haarL2Inner f (deltaFun a) = |G|⁻¹ * f a`. Delta
  coefficients are unique.
* **Parseval (delta)**: `countingL2Inner f f = ∑ a, ‖f a‖²`
  as a real cast, and the Haar version is `|G|⁻¹` times it.
* **Character form**: for a unitary character the Haar pairing
  *is* the character pairing (`haarL2Inner_eq_charPairing_of_unitary`,
  since `ψ g⁻¹ = conj (ψ g)`), so a Haar-orthonormal character
  family extracts its coefficients through `haarL2Inner`, and a
  complete character family (`ExpansionComplete`, the grouping
  seat's predicate) has its coefficients extracted and satisfies
  Parseval. Completeness of a *character* family remains a
  hypothesis on that family — the unconditional completeness
  proved here is the delta basis's.
* **Density is exact**: `HaarDensity` (uniform pointwise
  approximation by finite expansions) follows from completeness
  with error `0`, and for the delta family it holds
  unconditionally. On a finite group density collapses to
  equality; nothing here is an approximation theorem for an
  infinite group.

## Kills, on the face

* **Infinite kill (the headline fence)**: finite delta
  expansions do **not** extend to infinite groups. On
  `Multiplicative ℤ` the constant function `1` is not a finite
  delta expansion supported on any finset — a finite expansion
  vanishes off its support and `1` does not. Exact finite
  completeness is a finite-group phenomenon; infinite compact
  Peter–Weyl (density of matrix coefficients in `L²(G, Haar)`
  for a general compact `G`, Haar measure on a non-finite
  group, infinite orthonormal families) is **not claimed** and
  remains FRONTIER.
* **Normalization kill**: on `Multiplicative (ZMod 2)` the
  delta function at `1` has Haar self-pairing `1/2 ≠ 1`:
  the delta basis is counting-orthonormal, *not*
  Haar-orthonormal — dropping the `|G|⁻¹` factor breaks
  orthonormality.
* **Incomplete-family kill**: the constant family alone on
  `Multiplicative (ZMod 2)` is neither complete nor dense for
  the Haar pairings: the sign character is at uniform distance
  `≥ 1/2` from every constant expansion (restated in this
  file's density language).

## Fence

Finite groups only: finite sums, counting measure, normalized
counting (Haar) average. No Haar measure on an infinite or
general compact group is constructed, no `L²` completion is
taken, no Peter–Weyl theorem for infinite compact groups is
proved or claimed, and nothing here is a continuum
Yang–Mills, Osterwalder–Schrader, or mass-gap statement.
-/

namespace ThetLogos

open Finset

section DeltaGeneral

variable {G : Type*} [Group G] [DecidableEq G]

/-- The delta function at `a`: `1` at `a`, `0` elsewhere.
Defined for any group; its completeness is finite-only
(see the infinite kill). -/
def deltaFun (a : G) : G → ℂ :=
  fun g => if g = a then 1 else 0

theorem deltaFun_self (a : G) : deltaFun a a = 1 := by
  simp [deltaFun]

theorem deltaFun_of_ne {a g : G} (h : g ≠ a) : deltaFun a g = 0 := by
  simp [deltaFun, h]

end DeltaGeneral

section HaarFinite

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The normalized Haar average on a finite group:
`|G|⁻¹ ∑ g, f g`. -/
noncomputable def haarAvg (f : G → ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ g, f g

/-- The counting `L²` pairing: `∑ g, f g * conj (ψ g)`. -/
noncomputable def countingL2Inner (f ψ : G → ℂ) : ℂ :=
  ∑ g, f g * (starRingEnd ℂ) (ψ g)

/-- The Haar `L²` pairing: the counting pairing normalized
by `|G|⁻¹`. -/
noncomputable def haarL2Inner (f ψ : G → ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * countingL2Inner f ψ

theorem haarL2Inner_eq (f ψ : G → ℂ) :
    haarL2Inner f ψ
      = (Fintype.card G : ℂ)⁻¹ * countingL2Inner f ψ :=
  rfl

theorem card_complex_ne_zero : (Fintype.card G : ℂ) ≠ 0 := by
  exact_mod_cast Fintype.card_pos.ne'

theorem haarAvg_const (c : ℂ) : haarAvg (fun _ : G => c) = c := by
  unfold haarAvg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ card_complex_ne_zero, one_mul]

theorem haarAvg_one : haarAvg (fun _ : G => (1 : ℂ)) = 1 :=
  haarAvg_const 1

/-- **Left Haar invariance**: averaging `f (a * ·)` is
averaging `f`. -/
theorem haarAvg_left_invariant (f : G → ℂ) (a : G) :
    haarAvg (fun g => f (a * g)) = haarAvg f := by
  unfold haarAvg
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft a) f

/-- **Right Haar invariance**: averaging `f (· * a)` is
averaging `f`. -/
theorem haarAvg_right_invariant (f : G → ℂ) (a : G) :
    haarAvg (fun g => f (g * a)) = haarAvg f := by
  unfold haarAvg
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight a) f

/-- **Inversion invariance** of the Haar average. -/
theorem haarAvg_inv_invariant (f : G → ℂ) :
    haarAvg (fun g => f g⁻¹) = haarAvg f := by
  unfold haarAvg
  congr 1
  exact Equiv.sum_comp (Equiv.inv G) f

theorem haarAvg_add (f ψ : G → ℂ) :
    haarAvg (fun g => f g + ψ g) = haarAvg f + haarAvg ψ := by
  simp [haarAvg, Finset.sum_add_distrib, mul_add]

theorem countingL2Inner_add_left (f₁ f₂ ψ : G → ℂ) :
    countingL2Inner (fun g => f₁ g + f₂ g) ψ
      = countingL2Inner f₁ ψ + countingL2Inner f₂ ψ := by
  simp [countingL2Inner, add_mul, Finset.sum_add_distrib]

theorem countingL2Inner_smul_left (c : ℂ) (f ψ : G → ℂ) :
    countingL2Inner (fun g => c * f g) ψ
      = c * countingL2Inner f ψ := by
  simp only [countingL2Inner, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  ring

theorem countingL2Inner_conj_symm (f ψ : G → ℂ) :
    (starRingEnd ℂ) (countingL2Inner f ψ)
      = countingL2Inner ψ f := by
  simp only [countingL2Inner, map_sum, map_mul, RCLike.conj_conj]
  apply Finset.sum_congr rfl
  intro g _
  ring

theorem haarL2Inner_conj_symm (f ψ : G → ℂ) :
    (starRingEnd ℂ) (haarL2Inner f ψ) = haarL2Inner ψ f := by
  unfold haarL2Inner
  rw [map_mul, countingL2Inner_conj_symm]
  congr 1
  simp

/-- The counting self-pairing is the sum of norm squares,
as a real cast. -/
theorem countingL2Inner_self (f : G → ℂ) :
    countingL2Inner f f
      = ((∑ g, ‖f g‖ ^ 2 : ℝ) : ℂ) := by
  unfold countingL2Inner
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [show f g * (starRingEnd ℂ) (f g)
      = (starRingEnd ℂ) (f g) * f g from by ring,
    Complex.conj_mul']
  push_cast
  rfl

theorem countingL2Inner_self_nonneg (f : G → ℂ) :
    0 ≤ (countingL2Inner f f).re
      ∧ (countingL2Inner f f).im = 0 := by
  rw [countingL2Inner_self]
  constructor
  · rw [Complex.ofReal_re]
    exact Finset.sum_nonneg fun g _ => pow_nonneg (norm_nonneg _) _
  · rw [Complex.ofReal_im]

/-- **Positive definiteness (counting)**: the self-pairing
vanishes only for the zero function. -/
theorem countingL2Inner_self_eq_zero (f : G → ℂ) :
    countingL2Inner f f = 0 ↔ f = 0 := by
  constructor
  · intro h
    have hre : (∑ g, ‖f g‖ ^ 2 : ℝ) = 0 := by
      have h1 := countingL2Inner_self_nonneg f
      have h2 : (countingL2Inner f f).re = 0 := by rw [h]; simp
      rw [countingL2Inner_self, Complex.ofReal_re] at h2
      exact h2
    funext g
    have hg : ‖f g‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => pow_nonneg (norm_nonneg _) _)).mp hre g
        (Finset.mem_univ g)
    simp [pow_eq_zero_iff (two_ne_zero)] at hg
    exact hg
  · intro h
    rw [h]
    simp [countingL2Inner]

/-- **Positive definiteness (Haar)**: the Haar self-pairing
vanishes only for the zero function. -/
theorem haarL2Inner_self_eq_zero (f : G → ℂ) :
    haarL2Inner f f = 0 ↔ f = 0 := by
  unfold haarL2Inner
  rw [mul_eq_zero, inv_eq_zero]
  constructor
  · intro h
    rcases h with h | h
    · exact absurd h card_complex_ne_zero
    · exact (countingL2Inner_self_eq_zero f).mp h
  · intro h
    exact Or.inr ((countingL2Inner_self_eq_zero f).mpr h)

theorem haarL2Inner_sum_left {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (φ : ι → G → ℂ) (ψ : G → ℂ) :
    haarL2Inner (fun g => ∑ i, c i * φ i g) ψ
      = ∑ i, c i * haarL2Inner (φ i) ψ := by
  have hcount : countingL2Inner (fun g => ∑ i, c i * φ i g) ψ
      = ∑ i, c i * countingL2Inner (φ i) ψ := by
    unfold countingL2Inner
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    ring
  unfold haarL2Inner
  rw [hcount, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem haarL2Inner_sum_right_conj {ι : Type*} [Fintype ι]
    (χ : G → ℂ) (c : ι → ℂ) (ψ : ι → G → ℂ) :
    haarL2Inner χ (fun g => ∑ i, c i * ψ i g)
      = ∑ i, (starRingEnd ℂ) (c i) * haarL2Inner χ (ψ i) := by
  have hcount : countingL2Inner χ (fun g => ∑ i, c i * ψ i g)
      = ∑ i, (starRingEnd ℂ) (c i) * countingL2Inner χ (ψ i) := by
    unfold countingL2Inner
    simp only [map_sum, map_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro g _
    ring
  unfold haarL2Inner
  rw [hcount, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end HaarFinite

section DeltaBasis

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- **Counting orthonormality of the delta basis**, exact. -/
theorem countingL2Inner_delta (a b : G) :
    countingL2Inner (deltaFun a) (deltaFun b)
      = if a = b then 1 else 0 := by
  unfold countingL2Inner deltaFun
  by_cases h : a = b
  · subst h
    rw [Finset.sum_eq_single a]
    · simp
    · intro g _ hg
      simp [hg]
    · intro hmem
      exact absurd (Finset.mem_univ a) hmem
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro g _
      by_cases hg : g = a
      · subst hg
        simp [h]
      · simp [hg]

/-- **Haar orthonormality of the delta basis, up to the
normalization**: the Haar self/cross pairing is `|G|⁻¹`
times the counting one. -/
theorem haarL2Inner_delta (a b : G) :
    haarL2Inner (deltaFun a) (deltaFun b)
      = (Fintype.card G : ℂ)⁻¹ * (if a = b then 1 else 0) := by
  unfold haarL2Inner
  rw [countingL2Inner_delta]

/-- **Extraction (counting)**: pairing against a delta
function reads off the value. -/
theorem countingL2Inner_delta_extract (f : G → ℂ) (a : G) :
    countingL2Inner f (deltaFun a) = f a := by
  unfold countingL2Inner deltaFun
  rw [Finset.sum_eq_single a]
  · simp
  · intro g _ hg
    simp [hg]
  · intro hmem
    exact absurd (Finset.mem_univ a) hmem

/-- **Extraction (Haar)**: pairing against a delta function
reads off the value, scaled by `|G|⁻¹`. -/
theorem haarL2Inner_delta_extract (f : G → ℂ) (a : G) :
    haarL2Inner f (deltaFun a)
      = (Fintype.card G : ℂ)⁻¹ * f a := by
  unfold haarL2Inner
  rw [countingL2Inner_delta_extract]

/-- **Peter–Weyl completeness, concrete**: every function on
a finite group is exactly its finite delta expansion.
Unconditional — no hypothesis on `f`. -/
theorem delta_expansion_complete (f : G → ℂ) :
    f = fun g => ∑ a, f a * deltaFun a g := by
  funext g
  rw [Finset.sum_eq_single g]
  · simp [deltaFun]
  · intro a _ ha
    have hga : g ≠ a := fun h => ha h.symm
    simp [deltaFun, hga]
  · intro hmem
    exact absurd (Finset.mem_univ g) hmem

/-- The delta family is `ExpansionComplete` (the grouping
seat's completeness predicate), unconditionally. -/
theorem delta_family_expansionComplete :
    ExpansionComplete (fun a : G => deltaFun a) := by
  intro f
  exact ⟨f, delta_expansion_complete f⟩

/-- Delta coefficients are unique: any delta expansion of
`f` has coefficients `f` itself. -/
theorem delta_coeff_unique (f : G → ℂ) (c : G → ℂ)
    (h : f = fun g => ∑ a, c a * deltaFun a g) :
    c = f := by
  funext a
  have ha : f a = ∑ b, c b * deltaFun b a := congrFun h a
  rw [Finset.sum_eq_single a] at ha
  · simp [deltaFun] at ha
    exact ha.symm
  · intro b _ hb
    have hab : a ≠ b := fun h => hb h.symm
    simp [deltaFun, hab]
  · intro hmem
    exact absurd (Finset.mem_univ a) hmem

/-- **Parseval (delta, counting)**: the counting self-pairing
is the sum of squared norms of the delta coefficients. -/
theorem parseval_delta_counting (f : G → ℂ) :
    countingL2Inner f f = ((∑ a, ‖f a‖ ^ 2 : ℝ) : ℂ) :=
  countingL2Inner_self f

/-- **Parseval (delta, Haar)**: the Haar self-pairing is
`|G|⁻¹` times the sum of squared norms. -/
theorem parseval_delta_haar (f : G → ℂ) :
    haarL2Inner f f
      = (Fintype.card G : ℂ)⁻¹ * ((∑ a, ‖f a‖ ^ 2 : ℝ) : ℂ) := by
  unfold haarL2Inner
  rw [countingL2Inner_self]

end DeltaBasis

section CharacterForm

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
  [DecidableEq G] [DecidableEq ι]

/-- **Bridge**: for a unitary character `ψ`, the Haar pairing
against `ψ` is the character pairing — `ψ g⁻¹ = conj (ψ g)`
is exactly the unitarity input. -/
theorem haarL2Inner_eq_charPairing_of_unitary
    (f : G → ℂ) {ψ : G → ℂ} (hψ : IsUnitaryChar ψ) :
    haarL2Inner f ψ = charPairing f ψ := by
  have hsum : countingL2Inner f ψ
      = ∑ g, f g * ψ g⁻¹ := by
    unfold countingL2Inner
    apply Finset.sum_congr rfl
    intro g _
    rw [← hψ.inv g]
  have hcard : (Fintype.card G : ℂ) = (Nat.card G : ℂ) := by
    exact_mod_cast Fintype.card_eq_nat_card
  unfold haarL2Inner charPairing
  rw [hsum, hcard]

/-- A Haar-orthonormal character family: orthonormality in
the Haar pairing, the form extraction consumes here. -/
def HaarOrthonormal (χ : ι → G → ℂ) : Prop :=
  ∀ i j, haarL2Inner (χ i) (χ j) = if i = j then 1 else 0

/-- **Extraction (character form)**: in a finite expansion in
a Haar-orthonormal family, the Haar pairing against `χ j`
recovers the coefficient `c j` exactly. -/
theorem haar_coeff_extraction (χ : ι → G → ℂ) (c : ι → ℂ)
    (horth : HaarOrthonormal χ) (j : ι) :
    haarL2Inner (fun g => ∑ i, c i * χ i g) (χ j) = c j := by
  have horth' : ∀ i j, haarL2Inner (χ i) (χ j)
      = if i = j then 1 else 0 := horth
  rw [haarL2Inner_sum_left]
  simp [horth']

/-- Coefficients in a Haar-orthonormal expansion are
unique. -/
theorem haar_coeff_unique (χ : ι → G → ℂ) (c d : ι → ℂ)
    (horth : HaarOrthonormal χ)
    (h : (fun g => ∑ i, c i * χ i g)
        = fun g => ∑ i, d i * χ i g) :
    c = d := by
  funext j
  rw [← haar_coeff_extraction χ c horth j,
    ← haar_coeff_extraction χ d horth j, h]

/-- **Parseval (character form)**: the Haar self-pairing of
a Haar-orthonormal expansion is the sum of the squared
norms of its coefficients, as a real cast. -/
theorem haar_parseval_expansion (χ : ι → G → ℂ) (c : ι → ℂ)
    (horth : HaarOrthonormal χ) :
    haarL2Inner (fun g => ∑ i, c i * χ i g)
        (fun g => ∑ i, c i * χ i g)
      = ((∑ i, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
  rw [haarL2Inner_sum_left]
  have hterm : ∀ i : ι,
      c i * haarL2Inner (χ i) (fun g => ∑ j, c j * χ j g)
        = ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [haarL2Inner_sum_right_conj]
    have hsum : (∑ j, (starRingEnd ℂ) (c j)
          * haarL2Inner (χ i) (χ j)) = (starRingEnd ℂ) (c i) := by
      have horth' : ∀ i j, haarL2Inner (χ i) (χ j)
          = if i = j then 1 else 0 := horth
      simp [horth']
    rw [hsum]
    rw [show c i * (starRingEnd ℂ) (c i)
        = (starRingEnd ℂ) (c i) * c i from by ring,
      Complex.conj_mul']
    push_cast
    rfl
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Complex.ofReal_sum]

/-- Haar orthonormality of irreducible characters, via the
bridge to `charPairing_irreducible`: the Haar form of the
finite Peter–Weyl orthonormality. -/
theorem haarOrthonormal_of_charOrthonormal
    (χ : ι → G → ℂ) (hunit : ∀ i, IsUnitaryChar (χ i))
    (horth : ∀ i j, charPairing (χ i) (χ j)
      = if i = j then 1 else 0) :
    HaarOrthonormal χ := by
  intro i j
  rw [haarL2Inner_eq_charPairing_of_unitary _ (hunit j)]
  exact horth i j

end CharacterForm

section Density

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
  [DecidableEq G]

/-- **Haar density** of a finite family: every function is
approximated, uniformly pointwise (hence in the Haar `L²`
pairing, which the sup bound dominates on a finite group),
by finite expansions in the family. -/
def HaarDensity (φ : ι → G → ℂ) : Prop :=
  ∀ f : G → ℂ, ∀ ε : ℝ, 0 < ε →
    ∃ c : ι → ℂ, ∀ g : G,
      ‖f g - ∑ i, c i * φ i g‖ < ε

/-- **Completeness implies density, with error `0`**: on a
finite group a complete family does not merely approximate
— it represents exactly, so density is a corollary, not an
extra analytic input. -/
theorem haarDensity_of_expansionComplete (φ : ι → G → ℂ)
    (hcomp : ExpansionComplete φ) :
    HaarDensity φ := by
  intro f ε hε
  obtain ⟨c, hc⟩ := hcomp f
  refine ⟨c, fun g => ?_⟩
  have hg : f g = ∑ i, c i * φ i g := by
    have := congrFun hc g
    simpa using this
  rw [hg, sub_self, norm_zero]
  exact hε

/-- **Density of the delta family, unconditional**: the
concrete finite Peter–Weyl density statement. -/
theorem haarDensity_delta :
    HaarDensity (fun a : G => deltaFun a) :=
  haarDensity_of_expansionComplete _
    delta_family_expansionComplete

/-- The Haar `L²` error of the delta expansion is exactly
zero: the approximating expansion *is* `f`. -/
theorem haarL2_error_delta_expansion_zero
    (f : G → ℂ) :
    haarL2Inner (fun g => f g - ∑ a, f a * deltaFun a g)
        (fun g => f g - ∑ a, f a * deltaFun a g) = 0 := by
  have hfun : (fun g => f g - ∑ a, f a * deltaFun a g) = 0 := by
    funext g
    have hg : f g = ∑ a, f a * deltaFun a g :=
      congrFun (delta_expansion_complete f) g
    show f g - (∑ a, f a * deltaFun a g) = 0
    rw [hg, sub_self]
  rw [hfun]
  simp [haarL2Inner, countingL2Inner]

end Density

section Kills

/-- **Kill: finite delta completeness does not extend to
infinite groups.** On `Multiplicative ℤ` the constant
function `1` admits no finite delta expansion: any such
expansion vanishes off its finite support, and there is a
group element outside every finset. Exact finite
completeness is finite-only; infinite compact Peter–Weyl
is not claimed. -/
theorem kill_finite_delta_not_complete_infinite :
    ¬ ∀ f : Multiplicative ℤ → ℂ,
      ∃ (s : Finset (Multiplicative ℤ))
        (c : Multiplicative ℤ → ℂ),
        f = fun g => ∑ a ∈ s, c a * deltaFun a g := by
  intro h
  obtain ⟨s, c, hc⟩ := h (fun _ => 1)
  obtain ⟨g, hg⟩ := Infinite.exists_notMem_finset s
  have hgval : (1 : ℂ) = ∑ a ∈ s, c a * deltaFun a g :=
    congrFun hc g
  have hsum : (∑ a ∈ s, c a * deltaFun a g) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    have hga : g ≠ a := fun e => hg (e ▸ ha)
    simp [deltaFun, hga]
  rw [hsum] at hgval
  exact one_ne_zero hgval

/-- **Kill: the delta basis is not Haar-orthonormal.** On
`Multiplicative (ZMod 2)` the delta function at `1` has
Haar self-pairing `1/2`, not `1`: it is counting-orthonormal
only, and the `|G|⁻¹` normalization cannot be dropped. -/
theorem kill_delta_not_haar_orthonormal :
    haarL2Inner (deltaFun (1 : Multiplicative (ZMod 2)))
        (deltaFun (1 : Multiplicative (ZMod 2)))
        = (1 / 2 : ℂ)
      ∧ haarL2Inner (deltaFun (1 : Multiplicative (ZMod 2)))
          (deltaFun (1 : Multiplicative (ZMod 2))) ≠ 1 := by
  have hcard : Fintype.card (Multiplicative (ZMod 2)) = 2 := rfl
  rw [haarL2Inner_delta, if_pos rfl, hcard]
  constructor
  · norm_num
  · norm_num

/-- **Kill: an incomplete family is not Haar-dense.** The
constant family alone on `Multiplicative (ZMod 2)`: every
expansion is constant, and the sign character stays at
uniform distance at least `1/2` from every constant. -/
theorem kill_constant_family_not_haarDense :
    ¬ HaarDensity
        (fun _ : Fin 1 => fun _ : Multiplicative (ZMod 2) =>
          (1 : ℂ)) := by
  intro hdense
  obtain ⟨c, hc⟩ := hdense wilsonSignChar (1 / 2) (by norm_num)
  have hsum : ∀ g : Multiplicative (ZMod 2),
      (∑ i : Fin 1, c i
        * (fun _ : Fin 1 => fun _ : Multiplicative (ZMod 2) =>
            (1 : ℂ)) i g) = c 0 := by
    intro g
    simp
  have hw1 : wilsonSignChar (1 : Multiplicative (ZMod 2))
      = 1 := by simp [wilsonSignChar]
  have hw2 : wilsonSignChar (Multiplicative.ofAdd 1) = -1 := by
    simp [wilsonSignChar,
      show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide]
  have h1 : ‖(1 : ℂ) - c 0‖ < 1 / 2 := by
    have h := hc 1
    rw [hsum 1, hw1] at h
    exact h
  have h2 : ‖(-1 : ℂ) - c 0‖ < 1 / 2 := by
    have h := hc (Multiplicative.ofAdd 1)
    rw [hsum (Multiplicative.ofAdd 1), hw2] at h
    exact h
  have hkey : (2 : ℝ) ≤ ‖(1 : ℂ) - c 0‖ + ‖(-1 : ℂ) - c 0‖ := by
    have hsub : ((1 : ℂ) - c 0) - ((-1 : ℂ) - c 0) = 2 := by ring
    calc (2 : ℝ) = ‖(2 : ℂ)‖ := by norm_num
      _ = ‖((1 : ℂ) - c 0) - ((-1 : ℂ) - c 0)‖ := by rw [hsub]
      _ ≤ ‖(1 : ℂ) - c 0‖ + ‖(-1 : ℂ) - c 0‖ := norm_sub_le _ _
  linarith

/-- The incomplete-family kills, bundled: the constant family
on `Multiplicative (ZMod 2)` is not complete (grouping seat)
and not Haar-dense. -/
theorem kill_constant_family_haar_bundle :
    ¬ ExpansionComplete
        (fun _ : Fin 1 => fun _ : Multiplicative (ZMod 2) =>
          (1 : ℂ))
      ∧ ¬ HaarDensity
          (fun _ : Fin 1 => fun _ : Multiplicative (ZMod 2) =>
            (1 : ℂ)) :=
  ⟨kill_constant_family_not_expansionComplete,
    kill_constant_family_not_haarDense⟩

end Kills

end ThetLogos
