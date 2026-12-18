import ThetLogos.CompactPeterWeylCompletenessSeatPin
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# CompactHaarMeasureSeatPin — the genuine Mathlib Haar measure
on a compact group, normalized to a probability measure;
the `L²` pairing it defines; character orthogonality in that
pairing via `Representation.char_orthonormal` (finite seat);
the density shadow; and the noncompact kill

**NO CLAIM. Dials 1/4, moved 0. Separate lane file: not imported
into the root, not committed, not pushed, no census change.
Zero sorry target.**

## What is new here, against the previous seats

The earlier seats were honest about their gap: `HaarL2PeterWeyl`
built the normalized Haar average only for a **finite** group
(counting measure), `CompactCharacterExpansion` assumed an
abstract expansion, and `CompactPeterWeylCompleteness` assumed
an abstract pairing — no Haar measure was constructed. This
file constructs it from Mathlib, for a **general compact
topological group** `G`:

* `haarSeatProb G = (haar univ)⁻¹ • haar`, Mathlib's
  `MeasureTheory.Measure.haar`. On a compact group `haar univ`
  is finite (compactness) and positive (Haar is positive on
  nonempty open sets), so the normalization is legitimate:
  `haarSeatProb G univ = 1`, and `haarSeatProb G` is a probability
  measure and itself a Haar measure (Haar-ness is preserved
  under positive finite scaling, `Measure.IsHaarMeasure.smul`).
  Left invariance is inherited, at the level of sets and of
  Bochner integrals.
* The genuine `L²` pairing
  `haarProbL2Inner f ψ = ∫ g, f g * conj (ψ g) ∂(haarSeatProb G)`:
  conjugate symmetry, linearity in the first slot, the exact
  identity `haarProbL2Inner f f = ((∫ g, ‖f g‖²) : ℂ)`,
  nonnegativity, and — for **continuous** `f` — positive
  definiteness, where the last step uses that Haar measure is
  positive on nonempty open sets: a continuous function that
  vanishes Haar-a.e. vanishes everywhere. No `L²` completion
  / quotient is taken; the pairing is on functions.

## Character orthogonality, via Representation and Haar

For a **finite** group (discrete, hence compact) the genuine
integral collapses to the finite normalized sum: every
singleton has `haarSeatProb`-mass `|G|⁻¹` (left invariance makes
all singletons equal and they sum to `1`), and
`integral_fintype` gives
`haarProbL2Inner f ψ = |G|⁻¹ ∑ g, f g * conj (ψ g)`.
When moreover `conj (ψ g) = ψ g⁻¹` — the hypothesis is on the
face; it holds for unitary characters (`IsUnitaryChar`) — the
pairing is exactly `charPairing` of `PeterWeylCharacterSeatPin`,
and Mathlib's `Representation.char_orthonormal`, transported
through that seat's `charPairing_irreducible`, gives
orthonormality of irreducible characters in the genuine Haar
`L²` pairing. The `conj = inv` hypothesis is **not** removable
for an arbitrary representation's character in Mathlib's
current API (no unitarization theorem is available there), and
it is not hidden.

## Density shadow, now with a genuine `L²` error

`SummableComplete φ` (the completeness seat's hypothesis —
still a hypothesis, not proved for any concrete infinite
family) implies the sup-norm density shadow
`L2DensityShadow φ`, and the sup bound now controls the
genuine pairing: an approximant within `ε` uniformly has
`haarProbL2Inner (f - approx) (f - approx)` real part
`≤ ε²`, because `haarSeatProb` is a probability measure. Density
of characters in `L²(G, Haar)` for a general compact group
(Peter–Weyl) is **not** proved: completeness of the family
remains the hypothesis that does that work, on the face.

## Kills, on the face

* **Noncompact kill (the headline fence)**: normalization is
  a compact-group phenomenon. On any **noncompact** locally
  compact group, every Haar measure has `μ univ = ∞`
  (Mathlib's `measure_univ_of_isMulLeftInvariant`), so **no**
  Haar measure on a noncompact group is a probability
  measure and no rescaling-by-`μ univ` normalization exists.
  The same statement for the concrete `haarSeatProb` cannot even
  be formed: its definition consumes `CompactSpace G`.
* **Scaling kill**: normalization is a specific scale, not a
  property of Haar-ness: `2 • haarSeatProb G` is still a Haar
  measure but has total mass `2 ≠ 1`.
* **Incomplete-family kill (density, restated in this
  file's language)**: the trivial family alone on
  `Multiplicative (ZMod 2)` has no density shadow — the sign
  character stays at uniform distance `≥ 1/2` from every
  constant expansion (`kill_finite_only_no_density_shadow`,
  imported). Finiteness of a family does not give density.

## Fence

Nothing here proves Peter–Weyl completeness for a general
compact group, constructs the `L²` completion or its
orthonormal basis, treats matrix coefficients beyond the
one-dimensional / character level of the previous seats, or
is a continuum Yang–Mills, Osterwalder–Schrader, or mass-gap
statement. Those remain FRONTIER.
-/

namespace ThetLogos

open MeasureTheory Finset
open scoped ENNReal

section CompactHaar

variable {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G]

/-- The **normalized Haar measure** on a compact group:
Mathlib's Haar measure rescaled by the inverse of its total
mass. The rescaling is legitimate exactly because compactness
makes the total mass finite and Haar positivity makes it
nonzero (see the two lemmas below). -/
noncomputable def haarSeatProb (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] : Measure G :=
  (Measure.haar (Set.univ : Set G))⁻¹ • Measure.haar

theorem haar_univ_pos :
    0 < Measure.haar (Set.univ : Set G) :=
  isOpen_univ.measure_pos _ ⟨1, Set.mem_univ 1⟩

theorem haar_univ_lt_top :
    Measure.haar (Set.univ : Set G) < ∞ :=
  isCompact_univ.measure_lt_top

theorem haarSeat_univ_ne_zero :
    Measure.haar (Set.univ : Set G) ≠ 0 :=
  haar_univ_pos.ne'

theorem haarSeat_univ_ne_top :
    Measure.haar (Set.univ : Set G) ≠ ∞ :=
  haar_univ_lt_top.ne

/-- **Normalization**: the normalized Haar measure has total
mass exactly `1`. -/
theorem haarProb_univ : haarSeatProb G Set.univ = 1 := by
  unfold haarSeatProb
  rw [Measure.smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel haarSeat_univ_ne_zero haarSeat_univ_ne_top]

instance : IsProbabilityMeasure (haarSeatProb G) :=
  ⟨haarProb_univ⟩

/-- The normalized Haar measure is still a Haar measure:
positive finite rescaling preserves Haar-ness. -/
instance haarProb_isHaarMeasure : Measure.IsHaarMeasure (haarSeatProb G) :=
  Measure.IsHaarMeasure.smul _
    (ENNReal.inv_ne_zero.mpr haarSeat_univ_ne_top)
    (ENNReal.inv_ne_top.mpr haarSeat_univ_ne_zero)

/-- **Left invariance (sets)** of the normalized Haar
measure. -/
theorem haarProb_measure_preimage_mul (a : G) (s : Set G) :
    haarSeatProb G ((a * ·) ⁻¹' s) = haarSeatProb G s :=
  measure_preimage_mul (haarSeatProb G) a s

/-- **Left invariance (integrals)** of the normalized Haar
measure. -/
theorem haarProb_integral_mul_left (f : G → ℂ) (a : G) :
    ∫ g, f (a * g) ∂(haarSeatProb G) = ∫ g, f g ∂(haarSeatProb G) :=
  integral_mul_left_eq_self f a

/-- The integral of a constant is the constant: total mass
`1` at work. -/
theorem haarProb_integral_const (c : ℂ) :
    ∫ _ : G, c ∂(haarSeatProb G) = c := by
  simp

end CompactHaar

section HaarL2

variable {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G]

/-- The genuine Haar `L²` pairing on functions:
`∫ g, f g * conj (ψ g)` against the normalized Haar measure.
No completion or quotient is taken. -/
noncomputable def haarProbL2Inner (f ψ : G → ℂ) : ℂ :=
  ∫ g, f g * (starRingEnd ℂ) (ψ g) ∂(haarSeatProb G)

theorem haarProbL2Inner_apply (f ψ : G → ℂ) :
    haarProbL2Inner f ψ
      = ∫ g, f g * (starRingEnd ℂ) (ψ g) ∂(haarSeatProb G) :=
  rfl

/-- Continuous functions are integrable against the
normalized Haar (finite) measure on the compact group. -/
theorem integrable_of_continuous {f : G → ℂ}
    (hf : Continuous f) : Integrable f (haarSeatProb G) :=
  hf.integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset isClosed_closure
      (Set.subset_univ _))

/-- The squared norm of a continuous function is integrable
against the normalized Haar measure. -/
theorem integrable_normSq_of_continuous {f : G → ℂ}
    (hf : Continuous f) :
    Integrable (fun g => (‖f g‖ ^ 2 : ℝ)) (haarSeatProb G) :=
  (hf.norm.pow 2).integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset isClosed_closure
      (Set.subset_univ _))

theorem haarProbL2Inner_integrable_left {f ψ : G → ℂ}
    (hf : Continuous f) (hψ : Continuous ψ) :
    Integrable (fun g => f g * (starRingEnd ℂ) (ψ g))
      (haarSeatProb G) :=
  integrable_of_continuous (hf.mul hψ.star)

/-- Conjugate symmetry of the Haar `L²` pairing. -/
theorem haarProbL2Inner_conj_symm (f ψ : G → ℂ) :
    (starRingEnd ℂ) (haarProbL2Inner f ψ)
      = haarProbL2Inner ψ f := by
  unfold haarProbL2Inner
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with g
  simp [map_mul, mul_comm]

/-- Linearity of the Haar `L²` pairing in its first slot,
for continuous functions. -/
theorem haarProbL2Inner_add_left {f₁ f₂ ψ : G → ℂ}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (hψ : Continuous ψ) :
    haarProbL2Inner (fun g => f₁ g + f₂ g) ψ
      = haarProbL2Inner f₁ ψ + haarProbL2Inner f₂ ψ := by
  unfold haarProbL2Inner
  rw [← integral_add
    (haarProbL2Inner_integrable_left h₁ hψ)
    (haarProbL2Inner_integrable_left h₂ hψ)]
  apply integral_congr_ae
  filter_upwards with g
  ring

/-- Scalar linearity of the Haar `L²` pairing in its first
slot. -/
theorem haarProbL2Inner_smul_left (c : ℂ) (f ψ : G → ℂ) :
    haarProbL2Inner (fun g => c * f g) ψ
      = c * haarProbL2Inner f ψ := by
  unfold haarProbL2Inner
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with g
  ring

/-- **Exact self-pairing**: the Haar `L²` self-pairing is
the cast of the integral of the squared norm. -/
theorem haarProbL2Inner_self (f : G → ℂ) :
    haarProbL2Inner f f
      = ((∫ g, ‖f g‖ ^ 2 ∂(haarSeatProb G) : ℝ) : ℂ) := by
  unfold haarProbL2Inner
  rw [integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)]
  · exact integral_ofReal
  · rw [show f g * (starRingEnd ℂ) (f g)
        = (starRingEnd ℂ) (f g) * f g from by ring,
      Complex.conj_mul']
    push_cast
    rfl

theorem haarProbL2Inner_self_nonneg (f : G → ℂ) :
    0 ≤ (haarProbL2Inner f f).re
      ∧ (haarProbL2Inner f f).im = 0 := by
  rw [haarProbL2Inner_self]
  constructor
  · rw [Complex.ofReal_re]
    exact integral_nonneg fun g => pow_nonneg (norm_nonneg _) _
  · rw [Complex.ofReal_im]

/-- **Positive definiteness for continuous functions**: the
Haar `L²` self-pairing of a continuous function vanishes
only for the zero function. The last step — a.e. vanishing
implies everywhere vanishing — is exactly Haar positivity
on nonempty open sets. -/
theorem haarProbL2Inner_self_eq_zero_of_continuous
    {f : G → ℂ} (hf : Continuous f) :
    haarProbL2Inner f f = 0 ↔ f = 0 := by
  constructor
  · intro h
    have hreal : (∫ g, ‖f g‖ ^ 2 ∂(haarSeatProb G) : ℝ) = 0 := by
      have h1 : haarProbL2Inner f f
          = ((∫ g, ‖f g‖ ^ 2 ∂(haarSeatProb G) : ℝ) : ℂ) :=
        haarProbL2Inner_self f
      rw [h] at h1
      exact_mod_cast h1.symm
    have hae : ∀ᵐ g ∂(haarSeatProb G), ‖f g‖ ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg
        (fun g => pow_nonneg (norm_nonneg _) _)
        (integrable_normSq_of_continuous hf)).mp hreal
    funext a
    by_contra ha
    have hopen : IsOpen {g : G | f g ≠ 0} :=
      isOpen_compl_singleton.preimage hf
    have hpos : 0 < haarSeatProb G {g : G | f g ≠ 0} :=
      hopen.measure_pos _ ⟨a, ha⟩
    have hzero : haarSeatProb G {g : G | f g ≠ 0} = 0 := by
      have hset : {g : G | f g ≠ 0}
          = {g : G | ‖f g‖ ^ 2 ≠ 0} := by
        ext g
        simp [pow_eq_zero_iff two_ne_zero, norm_eq_zero]
      rw [hset]
      exact ae_iff.mp hae
    exact (ne_of_gt hpos) hzero
  · intro h
    rw [h]
    simp [haarProbL2Inner]

/-- A uniform bound controls the genuine `L²` error: if two
continuous functions are within `ε` everywhere, the real part
of the self-pairing of their difference is at most `ε²` —
the probability normalization is what makes the constant
exactly `ε²`. -/
theorem haarProbL2Inner_self_re_le_of_sup {f ψ : G → ℂ}
    (hf : Continuous f) (hψ : Continuous ψ) {ε : ℝ}
    (hε : ∀ g, ‖f g - ψ g‖ ≤ ε) :
    (haarProbL2Inner (fun g => f g - ψ g)
      (fun g => f g - ψ g)).re ≤ ε ^ 2 := by
  have hcont : Continuous fun g => f g - ψ g := hf.sub hψ
  rw [haarProbL2Inner_self, Complex.ofReal_re]
  calc (∫ g, ‖f g - ψ g‖ ^ 2 ∂(haarSeatProb G))
      ≤ ∫ _, ε ^ 2 ∂(haarSeatProb G) :=
        integral_mono
          (integrable_normSq_of_continuous hcont)
          (integrable_const _)
          (fun g => pow_le_pow_left₀ (norm_nonneg _) (hε g) 2)
    _ = ε ^ 2 := by simp

end HaarL2

section FiniteBridge

variable {G : Type*} [Group G] [Fintype G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSingletonClass G]

omit [Fintype G] [MeasurableSingletonClass G] in
/-- All singletons have the same normalized Haar mass. -/
theorem haarProb_singleton_eq (a b : G) :
    haarSeatProb G {a} = haarSeatProb G {b} := by
  rw [Measure.haar_singleton _ a, Measure.haar_singleton _ b]

/-- **Singletons under the normalized Haar measure on a
finite group**: each has mass `|G|⁻¹`. Left invariance makes
them all equal; they are `|G|` in number and sum to `1`. -/
theorem haarProb_singleton (a : G) :
    haarSeatProb G {a} = (Fintype.card G : ℝ≥0∞)⁻¹ := by
  have hsum : ∑ b : G, haarSeatProb G {b} = 1 := by
    have h := MeasureTheory.sum_measure_singleton
      (μ := haarSeatProb G) (s := (Finset.univ : Finset G))
    simp only [Finset.coe_univ, haarProb_univ] at h
    exact h
  have hall : ∀ b : G, haarSeatProb G {b} = haarSeatProb G {a} := fun b =>
    haarProb_singleton_eq b a
  rw [Finset.sum_congr rfl (fun b _ => hall b), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard : (Fintype.card G : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  have hcardtop : (Fintype.card G : ℝ≥0∞) ≠ ∞ :=
    ENNReal.natCast_ne_top _
  calc haarSeatProb G {a}
      = (Fintype.card G : ℝ≥0∞)⁻¹
          * ((Fintype.card G : ℝ≥0∞) * haarSeatProb G {a}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hcard hcardtop,
          one_mul]
    _ = (Fintype.card G : ℝ≥0∞)⁻¹ := by rw [hsum, mul_one]

theorem haarSeatProb_real_singleton (a : G) :
    (haarSeatProb G).real {a} = (Fintype.card G : ℝ)⁻¹ := by
  rw [Measure.real, haarProb_singleton]
  simp

/-- **The genuine Haar integral on a finite group is the
normalized counting sum**: `haarProbL2Inner` is the finite
seat's Haar pairing, now derived from the actual measure. -/
theorem haarProbL2Inner_eq_sum (f ψ : G → ℂ) :
    haarProbL2Inner f ψ
      = (Fintype.card G : ℂ)⁻¹
        * ∑ g, f g * (starRingEnd ℂ) (ψ g) := by
  unfold haarProbL2Inner
  rw [MeasureTheory.integral_fintype Integrable.of_finite]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [haarSeatProb_real_singleton, Complex.real_smul]
  push_cast
  ring

/-- Under the face hypothesis `conj (ψ g) = ψ g⁻¹` — true for
unitary characters — the genuine Haar `L²` pairing on a
finite group **is** `charPairing`. -/
theorem haarProbL2Inner_eq_charPairing (f ψ : G → ℂ)
    (hψ : ∀ g, (starRingEnd ℂ) (ψ g) = ψ g⁻¹) :
    haarProbL2Inner f ψ = charPairing f ψ := by
  rw [haarProbL2Inner_eq_sum]
  unfold charPairing
  have hcard : (Fintype.card G : ℂ) = (Nat.card G : ℂ) := by
    exact_mod_cast Fintype.card_eq_nat_card
  rw [hcard]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [hψ g]

theorem haarProbL2Inner_eq_charPairing_of_unitary
    (f : G → ℂ) {ψ : G → ℂ} (hψ : IsUnitaryChar ψ) :
    haarProbL2Inner f ψ = charPairing f ψ :=
  haarProbL2Inner_eq_charPairing f ψ fun g => (hψ.inv g).symm

variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W]
  (ρ : Representation ℂ G V) (σ : Representation ℂ G W)

open scoped Classical in
/-- **Character orthogonality in the genuine Haar `L²`
pairing** (finite group): irreducible characters are
orthonormal, via `Representation.char_orthonormal` transported
through `charPairing_irreducible`. The hypothesis
`conj (σ.character g) = σ.character g⁻¹` is on the face: it
is the unitarity input Mathlib's API does not supply for an
arbitrary representation, and it is not hidden. -/
theorem haarProbL2Inner_char_irreducible
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ]
    (hσ : ∀ g, (starRingEnd ℂ) (σ.character g)
      = σ.character g⁻¹) :
    haarProbL2Inner ρ.character σ.character
      = if Nonempty (Representation.Equiv σ ρ) then 1 else 0 := by
  rw [haarProbL2Inner_eq_charPairing _ _ hσ]
  exact charPairing_irreducible ρ σ

open scoped Classical in
/-- Self-orthonormality of an irreducible character in the
genuine Haar `L²` pairing, under the same face hypothesis. -/
theorem haarProbL2Inner_char_self_irreducible
    [Representation.IsIrreducible ρ]
    (hρ : ∀ g, (starRingEnd ℂ) (ρ.character g)
      = ρ.character g⁻¹) :
    haarProbL2Inner ρ.character ρ.character = 1 := by
  rw [haarProbL2Inner_eq_charPairing _ _ hρ]
  exact charPairing_self_irreducible ρ

end FiniteBridge

section DensityShadow

variable {G ι : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [DecidableEq ι]

/-- **Density shadow with a genuine Haar `L²` error bound.**
Under summable completeness of a unitary-character family
(a hypothesis, as in the completeness seat), every continuous
class function is approximated by finite expansions with
uniform error `< ε`, and the genuine Haar `L²` self-pairing
of the error has real part `≤ ε²` and imaginary part `0`.
Completeness is the input; no Peter–Weyl theorem for a
concrete infinite family is proved or claimed. -/
theorem haar_density_shadow_L2 (φ : ι → G → ℂ)
    (hchar : ∀ i, IsUnitaryChar (φ i))
    (hcont : ∀ i, Continuous (φ i))
    (hcomp : SummableComplete φ)
    (f : G → ℂ) (hf : Continuous f)
    (hclass : ∀ a g : G, f (a * g * a⁻¹) = f g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ι) (c : ι → ℂ),
      (∀ g, ‖f g - ∑ i ∈ s, c i * φ i g‖ < ε)
        ∧ (haarProbL2Inner (fun g => f g - ∑ i ∈ s, c i * φ i g)
            (fun g => f g - ∑ i ∈ s, c i * φ i g)).re ≤ ε ^ 2
        ∧ (haarProbL2Inner (fun g => f g - ∑ i ∈ s, c i * φ i g)
            (fun g => f g - ∑ i ∈ s, c i * φ i g)).im = 0 := by
  obtain ⟨s, c, hsup⟩ :=
    density_of_summableComplete φ hchar hcomp f hf hclass ε hε
  have hcontapprox : Continuous fun g => ∑ i ∈ s, c i * φ i g := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (hcont i)
  refine ⟨s, c, hsup,
    haarProbL2Inner_self_re_le_of_sup hf hcontapprox
      (fun g => le_of_lt (hsup g)),
    (haarProbL2Inner_self_nonneg _).2⟩

end DensityShadow

section Kills

variable {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G]

/-- **Scaling kill**: `2 • haarSeatProb G` is a Haar measure with
total mass `2 ≠ 1`. Normalization is a specific scale. -/
theorem kill_smul_two_haarProb_not_probability :
    (2 : ℝ≥0∞) • haarSeatProb G ≠ haarSeatProb G
      ∧ ((2 : ℝ≥0∞) • haarSeatProb G) Set.univ = 2 := by
  constructor
  · intro h
    have h1 := congrArg (fun μ : Measure G => μ Set.univ) h
    simp [Measure.smul_apply] at h1
  · simp [Measure.smul_apply]

end Kills

section NoncompactKill

variable {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [LocallyCompactSpace G] [NoncompactSpace G]

/-- **Noncompact kill**: on a noncompact locally compact
group, **no** Haar measure is a probability measure — every
one has infinite total mass
(`measure_univ_of_isMulLeftInvariant`). Hence the
`haarSeatProb` normalization, which divides by the total mass,
exists only in the compact seat; there is no normalized
Haar probability measure on a noncompact group. -/
theorem kill_no_probability_haar_of_noncompact
    (μ : Measure G) [Measure.IsHaarMeasure μ] :
    ¬ IsProbabilityMeasure μ := by
  intro hprob
  have hinf : μ Set.univ = ∞ :=
    measure_univ_of_isMulLeftInvariant μ
  rw [hprob.measure_univ] at hinf
  exact ENNReal.one_ne_top hinf

end NoncompactKill

section FiniteFamilyKill

/-- **Incomplete-family kill, in this file's density
language**: the trivial family alone on
`Multiplicative (ZMod 2)` has no `L2DensityShadow` — restated
from the completeness seat's kill, so the fence is visible
from the Haar seat itself. A finite family, however nice,
does not give density on a compact group. -/
theorem kill_trivial_family_no_density_shadow :
    ¬ L2DensityShadow
        (fun _ : Unit => fun _ : Multiplicative (ZMod 2) =>
          (1 : ℂ)) :=
  kill_finite_only_no_density_shadow

end FiniteFamilyKill

end ThetLogos
