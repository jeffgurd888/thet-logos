import Mathlib.RepresentationTheory.Character
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# PeterWeylCharacterSeatPin — finite character orthogonality seat

**NO CLAIM. Dials 1/4, moved 0. Separate lane file: not imported
into the root, not committed, not pushed, no census change.
Zero sorry target.**

## What stands (finite group only)

For a **finite** group `G` and finite-dimensional complex
representations, this file pins the finite-group shadow of the
Peter–Weyl input that `LatticePositivity` names as missing for a
general compact gauge group:

* the normalized character pairing
  `⟨χ, ψ⟩ = |G|⁻¹ ∑ g, χ g * ψ g⁻¹`;
* its orthonormality on irreducible representations (Mathlib's
  `Representation.char_orthonormal`, over `ℂ`, where `|G|` is
  automatically invertible — no characteristic hypothesis is
  needed or hidden);
* the average-character / invariants identity and the
  scalar-product / intertwining-dimension identity;
* coefficient extraction for a finite expansion in pairwise
  orthonormal characters, and uniqueness of such coefficients;
* **transfer-kernel positivity from a character/feature
  expansion**: a kernel
  `K x y = ∑ i, c i * conj (Φ i x) * Φ i y` with real
  coefficients `c i ≥ 0` has quadratic form exactly
  `∑ i, c i * ‖∑ y, Φ i y * F y‖²`, hence nonnegative. Applied
  with `Φ i = χ i` this is the Gram form a nonnegative character
  expansion feeds into the Gram criterion of `LatticePositivity`
  (`osForm_nonneg_of_gram`) at a finite seat.

## Kills, on the face (missing inputs are essential)

* **Irreducibility cannot be dropped**: the trivial
  representation on `ℂ × ℂ` has constant character `2` and
  self-pairing `4 ≠ 1`.
* **Orthogonality cannot be dropped** for coefficient
  extraction: duplicated features admit two different expansions
  of the same function.
* **The sign of the coefficients cannot be dropped** in general:
  one feature with coefficient `-1` gives quadratic form `-1`.
  (Nonnegativity is sufficient, not claimed necessary when
  features are linearly dependent.)
* **Positivity gives no gap**: the zero kernel satisfies every
  positivity statement here and admits no positive coercivity
  constant.

## Fence

Finite group, finite-dimensional representations, finite feature
family only. This is **not** Peter–Weyl for a general compact
group: no matrix-coefficient orthogonality, no completeness of
characters in class functions, no Haar integral, and nothing
here is a continuum Yang–Mills, Osterwalder–Schrader, or
mass-gap statement. Deriving a nonnegative character expansion
of an actual Wilson crossing weight for a compact gauge group
remains FRONTIER, exactly as `LatticePositivity` records.
-/

namespace ThetLogos

open Finset

section CharacterPairing

variable {G : Type*} [Group G] [Fintype G]

/-- The normalized character pairing on a finite group:
`|G|⁻¹ ∑ g, χ g * ψ g⁻¹`. The inverse in the second slot is
Mathlib's convention (`Representation.char_orthonormal`); for
unitary characters `ψ g⁻¹ = conj (ψ g)`, but unitarity is not
assumed anywhere in this section. -/
noncomputable def charPairing (χ ψ : G → ℂ) : ℂ :=
  (Nat.card G : ℂ)⁻¹ * ∑ g : G, χ g * ψ g⁻¹

theorem charPairing_apply (χ ψ : G → ℂ) :
    charPairing χ ψ = (Nat.card G : ℂ)⁻¹ * ∑ g : G, χ g * ψ g⁻¹ :=
  rfl

theorem charPairing_add_left (χ₁ χ₂ ψ : G → ℂ) :
    charPairing (χ₁ + χ₂) ψ = charPairing χ₁ ψ + charPairing χ₂ ψ := by
  simp [charPairing, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

theorem charPairing_smul_left (c : ℂ) (χ ψ : G → ℂ) :
    charPairing (c • χ) ψ = c * charPairing χ ψ := by
  simp only [charPairing, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  ring

theorem charPairing_sum_left {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (χ : ι → G → ℂ) (ψ : G → ℂ) :
    charPairing (fun g => ∑ i, c i * χ i g) ψ
      = ∑ i, c i * charPairing (χ i) ψ := by
  have hrhs : (∑ i, c i * charPairing (χ i) ψ)
      = (Nat.card G : ℂ)⁻¹ * ∑ i, c i * ∑ g, χ i g * ψ g⁻¹ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [charPairing_apply]
    ring
  rw [hrhs, charPairing_apply]
  congr 1
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro g _
  ring

theorem charPairing_sum_right {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (χ : G → ℂ) (ψ : ι → G → ℂ) :
    charPairing χ (fun g => ∑ i, c i * ψ i g)
      = ∑ i, c i * charPairing χ (ψ i) := by
  have hrhs : (∑ i, c i * charPairing χ (ψ i))
      = (Nat.card G : ℂ)⁻¹ * ∑ i, c i * ∑ g, χ g * ψ i g⁻¹ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [charPairing_apply]
    ring
  rw [hrhs, charPairing_apply]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro g _
  ring

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (ρ : Representation ℂ G V) (σ : Representation ℂ G W)

open scoped Classical in
/-- **Finite character orthogonality (Peter–Weyl shadow).**
Irreducible characters of a finite group are orthonormal for
`charPairing`: the pairing is `1` if the representations are
equivalent and `0` otherwise. Over `ℂ` the invertibility of
`|G|` is automatic. -/
theorem charPairing_irreducible [Representation.IsIrreducible ρ]
    [Representation.IsIrreducible σ] :
    charPairing ρ.character σ.character
      = if Nonempty (Representation.Equiv σ ρ) then 1 else 0 := by
  haveI : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
  exact Representation.char_orthonormal ρ σ

theorem charPairing_self_irreducible [Representation.IsIrreducible ρ] :
    charPairing ρ.character ρ.character = 1 := by
  rw [charPairing_irreducible ρ ρ,
    ite_eq_left ⟨Representation.Equiv.refl ρ⟩]

theorem charPairing_eq_zero_of_not_equiv [Representation.IsIrreducible ρ]
    [Representation.IsIrreducible σ]
    (h : ¬ Nonempty (Representation.Equiv σ ρ)) :
    charPairing ρ.character σ.character = 0 := by
  rw [charPairing_irreducible ρ σ, ite_eq_right h]

theorem charPairing_comm_irreducible [Representation.IsIrreducible ρ]
    [Representation.IsIrreducible σ] :
    charPairing ρ.character σ.character
      = charPairing σ.character ρ.character := by
  rw [charPairing_irreducible ρ σ, charPairing_irreducible σ ρ]
  by_cases h : Nonempty (Representation.Equiv σ ρ)
  · obtain ⟨φ⟩ := h
    rw [ite_eq_left ⟨φ⟩, ite_eq_left ⟨φ.symm⟩]
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨φ⟩
    exact h ⟨φ.symm⟩

/-- The average of a character against the trivial character is
the dimension of the invariant subspace: the finite projection
shadow of Peter–Weyl averaging. -/
theorem charPairing_one_right :
    charPairing ρ.character (fun _ => 1)
      = (Module.finrank ℂ (Representation.invariants ρ) : ℂ) := by
  haveI : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
  simpa [charPairing] using
    Representation.card_inv_mul_sum_char_eq_finrank ρ

/-- The character pairing computes the dimension of the
intertwining space, with no irreducibility hypothesis. -/
theorem charPairing_eq_finrank_intertwining :
    charPairing σ.character ρ.character
      = (Module.finrank ℂ (Representation.IntertwiningMap ρ σ) : ℂ) := by
  haveI : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
  exact Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ σ

theorem character_one_eq_finrank :
    ρ.character 1 = (Module.finrank ℂ V : ℂ) :=
  Representation.char_one ρ

/-- Characters are class functions. -/
theorem character_conj (g h : G) :
    ρ.character (h * g * h⁻¹) = ρ.character g :=
  Representation.char_conj ρ g h

/-- The dual character reads the inverse, which is why the
pairing's second slot is `ψ g⁻¹`. -/
theorem character_dual (g : G) :
    ρ.dual.character g = ρ.character g⁻¹ :=
  Representation.char_dual ρ g

end CharacterPairing

section CoefficientExtraction

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- **Coefficient extraction.** In a finite expansion in pairwise
orthonormal characters (pairing `δᵢⱼ`), the pairing against
`χ j` recovers the coefficient `c j` exactly. This is the step
that turns an orthogonality input into expansion coefficients. -/
theorem charExpansion_coeff_eq_pairing
    (χ : ι → G → ℂ) (c : ι → ℂ)
    (horth : ∀ i j, charPairing (χ i) (χ j) = if i = j then 1 else 0)
    (j : ι) :
    charPairing (fun g => ∑ i, c i * χ i g) (χ j) = c j := by
  rw [charPairing_sum_left]
  simp [horth]

/-- Coefficients in an orthonormal character expansion are
unique. -/
theorem charExpansion_coeff_unique
    (χ : ι → G → ℂ) (c d : ι → ℂ)
    (horth : ∀ i j, charPairing (χ i) (χ j) = if i = j then 1 else 0)
    (h : (fun g => ∑ i, c i * χ i g) = fun g => ∑ i, d i * χ i g) :
    c = d := by
  funext j
  rw [← charExpansion_coeff_eq_pairing χ c horth j,
    ← charExpansion_coeff_eq_pairing χ d horth j, h]

/-- Parseval shadow for real coefficients: the self-pairing of a
real-coefficient orthonormal expansion is the sum of squares of
its coefficients, as a nonnegative real cast. -/
theorem charExpansion_self_pairing_real
    (χ : ι → G → ℂ) (c : ι → ℝ)
    (horth : ∀ i j, charPairing (χ i) (χ j) = if i = j then 1 else 0) :
    charPairing (fun g => ∑ i, (c i : ℂ) * χ i g)
        (fun g => ∑ i, (c i : ℂ) * χ i g)
      = ((∑ i, (c i) ^ 2 : ℝ) : ℂ) := by
  rw [charPairing_sum_left]
  simp_rw [charPairing_sum_right]
  simp [horth, Complex.ofReal_sum, sq]

end CoefficientExtraction

section TransferKernel

variable {ι X : Type*} [Fintype ι]

/-- The Gram kernel of a finite feature expansion with real
coefficients: `K x y = ∑ i, c i * conj (Φ i x) * Φ i y`.
With `Φ i` characters this is the character-expansion kernel;
with general features it is the finite Gram seat that
`LatticePositivity.osForm_nonneg_of_gram` consumes. -/
noncomputable def charExpansionKernel (c : ι → ℝ) (Φ : ι → X → ℂ)
    (x y : X) : ℂ :=
  ∑ i, (c i : ℂ) * (starRingEnd ℂ) (Φ i x) * Φ i y

/-- The quadratic form of a finite kernel. -/
noncomputable def kernelQuadForm [Fintype X] (K : X → X → ℂ)
    (F : X → ℂ) : ℂ :=
  ∑ x, ∑ y, (starRingEnd ℂ) (F x) * K x y * F y

theorem charExpansionKernel_hermitian (c : ι → ℝ) (Φ : ι → X → ℂ)
    (x y : X) :
    (starRingEnd ℂ) (charExpansionKernel c Φ x y)
      = charExpansionKernel c Φ y x := by
  simp only [charExpansionKernel, map_sum, map_mul,
    Complex.conj_ofReal, RCLike.conj_conj]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- **Transfer-kernel quadratic form, exact.** The quadratic form
of a character/feature expansion kernel is the coefficient-
weighted sum of squared feature pairings. No sign hypothesis is
needed for the identity. -/
theorem charExpansionKernel_quadForm_eq [Fintype X]
    (c : ι → ℝ) (Φ : ι → X → ℂ) (F : X → ℂ) :
    kernelQuadForm (charExpansionKernel c Φ) F
      = ((∑ i, c i * ‖∑ y, Φ i y * F y‖ ^ 2 : ℝ) : ℂ) := by
  have hterm : ∀ i : ι,
      (∑ x, ∑ y, (starRingEnd ℂ) (F x)
          * ((c i : ℂ) * (starRingEnd ℂ) (Φ i x) * Φ i y) * F y)
        = ((c i * ‖∑ y, Φ i y * F y‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    have hconj : (starRingEnd ℂ) (∑ y, Φ i y * F y)
        = ∑ x, (starRingEnd ℂ) (Φ i x) * (starRingEnd ℂ) (F x) := by
      simp [map_sum, map_mul]
    have hprod : (starRingEnd ℂ) (∑ y, Φ i y * F y)
          * (∑ y, Φ i y * F y)
        = ∑ x, ∑ y, (starRingEnd ℂ) (F x)
            * ((starRingEnd ℂ) (Φ i x) * Φ i y) * F y := by
      rw [hconj, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    calc (∑ x, ∑ y, (starRingEnd ℂ) (F x)
            * ((c i : ℂ) * (starRingEnd ℂ) (Φ i x) * Φ i y) * F y)
        = (c i : ℂ) * ((starRingEnd ℂ) (∑ y, Φ i y * F y)
            * (∑ y, Φ i y * F y)) := by
          rw [hprod, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _
          ring
      _ = ((c i * ‖∑ y, Φ i y * F y‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.conj_mul' (∑ y, Φ i y * F y)]
          push_cast
          ring
  unfold kernelQuadForm charExpansionKernel
  rw [Complex.ofReal_sum]
  calc (∑ x, ∑ y, (starRingEnd ℂ) (F x)
          * (∑ i, (c i : ℂ) * (starRingEnd ℂ) (Φ i x) * Φ i y) * F y)
      = ∑ x, ∑ y, ∑ i, (starRingEnd ℂ) (F x)
          * ((c i : ℂ) * (starRingEnd ℂ) (Φ i x) * Φ i y) * F y := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ x, ∑ i, ∑ y, (starRingEnd ℂ) (F x)
          * ((c i : ℂ) * (starRingEnd ℂ) (Φ i x) * Φ i y) * F y :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ i, ∑ x, ∑ y, (starRingEnd ℂ) (F x)
          * ((c i : ℂ) * (starRingEnd ℂ) (Φ i x) * Φ i y) * F y :=
        Finset.sum_comm
    _ = ∑ i, ((c i * ‖∑ y, Φ i y * F y‖ ^ 2 : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun i _ => hterm i

/-- **Transfer-kernel positivity from a character expansion.**
Nonnegative real coefficients make the expansion kernel positive
semidefinite: its quadratic form is a nonnegative real. -/
theorem charExpansionKernel_quadForm_nonneg [Fintype X]
    (c : ι → ℝ) (Φ : ι → X → ℂ) (hc : ∀ i, 0 ≤ c i) (F : X → ℂ) :
    0 ≤ (kernelQuadForm (charExpansionKernel c Φ) F).re
      ∧ (kernelQuadForm (charExpansionKernel c Φ) F).im = 0 := by
  rw [charExpansionKernel_quadForm_eq]
  constructor
  · rw [Complex.ofReal_re]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (hc i) (pow_nonneg (norm_nonneg _) _)
  · rw [Complex.ofReal_im]

/-- The diagonal of a nonnegative-coefficient expansion kernel is
a nonnegative real, pointwise. -/
theorem charExpansionKernel_diag_nonneg
    (c : ι → ℝ) (Φ : ι → X → ℂ) (hc : ∀ i, 0 ≤ c i) (x : X) :
    0 ≤ (charExpansionKernel c Φ x x).re
      ∧ (charExpansionKernel c Φ x x).im = 0 := by
  have hdiag : charExpansionKernel c Φ x x
      = ((∑ i, c i * ‖Φ i x‖ ^ 2 : ℝ) : ℂ) := by
    unfold charExpansionKernel
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (c i : ℂ) * (starRingEnd ℂ) (Φ i x) * Φ i x
        = (c i : ℂ) * ((starRingEnd ℂ) (Φ i x) * Φ i x) from by ring,
      Complex.conj_mul' (Φ i x)]
    push_cast
    ring
  rw [hdiag]
  constructor
  · rw [Complex.ofReal_re]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (hc i) (pow_nonneg (norm_nonneg _) _)
  · rw [Complex.ofReal_im]

/-- Character specialization on the group itself: a nonnegative
real expansion in characters `χ i` gives a positive
semidefinite kernel on `G`. This is the finite seat of the
character-expansion step; it does not produce the expansion for
any Wilson weight. -/
theorem characterExpansionKernel_on_group_nonneg
    {G : Type*} [Group G] [Fintype G]
    (c : ι → ℝ) (χ : ι → G → ℂ) (hc : ∀ i, 0 ≤ c i) (F : G → ℂ) :
    0 ≤ (kernelQuadForm (charExpansionKernel c χ) F).re
      ∧ (kernelQuadForm (charExpansionKernel c χ) F).im = 0 :=
  charExpansionKernel_quadForm_nonneg c χ hc F

end TransferKernel

section Kills

/-- **Kill: irreducibility cannot be dropped.** The trivial
representation on `ℂ × ℂ` has constant character `2`, and its
self-pairing is `4`, not `1`. Orthonormality is a theorem about
irreducible characters, not about characters in general. -/
theorem kill_reducible_character_not_orthonormal
    {G : Type*} [Group G] [Fintype G] :
    charPairing (Representation.trivial ℂ G (ℂ × ℂ)).character
        (Representation.trivial ℂ G (ℂ × ℂ)).character = 4 := by
  have hchar : ∀ g : G,
      (Representation.trivial ℂ G (ℂ × ℂ)).character g = 2 := by
    intro g
    simp [Representation.character, Representation.trivial]
  simp only [charPairing, hchar]
  rw [Finset.sum_const, Finset.card_univ]
  have hcard : (Nat.card G : ℂ) ≠ 0 := by
    exact_mod_cast Nat.card_pos.ne'
  rw [Fintype.card_eq_nat_card]
  field_simp
  ring

/-- **Kill: orthogonality cannot be dropped** for coefficient
extraction. Duplicated constant features on the trivial group
admit two different expansions of the same function, so
coefficients are not determined without the orthogonality
input. -/
theorem kill_duplicate_features_coeff_not_unique :
    (fun _ : Unit => ∑ i : Fin 2, (if i = 0 then (1 : ℂ) else 0)
        * (fun _ : Unit => (1 : ℂ)) ())
      = (fun _ : Unit => ∑ i : Fin 2, (if i = 1 then (1 : ℂ) else 0)
        * (fun _ : Unit => (1 : ℂ)) ())
    ∧ (if (0 : Fin 2) = 0 then (1 : ℂ) else 0)
        ≠ (if (0 : Fin 2) = 1 then (1 : ℂ) else 0) := by
  constructor
  · funext _
    simp
  · norm_num

/-- **Kill: the coefficient sign cannot be dropped** in general.
A single feature with coefficient `-1` has quadratic form `-1`
on the constant observable. -/
theorem kill_negative_coefficient_kernel_not_nonneg :
    kernelQuadForm
        (charExpansionKernel (fun _ : Fin 1 => (-1 : ℝ))
          (fun _ : Fin 1 => fun _ : Fin 1 => (1 : ℂ)))
        (fun _ : Fin 1 => (1 : ℂ)) = -1 := by
  simp [kernelQuadForm, charExpansionKernel]

/-- **Kill: positivity gives no gap.** The zero kernel is
positive semidefinite by the theorem above and admits no
positive coercivity constant, so transfer positivity alone
implies no spectral gap. -/
theorem kill_zero_kernel_no_coercivity :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ F : Fin 1 → ℂ,
        ε * (∑ x, ‖F x‖ ^ 2)
          ≤ (kernelQuadForm
              (charExpansionKernel (fun _ : Fin 1 => (0 : ℝ))
                (fun _ : Fin 1 => fun _ : Fin 1 => (1 : ℂ))) F).re := by
  rintro ⟨ε, hε, h⟩
  have h1 := h (fun _ : Fin 1 => (1 : ℂ))
  simp [kernelQuadForm, charExpansionKernel] at h1
  linarith

end Kills

end ThetLogos
