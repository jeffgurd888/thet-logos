import Mathlib.Tactic
import ThetLogos.TrivialBundleInhabitantPin

/-!
# DeltaFamilyPin — non-Gaussian family next-no

Ledger 281 census (ruler) 17,269/911. NO CLAIM, dials 1/4,
move 0. Replaces "no non-Gaussian family / positivity only
at the trivial grade": the delta family, evaluation at the
zero tuple in EVERY degree, has vacuum normalization,
permutation symmetry, OS reflection positivity and Wightman
positivity (both as a squared norm), Hermiticity, and
covariance under orthogonal maps with zero translation.
Conditional on a one-point test function nonzero at zero
with its tensor squares supplied, it is NonGaussian in the
Wick-defect sense: two-point `f₀²`, four-point `f₀⁴ ≠ 3f₀⁴`.
Kill at same volume: that same witness separates it from
the trivial family, and NO bundle is claimed — translation
covariance and clustering are NOT proved for this family
(a delta at zero is moved by translation), so
`InteractingOSMeasureStatement` /
`InteractingWightmanStatement` remain unproved. NOT a
continuum interacting QFT, NOT Yang–Mills, NOT Clay.
-/
namespace ThetLogos

/-- The delta family: evaluation at the zero tuple in
every degree. -/
noncomputable def deltaFamily : (n : ℕ) → SchwingerDist n :=
  fun _ => TemperedDistribution.delta 0

/-- Delta pairing in every degree. -/
theorem deltaFamily_apply (n : ℕ) (F : EucTest n) :
    deltaFamily n F = F 0 := rfl

/-- Vacuum normalization of the delta family. -/
theorem deltaFamily_vacuum (f : EucTest 0) :
    deltaFamily 0 f = f 0 := rfl

/-- Permutation symmetry: permutations fix the zero tuple. -/
theorem deltaFamily_symmetric (n : ℕ) (σ : Equiv.Perm (Fin n))
    (F F' : EucTest n)
    (hF : ∀ x, F' x = F (fun p => x (σ p.1, p.2))) :
    deltaFamily n F' = deltaFamily n F := by
  show F' 0 = F 0
  rw [hF 0]
  congr 1

/-- Positivity engine: for first/second-block maps fixing
the zero tuple, the double sum over the delta family is a
squared norm. Unlike the trivial family, no degree is
killed: every term contributes `conj (F i 0) * F j 0`. -/
theorem deltaFamily_positive (k : ℕ) (ns : Fin k → ℕ)
    (F : (i : Fin k) → EucTest (ns i))
    (G : (i j : Fin k) → EucTest (ns i + ns j))
    (φ : ∀ i j, (Fin (ns i + ns j) × Fin 4 → ℝ) →
      (Fin (ns i) × Fin 4 → ℝ))
    (ψ : ∀ i j, (Fin (ns i + ns j) × Fin 4 → ℝ) →
      (Fin (ns j) × Fin 4 → ℝ))
    (hφ : ∀ i j, φ i j 0 = 0) (hψ : ∀ i j, ψ i j 0 = 0)
    (hG : ∀ i j (z : Fin (ns i + ns j) × Fin 4 → ℝ),
      G i j z = (starRingEnd ℂ) (F i (φ i j z))
        * F j (ψ i j z)) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∑ i, ∑ j, deltaFamily (ns i + ns j) (G i j)) = r := by
  have hterm : ∀ i j, deltaFamily (ns i + ns j) (G i j)
      = (starRingEnd ℂ) (F i 0) * F j 0 := by
    intro i j
    show G i j 0 = _
    rw [hG i j 0, hφ i j, hψ i j]
  refine ⟨‖∑ i, F i 0‖ ^ 2, by positivity, ?_⟩
  rw [Finset.sum_congr rfl (fun i _ =>
    Finset.sum_congr rfl (fun j _ => hterm i j)),
    ← Finset.sum_mul_sum, ← map_sum]
  have h := RCLike.conj_mul (K := ℂ) (∑ i, F i 0)
  exact_mod_cast h

/-- OS reflection positivity for the delta family, in the
exact shape of the `OSBundle.reflectionPositive` field. -/
theorem deltaFamily_reflectionPositive (k : ℕ) (ns : Fin k → ℕ)
    (F : (i : Fin k) → EucTest (ns i))
    (_ : ∀ i, InPositiveTime (F i))
    (G : (i j : Fin k) → EucTest (ns i + ns j))
    (hG : ∀ i j (z : Fin (ns i + ns j) × Fin 4 → ℝ),
      G i j z = (starRingEnd ℂ) (F i (reflFirst z))
        * F j (secondBlock z)) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∑ i, ∑ j, deltaFamily (ns i + ns j) (G i j)) = r :=
  deltaFamily_positive k ns F G
    (fun _ _ z => reflFirst z) (fun _ _ z => secondBlock z)
    (fun _ _ => by funext p; simp [reflFirst, firstBlock])
    (fun _ _ => by funext p; simp [secondBlock]) hG

/-- Wightman positivity and Hermiticity for the delta
family, in the exact shapes of the `WightmanBundle`
fields. -/
theorem deltaFamily_wightmanPositive_hermitian :
    (∀ (k : ℕ) (ns : Fin k → ℕ)
      (F : (i : Fin k) → EucTest (ns i))
      (G : (i j : Fin k) → EucTest (ns i + ns j)),
      (∀ i j (z : Fin (ns i + ns j) × Fin 4 → ℝ),
        G i j z = (starRingEnd ℂ) (F i (revPoints (firstBlock z)))
          * F j (secondBlock z)) →
      ∃ r : ℝ, 0 ≤ r ∧
        (∑ i, ∑ j, deltaFamily (ns i + ns j) (G i j)) = r)
    ∧ (∀ (n : ℕ) (F F' : EucTest n),
      (∀ x, F' x = (starRingEnd ℂ) (F (revPoints x))) →
      deltaFamily n F' = (starRingEnd ℂ) (deltaFamily n F)) := by
  constructor
  · intro k ns F G hG
    exact deltaFamily_positive k ns F G
      (fun _ _ z => revPoints (firstBlock z))
      (fun _ _ z => secondBlock z)
      (fun _ _ => by funext p; simp [revPoints, firstBlock])
      (fun _ _ => by funext p; simp [secondBlock]) hG
  · intro n F F' hF
    show F' 0 = (starRingEnd ℂ) (F 0)
    rw [hF 0]
    congr 2

/-- Orthogonal covariance at zero translation: orthogonal
maps fix the zero tuple. Nonzero translation is exactly
where this family stops — no bundle is claimed. -/
theorem deltaFamily_orthogonalCovariant_zeroTranslation
    (n : ℕ) (R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (_ : IsOrthogonal R) (F F' : EucTest n)
    (hF : ∀ x, F' x = F (euclidMotion R 0 x)) :
    deltaFamily n F' = deltaFamily n F := by
  show F' 0 = F 0
  rw [hF 0]
  congr 1
  funext p
  show R 0 p.2 + (0 : Fin 4 → ℝ) p.2 = 0
  simp

/-- **Non-Gaussianity, conditional on the witness:** given
a one-point test function nonzero at zero and its tensor
square/fourth power supplied in factorized form, the
delta family is NonGaussian — two-point `f₀² ≠ 0`,
four-point `f₀⁴ ≠ 3 · (f₀²)²`. This is a family, not a
bundle: interacting statements remain unproved. -/
theorem deltaFamily_nonGaussian_of_witness
    (f : EucTest 1) (F₂ : EucTest 2) (F₄ : EucTest 4)
    (h₂ : ∀ z, F₂ z = f (fun p => z ((0 : Fin 2), p.2))
        * f (fun p => z ((1 : Fin 2), p.2)))
    (h₄ : ∀ z, F₄ z = f (fun p => z ((0 : Fin 4), p.2))
        * f (fun p => z ((1 : Fin 4), p.2))
        * f (fun p => z ((2 : Fin 4), p.2))
        * f (fun p => z ((3 : Fin 4), p.2)))
    (hf : f 0 ≠ 0) :
    NonGaussian deltaFamily := by
  refine ⟨f, F₂, F₄, h₂, h₄, ?_, ?_⟩
  · show F₂ 0 ≠ 0
    rw [h₂ 0]
    simp only [Pi.zero_apply]
    exact mul_ne_zero hf hf
  · show F₄ 0 ≠ 3 * (F₂ 0) ^ 2
    rw [h₄ 0, h₂ 0]
    simp only [Pi.zero_apply]
    intro h
    have h4 : (f 0) ^ 4 ≠ 0 := pow_ne_zero 4 hf
    apply h4
    have : (f 0) ^ 4 = 3 * (f 0) ^ 4 := by
      linear_combination h
    have h2 : (2 : ℂ) * (f 0) ^ 4 = 0 := by
      linear_combination -this
    simpa using h2

/-- Kill: the witness that makes the delta family
non-Gaussian also separates it from the trivial family of
ledger 281 — positivity at the delta grade is not the
trivial theory in disguise. -/
theorem deltaFamily_ne_trivialFamily_of_witness
    (f : EucTest 1) (hf : f 0 ≠ 0) :
    deltaFamily ≠ trivialFamily := by
  intro h
  have h1 : deltaFamily 1 f = trivialFamily 1 f := by rw [h]
  rw [deltaFamily_apply] at h1
  exact hf (by simpa [trivialFamily] using h1)

def DeltaFamilyCeiling : Prop := True
end ThetLogos
