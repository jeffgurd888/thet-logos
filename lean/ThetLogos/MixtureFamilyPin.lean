import Mathlib.Tactic
import ThetLogos.DeltaObstructionPin

/-!
# MixtureFamilyPin — interpolating family next-no

Ledger 283 census (ruler) 17,287/913. NO CLAIM, dials 1/4,
move 0. Replaces "no family interpolates between the trivial
bundle inhabitant and the delta family": the mixture
`a • delta + b • trivial` (real weights) is that interpolant,
priced exactly. Degree 0 sees `a + b`, every positive degree
sees only `a`; vacuum normalization holds iff the weights
sum to `1` (on a nonzero witness); permutation symmetry,
orthogonal covariance at zero translation, Hermiticity, and
nonnegative-weight positivity all survive; conditional
NonGaussianity survives for `a ≠ 0`, `3a ≠ 1`. Kill at same
volume: for `a ≠ 0` translation covariance still fails on
any separating witness — mixing does not buy a bundle, no
interacting statement is proved;
`InteractingOSMeasureStatement` /
`InteractingWightmanStatement` remain unproved. NOT a
continuum interacting QFT, NOT Yang–Mills, NOT Clay.
-/
namespace ThetLogos

/-- The mixture family: real-weighted delta + trivial. -/
noncomputable def mixtureFamily (a b : ℝ) :
    (n : ℕ) → SchwingerDist n :=
  fun n => (a : ℂ) • deltaFamily n
    + (b : ℂ) • trivialFamily n

/-- Degree 0 sees the total weight. -/
theorem mixtureFamily_zero_apply (a b : ℝ) (f : EucTest 0) :
    mixtureFamily a b 0 f = ((a + b : ℝ) : ℂ) * f 0 := by
  simp [mixtureFamily, deltaFamily_apply,
    trivialFamily_zero_apply]
  ring

/-- Every positive degree sees only the delta weight. -/
theorem mixtureFamily_succ_apply (a b : ℝ) (n : ℕ)
    (F : EucTest (n + 1)) :
    mixtureFamily a b (n + 1) F = (a : ℂ) * F 0 := by
  simp [mixtureFamily, deltaFamily_apply,
    trivialFamily_succ_apply]

/-- Vacuum normalization when the weights sum to `1`. -/
theorem mixtureFamily_vacuum_of_sum_one (a b : ℝ)
    (h : a + b = 1) (f : EucTest 0) :
    mixtureFamily a b 0 f = f 0 := by
  rw [mixtureFamily_zero_apply, h]
  simp

/-- Kill: vacuum normalization forces the weight sum to `1`
on any nonzero witness. -/
theorem mixtureFamily_not_vacuum_of_sum_ne_one (a b : ℝ)
    (h : a + b ≠ 1) (f : EucTest 0) (hf : f 0 ≠ 0) :
    mixtureFamily a b 0 f ≠ f 0 := by
  rw [mixtureFamily_zero_apply]
  intro heq
  apply h
  have hzero : (((a + b : ℝ) : ℂ) - 1) * f 0 = 0 := by
    linear_combination heq
  rcases mul_eq_zero.mp hzero with h1 | h1
  · have : ((a + b : ℝ) : ℂ) = 1 := sub_eq_zero.mp h1
    exact_mod_cast this
  · exact absurd h1 hf

/-- Permutation symmetry survives mixing. -/
theorem mixtureFamily_symmetric (a b : ℝ) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (F F' : EucTest n)
    (hF : ∀ x, F' x = F (fun p => x (σ p.1, p.2))) :
    mixtureFamily a b n F' = mixtureFamily a b n F := by
  cases n with
  | zero =>
    rw [mixtureFamily_zero_apply, mixtureFamily_zero_apply,
      hF 0]
    congr 2
  | succ n =>
    rw [mixtureFamily_succ_apply, mixtureFamily_succ_apply,
      hF 0]
    congr 2

/-- Orthogonal covariance at zero translation survives
mixing. -/
theorem mixtureFamily_orthogonalCovariant_zeroTranslation
    (a b : ℝ) (n : ℕ)
    (R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (_ : IsOrthogonal R) (F F' : EucTest n)
    (hF : ∀ x, F' x = F (euclidMotion R 0 x)) :
    mixtureFamily a b n F' = mixtureFamily a b n F := by
  have h0 : F' 0 = F 0 := by
    rw [hF 0]
    congr 1
    funext p
    show R 0 p.2 + (0 : Fin 4 → ℝ) p.2 = 0
    simp
  cases n with
  | zero =>
    rw [mixtureFamily_zero_apply, mixtureFamily_zero_apply, h0]
  | succ n =>
    rw [mixtureFamily_succ_apply, mixtureFamily_succ_apply, h0]

/-- Hermiticity survives mixing at real weights. -/
theorem mixtureFamily_hermitian (a b : ℝ) (n : ℕ)
    (F F' : EucTest n)
    (hF : ∀ x, F' x = (starRingEnd ℂ) (F (revPoints x))) :
    mixtureFamily a b n F'
      = (starRingEnd ℂ) (mixtureFamily a b n F) := by
  have h0 : F' 0 = (starRingEnd ℂ) (F 0) := by
    rw [hF 0]
    congr 2
  cases n with
  | zero =>
    rw [mixtureFamily_zero_apply, mixtureFamily_zero_apply, h0]
    simp [map_mul]
  | succ n =>
    rw [mixtureFamily_succ_apply, mixtureFamily_succ_apply, h0]
    simp [map_mul]

/-- Positivity at nonnegative weights, in mixture form
(ledger 283 engine). -/
theorem mixtureFamily_positive_of_nonneg (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (k : ℕ) (ns : Fin k → ℕ)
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
    ∃ s : ℝ, 0 ≤ s ∧
      (∑ i, ∑ j, mixtureFamily a b (ns i + ns j) (G i j))
        = s :=
  mixtureFamily_positive a b ha hb k ns F G φ ψ hφ hψ hG

/-- Conditional NonGaussianity: positive degrees see only
the delta weight, so the scaled-delta pricing applies. -/
theorem mixtureFamily_nonGaussian_of_witness (a b : ℝ)
    (ha : a ≠ 0) (ha3 : 3 * a ≠ 1)
    (f : EucTest 1) (F₂ : EucTest 2) (F₄ : EucTest 4)
    (h₂ : ∀ z, F₂ z = f (fun p => z ((0 : Fin 2), p.2))
        * f (fun p => z ((1 : Fin 2), p.2)))
    (h₄ : ∀ z, F₄ z = f (fun p => z ((0 : Fin 4), p.2))
        * f (fun p => z ((1 : Fin 4), p.2))
        * f (fun p => z ((2 : Fin 4), p.2))
        * f (fun p => z ((3 : Fin 4), p.2)))
    (hf : f 0 ≠ 0) :
    NonGaussian (mixtureFamily a b) := by
  refine ⟨f, F₂, F₄, h₂, h₄, ?_, ?_⟩
  · have e : mixtureFamily a b 2 F₂ = (a : ℂ) * F₂ 0 :=
      mixtureFamily_succ_apply a b 1 F₂
    rw [e, h₂ 0]
    simp only [Pi.zero_apply]
    exact mul_ne_zero (by exact_mod_cast ha)
      (mul_ne_zero hf hf)
  · have e4 : mixtureFamily a b 4 F₄ = (a : ℂ) * F₄ 0 :=
      mixtureFamily_succ_apply a b 3 F₄
    have e2 : mixtureFamily a b 2 F₂ = (a : ℂ) * F₂ 0 :=
      mixtureFamily_succ_apply a b 1 F₂
    rw [e4, e2, h₄ 0, h₂ 0]
    simp only [Pi.zero_apply]
    intro h
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    have hne : (a : ℂ) * (f 0) ^ 4 ≠ 0 :=
      mul_ne_zero haC (pow_ne_zero 4 hf)
    have heq : (a : ℂ) * (f 0) ^ 4
        = (3 * (a : ℂ)) * ((a : ℂ) * (f 0) ^ 4) := by
      linear_combination h
    have hzero : (3 * (a : ℂ) - 1)
        * ((a : ℂ) * (f 0) ^ 4) = 0 := by
      linear_combination -heq
    rcases mul_eq_zero.mp hzero with h1 | h1
    · apply ha3
      have : 3 * (a : ℂ) = 1 := sub_eq_zero.mp h1
      have : ((3 * a : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
        push_cast
        exact this
      exact_mod_cast this
    · exact absurd h1 hne

/-- Kill: for `a ≠ 0` translation covariance still fails —
mixing with the trivial inhabitant does not buy a bundle. -/
theorem mixtureFamily_not_translationCovariant_of_witness
    (a b : ℝ) (ha : a ≠ 0) (n : ℕ)
    (t : Fin 4 → ℝ) (F F' : EucTest (n + 1))
    (hF : ∀ x, F' x = F (euclidMotion LinearMap.id t x))
    (hw : F (constTuple t) ≠ F 0) :
    mixtureFamily a b (n + 1) F'
      ≠ mixtureFamily a b (n + 1) F := by
  rw [mixtureFamily_succ_apply, mixtureFamily_succ_apply]
  have h0 : F' 0 = F (constTuple t) := by
    rw [hF 0]
    congr 1
    funext p
    simp [euclidMotion, constTuple]
  rw [h0]
  intro h
  apply hw
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  exact mul_left_cancel₀ haC h

def MixtureFamilyCeiling : Prop := True
end ThetLogos
