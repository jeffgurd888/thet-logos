import Mathlib.Tactic
import ThetLogos.DeltaFamilyPin

/-!
# DeltaObstructionPin — delta obstruction next-no

Ledger 282 census (ruler) 17,278/912. NO CLAIM, dials 1/4,
move 0. Replaces "translation covariance and clustering for
the delta family are merely unproved": they are now priced
exactly. Translation moves the evaluation point to the
constant tuple, so covariance fails on any witness that
separates the two points; clustering for the delta family
would force every one-point test function to converge along
the time-translated zero tuple to its value at zero.
Scaled and mixed (delta + trivial) families keep positivity
at nonnegative weights, and scaling keeps conditional
NonGaussianity away from weights `0` and `1/3`, but scaling
away from `1` kills vacuum normalization. Kill at same
volume: no bundle is constructed, no interacting statement
is proved; `InteractingOSMeasureStatement` /
`InteractingWightmanStatement` remain unproved. NOT a
continuum interacting QFT, NOT Yang–Mills, NOT Clay.
-/
namespace ThetLogos

/-- The constant tuple: every point equal to `b`. -/
def constTuple {n : ℕ} (b : Fin 4 → ℝ) :
    Fin n × Fin 4 → ℝ :=
  fun p => b p.2

/-- Translation moves delta evaluation to the constant
tuple. -/
theorem deltaFamily_translation_apply (n : ℕ)
    (b : Fin 4 → ℝ) (F F' : EucTest n)
    (hF : ∀ x, F' x = F (euclidMotion LinearMap.id b x)) :
    deltaFamily n F' = F (constTuple b) := by
  show F' 0 = F (constTuple b)
  rw [hF 0]
  congr 1
  funext p
  simp [euclidMotion, constTuple]

/-- Kill: delta translation covariance fails on any witness
separating the constant tuple from zero. -/
theorem deltaFamily_not_translationCovariant_of_witness
    (n : ℕ) (b : Fin 4 → ℝ) (F F' : EucTest n)
    (hF : ∀ x, F' x = F (euclidMotion LinearMap.id b x))
    (hw : F (constTuple b) ≠ F 0) :
    deltaFamily n F' ≠ deltaFamily n F := by
  rw [deltaFamily_translation_apply n b F F' hF,
    deltaFamily_apply]
  exact hw

/-- Exact clustering integrand for the delta family: the
second factor is evaluated on the time-shifted zero tuple,
not at zero. -/
theorem deltaFamily_clustering_apply (n m : ℕ)
    (f : EucTest n) (g : EucTest m) (F : ℝ → EucTest (n + m))
    (hF : ∀ (T : ℝ) (z : Fin (n + m) × Fin 4 → ℝ),
      F T z = f (firstBlock z)
        * g (fun p => secondBlock z p
            + (if p.2 = 0 then T else 0))) (T : ℝ) :
    deltaFamily (n + m) (F T)
      = f 0 * g (fun p => if p.2 = 0 then T else 0) := by
  show F T 0 = _
  have hf1 : firstBlock (0 : Fin (n + m) × Fin 4 → ℝ) = 0 := by
    funext p; simp [firstBlock]
  have hg1 : (fun p => secondBlock (0 : Fin (n + m) × Fin 4 → ℝ) p
        + (if p.2 = 0 then T else 0))
      = (fun p => if p.2 = 0 then T else 0) := by
    funext p; simp [secondBlock]
  rw [hF T 0, hf1, hg1]

/-- Kill priced: delta clustering plus a nonzero vacuum
factor would force time-translated-zero convergence for
every second factor — the exact extra content clustering
demands of this family. -/
theorem deltaFamily_clustering_forces (n m : ℕ)
    (f : EucTest n) (g : EucTest m) (F : ℝ → EucTest (n + m))
    (hF : ∀ (T : ℝ) (z : Fin (n + m) × Fin 4 → ℝ),
      F T z = f (firstBlock z)
        * g (fun p => secondBlock z p
            + (if p.2 = 0 then T else 0)))
    (hf : f 0 ≠ 0)
    (hcl : Filter.Tendsto (fun T : ℝ => deltaFamily (n + m) (F T))
      Filter.atTop
      (nhds (deltaFamily n f * deltaFamily m g))) :
    Filter.Tendsto
      (fun T : ℝ => g (fun p => if p.2 = 0 then T else 0))
      Filter.atTop (nhds (g 0)) := by
  have h := hcl.const_mul (f 0)⁻¹
  simp only [deltaFamily_apply] at h
  rw [show (f 0)⁻¹ * (f 0 * g 0) = g 0 by field_simp] at h
  refine h.congr (fun T => ?_)
  rw [show (F T) 0 = deltaFamily (n + m) (F T) from rfl,
    deltaFamily_clustering_apply n m f g F hF T]
  field_simp

/-- The scaled delta family. -/
noncomputable def scaledDeltaFamily (c : ℂ) :
    (n : ℕ) → SchwingerDist n :=
  fun n => c • deltaFamily n

/-- Scaled delta pairing. -/
theorem scaledDeltaFamily_apply (c : ℂ) (n : ℕ)
    (F : EucTest n) :
    scaledDeltaFamily c n F = c * F 0 := by
  simp [scaledDeltaFamily, deltaFamily_apply]

/-- Kill: scaling away from `1` breaks vacuum
normalization on any nonzero witness. -/
theorem scaledDeltaFamily_not_vacuum_of_witness
    (c : ℂ) (hc : c ≠ 1) (f : EucTest 0) (hf : f 0 ≠ 0) :
    scaledDeltaFamily c 0 f ≠ f 0 := by
  rw [scaledDeltaFamily_apply]
  intro h
  apply hc
  have : (c - 1) * f 0 = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · exact sub_eq_zero.mp h1
  · exact absurd h1 hf

/-- Positivity survives nonnegative real scaling. -/
theorem scaledDeltaFamily_positive (r : ℝ) (hr : 0 ≤ r)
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
      (∑ i, ∑ j, scaledDeltaFamily (r : ℂ) (ns i + ns j)
        (G i j)) = s := by
  obtain ⟨s, hs, hsum⟩ :=
    deltaFamily_positive k ns F G φ ψ hφ hψ hG
  refine ⟨r * s, mul_nonneg hr hs, ?_⟩
  rw [Finset.sum_congr rfl (fun i _ =>
    Finset.sum_congr rfl (fun j _ =>
      scaledDeltaFamily_apply (r : ℂ) _ (G i j)))]
  simp only [deltaFamily_apply] at hsum
  rw [Finset.sum_congr rfl (fun i _ =>
    (Finset.mul_sum ..).symm), ← Finset.mul_sum, hsum]
  push_cast
  ring

/-- Conditional NonGaussianity survives scaling away from
weights `0` and `1/3`. -/
theorem scaledDeltaFamily_nonGaussian_of_witness
    (c : ℂ) (hc : c ≠ 0) (hc3 : 3 * c ≠ 1)
    (f : EucTest 1) (F₂ : EucTest 2) (F₄ : EucTest 4)
    (h₂ : ∀ z, F₂ z = f (fun p => z ((0 : Fin 2), p.2))
        * f (fun p => z ((1 : Fin 2), p.2)))
    (h₄ : ∀ z, F₄ z = f (fun p => z ((0 : Fin 4), p.2))
        * f (fun p => z ((1 : Fin 4), p.2))
        * f (fun p => z ((2 : Fin 4), p.2))
        * f (fun p => z ((3 : Fin 4), p.2)))
    (hf : f 0 ≠ 0) :
    NonGaussian (scaledDeltaFamily c) := by
  refine ⟨f, F₂, F₄, h₂, h₄, ?_, ?_⟩
  · rw [scaledDeltaFamily_apply, h₂ 0]
    simp only [Pi.zero_apply]
    exact mul_ne_zero hc (mul_ne_zero hf hf)
  · rw [scaledDeltaFamily_apply, scaledDeltaFamily_apply,
      h₄ 0, h₂ 0]
    simp only [Pi.zero_apply]
    intro h
    apply hc3
    have hne : c * (f 0) ^ 4 ≠ 0 :=
      mul_ne_zero hc (pow_ne_zero 4 hf)
    have heq : c * (f 0) ^ 4 = (3 * c) * (c * (f 0) ^ 4) := by
      linear_combination h
    have hzero : (3 * c - 1) * (c * (f 0) ^ 4) = 0 := by
      linear_combination -heq
    rcases mul_eq_zero.mp hzero with h1 | h1
    · exact sub_eq_zero.mp h1
    · exact absurd h1 hne

/-- Mixture positivity: nonnegative delta + trivial
weights keep the squared-norm positivity shape. -/
theorem mixtureFamily_positive (a b : ℝ)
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
      (∑ i, ∑ j, ((a : ℂ) • deltaFamily (ns i + ns j)
        + (b : ℂ) • trivialFamily (ns i + ns j)) (G i j))
        = s := by
  obtain ⟨s₁, hs₁, h₁⟩ :=
    deltaFamily_positive k ns F G φ ψ hφ hψ hG
  obtain ⟨s₂, hs₂, h₂⟩ :=
    trivialFamily_positive k ns F G φ ψ hφ hψ hG
  refine ⟨a * s₁ + b * s₂,
    add_nonneg (mul_nonneg ha hs₁) (mul_nonneg hb hs₂), ?_⟩
  have hterm : ∀ i j,
      ((a : ℂ) • deltaFamily (ns i + ns j)
        + (b : ℂ) • trivialFamily (ns i + ns j)) (G i j)
      = (a : ℂ) * deltaFamily (ns i + ns j) (G i j)
        + (b : ℂ) * trivialFamily (ns i + ns j) (G i j) := by
    intro i j; simp
  rw [Finset.sum_congr rfl (fun i _ =>
    Finset.sum_congr rfl (fun j _ => hterm i j))]
  simp only [Finset.sum_add_distrib]
  have e1 : (∑ i, ∑ j, (a : ℂ)
        * deltaFamily (ns i + ns j) (G i j)) = (a : ℂ) * s₁ := by
    rw [Finset.sum_congr rfl (fun i _ => (Finset.mul_sum ..).symm),
      ← Finset.mul_sum, h₁]
  have e2 : (∑ i, ∑ j, (b : ℂ)
        * trivialFamily (ns i + ns j) (G i j)) = (b : ℂ) * s₂ := by
    rw [Finset.sum_congr rfl (fun i _ => (Finset.mul_sum ..).symm),
      ← Finset.mul_sum, h₂]
  rw [e1, e2]
  push_cast
  ring

def DeltaObstructionCeiling : Prop := True
end ThetLogos
