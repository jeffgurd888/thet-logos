import Mathlib.Tactic
import ThetLogos.OSReconstructionSeatPin

/-!
# TrivialBundleInhabitantPin — bundle inhabitant next-no

Ledger 280 census 17,264/910. NO CLAIM, dials 1/4, move 0.
Replaces "no OS/Wightman bundle inhabitant is constructed"
at the trivial grade only: the family that is evaluation at
the empty tuple in degree 0 and zero in every positive
degree inhabits BOTH the OS bundle and the Wightman bundle,
all axioms checked (covariance, reflection/Wightman
positivity as a squared norm, symmetry/locality, spectrum,
Hermiticity, clustering). Kill at same volume: this
inhabitant is NOT non-Gaussian — its two-point function
vanishes — so bundle inhabitation alone buys no interaction
content, and `InteractingOSMeasureStatement` /
`InteractingWightmanStatement` remain unproved. This is
the trivial theory, NOT a continuum interacting QFT, NOT
Yang–Mills, NOT the Clay mass gap.
-/
namespace ThetLogos

/-- The trivial family: delta (evaluation) in degree 0,
zero in every positive degree. -/
noncomputable def trivialFamily : (n : ℕ) → SchwingerDist n
  | 0 => TemperedDistribution.delta 0
  | _ + 1 => 0

/-- Vacuum normalization of the trivial family. -/
theorem trivialFamily_zero_apply (f : EucTest 0) :
    trivialFamily 0 f = f 0 := rfl

/-- Every positive-degree trivial correlator vanishes. -/
theorem trivialFamily_succ_apply (n : ℕ) (F : EucTest (n + 1)) :
    trivialFamily (n + 1) F = 0 := rfl

/-- Positivity engine, shared by both bundles: for any
first/second-block maps fixing the empty tuple, the double
sum over the trivial family is a squared norm, hence a
nonnegative real. Terms of positive total degree vanish;
degree-0 terms factor as conjugate-times-value. -/
theorem trivialFamily_positive (k : ℕ) (ns : Fin k → ℕ)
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
      (∑ i, ∑ j, trivialFamily (ns i + ns j) (G i j)) = r := by
  classical
  set b : Fin k → ℂ := fun i => if ns i = 0 then F i 0 else 0 with hb
  have hzero : ∀ (t : ℕ) (H : EucTest t), t = 0 →
      trivialFamily t H = H 0 := by
    intro t H ht; subst ht; rfl
  have hpos : ∀ (t : ℕ) (H : EucTest t), t ≠ 0 →
      trivialFamily t H = 0 := by
    intro t H ht; cases t with
    | zero => exact absurd rfl ht
    | succ t => rfl
  have hterm : ∀ i j, trivialFamily (ns i + ns j) (G i j)
      = (starRingEnd ℂ) (b i) * b j := by
    intro i j
    by_cases hi : ns i = 0 <;> by_cases hj : ns j = 0
    · rw [hzero _ _ (by rw [hi, hj]), hG i j 0, hφ i j, hψ i j]
      simp [hb, hi, hj]
    · rw [hpos _ _ (by omega)]; simp [hb, hj]
    · rw [hpos _ _ (by omega)]; simp [hb, hi]
    · rw [hpos _ _ (by omega)]; simp [hb, hi]
  refine ⟨‖∑ i, b i‖ ^ 2, by positivity, ?_⟩
  rw [Finset.sum_congr rfl (fun i _ =>
    Finset.sum_congr rfl (fun j _ => hterm i j)),
    ← Finset.sum_mul_sum, ← map_sum]
  have h := RCLike.conj_mul (K := ℂ) (∑ i, b i)
  exact_mod_cast h

/-- Clustering for the trivial family: factorized
correlators converge to the product, in every degree
split — both sides are the same constant. -/
theorem trivialFamily_clustering (n m : ℕ) (f : EucTest n)
    (g : EucTest m) (F : ℝ → EucTest (n + m))
    (hF : ∀ (T : ℝ) (z : Fin (n + m) × Fin 4 → ℝ),
      F T z = f (firstBlock z)
        * g (fun p => secondBlock z p
          + (if p.2 = 0 then T else 0))) :
    Filter.Tendsto (fun T : ℝ => trivialFamily (n + m) (F T))
      Filter.atTop
      (nhds (trivialFamily n f * trivialFamily m g)) := by
  cases n <;> cases m
  · have hconst : ∀ T : ℝ, trivialFamily (0 + 0) (F T)
        = trivialFamily 0 f * trivialFamily 0 g := by
      intro T
      show F T 0 = f 0 * g 0
      rw [hF T 0]
      congr 1
      · congr 1
        funext p
        exact p.1.elim0
    simp only [hconst]
    exact tendsto_const_nhds
  · simp [trivialFamily]
  · simp [trivialFamily]
  · simp [trivialFamily]

/-- The trivial OS bundle: every OS axiom, checked. -/
noncomputable def trivialOSBundle : OSBundle where
  S := trivialFamily
  vacuumNormalization := fun f => trivialFamily_zero_apply f
  euclideanCovariant := by
    intro n R _ b F F' hF
    cases n
    · show F' 0 = F 0
      rw [hF 0]
      congr 1
      funext p
      exact p.1.elim0
    · rfl
  reflectionPositive := by
    intro k ns F _ G hG
    exact trivialFamily_positive k ns F G
      (fun _ _ z => reflFirst z) (fun _ _ z => secondBlock z)
      (fun _ _ => by funext p; simp [reflFirst, firstBlock])
      (fun _ _ => by funext p; simp [secondBlock]) hG
  symmetric := by
    intro n σ F F' hF
    cases n
    · show F' 0 = F 0
      rw [hF 0]
      congr 1
    · rfl
  clustering := fun n m f g F hF =>
    trivialFamily_clustering n m f g F hF

/-- **OS bundle inhabited** (trivial grade): the "no
inhabitant" no is replaced — by the trivial theory. -/
theorem osBundle_inhabited_trivial :
    ∃ B : OSBundle, B.S = trivialFamily :=
  ⟨trivialOSBundle, rfl⟩

/-- The trivial Wightman bundle: every Wightman axiom,
checked, spectrum condition included. -/
noncomputable def trivialWightmanBundle : WightmanBundle where
  W := trivialFamily
  vacuumNormalization := fun f => trivialFamily_zero_apply f
  poincareCovariant := by
    intro n Λ _ a F F' hF
    cases n
    · show F' 0 = F 0
      rw [hF 0]
      congr 1
      funext p
      exact p.1.elim0
    · rfl
  hermitian := by
    intro n F F' hF
    cases n
    · show F' 0 = (starRingEnd ℂ) (F 0)
      rw [hF 0]
      congr 2
    · simp [trivialFamily]
  spectrumCondition := by
    intro n F hF
    cases n
    · have hsupp : InSpectralSupport (0 : Fin 0 × Fin 4 → ℝ) := by
        constructor
        · intro k
          exact k.elim0
        · intro c
          simp
      have h0 := hF 0 hsupp
      show F 0 = 0
      rw [fourierTest] at h0
      simp at h0
      have hconst : (∫ x : Fin 0 × Fin 4 → ℝ, F x) = F 0 := by
        have : (∫ x : Fin 0 × Fin 4 → ℝ, F x)
            = ∫ _x : Fin 0 × Fin 4 → ℝ, F 0 := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards with x
          congr 1
          funext p
          exact p.1.elim0
        rw [this, MeasureTheory.integral_const,
          MeasureTheory.Measure.volume_pi_eq_dirac]
        simp
      rw [hconst] at h0
      exact h0
    · rfl
  locality := by
    intro n i j F F' hF _
    cases n
    · exact i.elim0
    · rfl
  positive := by
    intro k ns F G hG
    exact trivialFamily_positive k ns F G
      (fun _ _ z => revPoints (firstBlock z))
      (fun _ _ z => secondBlock z)
      (fun _ _ => by funext p; simp [revPoints, firstBlock])
      (fun _ _ => by funext p; simp [secondBlock]) hG
  clustering := fun n m f g F hF =>
    trivialFamily_clustering n m f g F hF

/-- **Wightman bundle inhabited** (trivial grade), and the
trivial family satisfies the Wightman pin — the
reconstruction schema's second hole has a trivial point. -/
theorem wightmanBundle_inhabited_trivial :
    (∃ B : WightmanBundle, B.W = trivialFamily)
      ∧ SatisfiesWightmanPin trivialFamily :=
  ⟨⟨trivialWightmanBundle, rfl⟩, ⟨trivialWightmanBundle, rfl⟩⟩

/-- The trivial inhabitant is not non-Gaussian: its
two-point function vanishes, so the Wick-defect clause
fails. -/
theorem not_nonGaussian_trivialFamily :
    ¬ NonGaussian trivialFamily := by
  rintro ⟨f, F₂, F₄, -, -, h2, -⟩
  exact h2 (trivialFamily_succ_apply 1 F₂)

/-- Kill: bundle inhabitation does NOT buy interaction.
Both bundles are inhabited, yet the inhabitant in hand is
Gaussian-trivial; the interacting statements are exactly
as open as before this brick. -/
theorem inhabitation_not_interaction :
    (∃ B : OSBundle, B.S = trivialFamily)
      ∧ (∃ B : WightmanBundle, B.W = trivialFamily)
      ∧ ¬ NonGaussian trivialFamily :=
  ⟨osBundle_inhabited_trivial,
    wightmanBundle_inhabited_trivial.1,
    not_nonGaussian_trivialFamily⟩

def TrivialBundleInhabitantCeiling : Prop := True
end ThetLogos
