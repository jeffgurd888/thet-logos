import ThetLogos.MixedPartialNormFactorSeatPin
import ThetLogos.InteractingContinuumRigourSeat

/-!
# Ledger 323 — general gauge basis pairs / constant kernel
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Two named frontiers priced one step further. First, for a
general gauge map at an identity point, Maurer–Cartan in all
directions is reduced to strict basis pairs, and each basis
pair separates into mixed-partial equality plus vanishing
bracket of `dg` values; either half alone is insufficient.
The defect also gets a norm bound from a bound on `dθ_R` and
the bracket norm bound. Second, the constant-kernel candidate
for an interacting inhabitant: its linearity is proved, and
its named obligations are shown to yield an OS bundle,
NonGaussianity, and the exact Wick defect — conditional only.
The obligations themselves (integral invariance, block
factorization, tensor factorization) remain FRONTIER, as do
basis-pair identities for a general `g` outright, interacting
inhabitant constructed unconditionally, and continuum limit.
NOT continuum QFT/Yang–Mills/Clay.
-/
open scoped Manifold ContDiff
namespace ThetLogos

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {H : Type*} [TopologicalSpace H] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [CompleteSpace E] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] {I' : ModelWithCorners 𝕜 E' H'}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G]
  [LieGroup I (minSmoothness 𝕜 3) G]

/-- General gauge: mixed-partial equality and vanishing bracket
in all directions give vanishing defect in all directions. -/
theorem maurerCartanDefectAt_eq_zero_all_of_mixed_partial_bracket
    (g : E' → G) (x : E')
    (hm : ∀ v w : E', fderiv 𝕜 (flatThetaR (I := I) g) x v w
        = fderiv 𝕜 (flatThetaR (I := I) g) x w v)
    (hb : ∀ v w : E', lieBracketSeat I G
        (mfderiv (modelWithCornersSelf 𝕜 E') I g x v : E)
        (mfderiv (modelWithCornersSelf 𝕜 E') I g x w : E) = 0)
    (v w : E') :
    maurerCartanDefectAt (I := I) g x v w = 0 :=
  maurerCartanDefectAt_eq_zero_of_mixed_partial_and_bracket
    g x v w (hm v w) (hb v w)

/-- General gauge at an identity point: the two halves on strict
basis pairs give Maurer–Cartan in all directions. -/
theorem maurerCartanThetaAt_flatThetaR_all_of_basis_halves
    [FiniteDimensional 𝕜 E'] (h2 : (2 : 𝕜) ≠ 0) (g : E' → G) {x : E'} (hx : g x = 1)
    {ι : Type*} [Fintype ι] [LinearOrder ι] (b : Module.Basis ι 𝕜 E')
    (hm : ∀ i j : ι, i < j →
      fderiv 𝕜 (flatThetaR (I := I) g) x (b i : E') (b j : E')
        = fderiv 𝕜 (flatThetaR (I := I) g) x (b j : E') (b i : E'))
    (hb : ∀ i j : ι, i < j → lieBracketSeat I G
        (mfderiv (modelWithCornersSelf 𝕜 E') I g x (b i : E') : E)
        (mfderiv (modelWithCornersSelf 𝕜 E') I g x (b j : E') : E) = 0)
    (v w : E') :
    MaurerCartanThetaAt (I := I) (lieBracketSeat I G)
      (flatThetaR (I := I) g) x v w := by
  rw [maurerCartanThetaAt_flatThetaR_at_identity_iff_defect h2 g hx v w]
  exact maurerCartanDefectAt_eq_zero_of_basis_lt g x b
    (fun i j hij =>
      maurerCartanDefectAt_eq_zero_of_mixed_partial_and_bracket
        g x (b i : E') (b j : E') (hm i j hij) (hb i j hij)) v w

/-- If `dg` vanishes at `x`, the bracket half is automatic:
mixed-partial equality alone then gives vanishing defect. -/
theorem maurerCartanDefectAt_eq_zero_of_mfderiv_zero
    (g : E' → G) (x v w : E')
    (hg : mfderiv (modelWithCornersSelf 𝕜 E') I g x = 0)
    (hm : fderiv 𝕜 (flatThetaR (I := I) g) x v w
        = fderiv 𝕜 (flatThetaR (I := I) g) x w v) :
    maurerCartanDefectAt (I := I) g x v w = 0 := by
  apply maurerCartanDefectAt_eq_zero_of_mixed_partial_and_bracket
    g x v w hm
  have hv : (mfderiv (modelWithCornersSelf 𝕜 E') I g x v : E) = 0 := by
    rw [hg]; rfl
  have hw : (mfderiv (modelWithCornersSelf 𝕜 E') I g x w : E) = 0 := by
    rw [hg]; rfl
  rw [hv, hw]
  exact lieBracketSeat_zero_left _

/-- Defect norm bound: a bound on `dθ_R` plus the bracket norm
bound bound the defect. -/
theorem maurerCartanDefectAt_norm_le (g : E' → G) (x v w : E')
    {C D : ℝ}
    (hD : ‖constructedDOne (flatThetaR (I := I) g) x v w‖ ≤ D)
    (hbound : ∀ a b : E,
      ‖lieBracketSeat I G a b‖ ≤ C * ‖a‖ * ‖b‖) :
    ‖maurerCartanDefectAt (I := I) g x v w‖
      ≤ D + C * ‖(show E from mfderiv (modelWithCornersSelf 𝕜 E') I g x v)‖
          * ‖(show E from mfderiv (modelWithCornersSelf 𝕜 E') I g x w)‖ := by
  show ‖constructedDOne (flatThetaR (I := I) g) x v w
      + lieBracketSeat I G _ _‖ ≤ _
  exact le_trans (norm_add_le _ _)
    (add_le_add hD (hbound _ _))

/-- Kill: vanishing bracket half alone does not give vanishing
defect — under it the defect is exactly `dθ_R`, which can be
nonzero. Both halves are real content. -/
theorem bracket_zero_not_suffice (g : E' → G) (x v w : E')
    (hb : lieBracketSeat I G
        (mfderiv (modelWithCornersSelf 𝕜 E') I g x v : E)
        (mfderiv (modelWithCornersSelf 𝕜 E') I g x w : E) = 0)
    (hd : constructedDOne (flatThetaR (I := I) g) x v w ≠ 0) :
    maurerCartanDefectAt (I := I) g x v w ≠ 0 := by
  show constructedDOne (flatThetaR (I := I) g) x v w
      + lieBracketSeat I G _ _ ≠ 0
  rw [hb, add_zero]
  exact hd

/-- Constant-kernel family is additive in the test function. -/
theorem constantKernelFamily_add (n : ℕ) (F G : EucTest n) :
    constantKernelFamily n (F + G)
      = constantKernelFamily n F + constantKernelFamily n G :=
  map_add _ _ _

/-- Constant-kernel family is homogeneous in the test function. -/
theorem constantKernelFamily_smul (n : ℕ) (c : ℂ) (F : EucTest n) :
    constantKernelFamily n (c • F)
      = c • constantKernelFamily n F :=
  map_smul _ _ _

/-- Constant-kernel family vanishes on the zero test function. -/
theorem constantKernelFamily_zero (n : ℕ) :
    constantKernelFamily n 0 = 0 :=
  map_zero _

/-- Constant-kernel family respects subtraction. -/
theorem constantKernelFamily_sub (n : ℕ) (F G : EucTest n) :
    constantKernelFamily n (F - G)
      = constantKernelFamily n F - constantKernelFamily n G :=
  map_sub _ _ _

/-- Vacuum normalization is homogeneous: degree-0 scaling. -/
theorem constantKernelFamily_vacuum_smul (c : ℂ) (f : EucTest 0) :
    constantKernelFamily 0 (c • f) = c • f 0 := by
  rw [constantKernelFamily_vacuum]
  rfl

/-- The obligations yield an OS bundle with the constant-kernel
family. Conditional: obligations are the remaining content. -/
theorem exists_osBundle_constantKernel_of_obligations
    (h : ConstantKernelObligations) :
    ∃ B : OSBundle, B.S = constantKernelFamily :=
  ⟨⟨constantKernelFamily, constantKernelFamily_vacuum,
    h.covariant, h.reflectionPositive, h.symmetric,
    h.clustering⟩, rfl⟩

/-- The obligations yield NonGaussianity of the constant-kernel
family, via the Wick defect. Conditional only. -/
theorem nonGaussian_constantKernel_of_obligations
    (h : ConstantKernelObligations) :
    NonGaussian constantKernelFamily := by
  obtain ⟨f, F₂, F₄, h₂, h₄, hu, hv₂, hv₄⟩ := h.wickValues
  refine ⟨f, F₂, F₄, h₂, h₄, ?_, ?_⟩
  · rw [hv₂]; exact pow_ne_zero 2 hu
  · rw [hv₄, hv₂]
    intro heq
    have hne : (constantKernelFamily 1 f) ^ 4 ≠ 0 :=
      pow_ne_zero 4 hu
    have h3 : (constantKernelFamily 1 f) ^ 4
        = 3 * (constantKernelFamily 1 f) ^ 4 := by
      linear_combination heq
    have hzero : (2 : ℂ) * (constantKernelFamily 1 f) ^ 4 = 0 := by
      linear_combination -h3
    rcases mul_eq_zero.mp hzero with h1 | h1
    · norm_num at h1
    · exact hne h1

/-- The obligations give a nonzero one-point value: the Wick
witness is genuinely nonzero, not a degenerate zero family. -/
theorem constantKernel_onePoint_ne_zero_of_obligations
    (h : ConstantKernelObligations) :
    ∃ f : EucTest 1, constantKernelFamily 1 f ≠ 0 := by
  obtain ⟨f, -, -, -, -, hu, -, -⟩ := h.wickValues
  exact ⟨f, hu⟩

/-- The obligations give the exact two-point factorization. -/
theorem constantKernel_twoPoint_of_obligations
    (h : ConstantKernelObligations) :
    ∃ (f : EucTest 1) (F₂ : EucTest 2),
      constantKernelFamily 2 F₂ = (constantKernelFamily 1 f) ^ 2 := by
  obtain ⟨f, F₂, -, -, -, -, hv₂, -⟩ := h.wickValues
  exact ⟨f, F₂, hv₂⟩

/-- The obligations give the exact four-point factorization. -/
theorem constantKernel_fourPoint_of_obligations
    (h : ConstantKernelObligations) :
    ∃ (f : EucTest 1) (F₄ : EucTest 4),
      constantKernelFamily 4 F₄ = (constantKernelFamily 1 f) ^ 4 := by
  obtain ⟨f, -, F₄, -, -, -, -, hv₄⟩ := h.wickValues
  exact ⟨f, F₄, hv₄⟩

/-- Kill: vacuum normalization alone does not give
NonGaussianity — the trivial family is vacuum-normalized in
the bundle sense used here and is not NonGaussian. The Wick
obligation is real content, not bookkeeping. -/
theorem vacuum_alone_not_nonGaussian :
    ¬ NonGaussian trivialFamily :=
  not_nonGaussian_trivialFamily

/-- Covariance obligation, projected: named, not discharged. -/
theorem constantKernel_covariant_of_obligations
    (h : ConstantKernelObligations) (n : ℕ)
    (R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (hR : IsOrthogonal R)
    (b : Fin 4 → ℝ) (F F' : EucTest n)
    (hF : ∀ x, F' x = F (euclidMotion R b x)) :
    constantKernelFamily n F' = constantKernelFamily n F :=
  h.covariant n R hR b F F' hF

/-- Symmetry obligation, projected: named, not discharged. -/
theorem constantKernel_symmetric_of_obligations
    (h : ConstantKernelObligations) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (F F' : EucTest n)
    (hF : ∀ x, F' x = F (fun p => x (σ p.1, p.2))) :
    constantKernelFamily n F' = constantKernelFamily n F :=
  h.symmetric n σ F F' hF

end ThetLogos
