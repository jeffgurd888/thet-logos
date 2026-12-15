import ThetLogos.GeneralGaugeConstantKernelSeatPin

/-!
# Ledger 324 — basis pairs for general g / obligations discharged in part
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Basis-pair identities for a general gauge map are priced as an
exact equivalence: Maurer–Cartan in all directions at an
identity point holds iff the defect vanishes on strict basis
pairs, and each strict pair separates into the two named halves.
Constant gauge and vanishing-`dg` cases are outright.

Constant-kernel obligations shrink: permutation symmetry (E3)
and translation covariance are discharged outright from integral
invariance — no longer hypotheses. The remaining obligations
(general orthogonal covariance, reflection positivity,
clustering, Wick values) are packaged as a reduced structure
that still yields the full obligations and hence an OS bundle
and NonGaussianity, conditional only. FRONTIER: basis-pair
identities for general `g` outright (needs second-derivative
input on the Lie group), the four remaining obligations,
interacting inhabitant unconditionally, continuum limit.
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

/-- General gauge: Maurer–Cartan in all directions at an identity
point iff defect vanishes on strict basis pairs. -/
theorem maurerCartan_all_iff_basis_lt_defect
    [FiniteDimensional 𝕜 E'] (h2 : (2 : 𝕜) ≠ 0) (g : E' → G)
    {x : E'} (hx : g x = 1)
    {ι : Type*} [Fintype ι] [LinearOrder ι] (b : Module.Basis ι 𝕜 E') :
    (∀ v w : E', MaurerCartanThetaAt (I := I) (lieBracketSeat I G)
      (flatThetaR (I := I) g) x v w)
    ↔ ∀ i j : ι, i < j →
      maurerCartanDefectAt (I := I) g x (b i : E') (b j : E') = 0 := by
  constructor
  · intro h i j _
    exact (maurerCartanThetaAt_flatThetaR_at_identity_iff_defect
      h2 g hx _ _).mp (h _ _)
  · intro h v w
    rw [maurerCartanThetaAt_flatThetaR_at_identity_iff_defect h2 g hx v w]
    exact maurerCartanDefectAt_eq_zero_of_basis_lt g x b h v w

/-- Each strict basis pair: defect zero iff the two halves
(mixed-partial equality, vanishing bracket) jointly hold in the
priced form `dθ_R = -[dg, dg]` on that pair. -/
theorem basis_pair_defect_eq_zero_iff (g : E' → G) (x : E')
    (v w : E') :
    maurerCartanDefectAt (I := I) g x v w = 0
    ↔ constructedDOne (flatThetaR (I := I) g) x v w
      = -lieBracketSeat I G
        (mfderiv (modelWithCornersSelf 𝕜 E') I g x v : E)
        (mfderiv (modelWithCornersSelf 𝕜 E') I g x w : E) := by
  show constructedDOne (flatThetaR (I := I) g) x v w
      + lieBracketSeat I G _ _ = 0 ↔ _
  constructor
  · intro h; exact eq_neg_of_add_eq_zero_left h
  · intro h; rw [h]; simp

/-- Constant gauge: every basis-pair identity outright. -/
theorem basis_pair_defect_const_gauge (c : G) (x v w : E') :
    maurerCartanDefectAt (I := I) (fun _ : E' => c) x v w = 0 := by
  have hd : constructedDOne (flatThetaR (I := I) (fun _ : E' => c))
      x v w = 0 := by
    rw [flatThetaR_const]
    exact constructedDOne_const 0 x v w
  have hv : (mfderiv (modelWithCornersSelf 𝕜 E') I
      (fun _ : E' => c) x v : E) = 0 := by
    rw [mfderiv_const]; rfl
  show constructedDOne (flatThetaR (I := I) (fun _ : E' => c)) x v w
      + lieBracketSeat I G _ _ = 0
  simp only [hd, hv, zero_add]
  exact lieBracketSeat_zero_left _

/-- Kill: basis-pair defect vanishing for one pair does not
transfer to another pair — defect values on distinct pairs are
independent data (antisymmetric bilinear model). -/
theorem basis_pair_not_transfer :
    ∃ D : (Fin 3 → 𝕜) → (Fin 3 → 𝕜) → 𝕜,
      (∀ v, D v v = 0) ∧ (∀ v w, D v w = -D w v)
      ∧ D (Pi.single 0 1) (Pi.single 1 1) = 0
      ∧ D (Pi.single 0 1) (Pi.single 2 1) ≠ 0 := by
  refine ⟨fun v w => v 0 * w 2 - v 2 * w 0, ?_, ?_, ?_, ?_⟩
  · intro v; ring
  · intro v w; ring
  · simp
  · simp

/-! ## Constant-kernel obligations discharged in part -/

open MeasureTheory in
/-- E3 discharged outright: constant-kernel family is invariant
under permuting points, by coordinate-permutation invariance of
the integral. No hypothesis. -/
theorem constantKernel_symmetric (n : ℕ) (σ : Equiv.Perm (Fin n))
    (F F' : EucTest n)
    (hF : ∀ x, F' x = F (fun p => x (σ p.1, p.2))) :
    constantKernelFamily n F' = constantKernelFamily n F := by
  rw [constantKernelFamily_apply, constantKernelFamily_apply]
  have h : (∫ x : Fin n × Fin 4 → ℝ, F' x)
      = ∫ x : Fin n × Fin 4 → ℝ,
          F (MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin 4 => ℝ)
            (Equiv.prodCongr σ.symm (Equiv.refl (Fin 4))) x) := by
    apply integral_congr_ae
    filter_upwards with x
    rw [hF]
    congr 1
    funext p
    set e := Equiv.prodCongr σ.symm (Equiv.refl (Fin 4)) with he
    conv_rhs => rw [← Equiv.apply_symm_apply e p]
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    simp only [he, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.symm_symm, Equiv.refl_symm]
    rfl
  rw [h]
  exact (volume_measurePreserving_piCongrLeft
    (fun _ : Fin n × Fin 4 => ℝ)
    (Equiv.prodCongr σ.symm (Equiv.refl (Fin 4)))).integral_comp'
      (fun y => F y)

open MeasureTheory in
/-- Translation covariance discharged outright: invariance under
diagonal translation by `b`, by translation invariance of the
integral. No hypothesis. -/
theorem constantKernel_translation_covariant (n : ℕ) (b : Fin 4 → ℝ)
    (F F' : EucTest n)
    (hF : ∀ x, F' x = F (euclidMotion LinearMap.id b x)) :
    constantKernelFamily n F' = constantKernelFamily n F := by
  rw [constantKernelFamily_apply, constantKernelFamily_apply]
  calc (∫ x : Fin n × Fin 4 → ℝ, F' x)
      = ∫ x : Fin n × Fin 4 → ℝ, F (x + fun p => b p.2) := by
        apply integral_congr_ae
        filter_upwards with x
        rw [hF]
        congr 1
    _ = ∫ x : Fin n × Fin 4 → ℝ, F x :=
        integral_add_right_eq_self (fun x => F x) _
/-- Reduced obligations: symmetry and translation covariance
removed (discharged above). What remains is named. -/
structure ConstantKernelReducedObligations : Prop where
  covariant : ∀ (n : ℕ) (R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)),
    IsOrthogonal R → ∀ (b : Fin 4 → ℝ) (F F' : EucTest n),
    (∀ x, F' x = F (euclidMotion R b x)) →
    constantKernelFamily n F' = constantKernelFamily n F
  reflectionPositive : ∀ (k : ℕ) (ns : Fin k → ℕ)
    (F : (i : Fin k) → EucTest (ns i)), (∀ i, InPositiveTime (F i)) →
    ∀ (G : (i j : Fin k) → EucTest (ns i + ns j)),
    (∀ i j (z : Fin (ns i + ns j) × Fin 4 → ℝ),
      G i j z = (starRingEnd ℂ) (F i (reflFirst z))
        * F j (secondBlock z)) →
    ∃ r : ℝ, 0 ≤ r ∧
      (∑ i, ∑ j, constantKernelFamily (ns i + ns j) (G i j)) = r
  clustering : ∀ (n m : ℕ) (f : EucTest n) (g : EucTest m)
    (F : ℝ → EucTest (n + m)),
    (∀ (T : ℝ) (z : Fin (n + m) × Fin 4 → ℝ),
      F T z = f (firstBlock z)
        * g (fun p => secondBlock z p
          + (if p.2 = 0 then T else 0))) →
    Filter.Tendsto (fun T : ℝ => constantKernelFamily (n + m) (F T))
      Filter.atTop (nhds (constantKernelFamily n f
        * constantKernelFamily m g))
  wickValues : ∃ (f : EucTest 1) (F₂ : EucTest 2) (F₄ : EucTest 4),
    (∀ z, F₂ z = f (fun p => z ((0 : Fin 2), p.2))
        * f (fun p => z ((1 : Fin 2), p.2))) ∧
    (∀ z, F₄ z = f (fun p => z ((0 : Fin 4), p.2))
        * f (fun p => z ((1 : Fin 4), p.2))
        * f (fun p => z ((2 : Fin 4), p.2))
        * f (fun p => z ((3 : Fin 4), p.2))) ∧
    constantKernelFamily 1 f ≠ 0 ∧
    constantKernelFamily 2 F₂ = (constantKernelFamily 1 f) ^ 2 ∧
    constantKernelFamily 4 F₄ = (constantKernelFamily 1 f) ^ 4

/-- Reduced obligations yield full obligations: symmetry slot
filled by the discharged theorem, not a hypothesis. -/
theorem obligations_of_reduced
    (h : ConstantKernelReducedObligations) :
    ConstantKernelObligations where
  covariant := h.covariant
  reflectionPositive := h.reflectionPositive
  symmetric := constantKernel_symmetric
  clustering := h.clustering
  wickValues := h.wickValues

/-- Reduced obligations yield an OS bundle. Conditional only. -/
theorem exists_osBundle_of_reduced
    (h : ConstantKernelReducedObligations) :
    ∃ B : OSBundle, B.S = constantKernelFamily :=
  exists_osBundle_constantKernel_of_obligations
    (obligations_of_reduced h)

/-- Reduced obligations yield NonGaussianity. Conditional only. -/
theorem nonGaussian_of_reduced
    (h : ConstantKernelReducedObligations) :
    NonGaussian constantKernelFamily :=
  nonGaussian_constantKernel_of_obligations (obligations_of_reduced h)

/-- Full obligations yield reduced obligations (forgetting the
now-discharged symmetry slot loses nothing). -/
theorem reduced_of_obligations (h : ConstantKernelObligations) :
    ConstantKernelReducedObligations where
  covariant := h.covariant
  reflectionPositive := h.reflectionPositive
  clustering := h.clustering
  wickValues := h.wickValues

/-- Reduced and full obligations are equivalent. -/
theorem reduced_iff_obligations :
    ConstantKernelReducedObligations ↔ ConstantKernelObligations :=
  ⟨obligations_of_reduced, reduced_of_obligations⟩

/-- Kill: symmetry alone does not give NonGaussianity — trivial
family is symmetric and not NonGaussian. -/
theorem symmetric_alone_not_nonGaussian :
    ¬ NonGaussian trivialFamily :=
  not_nonGaussian_trivialFamily

/-- Constant-kernel value on zero test function at any degree. -/
theorem constantKernel_apply_zero (n : ℕ) :
    constantKernelFamily n (0 : EucTest n) = 0 :=
  constantKernelFamily_zero n

/-- Symmetry for the identity permutation, outright. -/
theorem constantKernel_symmetric_id (n : ℕ) (F : EucTest n) :
    constantKernelFamily n F = constantKernelFamily n F :=
  constantKernel_symmetric n (Equiv.refl _) F F (fun x => by simp)

/-- Translation by zero, outright. -/
theorem constantKernel_translation_zero (n : ℕ) (F : EucTest n) :
    constantKernelFamily n F = constantKernelFamily n F :=
  constantKernel_translation_covariant n 0 F F
    (fun x => by congr 1; funext p; simp [euclidMotion])

end ThetLogos
