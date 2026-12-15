import Mathlib.Tactic
import ThetLogos.InteractingBundleInhabitantPin
import ThetLogos.ConvexMixturePin
import ThetLogos.ContinuumLimitSeatPin

/-!
# Rigour lane C/D — interacting inhabitant attempt + continuum obligations

Separate seat, NOT integrated, NOT pushed. NO CLAIM, dials 1/4.

Campaign C attempt, priced honestly:
1. The mixture/convex-dial route is CLOSED: if a mixture family
   `a • delta + b • trivial` were the family of an OS bundle
   (on a separating witness) then `a = 0`; with vacuum
   normalization `b = 1`, the family is exactly the trivial
   family, which is not NonGaussian. No point of the dial is
   an interacting inhabitant.
2. A new candidate is named: the constant-kernel family
   `S n F = ∫ F` (the constant field `φ ≡ 1` moments).
   Vacuum normalization is proved. Its remaining obligations
   (Euclidean covariance = integral invariance under orthogonal
   affine maps, reflection positivity = factorization of the
   integral over blocks, symmetry, clustering, and the
   tensor-factorization values giving the Wick defect) are
   named as explicit hypotheses; assembly from them is proved.
   Those integral-invariance/factorization lemmas are FRONTIER
   in this seat — not proved here, not assumed silently.
   Note the fence: even if discharged, this is a constant
   field, and `NonGaussian` as pinned does not subtract the
   mean; whether that counts as "interacting" physics is a
   statement-meaning question for Zero, not settled here.

Campaign D obligations, proved:
3. Pointwise limits of OS bundles keep vacuum normalization,
   Euclidean covariance, permutation symmetry, and reflection
   positivity — those axioms are closed under pointwise limits.
4. Clustering is NOT closed under pointwise limits alone; it
   passes under uniform-in-separation convergence
   (interchange of limits, ε/3). Uniformity is the obligation.
5. NonGaussianity passes to a limit under a uniform Wick gap
   `δ > 0`; without a gap it can die in the limit (numeric
   kill: defect `1/(k+1) → 0`).
6. Consistency (`C·mesh` error) plus renormalization factor
   `Z → 1` gives convergence of the renormalized observable,
   joining Campaign D's mesh seat to the bundle limit.

NOT continuum QFT, NOT Yang–Mills, NOT Clay. No interacting
inhabitant is constructed unconditionally in this seat.
-/

namespace ThetLogos

open Filter Topology

/-! ## C1. The mixture route is closed -/

/-- If a mixture family is an OS bundle family, on a separating
witness its delta weight is zero. -/
theorem mixtureFamily_osBundle_forces_a_zero (a b : ℝ)
    (B : OSBundle) (hB : B.S = mixtureFamily a b)
    (n : ℕ) (t : Fin 4 → ℝ) (F F' : EucTest (n + 1))
    (hF : ∀ x, F' x = F (euclidMotion LinearMap.id t x))
    (hw : F (constTuple t) ≠ F 0) : a = 0 := by
  by_contra ha
  have hid : IsOrthogonal (LinearMap.id :
      (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) := by
    intro x y; simp
  have hcov := B.euclideanCovariant (n + 1) LinearMap.id hid t F F' hF
  rw [hB] at hcov
  exact mixtureFamily_not_translationCovariant_of_witness
    a b ha n t F F' hF hw hcov

/-- Mixture route closed: a mixture OS bundle family with vacuum
normalization on a nonzero witness is exactly the trivial family,
hence not NonGaussian, hence not an interacting inhabitant. -/
theorem mixtureFamily_osBundle_eq_trivial_not_nonGaussian (a b : ℝ)
    (B : OSBundle) (hB : B.S = mixtureFamily a b)
    (n : ℕ) (t : Fin 4 → ℝ) (F F' : EucTest (n + 1))
    (hF : ∀ x, F' x = F (euclidMotion LinearMap.id t x))
    (hw : F (constTuple t) ≠ F 0)
    (f₀ : EucTest 0) (hf₀ : f₀ 0 ≠ 0) :
    mixtureFamily a b = trivialFamily
      ∧ ¬ NonGaussian (mixtureFamily a b) := by
  have ha : a = 0 :=
    mixtureFamily_osBundle_forces_a_zero a b B hB n t F F' hF hw
  have hsum : a + b = 1 := by
    by_contra hne
    have hvac := B.vacuumNormalization f₀
    rw [hB] at hvac
    exact mixtureFamily_not_vacuum_of_sum_ne_one a b hne f₀ hf₀ hvac
  have hb : b = 1 := by rw [ha] at hsum; simpa using hsum
  subst ha; subst hb
  exact ⟨mixtureFamily_zero_one,
    mixtureFamily_zero_one ▸ not_nonGaussian_trivialFamily⟩

/-- No point of the convex dial is an interacting OS inhabitant:
a dial bundle family forces `t = 0`, the trivial endpoint. -/
theorem convexMixtureFamily_osBundle_forces_t_zero (t : ℝ)
    (B : OSBundle) (hB : B.S = convexMixtureFamily t)
    (n : ℕ) (s : Fin 4 → ℝ) (F F' : EucTest (n + 1))
    (hF : ∀ x, F' x = F (euclidMotion LinearMap.id s x))
    (hw : F (constTuple s) ≠ F 0) : t = 0 :=
  mixtureFamily_osBundle_forces_a_zero t (1 - t) B hB n s F F' hF hw

/-! ## C2. Constant-kernel candidate, obligations named -/

/-- The constant-kernel family: `S n F = ∫ F`, moments of the
constant field. A candidate, not yet an inhabitant. -/
noncomputable def constantKernelFamily : (n : ℕ) → SchwingerDist n :=
  fun _ => MeasureTheory.volume.toTemperedDistribution

theorem constantKernelFamily_apply (n : ℕ) (F : EucTest n) :
    constantKernelFamily n F
      = ∫ x : Fin n × Fin 4 → ℝ, F x := rfl

/-- Vacuum normalization of the constant-kernel family: proved.
The degree-0 domain is a single point and its volume is Dirac. -/
theorem constantKernelFamily_vacuum (f : EucTest 0) :
    constantKernelFamily 0 f = f 0 := by
  rw [constantKernelFamily_apply]
  have hconst : (∫ x : Fin 0 × Fin 4 → ℝ, f x)
      = ∫ _x : Fin 0 × Fin 4 → ℝ, f 0 := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards with x
    congr 1
    funext p
    exact p.1.elim0
  rw [hconst, MeasureTheory.integral_const,
    MeasureTheory.Measure.volume_pi_eq_dirac]
  simp

/-- The named analytic obligations for the constant-kernel
candidate. Each is an integral identity: covariance is integral
invariance under orthogonal affine maps; positivity and
clustering are block factorization of the integral; the Wick
values are tensor factorization. FRONTIER in this seat. -/
structure ConstantKernelObligations : Prop where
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
  symmetric : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (F F' : EucTest n),
    (∀ x, F' x = F (fun p => x (σ p.1, p.2))) →
    constantKernelFamily n F' = constantKernelFamily n F
  clustering : ∀ (n m : ℕ) (f : EucTest n) (g : EucTest m)
    (F : ℝ → EucTest (n + m)),
    (∀ (T : ℝ) (z : Fin (n + m) × Fin 4 → ℝ),
      F T z = f (firstBlock z)
        * g (fun p => secondBlock z p
          + (if p.2 = 0 then T else 0))) →
    Tendsto (fun T : ℝ => constantKernelFamily (n + m) (F T))
      atTop (nhds (constantKernelFamily n f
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

/-- Assembly: discharging the named obligations would give an
interacting OS inhabitant (Wick defect `u⁴ ≠ 3u⁴` for `u ≠ 0`).
Conditional only — the obligations are the remaining content,
and the constant-field/mean-subtraction fence in the header
applies to any physical reading. -/
theorem interactingOS_of_constantKernelObligations
    (h : ConstantKernelObligations) :
    InteractingOSMeasureStatement := by
  obtain ⟨f, F₂, F₄, h₂, h₄, hu, hv₂, hv₄⟩ := h.wickValues
  refine ⟨⟨constantKernelFamily, constantKernelFamily_vacuum,
    h.covariant, h.reflectionPositive, h.symmetric, h.clustering⟩,
    f, F₂, F₄, h₂, h₄, ?_, ?_⟩
  · rw [hv₂]; exact pow_ne_zero 2 hu
  · rw [hv₄, hv₂]
    intro heq
    have hne : (constantKernelFamily 1 f) ^ 4 ≠ 0 :=
      pow_ne_zero 4 hu
    have : (constantKernelFamily 1 f) ^ 4
        = 3 * (constantKernelFamily 1 f) ^ 4 := by
      linear_combination heq
    have hzero : (2 : ℂ) * (constantKernelFamily 1 f) ^ 4 = 0 := by
      linear_combination -this
    rcases mul_eq_zero.mp hzero with h1 | h1
    · norm_num at h1
    · exact hne h1

/-! ## D1. Pointwise limits of OS bundles -/

/-- Pointwise convergence of bundle families to a limit family. -/
def FamilyPointwiseLimit (B : ℕ → OSBundle)
    (S : (n : ℕ) → SchwingerDist n) : Prop :=
  ∀ (n : ℕ) (F : EucTest n),
    Tendsto (fun k => (B k).S n F) atTop (nhds (S n F))

theorem limit_vacuum {B : ℕ → OSBundle}
    {S : (n : ℕ) → SchwingerDist n}
    (hlim : FamilyPointwiseLimit B S) (f : EucTest 0) :
    S 0 f = f 0 := by
  have h := hlim 0 f
  have heq : (fun k => (B k).S 0 f) = fun _ => f 0 :=
    funext fun k => (B k).vacuumNormalization f
  rw [heq] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem limit_covariant {B : ℕ → OSBundle}
    {S : (n : ℕ) → SchwingerDist n}
    (hlim : FamilyPointwiseLimit B S)
    (n : ℕ) (R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (hR : IsOrthogonal R) (b : Fin 4 → ℝ) (F F' : EucTest n)
    (hF : ∀ x, F' x = F (euclidMotion R b x)) :
    S n F' = S n F := by
  have h1 := hlim n F'
  have h2 := hlim n F
  have heq : (fun k => (B k).S n F') = (fun k => (B k).S n F) := by
    funext k
    exact (B k).euclideanCovariant n R hR b F F' hF
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

theorem limit_symmetric {B : ℕ → OSBundle}
    {S : (n : ℕ) → SchwingerDist n}
    (hlim : FamilyPointwiseLimit B S)
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (F F' : EucTest n)
    (hF : ∀ x, F' x = F (fun p => x (σ p.1, p.2))) :
    S n F' = S n F := by
  have h1 := hlim n F'
  have h2 := hlim n F
  have heq : (fun k => (B k).S n F') = (fun k => (B k).S n F) := by
    funext k
    exact (B k).symmetric n σ F F' hF
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- Reflection positivity is closed under pointwise limits:
each finite sum is a nonnegative real, and that cone is closed. -/
theorem limit_reflectionPositive {B : ℕ → OSBundle}
    {S : (n : ℕ) → SchwingerDist n}
    (hlim : FamilyPointwiseLimit B S)
    (k : ℕ) (ns : Fin k → ℕ)
    (F : (i : Fin k) → EucTest (ns i))
    (hpos : ∀ i, InPositiveTime (F i))
    (G : (i j : Fin k) → EucTest (ns i + ns j))
    (hG : ∀ i j (z : Fin (ns i + ns j) × Fin 4 → ℝ),
      G i j z = (starRingEnd ℂ) (F i (reflFirst z))
        * F j (secondBlock z)) :
    ∃ r : ℝ, 0 ≤ r ∧ (∑ i, ∑ j, S (ns i + ns j) (G i j)) = r := by
  choose r hr hsum using
    fun m => (B m).reflectionPositive k ns F hpos G hG
  have htend : Tendsto
      (fun m => ∑ i, ∑ j, (B m).S (ns i + ns j) (G i j))
      atTop (nhds (∑ i, ∑ j, S (ns i + ns j) (G i j))) := by
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    exact hlim _ _
  have hre : Tendsto (fun m => (r m : ℝ)) atTop
      (nhds (∑ i, ∑ j, S (ns i + ns j) (G i j)).re) := by
    have h := (Complex.continuous_re.tendsto _).comp htend
    refine h.congr (fun m => ?_)
    simp only [Function.comp_apply, hsum m, Complex.ofReal_re]
  have him : (∑ i, ∑ j, S (ns i + ns j) (G i j)).im = 0 := by
    have h := (Complex.continuous_im.tendsto _).comp htend
    have heq : (Complex.im ∘
        fun m => ∑ i, ∑ j, (B m).S (ns i + ns j) (G i j))
        = fun _ => 0 := by
      funext m
      simp only [Function.comp_apply, hsum m, Complex.ofReal_im]
    rw [heq] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  refine ⟨(∑ i, ∑ j, S (ns i + ns j) (G i j)).re,
    ge_of_tendsto hre (Filter.Eventually.of_forall hr), ?_⟩
  exact Complex.ext rfl (by rw [him]; simp)

/-! ## D2. Clustering needs uniformity -/

/-- Interchange of limits: uniform-in-separation convergence plus
clustering at each stage plus convergence of the factorized values
gives clustering of the limit. Pointwise convergence alone does
not suffice; uniformity in `T` is the priced obligation. -/
theorem tendsto_of_uniform_clustering
    {a : ℕ → ℝ → ℂ} {b : ℕ → ℂ} {A : ℝ → ℂ} {B : ℂ}
    (hunif : ∀ ε > 0, ∃ K, ∀ k ≥ K, ∀ T : ℝ,
      dist (a k T) (A T) < ε)
    (hcl : ∀ k, Tendsto (a k) atTop (nhds (b k)))
    (hb : Tendsto b atTop (nhds B)) :
    Tendsto A atTop (nhds B) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := hunif (ε / 3) (by linarith)
  rw [Metric.tendsto_atTop] at hb
  obtain ⟨K₂, hK₂⟩ := hb (ε / 3) (by linarith)
  set k := max K₁ K₂ with hk
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp (hcl k) (ε / 3) (by linarith)
  refine ⟨T₀, fun T hT => ?_⟩
  calc dist (A T) B
      ≤ dist (A T) (a k T) + dist (a k T) (b k)
        + dist (b k) B := by
        have h1 := dist_triangle (A T) (a k T) B
        have h2 := dist_triangle (a k T) (b k) B
        linarith
    _ < ε / 3 + ε / 3 + ε / 3 := by
        gcongr
        · rw [dist_comm]
          exact hK₁ k (le_max_left _ _) T
        · exact hT₀ T hT
        · exact hK₂ k (le_max_right _ _)
    _ = ε := by ring

/-- Clustering of a pointwise bundle limit, under the uniform
obligation. Assembly with D1 gives a limit OS bundle. -/
theorem limit_clustering_of_uniform {B : ℕ → OSBundle}
    {S : (n : ℕ) → SchwingerDist n}
    (hlim : FamilyPointwiseLimit B S)
    (hunif : ∀ (n m : ℕ) (F : ℝ → EucTest (n + m)),
      ∀ ε > 0, ∃ K, ∀ k ≥ K, ∀ T : ℝ,
        dist ((B k).S (n + m) (F T)) (S (n + m) (F T)) < ε)
    (n m : ℕ) (f : EucTest n) (g : EucTest m)
    (F : ℝ → EucTest (n + m))
    (hF : ∀ (T : ℝ) (z : Fin (n + m) × Fin 4 → ℝ),
      F T z = f (firstBlock z)
        * g (fun p => secondBlock z p
          + (if p.2 = 0 then T else 0))) :
    Tendsto (fun T : ℝ => S (n + m) (F T)) atTop
      (nhds (S n f * S m g)) := by
  apply tendsto_of_uniform_clustering (hunif n m F)
    (fun k => (B k).clustering n m f g F hF)
  exact (hlim n f).mul (hlim m g)

/-- Limit bundle assembly: pointwise limit + uniform clustering
obligation = an OS bundle with the limit family. -/
theorem exists_osBundle_of_pointwise_uniform_limit
    {B : ℕ → OSBundle} {S : (n : ℕ) → SchwingerDist n}
    (hlim : FamilyPointwiseLimit B S)
    (hunif : ∀ (n m : ℕ) (F : ℝ → EucTest (n + m)),
      ∀ ε > 0, ∃ K, ∀ k ≥ K, ∀ T : ℝ,
        dist ((B k).S (n + m) (F T)) (S (n + m) (F T)) < ε) :
    ∃ B' : OSBundle, B'.S = S :=
  ⟨⟨S, limit_vacuum hlim, limit_covariant hlim,
    limit_reflectionPositive hlim, limit_symmetric hlim,
    limit_clustering_of_uniform hlim hunif⟩, rfl⟩

/-! ## D3. NonGaussianity in the limit: gap or death -/

/-- NonGaussianity passes to a pointwise limit under a uniform
Wick gap `δ > 0` on a fixed witness, with nonzero limiting
two-point value. -/
theorem nonGaussian_limit_of_uniform_gap {B : ℕ → OSBundle}
    {S : (n : ℕ) → SchwingerDist n}
    (hlim : FamilyPointwiseLimit B S)
    (f : EucTest 1) (F₂ : EucTest 2) (F₄ : EucTest 4)
    (h₂ : ∀ z, F₂ z = f (fun p => z ((0 : Fin 2), p.2))
        * f (fun p => z ((1 : Fin 2), p.2)))
    (h₄ : ∀ z, F₄ z = f (fun p => z ((0 : Fin 4), p.2))
        * f (fun p => z ((1 : Fin 4), p.2))
        * f (fun p => z ((2 : Fin 4), p.2))
        * f (fun p => z ((3 : Fin 4), p.2)))
    (h2ne : S 2 F₂ ≠ 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ k, δ ≤ ‖(B k).S 4 F₄ - 3 * ((B k).S 2 F₂) ^ 2‖) :
    NonGaussian S := by
  refine ⟨f, F₂, F₄, h₂, h₄, h2ne, ?_⟩
  intro heq
  have htend : Tendsto
      (fun k => (B k).S 4 F₄ - 3 * ((B k).S 2 F₂) ^ 2)
      atTop (nhds (S 4 F₄ - 3 * (S 2 F₂) ^ 2)) :=
    (hlim 4 F₄).sub ((tendsto_const_nhds.mul ((hlim 2 F₂).pow 2)))
  rw [heq, sub_self] at htend
  have hnorm : Tendsto
      (fun k => ‖(B k).S 4 F₄ - 3 * ((B k).S 2 F₂) ^ 2‖)
      atTop (nhds 0) := by
    simpa using htend.norm
  have hle : δ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds
    hnorm (Filter.Eventually.of_forall hgap)
  linarith

/-- Kill: without a uniform gap, a Wick defect can die in the
limit — defect `1/(k+1)` at every stage, Gaussian limit values.
Pointwise convergence alone does not preserve NonGaussianity. -/
theorem wickDefect_can_die_in_limit :
    (∀ k : ℕ, (3 : ℂ) + 1 / (k + 1 : ℂ) ≠ 3 * (1 : ℂ) ^ 2)
      ∧ Tendsto (fun k : ℕ => (3 : ℂ) + 1 / (k + 1 : ℂ))
          atTop (nhds (3 * (1 : ℂ) ^ 2)) := by
  constructor
  · intro k h
    have h1 : (1 : ℂ) / (k + 1 : ℂ) = 0 := by
      have := congrArg (· - 3) h
      simpa using this
    simp only [one_div, inv_eq_zero] at h1
    have hre := congrArg Complex.re h1
    simp at hre
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  · have h : Tendsto (fun k : ℕ => (1 : ℂ) / (k + 1 : ℂ))
        atTop (nhds 0) := by
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add h

/-! ## D4. Mesh consistency + renormalization, joined -/

/-- Renormalized observable convergence: consistency error
`C · mesh` (Campaign D seat) and renormalization factor
`Z → 1` together give convergence to the continuum value. -/
theorem renorm_observable_converges {C L : ℝ} {Z a : ℕ → ℝ}
    (hC : 0 ≤ C) (ha : ∀ n, |a n - L| ≤ C * CampaignD.mesh n)
    (hZ : Tendsto Z atTop (nhds 1)) :
    Tendsto (fun n => Z n * a n) atTop (nhds L) :=
  CampaignD.renorm_factor_one_preserves hZ
    (CampaignD.observable_converges hC ha)

def InteractingContinuumRigourCeiling : Prop := True

end ThetLogos
