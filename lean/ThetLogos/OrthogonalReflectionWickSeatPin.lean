import ThetLogos.BasisPairSymmetryDischargeSeatPin

/-!
# Ledger 325 — orthogonal covariance / reflection positivity / Wick
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

The constant kernel is `S F = ∫ F`, so its obligations are
integral identities. Block factorization of the integral is
proved outright, and with it reflection positivity and
clustering are discharged outright — no longer hypotheses
(reflection positivity here does not even need the
positive-time support hypothesis; that is a fence on this
candidate, not a claim about interacting theories). Wick
two- and four-point factorization is proved outright from
pointwise tensor factorization; what remains named is the
existence of Schwartz tensor lifts with nonzero one-point
value. Orthogonal covariance: coordinate permutations are
discharged outright, and general orthogonal covariance is
reduced to the pure-orthogonal integral-invariance seat
(translation already discharged in ledger 324). Reduced
obligations v2 — covariant seat plus Wick lift seat — still
yield full obligations, an OS bundle, and NonGaussianity,
conditional only. FRONTIER: general orthogonal covariance
seat, Wick lift existence, interacting inhabitant
unconditionally, continuum limit. NOT continuum
QFT/Yang–Mills/Clay.
-/
open MeasureTheory Filter
namespace ThetLogos

/-- Index split for block factorization:
`(Fin (a+b) × Fin 4) ≃ (Fin a × Fin 4) ⊕ (Fin b × Fin 4)`. -/
def blockIndexEquiv (a b : ℕ) :
    (Fin (a + b) × Fin 4) ≃ (Fin a × Fin 4) ⊕ (Fin b × Fin 4) :=
  (Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl (Fin 4))).trans
    (Equiv.sumProdDistrib (Fin a) (Fin b) (Fin 4))

theorem piCongrLeft_block_inl (a b : ℕ) (z : Fin (a + b) × Fin 4 → ℝ)
    (p : Fin a × Fin 4) :
    (MeasurableEquiv.piCongrLeft
      (fun _ : (Fin a × Fin 4) ⊕ (Fin b × Fin 4) => ℝ)
      (blockIndexEquiv a b) z) (Sum.inl p) = firstBlock z p := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ)
    (blockIndexEquiv a b) z ((blockIndexEquiv a b).symm (Sum.inl p))
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  simp [blockIndexEquiv, firstBlock]

theorem piCongrLeft_block_inr (a b : ℕ) (z : Fin (a + b) × Fin 4 → ℝ)
    (p : Fin b × Fin 4) :
    (MeasurableEquiv.piCongrLeft
      (fun _ : (Fin a × Fin 4) ⊕ (Fin b × Fin 4) => ℝ)
      (blockIndexEquiv a b) z) (Sum.inr p) = secondBlock z p := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ)
    (blockIndexEquiv a b) z ((blockIndexEquiv a b).symm (Sum.inr p))
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  simp [blockIndexEquiv, secondBlock]

/-- Block factorization of the integral, outright: a product
of a first-block function and a second-block function
integrates to the product of the integrals. -/
theorem integral_block_mul (a b : ℕ)
    (F : (Fin a × Fin 4 → ℝ) → ℂ) (G : (Fin b × Fin 4 → ℝ) → ℂ) :
    (∫ z : Fin (a + b) × Fin 4 → ℝ, F (firstBlock z) * G (secondBlock z))
      = (∫ x, F x) * (∫ y, G y) := by
  have h1 := (volume_measurePreserving_piCongrLeft
    (fun _ : (Fin a × Fin 4) ⊕ (Fin b × Fin 4) => ℝ)
    (blockIndexEquiv a b)).integral_comp'
    (fun w => F (fun p => w (Sum.inl p)) * G (fun p => w (Sum.inr p)))
  have h2 := (volume_measurePreserving_sumPiEquivProdPi
    (fun _ : (Fin a × Fin 4) ⊕ (Fin b × Fin 4) => ℝ)).integral_comp'
    (fun q : (Fin a × Fin 4 → ℝ) × (Fin b × Fin 4 → ℝ) => F q.1 * G q.2)
  have hvol : (volume :
      Measure ((Fin a × Fin 4 → ℝ) × (Fin b × Fin 4 → ℝ)))
      = volume.prod volume := rfl
  calc (∫ z : Fin (a + b) × Fin 4 → ℝ, F (firstBlock z) * G (secondBlock z))
      = ∫ z : Fin (a + b) × Fin 4 → ℝ,
          F (fun p => (MeasurableEquiv.piCongrLeft
            (fun _ : (Fin a × Fin 4) ⊕ (Fin b × Fin 4) => ℝ)
            (blockIndexEquiv a b) z) (Sum.inl p))
          * G (fun p => (MeasurableEquiv.piCongrLeft
            (fun _ : (Fin a × Fin 4) ⊕ (Fin b × Fin 4) => ℝ)
            (blockIndexEquiv a b) z) (Sum.inr p)) := by
        apply integral_congr_ae
        filter_upwards with z
        congr 2
        · funext p; exact (piCongrLeft_block_inl a b z p).symm
        · funext p; exact (piCongrLeft_block_inr a b z p).symm
    _ = ∫ w : (Fin a × Fin 4) ⊕ (Fin b × Fin 4) → ℝ,
          F (fun p => w (Sum.inl p)) * G (fun p => w (Sum.inr p)) := h1
    _ = ∫ q : (Fin a × Fin 4 → ℝ) × (Fin b × Fin 4 → ℝ),
          F q.1 * G q.2 := by
        rw [← h2]
        apply integral_congr_ae
        filter_upwards with w
        simp [MeasurableEquiv.sumPiEquivProdPi]
    _ = (∫ x, F x) * (∫ y, G y) := by
        rw [hvol, integral_prod_mul]

/-- Constant-kernel block factorization from pointwise
factorization of the test function. -/
theorem constantKernel_block_factor (a b : ℕ)
    (F : EucTest a) (G : EucTest b) (H : EucTest (a + b))
    (hH : ∀ z, H z = F (firstBlock z) * G (secondBlock z)) :
    constantKernelFamily (a + b) H
      = constantKernelFamily a F * constantKernelFamily b G := by
  rw [constantKernelFamily_apply, constantKernelFamily_apply,
    constantKernelFamily_apply]
  rw [← integral_block_mul a b (fun x => F x) (fun y => G y)]
  apply integral_congr_ae
  filter_upwards with z
  exact hH z

/-- Time-reflection of a coordinate tuple: negate coordinate
`0` of every point. -/
def reflCoordMap {a : ℕ} (x : Fin a × Fin 4 → ℝ) :
    Fin a × Fin 4 → ℝ :=
  fun p => if p.2 = 0 then -x p else x p

/-- `reflFirst` is reflection of the first block. -/
theorem reflFirst_eq_reflCoordMap_firstBlock {a b : ℕ}
    (z : Fin (a + b) × Fin 4 → ℝ) :
    reflFirst z = reflCoordMap (firstBlock z) := rfl

/-- Integral invariance under time reflection, outright:
coordinatewise sign flips preserve volume. -/
theorem integral_reflCoordMap {a : ℕ}
    (F : (Fin a × Fin 4 → ℝ) → ℂ) :
    (∫ x, F (reflCoordMap x)) = ∫ x, F x := by
  let e : (Fin a × Fin 4 → ℝ) ≃ᵐ (Fin a × Fin 4 → ℝ) :=
    MeasurableEquiv.piCongrRight (fun p =>
      if p.2 = 0 then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ)
  have hmp : MeasurePreserving e volume volume := by
    have h := volume_preserving_pi (α' := fun _ : Fin a × Fin 4 => ℝ)
      (β' := fun _ : Fin a × Fin 4 => ℝ)
      (f := fun p => if p.2 = 0 then (MeasurableEquiv.neg ℝ : ℝ → ℝ)
        else (MeasurableEquiv.refl ℝ : ℝ → ℝ)) (fun p => by
        by_cases hp : p.2 = 0 <;> simp only [hp, ite_true, ite_false]
        · simpa using Measure.measurePreserving_neg (volume : Measure ℝ)
        · exact MeasurePreserving.id _)
    convert h using 1
    funext a p
    by_cases hp : p.2 = 0 <;>
      simp [e, MeasurableEquiv.piCongrRight, hp]
  have h := hmp.integral_comp' F
  rw [← h]
  apply integral_congr_ae
  filter_upwards with x
  congr 1
  funext p
  by_cases hp : p.2 = 0 <;> simp [e, reflCoordMap, hp,
    MeasurableEquiv.piCongrRight]

/-- Reflection factorization: the constant kernel on a
reflected-conjugate times second-block test function is
`conj (S F) * S G`. -/
theorem constantKernel_reflection_factor (a b : ℕ)
    (F : EucTest a) (G : EucTest b) (H : EucTest (a + b))
    (hH : ∀ z, H z = (starRingEnd ℂ) (F (reflFirst z))
      * G (secondBlock z)) :
    constantKernelFamily (a + b) H
      = (starRingEnd ℂ) (constantKernelFamily a F)
        * constantKernelFamily b G := by
  rw [constantKernelFamily_apply, constantKernelFamily_apply,
    constantKernelFamily_apply]
  calc (∫ z : Fin (a + b) × Fin 4 → ℝ, H z)
      = ∫ z : Fin (a + b) × Fin 4 → ℝ,
          (starRingEnd ℂ) (F (reflCoordMap (firstBlock z)))
            * G (secondBlock z) := by
        apply integral_congr_ae
        filter_upwards with z
        rw [hH z, reflFirst_eq_reflCoordMap_firstBlock]
    _ = (∫ x, (starRingEnd ℂ) (F (reflCoordMap x)))
          * (∫ y, G y) :=
        integral_block_mul a b
          (fun x => (starRingEnd ℂ) (F (reflCoordMap x)))
          (fun y => G y)
    _ = (starRingEnd ℂ) (∫ x, F x) * (∫ y, G y) := by
        congr 1
        rw [integral_conj, integral_reflCoordMap]

/-- Reflection positivity discharged outright for the
constant kernel: the double sum is `|∑ S (F i)|² ≥ 0`.
Positive-time support is not needed for this candidate. -/
theorem constantKernel_reflectionPositive (k : ℕ) (ns : Fin k → ℕ)
    (F : (i : Fin k) → EucTest (ns i))
    (_hF : ∀ i, InPositiveTime (F i))
    (G : (i j : Fin k) → EucTest (ns i + ns j))
    (hG : ∀ i j (z : Fin (ns i + ns j) × Fin 4 → ℝ),
      G i j z = (starRingEnd ℂ) (F i (reflFirst z))
        * F j (secondBlock z)) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∑ i, ∑ j, constantKernelFamily (ns i + ns j) (G i j)) = r := by
  refine ⟨Complex.normSq (∑ i, constantKernelFamily (ns i) (F i)),
    Complex.normSq_nonneg _, ?_⟩
  rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact constantKernel_reflection_factor (ns i) (ns j) (F i) (F j)
    (G i j) (hG i j)

/-- Clustering discharged outright for the constant kernel:
the separated pairing is exactly the product at every
separation `T`, by block factorization and translation
invariance. -/
theorem constantKernel_clustering (n m : ℕ) (f : EucTest n)
    (g : EucTest m) (F : ℝ → EucTest (n + m))
    (hF : ∀ (T : ℝ) (z : Fin (n + m) × Fin 4 → ℝ),
      F T z = f (firstBlock z)
        * g (fun p => secondBlock z p
          + (if p.2 = 0 then T else 0))) :
    Tendsto (fun T : ℝ => constantKernelFamily (n + m) (F T))
      atTop (nhds (constantKernelFamily n f
        * constantKernelFamily m g)) := by
  have hconst : ∀ T : ℝ, constantKernelFamily (n + m) (F T)
      = constantKernelFamily n f * constantKernelFamily m g := by
    intro T
    rw [constantKernelFamily_apply, constantKernelFamily_apply,
      constantKernelFamily_apply]
    calc (∫ z : Fin (n + m) × Fin 4 → ℝ, F T z)
        = ∫ z : Fin (n + m) × Fin 4 → ℝ, f (firstBlock z)
            * g (fun p => secondBlock z p
              + (if p.2 = 0 then T else 0)) := by
          apply integral_congr_ae
          filter_upwards with z
          exact hF T z
      _ = (∫ x, f x) * (∫ y : Fin m × Fin 4 → ℝ,
            g (fun p : Fin m × Fin 4 => y p
              + (if p.2 = 0 then T else 0))) :=
          integral_block_mul n m (fun x => f x)
            (fun y => g (fun p => y p
              + (if p.2 = 0 then T else 0)))
      _ = (∫ x, f x) * (∫ y, g y) := by
          congr 1
          exact integral_add_right_eq_self (fun y => g y) _
  simp only [hconst]
  exact tendsto_const_nhds

/-- Wick two-point factorization outright from pointwise
tensor factorization. -/
theorem constantKernel_wick_twoPoint (f : EucTest 1) (F₂ : EucTest 2)
    (h₂ : ∀ z, F₂ z = f (fun p => z ((0 : Fin 2), p.2))
      * f (fun p => z ((1 : Fin 2), p.2))) :
    constantKernelFamily 2 F₂ = (constantKernelFamily 1 f) ^ 2 := by
  have h := constantKernel_block_factor 1 1 f f F₂ (fun z => by
    rw [h₂ z]
    congr 2 <;> funext p <;>
      have hp : p.1 = 0 := Fin.eq_zero p.1 <;>
      simp [firstBlock, secondBlock, hp])
  simpa [pow_two] using h

/-- Wick four-point factorization outright from pointwise
tensor factorization, by iterated block factorization on
plain functions. -/
theorem constantKernel_wick_fourPoint (f : EucTest 1)
    (F₄ : EucTest 4)
    (h₄ : ∀ z, F₄ z = f (fun p => z ((0 : Fin 4), p.2))
      * f (fun p => z ((1 : Fin 4), p.2))
      * f (fun p => z ((2 : Fin 4), p.2))
      * f (fun p => z ((3 : Fin 4), p.2))) :
    constantKernelFamily 4 F₄ = (constantKernelFamily 1 f) ^ 4 := by
  rw [constantKernelFamily_apply, constantKernelFamily_apply]
  have pt0 : ∀ (a : ℕ) (z : Fin (1 + a) × Fin 4 → ℝ),
      firstBlock z = (fun p => z ((0 : Fin (1 + a)), p.2)) := by
    intro a z
    funext p
    have hp : p.1 = 0 := Fin.eq_zero p.1
    simp only [firstBlock, hp]
    congr 2
  have e2 : (∫ y : Fin 2 × Fin 4 → ℝ,
        f (fun p => y ((0 : Fin 2), p.2))
        * f (fun p => y ((1 : Fin 2), p.2)))
      = (∫ x, f x) * (∫ x, f x) := by
    rw [← integral_block_mul 1 1 (fun x => f x) (fun y => f y)]
    apply integral_congr_ae
    filter_upwards with z
    have eq0 : f (fun p => z ((0 : Fin 2), p.2)) = f (firstBlock (n := 1) (m := 1) z) := by
      rw [pt0 1 z]
    have eq1 : f (fun p => z ((1 : Fin 2), p.2)) = f (secondBlock (n := 1) (m := 1) z) := by
      congr 1
      funext p
      have hp : p.1 = 0 := Fin.eq_zero p.1
      simp [secondBlock, hp]
    rw [eq0, eq1]
  have e3 : (∫ y : Fin 3 × Fin 4 → ℝ,
        f (fun p => y ((0 : Fin 3), p.2))
        * f (fun p => y ((1 : Fin 3), p.2))
        * f (fun p => y ((2 : Fin 3), p.2)))
      = (∫ x, f x) * ((∫ x, f x) * (∫ x, f x)) := by
    calc (∫ y : Fin 3 × Fin 4 → ℝ,
          f (fun p => y ((0 : Fin 3), p.2))
          * f (fun p => y ((1 : Fin 3), p.2))
          * f (fun p => y ((2 : Fin 3), p.2)))
        = ∫ z : Fin (1 + 2) × Fin 4 → ℝ, f (firstBlock z)
            * (f (fun p => secondBlock z ((0 : Fin 2), p.2))
              * f (fun p => secondBlock z ((1 : Fin 2), p.2))) := by
          apply integral_congr_ae
          filter_upwards with z
          have eq0 : f (fun p => z ((0 : Fin 3), p.2))
              = f (firstBlock (n := 1) (m := 2) z) := by
            rw [pt0 2 z]
          have eq1 : f (fun p => z ((1 : Fin 3), p.2))
              = f (fun p => secondBlock z ((0 : Fin 2), p.2)) := by
            rfl
          have eq2 : f (fun p => z ((2 : Fin 3), p.2))
              = f (fun p => secondBlock z ((1 : Fin 2), p.2)) := by
            rfl
          rw [eq0, eq1, eq2]
          ring
      _ = (∫ x, f x) * (∫ y : Fin 2 × Fin 4 → ℝ,
            f (fun p => y ((0 : Fin 2), p.2))
            * f (fun p => y ((1 : Fin 2), p.2))) :=
          integral_block_mul 1 2 (fun x => f x)
            (fun y => f (fun p => y ((0 : Fin 2), p.2))
              * f (fun p => y ((1 : Fin 2), p.2)))
      _ = (∫ x, f x) * ((∫ x, f x) * (∫ x, f x)) := by rw [e2]
  have e4 : (∫ z : Fin 4 × Fin 4 → ℝ, F₄ z)
      = (∫ x, f x) * ((∫ x, f x) * ((∫ x, f x) * (∫ x, f x))) := by
    calc (∫ z : Fin 4 × Fin 4 → ℝ, F₄ z)
        = ∫ z : Fin (1 + 3) × Fin 4 → ℝ, f (firstBlock z)
            * (f (fun p => secondBlock z ((0 : Fin 3), p.2))
              * f (fun p => secondBlock z ((1 : Fin 3), p.2))
              * f (fun p => secondBlock z ((2 : Fin 3), p.2))) := by
          apply integral_congr_ae
          filter_upwards with z
          have eq0 : f (fun p => z ((0 : Fin 4), p.2))
              = f (firstBlock (n := 1) (m := 3) z) := by
            rw [pt0 3 z]
          have eq1 : f (fun p => z ((1 : Fin 4), p.2))
              = f (fun p => secondBlock z ((0 : Fin 3), p.2)) := by
            rfl
          have eq2 : f (fun p => z ((2 : Fin 4), p.2))
              = f (fun p => secondBlock z ((1 : Fin 3), p.2)) := by
            rfl
          have eq3 : f (fun p => z ((3 : Fin 4), p.2))
              = f (fun p => secondBlock z ((2 : Fin 3), p.2)) := by
            rfl
          rw [h₄ z, eq0, eq1, eq2, eq3]
          ring
      _ = (∫ x, f x) * (∫ y : Fin 3 × Fin 4 → ℝ,
            f (fun p => y ((0 : Fin 3), p.2))
            * f (fun p => y ((1 : Fin 3), p.2))
            * f (fun p => y ((2 : Fin 3), p.2))) :=
          integral_block_mul 1 3 (fun x => f x)
            (fun y => f (fun p => y ((0 : Fin 3), p.2))
              * f (fun p => y ((1 : Fin 3), p.2))
              * f (fun p => y ((2 : Fin 3), p.2)))
      _ = (∫ x, f x) * ((∫ x, f x) * ((∫ x, f x) * (∫ x, f x))) := by
          rw [e3]
  rw [e4]
  ring

/-- The Wick lift seat: existence of Schwartz tensor lifts
with nonzero one-point value. Named, not discharged —
factorization itself is proved above. -/
structure WickLiftSeat : Prop where
  exists_lift : ∃ (f : EucTest 1) (F₂ : EucTest 2) (F₄ : EucTest 4),
    (∀ z, F₂ z = f (fun p => z ((0 : Fin 2), p.2))
        * f (fun p => z ((1 : Fin 2), p.2))) ∧
    (∀ z, F₄ z = f (fun p => z ((0 : Fin 4), p.2))
        * f (fun p => z ((1 : Fin 4), p.2))
        * f (fun p => z ((2 : Fin 4), p.2))
        * f (fun p => z ((3 : Fin 4), p.2))) ∧
    constantKernelFamily 1 f ≠ 0

/-- The Wick lift seat yields the Wick values obligation,
via outright factorization. -/
theorem wickValues_of_liftSeat (h : WickLiftSeat) :
    ∃ (f : EucTest 1) (F₂ : EucTest 2) (F₄ : EucTest 4),
      (∀ z, F₂ z = f (fun p => z ((0 : Fin 2), p.2))
          * f (fun p => z ((1 : Fin 2), p.2))) ∧
      (∀ z, F₄ z = f (fun p => z ((0 : Fin 4), p.2))
          * f (fun p => z ((1 : Fin 4), p.2))
          * f (fun p => z ((2 : Fin 4), p.2))
          * f (fun p => z ((3 : Fin 4), p.2))) ∧
      constantKernelFamily 1 f ≠ 0 ∧
      constantKernelFamily 2 F₂ = (constantKernelFamily 1 f) ^ 2 ∧
      constantKernelFamily 4 F₄ = (constantKernelFamily 1 f) ^ 4 := by
  obtain ⟨f, F₂, F₄, h₂, h₄, hu⟩ := h.exists_lift
  exact ⟨f, F₂, F₄, h₂, h₄, hu,
    constantKernel_wick_twoPoint f F₂ h₂,
    constantKernel_wick_fourPoint f F₄ h₄⟩

/-- Coordinate permutation as a linear map on `ℝ⁴`. -/
def coordPermLinear (σ : Equiv.Perm (Fin 4)) :
    (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x c := x (σ c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate permutations are orthogonal. -/
theorem isOrthogonal_coordPerm (σ : Equiv.Perm (Fin 4)) :
    IsOrthogonal (coordPermLinear σ) := by
  intro x y
  exact Equiv.sum_comp σ (fun c => x c * y c)

/-- Orthogonal covariance for coordinate permutations,
discharged outright: index reindexing plus translation
invariance. -/
theorem constantKernel_covariant_coordPerm (n : ℕ)
    (σ : Equiv.Perm (Fin 4)) (b : Fin 4 → ℝ)
    (F F' : EucTest n)
    (hF : ∀ x, F' x = F (euclidMotion (coordPermLinear σ) b x)) :
    constantKernelFamily n F' = constantKernelFamily n F := by
  rw [constantKernelFamily_apply, constantKernelFamily_apply]
  have h1 := (volume_measurePreserving_piCongrLeft
    (fun _ : Fin n × Fin 4 => ℝ)
    (Equiv.prodCongr (Equiv.refl (Fin n)) σ.symm)).integral_comp'
    (fun y => F (y + fun p => b p.2))
  rw [← integral_add_right_eq_self (fun y => F y)
    (fun p : Fin n × Fin 4 => b p.2), ← h1]
  apply integral_congr_ae
  filter_upwards with x
  rw [hF x]
  congr 1
  funext p
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ)
    (Equiv.prodCongr (Equiv.refl (Fin n)) σ.symm) x
    ((Equiv.prodCongr (Equiv.refl (Fin n)) σ.symm).symm p)
  rw [Equiv.apply_symm_apply] at h
  simp only [euclidMotion, coordPermLinear, LinearMap.coe_mk,
    AddHom.coe_mk, Pi.add_apply]
  rw [h]
  rfl

/-- General orthogonal covariance reduced to the
pure-orthogonal seat: integral invariance under the diagonal
action of orthogonal `R` (no translation), for plain
functions. Translation is already discharged. -/
theorem constantKernel_covariant_of_pureOrthogonal
    (hseat : ∀ (n : ℕ) (R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)),
      IsOrthogonal R → ∀ Φ : (Fin n × Fin 4 → ℝ) → ℂ,
      (∫ x, Φ (euclidMotion R 0 x)) = ∫ x, Φ x)
    (n : ℕ) (R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (hR : IsOrthogonal R)
    (b : Fin 4 → ℝ) (F F' : EucTest n)
    (hF : ∀ x, F' x = F (euclidMotion R b x)) :
    constantKernelFamily n F' = constantKernelFamily n F := by
  rw [constantKernelFamily_apply, constantKernelFamily_apply]
  have hdiag : (∫ x : Fin n × Fin 4 → ℝ, F' x)
      = ∫ x : Fin n × Fin 4 → ℝ,
          (fun y => F (y + fun p : Fin n × Fin 4 => b p.2))
            (euclidMotion R 0 x) := by
    apply integral_congr_ae
    filter_upwards with x
    rw [hF x]
    congr 1
    funext p
    simp [euclidMotion, Pi.add_apply]
  rw [hdiag, hseat n R hR (fun y => F (y + fun p : Fin n × Fin 4 => b p.2))]
  exact integral_add_right_eq_self (fun y => F y) _

/-- Reduced obligations v2: only the general covariance
obligation and the Wick lift seat remain named. Symmetry,
translation, reflection positivity, and clustering are
discharged outright above and in ledger 324. -/
structure ConstantKernelReduced2Obligations : Prop where
  covariant : ∀ (n : ℕ) (R : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)),
    IsOrthogonal R → ∀ (b : Fin 4 → ℝ) (F F' : EucTest n),
    (∀ x, F' x = F (euclidMotion R b x)) →
    constantKernelFamily n F' = constantKernelFamily n F
  wickLift : WickLiftSeat

/-- Reduced v2 yields full obligations. Conditional only. -/
theorem obligations_of_reduced2
    (h : ConstantKernelReduced2Obligations) :
    ConstantKernelObligations where
  covariant := h.covariant
  reflectionPositive := constantKernel_reflectionPositive
  symmetric := constantKernel_symmetric
  clustering := constantKernel_clustering
  wickValues := wickValues_of_liftSeat h.wickLift

/-- Reduced v2 yields an OS bundle. Conditional only. -/
theorem exists_osBundle_of_reduced2
    (h : ConstantKernelReduced2Obligations) :
    ∃ B : OSBundle, B.S = constantKernelFamily :=
  exists_osBundle_constantKernel_of_obligations
    (obligations_of_reduced2 h)

/-- Reduced v2 yields NonGaussianity. Conditional only. -/
theorem nonGaussian_of_reduced2
    (h : ConstantKernelReduced2Obligations) :
    NonGaussian constantKernelFamily :=
  nonGaussian_constantKernel_of_obligations
    (obligations_of_reduced2 h)

/-- Kill: reflection positivity alone does not give
NonGaussianity — the trivial family is not NonGaussian. -/
theorem reflectionPositive_alone_not_nonGaussian :
    ¬ NonGaussian trivialFamily :=
  not_nonGaussian_trivialFamily

/-- Kill: Wick factorization with zero one-point value gives
zero two-point value — the nonzero lift is real content. -/
theorem wick_twoPoint_zero_of_onePoint_zero (f : EucTest 1)
    (F₂ : EucTest 2)
    (h₂ : ∀ z, F₂ z = f (fun p => z ((0 : Fin 2), p.2))
      * f (fun p => z ((1 : Fin 2), p.2)))
    (hu : constantKernelFamily 1 f = 0) :
    constantKernelFamily 2 F₂ = 0 := by
  rw [constantKernel_wick_twoPoint f F₂ h₂, hu]
  norm_num

end ThetLogos
