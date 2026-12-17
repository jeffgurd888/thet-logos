import ThetLogos.InfiniteVolumeDLRSeatPin
import ThetLogos.KolmogorovExtension

/-!
# ThetLogos.ProjectiveLimitGibbsSeatPin

**Kolmogorov projective limit for a consistent family of finite
Bool configuration laws, its DLR limit shadow, and the kill of
inconsistent families. Finite Bool configs only at each seat;
the limit is a genuine Mathlib projective-limit measure on
`∀ i : ι, Bool`.**

This pin closes the gap explicitly left open in
`InfiniteVolumeDLRSeatPin`: that pin proved the finite projective
tower, overlap agreement, a per-volume tightness shadow, and the
finite-volume DLR assembly, and it recorded Kolmogorov /
projective-limit existence as frontier. Here the missing step is
supplied for exactly the families that pin can certify:

**Setup.** Sites `ι` (arbitrary, `[DecidableEq ι]`; countable for
the limit theorem), volumes `V : Finset ι`, configurations
`↥V → Bool`, real laws `μ V : (↥V → Bool) → ℝ`, marginals
`fvMarg`, consistency `FVConsistent`, and the packaged
`ConsistentFamily` — all from `InfiniteVolumeDLRSeatPin`,
unchanged.

**What is proved.**

* *Real laws as measures:* each finite law `μ` becomes a genuine
  Mathlib measure `boolMeasure μ` on `↥V → Bool`, the finite sum
  of weighted Dirac masses `∑ σ, ENNReal.ofReal (μ σ) • dirac σ`.
  Its mass on a finite set of configurations is the sum of the
  `ofReal` masses (`boolMeasure_coe_finset`), on a singleton it
  is `ENNReal.ofReal (μ σ)` (`boolMeasure_singleton`), and a
  `FiniteProb` law gives a probability measure
  (`boolMeasure_isProbabilityMeasure`).
* *Consistency is projectivity:* for a `ConsistentFamily`,
  the measure family `V ↦ boolMeasure (fam.μ V)` is a Mathlib
  projective measure family (`boolMeasure_isProjective`):
  marginalising is exactly the `fvMarg` identity the family is
  assumed to satisfy, read on singletons, and finite discrete
  measures are determined by singletons. Conversely, any
  projective-limit shadow for a family of probability laws
  forces `FVConsistent` (`consistent_of_isProjectiveLimit`).
* *Kolmogorov limit (FULL, for consistent families):* for
  countable `ι`, `ThetLogos.exists_isProjectiveLimit`
  (the corpus Kolmogorov extension, MQ3-1, built on Mathlib's
  `projectiveFamilyContent` / Carathéodory route) gives a
  probability measure `μ∞` on `∀ i : ι, Bool` which is the
  projective limit of the seat measures
  (`exists_projectiveLimit_boolMeasure`). Its cylinder masses
  are exactly the finite seat masses
  (`projectiveLimit_cylinder_singleton`).
* *DLR limit shadow:* `IsDLRLimitShadow fam μ∞` is defined to
  be exactly that projective-limit property. A consistent
  family therefore has a DLR limit shadow
  (`exists_dlrLimitShadow`), the shadow is a probability
  measure, its finite marginals recover the family's laws
  pointwise (`dlrLimitShadow_marginal`), and the shadow is
  unique (`dlrLimitShadow_unique`, Mathlib projective-limit
  uniqueness). This is a **shadow** in the precise sense
  recorded here: it asserts the existence and marginals of the
  limit measure, and **no** infinite-volume DLR equation, no
  infinite-volume Gibbs specification, and no conditional
  probabilities on the infinite configuration space are stated
  or proved.
* *Concrete seat:* the all-`false` Dirac family `zeroFamily`
  is a `ConsistentFamily` (Dirac marginals, from the previous
  pin), its seat measures are the Dirac measures
  (`boolMeasure_zeroFamily`), and its limit is identified
  exactly: the Dirac mass at the all-`false` infinite
  configuration (`isProjectiveLimit_dirac_zeroFamily`).
* *Kills (proved):* an inconsistent family has no projective
  limit and no DLR limit shadow. In particular the previous
  pin's two-site bad family `fvBad` — a probability law and
  tight at every volume — satisfies
  `fvBad_no_projectiveLimit` and `fvBad_no_dlrLimitShadow`:
  a shadow for `fvBad` would force `FVConsistent fvBad`,
  contradicting `fvBad_not_consistent`. Tightness plus
  per-volume laws therefore do not buy a limit; consistency
  is exactly the load-bearing hypothesis, and with it the
  limit above is a theorem, not a hope.

**Frontier / not claimed:** any infinite-volume DLR equation
or Gibbs specification on `ι → Bool`; conditional
probabilities in infinite volume; phase transitions;
thermodynamic or continuum limits; uniformity in the volume;
continuum mass gap; Yang–Mills; Clay.

**Grade: NO CLAIM · dials 1/4, move 0.**
-/

open MeasureTheory

namespace ThetLogos

section Seats

variable {ι : Type*} [DecidableEq ι]

/-! ## Real finite laws as Mathlib measures -/

/-- A real law on the configurations of one finite volume, as a
Mathlib measure: the finite sum of weighted Dirac masses. The
configuration type is written in the `∀ j : ↥V, Bool` form
Mathlib's projective-family API uses. -/
noncomputable def boolMeasure {V : Finset ι}
    (μ : (∀ j : ↥V, Bool) → ℝ) : Measure (∀ j : ↥V, Bool) :=
  ∑ σ, ENNReal.ofReal (μ σ) • Measure.dirac σ

/-- The `boolMeasure` mass of a finite set of configurations is
the sum of the `ofReal` masses of its members. -/
theorem boolMeasure_coe_finset {V : Finset ι}
    (μ : (∀ j : ↥V, Bool) → ℝ) (T : Finset (∀ j : ↥V, Bool)) :
    boolMeasure μ ↑T = ∑ τ ∈ T, ENNReal.ofReal (μ τ) := by
  classical
  unfold boolMeasure
  rw [MeasureTheory.Measure.finsetSum_apply]
  have hterm : ∀ τ : ∀ j : ↥V, Bool,
      (ENNReal.ofReal (μ τ) • Measure.dirac τ) ↑T
        = if τ ∈ T then ENNReal.ofReal (μ τ) else 0 := by
    intro τ
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
    by_cases hτ : τ ∈ T
    · rw [if_pos hτ, Set.indicator_of_mem (Finset.mem_coe.mpr hτ),
        Pi.one_apply, mul_one]
    · rw [if_neg hτ, Set.indicator_of_notMem
          (fun h => hτ (Finset.mem_coe.mp h)), mul_zero]
  rw [Finset.sum_congr rfl (fun τ _ => hterm τ),
    Finset.sum_ite_mem Finset.univ T
      (fun τ => ENNReal.ofReal (μ τ))]
  simp

/-- The `boolMeasure` mass of a singleton is `ofReal` of the
law's mass at that configuration. -/
theorem boolMeasure_singleton {V : Finset ι}
    (μ : (∀ j : ↥V, Bool) → ℝ) (σ : ∀ j : ↥V, Bool) :
    boolMeasure μ {σ} = ENNReal.ofReal (μ σ) := by
  have h := boolMeasure_coe_finset μ {σ}
  rw [Finset.coe_singleton, Finset.sum_singleton] at h
  exact h

/-- A probability law gives a probability measure. -/
theorem boolMeasure_isProbabilityMeasure {V : Finset ι}
    {μ : (∀ j : ↥V, Bool) → ℝ} (hμ : FiniteProb μ) :
    IsProbabilityMeasure (boolMeasure μ) := by
  refine ⟨?_⟩
  show boolMeasure μ Set.univ = 1
  rw [← Finset.coe_univ, boolMeasure_coe_finset,
    ← ENNReal.ofReal_sum_of_nonneg (fun τ _ => hμ.nonneg τ),
    hμ.sum_one, ENNReal.ofReal_one]

instance boolMeasure_isProbabilityMeasure' {V : Finset ι}
    (fam : ConsistentFamily ι) :
    IsProbabilityMeasure (boolMeasure (fam.μ V)) :=
  boolMeasure_isProbabilityMeasure (fam.prob V)

/-! ## Consistency is projectivity, and back -/

/-- The singleton mass of a marginal measure: pushing
`boolMeasure (μ V)` forward along restriction to `W` gives, at
the singleton `σ`, the `ofReal` of the finite marginal
`fvMarg`. -/
theorem map_restrict_boolMeasure_singleton {W V : Finset ι}
    (h : W ⊆ V) {μ : (∀ j : ↥V, Bool) → ℝ}
    (hμ : ∀ τ, 0 ≤ μ τ) (σ : ∀ j : ↥W, Bool) :
    (boolMeasure μ).map
        (Finset.restrict₂ (π := fun _ : ι => Bool) h) {σ}
      = ENNReal.ofReal (fvMarg h μ σ) := by
  classical
  have hmeas : Measurable
      (Finset.restrict₂ (π := fun _ : ι => Bool) h) :=
    Finset.measurable_restrict₂ h
  rw [Measure.map_apply hmeas (MeasurableSet.singleton σ)]
  have hset : Finset.restrict₂ (π := fun _ : ι => Bool) h ⁻¹' {σ}
      = ↑(Finset.univ.filter
          (fun τ => Finset.restrict₂ (π := fun _ : ι => Bool) h τ
            = σ)) := by
    ext τ
    simp [Finset.mem_filter]
  rw [hset, boolMeasure_coe_finset,
    ← ENNReal.ofReal_sum_of_nonneg (fun τ _ => hμ τ)]
  congr 1
  unfold fvMarg
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases hc : fvRestrict h τ = σ
  · have hc2 : Finset.restrict₂ (π := fun _ : ι => Bool) h τ
        = σ := hc
    simp [hc, hc2]
  · have hc2 : ¬ Finset.restrict₂ (π := fun _ : ι => Bool) h τ
        = σ := hc
    simp [hc, hc2]

/-- **Consistency ⇒ projectivity.** The seat measures of a
consistent family form a Mathlib projective measure family. -/
theorem boolMeasure_isProjective (fam : ConsistentFamily ι) :
    IsProjectiveMeasureFamily (α := fun _ : ι => Bool)
      (fun V : Finset ι => boolMeasure (fam.μ V)) := by
  intro I J hJI
  apply MeasureTheory.Measure.ext_of_singleton
  intro σ
  rw [map_restrict_boolMeasure_singleton hJI
      (fun τ => (fam.prob I).nonneg τ) σ,
    fam.consistent hJI σ, boolMeasure_singleton]

/-- **A projective limit forces consistency.** If a family of
real probability laws admits a measure on `ι → Bool` whose
finite restrictions are its seat measures, the family is
`FVConsistent`. No nonnegativity beyond `FiniteProb` is used
except to read `ofReal` back to `ℝ`. -/
theorem consistent_of_isProjectiveLimit
    {μ : ∀ V : Finset ι, (↥V → Bool) → ℝ}
    (hprob : ∀ V, FiniteProb (μ V))
    {μlim : Measure (∀ i : ι, Bool)}
    (hlim : IsProjectiveLimit (α := fun _ : ι => Bool) μlim
      (fun V : Finset ι => boolMeasure (μ V))) :
    FVConsistent μ := by
  intro W V h σ
  -- Projectivity of the seat family, from the limit.
  have hproj : (boolMeasure (μ V)).map
        (Finset.restrict₂ (π := fun _ : ι => Bool) h)
      = boolMeasure (μ W) := by
    have h1 : (μlim.map (Finset.restrict (π := fun _ : ι => Bool) V))
        = boolMeasure (μ V) :=
      hlim V
    have h2 : (μlim.map (Finset.restrict (π := fun _ : ι => Bool) W))
        = boolMeasure (μ W) :=
      hlim W
    have hcomp : Finset.restrict₂ (π := fun _ : ι => Bool) h
          ∘ Finset.restrict (π := fun _ : ι => Bool) V
        = Finset.restrict (π := fun _ : ι => Bool) W :=
      Finset.restrict₂_comp_restrict h
    apply MeasureTheory.Measure.ext_of_singleton
    intro σ
    have hpre : MeasurableSet
        (Finset.restrict₂ (π := fun _ : ι => Bool) h ⁻¹' {σ}) :=
      (MeasurableSet.singleton σ).preimage
        (Finset.measurable_restrict₂ (X := fun _ : ι => Bool) h)
    have m1 : (μlim.map (Finset.restrict (π := fun _ : ι => Bool) V)).map
          (Finset.restrict₂ (π := fun _ : ι => Bool) h) {σ}
        = (μlim.map (Finset.restrict (π := fun _ : ι => Bool) V))
            (Finset.restrict₂ (π := fun _ : ι => Bool) h ⁻¹' {σ}) :=
      Measure.map_apply
        (Finset.measurable_restrict₂ (X := fun _ : ι => Bool) h)
        (MeasurableSet.singleton σ)
    have m2 : (μlim.map (Finset.restrict (π := fun _ : ι => Bool) V))
          (Finset.restrict₂ (π := fun _ : ι => Bool) h ⁻¹' {σ})
        = μlim (Finset.restrict (π := fun _ : ι => Bool) V ⁻¹'
            (Finset.restrict₂ (π := fun _ : ι => Bool) h ⁻¹' {σ})) :=
      Measure.map_apply
        (Finset.measurable_restrict (X := fun _ : ι => Bool) V) hpre
    have step1 : (boolMeasure (μ V)).map
          (Finset.restrict₂ (π := fun _ : ι => Bool) h) {σ}
        = μlim ((Finset.restrict₂ (π := fun _ : ι => Bool) h
            ∘ Finset.restrict (π := fun _ : ι => Bool) V) ⁻¹' {σ}) := by
      rw [← h1]
      exact m1.trans m2
    rw [step1, hcomp,
      ← Measure.map_apply
        (Finset.measurable_restrict (X := fun _ : ι => Bool) W)
        (MeasurableSet.singleton σ), h2]
  have hsing := congrFun (congrArg DFunLike.coe hproj) {σ}
  rw [map_restrict_boolMeasure_singleton h
      (fun τ => (hprob V).nonneg τ) σ,
    boolMeasure_singleton] at hsing
  have hnn1 : 0 ≤ fvMarg h (μ V) σ :=
    fvMarg_nonneg h (hprob V) σ
  have hnn2 : 0 ≤ μ W σ := (hprob W).nonneg σ
  exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp hsing

/-! ## The Kolmogorov projective limit -/

/-- **Kolmogorov projective limit for Bool seats (FULL).**
For countable `ι`, every consistent family of finite Bool
configuration laws has a projective-limit probability measure
on the infinite configuration space `∀ i : ι, Bool`, via the
corpus Kolmogorov extension theorem. -/
theorem exists_projectiveLimit_boolMeasure [Countable ι]
    (fam : ConsistentFamily ι) :
    ∃ μlim : Measure (∀ i : ι, Bool),
      IsProjectiveLimit (α := fun _ : ι => Bool) μlim
          (fun V : Finset ι => boolMeasure (fam.μ V))
        ∧ IsProbabilityMeasure μlim := by
  haveI : ∀ V : Finset ι,
      IsProbabilityMeasure (boolMeasure (fam.μ V)) :=
    fun V => boolMeasure_isProbabilityMeasure (fam.prob V)
  haveI : ∀ i : ι, MeasurableSpace ((fun _ : ι => Bool) i) :=
    fun _ => inferInstance
  haveI : ∀ i : ι, TopologicalSpace ((fun _ : ι => Bool) i) :=
    fun _ => inferInstance
  haveI : ∀ i : ι, PolishSpace ((fun _ : ι => Bool) i) :=
    fun _ => inferInstance
  haveI : ∀ i : ι, BorelSpace ((fun _ : ι => Bool) i) :=
    fun _ => inferInstance
  obtain ⟨μlim, hlim⟩ :=
    ThetLogos.exists_isProjectiveLimit
      (α := fun _ : ι => Bool) (boolMeasure_isProjective fam)
  exact ⟨μlim, hlim, hlim.isProbabilityMeasure⟩

/-- Cylinder masses of the limit are the finite seat masses:
the limit measure of the cylinder over a singleton
configuration at volume `V` is `ofReal` of the seat law. -/
theorem projectiveLimit_cylinder_singleton [Countable ι]
    (fam : ConsistentFamily ι)
    {μlim : Measure (∀ i : ι, Bool)}
    (hlim : IsProjectiveLimit (α := fun _ : ι => Bool) μlim
      (fun V : Finset ι => boolMeasure (fam.μ V)))
    (V : Finset ι) (σ : ↥V → Bool) :
    μlim (cylinder V {σ}) = ENNReal.ofReal (fam.μ V σ) := by
  rw [hlim.measure_cylinder V (MeasurableSet.singleton σ),
    boolMeasure_singleton]

/-! ## The DLR limit shadow -/

/-- **DLR limit shadow:** a measure on the infinite
configuration space whose finite-volume marginals are exactly
the family's seat measures. This is the shadow of an
infinite-volume DLR state carried by this pin: existence and
marginals only — no infinite-volume DLR equation is part of
the predicate. -/
def IsDLRLimitShadow (fam : ConsistentFamily ι)
    (μlim : Measure (∀ i : ι, Bool)) : Prop :=
  IsProjectiveLimit (α := fun _ : ι => Bool) μlim
    (fun V : Finset ι => boolMeasure (fam.μ V))

/-- Every consistent family has a DLR limit shadow, and it is
a probability measure. -/
theorem exists_dlrLimitShadow [Countable ι]
    (fam : ConsistentFamily ι) :
    ∃ μlim : Measure (∀ i : ι, Bool),
      IsDLRLimitShadow fam μlim ∧ IsProbabilityMeasure μlim :=
  exists_projectiveLimit_boolMeasure fam

/-- The shadow's finite marginals recover the family's laws
pointwise, as `ofReal` masses on singleton cylinders. -/
theorem dlrLimitShadow_marginal [Countable ι]
    (fam : ConsistentFamily ι)
    {μlim : Measure (∀ i : ι, Bool)}
    (h : IsDLRLimitShadow fam μlim) (V : Finset ι)
    (σ : ↥V → Bool) :
    μlim (cylinder V {σ}) = ENNReal.ofReal (fam.μ V σ) :=
  projectiveLimit_cylinder_singleton fam h V σ

/-- The DLR limit shadow is unique. -/
theorem dlrLimitShadow_unique [Countable ι]
    (fam : ConsistentFamily ι)
    {μlim νlim : Measure (∀ i : ι, Bool)}
    (hμ : IsDLRLimitShadow fam μlim)
    (hν : IsDLRLimitShadow fam νlim) :
    μlim = νlim := by
  haveI : ∀ V : Finset ι,
      IsProbabilityMeasure (boolMeasure (fam.μ V)) :=
    fun V => boolMeasure_isProbabilityMeasure (fam.prob V)
  exact IsProjectiveLimit.unique hμ hν

/-! ## Concrete seat: the all-`false` Dirac family -/

/-- The all-`false` Dirac family: at every volume, Dirac mass
at the constant-`false` configuration. Consistent, by the
Dirac marginal identity of the previous pin. -/
def zeroFamily : ConsistentFamily ι where
  μ := fun _ => fvDirac (fun _ => false)
  prob := fun _ => fvDirac_prob _
  consistent := by
    intro W V h σ
    rw [fvMarg_dirac]
    rfl

/-- The seat measures of `zeroFamily` are Dirac measures. -/
theorem boolMeasure_zeroFamily (V : Finset ι) :
    boolMeasure (zeroFamily.μ V)
      = Measure.dirac (fun _ : ↥V => false) := by
  apply MeasureTheory.Measure.ext_of_singleton
  intro σ
  rw [boolMeasure_singleton]
  by_cases hσ : σ = (fun _ : ↥V => false)
  · rw [hσ]
    show ENNReal.ofReal (zeroFamily.μ V (fun _ : ↥V => false))
        = Measure.dirac (fun _ : ↥V => false)
            {fun _ : ↥V => false}
    rw [Measure.dirac_apply_of_mem (Set.mem_singleton _)]
    show ENNReal.ofReal (fvDirac (fun _ : ↥V => false)
        (fun _ : ↥V => false)) = 1
    rw [fvDirac, if_pos rfl]
    exact ENNReal.ofReal_one
  · show ENNReal.ofReal (zeroFamily.μ V σ)
        = Measure.dirac (fun _ : ↥V => false) {σ}
    rw [Measure.dirac_apply, Set.indicator_of_notMem
      (by
        simp only [Set.mem_singleton_iff]
        exact fun hh => hσ hh.symm :
        (fun _ : ↥V => false) ∉ ({σ} : Set _))]
    show ENNReal.ofReal (fvDirac (fun _ : ↥V => false) σ) = 0
    rw [fvDirac, if_neg (fun hh : σ = (fun _ : ↥V => false) => hσ hh)]
    exact ENNReal.ofReal_zero

/-- The limit of `zeroFamily` is identified exactly: Dirac
mass at the all-`false` infinite configuration. -/
theorem isProjectiveLimit_dirac_zeroFamily :
    IsDLRLimitShadow zeroFamily
      (Measure.dirac (fun _ : ι => false)) := by
  intro V
  show (Measure.dirac (fun _ : ι => false)).map
        (Finset.restrict (π := fun _ : ι => Bool) V)
      = boolMeasure (zeroFamily.μ V)
  rw [boolMeasure_zeroFamily V]
  have hfr : Finset.restrict (π := fun _ : ι => Bool) V
        (fun _ : ι => false)
      = (fun _ : ↥V => false) := rfl
  rw [← hfr]
  ext s hs
  rw [Measure.map_apply
      (Finset.measurable_restrict (X := fun _ : ι => Bool) V) hs]
  by_cases hx : Finset.restrict (π := fun _ : ι => Bool) V
      (fun _ : ι => false) ∈ s
  · rw [Measure.dirac_apply_of_mem hx,
      Measure.dirac_apply_of_mem
        (show (fun _ : ι => false)
          ∈ Finset.restrict (π := fun _ : ι => Bool) V ⁻¹' s
          from hx)]
  · rw [Measure.dirac_apply' _
        (hs.preimage
          (Finset.measurable_restrict (X := fun _ : ι => Bool) V)),
      Measure.dirac_apply' _ hs,
      Set.indicator_of_notMem hx,
      Set.indicator_of_notMem
        (show (fun _ : ι => false)
          ∉ Finset.restrict (π := fun _ : ι => Bool) V ⁻¹' s
          from hx)]

/-! ## Kills: inconsistent families have no limit -/

/-- **Kill, general form:** a family of real probability laws
that is not `FVConsistent` admits no projective limit of its
seat measures — in particular no DLR limit shadow. -/
theorem no_projectiveLimit_of_not_consistent
    {μ : ∀ V : Finset ι, (↥V → Bool) → ℝ}
    (hprob : ∀ V, FiniteProb (μ V))
    (hnc : ¬ FVConsistent μ) :
    ¬ ∃ μlim : Measure (∀ i : ι, Bool),
        IsProjectiveLimit (α := fun _ : ι => Bool) μlim
          (fun V : Finset ι => boolMeasure (μ V)) :=
  fun ⟨μlim, hlim⟩ =>
    hnc (consistent_of_isProjectiveLimit hprob hlim)

/-- **Kill: `fvBad` has no projective limit.** The bad
two-site family of the previous pin is a probability law at
every volume, yet no measure on `Fin 2 → Bool` has its seat
measures as marginals. -/
theorem fvBad_no_projectiveLimit :
    ¬ ∃ μlim : Measure (∀ i : Fin 2, Bool),
        IsProjectiveLimit (α := fun _ : Fin 2 => Bool) μlim
          (fun V : Finset (Fin 2) => boolMeasure (fvBad V)) :=
  no_projectiveLimit_of_not_consistent fvBad_prob
    fvBad_not_consistent

/-- **Kill: `fvBad` has no DLR limit shadow.** Tightness at
every volume (proved in the previous pin) does not repair
this: the missing ingredient is exactly consistency. -/
theorem fvBad_no_dlrLimitShadow :
    ¬ ∃ μlim : Measure (∀ i : Fin 2, Bool),
        IsProjectiveLimit (α := fun _ : Fin 2 => Bool) μlim
          (fun V : Finset (Fin 2) => boolMeasure (fvBad V))
        ∧ (∀ V : Finset (Fin 2), FVTightShadow (fvBad V)) :=
  fun ⟨μlim, hlim, _⟩ =>
    fvBad_not_consistent
      (consistent_of_isProjectiveLimit fvBad_prob hlim)

end Seats

end ThetLogos
