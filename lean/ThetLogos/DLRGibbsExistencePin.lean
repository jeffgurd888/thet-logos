/-
Copyright (c) 2026 Jeffrey Michael Gurd (Zero) / Nexus Research.
Released under Apache 2.0 license as described in the file LICENSE.

# T-RESTR-3: existence of a DLR law at arbitrary coupling
(cluster point of the approximating families + assembly)

**Target.** For the bench's finite-range specification
`D : FiniteRangeSpec ι` on an **arbitrary** site type `ι`
(no finiteness, no countability), with symmetric coupling
`J` (the bench's standing DLR hypothesis), and every fixed
exterior `η₀`, there exists a projective family of
finite-volume laws satisfying the volume-kernel DLR
equation at every volume, and a probability measure on the
full configuration space `ι → Bool` whose cylinders realise
that equation.

**Route (the compactness route of the exploration memo).**
The approximating families `approxFamily D Λ η₀`
(`DLRApproxFamilyPin`) are points of the product of the
finite probability simplices, which is compact by Tychonoff.
The net `Λ ↦ approxFamily D Λ η₀` over the directed set of
finite volumes has a cluster point; consistency and the DLR
identity are closed conditions in the product topology
(finite-coordinate equations), and every approximating
family is consistent while every `Λ ⊇ W` satisfies the DLR
identity at windows inside `W` — so the cluster point is a
consistent family satisfying DLR at every volume. Assembly
to a measure on `ι → Bool` is the Kolmogorov projective
limit; the σ-subadditivity of the projective content for
Bool factors is proved here directly (decreasing cylinders
are closed sets in a compact product of finite discrete
spaces), with **no countability hypothesis on `ι`** — the
in-tree MQ3-1 route spends countability on inner regularity
for general Polish factors, which finite factors do not
need.

**The obstruction does not extend.** `bcFamily_Jc_not_consistent`
(`GibbsProjectiveFamilySeatPin`) fences the marginal family of
the frozen-boundary volume laws `bcGibbs J h η` at one frozen
boundary condition on a finite ambient. The present route
never uses that family: the approximating families are
marginals of single global glued laws (automatically
consistent), and the DLR identity is carried through the
limit as a closed finite-window condition, not as a marginal
identity of frozen laws. K-RESTR-OBSTRUCTION-EXTENDS does not
fire.

**η-dependence and uniqueness.** The construction is
parametrised by the frozen exterior `η₀`, and the limit
family may depend on it (and on the nonconstructive cluster
point). Uniqueness of DLR laws is **not** claimed (it is
false in general — phase transitions).

**Grade.** This is an existence theorem for the DLR law of
the bench's specification. It is NOT a correspondence
theorem, NOT a continuum limit, and moves no dial: the
campaign is dial-ineligible on its face. **NO CLAIM;
Barrier 02 stays FRONTIER.**
-/

import ThetLogos.DLRApproxFamilyPin
import ThetLogos.ProjectiveLimitGibbsSeatPin

namespace ThetLogos

open Filter Topology MeasureTheory
open scoped ENNReal

/-! ## The DLR predicate at family level -/

section DLRFamily

variable {ι : Type*} [DecidableEq ι] (D : FiniteRangeSpec ι)

/-- **Volume-kernel DLR equation at family level.** A mass
family satisfies the DLR equation for `D` when at every
volume `V`, every window `W` containing the shell of `V`,
every glued configuration on `W`, and every exterior `η`,
the mass at the glued configuration is the `V`-kernel at
the interior times the total glued-fiber mass. This is the
infinite-volume form of T-RESTR-2's `SatisfiesDLR`. -/
def IsDLRLawFamily (fam : ∀ V : Finset ι, (↥V → Bool) → ℝ) :
    Prop :=
  ∀ (V : Finset ι) (σ : ↥V → Bool) (W : Finset ι)
    (hVW : V ⊆ W) (hsh : shell D V ⊆ W) (τ : ↥W → Bool)
    (η : ι → Bool),
    fam W (glueCfg hVW σ τ)
      = volKernel D V (infGlue W η τ) σ
        * ∑ σ', fam W (glueCfg hVW σ' τ)

end DLRFamily

/-! ## Compactness and closedness in the product of simplices -/

section ClusterPoint

variable {ι : Type*} [DecidableEq ι]

/-- The finite probability simplex is compact. -/
theorem isCompact_simplex {κ : Type*} [Fintype κ] :
    IsCompact {m : κ → ℝ | (∀ σ, 0 ≤ m σ) ∧ ∑ σ, m σ = 1} := by
  have hsub : {m : κ → ℝ | (∀ σ, 0 ≤ m σ) ∧ ∑ σ, m σ = 1}
      ⊆ Set.univ.pi (fun _ : κ => Set.Icc (0 : ℝ) 1) := by
    intro m hm σ _
    exact ⟨hm.1 σ, by
      calc m σ ≤ ∑ τ, m τ :=
            Finset.single_le_sum (fun τ _ => hm.1 τ)
              (Finset.mem_univ σ)
        _ = 1 := hm.2⟩
  have hclosed : IsClosed
      {m : κ → ℝ | (∀ σ, 0 ≤ m σ) ∧ ∑ σ, m σ = 1} := by
    have h1 : IsClosed {m : κ → ℝ | ∀ σ, 0 ≤ m σ} := by
      have hset : {m : κ → ℝ | ∀ σ, 0 ≤ m σ}
          = ⋂ σ, {m : κ → ℝ | 0 ≤ m σ} := by
        ext m
        simp [Set.mem_iInter]
      rw [hset]
      exact isClosed_iInter (fun σ =>
        isClosed_le continuous_const (continuous_apply σ))
    have h2 : IsClosed {m : κ → ℝ | ∑ σ, m σ = 1} :=
      isClosed_eq (continuous_finset_sum Finset.univ
        (fun σ _ => continuous_apply σ)) continuous_const
    rw [Set.setOf_and]
    exact h1.inter h2
  exact (isCompact_univ_pi
    (fun _ : κ => isCompact_Icc)).of_isClosed_subset hclosed hsub

/-- The product of the finite probability simplices, one per
finite volume, is compact. -/
theorem isCompact_simplexProduct :
    IsCompact (Set.univ.pi (fun V : Finset ι =>
      {m : (↥V → Bool) → ℝ | (∀ σ, 0 ≤ m σ) ∧ ∑ σ, m σ = 1})) :=
  isCompact_univ_pi (fun _ => isCompact_simplex)

/-- The DLR equation at one fixed tuple is a closed
condition on mass families: both sides are continuous in
the family (finite-coordinate evaluations and finite sums
of them). -/
theorem isClosed_dlrEq (D : FiniteRangeSpec ι) (V : Finset ι)
    (σ : ↥V → Bool) (W : Finset ι) (hVW : V ⊆ W)
    (hsh : shell D V ⊆ W) (τ : ↥W → Bool) (η : ι → Bool) :
    IsClosed {fam : ∀ V : Finset ι, (↥V → Bool) → ℝ |
      fam W (glueCfg hVW σ τ)
        = volKernel D V (infGlue W η τ) σ
          * ∑ σ', fam W (glueCfg hVW σ' τ)} := by
  apply isClosed_eq
  · exact (continuous_apply _).comp (continuous_apply W)
  · exact continuous_const.mul
      (continuous_finset_sum Finset.univ (fun σ' _ =>
        (continuous_apply _).comp (continuous_apply W)))

/-- Consistency at one fixed pair of volumes is a closed
condition on mass families. -/
theorem isClosed_consistentAt {W V : Finset ι} (h : W ⊆ V)
    (σ : ↥W → Bool) :
    IsClosed {fam : ∀ V : Finset ι, (↥V → Bool) → ℝ |
      fvMarg h (fam V) σ = fam W σ} := by
  have hcont : Continuous
      (fun fam : ∀ V : Finset ι, (↥V → Bool) → ℝ =>
        fvMarg h (fam V) σ) := by
    have heq : (fun fam : ∀ V : Finset ι, (↥V → Bool) → ℝ =>
          fvMarg h (fam V) σ)
        = fun fam => ∑ τ ∈ Finset.univ.filter
            (fun τ => fvRestrict h τ = σ), fam V τ := by
      funext fam
      exact (Finset.sum_filter _ _).symm
    rw [heq]
    exact continuous_finset_sum _ (fun τ _ =>
      (continuous_apply τ).comp (continuous_apply V))
  exact isClosed_eq hcont
    ((continuous_apply σ).comp (continuous_apply W))

/-- A cluster point of a net in a closed set containing a
tail of the net lies in the set. -/
theorem mem_of_clusterPt {α : Type*} [TopologicalSpace α]
    {x : α} {F : Filter α} {s : Set α} (hcl : ClusterPt x F)
    (hs : s ∈ F) (hsc : IsClosed s) : x ∈ s := by
  have h : x ∈ closure s := by
    rw [mem_closure_iff_clusterPt]
    exact hcl.mono (le_principal_iff.mpr hs)
  rwa [hsc.closure_eq] at h

end ClusterPoint

/-! ## The cluster-point limit family -/

section LimitFamily

variable {ι : Type*} [DecidableEq ι] (D : FiniteRangeSpec ι)

/-- The approximating net as a point of the product space of
mass families. -/
noncomputable def approxNet (η₀ : ι → Bool) (Λ : Finset ι) :
    ∀ V : Finset ι, (↥V → Bool) → ℝ :=
  fun V => (approxFamily D Λ η₀).μ V

/-- **Existence of a DLR law family at arbitrary coupling.**
For every symmetric finite-range specification and every
frozen exterior `η₀`, there is a consistent family of
finite-volume laws satisfying the volume-kernel DLR
equation at every volume. The family is a cluster point of
the approximating families in the product of simplices;
it may depend on `η₀`, and uniqueness is not claimed. -/
theorem exists_dlrLawFamily (hsymm : ∀ a j, D.J a j = D.J j a)
    (η₀ : ι → Bool) :
    ∃ fam : ConsistentFamily ι, IsDLRLawFamily D fam.μ := by
  classical
  set S : Set (∀ V : Finset ι, (↥V → Bool) → ℝ) :=
    Set.univ.pi (fun V : Finset ι =>
      {m : (↥V → Bool) → ℝ | (∀ σ, 0 ≤ m σ) ∧ ∑ σ, m σ = 1})
    with hS
  have hScomp : IsCompact S := isCompact_simplexProduct
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp hScomp
  have hAmem : ∀ Λ : Finset ι, approxNet D η₀ Λ ∈ S := by
    intro Λ V _
    exact ⟨(approxFamily D Λ η₀).prob V |>.nonneg,
      (approxFamily D Λ η₀).prob V |>.sum_one⟩
  set A' : Finset ι → S :=
    fun Λ => ⟨approxNet D η₀ Λ, hAmem Λ⟩ with hA'
  haveI : NeBot (atTop : Filter (Finset ι)) := inferInstance
  haveI : NeBot (Filter.map A' atTop) := inferInstance
  obtain ⟨x, hx⟩ := exists_clusterPt_of_compactSpace
    (Filter.map A' atTop)
  -- the limit family
  have hprob : ∀ V, FiniteProb (x.1 V) := by
    intro V
    have hxV := x.2 V (Set.mem_univ V)
    exact ⟨hxV.1, hxV.2⟩
  have hcons : FVConsistent x.1 := by
    intro W V h σ
    have hmem : Subtype.val ⁻¹'
          {fam : ∀ V : Finset ι, (↥V → Bool) → ℝ |
            fvMarg h (fam V) σ = fam W σ}
        ∈ Filter.map A' atTop := by
      rw [Filter.mem_map]
      have hpre : (Subtype.val ∘ A') ⁻¹'
            {fam : ∀ V : Finset ι, (↥V → Bool) → ℝ |
              fvMarg h (fam V) σ = fam W σ}
          = Set.univ := by
        apply Set.eq_univ_of_forall
        intro Λ
        exact (approxFamily D Λ η₀).consistent h σ
      rw [Set.preimage_comp] at hpre
      rw [hpre]
      exact Filter.univ_mem
    have hxmem := mem_of_clusterPt hx hmem
      ((isClosed_consistentAt h σ).preimage
        continuous_subtype_val)
    exact hxmem
  have hdlr : IsDLRLawFamily D x.1 := by
    intro V σ W hVW hsh τ η
    have hmem : Subtype.val ⁻¹'
          {fam : ∀ V : Finset ι, (↥V → Bool) → ℝ |
            fam W (glueCfg hVW σ τ)
              = volKernel D V (infGlue W η τ) σ
                * ∑ σ', fam W (glueCfg hVW σ' τ)}
        ∈ Filter.map A' atTop := by
      rw [Filter.mem_map]
      have hpre : Set.Ici W ⊆ (Subtype.val ∘ A') ⁻¹'
            {fam : ∀ V : Finset ι, (↥V → Bool) → ℝ |
              fam W (glueCfg hVW σ τ)
                = volKernel D V (infGlue W η τ) σ
                  * ∑ σ', fam W (glueCfg hVW σ' τ)} := by
        intro Λ hΛ
        exact approxFamily_dlr D η₀ hsymm hVW hΛ hsh σ τ η
      have htail : (Subtype.val ∘ A') ⁻¹'
            {fam : ∀ V : Finset ι, (↥V → Bool) → ℝ |
              fam W (glueCfg hVW σ τ)
                = volKernel D V (infGlue W η τ) σ
                  * ∑ σ', fam W (glueCfg hVW σ' τ)}
          ∈ (atTop : Filter (Finset ι)) :=
        Filter.mem_atTop_sets.mpr ⟨W, hpre⟩
      rw [Set.preimage_comp] at htail
      exact htail
    have hxmem := mem_of_clusterPt hx hmem
      ((isClosed_dlrEq D V σ W hVW hsh τ η).preimage
        continuous_subtype_val)
    exact hxmem
  exact ⟨⟨x.1, hprob, hcons⟩, hdlr⟩

end LimitFamily

/-! ## Assembly: the projective limit for Bool factors,
with no countability hypothesis -/

section Assembly

variable {ι : Type*} [DecidableEq ι]

/-- Restriction to a finite volume is continuous on the
Bool product. -/
theorem continuous_finset_restrict_bool (J : Finset ι) :
    Continuous (Finset.restrict J :
      (∀ i : ι, Bool) → (↥J → Bool)) := by
  rw [continuous_pi_iff]
  intro j
  exact continuous_apply j.1

/-- Every cylinder over Bool factors is closed: its base is
a subset of a finite discrete space, and restriction is
continuous. -/
theorem isClosed_cylinder_bool (J : Finset ι)
    (S : Set (↥J → Bool)) :
    IsClosed (cylinder (α := fun _ : ι => Bool) J S) :=
  (Set.toFinite S).isClosed.preimage
    (continuous_finset_restrict_bool J)

/-- **Finite-intersection step, Bool form.** A decreasing
sequence of measurable cylinders whose contents stay above
`δ > 0` has nonempty intersection. The cylinders are
nonempty closed sets in a compact space; no countability
and no inner regularity are used. -/
theorem nonempty_iInter_of_content_ge_bool
    (fam : ConsistentFamily ι)
    {s : ℕ → Set (∀ i : ι, Bool)}
    (hs : ∀ n, s n ∈ measurableCylinders (fun _ : ι => Bool))
    (hanti : Antitone s) (δ : ℝ≥0∞) (hδpos : 0 < δ)
    (hδ : ∀ n, δ ≤ projectiveFamilyContent
      (boolMeasure_isProjective fam) (s n)) :
    (⋂ n, s n).Nonempty := by
  have hclosed : ∀ n, IsClosed (s n) := by
    intro n
    obtain ⟨I, S, -, hScyl⟩ :=
      (mem_measurableCylinders _).mp (hs n)
    rw [hScyl]
    exact isClosed_cylinder_bool I S
  have hne : ∀ n, (s n).Nonempty := by
    intro n
    obtain ⟨I, S, hS, hScyl⟩ :=
      (mem_measurableCylinders _).mp (hs n)
    have hcont : projectiveFamilyContent
          (boolMeasure_isProjective fam) (s n)
        = boolMeasure (fam.μ I) S :=
      projectiveFamilyContent_congr _ _ hScyl hS
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    have hSempty : S = ∅ := by
      by_contra hSne
      obtain ⟨y, hy⟩ :=
        Set.nonempty_iff_ne_empty.mpr hSne
      have hx : (fun i : ι => if h : i ∈ I then y ⟨i, h⟩
          else false) ∈ s n := by
        rw [hScyl]
        show Finset.restrict I
            (fun i : ι => if h : i ∈ I then y ⟨i, h⟩
              else false) ∈ S
        have hrest : Finset.restrict I
              (fun i : ι => if h : i ∈ I then y ⟨i, h⟩
                else false) = y := by
          funext j
          show (if h : j.1 ∈ I then y ⟨j.1, h⟩
            else false) = y j
          rw [dif_pos j.2]
        rw [hrest]
        exact hy
      rw [hcon] at hx
      exact Set.notMem_empty _ hx
    have hzero : projectiveFamilyContent
          (boolMeasure_isProjective fam) (s n) = 0 := by
      rw [hcont, hSempty]
      exact measure_empty
    have hle := hδ n
    rw [hzero] at hle
    exact lt_irrefl 0 (hδpos.trans_le hle)
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    s (fun i => hanti (Nat.le_succ i)) hne (hclosed 0).isCompact
    hclosed

/-- **Tendsto form, Bool form.** A decreasing sequence of
measurable cylinders with empty intersection has content
tending to `0` — for arbitrary `ι`. -/
theorem projectiveFamilyContent_tendsto_zero_bool
    (fam : ConsistentFamily ι)
    {s : ℕ → Set (∀ i : ι, Bool)}
    (hs : ∀ n, s n ∈ measurableCylinders (fun _ : ι => Bool))
    (hanti : Antitone s) (hinter : ⋂ n, s n = ∅) :
    Tendsto (fun n => projectiveFamilyContent
        (boolMeasure_isProjective fam) (s n)) atTop (𝓝 0) := by
  have hanti_m : Antitone (fun n => projectiveFamilyContent
      (boolMeasure_isProjective fam) (s n)) :=
    fun a b hab => projectiveFamilyContent_mono
      (boolMeasure_isProjective fam) (hs b) (hs a) (hanti hab)
  have htend : Tendsto (fun n => projectiveFamilyContent
        (boolMeasure_isProjective fam) (s n)) atTop
      (𝓝 (⨅ n, projectiveFamilyContent
        (boolMeasure_isProjective fam) (s n))) :=
    tendsto_atTop_iInf hanti_m
  have hInf : ⨅ n, projectiveFamilyContent
        (boolMeasure_isProjective fam) (s n) = 0 := by
    by_contra hne
    have hpos : (0 : ℝ≥0∞) < ⨅ n, projectiveFamilyContent
        (boolMeasure_isProjective fam) (s n) :=
      bot_lt_iff_ne_bot.mpr hne
    obtain ⟨x, hx⟩ := nonempty_iInter_of_content_ge_bool fam
      hs hanti _ hpos (fun n => iInf_le _ n)
    exact Set.notMem_empty x (hinter ▸ hx)
  rwa [hInf] at htend

/-- **σ-subadditivity of the projective content, Bool
form** — for arbitrary `ι`. -/
theorem isSigmaSubadditive_projectiveFamilyContent_bool
    (fam : ConsistentFamily ι) :
    (projectiveFamilyContent
      (boolMeasure_isProjective fam)).IsSigmaSubadditive := by
  haveI : ∀ J, IsProbabilityMeasure (boolMeasure (fam.μ J)) :=
    fun J => boolMeasure_isProbabilityMeasure (fam.prob J)
  refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum
    isSetRing_measurableCylinders (fun f hf hfU hdisj => ?_)
  refine addContent_iUnion_eq_sum_of_tendsto_zero
    isSetRing_measurableCylinders _
    (fun _ _ => projectiveFamilyContent_ne_top
      (boolMeasure_isProjective fam)) ?_ hf hfU hdisj
  exact fun s hs hanti hinter =>
    projectiveFamilyContent_tendsto_zero_bool fam hs hanti hinter

/-- **Kolmogorov projective limit for Bool seats, arbitrary
`ι`.** Every consistent family of finite Bool configuration
laws has a projective-limit probability measure on
`∀ i : ι, Bool`. This is MQ3-1's theorem with the
countability hypothesis removed: for finite factors the
σ-subadditivity input is the Bool form above. -/
theorem exists_isProjectiveLimit_bool (fam : ConsistentFamily ι) :
    ∃ μ : Measure (∀ i : ι, Bool),
      IsProjectiveLimit μ
          (fun V : Finset ι => boolMeasure (fam.μ V))
        ∧ IsProbabilityMeasure μ := by
  classical
  haveI : ∀ J, IsProbabilityMeasure (boolMeasure (fam.μ J)) :=
    fun J => boolMeasure_isProbabilityMeasure (fam.prob J)
  set μlim := (projectiveFamilyContent
      (boolMeasure_isProjective fam)).measure
    isSetSemiring_measurableCylinders
    generateFrom_measurableCylinders.symm.le
    (isSigmaSubadditive_projectiveFamilyContent_bool fam)
    with hμlim
  have hlim : IsProjectiveLimit μlim
      (fun V : Finset ι => boolMeasure (fam.μ V)) := by
    intro I
    ext S hS
    rw [Measure.map_apply _ hS]
    · show μlim (cylinder I S) = boolMeasure (fam.μ I) S
      rw [hμlim, AddContent.measure_eq _
        isSetSemiring_measurableCylinders
        generateFrom_measurableCylinders.symm
        (isSigmaSubadditive_projectiveFamilyContent_bool fam)
        ((mem_measurableCylinders (cylinder I S)).mpr
          ⟨I, S, hS, rfl⟩)]
      exact projectiveFamilyContent_cylinder _ hS
    · exact .of_eval (fun _ => measurable_pi_apply _)
  exact ⟨μlim, hlim, hlim.isProbabilityMeasure⟩

/-- Cylinder masses of the Bool projective limit are the
finite seat masses — no countability needed. -/
theorem projectiveLimit_cylinder_singleton_bool
    (fam : ConsistentFamily ι)
    {μlim : Measure (∀ i : ι, Bool)}
    (hlim : IsProjectiveLimit μlim
      (fun V : Finset ι => boolMeasure (fam.μ V)))
    (V : Finset ι) (σ : ↥V → Bool) :
    μlim (cylinder V {σ}) = ENNReal.ofReal (fam.μ V σ) := by
  rw [hlim.measure_cylinder V (MeasurableSet.singleton σ),
    boolMeasure_singleton]

end Assembly

/-! ## The headline theorem -/

section Headline

variable {ι : Type*} [DecidableEq ι] (D : FiniteRangeSpec ι)

/-- **T-RESTR-3 — existence of a DLR law at arbitrary
coupling.** For every symmetric finite-range specification
`D` on an arbitrary site type `ι` and every frozen exterior
`η₀`, there exist a consistent family of finite-volume laws
satisfying the volume-kernel DLR equation at every volume,
and a probability measure on the full configuration space
`ι → Bool` which is the family's projective limit and whose
cylinder masses satisfy the same DLR equation in `ℝ≥0∞`
form. The family and the measure may depend on `η₀`;
uniqueness is not claimed. -/
theorem exists_dlrLaw (hsymm : ∀ a j, D.J a j = D.J j a)
    (η₀ : ι → Bool) :
    ∃ (fam : ConsistentFamily ι) (μlim : Measure (∀ i : ι, Bool)),
      IsDLRLawFamily D fam.μ ∧ IsProbabilityMeasure μlim
      ∧ IsProjectiveLimit μlim
          (fun V : Finset ι => boolMeasure (fam.μ V))
      ∧ ∀ (V : Finset ι) (σ : ↥V → Bool) (W : Finset ι)
          (hVW : V ⊆ W) (hsh : shell D V ⊆ W) (τ : ↥W → Bool)
          (η : ι → Bool),
          μlim (cylinder W {glueCfg hVW σ τ})
            = ENNReal.ofReal (volKernel D V (infGlue W η τ) σ)
              * ∑ σ', μlim (cylinder W {glueCfg hVW σ' τ}) := by
  obtain ⟨fam, hdlr⟩ := exists_dlrLawFamily D hsymm η₀
  obtain ⟨μlim, hlim, hprob⟩ := exists_isProjectiveLimit_bool fam
  refine ⟨fam, μlim, hdlr, hprob, hlim,
    fun V σ W hVW hsh τ η => ?_⟩
  have h1 : ∀ c : ↥W → Bool,
      μlim (cylinder W {c}) = ENNReal.ofReal (fam.μ W c) :=
    fun c => projectiveLimit_cylinder_singleton_bool fam hlim W c
  rw [h1, hdlr V σ W hVW hsh τ η,
    ENNReal.ofReal_mul (volKernel_pos D V _ σ).le,
    ENNReal.ofReal_sum_of_nonneg
      (fun σ' _ => (fam.prob W).nonneg _)]
  congr 1
  apply Finset.sum_congr rfl
  intro σ' _
  exact (h1 _).symm

end Headline

end ThetLogos
