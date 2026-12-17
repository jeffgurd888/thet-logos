import ThetLogos.DLRComparisonSeatPin

/-!
# ThetLogos.InfiniteVolumeDLRSeatPin

**Finite-volume DLR consistency / projective pieces, and a
tightness shadow — finite and projective only. No infinite-volume
limit is constructed, claimed, or named as existing.**

The name records the *direction* of the DG lane (infinite-volume
DLR), not a result. Everything proved in this file lives at
finite volume:

**Setup.** An arbitrary site type `ι` (possibly infinite — no
`Fintype ι` is assumed in the projective sections), volumes are
finite subsets `V : Finset ι`, and a configuration on `V` is
`↥V → Bool`. For `W ⊆ V`, the marginal `fvMarg` of a
configuration law on `V` is the pushforward under restriction
of configurations to `W`, as an explicit finite sum.

**What is proved.**

* *Marginals are laws:* `fvMarg` of a probability law
  (`FiniteProb`: nonnegative, total mass `1`) is a probability
  law; every single configuration has mass `≤ 1`.
* *Projective tower:* marginalising in two steps
  `U → V → W` equals marginalising directly `U → W`
  (`fvMarg_fvMarg`). A family satisfying the consistency
  identity `fvMarg (μ V) = μ W` for all `W ⊆ V`
  (`FVConsistent`) therefore has a well-defined mass on every
  volume, and the marginals of two volumes `V, W` down to their
  overlap `V ∩ W` **agree** (`fvConsistent_overlap`) — the
  finite projective content, proved, with no limit taken.
* *Dirac masses marginalise to Dirac masses*
  (`fvMarg_dirac`), by restriction of the supporting
  configuration.
* *Tightness shadow:* at any single finite volume, tightness is
  automatic — the whole (finite) configuration space carries
  mass `1 ≥ 1 - ε` (`FVTightShadow`). This is recorded as a
  **shadow only**: it is a statement about one finite volume at
  a time and contains no compactness, no Prokhorov argument,
  and no infinite-volume content.
* *Finite-volume DLR consistency:* assembled from
  `DLRComparisonSeatPin` — for symmetric zero-diagonal `J`, the
  exact finite Gibbs law `dlrGibbs J h` is a DLR law for its
  own single-site specification, its conditional marginal at a
  site given the rest is exactly `dlrCondProb`, its
  magnetization obeys the DLR equation
  `m i = E[tanh (fieldᵢ ·)]`, and resampling a DLR law at any
  site (hence twice at any site) returns it unchanged. This is
  the consistency the finite specification actually carries:
  invariance under the specification, at fixed finite volume.
* *Kills (proved):* tightness plus per-volume probability does
  **not** imply projective consistency, and consistency is
  load-bearing for any limit question. The explicit two-site
  family `fvBad` on `Fin 2` — Dirac at all-`false` on the
  singleton volume `{0}`, Dirac at all-`true` on every other
  volume — is a probability law at every volume and is tight
  at every volume, but is **not** `FVConsistent`: the marginal
  of its full-volume law down to `{0}` is Dirac at `true`,
  while its own `{0}` law is Dirac at `false`
  (`fvBad_not_consistent`, `fvBad_tight_not_consistent`). So
  no projective limit can be read off such data, and nothing
  in the tightness shadow repairs the mismatch.

**Frontier / not claimed:** any measure, law, or DLR state on
the infinite configuration space `ι → Bool`; Kolmogorov /
projective-limit existence; infinite-volume Gibbs measures or
DLR equations in infinite volume; Prokhorov tightness on the
product space; thermodynamic or continuum limits; uniformity
of any constant in the volume beyond what is stated; phase
transitions; continuum mass gap; Yang–Mills; Clay. Finite
volumes, finite sums, one overlap identity, one tightness
shadow, and the finite DLR assembly — that is the whole face.

**Grade: NO CLAIM · dials 1/4, move 0.**
-/

namespace ThetLogos

/-! ## Restriction and marginals over finite volumes -/

section Projective

variable {ι : Type*} [DecidableEq ι]

/-- Restriction of a configuration on `V` to a subvolume `W`. -/
def fvRestrict {W V : Finset ι} (h : W ⊆ V) (τ : ↥V → Bool) :
    ↥W → Bool :=
  fun j => τ ⟨j.1, h j.2⟩

theorem fvRestrict_trans {W V U : Finset ι} (hWV : W ⊆ V)
    (hVU : V ⊆ U) (τ : ↥U → Bool) :
    fvRestrict hWV (fvRestrict hVU τ)
      = fvRestrict (Finset.Subset.trans hWV hVU) τ := rfl

/-- Marginal of a configuration law `μ` on `V` down to `W`:
sum of `μ τ` over all configurations `τ` on `V` restricting
to the given configuration on `W`. A finite sum. -/
def fvMarg {W V : Finset ι} (h : W ⊆ V) (μ : (↥V → Bool) → ℝ)
    (σ : ↥W → Bool) : ℝ :=
  ∑ τ, if fvRestrict h τ = σ then μ τ else 0

/-- A probability law on the configurations of one finite
volume: nonnegative, total mass `1`. -/
structure FiniteProb {V : Finset ι} (μ : (↥V → Bool) → ℝ) :
    Prop where
  nonneg : ∀ σ, 0 ≤ μ σ
  sum_one : ∑ σ, μ σ = 1

theorem fvMarg_nonneg {W V : Finset ι} (h : W ⊆ V)
    {μ : (↥V → Bool) → ℝ} (hμ : FiniteProb μ) (σ : ↥W → Bool) :
    0 ≤ fvMarg h μ σ := by
  unfold fvMarg
  apply Finset.sum_nonneg
  intro τ _
  split_ifs with hc
  · exact hμ.nonneg τ
  · exact le_rfl

theorem fvMarg_sum_one {W V : Finset ι} (h : W ⊆ V)
    {μ : (↥V → Bool) → ℝ} (hμ : FiniteProb μ) :
    ∑ σ, fvMarg h μ σ = 1 := by
  have hinner : ∀ τ : ↥V → Bool,
      (∑ σ : ↥W → Bool, if fvRestrict h τ = σ then μ τ else 0)
        = μ τ := by
    intro τ
    rw [Finset.sum_ite_eq Finset.univ (fvRestrict h τ)
      (fun _ => μ τ)]
    simp
  calc ∑ σ, fvMarg h μ σ
      = ∑ τ, ∑ σ, if fvRestrict h τ = σ then μ τ else 0 :=
        Finset.sum_comm
    _ = ∑ τ, μ τ := Finset.sum_congr rfl (fun τ _ => hinner τ)
    _ = 1 := hμ.sum_one

/-- The marginal of a probability law is a probability law. -/
theorem fvMarg_prob {W V : Finset ι} (h : W ⊆ V)
    {μ : (↥V → Bool) → ℝ} (hμ : FiniteProb μ) :
    FiniteProb (fvMarg h μ) where
  nonneg := fvMarg_nonneg h hμ
  sum_one := fvMarg_sum_one h hμ

/-- Every single configuration of a probability law has mass
at most `1`. -/
theorem fvProb_apply_le_one {V : Finset ι}
    {μ : (↥V → Bool) → ℝ} (hμ : FiniteProb μ) (σ : ↥V → Bool) :
    μ σ ≤ 1 := by
  calc μ σ ≤ ∑ τ, μ τ :=
        Finset.single_le_sum (fun τ _ => hμ.nonneg τ)
          (Finset.mem_univ σ)
    _ = 1 := hμ.sum_one

/-- **Projective tower:** marginalising `U → V → W` equals
marginalising `U → W` directly. Pure finite-sum bookkeeping;
no limit is involved or produced. -/
theorem fvMarg_fvMarg {W V U : Finset ι} (hWV : W ⊆ V)
    (hVU : V ⊆ U) (μ : (↥U → Bool) → ℝ) (σ : ↥W → Bool) :
    fvMarg hWV (fvMarg hVU μ) σ
      = fvMarg (Finset.Subset.trans hWV hVU) μ σ := by
  have hstep : ∀ τ : ↥V → Bool,
      (if fvRestrict hWV τ = σ then fvMarg hVU μ τ else 0)
        = ∑ a : ↥U → Bool,
            if fvRestrict hWV τ = σ then
              (if fvRestrict hVU a = τ then μ a else 0)
            else 0 := by
    intro τ
    by_cases hc : fvRestrict hWV τ = σ
    · rw [if_pos hc]
      apply Finset.sum_congr rfl
      intro a _
      rw [if_pos hc]
    · rw [if_neg hc]
      symm
      apply Finset.sum_eq_zero
      intro a _
      rw [if_neg hc]
  have hinner : ∀ a : ↥U → Bool,
      (∑ τ : ↥V → Bool,
          if fvRestrict hWV τ = σ then
            (if fvRestrict hVU a = τ then μ a else 0)
          else 0)
        = if fvRestrict (Finset.Subset.trans hWV hVU) a = σ
            then μ a else 0 := by
    intro a
    have hterm : ∀ τ : ↥V → Bool,
        (if fvRestrict hWV τ = σ then
            (if fvRestrict hVU a = τ then μ a else 0)
          else 0)
          = if τ = fvRestrict hVU a then
              (if fvRestrict hWV τ = σ then μ a else 0)
            else 0 := by
      intro τ
      by_cases h1 : fvRestrict hVU a = τ
      · subst h1
        by_cases h2 : fvRestrict hWV (fvRestrict hVU a) = σ
        · simp [h2]
        · simp [h2]
      · have h1' : τ ≠ fvRestrict hVU a := fun hh => h1 hh.symm
        rw [if_neg h1']
        by_cases h2 : fvRestrict hWV τ = σ
        · simp [h2, h1]
        · simp [h2]
    rw [Finset.sum_congr rfl (fun τ _ => hterm τ),
      Finset.sum_ite_eq' Finset.univ (fvRestrict hVU a)
        (fun τ => if fvRestrict hWV τ = σ then μ a else 0)]
    simp only [Finset.mem_univ, if_true]
    rw [fvRestrict_trans hWV hVU a]
  calc fvMarg hWV (fvMarg hVU μ) σ
      = ∑ τ, if fvRestrict hWV τ = σ then fvMarg hVU μ τ
          else 0 := rfl
    _ = ∑ τ, ∑ a : ↥U → Bool,
          if fvRestrict hWV τ = σ then
            (if fvRestrict hVU a = τ then μ a else 0)
          else 0 :=
        Finset.sum_congr rfl (fun τ _ => hstep τ)
    _ = ∑ a : ↥U → Bool, ∑ τ, if fvRestrict hWV τ = σ then
            (if fvRestrict hVU a = τ then μ a else 0)
          else 0 := Finset.sum_comm
    _ = ∑ a : ↥U → Bool,
          if fvRestrict (Finset.Subset.trans hWV hVU) a = σ
            then μ a else 0 :=
        Finset.sum_congr rfl (fun a _ => hinner a)
    _ = fvMarg (Finset.Subset.trans hWV hVU) μ σ := rfl

/-! ## Consistent families and the overlap identity -/

/-- **Projective consistency (finite volumes only):** the
marginal of `μ V` down to any subvolume `W` is exactly `μ W`. -/
def FVConsistent (μ : ∀ V : Finset ι, (↥V → Bool) → ℝ) :
    Prop :=
  ∀ {W V : Finset ι} (h : W ⊆ V) (σ : ↥W → Bool),
    fvMarg h (μ V) σ = μ W σ

/-- A family of finite-volume probability laws satisfying
projective consistency. No infinite-volume object is part of
the data. -/
structure ConsistentFamily (ι : Type*) [DecidableEq ι] where
  μ : ∀ V : Finset ι, (↥V → Bool) → ℝ
  prob : ∀ V, FiniteProb (μ V)
  consistent : FVConsistent μ

/-- Consistency through a chain: for `W ⊆ V ⊆ U`, the direct
marginal of `μ U` to `W` is `μ W` — the tower identity plus
one-step consistency. -/
theorem fvConsistent_chain {μ : ∀ V : Finset ι, (↥V → Bool) → ℝ}
    (hμ : FVConsistent μ) {W V U : Finset ι} (hWV : W ⊆ V)
    (hVU : V ⊆ U) (σ : ↥W → Bool) :
    fvMarg (Finset.Subset.trans hWV hVU) (μ U) σ = μ W σ := by
  have hf : fvMarg hVU (μ U) = μ V :=
    funext (fun τ => hμ hVU τ)
  have h := fvMarg_fvMarg hWV hVU (μ U) σ
  rw [hf] at h
  rw [← h]
  exact hμ hWV σ

/-- **Overlap agreement:** in a consistent family, the
marginals of `μ V` and of `μ W` down to the overlap `V ∩ W`
agree — both equal `μ (V ∩ W)` by consistency applied to each
side (and the chain form through the union volume is
`fvConsistent_chain`). This is the finite projective
content; it asserts nothing about any configuration space
larger than the finite volumes named. -/
theorem fvConsistent_overlap
    {μ : ∀ V : Finset ι, (↥V → Bool) → ℝ}
    (hμ : FVConsistent μ) (V W : Finset ι)
    (σ : ↥(V ∩ W) → Bool) :
    fvMarg Finset.inter_subset_left (μ V) σ
      = fvMarg Finset.inter_subset_right (μ W) σ := by
  have hleft : fvMarg Finset.inter_subset_left (μ V) σ
      = μ (V ∩ W) σ := hμ Finset.inter_subset_left σ
  have hright : fvMarg Finset.inter_subset_right (μ W) σ
      = μ (V ∩ W) σ := hμ Finset.inter_subset_right σ
  rw [hleft, hright]

/-! ## Dirac masses and the tightness shadow -/

/-- Dirac mass at one configuration of a finite volume. -/
def fvDirac {V : Finset ι} (τ₀ : ↥V → Bool) (σ : ↥V → Bool) :
    ℝ :=
  if σ = τ₀ then 1 else 0

theorem fvDirac_prob {V : Finset ι} (τ₀ : ↥V → Bool) :
    FiniteProb (fvDirac τ₀) where
  nonneg σ := by
    unfold fvDirac
    split_ifs <;> norm_num
  sum_one := by
    unfold fvDirac
    rw [Finset.sum_ite_eq' Finset.univ τ₀ (fun _ => (1 : ℝ))]
    simp

/-- Dirac masses marginalise to Dirac masses, at the
restricted configuration. -/
theorem fvMarg_dirac {W V : Finset ι} (h : W ⊆ V)
    (τ₀ : ↥V → Bool) (σ : ↥W → Bool) :
    fvMarg h (fvDirac τ₀) σ = fvDirac (fvRestrict h τ₀) σ := by
  have hterm : ∀ τ : ↥V → Bool,
      (if fvRestrict h τ = σ then fvDirac τ₀ τ else 0)
        = if τ = τ₀ then
            (if fvRestrict h τ = σ then (1 : ℝ) else 0)
          else 0 := by
    intro τ
    by_cases h1 : τ = τ₀
    · subst h1
      unfold fvDirac
      rw [if_pos rfl, if_pos rfl]
    · have h1' : fvDirac τ₀ τ = 0 := by
        unfold fvDirac
        rw [if_neg (fun hh : τ = τ₀ => h1 hh)]
      rw [if_neg h1]
      split_ifs
      · exact h1'
      · rfl
  calc fvMarg h (fvDirac τ₀) σ
      = ∑ τ, if fvRestrict h τ = σ then fvDirac τ₀ τ else 0 :=
        rfl
    _ = ∑ τ, if τ = τ₀ then
            (if fvRestrict h τ = σ then (1 : ℝ) else 0)
          else 0 :=
        Finset.sum_congr rfl (fun τ _ => hterm τ)
    _ = if fvRestrict h τ₀ = σ then (1 : ℝ) else 0 := by
        rw [Finset.sum_ite_eq' Finset.univ τ₀
          (fun τ => if fvRestrict h τ = σ then (1 : ℝ) else 0)]
        simp
    _ = fvDirac (fvRestrict h τ₀) σ := by
        unfold fvDirac
        by_cases hc : fvRestrict h τ₀ = σ
        · rw [if_pos hc, if_pos hc.symm]
        · rw [if_neg hc, if_neg (fun hh : σ = fvRestrict h τ₀ =>
            hc hh.symm)]

/-- **Tightness shadow at one finite volume:** for every
`ε > 0` some finite set of configurations carries mass at
least `1 - ε`. At finite volume this is automatic (the whole
configuration space is finite and carries mass `1`); it is a
shadow of tightness, not a compactness result, and it is
stated per volume with no uniformity content beyond total
mass `1`. -/
def FVTightShadow {V : Finset ι} (μ : (↥V → Bool) → ℝ) :
    Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ S : Finset (↥V → Bool),
    1 - ε ≤ ∑ σ ∈ S, μ σ

theorem fvTightShadow_of_prob {V : Finset ι}
    {μ : (↥V → Bool) → ℝ} (hμ : FiniteProb μ) :
    FVTightShadow μ := by
  intro ε _
  exact ⟨Finset.univ, by rw [hμ.sum_one]; linarith⟩

/-- Every law of a consistent family carries the tightness
shadow at every volume — volume by volume, from total mass
`1` alone. -/
theorem ConsistentFamily.tight_shadow
    (fam : ConsistentFamily ι) (V : Finset ι) :
    FVTightShadow (fam.μ V) :=
  fvTightShadow_of_prob (fam.prob V)

end Projective

/-! ## Finite-volume DLR consistency, assembled -/

section DLRFinite

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {J : ι → ι → ℝ} {h : ι → ℝ}

/-- Resampling a DLR law twice at the same site returns it:
invariance is stable under the specification. -/
theorem dlrResample_resample_of_isDLR {μ : (ι → Bool) → ℝ}
    (hμ : IsDLR J h μ) (i : ι) :
    dlrResample J h i (dlrResample J h i μ) = μ := by
  rw [hμ.resample_eq i, hμ.resample_eq i]

/-- **Finite-volume DLR consistency, assembled.** For
symmetric `J` with zero diagonal, at the fixed finite volume
`ι`: the exact Gibbs law is a DLR law for its own single-site
specification; resampling it at any site returns it; its
conditional marginal at a site given the rest is exactly the
specification's `dlrCondProb` (ratio form); and its
magnetization obeys the DLR equation
`m i = E_μ[tanh (fieldᵢ ·)]`. Finite volume only — no
infinite-volume DLR statement is made. -/
theorem fvDLR_gibbs_consistent
    (hsymm : ∀ a j, J a j = J j a) (hdiag : ∀ a, J a a = 0) :
    IsDLR J h (dlrGibbs J h)
      ∧ (∀ i, dlrResample J h i (dlrGibbs J h) = dlrGibbs J h)
      ∧ (∀ (i : ι) (r : {j // j ≠ i} → Bool),
          dlrGibbs J h (dlrJoin i (true, r))
              / (dlrGibbs J h (dlrJoin i (true, r))
                + dlrGibbs J h (dlrJoin i (false, r)))
            = dlrCondProb J h i r)
      ∧ (∀ i, dlrMagnet (dlrGibbs J h) i
          = ∑ σ, dlrGibbs J h σ
              * Real.tanh (dlrField J h i
                  (fun j => σ (j : ι)))) := by
  have hDLR := dlrGibbs_isDLR (J := J) (h := h) hsymm hdiag
  refine ⟨hDLR, hDLR.resample_eq, fun i r =>
    dlrGibbs_cond_ratio hsymm hdiag i r, fun i =>
    dlrMagnet_eq_expect_tanh hDLR i⟩

end DLRFinite

/-! ## Kill: tightness + per-volume laws do not imply consistency -/

section Kill

/-- The bad two-site family: Dirac at all-`false` on the
singleton volume `{0}`, Dirac at all-`true` on every other
volume of `Fin 2`. A probability law at every volume, tight
at every volume — and inconsistent. -/
def fvBad (V : Finset (Fin 2)) : (↥V → Bool) → ℝ :=
  if V = {0} then fvDirac (fun _ => false)
  else fvDirac (fun _ => true)

theorem fvBad_prob (V : Finset (Fin 2)) : FiniteProb (fvBad V) := by
  unfold fvBad
  split_ifs
  · exact fvDirac_prob _
  · exact fvDirac_prob _

theorem fvBad_tight (V : Finset (Fin 2)) :
    FVTightShadow (fvBad V) :=
  fvTightShadow_of_prob (fvBad_prob V)

theorem fvBad_singleton_self :
    fvBad {0} (fun _ => false) = 1 := by
  unfold fvBad fvDirac
  rw [if_pos rfl, if_pos rfl]

theorem fvBad_univ_marg_singleton :
    fvMarg (Finset.subset_univ ({0} : Finset (Fin 2)))
        (fvBad Finset.univ) (fun _ => false) = 0 := by
  have huniv : (Finset.univ : Finset (Fin 2)) ≠ {0} := by decide
  have hbad : fvBad (Finset.univ : Finset (Fin 2))
      = fvDirac (fun _ => true) := by
    unfold fvBad
    rw [if_neg huniv]
  rw [hbad, fvMarg_dirac]
  unfold fvDirac
  rw [if_neg]
  intro hcon
  have happ := congrFun hcon ⟨0, by decide⟩
  simp [fvRestrict] at happ

/-- **Kill: the bad family is not projectively consistent.**
Its full-volume law marginalises to Dirac at `true` on
`{0}`, while its own `{0}` law is Dirac at `false`
(`1 ≠ 0` at the all-`false` configuration). Consistency is
load-bearing: without it there is nothing for a projective
limit to be a limit *of*, whatever the per-volume laws are. -/
theorem fvBad_not_consistent : ¬ FVConsistent fvBad := by
  intro hcon
  have h := hcon (Finset.subset_univ ({0} : Finset (Fin 2)))
    (fun _ => false)
  rw [fvBad_univ_marg_singleton, fvBad_singleton_self] at h
  norm_num at h

/-- **Kill, assembled: tightness shadow at every volume plus
a probability law at every volume does not imply projective
consistency.** The tightness shadow therefore yields no
projective limit and no infinite-volume DLR state; the
missing ingredient is exactly consistency, and even with
consistency this file constructs no limit. -/
theorem fvBad_tight_not_consistent :
    (∀ V : Finset (Fin 2), FiniteProb (fvBad V))
      ∧ (∀ V : Finset (Fin 2), FVTightShadow (fvBad V))
      ∧ ¬ FVConsistent fvBad :=
  ⟨fvBad_prob, fvBad_tight, fvBad_not_consistent⟩

end Kill

end ThetLogos
