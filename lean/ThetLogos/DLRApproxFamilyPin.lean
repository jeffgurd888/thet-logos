/-
Copyright (c) 2026 Jeffrey Michael Gurd (Zero) / Nexus Research.
Released under Apache 2.0 license as described in the file LICENSE.

# T-RESTR-3, brick 3a (approximating side): the glued laws and
their consistent marginal families

For each finite volume `Λ` and each fixed exterior `η₀`, the
**glued law** `jointLaw` on a volume `U ⊇ Λ` is the Gibbs law
`volKernel D Λ η₀` inside `Λ` and the frozen configuration
`η₀` outside `Λ`. Its marginal to any window `W` is computed
exactly (`jointLaw_marg`): the mass of a pattern that disagrees
with `η₀` off `Λ` is `0`, and otherwise the mass is the
`Λ`-law's marginal to the overlap `W ∩ Λ`.

The **approximating family** `approxFamily D Λ η₀` is the
projective family of these marginals. It is a genuine
`ConsistentFamily` — its consistency is the tower identity
plus `jointLaw_marg`, NOT the frozen-boundary marginal
identity fenced by `bcFamily_Jc_not_consistent`: the
approximating family is built from ONE global law per `Λ`
(the glued law), marginalised, never from the family of
frozen-boundary volume laws itself.

When the window satisfies `W ⊆ Λ`, the approximating family's
law at `W` is exactly the `W`-marginal of the `Λ`-Gibbs law
(`approxFamily_apply_of_subset`), which is what feeds the
interior DLR identity of `DLRVolumeKernelPin`.

## Grade

Finite-volume constructions and exact marginal computations.
No limit is taken here. **NO CLAIM; Barrier 02 stays
FRONTIER; dial-ineligible.**
-/

import ThetLogos.DLRVolumeKernelPin

namespace ThetLogos

section GlueEquiv

variable {ι : Type*} [DecidableEq ι]

/-- Splitting a configuration on `U` into its restrictions
to `Λ` and to `U \ Λ`. -/
def glueSplit {Λ U : Finset ι} (hΛU : Λ ⊆ U) (τ : ↥U → Bool) :
    (↥Λ → Bool) × (↥(U \ Λ) → Bool) :=
  (fvRestrict hΛU τ, fvRestrict Finset.sdiff_subset τ)

/-- Joining a pair of configurations on `Λ` and `U \ Λ` into
a configuration on `U`. -/
def glueJoin {Λ U : Finset ι} (hΛU : Λ ⊆ U)
    (p : (↥Λ → Bool) × (↥(U \ Λ) → Bool)) : ↥U → Bool :=
  fun a => if h : a.1 ∈ Λ then p.1 ⟨a.1, h⟩
    else p.2 ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, h⟩⟩

theorem glueJoin_glueSplit {Λ U : Finset ι} (hΛU : Λ ⊆ U)
    (τ : ↥U → Bool) : glueJoin hΛU (glueSplit hΛU τ) = τ := by
  funext a
  unfold glueJoin glueSplit
  by_cases ha : a.1 ∈ Λ
  · rw [dif_pos ha]
    rfl
  · rw [dif_neg ha]
    rfl

theorem glueSplit_glueJoin {Λ U : Finset ι} (hΛU : Λ ⊆ U)
    (p : (↥Λ → Bool) × (↥(U \ Λ) → Bool)) :
    glueSplit hΛU (glueJoin hΛU p) = p := by
  apply Prod.ext
  · funext a
    show glueJoin hΛU p ⟨a.1, hΛU a.2⟩ = p.1 a
    unfold glueJoin
    rw [dif_pos a.2]
  · funext a
    show glueJoin hΛU p ⟨a.1, Finset.sdiff_subset a.2⟩ = p.2 a
    unfold glueJoin
    rw [dif_neg (Finset.mem_sdiff.mp a.2).2]

/-- The product decomposition of configurations on `U` along
a subvolume `Λ`: a configuration is its restriction to `Λ`
together with its restriction to `U \ Λ`. -/
def glueEquiv {Λ U : Finset ι} (hΛU : Λ ⊆ U) :
    (↥U → Bool) ≃ (↥Λ → Bool) × (↥(U \ Λ) → Bool) :=
  ⟨glueSplit hΛU, glueJoin hΛU, glueJoin_glueSplit hΛU,
    glueSplit_glueJoin hΛU⟩

theorem glueEquiv_symm_apply {Λ U : Finset ι} (hΛU : Λ ⊆ U)
    (p : (↥Λ → Bool) × (↥(U \ Λ) → Bool)) (a : ↥U) :
    (glueEquiv hΛU).symm p a
      = if h : a.1 ∈ Λ then p.1 ⟨a.1, h⟩
        else p.2 ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, h⟩⟩ :=
  rfl

theorem glueEquiv_fst_apply {Λ U : Finset ι} (hΛU : Λ ⊆ U)
    (ρ : ↥Λ → Bool) (ξ : ↥(U \ Λ) → Bool) :
    fvRestrict hΛU ((glueEquiv hΛU).symm (ρ, ξ)) = ρ :=
  congrArg Prod.fst (glueSplit_glueJoin hΛU (ρ, ξ))

theorem glueEquiv_snd_apply {Λ U : Finset ι} (hΛU : Λ ⊆ U)
    (ρ : ↥Λ → Bool) (ξ : ↥(U \ Λ) → Bool) :
    fvRestrict Finset.sdiff_subset
        ((glueEquiv hΛU).symm (ρ, ξ)) = ξ :=
  congrArg Prod.snd (glueSplit_glueJoin hΛU (ρ, ξ))

end GlueEquiv

/-! ## The glued law and its marginals -/

section JointLaw

variable {ι : Type*} [DecidableEq ι] (D : FiniteRangeSpec ι)

/-- The **glued law** on `U ⊇ Λ`: the Gibbs law of `Λ` with
exterior `η₀` inside `Λ`, and the frozen configuration `η₀`
outside `Λ` (a Dirac mass there). -/
noncomputable def jointLaw {Λ U : Finset ι} (hΛU : Λ ⊆ U)
    (η₀ : ι → Bool) : (↥U → Bool) → ℝ :=
  fun τ => if (∀ j : ↥U, j.1 ∉ Λ → τ j = η₀ j.1)
    then volKernel D Λ η₀ (fvRestrict hΛU τ) else 0

theorem jointLaw_nonneg {Λ U : Finset ι} (hΛU : Λ ⊆ U)
    (η₀ : ι → Bool) (τ : ↥U → Bool) :
    0 ≤ jointLaw D hΛU η₀ τ := by
  unfold jointLaw
  split_ifs
  · exact (volKernel_pos D Λ η₀ _).le
  · exact le_rfl

/-- The glued law at a configuration assembled from the
product decomposition: it is the `Λ`-law at `ρ` when the
outside part is exactly the frozen pattern, and `0`
otherwise. -/
theorem jointLaw_glueEquiv_symm {Λ U : Finset ι} (hΛU : Λ ⊆ U)
    (η₀ : ι → Bool) (ρ : ↥Λ → Bool) (ξ : ↥(U \ Λ) → Bool) :
    jointLaw D hΛU η₀ ((glueEquiv hΛU).symm (ρ, ξ))
      = if ξ = (fun j : ↥(U \ Λ) => η₀ j.1)
        then volKernel D Λ η₀ ρ else 0 := by
  have hcond : (∀ j : ↥U, j.1 ∉ Λ →
        (glueEquiv hΛU).symm (ρ, ξ) j = η₀ j.1)
      ↔ ξ = (fun j : ↥(U \ Λ) => η₀ j.1) := by
    constructor
    · intro h
      funext j
      have hj := congrFun (glueEquiv_snd_apply hΛU ρ ξ) j
      rw [← hj]
      exact h ⟨j.1, Finset.sdiff_subset j.2⟩
        (Finset.mem_sdiff.mp j.2).2
    · intro h j hjΛ
      rw [glueEquiv_symm_apply hΛU (ρ, ξ) j, dif_neg hjΛ, h]
  unfold jointLaw
  rw [glueEquiv_fst_apply hΛU ρ ξ]
  by_cases hξ : ξ = (fun j : ↥(U \ Λ) => η₀ j.1)
  · rw [if_pos hξ, if_pos (hcond.mpr hξ)]
  · rw [if_neg hξ, if_neg (fun hc => hξ (hcond.mp hc))]

/-- The glued law is a probability law on `U`. -/
theorem jointLaw_prob {Λ U : Finset ι} (hΛU : Λ ⊆ U)
    (η₀ : ι → Bool) : FiniteProb (jointLaw D hΛU η₀) where
  nonneg := jointLaw_nonneg D hΛU η₀
  sum_one := by
    calc (∑ τ, jointLaw D hΛU η₀ τ)
        = ∑ p : (↥Λ → Bool) × (↥(U \ Λ) → Bool),
            jointLaw D hΛU η₀ ((glueEquiv hΛU).symm p) :=
          (Equiv.sum_comp (glueEquiv hΛU).symm
            (jointLaw D hΛU η₀)).symm
      _ = ∑ ρ : ↥Λ → Bool, ∑ ξ : ↥(U \ Λ) → Bool,
            if ξ = (fun j : ↥(U \ Λ) => η₀ j.1)
            then volKernel D Λ η₀ ρ else 0 := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro ρ _
          apply Finset.sum_congr rfl
          intro ξ _
          exact jointLaw_glueEquiv_symm D hΛU η₀ ρ ξ
      _ = ∑ ρ : ↥Λ → Bool, volKernel D Λ η₀ ρ := by
          apply Finset.sum_congr rfl
          intro ρ _
          rw [Finset.sum_ite_eq' Finset.univ
            (fun j : ↥(U \ Λ) => η₀ j.1)
            (fun _ => volKernel D Λ η₀ ρ)]
          simp
      _ = 1 := (volKernel_prob D Λ η₀).sum_one

end JointLaw

/-! ## The marginal formula -/

section MargW

variable {ι : Type*} [DecidableEq ι] (D : FiniteRangeSpec ι)

/-- The **marginal formula**: the mass the glued law of `Λ`
assigns to a pattern `σ` on a window `W` — zero when `σ`
disagrees with the frozen exterior off `Λ`, and otherwise the
`Λ`-law's marginal to the overlap `W ∩ Λ`. -/
noncomputable def margW (Λ : Finset ι) (η₀ : ι → Bool)
    (W : Finset ι) : (↥W → Bool) → ℝ :=
  fun σ => if (∀ j : ↥W, j.1 ∉ Λ → σ j = η₀ j.1)
    then fvMarg Finset.inter_subset_right (volKernel D Λ η₀)
      (fvRestrict Finset.inter_subset_left σ)
    else 0

/-- A pattern on `W` is the restriction of a glued
configuration exactly when its two overlap restrictions
agree with the glued parts. -/
theorem fvRestrict_glueEquiv_symm_iff {Λ U W : Finset ι}
    (hΛU : Λ ⊆ U) (hWU : W ⊆ U) (ρ : ↥Λ → Bool)
    (ξ : ↥(U \ Λ) → Bool) (σ : ↥W → Bool) :
    fvRestrict hWU ((glueEquiv hΛU).symm (ρ, ξ)) = σ
      ↔ (fvRestrict Finset.inter_subset_right ρ
          = fvRestrict Finset.inter_subset_left σ)
        ∧ (∀ j : ↥(W \ Λ),
            ξ ⟨j.1, Finset.mem_sdiff.mpr
                ⟨hWU (Finset.mem_sdiff.mp j.2).1,
                  (Finset.mem_sdiff.mp j.2).2⟩⟩
              = σ ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩) := by
  constructor
  · intro h
    constructor
    · have e1 : fvRestrict
            (Finset.inter_subset_right : W ∩ Λ ⊆ Λ) ρ
          = fvRestrict (Finset.inter_subset_right : W ∩ Λ ⊆ Λ)
              (fvRestrict hΛU ((glueEquiv hΛU).symm (ρ, ξ))) :=
        congrArg (fvRestrict
          (Finset.inter_subset_right : W ∩ Λ ⊆ Λ))
          (glueEquiv_fst_apply hΛU ρ ξ).symm
      rw [fvRestrict_trans
        (Finset.inter_subset_right : W ∩ Λ ⊆ Λ) hΛU] at e1
      have e2 : fvRestrict
            (Finset.inter_subset_left : W ∩ Λ ⊆ W) σ
          = fvRestrict (Finset.inter_subset_left : W ∩ Λ ⊆ W)
              (fvRestrict hWU ((glueEquiv hΛU).symm (ρ, ξ))) :=
        congrArg (fvRestrict
          (Finset.inter_subset_left : W ∩ Λ ⊆ W)) h.symm
      rw [fvRestrict_trans
        (Finset.inter_subset_left : W ∩ Λ ⊆ W) hWU] at e2
      exact e1.trans e2.symm
    · intro j
      have hj := congrFun (glueEquiv_snd_apply hΛU ρ ξ)
        ⟨j.1, Finset.mem_sdiff.mpr
          ⟨hWU (Finset.mem_sdiff.mp j.2).1,
            (Finset.mem_sdiff.mp j.2).2⟩⟩
      have hk := congrFun h
        ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩
      rw [← hj]
      exact hk
  · intro h
    funext x
    by_cases hx : x.1 ∈ Λ
    · show (glueEquiv hΛU).symm (ρ, ξ) ⟨x.1, hWU x.2⟩ = σ x
      rw [glueEquiv_symm_apply hΛU (ρ, ξ) ⟨x.1, hWU x.2⟩,
        dif_pos hx]
      have hc := congrFun h.1
        ⟨x.1, Finset.mem_inter.mpr ⟨x.2, hx⟩⟩
      exact hc
    · show (glueEquiv hΛU).symm (ρ, ξ) ⟨x.1, hWU x.2⟩ = σ x
      rw [glueEquiv_symm_apply hΛU (ρ, ξ) ⟨x.1, hWU x.2⟩,
        dif_neg hx]
      exact h.2 ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩

/-- The inner sum of the marginal computation: summing the
glued law over the outside part `ξ` leaves exactly the
overlap marginal when the frozen pattern is matched, and
`0` otherwise. -/
theorem sum_glueEquiv_marg_inner {Λ U W : Finset ι}
    (hΛU : Λ ⊆ U) (hWU : W ⊆ U) (η₀ : ι → Bool)
    (σ : ↥W → Bool) (ρ : ↥Λ → Bool) :
    (∑ ξ : ↥(U \ Λ) → Bool,
      if fvRestrict hWU ((glueEquiv hΛU).symm (ρ, ξ)) = σ
      then jointLaw D hΛU η₀ ((glueEquiv hΛU).symm (ρ, ξ))
      else 0)
    = if (fvRestrict Finset.inter_subset_right ρ
          = fvRestrict Finset.inter_subset_left σ
        ∧ ∀ j : ↥W, j.1 ∉ Λ → σ j = η₀ j.1)
      then volKernel D Λ η₀ ρ else 0 := by
  have hpt : ∀ ξ : ↥(U \ Λ) → Bool,
      (if fvRestrict hWU ((glueEquiv hΛU).symm (ρ, ξ)) = σ
        then jointLaw D hΛU η₀ ((glueEquiv hΛU).symm (ρ, ξ))
        else 0)
      = if ξ = (fun j : ↥(U \ Λ) => η₀ j.1)
        then (if (fvRestrict Finset.inter_subset_right ρ
              = fvRestrict Finset.inter_subset_left σ
            ∧ ∀ j : ↥W, j.1 ∉ Λ → σ j = η₀ j.1)
          then volKernel D Λ η₀ ρ else 0)
        else 0 := by
    intro ξ
    by_cases hξ : ξ = (fun j : ↥(U \ Λ) => η₀ j.1)
    · subst hξ
      rw [if_pos rfl]
      have hiff : (fvRestrict hWU
            ((glueEquiv hΛU).symm
              (ρ, fun j : ↥(U \ Λ) => η₀ j.1)) = σ)
          ↔ (fvRestrict Finset.inter_subset_right ρ
              = fvRestrict Finset.inter_subset_left σ
            ∧ ∀ j : ↥W, j.1 ∉ Λ → σ j = η₀ j.1) := by
        rw [fvRestrict_glueEquiv_symm_iff hΛU hWU ρ _ σ]
        constructor
        · intro h
          refine ⟨h.1, fun j hjΛ => ?_⟩
          have hj := h.2 ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, hjΛ⟩⟩
          exact hj.symm
        · intro h
          refine ⟨h.1, fun j => ?_⟩
          have hj := h.2 ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩
            (Finset.mem_sdiff.mp j.2).2
          exact hj.symm
      by_cases hc : (fvRestrict Finset.inter_subset_right ρ
          = fvRestrict Finset.inter_subset_left σ
        ∧ ∀ j : ↥W, j.1 ∉ Λ → σ j = η₀ j.1)
      · rw [if_pos (hiff.mpr hc), if_pos hc,
          jointLaw_glueEquiv_symm D hΛU η₀ ρ _, if_pos rfl]
      · rw [if_neg (fun hh => hc (hiff.mp hh)), if_neg hc]
    · rw [if_neg hξ]
      by_cases hc : fvRestrict hWU
          ((glueEquiv hΛU).symm (ρ, ξ)) = σ
      · rw [if_pos hc, jointLaw_glueEquiv_symm D hΛU η₀ ρ ξ,
          if_neg hξ]
      · rw [if_neg hc]
  rw [Finset.sum_congr rfl (fun ξ _ => hpt ξ),
    Finset.sum_ite_eq' Finset.univ
      (fun j : ↥(U \ Λ) => η₀ j.1)
      (fun _ => if (fvRestrict Finset.inter_subset_right ρ
            = fvRestrict Finset.inter_subset_left σ
          ∧ ∀ j : ↥W, j.1 ∉ Λ → σ j = η₀ j.1)
        then volKernel D Λ η₀ ρ else 0)]
  simp

/-- **The marginal of the glued law is the marginal
formula.** -/
theorem jointLaw_marg {Λ U W : Finset ι} (hΛU : Λ ⊆ U)
    (hWU : W ⊆ U) (η₀ : ι → Bool) (σ : ↥W → Bool) :
    fvMarg hWU (jointLaw D hΛU η₀) σ = margW D Λ η₀ W σ := by
  calc fvMarg hWU (jointLaw D hΛU η₀) σ
      = ∑ τ, if fvRestrict hWU τ = σ
          then jointLaw D hΛU η₀ τ else 0 := rfl
    _ = ∑ p : (↥Λ → Bool) × (↥(U \ Λ) → Bool),
          if fvRestrict hWU ((glueEquiv hΛU).symm p) = σ
          then jointLaw D hΛU η₀ ((glueEquiv hΛU).symm p)
          else 0 :=
        (Equiv.sum_comp (glueEquiv hΛU).symm _).symm
    _ = ∑ ρ : ↥Λ → Bool, ∑ ξ : ↥(U \ Λ) → Bool,
          if fvRestrict hWU ((glueEquiv hΛU).symm (ρ, ξ)) = σ
          then jointLaw D hΛU η₀ ((glueEquiv hΛU).symm (ρ, ξ))
          else 0 := by
        rw [Fintype.sum_prod_type]
    _ = ∑ ρ : ↥Λ → Bool,
          if (fvRestrict Finset.inter_subset_right ρ
              = fvRestrict Finset.inter_subset_left σ
            ∧ ∀ j : ↥W, j.1 ∉ Λ → σ j = η₀ j.1)
          then volKernel D Λ η₀ ρ else 0 :=
        Finset.sum_congr rfl (fun ρ _ =>
          sum_glueEquiv_marg_inner D hΛU hWU η₀ σ ρ)
    _ = margW D Λ η₀ W σ := by
        unfold margW
        by_cases hAg : ∀ j : ↥W, j.1 ∉ Λ → σ j = η₀ j.1
        · rw [if_pos hAg]
          show (∑ ρ : ↥Λ → Bool,
              if (fvRestrict Finset.inter_subset_right ρ
                  = fvRestrict Finset.inter_subset_left σ
                ∧ ∀ j : ↥W, j.1 ∉ Λ → σ j = η₀ j.1)
              then volKernel D Λ η₀ ρ else 0)
            = ∑ ρ : ↥Λ → Bool,
              if fvRestrict Finset.inter_subset_right ρ
                = fvRestrict Finset.inter_subset_left σ
              then volKernel D Λ η₀ ρ else 0
          apply Finset.sum_congr rfl
          intro ρ _
          by_cases hc1 : fvRestrict Finset.inter_subset_right ρ
              = fvRestrict Finset.inter_subset_left σ
          · rw [if_pos ⟨hc1, hAg⟩, if_pos hc1]
          · rw [if_neg (fun hh => hc1 hh.1), if_neg hc1]
        · rw [if_neg hAg]
          apply Finset.sum_eq_zero
          intro ρ _
          exact if_neg (fun hh => hAg hh.2)

/-- When the window lies inside `Λ`, the marginal formula is
the plain marginal of the `Λ`-law: the frozen-agreement
condition is vacuous and the overlap is the whole window. -/
theorem margW_of_subset {Λ W : Finset ι} (hWΛ : W ⊆ Λ)
    (η₀ : ι → Bool) :
    margW D Λ η₀ W = fvMarg hWΛ (volKernel D Λ η₀) := by
  funext σ
  have hAg : ∀ j : ↥W, j.1 ∉ Λ → σ j = η₀ j.1 :=
    fun j hj => (hj (hWΛ j.2)).elim
  unfold margW
  rw [if_pos hAg]
  show (∑ ρ : ↥Λ → Bool,
      if fvRestrict (Finset.inter_subset_right : W ∩ Λ ⊆ Λ) ρ
        = fvRestrict (Finset.inter_subset_left : W ∩ Λ ⊆ W) σ
      then volKernel D Λ η₀ ρ else 0)
    = ∑ ρ : ↥Λ → Bool,
      if fvRestrict hWΛ ρ = σ then volKernel D Λ η₀ ρ else 0
  apply Finset.sum_congr rfl
  intro ρ _
  by_cases hc : fvRestrict hWΛ ρ = σ
  · have hc2 : fvRestrict
          (Finset.inter_subset_right : W ∩ Λ ⊆ Λ) ρ
        = fvRestrict (Finset.inter_subset_left : W ∩ Λ ⊆ W)
          σ := by
      funext x
      exact congrFun hc ⟨x.1, Finset.inter_subset_left x.2⟩
    rw [if_pos hc, if_pos hc2]
  · have hc2 : fvRestrict
          (Finset.inter_subset_right : W ∩ Λ ⊆ Λ) ρ
        ≠ fvRestrict (Finset.inter_subset_left : W ∩ Λ ⊆ W)
          σ := by
      intro hcon
      apply hc
      funext x
      exact congrFun hcon
        ⟨x.1, Finset.mem_inter.mpr ⟨x.2, hWΛ x.2⟩⟩
    rw [if_neg hc, if_neg hc2]

end MargW

/-! ## The approximating family -/

section ApproxFamily

variable {ι : Type*} [DecidableEq ι] (D : FiniteRangeSpec ι)

/-- The **approximating family** at `(Λ, η₀)`: at each
window `V`, the marginal of the glued law on `V ∪ Λ`. A
genuine consistent family, built from one global law per
`Λ` — not from the frozen-boundary volume laws fenced by
the obstruction. -/
noncomputable def approxFamily (Λ : Finset ι) (η₀ : ι → Bool) :
    ConsistentFamily ι where
  μ := fun V => fvMarg Finset.subset_union_left
    (jointLaw D Finset.subset_union_right η₀)
  prob := fun V => fvMarg_prob _ (jointLaw_prob D _ η₀)
  consistent := by
    intro W V h σ
    show fvMarg h (fvMarg Finset.subset_union_left
        (jointLaw D Finset.subset_union_right η₀)) σ
      = fvMarg Finset.subset_union_left
        (jointLaw D Finset.subset_union_right η₀) σ
    calc fvMarg h (fvMarg Finset.subset_union_left
          (jointLaw D Finset.subset_union_right η₀)) σ
        = fvMarg (h.trans Finset.subset_union_left)
            (jointLaw D Finset.subset_union_right η₀) σ :=
          fvMarg_fvMarg h _ _ σ
      _ = margW D Λ η₀ W σ := jointLaw_marg D _ _ _ σ
      _ = fvMarg Finset.subset_union_left
            (jointLaw D Finset.subset_union_right η₀) σ :=
          (jointLaw_marg D _ _ _ σ).symm

/-- When the window lies inside `Λ`, the approximating
family's law at the window is exactly the window marginal
of the `Λ`-Gibbs law. -/
theorem approxFamily_apply_of_subset {Λ W : Finset ι}
    (hWΛ : W ⊆ Λ) (η₀ : ι → Bool) :
    (approxFamily D Λ η₀).μ W
      = fvMarg hWΛ (volKernel D Λ η₀) := by
  funext σ
  show fvMarg Finset.subset_union_left
      (jointLaw D Finset.subset_union_right η₀) σ
    = fvMarg hWΛ (volKernel D Λ η₀) σ
  rw [jointLaw_marg D Finset.subset_union_right
    Finset.subset_union_left η₀ σ,
    margW_of_subset D hWΛ η₀]

/-- **The approximating family eventually satisfies the
DLR identity.** At any window `W ⊇ shell D V` with
`W ⊆ Λ`, the approximating family's law at `W` satisfies
the volume-kernel DLR equation at `V`, for every exterior
`η` (the kernel reads the exterior only through the shell,
which lies inside `W`). -/
theorem approxFamily_dlr {Λ₀ : Finset ι} (η₀ : ι → Bool)
    (hsymm : ∀ a j, D.J a j = D.J j a)
    {V W : Finset ι} (hVW : V ⊆ W) (hWΛ₀ : W ⊆ Λ₀)
    (hsh : shell D V ⊆ W) (σ : ↥V → Bool) (τ : ↥W → Bool)
    (η : ι → Bool) :
    (approxFamily D Λ₀ η₀).μ W (glueCfg hVW σ τ)
      = volKernel D V (infGlue W η τ) σ
        * ∑ σ', (approxFamily D Λ₀ η₀).μ W
            (glueCfg hVW σ' τ) := by
  have hμ : (approxFamily D Λ₀ η₀).μ W
      = fvMarg hWΛ₀ (volKernel D Λ₀ η₀) :=
    approxFamily_apply_of_subset D hWΛ₀ η₀
  have hker : volKernel D V (infGlue W η₀ τ)
      = volKernel D V (infGlue W η τ) := by
    apply volKernel_eq_of_agree_shell
    intro a ha j hj
    have hjW : j ∈ W :=
      hsh (nbr_subset_shell D ha (Finset.mem_sdiff.mp hj).1)
    rw [infGlue_apply_mem W η₀ τ hjW,
      infGlue_apply_mem W η τ hjW]
  rw [hμ, volKernel_marg_glue_dlr D hVW hWΛ₀ hsh hsymm σ τ η₀,
    hker]

end ApproxFamily

end ThetLogos
