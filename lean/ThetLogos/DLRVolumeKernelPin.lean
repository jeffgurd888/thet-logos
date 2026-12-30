/-
Copyright (c) 2026 Jeffrey Michael Gurd (Zero) / Nexus Research.
Released under Apache 2.0 license as described in the file LICENSE.

# T-RESTR-3, brick 3c (finite core): the volume-kernel DLR
identity for finite-volume Gibbs laws and their marginals

T-RESTR-2 (ledger 512, `UnityLawDLRPin`) proved that on a
**finite** ambient type the free-boundary marginal law of a
`J = 0` specification satisfies the volume-kernel DLR equation
(`SatisfiesDLR`), and fenced the frozen-boundary family by the
obstruction `bcFamily_Jc_not_consistent`. This module is the
finite computational core of T-RESTR-3: the same volume-kernel
identity, now for the bench's **infinite-volume specification**
(`FiniteRangeSpec`, `volKernel`) at **arbitrary coupling `J`**.

## What is proved here

* `shell D V` — the volume `V` together with all neighbourhoods
  of its sites. A window `W ⊇ shell D V` sees every site the
  `V`-kernel can read.
* `volKernel_eq_of_agree_shell` — the `V`-kernel depends on the
  exterior only through the shell (indeed only through the
  surface sites `nbr a \ V`, `a ∈ V`).
* `volSpecExponent_glue_split` — the exponent splitting: at a
  configuration of a big volume `Λ ⊇ V` glued from an interior
  `σ` on `V` and a pattern `ω` on `Λ`, the `Λ`-exponent is the
  `V`-exponent at `σ` (with the glued exterior) plus a remainder
  depending only on `ω` off `V`. **This step needs symmetry of
  `J`** (`hsymm`), the bench's standing hypothesis for every DLR
  theorem in-tree (cf. `dlrExponent_glue_split`): without it the
  glued law's single-site field reads the symmetrised coupling,
  not `D.J`. The hypothesis is carried on the face of every
  statement that uses the splitting.
* `volKernel_glue_dlr` — the interior DLR identity for the
  finite-volume Gibbs law itself, and
  `volKernel_marg_glue_dlr` — the same identity transported to
  the marginal on any window `W` with `shell D V ⊆ W ⊆ Λ`.

## Grade

Finite-volume kernel algebra only. No infinite-volume law is
constructed here (that is the cluster-point assembly in
`DLRGibbsExistencePin`); no correspondence, continuum limit,
or Yang–Mills content. The campaign is dial-ineligible on its
face. **NO CLAIM; Barrier 02 stays FRONTIER.**
-/

import ThetLogos.InfiniteDLRSpecificationSeatPin
import ThetLogos.UnityLawDLRPin

namespace ThetLogos

section Shell

variable {ι : Type*} [DecidableEq ι] (D : FiniteRangeSpec ι)

/-- The **shell** of a finite volume: the volume together with
every neighbourhood of its sites. The `V`-kernel reads the
exterior only at shell sites. -/
def shell (V : Finset ι) : Finset ι :=
  V ∪ V.biUnion D.nbr

theorem subset_shell (V : Finset ι) : V ⊆ shell D V :=
  Finset.subset_union_left

theorem nbr_subset_shell {V : Finset ι} {a : ι} (ha : a ∈ V) :
    D.nbr a ⊆ shell D V :=
  (Finset.subset_biUnion_of_mem D.nbr ha).trans
    Finset.subset_union_right

/-- The `V`-kernel depends on the exterior only through the
surface sites: exteriors agreeing at every `j ∈ nbr a \ V`
(`a ∈ V`) give the same kernel. -/
theorem volKernel_eq_of_agree_shell (V : Finset ι)
    {η η' : ι → Bool}
    (hagree : ∀ a ∈ V, ∀ j ∈ D.nbr a \ V, η j = η' j) :
    volKernel D V η = volKernel D V η' := by
  funext τ
  have hexp : ∀ τ : ↥V → Bool,
      volSpecExponent D V η τ = volSpecExponent D V η' τ := by
    intro τ
    unfold volSpecExponent
    congr 2
    funext a
    apply Finset.sum_congr rfl
    intro j hj
    rw [hagree a.1 a.2 j hj]
  unfold volKernel volSpecWeight volSpecPartition
  rw [hexp τ]
  congr 1
  apply Finset.sum_congr rfl
  intro τ' _
  unfold volSpecWeight
  rw [hexp τ']

end Shell

/-! ## The exponent splitting -/

section GlueSplit

variable {ι : Type*} [DecidableEq ι] (D : FiniteRangeSpec ι)

/-- The **global glued configuration**: the configuration of
the whole site type that is the glued configuration
`glueCfg hVΛ σ ω` inside `Λ` and the exterior `η₀` outside.
All exponent manipulations are done through this single
`ι → Bool` configuration. -/
def gluedGlobal {Λ V : Finset ι} (hVΛ : V ⊆ Λ) (σ : ↥V → Bool)
    (ω : ↥Λ → Bool) (η₀ : ι → Bool) : ι → Bool :=
  infGlue Λ η₀ (glueCfg hVΛ σ ω)

theorem gluedGlobal_apply_mem {Λ V : Finset ι} (hVΛ : V ⊆ Λ)
    (σ : ↥V → Bool) (ω : ↥Λ → Bool) (η₀ : ι → Bool)
    {a : ι} (ha : a ∈ V) :
    gluedGlobal hVΛ σ ω η₀ a = σ ⟨a, ha⟩ := by
  unfold gluedGlobal
  rw [infGlue_apply_mem Λ η₀ _ (hVΛ ha),
    glueCfg_of_mem hVΛ σ ω ha]

theorem gluedGlobal_apply_not_mem {Λ V : Finset ι}
    (hVΛ : V ⊆ Λ) (σ : ↥V → Bool) (ω : ↥Λ → Bool)
    (η₀ : ι → Bool) {a : ι} (haΛ : a ∈ Λ) (haV : a ∉ V) :
    gluedGlobal hVΛ σ ω η₀ a = ω ⟨a, haΛ⟩ := by
  unfold gluedGlobal
  rw [infGlue_apply_mem Λ η₀ _ haΛ,
    glueCfg_of_not_mem hVΛ σ ω haV]

theorem gluedGlobal_apply_out {Λ V : Finset ι} (hVΛ : V ⊆ Λ)
    (σ : ↥V → Bool) (ω : ↥Λ → Bool) (η₀ : ι → Bool)
    {a : ι} (ha : a ∉ Λ) :
    gluedGlobal hVΛ σ ω η₀ a = η₀ a := by
  unfold gluedGlobal
  rw [infGlue_apply_not_mem Λ η₀ _ ha]

/-- Global glued configurations with different interiors agree
off `V`: inside `Λ \ V` both read `ω`, outside `Λ` both read
`η₀`. -/
theorem gluedGlobal_eq_of_agree_outside {Λ V : Finset ι}
    (hVΛ : V ⊆ Λ) (σ σ' : ↥V → Bool) (ω : ↥Λ → Bool)
    (η₀ : ι → Bool) {a : ι} (ha : a ∉ V) :
    gluedGlobal hVΛ σ ω η₀ a = gluedGlobal hVΛ σ' ω η₀ a := by
  by_cases haΛ : a ∈ Λ
  · rw [gluedGlobal_apply_not_mem hVΛ σ ω η₀ haΛ ha,
      gluedGlobal_apply_not_mem hVΛ σ' ω η₀ haΛ ha]
  · rw [gluedGlobal_apply_out hVΛ σ ω η₀ haΛ,
      gluedGlobal_apply_out hVΛ σ' ω η₀ haΛ]

/-- The **rest exponent**: the part of the `Λ`-exponent at a
glued configuration that does not involve the interior —
internal pairs and field inside `Λ \ V`, and the surface sum
from sites of `Λ \ V` to the exterior `η₀`. It reads the global
configuration `γ` only at sites of `Λ \ V`. -/
noncomputable def restExponent (Λ V : Finset ι) (γ : ι → Bool)
    (η₀ : ι → Bool) : ℝ :=
  (1 / 2) * (∑ a ∈ Λ \ V, ∑ j ∈ Λ \ V,
      D.J a j * isingSpin (γ a) * isingSpin (γ j))
    + (∑ a ∈ Λ \ V, D.h a * isingSpin (γ a))
    + (∑ a ∈ Λ \ V, ∑ j ∈ D.nbr a \ Λ,
        D.J a j * isingSpin (γ a) * isingSpin (η₀ j))

/-- The rest exponent depends on the global configuration only
through its values on `Λ \ V`. -/
theorem restExponent_eq_of_agree (Λ V : Finset ι)
    {γ γ' : ι → Bool} (η₀ : ι → Bool)
    (hagree : ∀ a ∈ Λ \ V, γ a = γ' a) :
    restExponent D Λ V γ η₀ = restExponent D Λ V γ' η₀ := by
  have e1 : (∑ a ∈ Λ \ V, ∑ j ∈ Λ \ V,
        D.J a j * isingSpin (γ a) * isingSpin (γ j))
      = ∑ a ∈ Λ \ V, ∑ j ∈ Λ \ V,
        D.J a j * isingSpin (γ' a) * isingSpin (γ' j) := by
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro j hj
    rw [hagree a ha, hagree j hj]
  have e2 : (∑ a ∈ Λ \ V, D.h a * isingSpin (γ a))
      = ∑ a ∈ Λ \ V, D.h a * isingSpin (γ' a) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [hagree a ha]
  have e3 : (∑ a ∈ Λ \ V, ∑ j ∈ D.nbr a \ Λ,
        D.J a j * isingSpin (γ a) * isingSpin (η₀ j))
      = ∑ a ∈ Λ \ V, ∑ j ∈ D.nbr a \ Λ,
        D.J a j * isingSpin (γ' a) * isingSpin (η₀ j) := by
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro j _
    rw [hagree a ha]
  unfold restExponent
  linarith [e1, e2, e3]

/-- Splitting a double sum over `Λ` along a subvolume `V`. -/
theorem sum_split_pair {Λ V : Finset ι} (hVΛ : V ⊆ Λ)
    (F : ι → ι → ℝ) :
    (∑ a ∈ Λ, ∑ j ∈ Λ, F a j)
      = (∑ a ∈ V, ∑ j ∈ V, F a j)
        + (∑ a ∈ V, ∑ j ∈ Λ \ V, F a j)
        + (∑ a ∈ Λ \ V, ∑ j ∈ V, F a j)
        + (∑ a ∈ Λ \ V, ∑ j ∈ Λ \ V, F a j) := by
  have hIn : ∀ a, (∑ j ∈ Λ, F a j)
      = (∑ j ∈ Λ \ V, F a j) + (∑ j ∈ V, F a j) :=
    fun a => (Finset.sum_sdiff hVΛ).symm
  calc (∑ a ∈ Λ, ∑ j ∈ Λ, F a j)
      = (∑ a ∈ Λ \ V, ∑ j ∈ Λ, F a j)
          + (∑ a ∈ V, ∑ j ∈ Λ, F a j) :=
        (Finset.sum_sdiff hVΛ).symm
    _ = ((∑ a ∈ Λ \ V, ∑ j ∈ Λ \ V, F a j)
          + (∑ a ∈ Λ \ V, ∑ j ∈ V, F a j))
        + ((∑ a ∈ V, ∑ j ∈ Λ \ V, F a j)
          + (∑ a ∈ V, ∑ j ∈ V, F a j)) := by
        congr 1 <;>
          rw [Finset.sum_congr rfl (fun a _ => hIn a),
            Finset.sum_add_distrib]
    _ = (∑ a ∈ V, ∑ j ∈ V, F a j)
          + (∑ a ∈ V, ∑ j ∈ Λ \ V, F a j)
          + (∑ a ∈ Λ \ V, ∑ j ∈ V, F a j)
          + (∑ a ∈ Λ \ V, ∑ j ∈ Λ \ V, F a j) := by ring

/-- Splitting a single sum over `Λ` along a subvolume `V`. -/
theorem sum_split_single {Λ V : Finset ι} (hVΛ : V ⊆ Λ)
    (F : ι → ℝ) :
    (∑ a ∈ Λ, F a) = (∑ a ∈ V, F a) + (∑ a ∈ Λ \ V, F a) := by
  have h := (Finset.sum_sdiff hVΛ (f := F)).symm
  linarith [h]

/-- The two cross blocks of a symmetric summand agree. -/
theorem sum_cross_symm {Λ V : Finset ι} (F : ι → ι → ℝ)
    (hsymmF : ∀ a j, F a j = F j a) :
    (∑ a ∈ Λ \ V, ∑ j ∈ V, F a j)
      = ∑ a ∈ V, ∑ j ∈ Λ \ V, F a j := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro j _
  exact hsymmF j a

/-- The surface sum of the `V`-exponent at a site `a ∈ V`
splits into the part read inside `Λ \ V` — extended to all of
`Λ \ V`, the extra terms vanishing by `D.support` — and the
part read outside `Λ`. -/
theorem surface_split {Λ V : Finset ι} (hVΛ : V ⊆ Λ) (a : ι)
    (F : ι → ℝ) (hF : ∀ j ∈ Λ \ V, j ∉ D.nbr a → F j = 0) :
    (∑ j ∈ D.nbr a \ V, F j)
      = (∑ j ∈ Λ \ V, F j) + (∑ j ∈ D.nbr a \ Λ, F j) := by
  have hset1 : (D.nbr a \ V) ∩ Λ = D.nbr a ∩ (Λ \ V) := by
    ext j
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hset2 : (D.nbr a \ V) \ Λ = D.nbr a \ Λ := by
    ext j
    simp only [Finset.mem_sdiff, not_and]
    constructor
    · intro h
      exact ⟨h.1.1, h.2⟩
    · intro h
      refine ⟨⟨h.1, ?_⟩, h.2⟩
      exact fun hjV => h.2 (hVΛ hjV)
  have hstep : (∑ j ∈ D.nbr a \ V, F j)
      = (∑ j ∈ (D.nbr a \ V) ∩ Λ, F j)
        + (∑ j ∈ (D.nbr a \ V) \ Λ, F j) := by
    have h := (Finset.sum_sdiff
      (s₁ := (D.nbr a \ V) ∩ Λ) (s₂ := D.nbr a \ V)
      (f := F) Finset.inter_subset_left).symm
    rw [show (D.nbr a \ V) \ ((D.nbr a \ V) ∩ Λ)
        = (D.nbr a \ V) \ Λ from by
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_inter, not_and]
      constructor
      · intro h
        exact ⟨h.1, fun hj => h.2 h.1 hj⟩
      · intro h
        exact ⟨h.1, fun _ => h.2⟩] at h
    linarith [h]
  rw [hstep, hset1, hset2]
  congr 1
  apply Finset.sum_subset Finset.inter_subset_right
  intro j hjΛV hjnot
  exact hF j hjΛV (fun hj => hjnot (Finset.mem_inter.mpr
    ⟨hj, hjΛV⟩))

/-- **Exponent splitting at a glued configuration.** The
`Λ`-exponent at the configuration glued from `σ` on `V` and
`ω` on `Λ` is the `V`-exponent at `σ` with the glued exterior,
plus the rest exponent, which does not involve `σ`. The cross
terms between `V` and `Λ \ V` are counted twice with the
`1/2` factor on the `Λ` side and once, as surface terms, on
the `V` side; they agree **because `J` is symmetric**
(`hsymm`) and because `J` is supported on neighbourhoods
(`D.support`). -/
theorem volSpecExponent_glue_split {Λ V : Finset ι}
    (hVΛ : V ⊆ Λ) (hsymm : ∀ a j, D.J a j = D.J j a)
    (σ : ↥V → Bool) (ω : ↥Λ → Bool) (η₀ : ι → Bool) :
    volSpecExponent D Λ η₀ (glueCfg hVΛ σ ω)
      = volSpecExponent D V (infGlue Λ η₀ ω) σ
        + restExponent D Λ V (gluedGlobal hVΛ σ ω η₀) η₀ := by
  -- spin conversions
  have hspinΛ : ∀ a : ↥Λ,
      isingSpin (glueCfg hVΛ σ ω a)
        = isingSpin (gluedGlobal hVΛ σ ω η₀ a.1) := by
    intro a
    show isingSpin (glueCfg hVΛ σ ω a)
      = isingSpin (infGlue Λ η₀ (glueCfg hVΛ σ ω) a.1)
    rw [infGlue_apply_mem Λ η₀ _ a.2]
  have hspinV : ∀ a : ↥V,
      isingSpin (σ a)
        = isingSpin (gluedGlobal hVΛ σ ω η₀ a.1) := by
    intro a
    rw [gluedGlobal_apply_mem hVΛ σ ω η₀ a.2]
  have hspinSurf : ∀ a : ↥V, ∀ j ∈ D.nbr a.1 \ V,
      isingSpin (infGlue Λ η₀ ω j)
        = isingSpin (gluedGlobal hVΛ σ ω η₀ j) := by
    intro a j hj
    have hjV : j ∉ V := (Finset.mem_sdiff.mp hj).2
    by_cases hjΛ : j ∈ Λ
    · rw [infGlue_apply_mem Λ η₀ ω hjΛ,
        gluedGlobal_apply_not_mem hVΛ σ ω η₀ hjΛ hjV]
    · rw [infGlue_apply_not_mem Λ η₀ ω hjΛ,
        gluedGlobal_apply_out hVΛ σ ω η₀ hjΛ]
  -- the pair sums
  have hPA : (∑ a : ↥Λ, ∑ j : ↥Λ, D.J a.1 j.1
        * isingSpin (glueCfg hVΛ σ ω a)
        * isingSpin (glueCfg hVΛ σ ω j))
      = (∑ a ∈ V, ∑ j ∈ V, D.J a j
          * isingSpin (gluedGlobal hVΛ σ ω η₀ a)
          * isingSpin (gluedGlobal hVΛ σ ω η₀ j))
        + (∑ a ∈ V, ∑ j ∈ Λ \ V, D.J a j
          * isingSpin (gluedGlobal hVΛ σ ω η₀ a)
          * isingSpin (gluedGlobal hVΛ σ ω η₀ j))
        + (∑ a ∈ Λ \ V, ∑ j ∈ V, D.J a j
          * isingSpin (gluedGlobal hVΛ σ ω η₀ a)
          * isingSpin (gluedGlobal hVΛ σ ω η₀ j))
        + (∑ a ∈ Λ \ V, ∑ j ∈ Λ \ V, D.J a j
          * isingSpin (gluedGlobal hVΛ σ ω η₀ a)
          * isingSpin (gluedGlobal hVΛ σ ω η₀ j)) := by
    rw [Finset.sum_congr rfl (fun a _ =>
      Finset.sum_congr rfl (fun j _ => by
        rw [hspinΛ a, hspinΛ j])),
      Finset.sum_congr rfl (fun a _ =>
        Finset.sum_coe_sort Λ
          (fun j => D.J a.1 j
            * isingSpin (gluedGlobal hVΛ σ ω η₀ a.1)
            * isingSpin (gluedGlobal hVΛ σ ω η₀ j))),
      Finset.sum_coe_sort Λ
        (fun a => ∑ j ∈ Λ, D.J a j
          * isingSpin (gluedGlobal hVΛ σ ω η₀ a)
          * isingSpin (gluedGlobal hVΛ σ ω η₀ j))]
    exact sum_split_pair hVΛ _
  have hQA : (∑ a : ↥V, ∑ j : ↥V, D.J a.1 j.1
        * isingSpin (σ a) * isingSpin (σ j))
      = ∑ a ∈ V, ∑ j ∈ V, D.J a j
          * isingSpin (gluedGlobal hVΛ σ ω η₀ a)
          * isingSpin (gluedGlobal hVΛ σ ω η₀ j) := by
    rw [Finset.sum_congr rfl (fun a _ =>
      Finset.sum_congr rfl (fun j _ => by
        rw [hspinV a, hspinV j])),
      Finset.sum_congr rfl (fun a _ =>
        Finset.sum_coe_sort V
          (fun j => D.J a.1 j
            * isingSpin (gluedGlobal hVΛ σ ω η₀ a.1)
            * isingSpin (gluedGlobal hVΛ σ ω η₀ j))),
      Finset.sum_coe_sort V
        (fun a => ∑ j ∈ V, D.J a j
          * isingSpin (gluedGlobal hVΛ σ ω η₀ a)
          * isingSpin (gluedGlobal hVΛ σ ω η₀ j))]
  -- the field sums
  have hPB : (∑ a : ↥Λ, D.h a.1
        * isingSpin (glueCfg hVΛ σ ω a))
      = (∑ a ∈ V, D.h a
          * isingSpin (gluedGlobal hVΛ σ ω η₀ a))
        + (∑ a ∈ Λ \ V, D.h a
          * isingSpin (gluedGlobal hVΛ σ ω η₀ a)) := by
    rw [Finset.sum_congr rfl (fun a _ => by rw [hspinΛ a]),
      Finset.sum_coe_sort Λ
        (fun a => D.h a
          * isingSpin (gluedGlobal hVΛ σ ω η₀ a))]
    exact sum_split_single hVΛ _
  have hQB : (∑ a : ↥V, D.h a.1 * isingSpin (σ a))
      = ∑ a ∈ V, D.h a
          * isingSpin (gluedGlobal hVΛ σ ω η₀ a) := by
    rw [Finset.sum_congr rfl (fun a _ => by rw [hspinV a]),
      Finset.sum_coe_sort V
        (fun a => D.h a
          * isingSpin (gluedGlobal hVΛ σ ω η₀ a))]
  -- the surface sums
  have hPC : (∑ a : ↥Λ, ∑ j ∈ D.nbr a.1 \ Λ, D.J a.1 j
        * isingSpin (glueCfg hVΛ σ ω a) * isingSpin (η₀ j))
      = (∑ a ∈ V, ∑ j ∈ D.nbr a \ Λ, D.J a j
          * isingSpin (gluedGlobal hVΛ σ ω η₀ a)
          * isingSpin (η₀ j))
        + (∑ a ∈ Λ \ V, ∑ j ∈ D.nbr a \ Λ, D.J a j
          * isingSpin (gluedGlobal hVΛ σ ω η₀ a)
          * isingSpin (η₀ j)) := by
    rw [Finset.sum_congr rfl (fun a _ =>
      Finset.sum_congr rfl (fun j _ => by rw [hspinΛ a])),
      Finset.sum_coe_sort Λ
        (fun a => ∑ j ∈ D.nbr a \ Λ, D.J a j
          * isingSpin (gluedGlobal hVΛ σ ω η₀ a)
          * isingSpin (η₀ j))]
    exact sum_split_single hVΛ _
  have hQC : (∑ a : ↥V, ∑ j ∈ D.nbr a.1 \ V, D.J a.1 j
        * isingSpin (σ a) * isingSpin (infGlue Λ η₀ ω j))
      = (∑ a ∈ V, ∑ j ∈ Λ \ V, D.J a j
          * isingSpin (gluedGlobal hVΛ σ ω η₀ a)
          * isingSpin (gluedGlobal hVΛ σ ω η₀ j))
        + (∑ a ∈ V, ∑ j ∈ D.nbr a \ Λ, D.J a j
          * isingSpin (gluedGlobal hVΛ σ ω η₀ a)
          * isingSpin (η₀ j)) := by
    have hconv : (∑ a : ↥V, ∑ j ∈ D.nbr a.1 \ V, D.J a.1 j
          * isingSpin (σ a) * isingSpin (infGlue Λ η₀ ω j))
        = ∑ a ∈ V, ∑ j ∈ D.nbr a \ V, D.J a j
            * isingSpin (gluedGlobal hVΛ σ ω η₀ a)
            * isingSpin (gluedGlobal hVΛ σ ω η₀ j) := by
      rw [Finset.sum_congr rfl (fun a _ =>
        Finset.sum_congr rfl (fun j hj => by
          rw [hspinV a, hspinSurf a j hj])),
        Finset.sum_coe_sort V
          (fun a => ∑ j ∈ D.nbr a \ V, D.J a j
            * isingSpin (gluedGlobal hVΛ σ ω η₀ a)
            * isingSpin (gluedGlobal hVΛ σ ω η₀ j))]
    rw [hconv]
    have hsurf : ∀ a ∈ V,
        (∑ j ∈ D.nbr a \ V, D.J a j
            * isingSpin (gluedGlobal hVΛ σ ω η₀ a)
            * isingSpin (gluedGlobal hVΛ σ ω η₀ j))
          = (∑ j ∈ Λ \ V, D.J a j
              * isingSpin (gluedGlobal hVΛ σ ω η₀ a)
              * isingSpin (gluedGlobal hVΛ σ ω η₀ j))
            + (∑ j ∈ D.nbr a \ Λ, D.J a j
              * isingSpin (gluedGlobal hVΛ σ ω η₀ a)
              * isingSpin (η₀ j)) := by
      intro a _
      rw [surface_split D hVΛ a
        (fun j => D.J a j
          * isingSpin (gluedGlobal hVΛ σ ω η₀ a)
          * isingSpin (gluedGlobal hVΛ σ ω η₀ j))
        (by intro j _ hj
            rw [D.support a j hj, zero_mul, zero_mul])]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [gluedGlobal_apply_out hVΛ σ ω η₀
        (Finset.mem_sdiff.mp hj).2]
    rw [Finset.sum_congr rfl hsurf, Finset.sum_add_distrib]
  -- the cross blocks agree by symmetry
  have hCross : (∑ a ∈ Λ \ V, ∑ j ∈ V, D.J a j
        * isingSpin (gluedGlobal hVΛ σ ω η₀ a)
        * isingSpin (gluedGlobal hVΛ σ ω η₀ j))
      = ∑ a ∈ V, ∑ j ∈ Λ \ V, D.J a j
        * isingSpin (gluedGlobal hVΛ σ ω η₀ a)
        * isingSpin (gluedGlobal hVΛ σ ω η₀ j) :=
    sum_cross_symm _
      (fun a j => by rw [hsymm a j]; ring)
  unfold volSpecExponent restExponent
  linarith [hPA, hQA, hPB, hQB, hPC, hQC, hCross]

/-- **Weight factorisation at a glued configuration.** The
`Λ`-weight at `glueCfg σ ω` is the `V`-weight at `σ` (glued
exterior) times the exponential of the rest exponent. The rest
factor is the same for every interior `σ`, since the rest
exponent reads the global configuration only off `V`. -/
theorem volSpecWeight_glue_factor {Λ V : Finset ι}
    (hVΛ : V ⊆ Λ) (hsymm : ∀ a j, D.J a j = D.J j a)
    (σ : ↥V → Bool) (ω : ↥Λ → Bool) (η₀ : ι → Bool) :
    volSpecWeight D Λ η₀ (glueCfg hVΛ σ ω)
      = volSpecWeight D V (infGlue Λ η₀ ω) σ
        * Real.exp (restExponent D Λ V
            (gluedGlobal hVΛ σ ω η₀) η₀) := by
  unfold volSpecWeight
  rw [volSpecExponent_glue_split D hVΛ hsymm σ ω η₀,
    Real.exp_add]

/-- The rest factor at a glued configuration is independent
of the interior. -/
theorem restExponent_glue_indep {Λ V : Finset ι}
    (hVΛ : V ⊆ Λ) (σ σ' : ↥V → Bool) (ω : ↥Λ → Bool)
    (η₀ : ι → Bool) :
    restExponent D Λ V (gluedGlobal hVΛ σ' ω η₀) η₀
      = restExponent D Λ V (gluedGlobal hVΛ σ ω η₀) η₀ := by
  apply restExponent_eq_of_agree
  intro a ha
  exact gluedGlobal_eq_of_agree_outside hVΛ σ' σ ω η₀
    (fun hjV => (Finset.mem_sdiff.mp ha).2 hjV)

/-- Summing the factorisation over all interiors gives the
partition function of `V` times the rest factor. -/
theorem sum_volSpecWeight_glue {Λ V : Finset ι}
    (hVΛ : V ⊆ Λ) (hsymm : ∀ a j, D.J a j = D.J j a)
    (σ₀ : ↥V → Bool) (ω : ↥Λ → Bool) (η₀ : ι → Bool) :
    (∑ σ, volSpecWeight D Λ η₀ (glueCfg hVΛ σ ω))
      = volSpecPartition D V (infGlue Λ η₀ ω)
        * Real.exp (restExponent D Λ V
            (gluedGlobal hVΛ σ₀ ω η₀) η₀) := by
  calc (∑ σ, volSpecWeight D Λ η₀ (glueCfg hVΛ σ ω))
      = ∑ σ, volSpecWeight D V (infGlue Λ η₀ ω) σ
          * Real.exp (restExponent D Λ V
              (gluedGlobal hVΛ σ₀ ω η₀) η₀) :=
        Finset.sum_congr rfl (fun σ _ => by
          rw [volSpecWeight_glue_factor D hVΛ hsymm σ ω η₀,
            restExponent_glue_indep D hVΛ σ σ₀ ω η₀])
    _ = volSpecPartition D V (infGlue Λ η₀ ω)
          * Real.exp (restExponent D Λ V
              (gluedGlobal hVΛ σ₀ ω η₀) η₀) :=
        (Finset.sum_mul ..).symm

/-- **Interior DLR identity for the finite-volume Gibbs law.**
At any configuration of `Λ` glued from an interior `σ` on
`V ⊆ Λ` and a pattern `ω`, the `Λ`-law's mass is the
`V`-kernel at `σ` (with the glued exterior) times the total
mass of the glued fiber over `σ`. This is the volume-kernel
DLR equation for one finite volume, at arbitrary coupling,
under symmetry of `J`. -/
theorem volKernel_glue_dlr {Λ V : Finset ι}
    (hVΛ : V ⊆ Λ) (hsymm : ∀ a j, D.J a j = D.J j a)
    (σ : ↥V → Bool) (ω : ↥Λ → Bool) (η₀ : ι → Bool) :
    volKernel D Λ η₀ (glueCfg hVΛ σ ω)
      = volKernel D V (infGlue Λ η₀ ω) σ
        * ∑ σ', volKernel D Λ η₀ (glueCfg hVΛ σ' ω) := by
  have hZΛ : volSpecPartition D Λ η₀ ≠ 0 :=
    ne_of_gt (volSpecPartition_pos D Λ η₀)
  have hZV : volSpecPartition D V (infGlue Λ η₀ ω) ≠ 0 :=
    ne_of_gt (volSpecPartition_pos D V _)
  unfold volKernel
  rw [← Finset.sum_div,
    sum_volSpecWeight_glue D hVΛ hsymm σ ω η₀,
    volSpecWeight_glue_factor D hVΛ hsymm σ ω η₀]
  field_simp

end GlueSplit

/-! ## Restriction of glued configurations -/

section GlueRestrict

variable {ι : Type*} [DecidableEq ι]

/-- Restricting a glued configuration back to the glued
volume recovers the interior. -/
theorem fvRestrict_glueCfg {V W : Finset ι} (hVW : V ⊆ W)
    (σ : ↥V → Bool) (τ : ↥W → Bool) :
    fvRestrict hVW (glueCfg hVW σ τ) = σ := by
  funext a
  exact glueCfg_of_mem hVW σ τ a.2

/-- Gluing a configuration's own restriction back over
itself is the identity. -/
theorem glueCfg_fvRestrict_self {V Λ : Finset ι}
    (hVΛ : V ⊆ Λ) (τ : ↥Λ → Bool) :
    glueCfg hVΛ (fvRestrict hVΛ τ) τ = τ := by
  funext a
  by_cases ha : a.1 ∈ V
  · rw [glueCfg_of_mem hVΛ _ τ ha]
    rfl
  · rw [glueCfg_of_not_mem hVΛ _ τ ha]

/-- Overwriting the interior of a glued configuration:
the outer glue wins inside `V`, the inner pattern survives
outside. -/
theorem glueCfg_glueCfg {V Λ : Finset ι} (hVΛ : V ⊆ Λ)
    (σ σ' : ↥V → Bool) (ω : ↥Λ → Bool) :
    glueCfg hVΛ σ (glueCfg hVΛ σ' ω) = glueCfg hVΛ σ ω := by
  funext a
  by_cases ha : a.1 ∈ V
  · rw [glueCfg_of_mem hVΛ σ _ ha, glueCfg_of_mem hVΛ σ ω ha]
  · rw [glueCfg_of_not_mem hVΛ σ _ ha,
      glueCfg_of_not_mem hVΛ σ' ω ha,
      glueCfg_of_not_mem hVΛ σ ω ha]

end GlueRestrict

/-! ## The interior DLR identity for window marginals -/

section MargDLR

variable {ι : Type*} [DecidableEq ι] (D : FiniteRangeSpec ι)

/-- **Interior DLR identity for a window marginal.** Let
`V ⊆ W ⊆ Λ` with the shell of `V` inside `W`. The marginal of
the finite-volume Gibbs law `volKernel D Λ η₀` on the window
`W` satisfies the volume-kernel DLR equation at `V`: its mass
at a configuration glued from `σ` on `V` and `τ` on `W` is the
`V`-kernel at `σ` (exterior `infGlue W η₀ τ` — any exterior
extending `τ` gives the same kernel, by shell agreement)
times the total glued-fiber mass over `σ`. -/
theorem volKernel_marg_glue_dlr {Λ V W : Finset ι}
    (hVW : V ⊆ W) (hWΛ : W ⊆ Λ) (hsh : shell D V ⊆ W)
    (hsymm : ∀ a j, D.J a j = D.J j a)
    (σ : ↥V → Bool) (τ : ↥W → Bool) (η₀ : ι → Bool) :
    fvMarg hWΛ (volKernel D Λ η₀) (glueCfg hVW σ τ)
      = volKernel D V (infGlue W η₀ τ) σ
        * ∑ σ', fvMarg hWΛ (volKernel D Λ η₀)
            (glueCfg hVW σ' τ) := by
  have hVΛ : V ⊆ Λ := hVW.trans hWΛ
  -- restriction of a fiber element to `V` is the restriction
  -- of its `W`-pattern
  have hrestOf : ∀ (c : ↥W → Bool) (ω : ↥Λ → Bool),
      fvRestrict hWΛ ω = c → fvRestrict hVΛ ω = fvRestrict hVW c
    := by
    intro c ω hω
    rw [← fvRestrict_trans hVW hWΛ ω, hω]
  -- the pointwise identity on the fiber over `glueCfg σ τ`
  have hpt : ∀ ω : ↥Λ → Bool,
      fvRestrict hWΛ ω = glueCfg hVW σ τ →
      volKernel D Λ η₀ ω
        = volKernel D V (infGlue W η₀ τ) σ
          * (∑ σ', volKernel D Λ η₀ (glueCfg hVΛ σ' ω)) := by
    intro ω hω
    have hrest : fvRestrict hVΛ ω = σ := by
      rw [hrestOf _ ω hω, fvRestrict_glueCfg]
    have hKω : volKernel D V (infGlue Λ η₀ ω) σ
        = volKernel D V (infGlue W η₀ τ) σ := by
      apply congrFun (volKernel_eq_of_agree_shell D V ?_) σ
      intro a ha j hj
      have hjsh : j ∈ shell D V :=
        nbr_subset_shell D ha (Finset.mem_sdiff.mp hj).1
      have hjW : j ∈ W := hsh hjsh
      have hjV : j ∉ V := (Finset.mem_sdiff.mp hj).2
      rw [infGlue_apply_mem Λ η₀ ω (hWΛ hjW),
        infGlue_apply_mem W η₀ τ hjW]
      have hx := congrFun hω ⟨j, hjW⟩
      rwa [glueCfg_of_not_mem hVW σ τ hjV] at hx
    calc volKernel D Λ η₀ ω
        = volKernel D Λ η₀ (glueCfg hVΛ (fvRestrict hVΛ ω) ω) :=
          by rw [glueCfg_fvRestrict_self]
      _ = volKernel D Λ η₀ (glueCfg hVΛ σ ω) := by rw [hrest]
      _ = volKernel D V (infGlue Λ η₀ ω) σ
            * ∑ σ', volKernel D Λ η₀ (glueCfg hVΛ σ' ω) :=
          volKernel_glue_dlr D hVΛ hsymm σ ω η₀
      _ = volKernel D V (infGlue W η₀ τ) σ
            * ∑ σ', volKernel D Λ η₀ (glueCfg hVΛ σ' ω) := by
          rw [hKω]
  -- the fiber-sum identity: summing the glued masses over
  -- one fiber gives the marginal over any other fiber
  have hsumid : ∀ σ' : ↥V → Bool,
      (∑ ω : ↥Λ → Bool, if fvRestrict hWΛ ω = glueCfg hVW σ τ
          then volKernel D Λ η₀ (glueCfg hVΛ σ' ω) else 0)
        = ∑ ω : ↥Λ → Bool,
            if fvRestrict hWΛ ω = glueCfg hVW σ' τ
            then volKernel D Λ η₀ ω else 0 := by
    intro σ'
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    apply Finset.sum_bij (fun ω _ => glueCfg hVΛ σ' ω)
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        at hω ⊢
      funext x
      by_cases hxV : x.1 ∈ V
      · show glueCfg hVΛ σ' ω ⟨x.1, hWΛ x.2⟩ = _
        rw [glueCfg_of_mem hVΛ σ' ω hxV,
          glueCfg_of_mem hVW σ' τ hxV]
      · show glueCfg hVΛ σ' ω ⟨x.1, hWΛ x.2⟩ = _
        rw [glueCfg_of_not_mem hVΛ σ' ω hxV,
          glueCfg_of_not_mem hVW σ' τ hxV]
        have hx := congrFun hω x
        rwa [glueCfg_of_not_mem hVW σ τ hxV] at hx
    · intro ω₁ h₁ ω₂ h₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        at h₁ h₂
      have hr₁ : fvRestrict hVΛ ω₁ = σ := by
        rw [hrestOf _ ω₁ h₁, fvRestrict_glueCfg]
      have hr₂ : fvRestrict hVΛ ω₂ = σ := by
        rw [hrestOf _ ω₂ h₂, fvRestrict_glueCfg]
      funext a
      by_cases haV : a.1 ∈ V
      · have e₁ : ω₁ a = σ ⟨a.1, haV⟩ := congrFun hr₁ ⟨a.1, haV⟩
        have e₂ : ω₂ a = σ ⟨a.1, haV⟩ := congrFun hr₂ ⟨a.1, haV⟩
        rw [e₁, e₂]
      · have h1 := congrFun hEq a
        rwa [glueCfg_of_not_mem hVΛ σ' ω₁ haV,
          glueCfg_of_not_mem hVΛ σ' ω₂ haV] at h1
    · intro ω' hω'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        at hω' ⊢
      refine ⟨glueCfg hVΛ σ ω', ?_, ?_⟩
      · funext x
        by_cases hxV : x.1 ∈ V
        · show glueCfg hVΛ σ ω' ⟨x.1, hWΛ x.2⟩ = _
          rw [glueCfg_of_mem hVΛ σ ω' hxV,
            glueCfg_of_mem hVW σ τ hxV]
        · show glueCfg hVΛ σ ω' ⟨x.1, hWΛ x.2⟩ = _
          rw [glueCfg_of_not_mem hVΛ σ ω' hxV,
            glueCfg_of_not_mem hVW σ τ hxV]
          have hx := congrFun hω' x
          rwa [glueCfg_of_not_mem hVW σ' τ hxV] at hx
      · have hr' : fvRestrict hVΛ ω' = σ' := by
          rw [hrestOf _ ω' hω', fvRestrict_glueCfg]
        calc glueCfg hVΛ σ' (glueCfg hVΛ σ ω')
            = glueCfg hVΛ σ' ω' :=
              glueCfg_glueCfg hVΛ σ' σ ω'
          _ = ω' := by
              rw [← hr']
              exact glueCfg_fvRestrict_self hVΛ ω'
    · intro ω _
      rfl
  -- assembly
  calc fvMarg hWΛ (volKernel D Λ η₀) (glueCfg hVW σ τ)
      = ∑ ω, if fvRestrict hWΛ ω = glueCfg hVW σ τ
          then volKernel D Λ η₀ ω else 0 := rfl
    _ = ∑ ω, if fvRestrict hWΛ ω = glueCfg hVW σ τ
          then volKernel D V (infGlue W η₀ τ) σ
            * (∑ σ', volKernel D Λ η₀ (glueCfg hVΛ σ' ω))
          else 0 :=
        Finset.sum_congr rfl (fun ω _ => by
          by_cases hω : fvRestrict hWΛ ω = glueCfg hVW σ τ
          · rw [if_pos hω, if_pos hω, hpt ω hω]
          · rw [if_neg hω, if_neg hω])
    _ = volKernel D V (infGlue W η₀ τ) σ
          * ∑ ω, if fvRestrict hWΛ ω = glueCfg hVW σ τ
            then (∑ σ', volKernel D Λ η₀ (glueCfg hVΛ σ' ω))
            else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ω _
        by_cases hω : fvRestrict hWΛ ω = glueCfg hVW σ τ
        · rw [if_pos hω, if_pos hω]
        · rw [if_neg hω, if_neg hω, mul_zero]
    _ = volKernel D V (infGlue W η₀ τ) σ
          * ∑ σ', ∑ ω, if fvRestrict hWΛ ω = glueCfg hVW σ τ
            then volKernel D Λ η₀ (glueCfg hVΛ σ' ω)
            else 0 := by
        have step1 : (∑ ω, if fvRestrict hWΛ ω
              = glueCfg hVW σ τ
              then (∑ σ', volKernel D Λ η₀ (glueCfg hVΛ σ' ω))
              else 0)
            = ∑ ω, ∑ σ', if fvRestrict hWΛ ω
                = glueCfg hVW σ τ
              then volKernel D Λ η₀ (glueCfg hVΛ σ' ω)
              else 0 := by
          apply Finset.sum_congr rfl
          intro ω _
          by_cases hω : fvRestrict hWΛ ω = glueCfg hVW σ τ
          · rw [if_pos hω]
            apply Finset.sum_congr rfl
            intro σ' _
            rw [if_pos hω]
          · rw [if_neg hω]
            simp only [if_neg hω, Finset.sum_const_zero]
        rw [step1, Finset.sum_comm]
    _ = volKernel D V (infGlue W η₀ τ) σ
          * ∑ σ', fvMarg hWΛ (volKernel D Λ η₀)
              (glueCfg hVW σ' τ) := by
        congr 1
        apply Finset.sum_congr rfl
        intro σ' _
        rw [hsumid σ']
        rfl

end MargDLR

end ThetLogos
