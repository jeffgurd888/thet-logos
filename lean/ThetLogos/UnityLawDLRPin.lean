import ThetLogos.UnityLawZeroCouplingPin
import ThetLogos.InfiniteVolumeDLRSeatPin

/-!
# ThetLogos.UnityLawDLRPin

**T-RESTR-2: the DLR characterisation of the unity law.**
Scope: `continuum-first-restriction-scope-2026-12-27.md` §1
(bridge program, Barrier 02 — Continuum, ONLY). Chairs as
ruled by Zero, 2026-12-27 23:55 EST: C-1 the DLR unity law
is the continuum candidate; C-2 the governing sense of
"measurement of" is **conditional (DLR)**, marginal at zero
coupling — T-RESTR-1 built the marginal half; THIS brick is
the conditional half; C-3 one fixed β, riding inside the
in-tree exponent.

**The conditional notion used here, stated exactly.** No
regular conditional probabilities and no disintegration are
used or needed: at every finite window, conditioning is
conditioning on a positive-mass finite cylinder event, an
explicit ratio of finite sums over the window masses of
T-RESTR-1. For a mass function `m` on a window `W`, a
subvolume `V ⊆ W`, an inside configuration `σ` and a frozen
window pattern `τ`, `condMass m hVW σ τ` is the mass of the
glued configuration (`σ` inside `V`, `τ` outside) divided
by the total mass of the cylinder of configurations
agreeing with `τ` outside `V`. On a finite ambient, the
DLR equation itself is stated in cross-multiplied kernel
form (`SatisfiesDLR`): the law's mass at the configuration
glued from `σ` inside `V` and `η` outside is the
specification's mass `bcGibbs J h η V σ` times the cylinder
mass — the equation `M = M γ_V` with the division already
cleared, so no positivity side condition is carried. The
ratio form is recovered as a theorem wherever the cylinder
mass is positive (`satisfiesDLR_conditional`).

**K-RESTR-VACUOUS, named and discharged on the face:**
`SatisfiesDLR` is a *predicate on laws*, not a definition
of one. The law characterised here is the explicit
infinite product of T-RESTR-1, constructed before any DLR
property was stated; that it satisfies the DLR equation at
zero coupling is *proved* (`unityMarg_satisfiesDLR_zero`),
not arranged. The general-`J` results are implications
*from* the predicate, not existence claims.

**What is proved.**

*General ambient (`ι` arbitrary, possibly infinite — the
zero-coupling characterisation in full generality, in the
only currency that exists there, since `bcGibbs` needs a
finite ambient):*

* *Factorisation of glued masses:* the unity law's window
  mass at a glued configuration is the inside product of
  single-site masses times the outside product
  (`unityMarg_glueCfg`), and the cylinder mass over a frozen
  outside is exactly the outside product
  (`unityMarg_glueCfg_sum`).
* *Conditional law (HEADLINE):* the unity law's
  conditional mass inside any `V`, given the outside frozen
  at any `τ` within any window `W ⊇ V`, is exactly its own
  `V`-marginal — the outside does not speak to the inside
  (`unityLaw_condMass`). With T-RESTR-1's product formula,
  the conditional law inside `V` is the product of the
  single-site laws, for every outside pattern.

*Finite ambient (where the bench's specification lives):*

* *The specification sees only the outside:* `bcGibbs J h
  η V` depends on `η` only through its values outside `V`,
  at every coupling `J` (`bcGibbs_congr_outside`).
* *The unity law is a DLR law at zero coupling
  (HEADLINE):* the cross-multiplied DLR equation holds for
  the unity law's full-volume masses with the bench's own
  specification at `J = 0`, for every volume, inside
  configuration, and outside configuration `η`
  (`unityMarg_satisfiesDLR_zero`): the conditional law
  inside `V` given the outside `η` is exactly
  `bcGibbs 0 h η V` — which, by `bcGibbs_zero_eta`, does
  not in fact depend on `η`, as the product form requires.
* *General coupling — the characterisation's other half:*
  any law satisfying the DLR equation for the bench's
  specification at coupling `J` has, at every volume, its
  marginal equal to the **boundary average** of the
  specification: the sum over all outside patterns `ξ` of
  `bcGibbs J h η_ξ V σ` weighted by the law's own cylinder
  masses (`fvMarg_of_satisfiesDLR`), and those weights are
  nonnegative and sum to `1` for any probability law
  (`cylSub_weights`). At `J = 0` the average collapses —
  every term is the same `bcGibbs` law — and the DLR law's
  marginal is `bcGibbs` itself
  (`unityMarg_univ_fvMarg`, for the unity law).

**Frontier / not claimed:** existence of any DLR law at
nonzero coupling — that is T-RESTR-3, not built here; the
in-tree obstruction (`bcFamily_Jc_not_consistent`: the
*naive* family's marginals are not the specification) stands
untouched and is exactly what the averaging theorem
explains — a DLR law's marginal is an average of
specifications, not a specification. Uniqueness of DLR
laws is not claimed (it is false in general). No
disintegration or regular conditional probability on the
full outside σ-algebra is constructed: the characterisation
is proved in the finite-window / kernel-equation form
above, which is the form the bench's specification itself
is stated in. Barrier 01 (correspondence) untouched and
FRONTIER; no continuum limit, dynamics, Yang–Mills, or
Clay statement.

**Grade: NO CLAIM · dials 1/4, move 0.**
-/

namespace ThetLogos

section WindowConditional

variable {ι : Type*} [DecidableEq ι]

/-! ## Glued configurations and the factorisation -/

/-- Glue an inside configuration `σ` on `V` to a window
pattern `τ` on `W ⊇ V`: the configuration on `W` that is
`σ` at sites of `V` and `τ` everywhere else in `W`. -/
def glueCfg {V W : Finset ι} (hVW : V ⊆ W) (σ : ↥V → Bool)
    (τ : ↥W → Bool) : ↥W → Bool :=
  fun a => if ha : a.1 ∈ V then σ ⟨a.1, ha⟩ else τ a

theorem glueCfg_of_mem {V W : Finset ι} (hVW : V ⊆ W)
    (σ : ↥V → Bool) (τ : ↥W → Bool) {a : ↥W} (ha : a.1 ∈ V) :
    glueCfg hVW σ τ a = σ ⟨a.1, ha⟩ :=
  dif_pos ha

theorem glueCfg_of_not_mem {V W : Finset ι} (hVW : V ⊆ W)
    (σ : ↥V → Bool) (τ : ↥W → Bool) {a : ↥W}
    (ha : a.1 ∉ V) :
    glueCfg hVW σ τ a = τ a :=
  dif_neg ha

/-- The outside pattern of `τ` on `W ∖ V`, read as a
configuration on the complement volume. -/
def outsideCfg {V W : Finset ι} (hVW : V ⊆ W) (τ : ↥W → Bool) :
    ↥(W \ V) → Bool :=
  fun a => τ ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩

/-- The single-site masses are strictly positive. -/
theorem siteMass_pos (h : ι → ℝ) (a : ι) (b : Bool) :
    0 < siteMass h a b := by
  unfold siteMass fw
  exact div_pos (Real.exp_pos _) (sitePartition_pos h a)

/-- **Factorisation of glued masses.** The unity law's
window mass at a glued configuration is the product of the
single-site masses inside `V` (at `σ`) times the product
of the single-site masses outside `V` in `W` (at `τ`). -/
theorem unityMarg_glueCfg (h : ι → ℝ) {V W : Finset ι}
    (hVW : V ⊆ W) (σ : ↥V → Bool) (τ : ↥W → Bool) :
    unityMarg h W (glueCfg hVW σ τ)
      = (∏ a : ↥V, siteMass h a (σ a))
        * ∏ a : ↥(W \ V), siteMass h a (outsideCfg hVW τ a) := by
  rw [unityMarg_eq]
  set G : ι → ℝ := fun x =>
    if hx : x ∈ W then siteMass h x (glueCfg hVW σ τ ⟨x, hx⟩)
    else 1 with hG
  have hterm : ∀ a : ↥W,
      siteMass h a (glueCfg hVW σ τ a) = G a := by
    intro a
    rw [hG]
    simp only
    rw [dif_pos a.2]
  have hV : ∏ a ∈ V, G a
      = ∏ a : ↥V, siteMass h a (σ a) := by
    rw [← Finset.prod_coe_sort]
    apply Finset.prod_congr rfl
    intro a _
    have haW : a.1 ∈ W := hVW a.2
    rw [hG]
    simp only
    rw [dif_pos haW, glueCfg_of_mem hVW σ τ a.2]
  have hC : ∏ a ∈ W \ V, G a
      = ∏ a : ↥(W \ V), siteMass h a (outsideCfg hVW τ a) := by
    rw [← Finset.prod_coe_sort]
    apply Finset.prod_congr rfl
    intro a _
    have haW : a.1 ∈ W := (Finset.mem_sdiff.mp a.2).1
    have haV : a.1 ∉ V := (Finset.mem_sdiff.mp a.2).2
    rw [hG]
    simp only
    rw [dif_pos haW, glueCfg_of_not_mem hVW σ τ haV]
    rfl
  rw [Finset.prod_congr rfl (fun a _ => hterm a),
    Finset.prod_coe_sort, ← Finset.prod_sdiff hVW,
    hC, hV, mul_comm]

/-- **Cylinder mass of a frozen outside.** Summing the
unity law's window masses over all inside configurations
glued to the frozen outside pattern `τ` gives exactly the
outside product of single-site masses: the total mass of
the cylinder of configurations agreeing with `τ` outside
`V`. -/
theorem unityMarg_glueCfg_sum (h : ι → ℝ) {V W : Finset ι}
    (hVW : V ⊆ W) (τ : ↥W → Bool) :
    ∑ σ', unityMarg h W (glueCfg hVW σ' τ)
      = ∏ a : ↥(W \ V), siteMass h a (outsideCfg hVW τ a) := by
  rw [Finset.sum_congr rfl
      (fun σ' _ => unityMarg_glueCfg h hVW σ' τ),
    ← Finset.sum_mul]
  have hsum : ∑ σ' : ↥V → Bool, ∏ a : ↥V, siteMass h a (σ' a)
      = 1 := by
    rw [← (unityMarg_prob h V).sum_one]
    exact Finset.sum_congr rfl
      (fun σ' _ => (unityMarg_eq h V σ').symm)
  rw [hsum, one_mul]

/-! ## The conditional law of the unity law -/

/-- **Conditional mass inside `V` given a frozen outside,**
for a window mass function `m`: the mass of the glued
configuration over the total mass of its cylinder. A ratio
of finite sums; no conditional-probability machinery. -/
noncomputable def condMass {V W : Finset ι}
    (m : (↥W → Bool) → ℝ) (hVW : V ⊆ W) (σ : ↥V → Bool)
    (τ : ↥W → Bool) : ℝ :=
  m (glueCfg hVW σ τ) / ∑ σ', m (glueCfg hVW σ' τ)

/-- **The unity law's conditional law (HEADLINE, general
ambient).** For every window `W`, every subvolume `V ⊆ W`,
every inside configuration `σ` and every frozen outside
pattern `τ`, the unity law's conditional mass inside `V`
given the outside `τ` is exactly its own `V`-marginal —
which by T-RESTR-1 is the product of the single-site laws.
The outside does not speak to the inside: this is the DLR
characterisation at zero coupling in the form that exists
on an arbitrary, possibly infinite, ambient. -/
theorem unityLaw_condMass (h : ι → ℝ) {V W : Finset ι}
    (hVW : V ⊆ W) (σ : ↥V → Bool) (τ : ↥W → Bool) :
    condMass (unityMarg h W) hVW σ τ = unityMarg h V σ := by
  have hC : (0 : ℝ) < ∏ a : ↥(W \ V),
      siteMass h a (outsideCfg hVW τ a) :=
    Finset.prod_pos (fun a _ => siteMass_pos h a _)
  unfold condMass
  rw [unityMarg_glueCfg, unityMarg_glueCfg_sum, unityMarg_eq,
    mul_div_assoc, div_self hC.ne', mul_one]

end WindowConditional

/-! ## The finite ambient: the DLR equation for `bcGibbs` -/

section FiniteAmbientDLR

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Glue an inside configuration `σ` on `V` to a full
outside configuration `η` on the whole finite ambient. -/
def glueFull (V : Finset ι) (σ : ↥V → Bool) (η : ι → Bool) :
    ↥(Finset.univ : Finset ι) → Bool :=
  fun a => if ha : a.1 ∈ V then σ ⟨a.1, ha⟩ else η a.1

/-- The cylinder mass of the outside configuration `η` at
volume `V`, for a full-volume mass function `M`: the total
mass of configurations agreeing with `η` outside `V`. -/
noncomputable def cylFull
    (M : (↥(Finset.univ : Finset ι) → Bool) → ℝ)
    (V : Finset ι) (η : ι → Bool) : ℝ :=
  ∑ σ', M (glueFull V σ' η)

/-- **The DLR equation for the bench's specification,**
cross-multiplied kernel form: a full-volume mass function
`M` satisfies it at coupling `J` and field `h` if at every
volume `V`, inside configuration `σ` and outside
configuration `η`, the mass of the glued configuration is
the specification's mass `bcGibbs J h η V σ` times the
cylinder mass of `η`. A predicate on laws — not a
definition of one (K-RESTR-VACUOUS discharged on the face
of the header). -/
def SatisfiesDLR (J : ι → ι → ℝ) (h : ι → ℝ)
    (M : (↥(Finset.univ : Finset ι) → Bool) → ℝ) : Prop :=
  ∀ (V : Finset ι) (σ : ↥V → Bool) (η : ι → Bool),
    M (glueFull V σ η) = bcGibbs J h η V σ * cylFull M V η

/-- **The specification sees only the outside.** At every
coupling `J`, `bcGibbs J h η V` depends on the boundary
configuration `η` only through its values outside `V`:
the boundary term of `bcExponent` sums over the complement
of `V` alone, and the internal and field terms do not
involve `η` at all. -/
theorem bcGibbs_congr_outside (J : ι → ι → ℝ) (h : ι → ℝ)
    {η η' : ι → Bool} (V : Finset ι)
    (hagree : ∀ j : ↥(Finset.univ \ V), η j.1 = η' j.1) :
    bcGibbs J h η V = bcGibbs J h η' V := by
  have hexp : ∀ σ : ↥V → Bool,
      bcExponent J h η V σ = bcExponent J h η' V σ := by
    intro σ
    have hC : (∑ a : ↥V, ∑ j : ↥(Finset.univ \ V),
          J a j * isingSpin (σ a) * isingSpin (η j))
        = ∑ a : ↥V, ∑ j : ↥(Finset.univ \ V),
          J a j * isingSpin (σ a) * isingSpin (η' j) :=
      Finset.sum_congr rfl (fun a _ =>
        Finset.sum_congr rfl (fun j _ => by rw [hagree j]))
    unfold bcExponent
    rw [hC]
  have hweight : ∀ σ : ↥V → Bool,
      bcWeight J h η V σ = bcWeight J h η' V σ := by
    intro σ
    unfold bcWeight
    rw [hexp σ]
  funext σ
  unfold bcGibbs
  rw [hweight σ]
  congr 1
  unfold bcPartition
  exact Finset.sum_congr rfl (fun σ' _ => hweight σ')

/-- **The unity law is a DLR law at zero coupling
(HEADLINE).** The unity law's full-volume masses satisfy
the DLR equation for the bench's own specification at
`J = 0`, for every volume `V`, inside configuration `σ`,
and outside configuration `η`: the conditional law inside
`V` given the outside `η` is exactly `bcGibbs 0 h η V`. -/
theorem unityMarg_satisfiesDLR_zero (h : ι → ℝ) :
    SatisfiesDLR 0 h (unityMarg h Finset.univ) := by
  intro V σ η
  have hglue : ∀ σ' : ↥V → Bool,
      glueFull V σ' η
        = glueCfg (Finset.subset_univ V) σ'
            (fun a : ↥(Finset.univ : Finset ι) => η a.1) := by
    intro σ'
    funext a
    by_cases ha : a.1 ∈ V
    · rw [glueFull, glueCfg, dif_pos ha]
    · rw [glueFull, glueCfg, dif_neg ha]
  have hcyl : cylFull (unityMarg h Finset.univ) V η
      = ∏ a : ↥(Finset.univ \ V), siteMass h a
          (outsideCfg (Finset.subset_univ V)
            (fun a : ↥(Finset.univ : Finset ι) => η a.1) a) := by
    unfold cylFull
    rw [Finset.sum_congr rfl
      (fun σ' _ => by rw [hglue σ'])]
    exact unityMarg_glueCfg_sum h _ _
  rw [hglue σ, unityMarg_glueCfg, hcyl,
    ← unityMarg_eq_bcGibbs h η V σ, unityMarg_eq]

/-- **The conditional law, ratio form (general coupling).**
For any law satisfying the DLR equation at coupling `J`,
wherever the cylinder mass of `η` at `V` is positive, the
conditional mass of `σ` inside `V` given the outside `η`
is exactly the specification's mass `bcGibbs J h η V σ`.
This is the scope's "general implication": a unity law's
finite-volume conditionals are the bench's `bcGibbs` laws,
at the coupling the law satisfies the equation for. -/
theorem satisfiesDLR_conditional (J : ι → ι → ℝ) (h : ι → ℝ)
    {M : (↥(Finset.univ : Finset ι) → Bool) → ℝ}
    (hDLR : SatisfiesDLR J h M) (V : Finset ι)
    (σ : ↥V → Bool) (η : ι → Bool)
    (hcyl : 0 < cylFull M V η) :
    M (glueFull V σ η) / cylFull M V η
      = bcGibbs J h η V σ := by
  rw [hDLR V σ η, mul_div_assoc, div_self hcyl.ne', mul_one]

/-! ## The averaging theorem: marginals of a DLR law -/

/-- Glue an inside configuration `σ` on `V` to an outside
pattern `ξ` on the complement volume `univ ∖ V`. -/
def glueSub (V : Finset ι) (σ : ↥V → Bool)
    (ξ : ↥(Finset.univ \ V) → Bool) :
    ↥(Finset.univ : Finset ι) → Bool :=
  fun a => if ha : a.1 ∈ V then σ ⟨a.1, ha⟩
    else ξ ⟨a.1, Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ a.1, ha⟩⟩

/-- Summing over full configurations splits as a sum over
inside configurations and outside patterns, glued. -/
theorem sum_glueSub (V : Finset ι)
    (F : (↥(Finset.univ : Finset ι) → Bool) → ℝ) :
    ∑ ω, F ω = ∑ σ', ∑ ξ, F (glueSub V σ' ξ) := by
  let e : (↥V → Bool) × (↥(Finset.univ \ V) → Bool)
      → (↥(Finset.univ : Finset ι) → Bool) :=
    fun p => glueSub V p.1 p.2
  have hbij : Function.Bijective e := by
    constructor
    · intro ⟨σ₁, ξ₁⟩ ⟨σ₂, ξ₂⟩ heq
      have hσ : σ₁ = σ₂ := by
        funext a
        have h1 := congrFun heq ⟨a.1, Finset.mem_univ a.1⟩
        have hA : glueSub V σ₁ ξ₁ ⟨a.1, Finset.mem_univ a.1⟩
            = σ₁ a := dif_pos a.2
        have hB : glueSub V σ₂ ξ₂ ⟨a.1, Finset.mem_univ a.1⟩
            = σ₂ a := dif_pos a.2
        change glueSub V σ₁ ξ₁ ⟨a.1, Finset.mem_univ a.1⟩
          = glueSub V σ₂ ξ₂ ⟨a.1, Finset.mem_univ a.1⟩ at h1
        rwa [hA, hB] at h1
      have hξ : ξ₁ = ξ₂ := by
        funext a
        have haV : a.1 ∉ V := (Finset.mem_sdiff.mp a.2).2
        have h1 := congrFun heq ⟨a.1, Finset.mem_univ a.1⟩
        have hA : glueSub V σ₁ ξ₁ ⟨a.1, Finset.mem_univ a.1⟩
            = ξ₁ a := dif_neg haV
        have hB : glueSub V σ₂ ξ₂ ⟨a.1, Finset.mem_univ a.1⟩
            = ξ₂ a := dif_neg haV
        change glueSub V σ₁ ξ₁ ⟨a.1, Finset.mem_univ a.1⟩
          = glueSub V σ₂ ξ₂ ⟨a.1, Finset.mem_univ a.1⟩ at h1
        rwa [hA, hB] at h1
      exact Prod.ext hσ hξ
    · intro ω
      refine ⟨(fun a : ↥V => ω ⟨a.1, Finset.mem_univ a.1⟩,
        fun a : ↥(Finset.univ \ V) =>
          ω ⟨a.1, Finset.mem_univ a.1⟩), ?_⟩
      funext ⟨a, ha⟩
      by_cases haV : a ∈ V
      · show glueSub V (fun a : ↥V => ω ⟨a.1, Finset.mem_univ a.1⟩)
            (fun a : ↥(Finset.univ \ V) => ω ⟨a.1, Finset.mem_univ a.1⟩)
            ⟨a, ha⟩ = ω ⟨a, ha⟩
        exact dif_pos haV
      · show glueSub V (fun a : ↥V => ω ⟨a.1, Finset.mem_univ a.1⟩)
            (fun a : ↥(Finset.univ \ V) => ω ⟨a.1, Finset.mem_univ a.1⟩)
            ⟨a, ha⟩ = ω ⟨a, ha⟩
        exact dif_neg haV
  rw [← Fintype.sum_bijective e hbij (fun p => F (e p)) F
    (fun _ => rfl), Fintype.sum_prod_type]

/-- The cylinder mass of an outside pattern `ξ` at volume
`V`, for a full-volume mass function `M`. -/
noncomputable def cylSub
    (M : (↥(Finset.univ : Finset ι) → Bool) → ℝ)
    (V : Finset ι) (ξ : ↥(Finset.univ \ V) → Bool) : ℝ :=
  ∑ σ', M (glueSub V σ' ξ)

/-- The cylinder weights of any probability law are
nonnegative and sum to `1`: the averaging in
`fvMarg_of_satisfiesDLR` is a genuine average. -/
theorem cylSub_weights
    {M : (↥(Finset.univ : Finset ι) → Bool) → ℝ}
    (hM : FiniteProb M) (V : Finset ι) :
    (∀ ξ, 0 ≤ cylSub M V ξ) ∧ ∑ ξ, cylSub M V ξ = 1 := by
  refine ⟨fun ξ => Finset.sum_nonneg
    (fun σ' _ => hM.nonneg _), ?_⟩
  unfold cylSub
  rw [Finset.sum_comm, ← sum_glueSub V M]
  exact hM.sum_one

/-- Extend an outside pattern `ξ` to a full configuration
by `false` inside `V` — one concrete extension; by
`bcGibbs_congr_outside` the specification does not see the
choice. -/
def extendOutside (V : Finset ι)
    (ξ : ↥(Finset.univ \ V) → Bool) : ι → Bool :=
  fun a => if ha : a ∈ V then false
    else ξ ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩

theorem extendOutside_of_not_mem (V : Finset ι)
    (ξ : ↥(Finset.univ \ V) → Bool) {a : ι} (ha : a ∉ V) :
    extendOutside V ξ a
      = ξ ⟨a, Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ a, ha⟩⟩ :=
  dif_neg ha

/-- `glueFull` at a site inside the window reads the window
pattern. -/
theorem glueFull_of_mem (V : Finset ι) (σ : ↥V → Bool)
    (η : ι → Bool) {a : ↥(Finset.univ : Finset ι)}
    (ha : a.1 ∈ V) : glueFull V σ η a = σ ⟨a.1, ha⟩ :=
  dif_pos ha

/-- `glueFull` at a site outside the window reads the
frozen outside configuration. -/
theorem glueFull_of_not_mem (V : Finset ι) (σ : ↥V → Bool)
    (η : ι → Bool) {a : ↥(Finset.univ : Finset ι)}
    (ha : a.1 ∉ V) : glueFull V σ η a = η a.1 :=
  dif_neg ha

/-- `glueSub` at a site inside the window reads the window
pattern. -/
theorem glueSub_of_mem (V : Finset ι) (σ : ↥V → Bool)
    (ξ : ↥(Finset.univ \ V) → Bool)
    {a : ↥(Finset.univ : Finset ι)} (ha : a.1 ∈ V) :
    glueSub V σ ξ a = σ ⟨a.1, ha⟩ :=
  dif_pos ha

/-- `glueSub` at a site outside the window reads the
outside pattern. -/
theorem glueSub_of_not_mem (V : Finset ι) (σ : ↥V → Bool)
    (ξ : ↥(Finset.univ \ V) → Bool)
    {a : ↥(Finset.univ : Finset ι)} (ha : a.1 ∉ V) :
    glueSub V σ ξ a
      = ξ ⟨a.1, Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ a.1, ha⟩⟩ :=
  dif_neg ha

/-- **Marginals of a DLR law are boundary averages
(general coupling).** Any law satisfying the DLR equation
for the bench's specification at coupling `J` has, at
every volume `V`, its marginal equal to the sum over all
outside patterns `ξ` of the specification's law
`bcGibbs J h η_ξ V` weighted by the law's own cylinder
masses at `ξ`. The cup's law is the average of the
specification over what the water outside is doing — this
is why a DLR law's marginal is a specification only when
the specification does not depend on the outside, which
in-tree happens exactly at zero coupling
(`bcGibbs_zero_eta`), and fails at the proved obstruction
(`bcFamily_Jc_not_consistent`). -/
theorem fvMarg_of_satisfiesDLR (J : ι → ι → ℝ) (h : ι → ℝ)
    {M : (↥(Finset.univ : Finset ι) → Bool) → ℝ}
    (hDLR : SatisfiesDLR J h M) (V : Finset ι)
    (σ : ↥V → Bool) :
    fvMarg (Finset.subset_univ V) M σ
      = ∑ ξ : ↥(Finset.univ \ V) → Bool,
          bcGibbs J h (extendOutside V ξ) V σ
            * cylSub M V ξ := by
  have hrestr : ∀ (σ' : ↥V → Bool)
      (ξ : ↥(Finset.univ \ V) → Bool),
      fvRestrict (Finset.subset_univ V) (glueSub V σ' ξ)
        = σ' := by
    intro σ' ξ
    funext a
    show glueSub V σ' ξ ⟨a.1, Finset.mem_univ a.1⟩ = σ' a
    exact dif_pos a.2
  have hstep1 : fvMarg (Finset.subset_univ V) M σ
      = ∑ ξ, M (glueSub V σ ξ) := by
    unfold fvMarg
    rw [sum_glueSub V
      (fun ω => if fvRestrict (Finset.subset_univ V) ω = σ
        then M ω else 0),
      Finset.sum_congr rfl (fun σ' _ =>
        Finset.sum_congr rfl (fun ξ _ => by
          rw [hrestr σ' ξ])),
      Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ξ _
    rw [Finset.sum_ite_eq' Finset.univ σ
      (fun σ' => M (glueSub V σ' ξ))]
    simp
  have hglue : ∀ (σ' : ↥V → Bool)
      (ξ : ↥(Finset.univ \ V) → Bool),
      glueSub V σ' ξ
        = glueFull V σ' (extendOutside V ξ) := by
    intro σ' ξ
    funext ⟨a, ha⟩
    by_cases haV : a ∈ V
    · show glueSub V σ' ξ ⟨a, ha⟩
        = glueFull V σ' (extendOutside V ξ) ⟨a, ha⟩
      rw [glueSub_of_mem V σ' ξ haV,
        glueFull_of_mem V σ' (extendOutside V ξ) haV]
    · show glueSub V σ' ξ ⟨a, ha⟩
        = glueFull V σ' (extendOutside V ξ) ⟨a, ha⟩
      rw [glueSub_of_not_mem V σ' ξ haV,
        glueFull_of_not_mem V σ' (extendOutside V ξ) haV,
        extendOutside_of_not_mem V ξ haV]
  rw [hstep1]
  apply Finset.sum_congr rfl
  intro ξ _
  rw [hglue σ ξ, hDLR V σ (extendOutside V ξ)]
  congr 1
  unfold cylSub cylFull
  exact Finset.sum_congr rfl
    (fun σ' _ => by rw [hglue σ' ξ])

/-- **The average collapses at zero coupling.** The unity
law's own full-volume marginal at `V` — computed by the
finite-sum marginal `fvMarg` — is `bcGibbs 0 h η V`
itself, for every `η`: the averaging theorem applied to
the DLR law of `unityMarg_satisfiesDLR_zero`, with every
averaged term equal by `bcGibbs_zero_eta` and the weights
summing to `1`. -/
theorem unityMarg_univ_fvMarg (h : ι → ℝ) (η : ι → Bool)
    (V : Finset ι) (σ : ↥V → Bool) :
    fvMarg (Finset.subset_univ V) (unityMarg h Finset.univ) σ
      = bcGibbs 0 h η V σ := by
  rw [fvMarg_of_satisfiesDLR 0 h
    (unityMarg_satisfiesDLR_zero h) V σ]
  have hbc : ∀ ξ : ↥(Finset.univ \ V) → Bool,
      bcGibbs 0 h (extendOutside V ξ) V σ
        = bcGibbs 0 h η V σ :=
    fun ξ => congrFun
      (bcGibbs_zero_eta h (extendOutside V ξ) η V) σ
  rw [Finset.sum_congr rfl (fun ξ _ => by rw [hbc ξ]),
    ← Finset.mul_sum,
    (cylSub_weights (unityMarg_prob h Finset.univ) V).2,
    mul_one]

end FiniteAmbientDLR

end ThetLogos
