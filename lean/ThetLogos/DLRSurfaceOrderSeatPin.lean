import ThetLogos.GibbsProjectiveFamilySeatPin

/-!
# ThetLogos.DLRSurfaceOrderSeatPin

**The DLR specification formulation, finite volumes only.**
`GibbsProjectiveFamilySeatPin` proved that the naive family
of finite-volume Gibbs laws with one *frozen* boundary
condition `η` is projectively consistent at zero coupling and
**not** consistent at nonzero coupling, and named the honest
repair: a DLR / specification formulation. This pin builds
exactly that repair, at finite volume, and no further.

**The specification.** Ambient finite site type `ι`
(`Fintype`, `DecidableEq`), couplings `J : ι → ι → ℝ`, field
`h : ι → ℝ`. For a volume `V : Finset ι`, an interior
configuration `σ : ↥V → Bool`, and an *exterior*
configuration `ξ : {a // a ∉ V} → Bool` — a configuration on
the complement only, not a frozen full configuration — the
specification exponent is

  `specExponent J h V ξ σ`
  `= (1/2) ∑_{a,j ∈ V} J a j · s(σa) s(σj)`   (internal pairs)
  `+ ∑_{a ∈ V} h a · s(σa)`                    (field)
  `+ ∑_{a ∈ V} ∑_{j ∉ V} J a j · s(σa) s(ξj)`  (surface pairs),

and `specKernel J h V ξ` is the normalised law
`exp(specExponent) / specPartition` on `↥V → Bool`: the
Gibbs kernel of the volume given its exterior. The surface
term is the whole point: the kernel is a function of the
exterior configuration, evaluated afresh at each exterior,
not a single frozen boundary condition.

**What is proved.**

* *Kernels from the Gibbs exponent.* `specKernel` is a
  probability law at every volume and exterior
  (`specKernel_prob`), strictly positive, and is a ratio of
  Gibbs weights (`specKernel_eq_exp_div`). The exterior acts
  on the volume exactly as an extra field: with the
  effective field `specEffField J h V ξ a = h a + ∑_{j∉V}
  J a j · s(ξj)`, the specification kernel *is* the exact
  finite Gibbs law of the volume for the restricted
  couplings and the effective field
  (`specKernel_eq_gibbs_effField`). In particular it is a
  single-site DLR law inside its own volume
  (`specKernel_isDLR`).
* *DLR equation, iff form.* Glue interior and exterior
  configurations (`specGlue`), split the ambient Gibbs
  exponent along the volume boundary
  (`dlrExponent_glue_split`: ambient exponent = specification
  exponent + exterior exponent, the two surface crossings
  cancelling by symmetry of `J`). Hence the ambient Gibbs law
  satisfies the DLR conditional identity at **every** volume:
  its mass at a glued configuration is its exterior mass
  times the specification kernel (`gibbs_dlrCondAt`). For a
  general law `μ`, invariance under the specification
  resampling at `V` (`specResample`) holds **iff** `μ`
  satisfies that same conditional identity at `V`
  (`specResample_eq_iff_dlrCondAt`) — the DLR equation is
  exactly resampling invariance, in both directions.
  Resampling preserves the exterior mass
  (`specOutsideMass_resample`), and at the full volume the
  DLR condition collapses to `μ = dlrGibbs`
  (`dlrCondAt_univ_iff`).
* *Consistency with the projective picture.* The projective
  marginal of a DLR law to a volume is the exterior mixture
  of its specification kernels (`margIn_of_dlrCondAt`):
  marginalising a DLR law averages the kernel over the law's
  own exterior distribution — it does **not** freeze the
  exterior. Specification consistency holds in conditional
  form: a specification kernel, read as a law on its volume,
  itself satisfies the DLR identity at every subvolume for
  the subvolume specification (`specKernel_dlrCondAt`), the
  finite `γ_V γ_W = γ_V` content.
* *Kills (proved).*
  - **Frozen-family misuse is killed.** Reading the
    specification kernels with one frozen boundary condition
    as a projective family of laws is false at nonzero
    coupling: the concrete two-site family of
    `GibbsProjectiveFamilySeatPin` is not `FVConsistent`
    (`kill_frozen_boundary_family`, restated). The
    specification formulation is the repair precisely
    because the kernel is re-evaluated at the actual
    exterior of each configuration, never frozen once for
    all volumes.
  - **The boundary cannot be dropped.** On `Fin 2`, volume
    `{0}`, coupling `Jc`, the specification kernel at the
    all-`true` exterior differs from the kernel at the
    all-`false` exterior (`kill_spec_depends_on_exterior`):
    any formulation that discards the exterior, or replaces
    it by a volume-independent law, is killed by the same
    two-site computation.

**Frontier / not claimed:** any specification or kernel on
an infinite configuration space; infinite-volume DLR
equations; existence of DLR states beyond the finite Gibbs
law exhibited here; thermodynamic or continuum limits;
phase transitions; Yang–Mills; Clay. Finite volumes, one
specification, its DLR equation in iff form, and two kills —
that is the whole face.

**Grade: NO CLAIM · dials 1/4, move 0.**
-/

namespace ThetLogos

section Specification

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The specification kernel -/

/-- Couplings restricted to a volume. -/
def specVolJ (J : ι → ι → ℝ) (V : Finset ι) : ↥V → ↥V → ℝ :=
  fun a b => J a.1 b.1

/-- The effective field the exterior `ξ` exerts on the
volume `V`: the ambient field plus the surface field of the
exterior spins. -/
noncomputable def specEffField (J : ι → ι → ℝ) (h : ι → ℝ)
    (V : Finset ι) (ξ : {a // a ∉ V} → Bool) (a : ↥V) : ℝ :=
  h a + ∑ j : {a // a ∉ V}, J a j * isingSpin (ξ j)

/-- **Specification exponent:** internal pairs with the
`(1/2)` double-count factor, field, and surface pairs from
the volume to its exterior `ξ`. -/
noncomputable def specExponent (J : ι → ι → ℝ) (h : ι → ℝ)
    (V : Finset ι) (ξ : {a // a ∉ V} → Bool)
    (σ : ↥V → Bool) : ℝ :=
  (1 / 2) * ∑ a : ↥V, ∑ j : ↥V,
      J a j * isingSpin (σ a) * isingSpin (σ j)
    + ∑ a : ↥V, h a * isingSpin (σ a)
    + ∑ a : ↥V, ∑ j : {a // a ∉ V},
        J a j * isingSpin (σ a) * isingSpin (ξ j)

/-- Exterior exponent: the part of the ambient Gibbs
exponent living entirely outside `V`. -/
noncomputable def specExtExponent (J : ι → ι → ℝ) (h : ι → ℝ)
    (V : Finset ι) (ξ : {a // a ∉ V} → Bool) : ℝ :=
  (1 / 2) * ∑ a : {a // a ∉ V}, ∑ j : {a // a ∉ V},
      J a j * isingSpin (ξ a) * isingSpin (ξ j)
    + ∑ a : {a // a ∉ V}, h a * isingSpin (ξ a)

/-- Boltzmann weight of the specification kernel. -/
noncomputable def specWeight (J : ι → ι → ℝ) (h : ι → ℝ)
    (V : Finset ι) (ξ : {a // a ∉ V} → Bool)
    (σ : ↥V → Bool) : ℝ :=
  Real.exp (specExponent J h V ξ σ)

/-- Partition function of the specification kernel. -/
noncomputable def specPartition (J : ι → ι → ℝ) (h : ι → ℝ)
    (V : Finset ι) (ξ : {a // a ∉ V} → Bool) : ℝ :=
  ∑ σ, specWeight J h V ξ σ

/-- **The specification kernel** of the volume `V` given the
exterior `ξ`: the normalised Gibbs law of the volume with
surface coupling to `ξ`. -/
noncomputable def specKernel (J : ι → ι → ℝ) (h : ι → ℝ)
    (V : Finset ι) (ξ : {a // a ∉ V} → Bool)
    (σ : ↥V → Bool) : ℝ :=
  specWeight J h V ξ σ / specPartition J h V ξ

theorem specPartition_pos (J : ι → ι → ℝ) (h : ι → ℝ)
    (V : Finset ι) (ξ : {a // a ∉ V} → Bool) :
    0 < specPartition J h V ξ := by
  unfold specPartition specWeight
  apply Finset.sum_pos (fun σ _ => Real.exp_pos _)
  exact ⟨fun _ => false, Finset.mem_univ _⟩

theorem specKernel_pos (J : ι → ι → ℝ) (h : ι → ℝ)
    (V : Finset ι) (ξ : {a // a ∉ V} → Bool)
    (σ : ↥V → Bool) :
    0 < specKernel J h V ξ σ :=
  div_pos (Real.exp_pos _) (specPartition_pos J h V ξ)

/-- Every specification kernel is a probability law, at
every volume and every exterior. -/
theorem specKernel_prob (J : ι → ι → ℝ) (h : ι → ℝ)
    (V : Finset ι) (ξ : {a // a ∉ V} → Bool) :
    FiniteProb (specKernel J h V ξ) where
  nonneg σ := (specKernel_pos J h V ξ σ).le
  sum_one := by
    unfold specKernel
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt (specPartition_pos J h V ξ))

/-- The kernel is a ratio of Gibbs weights: the ratio of the
kernel at two interior configurations is the exponential of
the difference of their specification exponents. -/
theorem specKernel_div (J : ι → ι → ℝ) (h : ι → ℝ)
    (V : Finset ι) (ξ : {a // a ∉ V} → Bool)
    (σ τ : ↥V → Bool) :
    specKernel J h V ξ σ / specKernel J h V ξ τ
      = Real.exp (specExponent J h V ξ σ
          - specExponent J h V ξ τ) := by
  have hP : specPartition J h V ξ ≠ 0 :=
    ne_of_gt (specPartition_pos J h V ξ)
  have hstep : specKernel J h V ξ σ / specKernel J h V ξ τ
      = Real.exp (specExponent J h V ξ σ)
        / Real.exp (specExponent J h V ξ τ) := by
    unfold specKernel specWeight
    field_simp
  rw [hstep, ← Real.exp_sub]

/-! ## The exterior is an effective field -/

/-- **The specification exponent is a Gibbs exponent on the
volume**, for the restricted couplings and the effective
field exerted by the exterior: the surface term is exactly
the field term of `specEffField`. -/
theorem specExponent_eq_dlrExponent (J : ι → ι → ℝ)
    (h : ι → ℝ) (V : Finset ι) (ξ : {a // a ∉ V} → Bool)
    (σ : ↥V → Bool) :
    specExponent J h V ξ σ
      = dlrExponent (specVolJ J V) (specEffField J h V ξ) σ := by
  have hfield : (∑ a : ↥V, specEffField J h V ξ a
        * isingSpin (σ a))
      = (∑ a : ↥V, h a * isingSpin (σ a))
        + ∑ a : ↥V, ∑ j : {a // a ∉ V},
            J a j * isingSpin (σ a) * isingSpin (ξ j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    unfold specEffField
    rw [add_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold specExponent dlrExponent specVolJ
  rw [hfield]
  ring

/-- **The specification kernel is the exact finite Gibbs
law of its volume**, for the restricted couplings and the
effective field of the exterior. -/
theorem specKernel_eq_gibbs_effField (J : ι → ι → ℝ)
    (h : ι → ℝ) (V : Finset ι) (ξ : {a // a ∉ V} → Bool) :
    specKernel J h V ξ
      = dlrGibbs (specVolJ J V) (specEffField J h V ξ) := by
  funext σ
  have hW : ∀ τ : ↥V → Bool, specWeight J h V ξ τ
      = dlrGibbsWeight (specVolJ J V) (specEffField J h V ξ) τ := by
    intro τ
    unfold specWeight dlrGibbsWeight
    rw [specExponent_eq_dlrExponent]
  unfold specKernel dlrGibbs
  rw [hW σ]
  congr 1
  unfold specPartition dlrPartition
  exact Finset.sum_congr rfl (fun τ _ => hW τ)

/-- The specification kernel is a single-site DLR law
inside its own volume, for the volume's own single-site
specification built from the restricted couplings and the
effective field. -/
theorem specKernel_isDLR (J : ι → ι → ℝ)
    (hsymm : ∀ a j, J a j = J j a) (hdiag : ∀ a, J a a = 0)
    (h : ι → ℝ) (V : Finset ι) [Nonempty ↥V]
    (ξ : {a // a ∉ V} → Bool) :
    IsDLR (specVolJ J V) (specEffField J h V ξ)
      (specKernel J h V ξ) := by
  rw [specKernel_eq_gibbs_effField]
  apply dlrGibbs_isDLR
  · intro a j
    exact hsymm a.1 j.1
  · intro a
    exact hdiag a.1

end Specification

section Glue

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Gluing interior and exterior configurations -/

/-- Glue an interior configuration `σ` on `V` and an exterior
configuration `ξ` on the complement into one ambient
configuration. -/
def specGlue (V : Finset ι) (σ : ↥V → Bool)
    (ξ : {a // a ∉ V} → Bool) : ι → Bool :=
  fun a => if h : a ∈ V then σ ⟨a, h⟩ else ξ ⟨a, h⟩

/-- Restriction of an ambient configuration to the volume. -/
def specRestrictIn (V : Finset ι) (x : ι → Bool) : ↥V → Bool :=
  fun a => x a.1

/-- Restriction of an ambient configuration to the
exterior. -/
def specRestrictOut (V : Finset ι) (x : ι → Bool) :
    {a // a ∉ V} → Bool :=
  fun a => x a.1

theorem specGlue_apply_mem (V : Finset ι) (σ : ↥V → Bool)
    (ξ : {a // a ∉ V} → Bool) {a : ι} (ha : a ∈ V) :
    specGlue V σ ξ a = σ ⟨a, ha⟩ :=
  dif_pos ha

theorem specGlue_apply_not_mem (V : Finset ι) (σ : ↥V → Bool)
    (ξ : {a // a ∉ V} → Bool) {a : ι} (ha : a ∉ V) :
    specGlue V σ ξ a = ξ ⟨a, ha⟩ :=
  dif_neg ha

theorem specRestrictIn_glue (V : Finset ι) (σ : ↥V → Bool)
    (ξ : {a // a ∉ V} → Bool) :
    specRestrictIn V (specGlue V σ ξ) = σ := by
  funext ⟨a, ha⟩
  exact specGlue_apply_mem V σ ξ ha

theorem specRestrictOut_glue (V : Finset ι) (σ : ↥V → Bool)
    (ξ : {a // a ∉ V} → Bool) :
    specRestrictOut V (specGlue V σ ξ) = ξ := by
  funext ⟨a, ha⟩
  exact specGlue_apply_not_mem V σ ξ ha

theorem specGlue_restrict (V : Finset ι) (x : ι → Bool) :
    specGlue V (specRestrictIn V x) (specRestrictOut V x)
      = x := by
  funext a
  by_cases ha : a ∈ V
  · rw [specGlue_apply_mem V _ _ ha]
    rfl
  · rw [specGlue_apply_not_mem V _ _ ha]
    rfl

/-- Gluing is a bijection between interior/exterior pairs
and ambient configurations. -/
def specGlueEquiv (V : Finset ι) :
    (↥V → Bool) × ({a // a ∉ V} → Bool) ≃ (ι → Bool) where
  toFun p := specGlue V p.1 p.2
  invFun x := (specRestrictIn V x, specRestrictOut V x)
  left_inv p := by
    obtain ⟨σ, ξ⟩ := p
    simp only [Prod.mk.injEq]
    exact ⟨specRestrictIn_glue V σ ξ, specRestrictOut_glue V σ ξ⟩
  right_inv x := specGlue_restrict V x

/-- Summing over ambient configurations splits as a sum over
interior configurations and exterior configurations. -/
theorem sum_specGlue_split (V : Finset ι)
    (F : (ι → Bool) → ℝ) :
    ∑ x, F x = ∑ σ, ∑ ξ, F (specGlue V σ ξ) := by
  have h1 : ∑ p : (↥V → Bool) × ({a // a ∉ V} → Bool),
        F (specGlueEquiv V p) = ∑ x, F x :=
    (specGlueEquiv V).sum_comp F
  rw [← h1, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro ξ _
  rfl

/-- Summing over ambient configurations splits as a sum over
exterior configurations and interior configurations. -/
theorem sum_specGlue_split' (V : Finset ι)
    (F : (ι → Bool) → ℝ) :
    ∑ x, F x = ∑ ξ, ∑ σ, F (specGlue V σ ξ) := by
  rw [sum_specGlue_split, Finset.sum_comm]

/-! ## The exponent splits along the surface -/

/-- Spin of a glued configuration at an interior subtype
point is the interior spin; at an exterior subtype point,
the exterior spin. -/
theorem isingSpin_glue_in (V : Finset ι) (σ : ↥V → Bool)
    (ξ : {a // a ∉ V} → Bool) (a : ↥V) :
    isingSpin (specGlue V σ ξ a.1) = isingSpin (σ a) :=
  congrArg isingSpin (specGlue_apply_mem V σ ξ a.2)

theorem isingSpin_glue_out (V : Finset ι) (σ : ↥V → Bool)
    (ξ : {a // a ∉ V} → Bool) (a : {a // a ∉ V}) :
    isingSpin (specGlue V σ ξ a.1) = isingSpin (ξ a) :=
  congrArg isingSpin (specGlue_apply_not_mem V σ ξ a.2)

/-- **Exponent splitting along the surface.** For symmetric
`J`, the ambient Gibbs exponent of a glued configuration is
the specification exponent of the interior plus the exterior
exponent: the two surface crossings (interior→exterior and
exterior→interior) are equal by symmetry and the `(1/2)`
factor counts them once, exactly as the specification's
surface term does. No diagonal hypothesis is needed: the
diagonal lives inside the two blocks. -/
theorem dlrExponent_glue_split (J : ι → ι → ℝ)
    (hsymm : ∀ a j, J a j = J j a)
    (h : ι → ℝ) (V : Finset ι)
    (σ : ↥V → Bool) (ξ : {a // a ∉ V} → Bool) :
    dlrExponent J h (specGlue V σ ξ)
      = specExponent J h V ξ σ + specExtExponent J h V ξ := by
  classical
  have hin : ∀ (s : Finset ι) (f : ι → ℝ),
      (∑ a : ↥s, f a.1) = ∑ a ∈ s, f a := by
    intro s f
    rw [Finset.sum_coe_sort_eq_attach, Finset.sum_attach]
  have hout : ∀ f : ι → ℝ, (∑ a : {a // a ∉ V}, f a.1)
      = ∑ a ∈ Finset.univ \ V, f a := by
    intro f
    have hequiv : (∑ a : {a // a ∉ V}, f a.1)
        = ∑ a : ↥(Finset.univ \ V), f a.1 :=
      ((⟨fun a : {a // a ∉ V} =>
          ⟨a.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, a.2⟩⟩,
        fun a : ↥(Finset.univ \ V) =>
          ⟨a.1, (Finset.mem_sdiff.mp a.2).2⟩,
        fun a => Subtype.ext rfl, fun a => Subtype.ext rfl⟩ :
        {a // a ∉ V} ≃ ↥(Finset.univ \ V)).symm.sum_comp
        (fun a : {a // a ∉ V} => f a.1)).symm
    rw [hequiv, hin]
  have hsplit : ∀ (f : ι → ℝ),
      (∑ a, f a)
        = (∑ a : ↥V, f a.1) + ∑ a : {a // a ∉ V}, f a.1 := by
    intro f
    rw [hin V, hout]
    exact (Finset.sum_add_sum_compl V f).symm
  -- The interior block of the quadratic form.
  have hblockIn : (∑ a : ↥V, ∑ j, J a.1 j
        * isingSpin (specGlue V σ ξ a.1) * isingSpin (specGlue V σ ξ j))
      = (∑ a : ↥V, ∑ j : ↥V, J a j * isingSpin (σ a) * isingSpin (σ j))
        + ∑ a : ↥V, ∑ j : {a // a ∉ V},
            J a j * isingSpin (σ a) * isingSpin (ξ j) := by
    rw [Finset.sum_congr rfl (fun a _ =>
      hsplit (fun j => J a.1 j * isingSpin (specGlue V σ ξ a.1)
        * isingSpin (specGlue V σ ξ j))), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      rw [isingSpin_glue_in, isingSpin_glue_in]
    · apply Finset.sum_congr rfl
      intro j _
      rw [isingSpin_glue_in, isingSpin_glue_out]
  -- The exterior block of the quadratic form.
  have hblockOut : (∑ a : {a // a ∉ V}, ∑ j, J a.1 j
        * isingSpin (specGlue V σ ξ a.1) * isingSpin (specGlue V σ ξ j))
      = (∑ a : {a // a ∉ V}, ∑ j : ↥V,
            J a j * isingSpin (ξ a) * isingSpin (σ j))
        + ∑ a : {a // a ∉ V}, ∑ j : {a // a ∉ V},
            J a j * isingSpin (ξ a) * isingSpin (ξ j) := by
    rw [Finset.sum_congr rfl (fun a _ =>
      hsplit (fun j => J a.1 j * isingSpin (specGlue V σ ξ a.1)
        * isingSpin (specGlue V σ ξ j))), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      rw [isingSpin_glue_out, isingSpin_glue_in]
    · apply Finset.sum_congr rfl
      intro j _
      rw [isingSpin_glue_out, isingSpin_glue_out]
  have hQ : (∑ a, ∑ j, J a j
        * isingSpin (specGlue V σ ξ a) * isingSpin (specGlue V σ ξ j))
      = (∑ a : ↥V, ∑ j : ↥V, J a j * isingSpin (σ a) * isingSpin (σ j))
        + (∑ a : ↥V, ∑ j : {a // a ∉ V},
            J a j * isingSpin (σ a) * isingSpin (ξ j))
        + (∑ a : {a // a ∉ V}, ∑ j : ↥V,
            J a j * isingSpin (ξ a) * isingSpin (σ j))
        + (∑ a : {a // a ∉ V}, ∑ j : {a // a ∉ V},
            J a j * isingSpin (ξ a) * isingSpin (ξ j)) := by
    rw [hsplit (fun a => ∑ j, J a j * isingSpin (specGlue V σ ξ a)
      * isingSpin (specGlue V σ ξ j)), hblockIn, hblockOut]
    ring
  have hL : (∑ a, h a * isingSpin (specGlue V σ ξ a))
      = (∑ a : ↥V, h a * isingSpin (σ a))
        + ∑ a : {a // a ∉ V}, h a * isingSpin (ξ a) := by
    rw [hsplit (fun a => h a * isingSpin (specGlue V σ ξ a))]
    congr 1
    · apply Finset.sum_congr rfl
      intro a _
      rw [isingSpin_glue_in]
    · apply Finset.sum_congr rfl
      intro a _
      rw [isingSpin_glue_out]
  -- The two surface crossings agree, by symmetry of `J`.
  have hcross : (∑ a : {a // a ∉ V}, ∑ j : ↥V,
        J a j * isingSpin (ξ a) * isingSpin (σ j))
      = ∑ a : ↥V, ∑ j : {a // a ∉ V},
          J a j * isingSpin (σ a) * isingSpin (ξ j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro j _
    rw [hsymm j.1 a.1]
    ring
  unfold dlrExponent specExponent specExtExponent
  rw [hQ, hL, hcross]
  ring

end Glue

section DLREquation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The DLR equation at a volume -/

/-- Exterior mass of a law `μ`: the total mass of all
ambient configurations with the given exterior. -/
def specOutsideMass (μ : (ι → Bool) → ℝ) (V : Finset ι)
    (ξ : {a // a ∉ V} → Bool) : ℝ :=
  ∑ σ, μ (specGlue V σ ξ)

/-- **DLR conditional identity at a volume `V`:** the mass
of a glued configuration is its exterior mass times the
specification kernel of its interior given its exterior.
This is the finite DLR equation for the specification
`(J, h)` at the single volume `V`. -/
def DLRCondAt (J : ι → ι → ℝ) (h : ι → ℝ)
    (μ : (ι → Bool) → ℝ) (V : Finset ι) : Prop :=
  ∀ (σ : ↥V → Bool) (ξ : {a // a ∉ V} → Bool),
    μ (specGlue V σ ξ)
      = specOutsideMass μ V ξ * specKernel J h V ξ σ

theorem specOutsideMass_nonneg {μ : (ι → Bool) → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (V : Finset ι)
    (ξ : {a // a ∉ V} → Bool) :
    0 ≤ specOutsideMass μ V ξ :=
  Finset.sum_nonneg (fun σ _ => hμ _)

/-- The exterior masses of a probability law sum to `1`:
they are the law of the exterior. -/
theorem sum_specOutsideMass {μ : (ι → Bool) → ℝ}
    (hμ : ∑ x, μ x = 1) (V : Finset ι) :
    ∑ ξ, specOutsideMass μ V ξ = 1 := by
  unfold specOutsideMass
  rw [← sum_specGlue_split' V μ]
  exact hμ

/-- **The ambient Gibbs law satisfies the DLR equation at
every volume.** Its glued mass factors as exterior mass
times specification kernel, by the exponent splitting
`dlrExponent_glue_split`. -/
theorem gibbs_dlrCondAt (J : ι → ι → ℝ)
    (hsymm : ∀ a j, J a j = J j a) (hdiag : ∀ a, J a a = 0)
    (h : ι → ℝ) (V : Finset ι) [Nonempty ι] :
    DLRCondAt J h (dlrGibbs J h) V := by
  intro σ ξ
  have hZ : dlrPartition J h ≠ 0 := ne_of_gt dlrPartition_pos
  have hP : specPartition J h V ξ ≠ 0 :=
    ne_of_gt (specPartition_pos J h V ξ)
  have hw : ∀ τ : ↥V → Bool,
      dlrGibbsWeight J h (specGlue V τ ξ)
        = specWeight J h V ξ τ
          * Real.exp (specExtExponent J h V ξ) := by
    intro τ
    unfold dlrGibbsWeight specWeight
    rw [dlrExponent_glue_split J hsymm h V τ ξ, Real.exp_add]
  have hmass : specOutsideMass (dlrGibbs J h) V ξ
      = Real.exp (specExtExponent J h V ξ) * specPartition J h V ξ
          / dlrPartition J h := by
    unfold specOutsideMass dlrGibbs
    simp only [hw]
    rw [← Finset.sum_div]
    unfold specPartition
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro τ _
    ring
  calc dlrGibbs J h (specGlue V σ ξ)
      = specWeight J h V ξ σ * Real.exp (specExtExponent J h V ξ)
          / dlrPartition J h := by
        unfold dlrGibbs
        rw [hw σ]
    _ = specOutsideMass (dlrGibbs J h) V ξ
          * specKernel J h V ξ σ := by
        rw [hmass]
        unfold specKernel
        field_simp

/-! ## Resampling and the iff form of the DLR equation -/

/-- **Specification resampling at `V`:** keep the exterior of
a configuration, redraw its interior from the specification
kernel at that exterior. -/
noncomputable def specResample (J : ι → ι → ℝ) (h : ι → ℝ)
    (V : Finset ι) (μ : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  specOutsideMass μ V (specRestrictOut V x)
    * specKernel J h V (specRestrictOut V x) (specRestrictIn V x)

theorem specResample_glue (J : ι → ι → ℝ) (h : ι → ℝ)
    (V : Finset ι) (μ : (ι → Bool) → ℝ) (σ : ↥V → Bool)
    (ξ : {a // a ∉ V} → Bool) :
    specResample J h V μ (specGlue V σ ξ)
      = specOutsideMass μ V ξ * specKernel J h V ξ σ := by
  unfold specResample
  rw [specRestrictOut_glue, specRestrictIn_glue]

/-- Resampling at `V` preserves the exterior mass exactly:
the resampled law has the same exterior distribution as the
original law. -/
theorem specOutsideMass_resample (J : ι → ι → ℝ) (h : ι → ℝ)
    (V : Finset ι) (μ : (ι → Bool) → ℝ)
    (ξ : {a // a ∉ V} → Bool) :
    specOutsideMass (specResample J h V μ) V ξ
      = specOutsideMass μ V ξ := by
  unfold specOutsideMass
  rw [Finset.sum_congr rfl
    (fun σ _ => specResample_glue J h V μ σ ξ),
    ← Finset.mul_sum, (specKernel_prob J h V ξ).sum_one, mul_one]
  rfl

/-- **DLR equation iff resampling invariance.** A law `μ`
is invariant under specification resampling at `V` if and
only if it satisfies the DLR conditional identity at `V`.
Both directions are proved; neither is a definition. -/
theorem specResample_eq_iff_dlrCondAt (J : ι → ι → ℝ)
    (h : ι → ℝ) (V : Finset ι) (μ : (ι → Bool) → ℝ) :
    specResample J h V μ = μ ↔ DLRCondAt J h μ V := by
  constructor
  · intro hres σ ξ
    have h1 := congrFun hres (specGlue V σ ξ)
    rw [specResample_glue] at h1
    exact h1.symm
  · intro hdlr
    funext x
    calc specResample J h V μ x
        = specResample J h V μ (specGlue V (specRestrictIn V x)
            (specRestrictOut V x)) := by
          rw [specGlue_restrict]
      _ = specOutsideMass μ V (specRestrictOut V x)
            * specKernel J h V (specRestrictOut V x)
              (specRestrictIn V x) :=
          specResample_glue J h V μ _ _
      _ = μ (specGlue V (specRestrictIn V x)
            (specRestrictOut V x)) := (hdlr _ _).symm
      _ = μ x := by rw [specGlue_restrict]

/-- The ambient Gibbs law is invariant under specification
resampling at every volume. -/
theorem gibbs_specResample (J : ι → ι → ℝ)
    (hsymm : ∀ a j, J a j = J j a) (hdiag : ∀ a, J a a = 0)
    (h : ι → ℝ) (V : Finset ι) [Nonempty ι] :
    specResample J h V (dlrGibbs J h) = dlrGibbs J h :=
  (specResample_eq_iff_dlrCondAt J h V _).mpr
    (gibbs_dlrCondAt J hsymm hdiag h V)

/-- Resampling a probability law at a volume gives a
probability law: nonnegativity from the kernel, total mass
from preservation of the exterior masses. -/
theorem specResample_prob (J : ι → ι → ℝ) (h : ι → ℝ)
    (V : Finset ι) {μ : (ι → Bool) → ℝ} (hμ : DLRDist μ) :
    DLRDist (specResample J h V μ) where
  nonneg x :=
    mul_nonneg (specOutsideMass_nonneg hμ.nonneg V _)
      ((specKernel_prob J h V _).nonneg _)
  sum_one := by
    have h1 : ∑ x, specResample J h V μ x
        = ∑ ξ, ∑ σ, specResample J h V μ (specGlue V σ ξ) :=
      sum_specGlue_split' V _
    rw [h1]
    show ∑ ξ, specOutsideMass (specResample J h V μ) V ξ = 1
    rw [Finset.sum_congr rfl
      (fun ξ _ => specOutsideMass_resample J h V μ ξ)]
    exact sum_specOutsideMass hμ.sum_one V

/-! ## Consistency with the projective picture -/

/-- Projective marginal of a law to a volume: total mass of
all ambient configurations restricting to the given interior
configuration — a finite sum over exteriors. -/
def specMargIn (μ : (ι → Bool) → ℝ) (V : Finset ι)
    (σ : ↥V → Bool) : ℝ :=
  ∑ ξ, μ (specGlue V σ ξ)

/-- The projective marginal of a probability law is a
probability law. -/
theorem specMargIn_prob (V : Finset ι) {μ : (ι → Bool) → ℝ}
    (hμ : DLRDist μ) : FiniteProb (specMargIn μ V) where
  nonneg σ := Finset.sum_nonneg (fun ξ _ => hμ.nonneg _)
  sum_one := by
    unfold specMargIn
    rw [Finset.sum_comm, ← sum_specGlue_split' V μ]
    exact hμ.sum_one

/-- **Projective marginal of a DLR law = exterior mixture of
specification kernels.** Marginalising a law satisfying the
DLR identity at `V` down to `V` averages the specification
kernel over the law's own exterior distribution. The
exterior is averaged, never frozen — this identity is the
exact consistency between the DLR formulation and the
projective picture, and its frozen-boundary analogue is
false (see the kills). -/
theorem margIn_of_dlrCondAt (J : ι → ι → ℝ) (h : ι → ℝ)
    (V : Finset ι) {μ : (ι → Bool) → ℝ}
    (hμ : DLRCondAt J h μ V) (σ : ↥V → Bool) :
    specMargIn μ V σ
      = ∑ ξ, specOutsideMass μ V ξ * specKernel J h V ξ σ :=
  Finset.sum_congr rfl (fun ξ _ => hμ σ ξ)

/-- **Specification consistency (conditional form).** A
specification kernel, read as a law on its own volume,
satisfies the DLR identity at every subvolume, for the
subvolume specification built from the restricted couplings
and the effective field. This is the finite content of
`γ_V γ_W = γ_V`: resampling a subvolume inside a
specification sample, with the subvolume specification
evaluated at the sample's own remainder, changes nothing. -/
theorem specKernel_dlrCondAt (J : ι → ι → ℝ)
    (hsymm : ∀ a j, J a j = J j a) (hdiag : ∀ a, J a a = 0)
    (h : ι → ℝ) (V : Finset ι) [Nonempty ↥V]
    (ξ : {a // a ∉ V} → Bool) (W : Finset ↥V) :
    DLRCondAt (specVolJ J V) (specEffField J h V ξ)
      (specKernel J h V ξ) W := by
  have h1 := gibbs_dlrCondAt (specVolJ J V)
    (fun a j => hsymm a.1 j.1) (fun a => hdiag a.1)
    (specEffField J h V ξ) W
  rwa [← specKernel_eq_gibbs_effField] at h1

/-! ## The full-volume collapse -/

/-- At the full volume, gluing does not see the exterior:
the exterior type is empty, so any two exteriors glue the
same way. -/
theorem specGlue_univ_ext (σ : ↥(Finset.univ : Finset ι) → Bool)
    (ξ ξ' : {a // a ∉ (Finset.univ : Finset ι)} → Bool) :
    specGlue Finset.univ σ ξ = specGlue Finset.univ σ ξ' := by
  funext a
  rw [specGlue_apply_mem _ σ ξ (Finset.mem_univ a),
    specGlue_apply_mem _ σ ξ' (Finset.mem_univ a)]

/-- At the full volume the specification exponent is the
ambient exponent of the glued configuration: the surface
sum ranges over the empty exterior. -/
theorem specExponent_univ (J : ι → ι → ℝ) (h : ι → ℝ)
    (ξ : {a // a ∉ (Finset.univ : Finset ι)} → Bool)
    (σ : ↥(Finset.univ : Finset ι) → Bool) :
    specExponent J h Finset.univ ξ σ
      = dlrExponent J h (specGlue Finset.univ σ ξ) := by
  have hcross : (∑ a : ↥(Finset.univ : Finset ι),
      ∑ j : {a // a ∉ (Finset.univ : Finset ι)},
        J a j * isingSpin (σ a) * isingSpin (ξ j)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro j _
    exact absurd (Finset.mem_univ j.1) j.2
  have hsum : ∀ g : ↥(Finset.univ : Finset ι) → ℝ,
      (∑ a : ↥(Finset.univ : Finset ι), g a)
        = ∑ a, g ⟨a, Finset.mem_univ a⟩ :=
    fun g => ((Equiv.sum_comp
      (⟨fun a => ⟨a, Finset.mem_univ a⟩, Subtype.val,
        fun a => rfl, fun a => Subtype.ext rfl⟩ :
        ι ≃ ↥(Finset.univ : Finset ι)) g)).symm
  have hspin : ∀ a : ι,
      isingSpin (specGlue Finset.univ σ ξ a)
        = isingSpin (σ ⟨a, Finset.mem_univ a⟩) :=
    fun a => congrArg isingSpin
      (specGlue_apply_mem _ σ ξ (Finset.mem_univ a))
  unfold specExponent dlrExponent
  rw [hcross, add_zero]
  congr 1
  · congr 1
    rw [hsum]
    apply Finset.sum_congr rfl
    intro a _
    rw [hsum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hspin a, hspin j]
  · rw [hsum]
    apply Finset.sum_congr rfl
    intro a _
    rw [hspin a]

/-- Gluing at the full volume with a fixed exterior is a
bijection between full-volume configurations and ambient
configurations. -/
def specGlueUnivEquiv
    (ξ : {a // a ∉ (Finset.univ : Finset ι)} → Bool) :
    (↥(Finset.univ : Finset ι) → Bool) ≃ (ι → Bool) where
  toFun σ := specGlue Finset.univ σ ξ
  invFun x := specRestrictIn Finset.univ x
  left_inv σ := specRestrictIn_glue Finset.univ σ ξ
  right_inv x := by
    show specGlue Finset.univ (specRestrictIn Finset.univ x) ξ = x
    calc specGlue Finset.univ (specRestrictIn Finset.univ x) ξ
        = specGlue Finset.univ (specRestrictIn Finset.univ x)
            (specRestrictOut Finset.univ x) :=
          specGlue_univ_ext _ _ _
      _ = x := specGlue_restrict Finset.univ x

/-- At the full volume the specification partition function
is the ambient partition function. -/
theorem specPartition_univ (J : ι → ι → ℝ) (h : ι → ℝ)
    (ξ : {a // a ∉ (Finset.univ : Finset ι)} → Bool) :
    specPartition J h Finset.univ ξ = dlrPartition J h := by
  have hsum := (specGlueUnivEquiv ξ).sum_comp
    (fun x => Real.exp (dlrExponent J h x))
  unfold specPartition dlrPartition specWeight dlrGibbsWeight
  exact (Finset.sum_congr rfl (fun σ _ =>
    congrArg Real.exp (specExponent_univ J h ξ σ))).trans hsum

/-- At the full volume the specification kernel, evaluated
at a glued configuration, is the ambient Gibbs law there. -/
theorem specKernel_univ_apply (J : ι → ι → ℝ) (h : ι → ℝ)
    (ξ : {a // a ∉ (Finset.univ : Finset ι)} → Bool)
    (σ : ↥(Finset.univ : Finset ι) → Bool) :
    specKernel J h Finset.univ ξ σ
      = dlrGibbs J h (specGlue Finset.univ σ ξ) := by
  unfold specKernel dlrGibbs specWeight dlrGibbsWeight
  rw [specExponent_univ, specPartition_univ]

/-- **Full-volume collapse of the DLR equation.** For a
probability law `μ`, satisfying the DLR identity at the full
volume is equivalent to being the ambient Gibbs law: at
`V = univ` there is no exterior left to condition on, so
the DLR equation *is* the Gibbs formula. -/
theorem dlrCondAt_univ_iff (J : ι → ι → ℝ)
    (hsymm : ∀ a j, J a j = J j a) (hdiag : ∀ a, J a a = 0)
    (h : ι → ℝ) [Nonempty ι] {μ : (ι → Bool) → ℝ}
    (hμ : DLRDist μ) :
    DLRCondAt J h μ Finset.univ ↔ μ = dlrGibbs J h := by
  constructor
  · intro hdlr
    classical
    obtain ⟨ξ₀⟩ : Nonempty ({a // a ∉ (Finset.univ : Finset ι)} → Bool) :=
      ⟨fun a => (a.2 (Finset.mem_univ a.1)).elim⟩
    have hmass : ∀ ξ : {a // a ∉ (Finset.univ : Finset ι)} → Bool,
        specOutsideMass μ Finset.univ ξ = 1 := by
      intro ξ
      have hsum := (specGlueUnivEquiv ξ).sum_comp μ
      unfold specOutsideMass
      exact hsum.trans hμ.sum_one
    funext x
    calc μ x
        = μ (specGlue Finset.univ (specRestrictIn Finset.univ x)
            ξ₀) := by
          rw [← specGlue_univ_ext (specRestrictIn Finset.univ x)
            (specRestrictOut Finset.univ x) ξ₀, specGlue_restrict]
      _ = specOutsideMass μ Finset.univ ξ₀
            * specKernel J h Finset.univ ξ₀
              (specRestrictIn Finset.univ x) := hdlr _ ξ₀
      _ = dlrGibbs J h (specGlue Finset.univ
            (specRestrictIn Finset.univ x) ξ₀) := by
          rw [hmass ξ₀, one_mul, specKernel_univ_apply]
      _ = dlrGibbs J h x := by
          congr 1
          rw [specGlue_univ_ext _ ξ₀
            (specRestrictOut Finset.univ x), specGlue_restrict]
  · intro hμg
    rw [hμg]
    exact gibbs_dlrCondAt J hsymm hdiag h Finset.univ

end DLREquation

section Kills

/-! ## Kills -/

/-- **Kill: the frozen-boundary reading of the specification
is not a projective family.** `bcFamily Jc 0 ηT` is exactly
the specification kernel of each volume with the boundary
frozen once and for all at `ηT`, read as a family of laws
indexed by volume. It is not `FVConsistent`
(`GibbsProjectiveFamilySeatPin`): the marginal of its
full-volume law to `{0}` is `1/2`, its own `{0}` law is
`e / (e + e⁻¹)`. Hence no projective family, and no
projective limit, can be obtained by freezing the
specification's exterior; the DLR formulation above, which
re-evaluates the kernel at each configuration's own
exterior, is not a cosmetic variant of the frozen family —
it is the only one of the two that is consistent. -/
theorem kill_frozen_boundary_family :
    ¬ FVConsistent (bcFamily Jc 0 ηT) :=
  bcFamily_Jc_not_consistent

/-- The two constant exteriors of the singleton volume
`{0}` in `Fin 2`. -/
def ξT : {a // a ∉ ({0} : Finset (Fin 2))} → Bool := fun _ => true
def ξF : {a // a ∉ ({0} : Finset (Fin 2))} → Bool := fun _ => false

/-- Sums over the exterior subtype of `{0}` in `Fin 2` pick
out the site `1`. -/
theorem sum_exterior_singleton (F : {a // a ∉ ({0} : Finset (Fin 2))} → ℝ) :
    ∑ j, F j = F ⟨1, by decide⟩ := by
  have huniv : (Finset.univ :
      Finset {a // a ∉ ({0} : Finset (Fin 2))}) = {⟨1, by decide⟩} := by
    decide
  rw [huniv, Finset.sum_singleton]

/-- **Singleton specification exponent, computed.** On the
volume `{0}` with coupling `Jc` and zero field, the
specification exponent of the constant configuration `b` is
`s(b) · s(ξ 1)`: the internal pair vanishes (`Jc 0 0 = 0`),
the field vanishes, and the single surface pair to the
exterior site `1` remains. -/
theorem specExponent_singleton (ξ : {a // a ∉ ({0} : Finset (Fin 2))} → Bool)
    (b : Bool) :
    specExponent Jc 0 {0} ξ (σ0 b)
      = isingSpin b * isingSpin (ξ ⟨1, by decide⟩) := by
  have hA : (∑ a : ↥({0} : Finset (Fin 2)),
      ∑ j : ↥({0} : Finset (Fin 2)),
        Jc a j * isingSpin (σ0 b a) * isingSpin (σ0 b j)) = 0 := by
    have e1 : ∀ a : ↥({0} : Finset (Fin 2)),
        ∀ j : ↥({0} : Finset (Fin 2)),
        Jc a j * isingSpin (σ0 b a) * isingSpin (σ0 b j)
          = Jc a j * isingSpin b * isingSpin b :=
      fun a j => rfl
    rw [Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl (fun j _ => e1 a j)),
      sum_subtype_singleton, sum_subtype_singleton]
    show Jc (0 : Fin 2) 0 * isingSpin b * isingSpin b = 0
    simp [Jc]
  have hB : (∑ a : ↥({0} : Finset (Fin 2)),
      (0 : Fin 2 → ℝ) a * isingSpin (σ0 b a)) = 0 := by
    simp
  have hC : (∑ a : ↥({0} : Finset (Fin 2)),
      ∑ j : {a // a ∉ ({0} : Finset (Fin 2))},
        Jc a j * isingSpin (σ0 b a) * isingSpin (ξ j))
      = isingSpin b * isingSpin (ξ ⟨1, by decide⟩) := by
    have e1 : ∀ a : ↥({0} : Finset (Fin 2)),
        ∀ j : {a // a ∉ ({0} : Finset (Fin 2))},
        Jc a j * isingSpin (σ0 b a) * isingSpin (ξ j)
          = Jc a j * isingSpin b * isingSpin (ξ j) :=
      fun a j => rfl
    rw [Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl (fun j _ => e1 a j)),
      sum_subtype_singleton, sum_exterior_singleton]
    show Jc (0 : Fin 2) 1 * isingSpin b
        * isingSpin (ξ ⟨1, by decide⟩)
      = isingSpin b * isingSpin (ξ ⟨1, by decide⟩)
    have hJc01 : Jc (0 : Fin 2) 1 = 1 := if_neg (by decide)
    rw [hJc01, one_mul]
  unfold specExponent
  rw [hA, hB, hC]
  ring

/-- The singleton specification partition is `e + e⁻¹` for
either exterior. -/
theorem specPartition_singleton
    (ξ : {a // a ∉ ({0} : Finset (Fin 2))} → Bool) :
    specPartition Jc 0 {0} ξ = Real.exp 1 + Real.exp (-1) := by
  unfold specPartition specWeight
  rw [sum_config_singleton, specExponent_singleton,
    specExponent_singleton]
  cases hξ : ξ ⟨1, by decide⟩ <;> simp [isingSpin, hξ] <;> ring

theorem specKernel_singleton_ξT :
    specKernel Jc 0 {0} ξT (σ0 true)
      = Real.exp 1 / (Real.exp 1 + Real.exp (-1)) := by
  unfold specKernel specWeight
  rw [specExponent_singleton, specPartition_singleton]
  simp [ξT, isingSpin]

theorem specKernel_singleton_ξF :
    specKernel Jc 0 {0} ξF (σ0 true)
      = Real.exp (-1) / (Real.exp 1 + Real.exp (-1)) := by
  unfold specKernel specWeight
  rw [specExponent_singleton, specPartition_singleton]
  simp [ξF, isingSpin]

/-- **Kill: the exterior cannot be dropped from the
specification.** On `Fin 2`, volume `{0}`, coupling `Jc`,
the specification kernel at the all-`true` exterior gives
the interior spin `true` mass `e / (e + e⁻¹)`, and at the
all-`false` exterior mass `e⁻¹ / (e + e⁻¹)`; these differ.
So the kernel is genuinely a kernel — a function of the
exterior — and any boundary-free or boundary-frozen
substitute for it is killed by this computation. Together
with `kill_frozen_boundary_family` this pins the misuse
from both sides: freeze the exterior and projective
consistency dies; drop it and the kernel itself dies. -/
theorem kill_spec_depends_on_exterior :
    specKernel Jc 0 {0} ξT (σ0 true)
      ≠ specKernel Jc 0 {0} ξF (σ0 true) := by
  rw [specKernel_singleton_ξT, specKernel_singleton_ξF]
  intro hh
  have hD : (0 : ℝ) < Real.exp 1 + Real.exp (-1) := by
    positivity
  have h2 := (div_eq_div_iff hD.ne' hD.ne').mp hh
  exact exp_one_ne_exp_neg_one
    (mul_right_cancel₀ hD.ne' h2)

end Kills

end ThetLogos
