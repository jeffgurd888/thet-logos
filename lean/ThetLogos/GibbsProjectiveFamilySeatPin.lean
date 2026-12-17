import ThetLogos.InfiniteVolumeDLRSeatPin

/-!
# ThetLogos.GibbsProjectiveFamilySeatPin

**A concrete interacting finite Gibbs family with boundary
conditions, its projective consistency at zero coupling, and
the proved obstruction at nonzero coupling. Finite volumes
only; no infinite-volume object is constructed or claimed.**

**Setup.** Ambient finite site type `ι` (`Fintype`,
`DecidableEq`), couplings `J : ι → ι → ℝ`, field `h : ι → ℝ`,
and a boundary condition `η : ι → Bool` — a full ambient
configuration whose values *outside* a volume are frozen. For
a volume `V : Finset ι` and a configuration `σ : ↥V → Bool`,
the boundary-conditioned exponent is

  `bcExponent J h η V σ`
  `= (1/2) ∑_{a,j ∈ V} J a j · s(σa) s(σj)`   (internal pairs)
  `+ ∑_{a ∈ V} h a · s(σa)`                    (field)
  `+ ∑_{a ∈ V} ∑_{j ∉ V} J a j · s(σa) s(ηj)`  (boundary pairs),

exactly the ambient Gibbs exponent with the outside spins
frozen at `η` (cross pairs counted once, matching the
`(1/2)`-double-count of the ambient form). `bcGibbs J h η V`
is the normalised law `exp(exponent) / Z`, a `FiniteProb`
law on `↥V → Bool` at every volume, and `bcFamily J h η` is
the resulting family of finite-volume laws, tested against
the projective-consistency predicate `FVConsistent` of
`InfiniteVolumeDLRSeatPin`.

**What is proved.**

* *Zero coupling — consistency (FULL).* At `J = 0` the
  boundary term vanishes, the law is independent of `η`
  (`bcGibbs_zero_eta`), and it factorises as a product of
  single-site laws (`bcGibbs_zero_product`). Marginalising
  out one site returns the smaller law
  (`fvMarg_bcGibbs_zero_insert`), and induction over the
  removed sites gives full projective consistency
  `FVConsistent (bcFamily 0 h η)` for every field `h` and
  every boundary condition `η`
  (`bcFamily_zero_consistent`).
* *Boundary-condition dependence (proved, concrete).* On
  `ι = Fin 2` with the concrete coupling `Jc a j = if a = j
  then 0 else 1`, zero field, and volume `{0}`, the law of
  the single free spin is `e^{s(η 1)} / (e + e⁻¹)`: it
  genuinely depends on the frozen boundary spin
  (`bcGibbs_boundary_depends`: the `η ≡ true` and
  `η ≡ false` laws at `{0}` differ).
* *Nonzero coupling — kill (proved).* The same concrete
  family is **not** projectively consistent
  (`bcFamily_Jc_not_consistent`). The marginal of the
  full-volume (`univ`) law down to `{0}` is exactly `1/2`
  — global spin-flip symmetry, since on `univ` there is no
  boundary and no field — while the `{0}` law with boundary
  condition `η ≡ true` gives the spin `true` mass
  `e / (e + e⁻¹) ≠ 1/2`. The obstruction is exactly the
  boundary-condition dependence above: in the larger volume
  the neighbouring spin *fluctuates*, in the smaller volume
  it is *frozen* at `η`, and at `J ≠ 0` those two laws
  disagree. Consistency of this naive Gibbs family at
  nonzero coupling is therefore false, not merely unproved;
  the honest repair is a DLR/specification formulation, not
  marginalisation of fixed-boundary finite laws.

**Frontier / not claimed:** any infinite-volume Gibbs
measure or DLR state for this family; thermodynamic or
continuum limits; phase transitions; Yang–Mills; Clay.
Finite volumes, one product factorisation, one spin-flip
symmetry, and one explicit two-site obstruction — that is
the whole face.

**Grade: NO CLAIM · dials 1/4, move 0.**
-/

namespace ThetLogos

section BoundaryGibbs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The boundary-conditioned Gibbs family -/

/-- Boundary-conditioned Gibbs exponent: internal pairs with
the `(1/2)` double-count factor, field, and pairs from the
volume to its frozen boundary `η`. -/
noncomputable def bcExponent (J : ι → ι → ℝ) (h : ι → ℝ)
    (η : ι → Bool) (V : Finset ι) (σ : ↥V → Bool) : ℝ :=
  (1 / 2) * ∑ a : ↥V, ∑ j : ↥V,
      J a j * isingSpin (σ a) * isingSpin (σ j)
    + ∑ a : ↥V, h a * isingSpin (σ a)
    + ∑ a : ↥V, ∑ j : ↥(Finset.univ \ V),
        J a j * isingSpin (σ a) * isingSpin (η j)

/-- Boltzmann weight of the boundary-conditioned law. -/
noncomputable def bcWeight (J : ι → ι → ℝ) (h : ι → ℝ)
    (η : ι → Bool) (V : Finset ι) (σ : ↥V → Bool) : ℝ :=
  Real.exp (bcExponent J h η V σ)

/-- Partition function of the boundary-conditioned law. -/
noncomputable def bcPartition (J : ι → ι → ℝ) (h : ι → ℝ)
    (η : ι → Bool) (V : Finset ι) : ℝ :=
  ∑ σ, bcWeight J h η V σ

/-- The boundary-conditioned Gibbs law on the volume `V`. -/
noncomputable def bcGibbs (J : ι → ι → ℝ) (h : ι → ℝ)
    (η : ι → Bool) (V : Finset ι) (σ : ↥V → Bool) : ℝ :=
  bcWeight J h η V σ / bcPartition J h η V

/-- The boundary-conditioned Gibbs family, as a family of
finite-volume laws indexed by volumes. -/
noncomputable def bcFamily (J : ι → ι → ℝ) (h : ι → ℝ) (η : ι → Bool) :
    ∀ V : Finset ι, (↥V → Bool) → ℝ :=
  fun V => bcGibbs J h η V

theorem bcPartition_pos (J : ι → ι → ℝ) (h : ι → ℝ)
    (η : ι → Bool) (V : Finset ι) :
    0 < bcPartition J h η V := by
  unfold bcPartition bcWeight
  apply Finset.sum_pos (fun σ _ => Real.exp_pos _)
  exact ⟨fun _ => false, Finset.mem_univ _⟩

/-- Every boundary-conditioned Gibbs seat is a probability
law, at every coupling, field, boundary condition, and
volume. -/
theorem bcGibbs_prob (J : ι → ι → ℝ) (h : ι → ℝ) (η : ι → Bool)
    (V : Finset ι) : FiniteProb (bcGibbs J h η V) where
  nonneg σ :=
    div_nonneg (Real.exp_nonneg _)
      (bcPartition_pos J h η V).le
  sum_one := by
    unfold bcGibbs
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt (bcPartition_pos J h η V))

/-- On the full ambient volume there is no boundary, so the
law does not see `η` at all. -/
theorem bcGibbs_univ_eta (J : ι → ι → ℝ) (h : ι → ℝ)
    (η η' : ι → Bool) :
    bcGibbs J h η Finset.univ = bcGibbs J h η' Finset.univ := by
  have hcross : ∀ (σ : ↥(Finset.univ : Finset ι) → Bool) (η : ι → Bool),
      (∑ a : ↥(Finset.univ : Finset ι),
        ∑ j : ↥((Finset.univ : Finset ι) \ Finset.univ),
          J a j * isingSpin (σ a) * isingSpin (η ↑j)) = 0 := by
    intro σ η
    have hempty : (Finset.univ \ Finset.univ : Finset ι) = ∅ :=
      Finset.sdiff_self _
    rw [hempty]
    simp
  have hweight : ∀ σ : ↥(Finset.univ : Finset ι) → Bool,
      bcWeight J h η Finset.univ σ
        = bcWeight J h η' Finset.univ σ := by
    intro σ
    unfold bcWeight bcExponent
    rw [hcross σ η, hcross σ η']
  funext σ
  unfold bcGibbs
  rw [hweight σ]
  congr 1
  unfold bcPartition
  exact Finset.sum_congr rfl (fun σ _ => hweight σ)

/-! ## Spin-flip arithmetic -/

theorem isingSpin_not (b : Bool) :
    isingSpin (!b) = - isingSpin b := by
  cases b <;> simp [isingSpin]

theorem isingSpin_not_mul (a b : Bool) :
    isingSpin (!a) * isingSpin (!b) = isingSpin a * isingSpin b := by
  rw [isingSpin_not, isingSpin_not, neg_mul_neg]

/-! ## Zero coupling: the product form -/

/-- Single-site free weight at field `h`. -/
noncomputable def fw (h : ι → ℝ) (a : ι) (b : Bool) : ℝ :=
  Real.exp (h a * isingSpin b)

/-- Single-site free partition: `∑ b, fw h a b`. -/
noncomputable def fz (h : ι → ℝ) (a : ι) : ℝ :=
  ∑ b, fw h a b

theorem fz_pos (h : ι → ℝ) (a : ι) : 0 < fz h a := by
  unfold fz fw
  apply Finset.sum_pos (fun b _ => Real.exp_pos _)
  exact ⟨true, Finset.mem_univ _⟩

/-- At zero coupling the exponent is the field term alone:
internal and boundary pairs both carry the factor `J = 0`. -/
theorem bcExponent_zero (h : ι → ℝ) (η : ι → Bool)
    (V : Finset ι) (σ : ↥V → Bool) :
    bcExponent 0 h η V σ = ∑ a : ↥V, h a * isingSpin (σ a) := by
  unfold bcExponent
  simp

/-- At zero coupling the weight factorises over sites. -/
theorem bcWeight_zero (h : ι → ℝ) (η : ι → Bool)
    (V : Finset ι) (σ : ↥V → Bool) :
    bcWeight 0 h η V σ = ∏ a : ↥V, fw h a (σ a) := by
  unfold bcWeight fw
  rw [bcExponent_zero, Real.exp_sum]

/-- At zero coupling the partition function factorises over
sites. -/
theorem bcPartition_zero (h : ι → ℝ) (η : ι → Bool)
    (V : Finset ι) :
    bcPartition 0 h η V = ∏ a : ↥V, fz h a := by
  unfold bcPartition fz
  rw [Finset.sum_congr rfl (fun σ _ => bcWeight_zero h η V σ)]
  symm
  rw [Finset.prod_univ_sum (fun _ : ↥V => Finset.univ)
    (fun a b => fw h (a : ι) b), Fintype.piFinset_univ]

/-- **Product form of the free law.** At zero coupling the
boundary-conditioned Gibbs law is the product of its
single-site laws — in particular it carries no trace of the
boundary condition. -/
theorem bcGibbs_zero_product (h : ι → ℝ) (η : ι → Bool)
    (V : Finset ι) (σ : ↥V → Bool) :
    bcGibbs 0 h η V σ
      = (∏ a : ↥V, fw h a (σ a)) / ∏ a : ↥V, fz h a := by
  unfold bcGibbs
  rw [bcWeight_zero, bcPartition_zero]

/-- At zero coupling the law is independent of the boundary
condition. -/
theorem bcGibbs_zero_eta (h : ι → ℝ) (η η' : ι → Bool)
    (V : Finset ι) :
    bcGibbs 0 h η V = bcGibbs 0 h η' V := by
  funext σ
  rw [bcGibbs_zero_product h η, bcGibbs_zero_product h η']

end BoundaryGibbs

section OneSite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## One-site extension of configurations -/

/-- Extend a configuration on `V` by the bit `b` at a new
site `k ∉ V`. -/
def bcExt {k : ι} {V : Finset ι} (hk : k ∉ V) (σ : ↥V → Bool)
    (b : Bool) : ↥(insert k V) → Bool :=
  fun a => if h : (a : ι) = k then b
    else σ ⟨a.1, (Finset.mem_insert.mp a.2).resolve_left h⟩

theorem bcExt_at_key {k : ι} {V : Finset ι} (hk : k ∉ V)
    (σ : ↥V → Bool) (b : Bool) :
    bcExt hk σ b ⟨k, Finset.mem_insert_self k V⟩ = b :=
  dif_pos rfl

theorem bcExt_of_mem {k : ι} {V : Finset ι} (hk : k ∉ V)
    (σ : ↥V → Bool) (b : Bool) {a : ι} (ha : a ∈ V) :
    bcExt hk σ b ⟨a, Finset.mem_insert_of_mem ha⟩
      = σ ⟨a, ha⟩ := by
  have hak : a ≠ k := fun hh => hk (hh ▸ ha)
  exact dif_neg hak

/-- Restricting an extended configuration back to `V`
returns the original configuration. -/
theorem fvRestrict_bcExt {k : ι} {V : Finset ι} (hk : k ∉ V)
    (h : V ⊆ insert k V) (σ : ↥V → Bool) (b : Bool) :
    fvRestrict h (bcExt hk σ b) = σ := by
  funext ⟨a, ha⟩
  exact bcExt_of_mem hk σ b ha

/-- Every configuration on `insert k V` is the extension of
its restriction to `V` by its value at `k`. -/
theorem bcExt_fvRestrict {k : ι} {V : Finset ι} (hk : k ∉ V)
    (h : V ⊆ insert k V) (τ : ↥(insert k V) → Bool) :
    bcExt hk (fvRestrict h τ)
        (τ ⟨k, Finset.mem_insert_self k V⟩) = τ := by
  funext a
  by_cases hak : (a : ι) = k
  · have haa : a = ⟨k, Finset.mem_insert_self k V⟩ :=
      Subtype.ext hak
    rw [haa]
    exact bcExt_at_key hk _ _
  · have haV : (a : ι) ∈ V :=
      (Finset.mem_insert.mp a.2).resolve_left hak
    have haa : a = ⟨a.1, Finset.mem_insert_of_mem haV⟩ :=
      Subtype.ext rfl
    conv_lhs => rw [haa]
    rw [bcExt_of_mem hk _ _ haV]
    rfl

/-- Summing over configurations on `insert k V` splits as a
sum over the bit at `k` and the configuration on `V`. -/
theorem sum_bcExt {k : ι} {V : Finset ι} (hk : k ∉ V)
    (h : V ⊆ insert k V) (F : (↥(insert k V) → Bool) → ℝ) :
    ∑ τ, F τ = ∑ b, ∑ σ, F (bcExt hk σ b) := by
  let e : Bool × (↥V → Bool) → (↥(insert k V) → Bool) :=
    fun p => bcExt hk p.2 p.1
  have hbij : Function.Bijective e := by
    constructor
    · intro ⟨b₁, σ₁⟩ ⟨b₂, σ₂⟩ heq
      have hb : b₁ = b₂ := by
        have h1 := congrFun heq ⟨k, Finset.mem_insert_self k V⟩
        change bcExt hk σ₁ b₁ ⟨k, Finset.mem_insert_self k V⟩
          = bcExt hk σ₂ b₂ ⟨k, Finset.mem_insert_self k V⟩ at h1
        rwa [bcExt_at_key, bcExt_at_key] at h1
      have hσ : σ₁ = σ₂ := by
        have h2 := congrArg (fvRestrict h) heq
        change fvRestrict h (bcExt hk σ₁ b₁)
          = fvRestrict h (bcExt hk σ₂ b₂) at h2
        rwa [fvRestrict_bcExt, fvRestrict_bcExt] at h2
      exact Prod.ext hb hσ
    · intro τ
      exact ⟨(τ ⟨k, Finset.mem_insert_self k V⟩, fvRestrict h τ),
        bcExt_fvRestrict hk h τ⟩
  rw [← Fintype.sum_bijective e hbij (fun p => F (e p)) F
    (fun _ => rfl)]
  exact Fintype.sum_prod_type (fun p : Bool × (↥V → Bool) => F (e p))

/-- Products over a subtype split at an inserted site. -/
theorem prod_subtype_insert {k : ι} {V : Finset ι} (hk : k ∉ V)
    (F : ι → ℝ) :
    ∏ a : ↥(insert k V), F a = F k * ∏ a : ↥V, F a := by
  rw [Finset.prod_coe_sort, Finset.prod_insert hk,
    ← Finset.prod_coe_sort]

/-- The free weight product over `insert k V`, evaluated at
an extended configuration, splits off the factor at `k`. -/
theorem prod_fw_bcExt {k : ι} {V : Finset ι} (hk : k ∉ V)
    (h : ι → ℝ) (σ : ↥V → Bool) (b : Bool) :
    ∏ a : ↥(insert k V), fw h a (bcExt hk σ b a)
      = fw h k b * ∏ a : ↥V, fw h a (σ a) := by
  set F : ι → ℝ := fun x =>
    if hx : x ∈ insert k V then fw h x (bcExt hk σ b ⟨x, hx⟩)
    else 1 with hF
  have hterm : ∀ a : ↥(insert k V),
      fw h a (bcExt hk σ b a) = F a := by
    intro a
    rw [hF]
    simp only
    rw [dif_pos a.2]
  rw [Finset.prod_congr rfl (fun a _ => hterm a),
    prod_subtype_insert hk F]
  congr 1
  · rw [hF]
    simp only
    rw [dif_pos (Finset.mem_insert_self k V),
      bcExt_at_key hk σ b]
  · apply Finset.prod_congr rfl
    intro a _
    rw [hF]
    simp only
    rw [dif_pos (Finset.mem_insert_of_mem a.2),
      bcExt_of_mem hk σ b a.2]

/-- The free law on `insert k V`, evaluated at an extended
configuration, is the single-site law at `k` times the free
law on `V`. -/
theorem bcGibbs_zero_insert {k : ι} {V : Finset ι} (hk : k ∉ V)
    (h : ι → ℝ) (η : ι → Bool) (σ : ↥V → Bool) (b : Bool) :
    bcGibbs 0 h η (insert k V) (bcExt hk σ b)
      = (fw h k b / fz h k) * bcGibbs 0 h η V σ := by
  rw [bcGibbs_zero_product, bcGibbs_zero_product,
    prod_fw_bcExt hk h σ b, prod_subtype_insert hk (fz h),
    ← div_mul_div_comm]

/-- **One-site marginal of the free law.** Marginalising the
free law on `insert k V` down to `V` returns the free law
on `V` exactly. -/
theorem fvMarg_bcGibbs_zero_insert {k : ι} {V : Finset ι}
    (hk : k ∉ V) (hsub : V ⊆ insert k V) (h : ι → ℝ)
    (η : ι → Bool) (σ : ↥V → Bool) :
    fvMarg hsub (bcGibbs 0 h η (insert k V)) σ
      = bcGibbs 0 h η V σ := by
  have hinner : ∀ b : Bool,
      (∑ σ' : ↥V → Bool,
        if fvRestrict hsub (bcExt hk σ' b) = σ then
          bcGibbs 0 h η (insert k V) (bcExt hk σ' b) else 0)
        = bcGibbs 0 h η (insert k V) (bcExt hk σ b) := by
    intro b
    simp only [fvRestrict_bcExt hk hsub]
    rw [Finset.sum_ite_eq' Finset.univ σ
      (fun σ' => bcGibbs 0 h η (insert k V) (bcExt hk σ' b))]
    simp
  unfold fvMarg
  rw [sum_bcExt hk hsub,
    Finset.sum_congr rfl (fun b _ => hinner b),
    Finset.sum_congr rfl
      (fun b _ => bcGibbs_zero_insert hk h η σ b),
    ← Finset.sum_mul, ← Finset.sum_div,
    show (∑ b, fw h k b) = fz h k from rfl,
    div_self (ne_of_gt (fz_pos h k)), one_mul]

end OneSite

section Consistency

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The marginal `fvMarg` does not depend on the subset
proof used to state it (proof irrelevance, definitionally). -/
theorem fvMarg_congr_sub {W V : Finset ι} (h₁ h₂ : W ⊆ V)
    (μ : (↥V → Bool) → ℝ) (σ : ↥W → Bool) :
    fvMarg h₁ μ σ = fvMarg h₂ μ σ :=
  rfl

/-- Marginalising a law on `V` down to `V` itself is the
identity. -/
theorem fvMarg_self {V : Finset ι} (h : V ⊆ V)
    (μ : (↥V → Bool) → ℝ) (σ : ↥V → Bool) :
    fvMarg h μ σ = μ σ := by
  have hrr : ∀ τ : ↥V → Bool, fvRestrict h τ = τ :=
    fun τ => rfl
  unfold fvMarg
  simp only [hrr]
  rw [Finset.sum_ite_eq' Finset.univ σ μ]
  simp

/-- One-site marginal, transported along a volume equality
`insert k U = V`: the free law on `V` marginalises to the
free law on `U`. -/
theorem fvMarg_bcGibbs_zero_of_insert {U V : Finset ι} {k : ι}
    (hkU : k ∉ U) (hV : insert k U = V) (hUV : U ⊆ V)
    (h : ι → ℝ) (η : ι → Bool) :
    fvMarg hUV (bcGibbs 0 h η V) = bcGibbs 0 h η U := by
  subst hV
  funext τ
  rw [fvMarg_congr_sub hUV (Finset.subset_insert k U)]
  exact fvMarg_bcGibbs_zero_insert hkU _ h η τ

/-- Auxiliary induction for the free consistency theorem:
induction on the number of removed sites. -/
theorem fvMarg_bcGibbs_zero_aux :
    ∀ (n : ℕ) {W V : Finset ι} (hWV : W ⊆ V),
      (V \ W).card = n → ∀ (h : ι → ℝ) (η : ι → Bool)
        (σ : ↥W → Bool),
        fvMarg hWV (bcGibbs 0 h η V) σ = bcGibbs 0 h η W σ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro W V hWV hcard h η σ
    by_cases hVW : V \ W = ∅
    · have hVW2 : V ⊆ W := Finset.sdiff_eq_empty_iff_subset.mp hVW
      have hV : V = W := Finset.Subset.antisymm hVW2 hWV
      subst hV
      exact fvMarg_self hWV _ σ
    · obtain ⟨k, hk⟩ : (V \ W).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr hVW
      rw [Finset.mem_sdiff] at hk
      obtain ⟨hkV, hkW⟩ := hk
      -- Intermediate volume: `V` with the single site `k` removed.
      set U := V \ {k} with hU
      have hkU : k ∉ U := by simp [hU]
      have hinsert : insert k U = V := by
        rw [hU]
        exact Finset.insert_sdiff_self_of_mem hkV
      have hWU : W ⊆ U := by
        intro x hx
        rw [hU, Finset.mem_sdiff]
        exact ⟨hWV hx, fun hxk =>
          hkW (Finset.mem_singleton.mp hxk ▸ hx)⟩
      have hUV : U ⊆ V := Finset.sdiff_subset
      have hcardU : (U \ W).card < n := by
        have hUW : U \ W = (V \ W) \ {k} := by
          ext x
          simp only [hU, Finset.mem_sdiff, Finset.mem_singleton]
          tauto
        have hcard1 : ((V \ W) \ {k}).card = (V \ W).card - 1 :=
          Finset.card_sdiff_of_subset
            (Finset.singleton_subset_iff.mpr
              (Finset.mem_sdiff.mpr ⟨hkV, hkW⟩))
        have hpos : 0 < (V \ W).card :=
          Finset.card_pos.mpr ⟨k, Finset.mem_sdiff.mpr ⟨hkV, hkW⟩⟩
        rw [hUW, hcard1]
        omega
      -- One-site step at the intermediate volume, as a
      -- function equality.
      have step1 : fvMarg hUV (bcGibbs 0 h η V)
          = bcGibbs 0 h η U :=
        fvMarg_bcGibbs_zero_of_insert hkU hinsert hUV h η
      calc fvMarg hWV (bcGibbs 0 h η V) σ
          = fvMarg (Finset.Subset.trans hWU hUV)
              (bcGibbs 0 h η V) σ :=
            fvMarg_congr_sub _ _ _ σ
        _ = fvMarg hWU (fvMarg hUV (bcGibbs 0 h η V)) σ :=
            (fvMarg_fvMarg hWU hUV _ σ).symm
        _ = fvMarg hWU (bcGibbs 0 h η U) σ := by rw [step1]
        _ = bcGibbs 0 h η W σ :=
            IH _ hcardU hWU rfl h η σ

/-- **Projective consistency of the free family (FULL).**
At zero coupling, marginalising the boundary-conditioned
Gibbs law on any volume `V` down to any subvolume `W`
returns the law on `W` exactly, for every field and every
boundary condition. -/
theorem fvMarg_bcGibbs_zero {W V : Finset ι} (hWV : W ⊆ V)
    (h : ι → ℝ) (η : ι → Bool) (σ : ↥W → Bool) :
    fvMarg hWV (bcGibbs 0 h η V) σ = bcGibbs 0 h η W σ :=
  fvMarg_bcGibbs_zero_aux _ hWV rfl h η σ

/-- **The free boundary-conditioned Gibbs family is a
consistent family.** At `J = 0`, `bcFamily 0 h η` satisfies
`FVConsistent` — the hypothesis that, in
`ProjectiveLimitGibbsSeatPin`, is exactly projectivity. -/
theorem bcFamily_zero_consistent (h : ι → ℝ) (η : ι → Bool) :
    FVConsistent (bcFamily 0 h η) :=
  fun hWV σ => fvMarg_bcGibbs_zero hWV h η σ

end Consistency

section Counterexample

/-! ## The concrete two-site obstruction -/

/-- Concrete two-site coupling: `1` off the diagonal, `0`
on it. -/
def Jc : Fin 2 → Fin 2 → ℝ := fun a j => if a = j then 0 else 1

/-- The two constant boundary conditions on `Fin 2`. -/
def ηT : Fin 2 → Bool := fun _ => true
def ηF : Fin 2 → Bool := fun _ => false

/-- Constant configuration with value `b` on the singleton
volume `{0}`. -/
def σ0 (b : Bool) : ↥({0} : Finset (Fin 2)) → Bool := fun _ => b

theorem σ0_apply (b : Bool) (a : ↥({0} : Finset (Fin 2))) :
    σ0 b a = b :=
  rfl

/-- Summing over the configurations of the singleton volume
`{0}` splits into the two constant configurations. -/
theorem sum_config_singleton
    (G : (↥({0} : Finset (Fin 2)) → Bool) → ℝ) :
    ∑ σ, G σ = G (σ0 true) + G (σ0 false) := by
  have hbij : Function.Bijective
      (fun b : Bool => (fun _ : ↥({0} : Finset (Fin 2)) => b)) := by
    constructor
    · intro b₁ b₂ hh
      have h1 := congrFun hh ⟨0, by simp⟩
      simpa using h1
    · intro σ
      refine ⟨σ ⟨0, by simp⟩, ?_⟩
      funext ⟨a, ha⟩
      have haa : a = 0 := by simpa using ha
      subst haa
      rfl
  rw [← Fintype.sum_bijective _
    hbij (fun b => G (fun _ : ↥({0} : Finset (Fin 2)) => b)) G
    (fun _ => rfl), Fintype.sum_bool]
  rfl

/-- Two configurations on the singleton volume `{0}` that
agree at the unique site are equal. -/
theorem config_singleton_ext
    {σ σ' : ↥({0} : Finset (Fin 2)) → Bool}
    (hh : σ ⟨0, by simp⟩ = σ' ⟨0, by simp⟩) : σ = σ' := by
  funext ⟨a, ha⟩
  have haa : a = 0 := by simpa using ha
  subst haa
  exact hh

/-- Summing over the subtype of a singleton finset picks
out the unique element. -/
theorem sum_subtype_singleton {α : Type*} [DecidableEq α]
    (x : α) (G : ↥({x} : Finset α) → ℝ) :
    ∑ a : ↥({x} : Finset α), G a
      = G ⟨x, Finset.mem_singleton_self x⟩ := by
  have hatt : ({x} : Finset α).attach
      = {⟨x, Finset.mem_singleton_self x⟩} := by
    ext ⟨a, ha⟩
    have hax : a = x := Finset.mem_singleton.mp ha
    subst hax
    simp
  rw [Finset.sum_coe_sort_eq_attach, hatt, Finset.sum_singleton]

/-- **Singleton exponent, computed.** On the volume `{0}`
with coupling `Jc`, zero field, and boundary condition `η`,
the exponent of the constant configuration `b` is exactly
`s(b) · s(η 1)`: the internal pair vanishes (`Jc 0 0 = 0`),
the field vanishes, and the single boundary pair to the
frozen site `1` remains. -/
theorem bcExponent_singleton (η : Fin 2 → Bool) (b : Bool) :
    bcExponent Jc 0 η {0} (σ0 b)
      = isingSpin b * isingSpin (η 1) := by
  have hcompl : (Finset.univ \ ({0} : Finset (Fin 2))) = {1} := by
    decide
  have hJc01 : Jc (0 : Fin 2) 1 = 1 := if_neg (by decide)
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
      ∑ j : ↥(Finset.univ \ ({0} : Finset (Fin 2))),
        Jc a j * isingSpin (σ0 b a) * isingSpin (η j))
      = isingSpin b * isingSpin (η 1) := by
    have e1 : ∀ a : ↥({0} : Finset (Fin 2)),
        ∀ j : ↥(Finset.univ \ ({0} : Finset (Fin 2))),
        Jc a j * isingSpin (σ0 b a) * isingSpin (η j)
          = Jc a j * isingSpin b * isingSpin (η j) :=
      fun a j => rfl
    rw [Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl (fun j _ => e1 a j)),
      sum_subtype_singleton, hcompl, sum_subtype_singleton]
    show Jc (0 : Fin 2) 1 * isingSpin b * isingSpin (η 1)
      = isingSpin b * isingSpin (η 1)
    rw [hJc01, one_mul]
  unfold bcExponent
  rw [hA, hB, hC]
  ring

/-- The singleton partition function is `e + e⁻¹`,
independently of the boundary condition. -/
theorem bcPartition_singleton (η : Fin 2 → Bool) :
    bcPartition Jc 0 η {0} = Real.exp 1 + Real.exp (-1) := by
  unfold bcPartition bcWeight
  rw [sum_config_singleton, bcExponent_singleton,
    bcExponent_singleton]
  cases hη : η 1 <;> simp [isingSpin, hη] <;> ring

/-- The singleton law, in closed form. -/
theorem bcGibbs_singleton (η : Fin 2 → Bool) (b : Bool) :
    bcGibbs Jc 0 η {0} (σ0 b)
      = Real.exp (isingSpin b * isingSpin (η 1))
        / (Real.exp 1 + Real.exp (-1)) := by
  unfold bcGibbs bcWeight
  rw [bcExponent_singleton, bcPartition_singleton]

theorem bcGibbs_singleton_ηT :
    bcGibbs Jc 0 ηT {0} (σ0 true)
      = Real.exp 1 / (Real.exp 1 + Real.exp (-1)) := by
  rw [bcGibbs_singleton]
  simp [ηT, isingSpin]

theorem bcGibbs_singleton_ηF :
    bcGibbs Jc 0 ηF {0} (σ0 true)
      = Real.exp (-1) / (Real.exp 1 + Real.exp (-1)) := by
  rw [bcGibbs_singleton]
  simp [ηF, isingSpin]

theorem exp_one_ne_exp_neg_one :
    Real.exp 1 ≠ Real.exp (-1) := by
  have h1 : (1 : ℝ) < Real.exp 1 :=
    Real.one_lt_exp_iff.mpr (by norm_num)
  have h2 : Real.exp (-1) < 1 := by
    rw [Real.exp_neg]
    exact inv_lt_one_of_one_lt₀ h1
  exact ne_of_gt (lt_trans h2 h1)

/-- **Boundary-condition dependence (proved).** The
singleton law at `{0}` genuinely depends on the frozen
boundary spin: with `η ≡ true` the free spin is `true` with
mass `e / (e + e⁻¹)`, with `η ≡ false` with mass
`e⁻¹ / (e + e⁻¹)`, and these differ. -/
theorem bcGibbs_boundary_depends :
    bcGibbs Jc 0 ηT {0} (σ0 true)
      ≠ bcGibbs Jc 0 ηF {0} (σ0 true) := by
  rw [bcGibbs_singleton_ηT, bcGibbs_singleton_ηF]
  intro hh
  have hD : (0 : ℝ) < Real.exp 1 + Real.exp (-1) := by
    positivity
  have h2 := (div_eq_div_iff hD.ne' hD.ne').mp hh
  exact exp_one_ne_exp_neg_one
    (mul_right_cancel₀ hD.ne' h2)

/-- On the full volume there is no boundary and no field, so
the exponent is invariant under the global spin flip. -/
theorem bcExponent_univ_flip
    (τ : ↥(Finset.univ : Finset (Fin 2)) → Bool) :
    bcExponent Jc 0 ηT Finset.univ (fun a => !τ a)
      = bcExponent Jc 0 ηT Finset.univ τ := by
  have hA : ∀ σ : ↥(Finset.univ : Finset (Fin 2)) → Bool,
      (∑ a : ↥(Finset.univ : Finset (Fin 2)),
        ∑ j : ↥(Finset.univ \ (Finset.univ : Finset (Fin 2))),
          Jc a j * isingSpin (σ a) * isingSpin (ηT j)) = 0 := by
    intro σ
    have hempty : (Finset.univ \ Finset.univ : Finset (Fin 2))
        = ∅ := Finset.sdiff_self _
    rw [hempty]
    simp
  have hB : ∀ σ : ↥(Finset.univ : Finset (Fin 2)) → Bool,
      (∑ a : ↥(Finset.univ : Finset (Fin 2)),
        (0 : Fin 2 → ℝ) a * isingSpin (σ a)) = 0 := by
    intro σ
    simp
  have hI : (∑ a : ↥(Finset.univ : Finset (Fin 2)),
      ∑ j : ↥(Finset.univ : Finset (Fin 2)),
        Jc a j * isingSpin (!τ a) * isingSpin (!τ j))
      = ∑ a : ↥(Finset.univ : Finset (Fin 2)),
        ∑ j : ↥(Finset.univ : Finset (Fin 2)),
          Jc a j * isingSpin (τ a) * isingSpin (τ j) := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro j _
    have hterm : Jc a j * isingSpin (!τ a) * isingSpin (!τ j)
        = Jc a j * (isingSpin (!τ a) * isingSpin (!τ j)) := by
      ring
    rw [hterm, isingSpin_not_mul]
    ring
  unfold bcExponent
  rw [hI, hB, hB, hA, hA]

/-- The full-volume law is invariant under the global spin
flip. -/
theorem bcGibbs_univ_flip
    (τ : ↥(Finset.univ : Finset (Fin 2)) → Bool) :
    bcGibbs Jc 0 ηT Finset.univ (fun a => !τ a)
      = bcGibbs Jc 0 ηT Finset.univ τ := by
  unfold bcGibbs bcWeight
  rw [bcExponent_univ_flip]

/-- The two singleton marginals of the full-volume law
agree, by the spin-flip symmetry. -/
theorem fvMarg_univ_eq
    (h : ({0} : Finset (Fin 2)) ⊆ Finset.univ) :
    fvMarg h (bcGibbs Jc 0 ηT Finset.univ) (σ0 true)
      = fvMarg h (bcGibbs Jc 0 ηT Finset.univ) (σ0 false) := by
  have hiff : ∀ τ : ↥(Finset.univ : Finset (Fin 2)) → Bool,
      (fvRestrict h (fun a => !τ a) = σ0 false)
        ↔ (fvRestrict h τ = σ0 true) := by
    intro τ
    constructor
    · intro hh
      apply config_singleton_ext
      have h1 := congrFun hh ⟨0, by simp⟩
      have h2 : τ ⟨0, by simp⟩ = true := by
        have h3 : (!τ ⟨0, by simp⟩) = false := h1
        simpa using h3
      exact h2
    · intro hh
      apply config_singleton_ext
      have h1 := congrFun hh ⟨0, by simp⟩
      have h2 : τ ⟨0, by simp⟩ = true := h1
      have h3 : (!τ ⟨0, by simp⟩) = false := by
        rw [h2]
        rfl
      exact h3
  calc fvMarg h (bcGibbs Jc 0 ηT Finset.univ) (σ0 true)
      = ∑ τ, if fvRestrict h τ = σ0 true then
          bcGibbs Jc 0 ηT Finset.univ τ else 0 := rfl
    _ = ∑ τ : ↥(Finset.univ : Finset (Fin 2)) → Bool,
          if fvRestrict h (fun a => !τ a) = σ0 false then
          bcGibbs Jc 0 ηT Finset.univ (fun a => !τ a)
          else 0 := by
        apply Finset.sum_congr rfl
        intro τ _
        by_cases hc : fvRestrict h τ = σ0 true
        · have hc2 : fvRestrict h (fun a => !τ a) = σ0 false :=
            (hiff τ).mpr hc
          rw [if_pos hc, if_pos hc2, bcGibbs_univ_flip]
        · have hc2 : fvRestrict h (fun a => !τ a) ≠ σ0 false :=
            fun hh => hc ((hiff τ).mp hh)
          rw [if_neg hc, if_neg hc2]
    _ = ∑ τ, if fvRestrict h τ = σ0 false then
          bcGibbs Jc 0 ηT Finset.univ τ else 0 :=
        Fintype.sum_bijective _
          (Function.Involutive.bijective
            (f := fun τ : ↥(Finset.univ : Finset (Fin 2)) → Bool =>
              fun a => !τ a)
            (fun τ => by
              funext a
              exact Bool.not_not _))
          (fun τ => if fvRestrict h (fun a => !τ a) = σ0 false then
            bcGibbs Jc 0 ηT Finset.univ (fun a => !τ a) else 0)
          (fun τ => if fvRestrict h τ = σ0 false then
            bcGibbs Jc 0 ηT Finset.univ τ else 0)
          (fun _ => rfl)
    _ = fvMarg h (bcGibbs Jc 0 ηT Finset.univ) (σ0 false) :=
        rfl

/-- **The full-volume marginal at `{0}` is exactly `1/2`:**
the two singleton marginals agree by spin-flip symmetry and
sum to `1`. -/
theorem fvMarg_univ_true
    (h : ({0} : Finset (Fin 2)) ⊆ Finset.univ) :
    fvMarg h (bcGibbs Jc 0 ηT Finset.univ) (σ0 true)
      = 1 / 2 := by
  have hprob := fvMarg_prob h (bcGibbs_prob Jc 0 ηT Finset.univ)
  have hsum : (∑ σ' : ↥({0} : Finset (Fin 2)) → Bool,
        fvMarg h (bcGibbs Jc 0 ηT Finset.univ) σ')
      = fvMarg h (bcGibbs Jc 0 ηT Finset.univ) (σ0 true)
        + fvMarg h (bcGibbs Jc 0 ηT Finset.univ) (σ0 false) :=
    sum_config_singleton _
  rw [hprob.sum_one] at hsum
  have hab := fvMarg_univ_eq h
  linarith

/-- **Kill: the concrete interacting family is not
projectively consistent.** The marginal of the full-volume
law down to `{0}` is `1/2`, but the singleton law with
boundary condition `η ≡ true` gives `true` mass
`e / (e + e⁻¹) ≠ 1/2`. The obstruction is exactly the
boundary-condition dependence proved above: the neighbour
spin fluctuates in the larger volume and is frozen in the
smaller one, and at coupling `Jc ≠ 0` the two laws disagree.
Hence `FVConsistent` fails for this family — consistency
at nonzero coupling is false here, not merely unproved. -/
theorem bcFamily_Jc_not_consistent :
    ¬ FVConsistent (bcFamily Jc 0 ηT) := by
  intro hcon
  have h : fvMarg (Finset.subset_univ ({0} : Finset (Fin 2)))
        (bcGibbs Jc 0 ηT Finset.univ) (σ0 true)
      = bcGibbs Jc 0 ηT {0} (σ0 true) :=
    hcon (Finset.subset_univ _) (σ0 true)
  rw [fvMarg_univ_true, bcGibbs_singleton_ηT] at h
  have hD : (0 : ℝ) < Real.exp 1 + Real.exp (-1) := by
    positivity
  have heq : Real.exp 1 = Real.exp (-1) := by
    have h3 : (1 / 2) * (Real.exp 1 + Real.exp (-1))
        = Real.exp 1 := by
      rw [h]
      exact div_mul_cancel₀ _ hD.ne'
    linarith
  exact exp_one_ne_exp_neg_one heq

end Counterexample

end ThetLogos
