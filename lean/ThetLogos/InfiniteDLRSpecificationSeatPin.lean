import ThetLogos.DLRLimitEquationSeatPin
import ThetLogos.DLRSurfaceOrderSeatPin

/-!
# ThetLogos.InfiniteDLRSpecificationSeatPin

**Infinite-volume DLR, specification form.** The previous pins
stopped at a *shadow*: `ProjectiveLimitGibbsSeatPin` built the
projective-limit measure `μ∞` of a consistent family, and
`DLRLimitEquationSeatPin` proved the limit's cylinders inherit
the finite DLR equation, but explicitly claimed **no**
specification on the infinite configuration space. This pin
supplies exactly that missing object, in finite-range form,
and proves the limit satisfies the DLR identities for it at
every finite volume.

**The specification on the infinite configuration space.**
A `FiniteRangeSpec D` is couplings `J`, a field `h`, and a
finite neighbourhood `nbr i` for every site of an arbitrary
(possibly infinite, not assumed finite or countable except
where stated) site type `ι`, with `J i j = 0` off `nbr i` and
`J i i = 0`. Its single-site kernel is a genuine kernel on
the infinite configuration space `ι → Bool`, built from a
finite sum only:

  `infField D i σ = (∑ j ∈ nbr i, J i j · s(σ j)) + h i`,
  `infCondProb D i σ = (1 + tanh (infField D i σ)) / 2`,
  `infKernel D i σ b` = the probability of bit `b` at `i`.

The kernel is strictly between `0` and `1` at every bit, is a
probability in `b`, depends on `σ` only through its values
off `i` (`infField_eq_of_agree_ne`), and only through its
values on the finite neighbourhood `nbr i`
(`infField_eq_of_agree_nbr`). For every finite volume `V`
there is also a finite-volume kernel `volKernel D V η` on
`↥V → Bool`, the normalised Gibbs weight with internal
pairs, field, and the surface sum over `nbr a \ V` evaluated
at the exterior configuration `η : ι → Bool`; it is a
probability law, strictly positive, and depends on `η` only
through its values outside `V`
(`volKernel_eq_of_agree_outside`).

**Spec-consistent families and the main theorem.** A
`SpecConsistentFamily D fam` is a `ConsistentFamily` whose
finite law at every volume satisfies the finite DLR
conditional package for the volume restrictions of `(D.J,
D.h)` — the hypothesis of `DLRLimitEquationSeatPin`, now tied
to the finite-range specification. For such a family:

* the finite field at a seat `(V, i)` of any glued
  configuration `infGlue V η τ` equals the infinite field at
  that glued configuration, whenever `nbr i ⊆ V`
  (`infField_infGlue_eq_dlrField`): the finite specification
  and the infinite specification are the same function where
  both are defined;
* hence the projective limit `μ∞` (countable `ι`) satisfies
  the **cylinder DLR identity with the infinite
  specification** at every finite volume, site, and rest, for
  every infinite exterior extension `η`:
  `μ∞(cyl true-join) = (μ∞(cyl true-join) + μ∞(cyl
  false-join)) · ofReal (infCondProb D i (glue η))`
  (`infiniteDLR_cylinder_infSpec`), and the real-mass form
  (`infiniteDLR_cylinder_real_infSpec`);
* the magnetization DLR equation holds with the infinite
  field: `dlrMagnet (fam.μ V) i = ∑ τ, fam.μ V τ · tanh
  (infField D i (glue τ))` (`infiniteDLR_magnet_infField`);
* existence is assembled in `IsInfiniteDLR D fam μ∞` —
  projective-limit shadow plus the infinite-specification
  cylinder identity at all finite volumes — and every
  spec-consistent family on a countable site type has one
  (`exists_infiniteDLR`).

**Kills (proved).**

* *Inconsistent families:* no projective limit, hence no
  infinite DLR state, for any non-`FVConsistent` family of
  probability laws (`no_infiniteDLR_of_not_consistent`), and
  in particular none whose underlying family is the two-site
  bad family `fvBad` (`fvBad_no_infiniteDLRState`).
* *Frozen families:* the all-`false` Dirac family
  `zeroFamily` is consistent and has a projective limit, but
  it is spec-consistent for **no** finite-range specification
  (`zeroFamily_not_specConsistent`): at a singleton volume
  its DLR equation would force `0 = 1 · p` with the
  specification value `p ∈ (0, 1)`, since a genuine
  specification kernel is never frozen at `0` or `1`. A
  frozen (Dirac) law is therefore not an infinite-volume DLR
  state for any specification of this form. The
  frozen-boundary misuse is likewise killed, restated from
  the surface pin: reading specification kernels with one
  frozen boundary condition as a projective family is not
  consistent (`kill_frozen_boundary_not_infiniteDLR`).

**Frontier / not claimed:** specifications of infinite
range (the field here is a finite sum by hypothesis);
existence of a spec-consistent family for any concrete
interacting `(J, h)` (the hypothesis is proved under, not
discharged); conditional probabilities given a whole
infinite exterior in any sense stronger than the finite
kernels and cylinder identities above; phase transitions;
thermodynamic or continuum limits; continuum mass gap;
Yang–Mills; Clay.

**Grade: NO CLAIM · dials 1/4, move 0.**
-/

open MeasureTheory

namespace ThetLogos

/-! ## The finite-range specification on `ι → Bool` -/

section Specification

variable {ι : Type*} [DecidableEq ι]

/-- **Finite-range specification data** on an arbitrary site
type: couplings `J`, field `h`, and a finite neighbourhood
`nbr i` per site, with `J` supported on the neighbourhood
and vanishing on the diagonal. No finiteness, countability,
or symmetry of `ι` or `J` is assumed. -/
structure FiniteRangeSpec (ι : Type*) [DecidableEq ι] where
  J : ι → ι → ℝ
  h : ι → ℝ
  nbr : ι → Finset ι
  support : ∀ i j, j ∉ nbr i → J i j = 0
  diag : ∀ i, J i i = 0

/-- **Local field on the infinite configuration space:**
a finite sum over the neighbourhood of `i` only. -/
noncomputable def infField (D : FiniteRangeSpec ι) (i : ι)
    (σ : ι → Bool) : ℝ :=
  (∑ j ∈ D.nbr i, D.J i j * isingSpin (σ j)) + D.h i

/-- **Infinite-volume single-site specification:** the
probability that site `i` is `true` in the configuration
`σ : ι → Bool`, from the finite-range field at `i`. -/
noncomputable def infCondProb (D : FiniteRangeSpec ι) (i : ι)
    (σ : ι → Bool) : ℝ :=
  (1 + Real.tanh (infField D i σ)) / 2

/-- The specification as a kernel on the infinite
configuration space: the probability of the bit `b` at site
`i` given the whole configuration `σ`. Only the finite
neighbourhood of `i` is ever read. -/
noncomputable def infKernel (D : FiniteRangeSpec ι) (i : ι)
    (σ : ι → Bool) (b : Bool) : ℝ :=
  if b then infCondProb D i σ else 1 - infCondProb D i σ

theorem infCondProb_mem (D : FiniteRangeSpec ι) (i : ι)
    (σ : ι → Bool) :
    0 < infCondProb D i σ ∧ infCondProb D i σ < 1 := by
  unfold infCondProb
  have ht := abs_lt.mp (Real.abs_tanh_lt_one (infField D i σ))
  constructor <;> linarith [ht.1, ht.2]

theorem infKernel_pos (D : FiniteRangeSpec ι) (i : ι)
    (σ : ι → Bool) (b : Bool) :
    0 < infKernel D i σ b := by
  unfold infKernel
  have hp := infCondProb_mem D i σ
  cases b <;> simp [hp.1, hp.2]

theorem infKernel_nonneg (D : FiniteRangeSpec ι) (i : ι)
    (σ : ι → Bool) (b : Bool) :
    0 ≤ infKernel D i σ b :=
  (infKernel_pos D i σ b).le

/-- The infinite kernel is a probability in the bit: the
two bit masses sum to `1`. -/
theorem infKernel_sum (D : FiniteRangeSpec ι) (i : ι)
    (σ : ι → Bool) :
    ∑ b, infKernel D i σ b = 1 := by
  rw [Fintype.sum_bool]
  unfold infKernel
  simp

/-- **The infinite field reads only the configuration off
`i`:** two configurations agreeing at every `j ≠ i` give
the same field at `i`. The diagonal term is the only place
`σ i` could enter, and it vanishes by `D.diag`. -/
theorem infField_eq_of_agree_ne (D : FiniteRangeSpec ι)
    (i : ι) {σ τ : ι → Bool}
    (hagree : ∀ j, j ≠ i → σ j = τ j) :
    infField D i σ = infField D i τ := by
  unfold infField
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hji : j = i
  · subst hji
    rw [D.diag j, zero_mul, zero_mul]
  · rw [hagree j hji]

/-- **The infinite field is finite-range:** two
configurations agreeing on the neighbourhood `nbr i` give
the same field at `i`, whatever they do elsewhere. -/
theorem infField_eq_of_agree_nbr (D : FiniteRangeSpec ι)
    (i : ι) {σ τ : ι → Bool}
    (hagree : ∀ j ∈ D.nbr i, σ j = τ j) :
    infField D i σ = infField D i τ := by
  unfold infField
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [hagree j hj]

theorem infCondProb_eq_of_agree_ne (D : FiniteRangeSpec ι)
    (i : ι) {σ τ : ι → Bool}
    (hagree : ∀ j, j ≠ i → σ j = τ j) :
    infCondProb D i σ = infCondProb D i τ := by
  unfold infCondProb
  rw [infField_eq_of_agree_ne D i hagree]

theorem infKernel_eq_of_agree_ne (D : FiniteRangeSpec ι)
    (i : ι) {σ τ : ι → Bool}
    (hagree : ∀ j, j ≠ i → σ j = τ j) (b : Bool) :
    infKernel D i σ b = infKernel D i τ b := by
  unfold infKernel
  rw [infCondProb_eq_of_agree_ne D i hagree]

end Specification

/-! ## Gluing finite interiors to infinite exteriors -/

section Glue

variable {ι : Type*} [DecidableEq ι]

/-- Glue an interior configuration `τ` on a finite volume
`V` to an infinite exterior configuration `η`: inside `V`
the glued configuration is `τ`, outside it is `η`. -/
def infGlue (V : Finset ι) (η : ι → Bool) (τ : ↥V → Bool) :
    ι → Bool :=
  fun a => if h : a ∈ V then τ ⟨a, h⟩ else η a

theorem infGlue_apply_mem (V : Finset ι) (η : ι → Bool)
    (τ : ↥V → Bool) {a : ι} (ha : a ∈ V) :
    infGlue V η τ a = τ ⟨a, ha⟩ :=
  dif_pos ha

theorem infGlue_apply_not_mem (V : Finset ι) (η : ι → Bool)
    (τ : ↥V → Bool) {a : ι} (ha : a ∉ V) :
    infGlue V η τ a = η a :=
  dif_neg ha

/-- Gluing depends on the exterior only outside the volume:
exteriors agreeing off `V` glue identically. -/
theorem infGlue_eq_of_agree_outside (V : Finset ι)
    {η η' : ι → Bool} (τ : ↥V → Bool)
    (hagree : ∀ j, j ∉ V → η j = η' j) :
    infGlue V η τ = infGlue V η' τ := by
  funext a
  by_cases ha : a ∈ V
  · rw [infGlue_apply_mem V η τ ha, infGlue_apply_mem V η' τ ha]
  · rw [infGlue_apply_not_mem V η τ ha,
      infGlue_apply_not_mem V η' τ ha, hagree a ha]

end Glue

/-! ## The finite field at a glued configuration is the
infinite field -/

section FieldGlue

variable {ι : Type*} [DecidableEq ι] (D : FiniteRangeSpec ι)

/-- **Finite field = infinite field at a glued
configuration.** If the whole neighbourhood of `i` lies in
the finite volume `V`, then the infinite field at any glued
configuration `infGlue V η τ` equals the finite-volume
rest-field of `τ` at `i`: terms outside the neighbourhood
vanish by `D.support`, the diagonal term vanishes by
`D.diag`, and inside the neighbourhood the glued
configuration is `τ`. The exterior `η` is arbitrary — it is
never read, because the neighbourhood is already inside
`V`. -/
theorem infField_infGlue_eq_dlrField {V : Finset ι} {i : ι}
    (hi : i ∈ V) (hsub : D.nbr i ⊆ V) (η : ι → Bool)
    (τ : ↥V → Bool) :
    infField D i (infGlue V η τ)
      = dlrField (volJ D.J V) (volh D.h V) ⟨i, hi⟩
          (fun j => τ j.1) := by
  haveI : Nonempty ↥V := ⟨⟨i, hi⟩⟩
  have hdiagV : volJ D.J V ⟨i, hi⟩ ⟨i, hi⟩ = 0 := D.diag i
  have hA : (∑ j ∈ D.nbr i, D.J i j * isingSpin (infGlue V η τ j))
      = ∑ j ∈ V, D.J i j * isingSpin (infGlue V η τ j) :=
    Finset.sum_subset hsub (fun j _ hjnot => by
      rw [D.support i j hjnot, zero_mul])
  have hB : (∑ j : ↥V, volJ D.J V ⟨i, hi⟩ j * isingSpin (τ j))
      = ∑ j ∈ V, D.J i j * isingSpin (infGlue V η τ j) := by
    have hin : (∑ j : ↥V, D.J i j.1
          * isingSpin (infGlue V η τ j.1))
        = ∑ j ∈ V, D.J i j * isingSpin (infGlue V η τ j) :=
      Finset.sum_coe_sort V
        (fun j : ι => D.J i j * isingSpin (infGlue V η τ j))
    rw [← hin]
    apply Finset.sum_congr rfl
    intro j _
    rw [infGlue_apply_mem V η τ j.2]
    rfl
  unfold infField
  rw [dlrField_eq_of_diag hdiagV τ, hB, ← hA]
  rfl

/-- The infinite specification at a glued join equals the
finite specification at the corresponding rest, whenever
the neighbourhood lies in the volume. -/
theorem infCondProb_infGlue_join {V : Finset ι} (i : ↥V)
    (hsub : D.nbr i.1 ⊆ V) (η : ι → Bool) (b : Bool)
    (r : {j // j ≠ i} → Bool) :
    infCondProb D i.1 (infGlue V η (dlrJoin i (b, r)))
      = dlrCondProb (volJ D.J V) (volh D.h V) i r := by
  haveI : Nonempty ↥V := ⟨i⟩
  have hfun : (fun j : {j // j ≠ i} => (dlrJoin i (b, r)) j.1)
      = r := by
    funext ⟨j, hj⟩
    exact dlrJoin_ne i b r hj
  unfold infCondProb dlrCondProb
  rw [infField_infGlue_eq_dlrField D i.2 hsub η
    (dlrJoin i (b, r)), hfun]

end FieldGlue

/-! ## The finite-volume kernel on an infinite exterior -/

section VolKernel

variable {ι : Type*} [DecidableEq ι] (D : FiniteRangeSpec ι)

/-- **Finite-volume specification exponent** for the volume
`V`, exterior `η : ι → Bool`, interior `τ`: internal pairs
with the `(1/2)` double-count factor, the field term, and
the surface sum over the finite neighbourhoods outside `V`,
evaluated at `η`. All sums are finite. -/
noncomputable def volSpecExponent (V : Finset ι)
    (η : ι → Bool) (τ : ↥V → Bool) : ℝ :=
  (1 / 2) * ∑ a : ↥V, ∑ j : ↥V,
      D.J a.1 j.1 * isingSpin (τ a) * isingSpin (τ j)
    + ∑ a : ↥V, D.h a.1 * isingSpin (τ a)
    + ∑ a : ↥V, ∑ j ∈ D.nbr a.1 \ V,
        D.J a.1 j * isingSpin (τ a) * isingSpin (η j)

noncomputable def volSpecWeight (V : Finset ι) (η : ι → Bool)
    (τ : ↥V → Bool) : ℝ :=
  Real.exp (volSpecExponent D V η τ)

noncomputable def volSpecPartition (V : Finset ι)
    (η : ι → Bool) : ℝ :=
  ∑ τ, volSpecWeight D V η τ

/-- **The finite-volume kernel of the infinite
specification:** the normalised Gibbs law of the volume `V`
given the infinite exterior `η`, through the finite
neighbourhood sums only. -/
noncomputable def volKernel (V : Finset ι) (η : ι → Bool)
    (τ : ↥V → Bool) : ℝ :=
  volSpecWeight D V η τ / volSpecPartition D V η

theorem volSpecPartition_pos (V : Finset ι) (η : ι → Bool) :
    0 < volSpecPartition D V η := by
  unfold volSpecPartition volSpecWeight
  apply Finset.sum_pos (fun τ _ => Real.exp_pos _)
  exact ⟨fun _ => false, Finset.mem_univ _⟩

theorem volKernel_pos (V : Finset ι) (η : ι → Bool)
    (τ : ↥V → Bool) :
    0 < volKernel D V η τ :=
  div_pos (Real.exp_pos _) (volSpecPartition_pos D V η)

/-- Every finite-volume kernel of the infinite
specification is a probability law, at every volume and
every infinite exterior. -/
theorem volKernel_prob (V : Finset ι) (η : ι → Bool) :
    FiniteProb (volKernel D V η) where
  nonneg τ := (volKernel_pos D V η τ).le
  sum_one := by
    unfold volKernel
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt (volSpecPartition_pos D V η))

/-- The finite-volume exponent reads the exterior only
outside the volume — indeed only at neighbourhood sites
outside it, since the surface sum ranges over `nbr a \ V`. -/
theorem volSpecExponent_eq_of_agree_outside (V : Finset ι)
    {η η' : ι → Bool} (τ : ↥V → Bool)
    (hagree : ∀ j, j ∉ V → η j = η' j) :
    volSpecExponent D V η τ = volSpecExponent D V η' τ := by
  unfold volSpecExponent
  congr 2
  funext a
  apply Finset.sum_congr rfl
  intro j hj
  have hjV : j ∉ V := (Finset.mem_sdiff.mp hj).2
  rw [hagree j hjV]

theorem volKernel_eq_of_agree_outside (V : Finset ι)
    {η η' : ι → Bool}
    (hagree : ∀ j, j ∉ V → η j = η' j) :
    volKernel D V η = volKernel D V η' := by
  funext τ
  unfold volKernel volSpecWeight volSpecPartition
  rw [volSpecExponent_eq_of_agree_outside D V τ hagree]
  congr 1
  apply Finset.sum_congr rfl
  intro τ' _
  unfold volSpecWeight
  rw [volSpecExponent_eq_of_agree_outside D V τ' hagree]

end VolKernel

/-! ## Spec-consistent families and the infinite DLR
identities -/

section InfiniteDLR

variable {ι : Type*} [DecidableEq ι] (D : FiniteRangeSpec ι)

/-- **Spec-consistent family:** a consistent family whose
finite law at every volume carries the finite DLR
conditional package for the volume restrictions of the
finite-range specification `(D.J, D.h)`. -/
def SpecConsistentFamily (fam : ConsistentFamily ι) : Prop :=
  FiniteDLRCondFamily D.J D.h fam

/-- **Real-mass cylinder DLR identity, infinite-spec form.**
Under spec-consistency, at every finite volume `V`, site
`i : ↥V` whose neighbourhood lies in `V`, rest `r`, and
every infinite exterior extension `η`, the true-join mass is
the rest mass times the **infinite** specification value at
the glued configuration. The value does not depend on the
chosen extension `η`: its field is read inside `V`. -/
theorem infiniteDLR_cylinder_real_infSpec
    (fam : ConsistentFamily ι)
    (hfam : SpecConsistentFamily D fam)
    (V : Finset ι) (i : ↥V) (hsub : D.nbr i.1 ⊆ V)
    (r : {j // j ≠ i} → Bool) (η : ι → Bool) :
    fam.μ V (dlrJoin i (true, r))
      = (fam.μ V (dlrJoin i (true, r))
          + fam.μ V (dlrJoin i (false, r)))
        * infCondProb D i.1
            (infGlue V η (dlrJoin i (true, r))) := by
  rw [infCondProb_infGlue_join D i hsub η true r]
  exact dlrLimitEquation_shadow fam hfam V i r

/-- **Cylinder DLR identity for the projective limit,
infinite-spec form.** The same identity read on the
cylinders of any projective limit `μ∞` of the family, in
`ℝ≥0∞`: the limit's true-join cylinder mass is the sum of
its two join cylinder masses times `ofReal` of the infinite
specification value at any glued extension. -/
theorem infiniteDLR_cylinder_infSpec [Countable ι]
    (fam : ConsistentFamily ι)
    (hfam : SpecConsistentFamily D fam)
    {μlim : Measure (∀ i : ι, Bool)}
    (hlim : IsDLRLimitShadow fam μlim)
    (V : Finset ι) (i : ↥V) (hsub : D.nbr i.1 ⊆ V)
    (r : {j // j ≠ i} → Bool) (η : ι → Bool) :
    μlim (cylinder V {dlrJoin i (true, r)})
      = (μlim (cylinder V {dlrJoin i (true, r)})
          + μlim (cylinder V {dlrJoin i (false, r)}))
        * ENNReal.ofReal (infCondProb D i.1
            (infGlue V η (dlrJoin i (true, r)))) := by
  rw [infCondProb_infGlue_join D i hsub η true r]
  exact dlrLimitEquation_cylinder fam hfam hlim V i r

/-- **Magnetization DLR equation, infinite-field form.**
The seat magnetization at `(V, i)` is the seat expectation
of `tanh` of the **infinite** field at the glued
configurations, for any exterior `η`, whenever the
neighbourhood of `i` lies in `V`. -/
theorem infiniteDLR_magnet_infField
    (fam : ConsistentFamily ι)
    (hfam : SpecConsistentFamily D fam)
    (V : Finset ι) (i : ↥V) (hsub : D.nbr i.1 ⊆ V)
    (η : ι → Bool) :
    dlrMagnet (fam.μ V) i
      = ∑ τ, fam.μ V τ
          * Real.tanh (infField D i.1 (infGlue V η τ)) := by
  rw [dlrLimitMagnet_eq_expect_tanh fam hfam V i]
  apply Finset.sum_congr rfl
  intro τ _
  congr 1
  rw [infField_infGlue_eq_dlrField D i.2 hsub η τ]

/-- **Infinite-volume DLR state (specification form):** a
measure on `ι → Bool` which is the projective limit of the
spec-consistent family and whose cylinders satisfy the DLR
identity with the infinite specification at every finite
volume, site with neighbourhood in the volume, rest, and
exterior extension. -/
def IsInfiniteDLR (fam : ConsistentFamily ι)
    (μlim : Measure (∀ i : ι, Bool)) : Prop :=
  IsDLRLimitShadow fam μlim
    ∧ ∀ (V : Finset ι) (i : ↥V), D.nbr i.1 ⊆ V →
        ∀ (r : {j // j ≠ i} → Bool) (η : ι → Bool),
          μlim (cylinder V {dlrJoin i (true, r)})
            = (μlim (cylinder V {dlrJoin i (true, r)})
                + μlim (cylinder V {dlrJoin i (false, r)}))
              * ENNReal.ofReal (infCondProb D i.1
                  (infGlue V η (dlrJoin i (true, r))))

/-- **Existence of the infinite-volume DLR state.** Every
spec-consistent family on a countable site type has a
projective-limit probability measure satisfying the
infinite-specification cylinder DLR identities at all
finite volumes. -/
theorem exists_infiniteDLR [Countable ι]
    (fam : ConsistentFamily ι)
    (hfam : SpecConsistentFamily D fam) :
    ∃ μlim : Measure (∀ i : ι, Bool),
      IsInfiniteDLR D fam μlim ∧ IsProbabilityMeasure μlim := by
  obtain ⟨μlim, hlim, hprob⟩ := exists_dlrLimitShadow fam
  exact ⟨μlim, ⟨hlim, fun V i hsub r η =>
    infiniteDLR_cylinder_infSpec D fam hfam hlim V i hsub r η⟩,
    hprob⟩

/-- Any infinite DLR state of a spec-consistent family is
its unique projective limit: two such states coincide. -/
theorem infiniteDLR_unique [Countable ι]
    (fam : ConsistentFamily ι)
    {μlim νlim : Measure (∀ i : ι, Bool)}
    (hμ : IsInfiniteDLR D fam μlim)
    (hν : IsInfiniteDLR D fam νlim) :
    μlim = νlim :=
  dlrLimitShadow_unique fam hμ.1 hν.1

end InfiniteDLR

/-! ## Kills: inconsistent and frozen families -/

section Kills

/-- **Kill, general form: an inconsistent family has no
infinite DLR state.** A family of real probability laws
that is not `FVConsistent` admits no projective limit of
its seat measures, hence no measure on the infinite
configuration space can carry its cylinder DLR identities:
the identities are read off cylinders, and there are no
cylinders to read them off. -/
theorem no_infiniteDLR_of_not_consistent {ι : Type*}
    [DecidableEq ι]
    {μ : ∀ V : Finset ι, (↥V → Bool) → ℝ}
    (hprob : ∀ V, FiniteProb (μ V))
    (hnc : ¬ FVConsistent μ) :
    ¬ ∃ μlim : Measure (∀ i : ι, Bool),
        IsProjectiveLimit (α := fun _ : ι => Bool) μlim
          (fun V : Finset ι => boolMeasure (μ V)) :=
  no_projectiveLimit_of_not_consistent hprob hnc

/-- **Kill: `fvBad` has no infinite DLR state.** The bad
two-site family is a probability law at every volume, but
no consistent family has it as its underlying family, so
no projective limit and no infinite-specification DLR
identity exist for it. -/
theorem fvBad_no_infiniteDLRState :
    ¬ ∃ (fam : ConsistentFamily (Fin 2)),
        fam.μ = fvBad
          ∧ ∃ μlim : Measure (∀ i : Fin 2, Bool),
              IsDLRLimitShadow fam μlim := by
  rintro ⟨fam, hμ, -⟩
  apply fvBad_not_consistent
  intro W V h σ
  have h := fam.consistent h σ
  rw [hμ] at h
  exact h

/-- **Kill: the frozen Dirac family is spec-consistent for
no specification.** `zeroFamily` — Dirac at all-`false` at
every volume — is consistent and has a projective limit
(the Dirac mass at all-`false`), but for every finite-range
specification `D` it fails the finite DLR package: at a
singleton volume `{i₀}` its true-join mass is `0`, its
false-join mass is `1`, and the DLR equation would read
`0 = 1 · dlrCondProb`, impossible since a specification
value lies strictly in `(0, 1)`. A frozen law is never an
infinite-volume DLR state for a genuine specification:
the specification kernel is never frozen. -/
theorem zeroFamily_not_specConsistent {ι : Type*}
    [DecidableEq ι] [Nonempty ι] (D : FiniteRangeSpec ι) :
    ¬ SpecConsistentFamily D zeroFamily := by
  intro hfam
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  classical
  let V : Finset ι := {i₀}
  let i : ↥V := ⟨i₀, Finset.mem_singleton_self i₀⟩
  haveI : Nonempty ↥V := ⟨i⟩
  let r : {j // j ≠ i} → Bool := fun _ => false
  have heq := (hfam V).1 i r
  have htrue : dlrJoin i (true, r) = (fun _ : ↥V => true) := by
    funext ⟨x, hx⟩
    have hxi : (⟨x, hx⟩ : ↥V) = i :=
      Subtype.ext (Finset.mem_singleton.mp hx)
    rw [hxi]
    exact dlrJoin_self i true r
  have hfalse : dlrJoin i (false, r) = (fun _ : ↥V => false) := by
    funext ⟨x, hx⟩
    have hxi : (⟨x, hx⟩ : ↥V) = i :=
      Subtype.ext (Finset.mem_singleton.mp hx)
    rw [hxi]
    exact dlrJoin_self i false r
  have hmt : zeroFamily.μ V (dlrJoin i (true, r)) = 0 := by
    rw [htrue]
    show fvDirac (fun _ : ↥V => false) (fun _ : ↥V => true) = 0
    unfold fvDirac
    rw [if_neg]
    intro hcon
    have happ := congrFun hcon i
    exact (by decide : ¬ (true : Bool) = false) happ
  have hmf : zeroFamily.μ V (dlrJoin i (false, r)) = 1 := by
    rw [hfalse]
    show fvDirac (fun _ : ↥V => false) (fun _ : ↥V => false) = 1
    unfold fvDirac
    rw [if_pos rfl]
  rw [hmt, hmf, zero_add, one_mul] at heq
  have hp := (dlrCondProb_mem (J := volJ D.J V) (h := volh D.h V)
    i r).1
  linarith

/-- **Kill, restated: the frozen-boundary family is not an
infinite DLR state either.** Reading the specification
kernels with one frozen boundary condition `ηT` as a family
of laws indexed by volume gives `bcFamily Jc 0 ηT`, which is
not `FVConsistent`; by `no_infiniteDLR_of_not_consistent`
it has no projective limit. Freezing the exterior kills
consistency; freezing the law kills the DLR equation; the
specification survives only as a kernel re-evaluated at
each configuration's own exterior. -/
theorem kill_frozen_boundary_not_infiniteDLR :
    ¬ FVConsistent (bcFamily Jc 0 ηT) :=
  bcFamily_Jc_not_consistent

end Kills

end ThetLogos
