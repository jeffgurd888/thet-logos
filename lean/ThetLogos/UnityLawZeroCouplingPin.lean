import ThetLogos.GibbsProjectiveFamilySeatPin
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# ThetLogos.UnityLawZeroCouplingPin

**T-RESTR-1: the unity law at zero coupling, constructed.**
Scope: `continuum-first-restriction-scope-2026-12-27.md` §1
(bridge program, Barrier 02 — Continuum, ONLY). Chairs as
ruled by Zero, 2026-12-27 23:55 EST ("ruled as they stand
and build"): C-1 the DLR unity law is the continuum
candidate (no posited external continuum algebra, no new
axioms); C-2 the governing sense of "measurement of" is
conditional/DLR, with the marginal sense at zero coupling —
THIS brick is the marginal-at-zero-coupling half; C-3 one
fixed β, riding inside the in-tree exponent as in
`GibbsProjectiveFamilySeatPin`.

**Construction.** The ambient site type `ι` is arbitrary —
in particular it may be genuinely infinite (a corollary
below instantiates `ι = ℕ`). The single-site law at site
`a` is the bench's own free law: mass `fw h a b / fz h a`,
with `fw`/`fz` exactly the single-site weight and partition
of `GibbsProjectiveFamilySeatPin`. The unity law is
Mathlib's infinite product measure
(`MeasureTheory.Measure.infinitePi`) of the single-site
probability measures — a real measure on the full
configuration space `ι → Bool`, not a finite ambient in
disguise and not a projective limit asserted to exist.

**K-RESTR-VACUOUS, named and discharged on the face:** the
unity law is NOT defined by the marginal property it is
meant to have. It is defined as an explicit infinite
product of explicit single-site measures; the marginal
property is then *proved* (`unityLaw_map_restrict`, via
Mathlib's `Measure.infinitePi_map_restrict`, whose own
proof rests on the product characterisation of
`infinitePi`). Existence here is constructed, not defined.

**What is proved.**

* *The single-site law is a law:* `siteMass h a` is
  nonnegative and sums to `1` over `Bool`
  (`siteMass_nonneg`, `siteMass_sum_one`), hence gives a
  `PMF` (`sitePMF`) and a probability measure
  (`siteMeasure`) whose singleton masses are the bench's
  masses (`siteMeasure_apply_singleton`).
* *The unity law is a probability measure*
  (`unityLaw_isProbabilityMeasure`).
* *Marginals, measure form (HEADLINE):* for every finite
  volume `V`, the pushforward of the unity law under
  restriction to `V` is exactly the finite product measure
  of the single-site laws (`unityLaw_map_restrict`).
* *Marginals, mass form:* the mass the unity law's
  marginal assigns to a configuration `σ` on `V` is the
  product of the single-site masses
  (`unityLaw_marginal_singleton`), and its real-valued
  mass function `unityMarg` is a `FiniteProb` law in the
  bench's own sense (`unityMarg_prob`) with the product
  formula `unityMarg_eq`.
* *Bridge to the bench's own law:* on any finite ambient
  (`[Fintype ι]` — the only place `bcGibbs` is defined,
  since its boundary term sums over the finite ambient's
  complement), the unity law's marginal mass function is
  *equal* to the bench's boundary-conditioned Gibbs law at
  zero coupling, for every boundary condition `η`:
  `unityMarg_eq_bcGibbs`, and in measure form
  `unityLaw_marginal_eq_bcGibbs`. The mass formula the
  infinite law marginalises to is the same formula
  (`∏ fw / ∏ fz`, by `bcGibbs_zero_product`) on every
  ambient where the bench's law exists. Together with
  `bcFamily_zero_consistent`, the finite seats of the
  projective family are exactly the marginals of the one
  constructed law — at zero coupling, in the marginal
  sense, per chair C-2.

**Frontier / not claimed:** the conditional (DLR) sense —
that is T-RESTR-2, not built here; nonzero coupling — the
in-tree obstruction of `GibbsProjectiveFamilySeatPin`
stands untouched, and no unity law at `J ≠ 0` is
constructed, claimed, or named; Barrier 01
(correspondence: that Nature's continuum is this object)
untouched and FRONTIER; any continuum limit, ℝ⁴ object,
dynamics, phase transition, Yang–Mills, or Clay statement.
One constructed product law, its proved marginals, and
their proved identity with the bench's zero-coupling
finite laws — that is the whole face.

**Grade: NO CLAIM · dials 1/4, move 0.**
-/

namespace ThetLogos

section ZeroCoupling

variable {ι : Type*} [DecidableEq ι]

/-! ## The single-site law -/

/-- The bench's single-site free law at site `a`: the mass
of spin `b` is the free weight over the free partition,
`fw h a b / fz h a`, with `fw`/`fz` as in
`GibbsProjectiveFamilySeatPin`. -/
noncomputable def siteMass (h : ι → ℝ) (a : ι) (b : Bool) : ℝ :=
  fw h a b / fz h a

/-- The single-site partition is positive. (The in-tree
`fz_pos` carries its section's `[Fintype ι]`; this is the
same proof over `Bool` alone, which is all the sum needs,
so the present file — whose ambient is arbitrary — can use
it.) -/
theorem sitePartition_pos (h : ι → ℝ) (a : ι) : 0 < fz h a := by
  unfold fz fw
  apply Finset.sum_pos (fun b _ => Real.exp_pos _)
  exact ⟨true, Finset.mem_univ _⟩

theorem siteMass_nonneg (h : ι → ℝ) (a : ι) (b : Bool) :
    0 ≤ siteMass h a b := by
  unfold siteMass fw
  exact div_nonneg (Real.exp_nonneg _) (sitePartition_pos h a).le

/-- The single-site masses sum to `1`: the single-site law
is a probability law. -/
theorem siteMass_sum_one (h : ι → ℝ) (a : ι) :
    ∑ b, siteMass h a b = 1 := by
  unfold siteMass
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (sitePartition_pos h a))

/-- The single-site law as a probability mass function. -/
noncomputable def sitePMF (h : ι → ℝ) (a : ι) : PMF Bool :=
  PMF.ofFinset (fun b => ENNReal.ofReal (siteMass h a b)) Finset.univ
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun b _ => siteMass_nonneg h a b), siteMass_sum_one,
        ENNReal.ofReal_one])
    (fun b hb => (hb (Finset.mem_univ b)).elim)

@[simp]
theorem sitePMF_apply (h : ι → ℝ) (a : ι) (b : Bool) :
    sitePMF h a b = ENNReal.ofReal (siteMass h a b) := by
  simp [sitePMF]

/-- The single-site law as a probability measure on
`Bool`. -/
noncomputable def siteMeasure (h : ι → ℝ) (a : ι) :
    MeasureTheory.Measure Bool :=
  (sitePMF h a).toMeasure

instance {h : ι → ℝ} {a : ι} :
    MeasureTheory.IsProbabilityMeasure (siteMeasure h a) :=
  PMF.toMeasure.isProbabilityMeasure _

theorem siteMeasure_apply_singleton (h : ι → ℝ) (a : ι)
    (b : Bool) :
    siteMeasure h a {b} = ENNReal.ofReal (siteMass h a b) := by
  show (sitePMF h a).toMeasure {b} = _
  rw [PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton b), sitePMF_apply]

/-! ## The unity law at zero coupling -/

/-- **The unity law at zero coupling:** the infinite
product, over all sites of the (arbitrary, possibly
infinite) ambient `ι`, of the single-site free laws. A
measure on the full configuration space `ι → Bool`,
constructed by Mathlib's `Measure.infinitePi` — not
defined by any property it is meant to have
(K-RESTR-VACUOUS discharged on the face of the header). -/
noncomputable def unityLaw (h : ι → ℝ) :
    MeasureTheory.Measure (ι → Bool) :=
  MeasureTheory.Measure.infinitePi (fun a => siteMeasure h a)

theorem unityLaw_isProbabilityMeasure (h : ι → ℝ) :
    MeasureTheory.IsProbabilityMeasure (unityLaw h) := by
  unfold unityLaw
  infer_instance

/-- **Marginals of the unity law, measure form
(HEADLINE).** For every finite volume `V`, the pushforward
of the unity law under restriction of configurations to
`V` is exactly the finite product measure of the
single-site laws on `V`. -/
theorem unityLaw_map_restrict (h : ι → ℝ) (V : Finset ι) :
    (unityLaw h).map (Finset.restrict V)
      = MeasureTheory.Measure.pi
        (fun a : ↥V => siteMeasure h a) := by
  unfold unityLaw
  exact MeasureTheory.Measure.infinitePi_map_restrict
    (fun a => siteMeasure h a)

/-- **Marginals of the unity law, mass form.** The mass
that the unity law's marginal on `V` assigns to the
configuration `σ` is the product over the sites of `V` of
the single-site masses. -/
theorem unityLaw_marginal_singleton (h : ι → ℝ) (V : Finset ι)
    (σ : ↥V → Bool) :
    (unityLaw h).map (Finset.restrict V) {σ}
      = ∏ a : ↥V, ENNReal.ofReal (siteMass h a (σ a)) := by
  rw [unityLaw_map_restrict, MeasureTheory.Measure.pi_singleton]
  exact Finset.prod_congr rfl
    (fun a _ => siteMeasure_apply_singleton h a (σ a))

/-- The real-valued mass function of the unity law's
marginal on `V`: the bench-side face of the marginal, in
the same currency as `FiniteProb` and `fvMarg`. -/
noncomputable def unityMarg (h : ι → ℝ) (V : Finset ι)
    (σ : ↥V → Bool) : ℝ :=
  ((unityLaw h).map (Finset.restrict V) {σ}).toReal

/-- The marginal mass function is the product of the
single-site masses. -/
theorem unityMarg_eq (h : ι → ℝ) (V : Finset ι)
    (σ : ↥V → Bool) :
    unityMarg h V σ = ∏ a : ↥V, siteMass h a (σ a) := by
  have hprod : ∏ a : ↥V, ENNReal.ofReal (siteMass h a (σ a))
      = ENNReal.ofReal (∏ a : ↥V, siteMass h a (σ a)) :=
    (ENNReal.ofReal_prod_of_nonneg
      (fun (a : ↥V) _ => siteMass_nonneg h a (σ a))).symm
  unfold unityMarg
  rw [unityLaw_marginal_singleton, hprod]
  exact ENNReal.toReal_ofReal
    (Finset.prod_nonneg
      (fun a _ => siteMass_nonneg h a (σ a)))

/-- The unity law's marginal on every finite volume is a
probability law in the bench's own `FiniteProb` sense. -/
theorem unityMarg_prob (h : ι → ℝ) (V : Finset ι) :
    FiniteProb (unityMarg h V) where
  nonneg σ := by
    rw [unityMarg_eq]
    exact Finset.prod_nonneg
      (fun a _ => siteMass_nonneg h a (σ a))
  sum_one := by
    calc ∑ σ, unityMarg h V σ
        = ∑ σ, ∏ a : ↥V, siteMass h a (σ a) :=
          Finset.sum_congr rfl (fun σ _ => unityMarg_eq h V σ)
      _ = ∏ a : ↥V, ∑ b, siteMass h a b := by
          symm
          rw [Finset.prod_univ_sum
            (fun _ : ↥V => (Finset.univ : Finset Bool))
            (fun a b => siteMass h (a : ι) b), Fintype.piFinset_univ]
      _ = ∏ _a : ↥V, (1 : ℝ) :=
          Finset.prod_congr rfl (fun a _ => siteMass_sum_one h a)
      _ = 1 := Finset.prod_const_one

end ZeroCoupling

/-! ## Bridge: on a finite ambient, the marginal IS `bcGibbs` at `J = 0` -/

section FiniteAmbient

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Bridge to the bench's own law.** On a finite ambient
— the only place `bcGibbs` is defined — the unity law's
marginal mass function on every volume `V` equals the
bench's boundary-conditioned Gibbs law at zero coupling,
for every boundary condition `η` (which the zero-coupling
law does not see, by `bcGibbs_zero_eta`). The theorem is
about `bcGibbs 0 h η V` itself, via its proved product
form `bcGibbs_zero_product`. -/
theorem unityMarg_eq_bcGibbs (h : ι → ℝ) (η : ι → Bool)
    (V : Finset ι) (σ : ↥V → Bool) :
    unityMarg h V σ = bcGibbs 0 h η V σ := by
  rw [unityMarg_eq, bcGibbs_zero_product]
  show (∏ a : ↥V, (fw h a (σ a) / fz h a))
      = (∏ a : ↥V, fw h a (σ a)) / ∏ a : ↥V, fz h a
  exact Finset.prod_div_distrib _ _

/-- **Bridge, measure form.** The unity law's marginal
measure assigns to the singleton `{σ}` exactly the
`ENNReal.ofReal` of the bench's zero-coupling Gibbs mass. -/
theorem unityLaw_marginal_eq_bcGibbs (h : ι → ℝ)
    (η : ι → Bool) (V : Finset ι) (σ : ↥V → Bool) :
    (unityLaw h).map (Finset.restrict V) {σ}
      = ENNReal.ofReal (bcGibbs 0 h η V σ) := by
  have hprod : ENNReal.ofReal (bcGibbs 0 h η V σ)
      = ∏ a : ↥V, ENNReal.ofReal (siteMass h a (σ a)) := by
    rw [← unityMarg_eq_bcGibbs h η V σ, unityMarg_eq]
    exact ENNReal.ofReal_prod_of_nonneg
      (fun (a : ↥V) _ => siteMass_nonneg h a (σ a))
  rw [hprod, unityLaw_marginal_singleton]

end FiniteAmbient

/-! ## The honest infinite ambient, instantiated -/

section NatAmbient

/-- The marginal formula at the genuinely infinite
ambient `ι = ℕ`: the unity law on `ℕ → Bool` marginalises
to the product of single-site masses on every finite
volume. No finite ambient is hiding in the construction. -/
theorem unityMarg_eq_nat (h : ℕ → ℝ) (V : Finset ℕ)
    (σ : ↥V → Bool) :
    unityMarg h V σ = ∏ a : ↥V, siteMass h a (σ a) :=
  unityMarg_eq h V σ

/-- The unity law on `ℕ → Bool` is a probability
measure. -/
theorem unityLaw_nat_isProbabilityMeasure (h : ℕ → ℝ) :
    MeasureTheory.IsProbabilityMeasure (unityLaw (ι := ℕ) h) :=
  unityLaw_isProbabilityMeasure h

end NatAmbient

end ThetLogos
