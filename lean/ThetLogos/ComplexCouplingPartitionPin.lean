import ThetLogos.LatticeAnalyticity
import Mathlib.Tactic

/-!
# ThetLogos.ComplexCouplingPartitionPin — the complex partition function's basic package, completed (MT-TRG-1 (a)–(b), lane grade)

Priced in the TRG-into-ACMD scope memo
(`~/workspace/your_files/trg-into-acmd-scope-2026-12-06.md`, §3 and
§6), fired by Zero's tap. Lane-grade bank only; the census of
record is not moved by this pin. **NO CLAIM · parts of any Clay
statement closed: 0 · dials move 0.**

## What this module is

`LatticeAnalyticity` (Stage 1c-0, census grade) reifies the
complex extension of the finite-lattice Gibbs partition function
as `gibbsDenominatorC σ μG ρ : ℂ → ℂ`,
`∫ U, Complex.exp (−(z * (actionDensity σ ρ U : ℂ)))`, and proves
it complex-analytic at `z = 0` with `gibbsDenominatorC_zero`.
The scope memo's Fisher-zero audit (§3) found three gaps, which
are MT-TRG-1: (a) the agreement of `gibbsDenominatorC` with the
corpus's real partition function `gibbsPartition`
(`LatticeCorrelations`) on real inputs was definitional in
substance but **not a named theorem** anywhere in-tree; (b)
analyticity at `z ≠ 0` — entireness — was not stated or proved
(the global tsum representation `gibbsNumeratorC_eq_tsum` holds
at every `z`, but no re-centering or global analyticity theorem
was in-tree); (c) no fact whatsoever about its zero set.

This brick closes (a) and (b), at the same general `(G, ρ)`
finite seat and in the same variable context as
`LatticeAnalyticity`'s analyticity section:

1. `gibbsDenominatorC_ofReal` — item (a): for real `β`,
   `gibbsDenominatorC (β : ℂ) = (gibbsPartition β : ℂ)`, proved
   from the two definitions; neither existing definition and no
   existing statement is changed.
2. `gibbsDenominatorC_ne_zero_ofReal` — on the real axis the
   complex partition function never vanishes, by transport of
   `gibbsPartition_pos` along item 1. **This is exactly what it
   is: the trivial real-axis shadow — a positive integral of a
   positive weight at a fixed finite volume. It is NOT a
   Fisher-criterion fact** (see the K-TRG-PINCH fence below).
3. `analyticAt_gibbsDenominatorC_all` — item (b), ENTIRENESS,
   landed (the memo's degrade clause was armed and is NOT
   taken): `AnalyticAt ℂ gibbsDenominatorC z` for every
   `z : ℂ`. Proof route: re-centering. At an arbitrary centre
   `z₀`, the weight factors as
   `exp (−zA) = exp (−(z − z₀)A) · exp (−z₀A)`, so
   `gibbsDenominatorC` at `z` is `gibbsNumeratorC` of the
   bounded measurable observable `U ↦ exp (−z₀A U)` evaluated
   at `z − z₀`; the numerator's analyticity at `0` is already
   in-tree (`analyticAt_gibbsNumeratorC`, itself proved from
   the global tsum representation `gibbsNumeratorC_eq_tsum`),
   and translation is analytic. No new radius is certified and
   none is needed: the statement is at every centre.
4. `ComplexCouplingPartitionCard` — the ceiling card
   (a definition, no theorem; its exact wording is in its
   docstring below).

Item (c) is NOT closed by this brick and is not touched: see
the ceiling card.

## The pre-registered kills, on the face

- **K-TRG-COSTUME** — fires if this brick's surviving content
  collapses to renaming: if items 1–3 all failed and only the
  ceiling card remained, the brick would be a costume and die.
  (Items 1–3 landed; the kill stands armed on the face.)
- **K-TRG-PINCH** — fires on any text citing this brick, the
  real-axis shadow (item 2), or `gibbsPartition_pos` as
  evidence toward the Fisher criterion, a non-pinching
  statement, or a gap. The Fisher criterion concerns complex
  zeros, indexed by volume, approaching the real axis in the
  limit; this module is at one fixed finite volume, forms no
  zero set, and studies no zero.
- **K-TRG-O3** — nothing in this brick is an O(3) or O(2)-model
  response. This is the corpus's gauge line at general
  `(G, ρ)`; no NLσM seat exists in-tree and none is built here.

Standing fences: a finite lattice gap is NOT the Clay mass gap
(K-YM-WELD); nothing here is a continuum statement
(K-YM-CONTINUUM); no gap is assumed or concluded (K-YM-ASSUME).

**Finite-volume clause.** Every statement is at fixed finite
`Λ`. No limit — in volume, in spacing, in anything — is taken
or asserted.
-/

namespace ThetLogos

open MeasureTheory Finset
open scoped Matrix ENNReal NNReal Topology

section ComplexCoupling

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
variable (σ : Fin 4 → Equiv.Perm Λ)
variable (μG : Measure G) [IsProbabilityMeasure μG]
  [Measure.IsMulLeftInvariant μG] [Measure.IsMulRightInvariant μG]
  [Measure.IsInvInvariant μG]
variable {d : ℕ} (ρ : G →* ↥(Matrix.unitaryGroup (Fin d) ℂ))

/-- **Item 1 — the agreement theorem (MT-TRG-1 (a)).** For real
`β`, the complex partition function `gibbsDenominatorC`
evaluated at `(β : ℂ)` is the corpus's real partition function
`gibbsPartition β`, coerced to `ℂ`. Proved from the two
definitions (`wilsonAction_eq` puts Stage 0's action in the
form `β * actionDensity` that `gibbsDenominatorC` integrates);
neither definition is changed. -/
theorem gibbsDenominatorC_ofReal (β : ℝ) :
    gibbsDenominatorC σ μG ρ (β : ℂ) = (gibbsPartition σ μG ρ β : ℂ) := by
  unfold gibbsDenominatorC gibbsPartition
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  show Complex.exp (-((β : ℂ) * (actionDensity σ ρ U : ℂ)))
    = (Real.exp (- wilsonAction σ ρ β U) : ℂ)
  rw [Complex.ofReal_exp, wilsonAction_eq σ ρ β U]
  congr 1
  push_cast
  ring

/-- **Item 2 — the real-axis shadow.** On the real axis the
complex partition function never vanishes: transport of
`gibbsPartition_pos` (`LatticeCorrelations`, T1) along item 1.

This is exactly the trivial real-axis shadow of the scope
memo's §3: at each fixed finite volume, `Z(β) > 0` for real
`β` because it is a positive integral of a positive weight.
It is **NOT a Fisher-criterion fact**: the criterion concerns
complex zeros approaching the axis as volume grows, and no
quantifier of it (complex zeros, volume family, limit,
distance) appears here. Citing this theorem toward the Fisher
criterion, a non-pinching statement, or a gap fires
**K-TRG-PINCH**. -/
theorem gibbsDenominatorC_ne_zero_ofReal
    (hρcont : Continuous fun g : G => repMatrix ρ g) (hd : 0 < d)
    (β : ℝ) :
    gibbsDenominatorC σ μG ρ (β : ℂ) ≠ 0 := by
  rw [gibbsDenominatorC_ofReal σ μG ρ β]
  exact Complex.ofReal_ne_zero.mpr
    (gibbsPartition_pos σ μG ρ hρcont hd β).ne'

/-- **Item 3 — entireness (MT-TRG-1 (b)), landed.** The complex
partition function is analytic at every `z : ℂ`:
`gibbsDenominatorC` is an entire function of the complex
coupling, at the fixed finite seat.

Proof (re-centering): at centre `z₀`, factor the weight as
`exp (−zA) = exp (−(z − z₀)A) · exp (−z₀A)`; then
`gibbsDenominatorC z` is `gibbsNumeratorC` of the observable
`U ↦ exp (−z₀A U)` — measurable, and bounded by
`exp (‖z₀‖ · actionDensityBound)` since
`0 ≤ A ≤ actionDensityBound` — evaluated at `z − z₀`. The
numerator's analyticity at `0` is in-tree
(`analyticAt_gibbsNumeratorC`, from the global tsum
representation `gibbsNumeratorC_eq_tsum`), and `z ↦ z − z₀`
is analytic, so the composite is analytic at `z₀`. -/
theorem analyticAt_gibbsDenominatorC_all
    (hρcont : Continuous fun g : G => repMatrix ρ g) (hd : 0 < d)
    (z₀ : ℂ) :
    AnalyticAt ℂ (gibbsDenominatorC σ μG ρ) z₀ := by
  classical
  set F : Config Λ G → ℂ :=
    fun U => Complex.exp (-(z₀ * (actionDensity σ ρ U : ℂ))) with hFdef
  have hA : Measurable fun U : Config Λ G => (actionDensity σ ρ U : ℂ) :=
    Complex.measurable_ofReal.comp (measurable_actionDensity σ ρ hρcont)
  have hFmeas : Measurable F :=
    Complex.measurable_exp.comp ((hA.const_mul z₀).neg)
  have hFbound : ∀ U : Config Λ G,
      ‖F U‖ ≤ Real.exp (‖z₀‖ * actionDensityBound (Λ := Λ)) := by
    intro U
    have hAU : 0 ≤ actionDensity σ ρ U := actionDensity_nonneg σ ρ hd U
    have hAle : actionDensity σ ρ U ≤ actionDensityBound (Λ := Λ) :=
      le_trans (le_abs_self _) (actionDensity_abs_le σ ρ hd U)
    show ‖Complex.exp (-(z₀ * (actionDensity σ ρ U : ℂ)))‖ ≤ _
    rw [Complex.norm_exp]
    refine Real.exp_monotone (le_trans ?_
      (mul_le_mul_of_nonneg_left hAle (norm_nonneg z₀)))
    calc (-(z₀ * (actionDensity σ ρ U : ℂ))).re
        ≤ ‖z₀ * (actionDensity σ ρ U : ℂ)‖ := by
          rw [Complex.neg_re]
          exact le_trans (neg_le_abs _) (Complex.abs_re_le_norm _)
      _ = ‖z₀‖ * actionDensity σ ρ U := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hAU]
  have heq : ∀ z : ℂ, gibbsDenominatorC σ μG ρ z
      = gibbsNumeratorC σ μG ρ F (z - z₀) := by
    intro z
    unfold gibbsDenominatorC gibbsNumeratorC
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    show Complex.exp (-(z * (actionDensity σ ρ U : ℂ)))
      = Complex.exp (-((z - z₀) * (actionDensity σ ρ U : ℂ))) * F U
    rw [hFdef]
    show Complex.exp (-(z * (actionDensity σ ρ U : ℂ)))
      = Complex.exp (-((z - z₀) * (actionDensity σ ρ U : ℂ)))
        * Complex.exp (-(z₀ * (actionDensity σ ρ U : ℂ)))
    rw [← Complex.exp_add]
    congr 1
    ring
  have hAn0 : AnalyticAt ℂ (gibbsNumeratorC σ μG ρ F) 0 :=
    analyticAt_gibbsNumeratorC σ μG ρ hρcont hd hFmeas
      (B := Real.exp (‖z₀‖ * actionDensityBound (Λ := Λ))) hFbound
  have hsub : AnalyticAt ℂ (fun z : ℂ => z - z₀) z₀ :=
    analyticAt_id.sub analyticAt_const
  have hcomp : AnalyticAt ℂ
      ((gibbsNumeratorC σ μG ρ F) ∘ (fun z : ℂ => z - z₀)) z₀ :=
    hAn0.comp_of_eq hsub (sub_self z₀)
  have hfun : (gibbsDenominatorC σ μG ρ)
      = (gibbsNumeratorC σ μG ρ F) ∘ (fun z : ℂ => z - z₀) :=
    funext fun z => heq z
  rw [hfun]
  exact hcomp

/-- **Item 4 — the ceiling card** (a definition, no theorem).
The card records the whole content of this module and its
boundary, in one place:

This module forms no zero set, studies no zero, and is not a
step toward the Fisher criterion until MT-TRG-2 exists (a
volume-indexed family of zero sets of the complex partition
function, and the non-pinching statement formed from it —
neither exists in-tree). The card's two fields are the
module's entire proved content about `gibbsDenominatorC`
beyond what `LatticeAnalyticity` already carried: agreement
with `gibbsPartition` on the real axis with its trivial
nonvanishing shadow there (items 1–2), and entireness
(item 3). Nothing about any zero off the real axis, no volume
behaviour, no gap. Parts of any Clay statement closed by
this module: 0. -/
structure ComplexCouplingPartitionCard where
  /-- Item 2, as a card field: nonvanishing on the real axis
  only — the trivial shadow, under K-TRG-PINCH. -/
  realAxisNonvanishing : ∀ β : ℝ, gibbsDenominatorC σ μG ρ (β : ℂ) ≠ 0
  /-- Item 3, as a card field: entireness of the complex
  partition function at the fixed finite seat. -/
  entire : ∀ z : ℂ, AnalyticAt ℂ (gibbsDenominatorC σ μG ρ) z

end ComplexCoupling

end ThetLogos
