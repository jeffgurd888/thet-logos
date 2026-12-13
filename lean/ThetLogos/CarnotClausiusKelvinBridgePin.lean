import Mathlib.Tactic
import ThetLogos.PerfectPrimitiveSLR2Pin
import ThetLogos.PlanckCertificatePin
import ThetLogos.ThermalTemporalBridgePin

/-!
# ThetLogos.CarnotClausiusKelvinBridgePin — BR-C cycle bridge

BR-C Carnot–Clausius–Kelvin cycle, banked lane-grade
2026-12-12. Scope: `scope-bridge-lineup-completeness-2026-12-12.md`
(BR-C), `thermal-bridges-program-2026-12-12.md`. Depends on
BR-0 (template, banked `fcd531f6e`) and SL-R2 (forced flow,
ledger 261). **Grade: T5 · NO CLAIM · DIAL-INELIGIBLE ·
dials 1/4, move 0. Census unmoved at bank (16,989/871,
ledger 262).**

Governing ruling: **no theorem inherits more certainty than
its primitives warrant.** Conditions retained on the face;
failed closures recorded; no primitive proved from itself.

## Second-Law Layer Ruling fence (the point of this brick)

Clausius and Kelvin are **NOT synonyms of σ ≥ 0** and are
never adopted by naming. Each form is derived separately
below, and the derivation is exactly where the cycle content
lives: σ ≥ 0 holds per bath step (SL-R2, cited); over a
*closed cycle* the system's entropy changes telescope to
zero, leaving the β-weighted heat sum — a statement about
heats and baths that σ ≥ 0 alone does not state. Carnot's
bound and Kelvin's obstruction are then further, separate
consequences under further, retained regime hypotheses
(`0 < βh < βc`, `qHot > 0`), never restatements of σ ≥ 0.

## Duplicate check (firsthand, tree grep 2026-12-12)

`carnot|clausius|kelvin` (case-insensitive) hits only: kelvin
the temperature unit (`ThermalCalendarPin`, `SolarTimeRung`,
`DiscreteLangevin`), Kelvin–Helmholtz (`OGPin`,
`ComposedBalancePin`), and BR-0's fence sentence. No cycle,
heat/work bookkeeping, Clausius sum, efficiency bound, or
Kelvin-form theorem exists in-tree. Standing piers cited,
never re-proved: SL-R2 `bathDerivedProcess` /
`bathDerivedProcess_entropyProduction` (forced flow
`β·Δ⟨E⟩`, σ = drop ≥ 0 via DPI), `weightMeanEnergy`,
Field 5 `resetChannel`, BR-0
`thermalTemporal_identityChannel_apply`.

## The finite cycle (declarations 1–4, definitions)

Working substance on finite `ι`. One cycle, four legs:

1. **Hot bath step** at fixed levels `Eh`: channel `Th`
   (stochastic, fixes `gibbsProb Eh βh` — hypothesis
   retained) carries `w0 ↦ w1`. Heat absorbed
   `qHot = ⟨Eh⟩_{w1} − ⟨Eh⟩_{w0}` (mean-energy change at
   fixed levels; no work during a bath step is the
   bookkeeping convention, fenced below).
2. **Work step** `Eh ↦ Ec` at fixed state `w1`: level shift.
3. **Cold bath step** at fixed levels `Ec`: channel `Tc`
   (stochastic, fixes `gibbsProb Ec βc`, retained) carries
   `w1 ↦ w2`. Heat absorbed `qCold = ⟨Ec⟩_{w2} − ⟨Ec⟩_{w1}`.
4. **Work step** `Ec ↦ Eh` at fixed state `w2`.

Cycle closure `w2 = w0` is a retained hypothesis, not
derived: nothing here forces a pair of bath channels to
close a cycle. `workBy` is defined from the two level-shift
legs alone, so the first law `workBy = qHot + qCold`
(declaration 5) is a theorem spending closure, not a
definition. `β` is inverse temperature as seat data; the
reading `T = β⁻¹` is a definition, and declaration 6
records the bound in both shapes. No valued temperature,
no `k_B`, no continuum `∮ δQ/T` integral: the Clausius sum
here is the finite two-bath sum `βh·qHot + βc·qCold`.

## What is proved

5. **First law + Clausius sum** (one card, two clauses):
   `workBy = qHot + qCold` and `βh·qHot + βc·qCold ≤ 0`.
   Route: per-step σ ≥ 0 from SL-R2's forced flow
   (`σh = ΔS − βh·qHot`, `σc = −ΔS − βc·qCold` by closure);
   entropy telescopes over the cycle. No sign or ordering
   hypothesis on `βh, βc` is needed for the sum.
6. **Carnot bound**: under retained engine regime
   `0 < βh < βc` and `0 < qHot`, heat is necessarily
   rejected to the cold bath (`qCold < 0`), and
   `workBy ≤ (1 − βh/βc)·qHot`, i.e. efficiency
   `workBy/qHot ≤ 1 − βh/βc = 1 − Tc/Th` in the
   `T = β⁻¹` reading. The regime is retained, not derived:
   declaration 5 alone permits refrigerator-shaped cycles.
7. **Kelvin form**, derived separately: at a single bath
   temperature (`βh = βc > 0`) no cycle does positive work
   (`workBy ≤ 0`); and with `βh > 0` no cycle converts
   absorbed hot heat wholly to work (`qHot > 0`,
   `qCold = 0`, `workBy = qHot` is impossible).
8. **Equality, honestly**: Clausius equality holds iff both
   bath steps have σ = 0 — characterized, not attained.
   No nontrivial reversible cycle is constructed;
   declaration 9 shows equality is inhabited trivially
   (identity channels, zero heats, zero work) and the
   constructed nontrivial engine has strict Clausius sum.
   Attainability of equality with `qHot > 0` is open and
   unclaimed; "reversible" is not adopted by naming.
9. **Seat inhabited, both ways**: a concrete reset-channel
   engine (`Eh = ![0,2]`, `Ec = ![0,1]`, `βh = 1`,
   `βc = 3`) with `qHot > 0`, `qCold < 0`, `workBy =
   qHot/2 > 0`, strict Clausius sum — so the Carnot regime
   is nonempty and the bound `1/2 ≤ 2/3` is not vacuous —
   beside the trivial identity cycle of declaration 8's
   fence. Reset channels are the trivial thermalizers of
   MT-BR-2's card; no nontrivial channel dynamics claimed.

## Kills / fences, on the face

- **K-BRC-SYNONYM**: Clausius/Kelvin/Carnot are derived
  from σ ≥ 0 plus cycle closure and regime hypotheses,
  each separately; none is σ ≥ 0 renamed, and σ is entropy
  *production* (Second-Law Layer Ruling), never an
  entropy-non-decrease synonym.
- **K-BRC-RENAME**: the content is the four-leg cycle —
  two baths, two level-shift work legs, closure — and the
  telescoping that turns per-step production into a heat
  sum. A single-bath σ statement would not be this brick.
- **K-BRC-CHOSEN**: `Eh, Ec, βh, βc, Th, Tc, w0`, bath
  invariance, and closure are chosen/retained seat data,
  not derived. Heat-as-`Δ⟨E⟩` at fixed levels and
  work-as-level-shift are bookkeeping conventions; no
  Hamiltonian dynamics, work source/sink mechanics, or
  adiabatic theorem is stated or implied. What is forced
  is only SL-R2's flow value `β·q` per bath step and the
  inequalities that follow.
- No continuum limit, no `∮` integral, no valued constants,
  no claim that any physical engine sits at this seat.
  BR-J (Jarzynski–Crooks) may cite this bookkeeping; it is
  not discharged here.
-/

namespace ThetLogos

/-- **Finite two-bath cycle** (declaration 1, structure):
levels `Eh, Ec`, inverse temperatures `βh, βc`, bath
channels `Th, Tc`, initial weight `w0`. Retained
hypotheses on the face: both channels stochastic, each
fixes its bath's Gibbs weight (bath/channel compatibility
data, as in SL-R2), `w0` a probability weight, and cycle
closure `Tc (Th w0) = w0`. Nothing is derived here. -/
structure TwoBathCycle (ι : Type*) [Fintype ι] [Nonempty ι]
    [DecidableEq ι] where
  Eh : ι → ℝ
  Ec : ι → ℝ
  βh : ℝ
  βc : ℝ
  Th : ι → ι → ℝ
  Tc : ι → ι → ℝ
  w0 : ι → ℝ
  hTh : IsStochasticChannel Th
  hTc : IsStochasticChannel Tc
  hw0 : IsProbWeight w0
  hinvH : channelApply Th (ModularVariance.gibbsProb Eh βh)
    = ModularVariance.gibbsProb Eh βh
  hinvC : channelApply Tc (ModularVariance.gibbsProb Ec βc)
    = ModularVariance.gibbsProb Ec βc
  hclose : channelApply Tc (channelApply Th w0) = w0

/-- **Heat absorbed from the hot bath** (declaration 2,
definition): mean-energy change over the hot step at fixed
levels `Eh`, `qHot = ⟨Eh⟩_{w1} − ⟨Eh⟩_{w0}` with
`w1 = Th w0`. Bookkeeping convention, fenced in header. -/
noncomputable def TwoBathCycle.qHot {ι : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] (C : TwoBathCycle ι) : ℝ :=
  weightMeanEnergy (channelApply C.Th C.w0) C.Eh
    - weightMeanEnergy C.w0 C.Eh

/-- **Heat absorbed from the cold bath** (declaration 3,
definition): `qCold = ⟨Ec⟩_{w2} − ⟨Ec⟩_{w1}` with
`w2 = Tc w1`; closure `w2 = w0` is spent in theorems, not
baked into the definition. -/
noncomputable def TwoBathCycle.qCold {ι : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] (C : TwoBathCycle ι) : ℝ :=
  weightMeanEnergy (channelApply C.Tc (channelApply C.Th C.w0))
      C.Ec
    - weightMeanEnergy (channelApply C.Th C.w0) C.Ec

/-- **Work done by the cycle** (declaration 4, definition):
from the two level-shift legs alone —
`−(⟨Ec⟩_{w1} − ⟨Eh⟩_{w1}) − (⟨Eh⟩_{w2} − ⟨Ec⟩_{w2})`.
Defined without reference to the heats, so the first law
is a theorem (declaration 5), not a tautology. -/
noncomputable def TwoBathCycle.workBy {ι : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] (C : TwoBathCycle ι) : ℝ :=
  -(weightMeanEnergy (channelApply C.Th C.w0) C.Ec
      - weightMeanEnergy (channelApply C.Th C.w0) C.Eh)
    - (weightMeanEnergy
        (channelApply C.Tc (channelApply C.Th C.w0)) C.Eh
      - weightMeanEnergy
        (channelApply C.Tc (channelApply C.Th C.w0)) C.Ec)

/-- **First law + Clausius sum** (declaration 5, the joint):
`workBy = qHot + qCold` (closure spent) and the finite
Clausius sum `βh·qHot + βc·qCold ≤ 0`. Route: SL-R2's
bath-derived process at each bath step has forced flow
`β·q` and σ ≥ 0 (cited, never re-proved); the system's
entropy change telescopes to zero over the closed cycle,
leaving the heat sum. This is the derivation the
Second-Law Layer Ruling requires — Clausius is not σ ≥ 0
renamed, it is σ ≥ 0 plus closure. No hypothesis on the
signs or order of `βh, βc`. -/
theorem twoBathCycle_firstLaw_clausius {ι : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] (C : TwoBathCycle ι) :
    C.workBy = C.qHot + C.qCold
      ∧ C.βh * C.qHot + C.βc * C.qCold ≤ 0 := by
  have hw1 : IsProbWeight (channelApply C.Th C.w0) :=
    channelApply_isProbWeight C.hTh C.hw0
  have hσh := (bathDerivedProcess_entropyProduction C.Th C.hTh
    C.Eh C.βh C.hw0 C.hinvH).2
  have hσc := (bathDerivedProcess_entropyProduction C.Tc C.hTc
    C.Ec C.βc hw1 C.hinvC).2
  have hσh' : 0 ≤ entropyW (channelApply C.Th C.w0)
      - entropyW C.w0 - C.βh * C.qHot := hσh
  have hσc' : 0 ≤ entropyW
        (channelApply C.Tc (channelApply C.Th C.w0))
      - entropyW (channelApply C.Th C.w0)
      - C.βc * C.qCold := hσc
  rw [C.hclose] at hσc'
  constructor
  · unfold TwoBathCycle.workBy TwoBathCycle.qHot
      TwoBathCycle.qCold
    rw [C.hclose]
    ring
  · linarith

/-- **Carnot efficiency bound** (declaration 6): under the
retained engine regime `0 < βh < βc` (hot bath hotter) and
`0 < qHot`, the cycle necessarily rejects heat to the cold
bath (`qCold < 0`) and
`workBy/qHot ≤ 1 − βh/βc`, with `1 − βh/βc = 1 − Tc/Th`
in the definitional reading `T = β⁻¹`. Derived from
declaration 5's Clausius sum plus first law — separate
content beyond σ ≥ 0, under separate hypotheses. The
regime is retained: without it, refrigerator-shaped cycles
are not excluded. -/
theorem twoBathCycle_carnot {ι : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] (C : TwoBathCycle ι)
    (hβh : 0 < C.βh) (hβ : C.βh < C.βc) (hq : 0 < C.qHot) :
    C.qCold < 0
      ∧ C.workBy ≤ (1 - C.βh / C.βc) * C.qHot
      ∧ C.workBy / C.qHot ≤ 1 - C.βh / C.βc
      ∧ 1 - C.βh / C.βc = 1 - C.βc⁻¹ / C.βh⁻¹ := by
  obtain ⟨hfirst, hclaus⟩ := twoBathCycle_firstLaw_clausius C
  have hβc : 0 < C.βc := lt_trans hβh hβ
  have hqc : C.qCold ≤ -(C.βh / C.βc) * C.qHot := by
    have hrw : -(C.βh / C.βc) * C.qHot
        = (-(C.βh * C.qHot)) / C.βc := by
      rw [neg_mul, div_mul_eq_mul_div, neg_div]
    rw [hrw, le_div_iff₀ hβc]
    linarith [hclaus]
  have hqcneg : C.qCold < 0 := by
    have : -(C.βh / C.βc) * C.qHot < 0 := by
      apply mul_neg_of_neg_of_pos _ hq
      rw [neg_lt_zero]
      exact div_pos hβh hβc
    linarith
  have hwork : C.workBy ≤ (1 - C.βh / C.βc) * C.qHot := by
    rw [hfirst]
    nlinarith [hqc]
  refine ⟨hqcneg, hwork, ?_, ?_⟩
  · rw [div_le_iff₀ hq]
    linarith [hwork]
  · congr 1
    rw [div_inv_eq_mul, mul_comm, div_eq_mul_inv]

/-- **Kelvin form** (declaration 7), derived separately
from the Clausius sum, never adopted as a synonym:
(i) single bath temperature `βh = βc > 0` — no cycle does
positive work, `workBy ≤ 0`; (ii) with `βh > 0`, heat
absorbed from the hot bath is never converted wholly to
work — `qHot > 0 ∧ qCold = 0 ∧ workBy = qHot` is
impossible. Both clauses spend declaration 5; neither is
σ ≥ 0 restated. -/
theorem twoBathCycle_kelvin {ι : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] (C : TwoBathCycle ι) :
    (C.βh = C.βc → 0 < C.βh → C.workBy ≤ 0)
      ∧ (0 < C.βh → ¬ (0 < C.qHot ∧ C.qCold = 0
          ∧ C.workBy = C.qHot)) := by
  obtain ⟨hfirst, hclaus⟩ := twoBathCycle_firstLaw_clausius C
  constructor
  · intro hβ hβh
    rw [← hβ] at hclaus
    have : C.βh * C.workBy ≤ 0 := by
      rw [hfirst]; linarith [hclaus]
    exact nonpos_of_mul_nonpos_right this hβh
  · intro hβh ⟨hq, hqc, _⟩
    rw [hqc, mul_zero, add_zero] at hclaus
    have := mul_pos hβh hq
    linarith

/-- **Clausius equality characterized** (declaration 8):
the Clausius sum vanishes iff both bath steps have zero
entropy production (SL-R2's σ at each step, named).
Characterization only — attainability with `qHot > 0` is
not constructed and not claimed; declaration 9 shows the
equality locus is inhabited trivially and the constructed
engine is strict. "Reversible cycle" is fenced, not
adopted by naming. -/
theorem twoBathCycle_clausius_eq_zero_iff {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (C : TwoBathCycle ι) :
    C.βh * C.qHot + C.βc * C.qCold = 0
      ↔ entropyProduction
            (bathDerivedProcess C.Th C.hTh C.Eh C.βh C.hw0) = 0
        ∧ entropyProduction
            (bathDerivedProcess C.Tc C.hTc C.Ec C.βc
              (channelApply_isProbWeight C.hTh C.hw0)) = 0 := by
  have hw1 : IsProbWeight (channelApply C.Th C.w0) :=
    channelApply_isProbWeight C.hTh C.hw0
  have hσh := (bathDerivedProcess_entropyProduction C.Th C.hTh
    C.Eh C.βh C.hw0 C.hinvH).2
  have hσc := (bathDerivedProcess_entropyProduction C.Tc C.hTc
    C.Ec C.βc hw1 C.hinvC).2
  have hsum : entropyProduction
        (bathDerivedProcess C.Th C.hTh C.Eh C.βh C.hw0)
      + entropyProduction
        (bathDerivedProcess C.Tc C.hTc C.Ec C.βc hw1)
      = -(C.βh * C.qHot + C.βc * C.qCold) := by
    show (entropyW (channelApply C.Th C.w0) - entropyW C.w0
        - C.βh * C.qHot)
      + (entropyW (channelApply C.Tc (channelApply C.Th C.w0))
        - entropyW (channelApply C.Th C.w0)
        - C.βc * C.qCold) = _
    rw [C.hclose]
    ring
  constructor
  · intro h
    rw [h, neg_zero] at hsum
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    rw [h1, h2, add_zero] at hsum
    linarith

/-- **Seat inhabited, nontrivially and trivially**
(declaration 9). Nontrivial engine: reset channels at
`Eh = ![0,2]`, `Ec = ![0,1]`, `βh = 1`, `βc = 3`,
`w0 = gibbsProb Ec 3` close the cycle by construction and
give `qHot > 0`, `qCold < 0`, `workBy = qHot/2 > 0`,
strict Clausius sum — the Carnot regime of declaration 6
is nonempty, efficiency `1/2` under bound `2/3`, and this
engine is irreversible. Trivial cycle: identity channels
give `qHot = qCold = workBy = 0` with Clausius equality —
equality alone is not a reversible engine (declaration
8's fence, recorded as theorem). Reset/identity are the
trivial thermalizers; no nontrivial dynamics claimed. -/
theorem twoBathCycle_inhabited :
    (∃ C : TwoBathCycle (Fin 2), C.βh = 1 ∧ C.βc = 3
        ∧ 0 < C.qHot ∧ C.qCold < 0
        ∧ C.workBy = C.qHot / 2 ∧ 0 < C.workBy
        ∧ C.βh * C.qHot + C.βc * C.qCold < 0)
      ∧ (∃ C : TwoBathCycle (Fin 2), C.qHot = 0
        ∧ C.qCold = 0 ∧ C.workBy = 0
        ∧ C.βh * C.qHot + C.βc * C.qCold = 0) := by
  have hvH : IsProbWeight
      (ModularVariance.gibbsProb ![0, 2] (1 : ℝ)) :=
    ⟨fun i => (ModularVariance.gibbsProb_pos _ _ i).le,
      ModularVariance.sum_gibbsProb _ _⟩
  have hvC : IsProbWeight
      (ModularVariance.gibbsProb ![0, 1] (3 : ℝ)) :=
    ⟨fun i => (ModularVariance.gibbsProb_pos _ _ i).le,
      ModularVariance.sum_gibbsProb _ _⟩
  -- Mean energies at the concrete seat, in terms of
  -- `a = exp (-2)`, `b = exp (-3)`, `0 < b < a`.
  have hmean : ∀ (w : Fin 2 → ℝ) (c : ℝ),
      weightMeanEnergy w ![0, c] = w 1 * c := by
    intro w c
    unfold weightMeanEnergy
    rw [Fin.sum_univ_two]
    simp
  have hgH : ModularVariance.gibbsProb ![0, 2] (1 : ℝ) 1
      = Real.exp (-2) / (1 + Real.exp (-2)) := by
    unfold ModularVariance.gibbsProb ModularVariance.partSum
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, one_mul, neg_zero,
      Real.exp_zero]
  have hgC : ModularVariance.gibbsProb ![0, 1] (3 : ℝ) 1
      = Real.exp (-3) / (1 + Real.exp (-3)) := by
    unfold ModularVariance.gibbsProb ModularVariance.partSum
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, mul_one, neg_zero,
      Real.exp_zero]
  have hab : Real.exp (-3 : ℝ) < Real.exp (-2 : ℝ) :=
    Real.exp_lt_exp.mpr (by norm_num)
  have hfrac : Real.exp (-3 : ℝ) / (1 + Real.exp (-3 : ℝ))
      < Real.exp (-2 : ℝ) / (1 + Real.exp (-2 : ℝ)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hab, Real.exp_pos (-3 : ℝ),
      Real.exp_pos (-2 : ℝ)]
  constructor
  · refine ⟨⟨![0, 2], ![0, 1], 1, 3,
      resetChannel (ModularVariance.gibbsProb ![0, 2] 1),
      resetChannel (ModularVariance.gibbsProb ![0, 1] 3),
      ModularVariance.gibbsProb ![0, 1] 3,
      resetChannel_isStochastic hvH,
      resetChannel_isStochastic hvC,
      hvC,
      channelApply_resetChannel hvH,
      channelApply_resetChannel hvC,
      by rw [channelApply_resetChannel hvC,
        channelApply_resetChannel hvH]⟩, ?_⟩
    have hstepH : channelApply
          (resetChannel (ModularVariance.gibbsProb ![0, 2] 1))
          (ModularVariance.gibbsProb ![0, 1] 3)
        = ModularVariance.gibbsProb ![0, 2] 1 :=
      channelApply_resetChannel hvC
    have hstepC : channelApply
          (resetChannel (ModularVariance.gibbsProb ![0, 1] 3))
          (ModularVariance.gibbsProb ![0, 2] 1)
        = ModularVariance.gibbsProb ![0, 1] 3 :=
      channelApply_resetChannel hvH
    simp only [TwoBathCycle.qHot, TwoBathCycle.qCold,
      TwoBathCycle.workBy]
    rw [hstepH, hstepC]
    simp only [hmean, hgH, hgC]
    refine ⟨trivial, trivial, by linarith [hfrac],
      by linarith [hfrac], by ring, by linarith [hfrac],
      by linarith [hfrac]⟩
  · have hid : IsStochasticChannel
        (fun j i : Fin 2 => if j = i then (1 : ℝ) else 0) := by
      constructor
      · intro j i
        show 0 ≤ (if j = i then (1 : ℝ) else 0)
        split_ifs <;> norm_num
      · intro i
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [hji]
        · simp
    have hw0 : IsProbWeight (![1, 0] : Fin 2 → ℝ) := by
      constructor
      · intro i
        fin_cases i <;> simp
      · simp [Fin.sum_univ_two]
    refine ⟨⟨![0, 1], ![0, 1], 1, 2,
      fun j i => if j = i then 1 else 0,
      fun j i => if j = i then 1 else 0,
      ![1, 0],
      hid, hid, hw0,
      thermalTemporal_identityChannel_apply _,
      thermalTemporal_identityChannel_apply _,
      by rw [thermalTemporal_identityChannel_apply,
        thermalTemporal_identityChannel_apply]⟩, ?_⟩
    simp only [TwoBathCycle.qHot, TwoBathCycle.qCold,
      TwoBathCycle.workBy,
      thermalTemporal_identityChannel_apply]
    refine ⟨by ring, by ring, by ring, by ring⟩

/-- **Ceiling card** (declaration 10, definition): T5 ·
NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0. Finite
two-bath cycle only: Clausius sum derived from per-step
σ ≥ 0 (SL-R2 cited) plus closure, Carnot bound under
retained engine regime, Kelvin derived separately,
equality characterized not attained, seat inhabited by
reset engine (strict) and identity cycle (trivial
equality). No synonym adoption, no continuum `∮ δQ/T`,
no valued constants, no dynamics/work-source mechanics,
closure and bath invariance retained hypotheses. -/
def CarnotClausiusKelvinBridgeCeiling : Prop := True

#print axioms twoBathCycle_firstLaw_clausius
#print axioms twoBathCycle_carnot
#print axioms twoBathCycle_kelvin
#print axioms twoBathCycle_clausius_eq_zero_iff
#print axioms twoBathCycle_inhabited

end ThetLogos
