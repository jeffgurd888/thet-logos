import Mathlib.Tactic
import ThetLogos.PerfectPrimitiveSLR1Pin

/-!
# ThetLogos.PerfectPrimitiveSLR2Pin — SL-R2 flow derived

Zero governing closure ruling 2026-12-12, per
`scope-perfect-primitives-2026-12-12.md` brick SL-R2:
**no theorem may inherit more certainty than its primitives
warrant.** Definitions are not proofs; chosen conventions are
not derived necessities; conditional theorems retain their
conditions; failed closure attempts remain recorded; no
circular proof of a primitive using a consequence depending
on it.

## The gap this brick closes, and its exact boundary

SL-R1's seat still pinned `entropyFlow` by clause 3
(`flow = ΔS − drop`): a class definition, carded
K-ACME2-CHOSEN. The flow was computed from endpoints and a
reference, but the reference was arbitrary, so the value was
only as canonical as that choice.

SL-R2 adds the bath data the scope named — energy function
`E` and inverse temperature `β`, with the reference taken to
be the Gibbs weight `ModularVariance.gibbsProb E β`
(cited, never rebuilt) — and proves:

1. `relEntropyW w (gibbsProb E β)
     = −entropyW w + β·⟨E⟩_w + log Z(E,β)` for every
   probability weight `w` (declaration 3). The `log Z` term
   is endpoint-independent, so it cancels in any drop.
2. **The flow is forced, not chosen** (declaration 4): every
   SL-R1 seat element whose reference is the bath Gibbs
   weight has
   `entropyFlow = β·(⟨E⟩_final − ⟨E⟩_initial)`.
   No free field survives: given channel + bath, the pinned
   flow has exactly one value, computed from `β`, `E`, and
   the endpoints. This is the K-SL-FLOW-CHOSEN fence
   discharged at the Gibbs-reference seat.
3. **A process with no flow datum at all**
   (declarations 5–7): `bathDerivedProcess` constructs the
   `GibbsProcess` with `entropyFlow` *defined* as the
   derived value; it is channel-realized (clause 3 now a
   theorem about it, not a hypothesis on it), its σ is the
   relative-entropy drop toward the bath weight, and
   σ ≥ 0 by SL-R1/S4/S3 DPI, cited.
4. **Energy-zero invariance** (declaration 8): shifting
   `E ↦ E + c` does not change the derived flow — the one
   convention in the bath data (energy origin) provably
   does not leak into the flow value.

**Failed closure, recorded:** without bath data there is
still no canonical flow — SL-R1's clause 3 depends on the
chosen reference, and this brick does not pretend
otherwise. What is derived is: *once* the bath `(E, β)` is
fixed and the reference is its Gibbs weight, flow is
unavoidable. `E` and `β` themselves are inputs (bath data),
not derived; no claim that a given physical bath has these
values, no work/heat split (Δ⟨E⟩ is total mean-energy
change; calling it heat would need a no-work condition this
brick does not state), reference invariance under the
channel remains a hypothesis where used, MT-ACME-1
FRONTIER. Census unmoved at bank.

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0.**
-/

namespace ThetLogos

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- **Mean energy of an arbitrary weight** (declaration 1,
definition): `⟨E⟩_w = ∑ i, w i * E i`. Generalizes
`ModularVariance.meanEnergy` (Gibbs weight only) to the
process endpoints. Asserts nothing. -/
noncomputable def weightMeanEnergy (w E : ι → ℝ) : ℝ :=
  ∑ i, w i * E i

/-- **The derived entropy flow** (declaration 2,
definition): `β·(⟨E⟩_final − ⟨E⟩_initial)`, computed from
bath data `(E, β)` and the endpoints only. No free datum;
that this is the flow the seat forces is declaration 4,
a theorem, not this definition. -/
noncomputable def derivedEntropyFlow (E : ι → ℝ) (β : ℝ)
    (initial final : ι → ℝ) : ℝ :=
  β * (weightMeanEnergy final E - weightMeanEnergy initial E)

/-- **Relative entropy to a bath Gibbs weight**
(declaration 3): for a probability weight `w`,
`D(w‖gibbsProb E β) = −entropyW w + β·⟨E⟩_w + log Z(E,β)`.
Per-index: at `w i = 0` both sides vanish; at `w i > 0`,
`log (w i / gibbsProb E β i)
  = log (w i) + β·E i + log Z` by `Real.log_div` /
`Real.log_exp` (cited). Summing spends `∑ w = 1`.
`gibbsProb`/`partSum` are `ModularVariance`'s, cited. -/
theorem relEntropyW_gibbsProb {w E : ι → ℝ} {β : ℝ}
    (hw : IsProbWeight w) :
    relEntropyW w (ModularVariance.gibbsProb E β)
      = -entropyW w + β * weightMeanEnergy w E
        + Real.log (ModularVariance.partSum E β) := by
  have hZ : ModularVariance.partSum E β ≠ 0 :=
    ModularVariance.partSum_ne_zero E β
  have hpt : ∀ i, w i * Real.log
        (w i / ModularVariance.gibbsProb E β i)
      = w i * Real.log (w i)
        + β * (w i * E i)
        + Real.log (ModularVariance.partSum E β) * w i := by
    intro i
    by_cases hwi : w i = 0
    · simp [hwi]
    · have hlog : Real.log (w i / ModularVariance.gibbsProb E β i)
          = Real.log (w i) + β * E i
            + Real.log (ModularVariance.partSum E β) := by
        unfold ModularVariance.gibbsProb
        rw [Real.log_div hwi
            (div_ne_zero (Real.exp_ne_zero _) hZ),
          Real.log_div (Real.exp_ne_zero _) hZ,
          Real.log_exp]
        ring
      rw [hlog]
      ring
  have hlogsum : ∑ x, Real.log (ModularVariance.partSum E β) * w x
      = Real.log (ModularVariance.partSum E β) := by
    rw [← Finset.mul_sum, hw.2, mul_one]
  unfold relEntropyW entropyW weightMeanEnergy
  rw [Finset.sum_congr rfl (fun i _ => hpt i),
    Finset.sum_add_distrib, Finset.sum_add_distrib, hlogsum]
  simp only [Finset.mul_sum, mul_assoc]
  ring

/-- **The flow is forced at a Gibbs reference**
(declaration 4, headline): every SL-R1 seat element whose
reference is the bath Gibbs weight `gibbsProb E β` has
`entropyFlow = derivedEntropyFlow E β initial final`.
Route: clause 3 (SL-R1 `flow_eq`, cited) with declaration 3
at both endpoints; `log Z` cancels. The pinned flow is
therefore not a choice (K-SL-FLOW-CHOSEN discharged at this
seat): channel + bath data leave exactly one value.
Conditions retained on the face: seat membership and the
Gibbs-reference equation. -/
theorem ChannelRealizedGibbsProcess.entropyFlow_eq_derived
    (S : ChannelRealizedGibbsProcess ι) {E : ι → ℝ} {β : ℝ}
    (href : S.reference = ModularVariance.gibbsProb E β) :
    S.process.entropyFlow
      = derivedEntropyFlow E β S.process.initial
          S.process.final := by
  rw [S.flow_eq, href,
    relEntropyW_gibbsProb S.process.initial_prob,
    relEntropyW_gibbsProb S.process.final_prob]
  unfold derivedEntropyFlow
  ring

/-- **The bath-derived process** (declaration 5,
definition): the `GibbsProcess` whose final state is the
channel image of the initial state and whose
`entropyFlow` is *defined* as the derived value — there is
no flow field to choose. `final_prob` is S1's
`channelApply_isProbWeight`, cited. -/
noncomputable def bathDerivedProcess (T : ι → ι → ℝ)
    (hT : IsStochasticChannel T) (E : ι → ℝ) (β : ℝ)
    {initial : ι → ℝ} (hi : IsProbWeight initial) :
    GibbsProcess ι where
  initial := initial
  final := channelApply T initial
  entropyFlow := derivedEntropyFlow E β initial
    (channelApply T initial)
  initial_prob := hi
  final_prob := channelApply_isProbWeight hT hi

/-- **The derived process is channel-realized**
(declaration 6): at the bath Gibbs reference, provided
that reference is invariant under the channel (hypothesis
retained — invariance is bath/channel compatibility data,
not derived here). Clause 3 of `IsChannelRealized` is now
a *theorem* about the constructed process (declaration 3
at both endpoints), where in S4/SL-R1 it was a defining
hypothesis. Gibbs weight prob/positivity cited from
`ModularVariance`. -/
theorem bathDerivedProcess_isChannelRealized
    (T : ι → ι → ℝ) (hT : IsStochasticChannel T)
    (E : ι → ℝ) (β : ℝ) {initial : ι → ℝ}
    (hi : IsProbWeight initial)
    (hinv : channelApply T (ModularVariance.gibbsProb E β)
      = ModularVariance.gibbsProb E β) :
    IsChannelRealized (bathDerivedProcess T hT E β hi) := by
  refine ⟨T, ModularVariance.gibbsProb E β, hT,
    ⟨fun i => le_of_lt (ModularVariance.gibbsProb_pos E β i),
      ModularVariance.sum_gibbsProb E β⟩,
    fun i => ModularVariance.gibbsProb_pos E β i,
    hinv, rfl, ?_⟩
  show derivedEntropyFlow E β initial (channelApply T initial)
    = (entropyW (channelApply T initial) - entropyW initial)
      - (relEntropyW initial (ModularVariance.gibbsProb E β)
        - relEntropyW (channelApply T initial)
            (ModularVariance.gibbsProb E β))
  rw [relEntropyW_gibbsProb hi,
    relEntropyW_gibbsProb (channelApply_isProbWeight hT hi)]
  unfold derivedEntropyFlow
  ring

/-- **σ for the derived process** (declaration 7): under
the same retained invariance hypothesis, production is
the relative-entropy drop toward the bath weight and is
nonnegative. Route: declaration 6 into S4's
`entropyProduction_eq_drop_of_realized` /
`entropyProduction_nonneg_of_realized` (S3 DPI, cited,
never re-proved). No flow datum was chosen anywhere in
the construction. -/
theorem bathDerivedProcess_entropyProduction
    (T : ι → ι → ℝ) (hT : IsStochasticChannel T)
    (E : ι → ℝ) (β : ℝ) {initial : ι → ℝ}
    (hi : IsProbWeight initial)
    (hinv : channelApply T (ModularVariance.gibbsProb E β)
      = ModularVariance.gibbsProb E β) :
    entropyProduction (bathDerivedProcess T hT E β hi)
      = relEntropyW initial (ModularVariance.gibbsProb E β)
        - relEntropyW (channelApply T initial)
            (ModularVariance.gibbsProb E β)
    ∧ 0 ≤ entropyProduction (bathDerivedProcess T hT E β hi) := by
  have hreal := bathDerivedProcess_isChannelRealized T hT E β hi hinv
  refine ⟨?_, entropyProduction_nonneg_of_realized hreal⟩
  obtain ⟨v, hv⟩ := entropyProduction_eq_drop_of_realized hreal
  -- The witness from declaration 6 is the Gibbs weight;
  -- recompute directly to name it.
  show entropyW (channelApply T initial) - entropyW initial
      - derivedEntropyFlow E β initial (channelApply T initial)
    = relEntropyW initial (ModularVariance.gibbsProb E β)
      - relEntropyW (channelApply T initial)
          (ModularVariance.gibbsProb E β)
  rw [relEntropyW_gibbsProb hi,
    relEntropyW_gibbsProb (channelApply_isProbWeight hT hi)]
  unfold derivedEntropyFlow
  ring

/-- **Energy-zero invariance** (declaration 8): shifting
the energy origin `E ↦ E + c` leaves the derived flow
unchanged, for probability endpoints. The one convention
in the bath data does not leak into the flow value —
chosen convention, proved inert (governing ruling). -/
theorem derivedEntropyFlow_energy_shift {E : ι → ℝ} {β c : ℝ}
    {initial final : ι → ℝ}
    (hi : IsProbWeight initial) (hf : IsProbWeight final) :
    derivedEntropyFlow (fun i => E i + c) β initial final
      = derivedEntropyFlow E β initial final := by
  have hmean : ∀ w : ι → ℝ, IsProbWeight w →
      weightMeanEnergy w (fun i => E i + c)
        = weightMeanEnergy w E + c := by
    intro w hw
    unfold weightMeanEnergy
    rw [Finset.sum_congr rfl (g := fun i => w i * E i + c * w i)
      (fun i _ => by ring), Finset.sum_add_distrib,
      ← Finset.mul_sum, hw.2, mul_one]
  unfold derivedEntropyFlow
  rw [hmean final hf, hmean initial hi]
  ring

/-- **Ceiling card for SL-R2** (declaration 9, definition,
no theorem): T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4,
move 0. Flow derived from channel + bath `(E, β)` at the
Gibbs reference: forced value `β·Δ⟨E⟩` for every SL-R1 seat
element there (K-SL-FLOW-CHOSEN discharged at that seat),
constructed process with no flow datum, clause 3 demoted
from hypothesis to theorem, σ = drop ≥ 0 via cited DPI,
energy-zero invariance proved. Failed closure recorded:
without bath data no canonical flow exists (reference
choice remains); `E, β` are inputs, not derived; no
heat/work split claimed; channel invariance of the Gibbs
reference retained as hypothesis; MT-ACME-1 FRONTIER. -/
def PerfectPrimitiveSLR2Ceiling : Prop := True

#print axioms relEntropyW_gibbsProb
#print axioms ChannelRealizedGibbsProcess.entropyFlow_eq_derived
#print axioms bathDerivedProcess_entropyProduction
#print axioms derivedEntropyFlow_energy_shift

end ThetLogos
