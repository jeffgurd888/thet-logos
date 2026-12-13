import Mathlib.Tactic
import ThetLogos.GibbsChannelRealizabilityPin
import ThetLogos.EntropyProductionInstancePin

/-!
# ThetLogos.PerfectPrimitiveSLR1Pin — SL-R1 realizability seat

Zero governing closure ruling 2026-12-12, per
`scope-perfect-primitives-2026-12-12.md` brick SL-R1 (order
PP-2 → PP-1 → SL-R1): **no theorem may inherit more certainty
than its primitives warrant.** Definitions are not proofs;
field names are not relations; chosen conventions are not
derived necessities; conditional theorems retain their
conditions; failed closure attempts remain recorded; no
circular proof of a primitive using a consequence depending
on it.

## What was already standing (cited, never re-proved)

- SL-1 (`EntropyProductionPin`): bare `GibbsProcess` interface,
  `entropyFlow` free data, `secondLawLayerPrimitive` stated
  over ALL bare processes.
- ACME-2 (`EntropyProductionInstancePin`): bare-interface
  countermodel, σ < 0 exists.
- S4 (`GibbsChannelRealizabilityPin`): `IsChannelRealized`
  class (existential witness, flow pinned by clause 3 —
  carded there as class definition, K-ACME2-CHOSEN) and
  `entropyProduction_nonneg_of_realized` via S3 DPI.

## What this brick adds (the SL-R1 joint)

1. **The strengthened seat** (declaration 1):
   `ChannelRealizedGibbsProcess` carries the channel witness
   IN the seat — process, channel, invariant reference, and
   the three realizability equations as fields. Crucially,
   **no field is a sign condition on σ** (K-SL-RENAME fence:
   σ ≥ 0 is not a hypothesis field dressed as a theorem).
2. **σ ≥ 0 inside the seat** (declarations 2–4): every seat
   element's process is channel-realized, its production is
   the relative-entropy drop at its own reference, and
   `0 ≤ entropyProduction` follows from S4/S3 DPI — derived,
   conditional on seat membership, which is retained.
3. **Explicit rejection of the bare claim** (declaration 5):
   `¬ secondLawLayerPrimitive` as a theorem — the
   unrestricted statement over the bare interface is not
   merely unproved, it is false, by the ACME-2 countermodel
   shape (uniform, flow 1), lifted to the quantified universe.
   This rejects a discharge route, not the Second-Law Layer
   Ruling: the ruling's operative statement survives exactly
   as the seat-restricted theorem (declaration 3), with its
   condition on its face.
4. **Separation** (declaration 6): any negative-production
   bare process is not channel-realized — the countermodel
   class and the seat are disjoint.
5. **Seat nonempty** (declaration 7): identity channel seat
   element at any full-support weight.

**Fences:** clause-3 flow pinning remains a class/seat
definition, not a discovery (K-ACME2-CHOSEN stands);
`entropyFlow` is still not derived from bath data — that is
SL-R2, open; no claim every physical process is realized;
reference `v` arbitrary invariant full-support weight, not
pinned to a Gibbs weight; no modular content (MT-ACME-1
FRONTIER). Census unmoved at bank.

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0.**
-/

namespace ThetLogos

variable {ι : Type*} [Fintype ι]

/-- **The realizability seat** (declaration 1, structure):
a Gibbs process together with its channel witness carried
in the seat — stochastic channel, invariant full-support
reference, channel dynamics, flow pinned to endpoint change
minus relative-entropy drop (S4 clause 3, class definition
carded, K-ACME2-CHOSEN). No field asserts a sign for σ
(K-SL-RENAME): the sign must fall out, declaration 3. -/
structure ChannelRealizedGibbsProcess (ι : Type*) [Fintype ι] where
  /-- The underlying bare process. -/
  process : GibbsProcess ι
  /-- The realizing stochastic channel. -/
  channel : ι → ι → ℝ
  /-- The invariant reference weight. -/
  reference : ι → ℝ
  /-- The channel is stochastic. -/
  channel_stochastic : IsStochasticChannel channel
  /-- The reference is a probability weight. -/
  reference_prob : IsProbWeight reference
  /-- The reference has full support. -/
  reference_pos : ∀ i, 0 < reference i
  /-- The reference is invariant under the channel. -/
  reference_invariant : channelApply channel reference = reference
  /-- The channel is the dynamics. -/
  final_eq : process.final = channelApply channel process.initial
  /-- Flow pinned (S4 clause 3, definition, not discovery). -/
  flow_eq : process.entropyFlow
    = (entropyW process.final - entropyW process.initial)
      - (relEntropyW process.initial reference
        - relEntropyW process.final reference)

/-- **Seat elements are channel-realized** (declaration 2):
the seat witness discharges S4's existential class. -/
theorem ChannelRealizedGibbsProcess.isChannelRealized
    (S : ChannelRealizedGibbsProcess ι) :
    IsChannelRealized S.process :=
  ⟨S.channel, S.reference, S.channel_stochastic,
    S.reference_prob, S.reference_pos, S.reference_invariant,
    S.final_eq, S.flow_eq⟩

/-- **σ ≥ 0 inside the seat** (declaration 3, headline):
for every seat element, entropy production is nonnegative.
Route: declaration 2 into S4's
`entropyProduction_nonneg_of_realized` (S3 DPI corollary,
cited). Conditional on seat membership — the condition is
the theorem's face, per the governing ruling. This is the
second-law operative statement at exactly the certainty its
primitives warrant: channel-realizable processes only. -/
theorem ChannelRealizedGibbsProcess.entropyProduction_nonneg
    (S : ChannelRealizedGibbsProcess ι) :
    0 ≤ entropyProduction S.process :=
  entropyProduction_nonneg_of_realized S.isChannelRealized

/-- **σ is the drop at the seat's own reference**
(declaration 4): production equals the relative-entropy
drop toward the seat reference, by unfolding against the
flow field. Identity, not sign — the sign is DPI's. -/
theorem ChannelRealizedGibbsProcess.entropyProduction_eq_drop
    (S : ChannelRealizedGibbsProcess ι) :
    entropyProduction S.process
      = relEntropyW S.process.initial S.reference
        - relEntropyW S.process.final S.reference := by
  unfold entropyProduction
  rw [S.flow_eq]
  ring

/-- **The bare-interface claim is rejected** (declaration 5):
`secondLawLayerPrimitive` — σ ≥ 0 over ALL bare
`GibbsProcess` — is false, by ACME-2's countermodel
shape lifted to the quantified universe (the statement is
universe-polymorphic; the Fin 2 original is cited in the
header). Explicit rejection, per the governing ruling:
failed closure attempts remain recorded, at theorem rank.
This rejects the unrestricted interface claim only; the
seat-restricted statement (declaration 3) stands proved,
and the Second-Law Layer Ruling is untouched. -/
theorem not_secondLawLayerPrimitive :
    ¬ secondLawLayerPrimitive := by
  intro h
  -- The bare statement is universe-polymorphic; exhibit the
  -- ACME-2 countermodel shape (uniform, flow 1, σ = −1) lifted
  -- to whichever universe `h` quantifies over.
  let P : GibbsProcess (ULift (Fin 2)) :=
    { initial := fun _ => (1 / 2 : ℝ)
      final := fun _ => (1 / 2 : ℝ)
      entropyFlow := 1
      initial_prob := ⟨fun _ => by norm_num, by simp⟩
      final_prob := ⟨fun _ => by norm_num, by simp⟩ }
  have hP : entropyProduction P < 0 := by
    show entropyW (fun _ => (1 / 2 : ℝ))
        - entropyW (fun _ => (1 / 2 : ℝ)) - 1 < 0
    rw [sub_self]
    norm_num
  exact not_lt_of_ge (h P) hP

/-- **Separation** (declaration 6): a bare process with
negative production is not channel-realized. The
countermodel class and the realizability seat are disjoint;
no seat element can witness the bare failure. -/
theorem not_isChannelRealized_of_entropyProduction_neg
    {P : GibbsProcess ι} (hP : entropyProduction P < 0) :
    ¬ IsChannelRealized P :=
  fun h => not_lt_of_ge (entropyProduction_nonneg_of_realized h) hP

/-- **The seat is nonempty** (declaration 7): at any
full-support probability weight, the identity channel gives
a seat element over the trivial process. Existence of the
seat, nothing about which other processes inhabit it. -/
theorem exists_channelRealizedGibbsProcess_id {w : ι → ℝ}
    (hw : IsProbWeight w) (hws : ∀ i, 0 < w i) :
    ∃ S : ChannelRealizedGibbsProcess ι,
      S.process = ⟨w, w, 0, hw, hw⟩ := by
  classical
  exact ⟨{ process := ⟨w, w, 0, hw, hw⟩
           channel := channelId
           reference := w
           channel_stochastic := channelId_isStochastic
           reference_prob := hw
           reference_pos := hws
           reference_invariant := channelApply_id w
           final_eq := (channelApply_id w).symm
           flow_eq := by simp [relEntropyW_self hw] }, rfl⟩

/-- **Ceiling card for SL-R1** (declaration 8, definition,
no theorem): T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4,
move 0. Seat carries channel witness, no sign field
(K-SL-RENAME); σ ≥ 0 proved inside seat via S4/S3 DPI,
condition retained; bare claim `secondLawLayerPrimitive`
explicitly refuted as theorem (ACME-2 countermodel shape,
lifted),
ruling untouched; separation and nonempty seat proved.
Flow still pinned by definition, not derived from bath
data (SL-R2 open, K-ACME2-CHOSEN stands); no physical-process
universality; reference not Gibbs-pinned; MT-ACME-1
FRONTIER. -/
def PerfectPrimitiveSLR1Ceiling : Prop := True

end ThetLogos
