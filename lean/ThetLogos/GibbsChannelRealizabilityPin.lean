import Mathlib.Tactic
import ThetLogos.GibbsChannelSignPin
import ThetLogos.EntropyProductionPin

/-!
# ThetLogos.GibbsChannelRealizabilityPin — the realizability class, ACME strong-form step S4

Commissioned by Zero's order "build s3 and s4",
2026-12-10; built to the scope of record
(`scope-acme-s4-realizability-class-2026-12-10.md`)
after S3 landed (ledger 252 data processing, ledger
253 sign in channel form). This brick is **S4**: the
binding of the channel theory to `GibbsProcess` —
an explicitly defined class of Gibbs-layer processes
over which the operative statement's sign is a
theorem. With it, the S1–S4 sequence is complete
as scoped.

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4,
dials move 0.**

## The class, stated exactly

A process `P : GibbsProcess ι` is **channel-realized**
(declaration 1) if there exist a stochastic channel
`T` and a reference weight `v` (probability weight,
full support) such that:

1. `channelApply T v = v` (reference invariant under
   the channel);
2. `P.final = channelApply T P.initial` (the channel
   is the dynamics);
3. `P.entropyFlow = (entropyW P.final
     − entropyW P.initial)
     − (relEntropyW P.initial v
        − relEntropyW P.final v)`
   (the flow datum is no longer free: it is pinned to
   the endpoint entropy change minus the
   relative-entropy drop toward the invariant
   reference).

**Clause 3 is a definition of the class, carded as
such (K-ACME2-CHOSEN honesty): it is not a discovery,
not a derived law, and not a fitted clause presented
as a finding.** Inside the class,
`entropyProduction P = relEntropyW P.initial v
  − relEntropyW P.final v`
by definitional unfolding (declaration 2), and S3's
sign theorem at the invariant reference (ledger 253,
cited never re-proved) gives
`0 ≤ entropyProduction P` (declaration 3) — a proved
sign theorem **over the class**, with σ derived,
never assumed: no clause of the class definition is
a sign condition on σ (K-ACME2-CIRCULAR); the sign
is the data-processing inequality's corollary, via
S3.

The class is nonempty (declaration 4): for every
full-support probability weight `w`, the trivial
process with `initial = final = w` and zero flow is
realized by the identity channel at reference `w`.

## What S4 does and does not discharge

- DOES: exhibit a nonempty, explicitly defined class
  of Gibbs-layer processes over which the operative
  statement's sign is a theorem, with the flow datum
  derived from channel + reference data instead of
  carried free. This is the strong form's
  realizability content at the finite weight seat.
- DOES NOT: prove `secondLawLayerPrimitive` — that
  statement quantifies over **all** processes,
  including unrealized ones, and stands adopted and
  unproved (over the bare interface σ ≥ 0 is false:
  ledger 235 countermodel, σ = −1). No claim is made
  that every physical process is channel-realized;
  no such claim is statable in-tree. No modular /
  Tomita–Takesaki content (MT-ACME-1 FRONTIER).
  The reference `v` is an arbitrary invariant
  full-support weight — **not** pinned to a Gibbs
  weight of a named Hamiltonian; that specialization
  is a further brick (downstream chair P-S4-1, not
  needed for the sign, not built here).
- MT-ACME-2's strong form as a physics statement
  remains OPEN / FRONTIER. The S1–S4 sequence is
  complete as scoped; NO CLAIM, dials move 0.

## Fences

- **K-ACME2-CHOSEN** — clause 3 is carded on the
  face as the class **definition**, not a discovery;
  nothing is fitted or presented as found.
- **K-ACME2-CIRCULAR** — no clause is a sign
  condition on σ; the sign over the class is S3's
  DPI corollary, derived, never assumed.
- **K-ACME-DUP** — landed facts are cited, never
  re-proved: the sign theorem is S3-2's
  (`relEntropyW_drop_nonneg_of_invariant`,
  ledger 253), the channel object and identity
  channel are S1's (`GibbsChannelPin`), the process
  interface and `entropyProduction` are SL-1's
  (`EntropyProductionPin`), `relEntropyW_self` is
  REL-1's (`WeightRelativeEntropyPin`).
- **K-ACME2-CONTACT** — nothing here is a proof of
  the second law or a discharge of the Second-Law
  Layer Ruling: `secondLawLayerPrimitive` stands
  adopted and unproved; nothing here is modular /
  Tomita–Takesaki content; MT-ACME-1 stays
  FRONTIER. A sign theorem over an explicitly
  defined realized class, at the finite seat, is
  not the second law.
- **K-OFFICE-NAME** — no object in this module
  carries an office name; the S-names belong to the
  ACME strong-form series exclusively.
-/

namespace ThetLogos

variable {ι : Type*} [Fintype ι]

/-- **The realizability class** (declaration 1,
definition): a Gibbs-layer process `P` is
channel-realized if there exist a stochastic channel
`T` and a reference weight `v` (probability weight,
full support) with (1) `channelApply T v = v`
(reference invariant), (2)
`P.final = channelApply T P.initial` (the channel is
the dynamics), and (3) the flow datum pinned:
`P.entropyFlow = (entropyW P.final
  − entropyW P.initial)
  − (relEntropyW P.initial v
     − relEntropyW P.final v)`.
Clause 3 is the **definition of the class**, carded
as such — not a discovery and not a derived law
(K-ACME2-CHOSEN); no clause is a sign condition on
σ (K-ACME2-CIRCULAR). The reference `v` is an
arbitrary invariant full-support weight, not pinned
to a Gibbs weight (chair P-S4-1, downstream). -/
def IsChannelRealized (P : GibbsProcess ι) : Prop :=
  ∃ (T : ι → ι → ℝ) (v : ι → ℝ),
    IsStochasticChannel T ∧ IsProbWeight v ∧
    (∀ i, 0 < v i) ∧ channelApply T v = v ∧
    P.final = channelApply T P.initial ∧
    P.entropyFlow = (entropyW P.final - entropyW P.initial)
      - (relEntropyW P.initial v - relEntropyW P.final v)

/-- **σ over the class is the relative-entropy drop**
(declaration 2, Tier T1 — proved): for a
channel-realized process `P`, there is a reference
weight `v` (the class witness) with
`entropyProduction P
  = relEntropyW P.initial v − relEntropyW P.final v`.
Route: definitional unfolding of `entropyProduction`
(SL-1) against clause 3 of the class definition —
the identity holds because clause 3 **defines** the
class that way, carded plainly (K-ACME2-CHOSEN);
it is not a discovery about processes in general,
and it asserts no sign. -/
theorem entropyProduction_eq_drop_of_realized
    {P : GibbsProcess ι} (hP : IsChannelRealized P) :
    ∃ v : ι → ℝ, entropyProduction P
      = relEntropyW P.initial v - relEntropyW P.final v := by
  obtain ⟨_T, v, _hT, _hv, _hvs, _hinv, _hfin, hflow⟩ := hP
  refine ⟨v, ?_⟩
  unfold entropyProduction
  rw [hflow]
  ring

/-- **The sign theorem over the class**
(declaration 3, Tier T1 — proved): for a
channel-realized process `P`,
`0 ≤ entropyProduction P`. Route: declaration 2's
identity at the class witness, then S3-2's sign
theorem `relEntropyW_drop_nonneg_of_invariant`
(ledger 253, cited never re-proved, K-ACME-DUP)
at the invariant reference, with clause 2 rewriting
`channelApply T P.initial` to `P.final`. The sign
is the data-processing inequality's corollary,
derived, never assumed — no clause of the class is
a sign condition on σ (K-ACME2-CIRCULAR). This does
**not** prove `secondLawLayerPrimitive`, which
quantifies over all processes and stands adopted
and unproved, and it claims nothing about physical
processes in general (K-ACME2-CONTACT;
MT-ACME-1 FRONTIER). -/
theorem entropyProduction_nonneg_of_realized
    {P : GibbsProcess ι} (hP : IsChannelRealized P) :
    0 ≤ entropyProduction P := by
  obtain ⟨T, v, hT, hv, hvs, hinv, hfin, hflow⟩ := hP
  have hdrop := relEntropyW_drop_nonneg_of_invariant
    hT P.initial_prob hv hvs hinv
  rw [← hfin] at hdrop
  have heq : entropyProduction P
      = relEntropyW P.initial v - relEntropyW P.final v := by
    unfold entropyProduction
    rw [hflow]
    ring
  rw [heq]
  exact hdrop

/-- **The class is nonempty — the identity
realization** (declaration 4, Tier T1 — proved):
for every probability weight `w` at full support,
the trivial process with `initial = final = w` and
zero entropy flow is channel-realized, by the
identity channel (S1's `channelId`, cited) at
reference `w`. Clause 3 checks as
`0 = 0 − (D(w‖w) − D(w‖w))` via REL-1's
`relEntropyW_self` (cited, K-ACME-DUP). This
exhibits one realized process per full-support
weight; it claims nothing about which other
processes are realized. -/
theorem isChannelRealized_id {w : ι → ℝ}
    (hw : IsProbWeight w) (hws : ∀ i, 0 < w i) :
    IsChannelRealized
      (⟨w, w, 0, hw, hw⟩ : GibbsProcess ι) := by
  classical
  refine ⟨channelId, w, channelId_isStochastic, hw, hws,
    channelApply_id w, (channelApply_id w).symm, ?_⟩
  simp [relEntropyW_self hw]

/-- **Ceiling card for the S4 realizability pin**
(declaration 5, definition, no theorem): T5 ·
NO CLAIM · DIAL-INELIGIBLE · dials 1/4, dials move 0.
This pin defines the realizability class
`IsChannelRealized` (stochastic channel + invariant
full-support reference + channel dynamics + flow
datum pinned by clause 3, carded as class
**definition**, not discovery — K-ACME2-CHOSEN),
proves σ over the class equals the relative-entropy
drop by definitional unfolding, proves
`0 ≤ entropyProduction P` over the class as S3's
DPI corollary (sign derived, never assumed, no
clause a sign condition on σ — K-ACME2-CIRCULAR;
S3/S1/SL-1/REL-1 cited, never re-proved —
K-ACME-DUP), and exhibits the class nonempty via
the identity channel. It does **not** prove
`secondLawLayerPrimitive` (all processes; adopted
and unproved), claims nothing about every physical
process being realized, pins the reference to no
Gibbs weight (arbitrary invariant full-support `v`;
P-S4-1 downstream chair), and carries no modular
content (K-ACME2-CONTACT; MT-ACME-1 FRONTIER);
no office names (K-OFFICE-NAME). MT-ACME-2's strong
form as physics stays OPEN / FRONTIER; the S1–S4
sequence is complete as scoped. -/
def GibbsChannelRealizabilityCeiling : Prop := True

end ThetLogos
