import Mathlib.Tactic
import ThetLogos.GibbsChannelDataProcessingPin

/-!
# ThetLogos.GibbsChannelSignPin — the sign theorem, channel form, ACME strong-form step S3-2

Commissioned by Zero's order "build s3 and s4",
2026-12-10. This brick is **S3-2 only**: the sign
theorem in channel form, as a corollary of S3-1's
data-processing inequality. S4 (the realizability
class, the binding to `GibbsProcess`) is next and is
not built here.

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4,
dials move 0.** MT-ACME-2's strong form stays OPEN /
FRONTIER.

## What this brick is

S3-1 (`GibbsChannelDataProcessingPin`, ledger 252)
proved data processing:
`relEntropyW (channelApply T w) (channelApply T v)
  ≤ relEntropyW w v`
for a stochastic channel `T`, probability weights
`w, v`, and the reference `v` at full support. This
brick spends that theorem — cited, never re-proved —
at an **invariant reference**: a probability weight
`v` at full support with `channelApply T v = v`.
The invariant-weight hypothesis is carded plainly:
it is a hypothesis of every theorem below, not a
conclusion, and no claim is made that such a `v`
exists for a given `T`, nor about the boundary case
where `v` has a zero coordinate. Under it:

1. `relEntropyW (channelApply T w) v
     ≤ relEntropyW w v` — one channel step does not
   increase the relative entropy to the invariant
   reference (monotone approach to `v`).
2. `0 ≤ relEntropyW w v
     - relEntropyW (channelApply T w) v` — the drop
   over one step is nonnegative. This is the sign
   statement of this brick, in channel form.
3. The iterate form: for every `n`,
   `relEntropyW ((channelApply T)^[n+1] w) v
     ≤ relEntropyW ((channelApply T)^[n] w) v` —
   the sequence of relative entropies to `v` is
   antitone along the channel iterates. The iterate
   stays a probability weight by S1's
   `channelApply_isProbWeight`, cited at each step.

## Fences

- **K-ACME2-CIRCULAR** — σ does not appear in this
  module; no clause is a sign condition on σ or on a
  component of σ, and no sign condition is assumed
  anywhere. The nonnegative drop is a corollary of
  the proved data-processing inequality (S3-1), not
  an input.
- **K-ACME2-CHOSEN** — built only from base-set data
  (`IsProbWeight`, `IsStochasticChannel`,
  `channelApply`, `relEntropyW`) and the landed DPI;
  nothing is chosen, assumed, or fitted, and the
  invariant-weight condition enters as an explicit
  hypothesis, never as a field of a definition.
- **K-ACME-DUP** — landed facts are cited, never
  re-proved: data processing is S3-1's
  (`relEntropyW_channelApply_le`, ledger 252), the
  channel object and `channelApply_isProbWeight` are
  S1's (`GibbsChannelPin`), the relative-entropy
  object is REL-1's (`WeightRelativeEntropyPin`),
  and S2's flow (`GibbsChannelFlowPin`, ledger 251)
  is cited as text.
- **K-ACME2-CONTACT** — nothing here is a proof of
  the second law or a discharge of the Second-Law
  Layer Ruling: the operative statement (entropy
  production ≥ 0 at the Gibbs/KMS layer) stands
  adopted and unproved, and nothing here is modular /
  Tomita–Takesaki content; MT-ACME-1 stays FRONTIER.
  A nonnegative relative-entropy drop toward an
  invariant reference, at the finite seat, is not
  the second law.
- **K-OFFICE-NAME** — no object in this module
  carries an office name; the S-names belong to the
  ACME strong-form series exclusively.
- No binding to `GibbsProcess` (that is S4); no
  detailed-balance vocabulary.
-/

namespace ThetLogos

variable {ι : Type*} [Fintype ι]

/-- **Monotone approach to an invariant reference**
(declaration 1, Tier T1 — proved): for a stochastic
channel `T`, a probability weight `w`, and a
probability weight `v` at full support that is
**invariant** under the channel
(`channelApply T v = v` — hypothesis carded plainly,
existence not claimed),
`relEntropyW (channelApply T w) v ≤ relEntropyW w v`.
Route: S3-1's data-processing inequality
(`relEntropyW_channelApply_le`, ledger 252, cited
never re-proved) with the invariant-weight equation
rewritten into its left side. σ does not appear and
no sign condition is assumed (K-ACME2-CIRCULAR). -/
theorem relEntropyW_channelApply_le_of_invariant
    {T : ι → ι → ℝ} {w v : ι → ℝ}
    (hT : IsStochasticChannel T) (hw : IsProbWeight w)
    (hv : IsProbWeight v) (hvs : ∀ i, 0 < v i)
    (hinv : channelApply T v = v) :
    relEntropyW (channelApply T w) v ≤ relEntropyW w v := by
  have h := relEntropyW_channelApply_le hT hw hv hvs
  rw [hinv] at h
  exact h

/-- **The drop is nonnegative — the sign theorem,
channel form** (declaration 2, Tier T1 — proved):
under the same hypotheses (stochastic `T`, probability
`w`, invariant probability reference `v` at full
support, invariant-weight hypothesis carded plainly),
`0 ≤ relEntropyW w v - relEntropyW (channelApply T w) v`.
Route: declaration 1, rearranged. The sign is a
corollary of the proved data-processing inequality,
never an assumed sign condition on σ — σ is absent
from this module (K-ACME2-CIRCULAR) — and this is not
a proof of the second law, whose operative statement
stands adopted and unproved (K-ACME2-CONTACT;
MT-ACME-1 FRONTIER). -/
theorem relEntropyW_drop_nonneg_of_invariant
    {T : ι → ι → ℝ} {w v : ι → ℝ}
    (hT : IsStochasticChannel T) (hw : IsProbWeight w)
    (hv : IsProbWeight v) (hvs : ∀ i, 0 < v i)
    (hinv : channelApply T v = v) :
    0 ≤ relEntropyW w v - relEntropyW (channelApply T w) v := by
  have h := relEntropyW_channelApply_le_of_invariant hT hw hv hvs hinv
  linarith

/-- **Iterate-antitone approach to an invariant
reference** (declaration 3, Tier T1 — proved): under
the same hypotheses (stochastic `T`, probability `w`,
invariant probability reference `v` at full support),
for every `n`,
`relEntropyW ((channelApply T)^[n+1] w) v
  ≤ relEntropyW ((channelApply T)^[n] w) v`:
the relative entropy to `v` is antitone along the
channel iterates. Route: declaration 1 at the `n`-th
iterate, which stays a probability weight by S1's
`channelApply_isProbWeight` (cited, K-ACME-DUP) by
induction on `n`; only `v`'s full support is spent,
as in S3-1. No convergence claim is made — antitone
is all that is proved here. -/
theorem relEntropyW_channelApply_iterate_succ_le_of_invariant
    {T : ι → ι → ℝ} {w v : ι → ℝ}
    (hT : IsStochasticChannel T) (hw : IsProbWeight w)
    (hv : IsProbWeight v) (hvs : ∀ i, 0 < v i)
    (hinv : channelApply T v = v) (n : ℕ) :
    relEntropyW ((channelApply T)^[n + 1] w) v ≤
      relEntropyW ((channelApply T)^[n] w) v := by
  classical
  have hprob : ∀ k, IsProbWeight ((channelApply T)^[k] w) := by
    intro k
    induction k with
    | zero => exact hw
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact channelApply_isProbWeight hT ih
  rw [Function.iterate_succ_apply']
  exact relEntropyW_channelApply_le_of_invariant hT (hprob n) hv hvs hinv

/-- **Ceiling card for the S3-2 sign pin**
(declaration 4, definition, no theorem): T5 ·
NO CLAIM · DIAL-INELIGIBLE · dials 1/4, dials move 0.
This pin proves exactly three theorems, all corollaries
of S3-1's data-processing inequality at an invariant
reference (invariant-weight hypothesis carded plainly,
existence not claimed): monotone approach
`relEntropyW (channelApply T w) v ≤ relEntropyW w v`,
the nonnegative drop
`0 ≤ relEntropyW w v - relEntropyW (channelApply T w) v`
(the sign theorem in channel form), and the
iterate-antitone form along `(channelApply T)^[n] w`
(no convergence claimed). The sign is derived from the
proved DPI, never assumed; σ does not appear and no
clause is a sign condition on σ (K-ACME2-CIRCULAR);
nothing is chosen or fitted (K-ACME2-CHOSEN); S3-1, S1,
and REL-1 are cited, never re-proved (K-ACME-DUP);
nothing here is a proof of the second law — its
operative statement stands adopted and unproved — a
discharge of the Second-Law Layer Ruling, or modular
content (K-ACME2-CONTACT; MT-ACME-1 FRONTIER); no
office names (K-OFFICE-NAME). No binding to
`GibbsProcess` (S4 is next, not built); MT-ACME-2's
strong form stays OPEN / FRONTIER. -/
def GibbsChannelSignCeiling : Prop := True

end ThetLogos
