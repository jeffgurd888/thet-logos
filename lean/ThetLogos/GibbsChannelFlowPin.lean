import Mathlib.Tactic
import ThetLogos.GibbsChannelPin
import ThetLogos.WeightRelativeEntropyPin

/-!
# ThetLogos.GibbsChannelFlowPin — the flow of a channel step, ACME strong-form step S2 (F-REL)

Commissioned by Zero's ruling on chair item P-S2-1,
2026-12-10 ~10:54 EST: **the flow of a channel step is
F-REL**, the relative-entropy form. Priced by the S2
scope (`~/workspace/your_files/scope-acme-s2-channel-flow-2026-12-10.md`,
§2/§4/§6).

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4,
dials move 0.** MT-ACME-2's strong form stays OPEN /
FRONTIER; S3 (the sign theorem as a channel theorem,
whose engine is data processing) and S4 (the
realizability class, the binding to `GibbsProcess`)
are not built.

## What this brick is

S1 (`GibbsChannelPin`, ledger 247) built the channel
object; REL-1 (`WeightRelativeEntropyPin`, ledger 244)
built the relative-entropy object. S2 defines the
**flow of one channel step** from those landed pieces
only:

`channelFlow T w := relEntropyW w (channelApply T w)`
— `D(w ‖ T w)`, the relative entropy of the weight
against its own channel image. The flow is **derived
from the channel's data**; it is not carried as a free
datum (the strong form's whole point: `entropyProduction`
at the Gibbs/KMS layer carries a free flow datum, and
this quantity is what a derived replacement must be
built from — no binding between the two is stated or
implied here).

First theorems, exactly three: the identity
channel's flow is `0`; the flow at a permutation
channel is `0` when `w` is invariant under the
relabeling; and the flow is nonnegative wherever the
channel image is at full support (the Gibbs
inequality, cited from REL-1).

**No data-processing inequality is consumed by this
brick.** There is no monotone-step pin here and no
DPI hypothesis or input field anywhere in the module:
the flow quantity carries **no free datum** and no
assumed monotonicity. Data processing for
`relEntropyW` under `channelApply` — if proved at
all — is a separate chair (S2-DPI), not ruled, and
nothing in this module imports or presupposes it.

**Name-bets carded for later translation (neither is
built here):** (a) *zero-iff orientation* — at the
landed signature `relEntropyW w v = ∑ i, w i *
log (w i / v i)`, the zero-iff statement, when it
comes, reads `relEntropyW w v = 0 ↔ w = v` with the
**first** argument the weight and the **second** the
reference; in flow form, `channelFlow T w = 0` would
translate to `w = channelApply T w` in that order,
not the reverse. Only the `←` direction at `w = v`
exists today (`relEntropyW_self`); the `→` direction
is not in this brick. (b) *iterate-antitone form* —
any future monotone-step statement over iterates
`Tⁿ` would be antitone in the step count at the
signature `channelFlow T (channelApply^[n] T w)`
decreasing in `n`; that statement needs DPI and is
not in this brick.

## A correction to the scope's pricing, carded

The S2 scope §4 priced "flow at a permutation channel
is 0" as a first theorem. **That statement is false
for F-REL**: `D(w ‖ w ∘ e⁻¹)` measures the displacement
of the weight under the relabeling and is nonzero for
a general `w`. The ledger-243 fact that isolated
permutation processes carry σ = 0 is an *endpoint*
fact (`entropyW (w ∘ e⁻¹) = entropyW w`); it does not
transfer to the relative-entropy form, and this brick
does not pretend otherwise. What ships instead is the
true statement: the permutation flow's vanishing at
invariant weights. The
correction is disclosed here and in the ledger record;
the definition Zero ruled is unchanged.

## Fences (scope §6)

- **K-ACME2-CIRCULAR** — no clause in this module is
  a sign condition on σ; σ does not appear. The
  nonnegativity theorem is the Gibbs inequality for
  `D(w ‖ T w)`, not a sign condition on entropy
  production.
- **K-ACME2-CHOSEN** — built only from base-set data
  (finite sums, `IsProbWeight`, `relEntropyW`,
  `channelApply`); nothing chosen or fitted.
- **K-ACME-DUP** — landed facts cited, never
  re-proved: `channelApply_id`,
  `channelApply_permChannel`, `channelApply_isProbWeight`
  (S1); `relEntropyW_self`, `relEntropyW_nonneg`
  (REL-1); ledger 243's permutation fact cited as
  text, never re-proved.
- **K-ACME2-CONTACT** — nothing here is a proof of
  the second law or a discharge of the Second-Law
  Layer Ruling, and nothing here is modular content;
  MT-ACME-1 stays FRONTIER; the ruling stands adopted
  and unproved. No modular tie is stated or implied.
- **K-OFFICE-NAME** — no object in this module carries
  an office name; the S-names belong to the ACME
  strong-form series exclusively.
- No binding to `GibbsProcess` (that is S4); no
  detailed-balance vocabulary (the F-END route was
  not ruled; P-S2-2 does not arise).
-/

namespace ThetLogos

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The flow of a channel step, F-REL form**
(declaration 1, Tier T1 — definition):
`channelFlow T w = relEntropyW w (channelApply T w)`,
the relative entropy `D(w ‖ T w)` of a weight against
its own channel image. Derived from the channel's
data, never a free datum. Total on all inputs by
REL-1's convention; the theorems carry the hypotheses.
Ruled by Zero on P-S2-1, 2026-12-10. -/
noncomputable def channelFlow (T : ι → ι → ℝ) (w : ι → ℝ) : ℝ :=
  relEntropyW w (channelApply T w)

/-- **The identity channel's flow vanishes**
(declaration 2, Tier T1 — proved): `channelFlow
channelId w = 0` for a probability weight — the
channel image is `w` itself (`channelApply_id`, S1)
and self relative entropy is `0` (`relEntropyW_self`,
REL-1). Cited, never re-proved (K-ACME-DUP). -/
theorem channelFlow_id {w : ι → ℝ} (hw : IsProbWeight w) :
    channelFlow channelId w = 0 := by
  unfold channelFlow
  rw [channelApply_id]
  exact relEntropyW_self hw


/-- **The permutation flow vanishes at invariant
weights** (declaration 3, Tier T1 — proved): if
`w (e.symm j) = w j` for every `j`, then
`channelFlow (permChannel e) w = 0`. The relabeling
image is `w` itself, and `relEntropyW_self` closes.
This is the true F-REL form of the ledger-243
permutation fact; the endpoint σ = 0 of that ledger
is cited, never re-proved (K-ACME-DUP). -/
theorem channelFlow_permChannel_of_invariant (e : Equiv.Perm ι)
    {w : ι → ℝ} (hw : IsProbWeight w)
    (hinv : ∀ j, w (e.symm j) = w j) :
    channelFlow (permChannel e) w = 0 := by
  unfold channelFlow
  rw [channelApply_permChannel]
  have h : (fun j => w (e.symm j)) = w := funext hinv
  rw [h]
  exact relEntropyW_self hw


/-- **The flow is nonnegative at full support**
(declaration 4, Tier T1 — proved): for a stochastic
channel `T` and a probability weight `w` whose
channel image is at full support,
`0 ≤ channelFlow T w`. The channel image is a
probability weight (`channelApply_isProbWeight`, S1)
and the Gibbs inequality (`relEntropyW_nonneg`,
REL-1) closes. This is the sign of `D(w ‖ T w)`, not
a sign condition on σ (K-ACME2-CIRCULAR): σ does not
appear, and nothing here discharges the Second-Law
Layer Ruling (K-ACME2-CONTACT). -/
theorem channelFlow_nonneg {T : ι → ι → ℝ} {w : ι → ℝ}
    (hT : IsStochasticChannel T) (hw : IsProbWeight w)
    (hpos : ∀ j, 0 < channelApply T w j) :
    0 ≤ channelFlow T w :=
  relEntropyW_nonneg hw (channelApply_isProbWeight hT hw) hpos

/-- **Ceiling card for the S2 flow pin** (declaration
5, definition, no theorem): T5 · NO CLAIM ·
DIAL-INELIGIBLE · dials 1/4, dials move 0. This pin
defines the flow of a channel step in the F-REL form
Zero ruled on P-S2-1 (2026-12-10) —
`D(w ‖ T w)`, derived from channel data, no free
datum, no DPI consumed, no monotone-step pin — and
proves exactly three theorems: vanishing at the
identity channel, vanishing at invariant weights
under relabeling, and nonnegativity at full support. It
states NO σ content, NO detailed-balance vocabulary,
NO binding to `GibbsProcess` (S4 is not built), and
NO modular tie (MT-ACME-1 FRONTIER). S3's engine —
data processing for `relEntropyW` under `channelApply`
— does not exist yet and is not claimed. MT-ACME-2's
strong form stays OPEN / FRONTIER. The scope §4
pricing error ("permutation flow is 0") is corrected
on the module face: the F-REL permutation flow is a
displacement quantity, zero exactly at invariant
weights. Name-bets carded on the module face:
zero-iff orientation (`relEntropyW w v = 0 ↔ w = v`,
first argument weight, second reference; only `←`
exists today) and iterate-antitone form
(`channelFlow T (channelApply^[n] T w)` antitone in
`n`, DPI-dependent) — neither built here. -/
def GibbsChannelFlowCeiling : Prop := True

end ThetLogos
