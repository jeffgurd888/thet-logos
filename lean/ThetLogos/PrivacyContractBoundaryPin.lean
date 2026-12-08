import Mathlib.Tactic
import ThetLogos.PrivacyContractCounterexamplePin

/-!
# ThetLogos.PrivacyContractBoundaryPin — the privacy-contract puzzle: the dichotomy half (lane grade)

Companion brick to `PrivacyContractCounterexamplePin` (brick 1) and
`PrivacyContractMinimalityPin` (brick 2). Bricks 1–2 settled the puzzle as
posed: with distribution agreement **averaged over the secret**, an
independent program `A` can be matched by a dependent program `B` (first
at seed cardinality `4`). This brick proves the other half of the
classification: if distribution agreement holds **per secret** — at each
secret separately, not merely on average — then independence *does*
transport from `A` to `B`, over any finite seed type. The averaged form
of bricks 1–2 is exactly where the transport breaks; the per-secret form
is exactly where it holds. Together the three bricks classify the
puzzle's agreement notions completely: contract agreement plus averaged
distribution agreement does not force independence (brick 1, minimally at
cardinality `4` — brick 2); contract agreement plus per-secret
distribution agreement does (this brick).

The transport is a three-step rewrite of counts; contract agreement is
not even needed for it — per-secret distribution agreement plus
independence of `A` already suffices, and the combined classification
theorem below keeps the contract hypothesis only to mirror the puzzle's
own hypothesis set.

**Ceiling card:** this completes the agreement-classification for the
puzzle's notions (pointwise contracts, averaged vs per-secret count
agreement, independence as per-secret count equality, over `Bool`
secrets and outputs and uniform finite seeds). It does **not** generalize
the secret or output types, and it does not touch weighted seeds — the
weighted boundary is `PrivacyWeightedSeedPin`'s seat (brick 4).

Lane-grade bank only; the census of record is not moved by this brick.
**NO CLAIM · dials 1/4.**
-/

namespace ThetLogos.PrivacyContractBoundaryPin

open ThetLogos.PrivacyContractCounterexamplePin

/-- Per-secret distribution agreement: at **each** secret separately,
the counts of `true` outputs of `A` and `B` agree — as opposed to brick
1's `DistAgree`, which only asks the totals over both secrets to agree
(the averaged form). -/
def PerSecretDistAgree {Seed : Type*} [Fintype Seed] (A B : Bool → Seed → Bool) : Prop :=
  ∀ s, countOnes A s = countOnes B s

/-- The dichotomy half: per-secret distribution agreement transports
independence. If at each secret `B` produces `true` exactly as often as
`A`, and `A`'s frequency does not depend on the secret, then neither
does `B`'s. -/
theorem independent_of_perSecretDistAgree {Seed : Type*} [Fintype Seed]
    (A B : Bool → Seed → Bool) (hP : PerSecretDistAgree A B)
    (hI : Independent A) :
    Independent B := by
  show countOnes B false = countOnes B true
  rw [← hP false, ← hP true]
  exact hI

/-- The combined classification, in the puzzle's own hypothesis shape:
pointwise-contract agreement **and** per-secret distribution agreement,
with `A` independent, force `B` independent — over any finite seed type.
(Contrast bricks 1–2: replace per-secret agreement by its averaged form
and the conclusion fails, first at seed cardinality `4`. The contract
hypothesis `hC` is carried to mirror the puzzle's hypotheses; the
transport itself uses only `hP` and `hI`.) -/
theorem independent_of_contract_and_perSecret {Seed : Type*} [Fintype Seed]
    (A B : Bool → Seed → Bool) (hC : ContractAgree A B)
    (hP : PerSecretDistAgree A B) (hI : Independent A) :
    Independent B :=
  independent_of_perSecretDistAgree A B hP hI

end ThetLogos.PrivacyContractBoundaryPin
