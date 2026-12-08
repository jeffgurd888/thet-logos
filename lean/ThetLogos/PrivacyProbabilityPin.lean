import Mathlib.Tactic
import ThetLogos.PrivacyContractCounterexamplePin
import ThetLogos.PrivacyContractMinimalityPin

/-!
# ThetLogos.PrivacyProbabilityPin — the privacy-contract puzzle: probability-native restatement (lane grade)

Companion brick to `PrivacyContractCounterexamplePin` (brick 1) and
`PrivacyContractMinimalityPin` (brick 2). Bricks 1–2 state distributions
as count equalities over `ℕ` — the uniform counting measure in disguise.
This brick restates the puzzle in the probability language it was posed
in: `probOne f s` is the probability that program `f` outputs `true` at
secret `s` under the uniform distribution on the finite seed type, a
rational number, and `avgProb f` is its average over the uniform secret.

The content is a **transport**, proved once: for a nonempty seed,
probabilities agree iff the underlying counts agree (division by the
fixed positive rational `card Seed` is injective). Brick 1's
counterexample then reads `probOne progA ≡ 1/2`, `probOne progB false =
3/4`, `probOne progB true = 1/4`, with equal averaged probabilities
`1/2`; and brick 2's minimality transports to: on a seed of cardinality
`≤ 3`, the puzzle's hypotheses force `probOne B false = probOne B true`.

All rational facts are proved by `norm_num` and field manipulations on
top of the `ℕ` count facts — no `decide` on rational goals (the kernel
`decide` stalls on `Rat` arithmetic in this pin; that is a tooling fact,
recorded in the house notes, not a gap in the mathematics).

**Ceiling card:** the probabilities here are the uniform-seed /
uniform-secret rational forms of the same finite counts. No measure
theory, no real-valued distributions, no non-uniform seed is claimed.

Lane-grade bank only; the census of record is not moved by this brick.
**NO CLAIM · dials 1/4.**
-/

namespace ThetLogos.PrivacyProbabilityPin

open ThetLogos.PrivacyContractCounterexamplePin
open ThetLogos.PrivacyContractMinimalityPin

/-- The probability that `f` outputs `true` at secret `s`, under the
uniform distribution on the finite seed type: the `true`-count over the
seed cardinality, as a rational. -/
def probOne {Seed : Type*} [Fintype Seed] (f : Bool → Seed → Bool) (s : Bool) : ℚ :=
  (countOnes f s : ℚ) / (Fintype.card Seed : ℚ)

/-- The averaged output probability: `probOne` averaged over the uniform
secret. -/
def avgProb {Seed : Type*} [Fintype Seed] (f : Bool → Seed → Bool) : ℚ :=
  (probOne f false + probOne f true) / 2

/-- The transport: over a nonempty finite seed, output probabilities
agree iff the underlying `true`-counts agree — stated for two programs
at two (possibly different) secrets, since the same fixed denominator
divides both sides. -/
theorem probOne_eq_iff {Seed : Type*} [Fintype Seed] (hn : 0 < Fintype.card Seed)
    (f g : Bool → Seed → Bool) (s t : Bool) :
    probOne f s = probOne g t ↔ countOnes f s = countOnes g t := by
  have hnQ : (Fintype.card Seed : ℚ) ≠ 0 := by
    have h : (0 : ℚ) < (Fintype.card Seed : ℚ) := by exact_mod_cast hn
    exact ne_of_gt h
  unfold probOne
  constructor
  · intro h
    have h2 : (countOnes f s : ℚ) = (countOnes g t : ℚ) := by
      have h3 := congrArg (· * (Fintype.card Seed : ℚ)) h
      rwa [div_mul_cancel₀ _ hnQ, div_mul_cancel₀ _ hnQ] at h3
    exact_mod_cast h2
  · intro h
    rw [h]

/-- The counterexample in probability language, independent side:
`progA` outputs `true` with probability `1/2` at each secret. -/
theorem probOne_progA :
    probOne progA false = 1 / 2 ∧ probOne progA true = 1 / 2 := by
  have h0 : countOnes progA false = 2 := by decide
  have h1 : countOnes progA true = 2 := by decide
  have hc : Fintype.card (Bool × Bool) = 4 := by decide
  refine ⟨?_, ?_⟩ <;> unfold probOne <;> rw [hc]
  · rw [h0]; norm_num
  · rw [h1]; norm_num

/-- The counterexample in probability language, dependent side: at
secret `false`, `progB` outputs `true` with probability `3/4`. -/
theorem probOne_progB_false : probOne progB false = 3 / 4 := by
  have h0 : countOnes progB false = 3 := by decide
  have hc : Fintype.card (Bool × Bool) = 4 := by decide
  unfold probOne
  rw [h0, hc]
  norm_num

/-- At secret `true`, `progB` outputs `true` with probability `1/4`. -/
theorem probOne_progB_true : probOne progB true = 1 / 4 := by
  have h1 : countOnes progB true = 1 := by decide
  have hc : Fintype.card (Bool × Bool) = 4 := by decide
  unfold probOne
  rw [h1, hc]
  norm_num

/-- The averaged output probabilities of the counterexample pair agree:
both are `1/2`, although `progB`'s per-secret probabilities are `3/4`
and `1/4`. -/
theorem avgProb_counterexample_agree : avgProb progA = avgProb progB := by
  obtain ⟨ha0, ha1⟩ := probOne_progA
  unfold avgProb
  rw [ha0, ha1, probOne_progB_false, probOne_progB_true]
  norm_num

/-- Minimality transported: on any seed of cardinality `≤ 3`, any
program `B` agreeing with an independent program `A` on all pointwise
contracts and on the averaged output distribution has equal per-secret
output probabilities — `B` is independent, in probability language.
(The hypotheses are brick 1's count forms; the conclusion is the
probability form, via `probOne_eq_iff`.) -/
theorem probOne_eq_of_card_le_three {Seed : Type*} [Fintype Seed]
    (A B : Bool → Seed → Bool) (hcard : Fintype.card Seed ≤ 3)
    (hC : ContractAgree A B) (hD : DistAgree A B) (hI : Independent A) :
    probOne B false = probOne B true := by
  have hInd : Independent B := independent_of_card_le_three A B hcard hC hD hI
  rcases Nat.eq_zero_or_pos (Fintype.card Seed) with h0 | hpos
  · -- Empty seed: both counts vanish and both probabilities are `0 / 0 = 0`.
    have e0 : countOnes B false = 0 :=
      Nat.eq_zero_of_le_zero (h0 ▸ countOnes_le_card B false)
    have e1 : countOnes B true = 0 :=
      Nat.eq_zero_of_le_zero (h0 ▸ countOnes_le_card B true)
    simp [probOne, e0, e1, h0]
  · exact (probOne_eq_iff hpos B B false true).mpr hInd

end ThetLogos.PrivacyProbabilityPin
