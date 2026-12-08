import Mathlib.Tactic

/-!
# ThetLogos.PrivacyContractCounterexamplePin — the privacy-contract puzzle: counterexample (lane grade)

A response brick to Heath Sanchez's Lean puzzle (LinkedIn, 2026-12-07):
two total programs take a secret bit and an independent, uniformly random
hidden seed, and each returns one bit. They agree on (1) every pointwise
contract — for every predicate `P(secret, output)`, all executions of `A`
satisfy `P` iff all executions of `B` do — and (2) the exact output
distribution, averaged over a uniformly random secret. `A`'s output is
independent of the secret. Must `B`'s be?

**Answer: NO.** This brick formalizes the question faithfully and gives the
smallest counterexample: a four-value seed. `A` ignores the secret and
outputs the first seed bit (count of `true` outputs `2` at each secret);
`B` outputs the OR of the seed bits at secret `false` (count `3`) and the
AND at secret `true` (count `1`). Per-secret attainable output sets agree
(`{false, true}` at both secrets), so every pointwise contract agrees; the
averaged distribution agrees (`2 + 2 = 3 + 1` total `true` counts); `A` is
independent; `B` is not (`3 ≠ 1`).

The hinge of the puzzle is the bridge theorem
`contractAgree_iff_range`: pointwise-contract agreement is *exactly*
per-secret equality of attainable output sets. Contracts see which outputs
can occur, never how often — that gap is the whole puzzle.

Distributions are stated as count equalities over `ℕ` (uniform counting
measure on a finite seed type), never as rational casts.

Lane-grade bank only; the census of record is not moved by this brick.
**NO CLAIM · dials 1/4.** The companion minimality brick
(`PrivacyContractMinimalityPin`) proves no counterexample exists on a
seed of cardinality `≤ 3`.
-/

namespace ThetLogos.PrivacyContractCounterexamplePin

/-- Pointwise-contract agreement, stated exactly as posed: for every
predicate `P` on `(secret, output)`, all executions of `A` satisfy `P`
iff all executions of `B` do. Executions range over all secrets and all
seeds. -/
def ContractAgree {Seed : Type*} (A B : Bool → Seed → Bool) : Prop :=
  ∀ P : Bool → Bool → Prop, (∀ s r, P s (A s r)) ↔ (∀ s r, P s (B s r))

/-- The number of seeds at a fixed secret on which `f` outputs `true`.
Under the uniform distribution on a finite seed type, per-secret output
counts are the distribution. -/
def countOnes {Seed : Type*} [Fintype Seed] (f : Bool → Seed → Bool) (s : Bool) : ℕ :=
  (Finset.univ.filter (fun r => f s r = true)).card

/-- Averaged-distribution agreement: with the secret uniform over
`{false, true}` and the seed uniform, the output distributions of `A`
and `B` agree iff their total counts of `true` outputs over both
secrets agree (both totals range over the same `2 * card Seed`
executions). -/
def DistAgree {Seed : Type*} [Fintype Seed] (A B : Bool → Seed → Bool) : Prop :=
  countOnes A false + countOnes A true = countOnes B false + countOnes B true

/-- Independence of a program's output from the secret: the per-secret
counts of `true` outputs are equal. -/
def Independent {Seed : Type*} [Fintype Seed] (f : Bool → Seed → Bool) : Prop :=
  countOnes f false = countOnes f true

/-- The bridge: pointwise-contract agreement holds iff at every secret
the two programs attain exactly the same set of outputs. -/
theorem contractAgree_iff_range {Seed : Type*} (A B : Bool → Seed → Bool) :
    ContractAgree A B ↔ ∀ s, Set.range (A s) = Set.range (B s) := by
  constructor
  · intro h s
    apply Set.Subset.antisymm
    · intro o ho
      obtain ⟨r, hr⟩ := ho
      have key := (h (fun s' o' => o' ∈ Set.range (B s'))).mpr
        (fun s' r' => Set.mem_range_self r')
      have hmem := key s r
      rwa [hr] at hmem
    · intro o ho
      obtain ⟨r, hr⟩ := ho
      have key := (h (fun s' o' => o' ∈ Set.range (A s'))).mp
        (fun s' r' => Set.mem_range_self r')
      have hmem := key s r
      rwa [hr] at hmem
  · intro h P
    constructor
    · intro hA s r
      have hmem : B s r ∈ Set.range (A s) := by
        rw [h s]
        exact Set.mem_range_self r
      obtain ⟨r', hr'⟩ := hmem
      rw [← hr']
      exact hA s r'
    · intro hB s r
      have hmem : A s r ∈ Set.range (B s) := by
        rw [← h s]
        exact Set.mem_range_self r
      obtain ⟨r', hr'⟩ := hmem
      rw [← hr']
      exact hB s r'

/-- The independent program: ignores the secret, outputs the first seed
bit. Count of `true` outputs is `2` at each secret. -/
def progA : Bool → Bool × Bool → Bool :=
  fun _ r => r.1

/-- The dependent program: OR of the seed bits at secret `false`
(count of `true` outputs `3`), AND at secret `true` (count `1`). -/
def progB : Bool → Bool × Bool → Bool :=
  fun s r => if s then (r.1 && r.2) else (r.1 || r.2)

/-- The counterexample pair agrees on every pointwise contract: at each
secret both programs attain both outputs. -/
theorem contractAgree_counterexample : ContractAgree progA progB := by
  rw [contractAgree_iff_range]
  intro s
  apply Set.Subset.antisymm
  · intro o ho
    obtain ⟨r, hr⟩ := ho
    cases s <;> cases o
    · exact ⟨(false, false), rfl⟩
    · exact ⟨(true, false), rfl⟩
    · exact ⟨(false, false), rfl⟩
    · exact ⟨(true, true), rfl⟩
  · intro o ho
    obtain ⟨r, hr⟩ := ho
    cases s <;> cases o
    · exact ⟨(false, false), rfl⟩
    · exact ⟨(true, false), rfl⟩
    · exact ⟨(false, false), rfl⟩
    · exact ⟨(true, true), rfl⟩

/-- The distribution half of the counterexample: the averaged output
distributions agree (`2 + 2 = 3 + 1`), `progA` is independent of the
secret, and `progB` is not (`3 ≠ 1`). -/
theorem counterexample_distribution_facts :
    DistAgree progA progB ∧ Independent progA ∧ ¬ Independent progB := by
  refine ⟨?_, ?_, ?_⟩
  · show countOnes progA false + countOnes progA true
      = countOnes progB false + countOnes progB true
    decide
  · show countOnes progA false = countOnes progA true
    decide
  · show ¬ (countOnes progB false = countOnes progB true)
    decide

end ThetLogos.PrivacyContractCounterexamplePin
