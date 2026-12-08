import Mathlib.Tactic
import ThetLogos.PrivacyContractCounterexamplePin
import ThetLogos.PrivacyContractMinimalityPin

/-!
# ThetLogos.PrivacyGeneralTypesPin — the privacy-contract puzzle: general secret and output types (lane grade)

Companion brick to `PrivacyContractCounterexamplePin` (brick 1) and
`PrivacyContractMinimalityPin` (brick 2), generalizing the puzzle beyond
`Bool` outputs in two steps.

**(a) The bridge, general form.** For programs `A B : S → Seed → O` over
*arbitrary* secret type `S` and output type `O` — no finiteness on `S`,
`O`, or the seed is used or needed — pointwise-contract agreement
(every predicate `P : S → O → Prop` holds of all executions of `A` iff it
holds of all executions of `B`) is exactly per-secret equality of
attainable output sets. The range characterization is a statement about
predicates and ranges only; counting never enters it.

**(b) Minimality transfer for general `O`.** Fix the secret at `Bool`.
Read distribution agreement and independence *coordinatewise*: for each
output `o`, count the seeds producing `o`. Any program
`f : Bool → Seed → O` composes with the one-coordinate statistic
`· = o` to give a `Bool` program `stat f o`, and all three of the
puzzle's hypotheses — contract agreement (predicates on the bit pull
back along the statistic to predicates on `O`), averaged distribution
agreement, independence — transfer through the composition, coordinate
by coordinate. Brick 2's minimality applied to the composed programs
then gives independence of `B` at the `o`-coordinate, for every `o`:
on a seed of cardinality `≤ 3`, contract agreement + coordinatewise
averaged-distribution agreement + independence of `A` force independence
of `B`, for outputs in any type with decidable equality.

**Ceiling card:** in (b) the secret stays `Bool` — the averaged
distribution is the two-secret average of brick 1, and general-secret
averaging is **not** claimed. Decidable equality on `O` is used for the
counting filters and the statistic; part (a) needs no instances at all.

Lane-grade bank only; the census of record is not moved by this brick.
**NO CLAIM · dials 1/4.**
-/

namespace ThetLogos.PrivacyGeneralTypesPin

open ThetLogos.PrivacyContractCounterexamplePin
open ThetLogos.PrivacyContractMinimalityPin

/-- Pointwise-contract agreement over a general secret type `S` and
output type `O`: for every predicate `P` on `(secret, output)`, all
executions of `A` satisfy `P` iff all executions of `B` do. -/
def ContractAgreeO {S O Seed : Type*} (A B : S → Seed → O) : Prop :=
  ∀ P : S → O → Prop, (∀ s r, P s (A s r)) ↔ (∀ s r, P s (B s r))

/-- The bridge, general form: pointwise-contract agreement over
arbitrary `S` and `O` holds iff at every secret the two programs attain
exactly the same set of outputs. No finiteness hypothesis appears —
none is needed. -/
theorem contractAgreeO_iff_range {S O Seed : Type*} (A B : S → Seed → O) :
    ContractAgreeO A B ↔ ∀ s, Set.range (A s) = Set.range (B s) := by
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

/-- The number of seeds at a fixed secret on which `f` outputs exactly
`o` — the coordinatewise generalization of `countOnes`. -/
def countOf {O Seed : Type*} [Fintype Seed] [DecidableEq O]
    (f : Bool → Seed → O) (o : O) (s : Bool) : ℕ :=
  (Finset.univ.filter (fun r => f s r = o)).card

/-- Coordinatewise averaged-distribution agreement: at every output
coordinate, the total counts over both secrets agree. -/
def DistAgreeO {O Seed : Type*} [Fintype Seed] [DecidableEq O]
    (A B : Bool → Seed → O) : Prop :=
  ∀ o, countOf A o false + countOf A o true
    = countOf B o false + countOf B o true

/-- Coordinatewise independence: at every output coordinate, the
per-secret counts agree. -/
def IndependentO {O Seed : Type*} [Fintype Seed] [DecidableEq O]
    (f : Bool → Seed → O) : Prop :=
  ∀ o, countOf f o false = countOf f o true

/-- The one-coordinate statistic of a program: output the bit
`f s r = o`. Composing a general-output program with this statistic
gives a `Bool` program of the puzzle's original shape. -/
def stat {O Seed : Type*} [DecidableEq O] (f : Bool → Seed → O) (o : O) :
    Bool → Seed → Bool :=
  fun s r => decide (f s r = o)

/-- The statistic's `true`-count at a secret is the program's
`o`-coordinate count there. -/
theorem countOnes_stat {O Seed : Type*} [Fintype Seed] [DecidableEq O]
    (f : Bool → Seed → O) (o : O) (s : Bool) :
    countOnes (stat f o) s = countOf f o s := by
  unfold countOnes countOf stat
  simp only [decide_eq_true_eq]

/-- Contract agreement transfers through the statistic: predicates on
the bit pull back along `· = o` to predicates on `O`. -/
theorem contractAgree_stat {O Seed : Type*} [DecidableEq O]
    {A B : Bool → Seed → O} (h : ContractAgreeO A B) (o : O) :
    ContractAgree (stat A o) (stat B o) := by
  intro P
  exact h (fun s x => P s (decide (x = o)))

/-- Minimality transfer: on any seed of cardinality `≤ 3`, any two
general-output programs agreeing on all pointwise contracts and on the
coordinatewise averaged output distribution, with `A` coordinatewise
independent of the secret, have `B` coordinatewise independent too. -/
theorem independentO_of_card_le_three {O Seed : Type*} [Fintype Seed]
    [DecidableEq O] (A B : Bool → Seed → O) (hcard : Fintype.card Seed ≤ 3)
    (hC : ContractAgreeO A B) (hD : DistAgreeO A B) (hI : IndependentO A) :
    IndependentO B := by
  intro o
  have hInd : Independent (stat B o) :=
    independent_of_card_le_three (stat A o) (stat B o) hcard
      (contractAgree_stat hC o)
      (by
        show countOnes (stat A o) false + countOnes (stat A o) true
          = countOnes (stat B o) false + countOnes (stat B o) true
        rw [countOnes_stat, countOnes_stat, countOnes_stat, countOnes_stat]
        exact hD o)
      (by
        show countOnes (stat A o) false = countOnes (stat A o) true
        rw [countOnes_stat, countOnes_stat]
        exact hI o)
  have hInd' : countOnes (stat B o) false = countOnes (stat B o) true := hInd
  rw [countOnes_stat, countOnes_stat] at hInd'
  exact hInd'

end ThetLogos.PrivacyGeneralTypesPin
