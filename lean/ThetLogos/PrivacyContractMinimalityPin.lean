import Mathlib.Tactic
import ThetLogos.PrivacyContractCounterexamplePin

/-!
# ThetLogos.PrivacyContractMinimalityPin — the privacy-contract puzzle: minimality (lane grade)

Companion brick to `PrivacyContractCounterexamplePin`. The counterexample
there lives on a seed of cardinality `4` (`Bool × Bool`). This brick proves
that is the smallest possible seed, in the strongest form: over **any**
finite seed type, any pair of programs `A`, `B` satisfying
pointwise-contract agreement, averaged-distribution agreement, and
independence of `A`, with `B` dependent on the secret, forces
`4 ≤ Fintype.card Seed`. In particular no counterexample exists on a seed
of cardinality `≤ 3`, for any seed type of that cardinality.

The proof is the counting argument. Write `k` for `A`'s per-secret count
of `true` outputs (one number, by independence), and `m₀`, `m₁` for `B`'s
per-secret counts. Distribution agreement gives `m₀ + m₁ = 2k`; dependence
gives `m₀ ≠ m₁`; contract agreement — via the bridge theorem of the
companion brick, attainable-range equality — forces both outputs to be
attained by `B` at each secret once they are attained by `A`, giving
`0 < mᵢ < card Seed`. Pure arithmetic (`omega`) then forces
`4 ≤ card Seed`: distinct counts in `(0, n)` with even sum first exist at
`n = 4`, as `(1, 3)`.

Lane-grade bank only; the census of record is not moved by this brick.
**NO CLAIM · dials 1/4.**
-/

namespace ThetLogos.PrivacyContractMinimalityPin

open ThetLogos.PrivacyContractCounterexamplePin

/-- A program's count of `true` outputs at a secret is zero iff `true`
is not among its attainable outputs there. -/
theorem countOnes_eq_zero_iff {Seed : Type*} [Fintype Seed]
    (f : Bool → Seed → Bool) (s : Bool) :
    countOnes f s = 0 ↔ true ∉ Set.range (f s) := by
  unfold countOnes
  rw [Finset.card_filter_eq_zero_iff]
  constructor
  · intro h hmem
    obtain ⟨r, hr⟩ := hmem
    exact h r (Finset.mem_univ r) hr
  · intro h x _ hx
    exact h ⟨x, hx⟩

/-- A program's count of `true` outputs at a secret exhausts the seed
iff `false` is not among its attainable outputs there. -/
theorem countOnes_eq_card_iff {Seed : Type*} [Fintype Seed]
    (f : Bool → Seed → Bool) (s : Bool) :
    countOnes f s = Fintype.card Seed ↔ false ∉ Set.range (f s) := by
  have h1 : countOnes f s = Fintype.card Seed ↔ ∀ r, f s r = true := by
    unfold countOnes
    rw [← Finset.card_univ, Finset.card_filter_eq_iff]
    constructor
    · intro h r
      exact h r (Finset.mem_univ r)
    · intro h x _
      exact h x
  rw [h1]
  constructor
  · intro h hmem
    obtain ⟨r, hr⟩ := hmem
    rw [h r] at hr
    exact Bool.noConfusion hr
  · intro h r
    by_contra hr
    have hfr : f s r = false := by
      simpa using hr
    exact h ⟨r, hfr⟩

/-- A per-secret count of `true` outputs never exceeds the number of
seeds. -/
theorem countOnes_le_card {Seed : Type*} [Fintype Seed]
    (f : Bool → Seed → Bool) (s : Bool) :
    countOnes f s ≤ Fintype.card Seed := by
  unfold countOnes
  rw [← Finset.card_univ]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- The pure counting core: two distinct counts, both strictly between
`0` and `n`, with even sum `2k`, force `4 ≤ n`. -/
theorem four_le_card_of_counts {n k m0 m1 : ℕ} (h0 : 0 < m0) (h0n : m0 < n)
    (h1 : 0 < m1) (h1n : m1 < n) (hne : m0 ≠ m1) (hsum : m0 + m1 = 2 * k) :
    4 ≤ n := by
  omega

/-- Minimality, strongest form: any counterexample pair — contract
agreement, averaged-distribution agreement, `A` independent, `B`
dependent — over any finite seed type forces `4 ≤ Fintype.card Seed`. -/
theorem four_le_card_of_counterexample {Seed : Type*} [Fintype Seed]
    (A B : Bool → Seed → Bool) (hC : ContractAgree A B) (hD : DistAgree A B)
    (hI : Independent A) (hB : ¬ Independent B) :
    4 ≤ Fintype.card Seed := by
  have hranges : ∀ s, Set.range (A s) = Set.range (B s) :=
    (contractAgree_iff_range A B).mp hC
  have hsum : countOnes A false + countOnes A true
      = countOnes B false + countOnes B true := hD
  have hkA : countOnes A true = countOnes A false :=
    (show countOnes A false = countOnes A true from hI).symm
  have hne : countOnes B false ≠ countOnes B true := hB
  -- Step 1: `A`'s count is positive; otherwise both of `B`'s counts vanish.
  have hk0 : 0 < countOnes A false := by
    by_contra hcon
    have hk0' : countOnes A false = 0 := Nat.eq_zero_of_not_pos hcon
    have hm0 : countOnes B false = 0 :=
      (countOnes_eq_zero_iff B false).mpr (by
        rw [← hranges false]
        exact (countOnes_eq_zero_iff A false).mp hk0')
    have hm1 : countOnes B true = 0 :=
      (countOnes_eq_zero_iff B true).mpr (by
        rw [← hranges true]
        exact (countOnes_eq_zero_iff A true).mp (by rw [hkA]; exact hk0'))
    exact hne (by rw [hm0, hm1])
  -- Step 2: `A`'s count does not exhaust the seed; otherwise both of
  -- `B`'s counts equal the cardinality.
  have hkn : countOnes A false < Fintype.card Seed := by
    by_contra hcon
    have hkeq : countOnes A false = Fintype.card Seed :=
      le_antisymm (countOnes_le_card A false) (not_lt.mp hcon)
    have hm0 : countOnes B false = Fintype.card Seed :=
      (countOnes_eq_card_iff B false).mpr (by
        rw [← hranges false]
        exact (countOnes_eq_card_iff A false).mp hkeq)
    have hm1 : countOnes B true = Fintype.card Seed :=
      (countOnes_eq_card_iff B true).mpr (by
        rw [← hranges true]
        exact (countOnes_eq_card_iff A true).mp (by rw [hkA]; exact hkeq))
    exact hne (by rw [hm0, hm1])
  -- Step 3: attainment transfers across the bridge — `A` attains both
  -- outputs at each secret, hence so does `B`.
  have htrueAfalse : true ∈ Set.range (A false) := by
    by_contra hc
    exact (Nat.pos_iff_ne_zero.mp hk0) ((countOnes_eq_zero_iff A false).mpr hc)
  have htrueAtrue : true ∈ Set.range (A true) := by
    by_contra hc
    have hz : countOnes A true = 0 := (countOnes_eq_zero_iff A true).mpr hc
    exact (Nat.pos_iff_ne_zero.mp hk0) (by rw [← hkA]; exact hz)
  have hfalseAfalse : false ∈ Set.range (A false) := by
    by_contra hc
    have hceq : countOnes A false = Fintype.card Seed :=
      (countOnes_eq_card_iff A false).mpr hc
    rw [hceq] at hkn
    exact Nat.lt_irrefl _ hkn
  have hfalseAtrue : false ∈ Set.range (A true) := by
    by_contra hc
    have hceq : countOnes A true = Fintype.card Seed :=
      (countOnes_eq_card_iff A true).mpr hc
    have hceqF : countOnes A false = Fintype.card Seed := by
      rw [← hkA]; exact hceq
    rw [hceqF] at hkn
    exact Nat.lt_irrefl _ hkn
  -- Step 4: `B`'s counts inherit the strict bounds; arithmetic closes.
  have hm0pos : 0 < countOnes B false :=
    Nat.pos_of_ne_zero (fun h0 =>
      (countOnes_eq_zero_iff B false).mp h0 (hranges false ▸ htrueAfalse))
  have hm0lt : countOnes B false < Fintype.card Seed :=
    lt_of_le_of_ne (countOnes_le_card B false)
      (fun h0 => (countOnes_eq_card_iff B false).mp h0 (hranges false ▸ hfalseAfalse))
  have hm1pos : 0 < countOnes B true :=
    Nat.pos_of_ne_zero (fun h0 =>
      (countOnes_eq_zero_iff B true).mp h0 (hranges true ▸ htrueAtrue))
  have hm1lt : countOnes B true < Fintype.card Seed :=
    lt_of_le_of_ne (countOnes_le_card B true)
      (fun h0 => (countOnes_eq_card_iff B true).mp h0 (hranges true ▸ hfalseAtrue))
  have hsumB : countOnes B false + countOnes B true = 2 * countOnes A false := by
    omega
  exact four_le_card_of_counts hm0pos hm0lt hm1pos hm1lt hne hsumB

/-- Corollary in the puzzle's terms: on any seed of cardinality `≤ 3`,
any program agreeing with an independent program `A` on all pointwise
contracts and on the averaged output distribution is itself independent
of the secret. -/
theorem independent_of_card_le_three {Seed : Type*} [Fintype Seed]
    (A B : Bool → Seed → Bool) (hcard : Fintype.card Seed ≤ 3)
    (hC : ContractAgree A B) (hD : DistAgree A B) (hI : Independent A) :
    Independent B := by
  by_contra hB
  have h4 := four_le_card_of_counterexample A B hC hD hI hB
  omega

end ThetLogos.PrivacyContractMinimalityPin
