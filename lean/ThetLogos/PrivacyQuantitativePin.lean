import Mathlib.Tactic
import ThetLogos.PrivacyContractCounterexamplePin
import ThetLogos.PrivacyContractMinimalityPin

/-!
# ThetLogos.PrivacyQuantitativePin — the privacy-contract puzzle: the sharp dependence bound (lane grade)

Companion brick to `PrivacyContractCounterexamplePin` (brick 1) and
`PrivacyContractMinimalityPin` (brick 2). Bricks 1–2 settled existence and
minimality: a dependent `B` can match an independent `A` on all pointwise
contracts and on the averaged output distribution, first at seed
cardinality `4`. This brick measures **how much** dependence the averaged
form permits: writing `n` for the seed cardinality and `m₀`, `m₁` for
`B`'s per-secret counts of `true` outputs, the gap `|m₀ − m₁|` is at most
`n − 2`. The counting reason is brick 2's: contract agreement forces both
of `B`'s counts strictly inside `(0, n)`, and two integers strictly inside
an interval of length `n` differ by at most `n − 2`.

**Sharpness, stated exactly.** The bound is achieved at `n = 4` by brick
1's counterexample (counts `3` and `1`, gap `2 = 4 − 2`) — proved below as
`gap_sharp_at_four`. At `n = 5` the maximum gap is `n − 3 = 2`, achieved
by the explicit pair of `gap_at_five` (counts `2` and `4`): the parity of
the count sum `m₀ + m₁ = 2k` (even, by averaged-distribution agreement
with an independent `A`) forbids the extremal split `(1, n − 1)` at odd
`n`. The general parity refinement — sharp value `n − 2` at even `n`,
`n − 3` at odd `n` — is stated here as a **remark only**: it is proved in
this brick at the instances `n = 4` and `n = 5`, not in general, and no
general sharpness is claimed.

Lane-grade bank only; the census of record is not moved by this brick.
**NO CLAIM · dials 1/4.**
-/

namespace ThetLogos.PrivacyQuantitativePin

open ThetLogos.PrivacyContractCounterexamplePin
open ThetLogos.PrivacyContractMinimalityPin

/-- The strict count bounds of a counterexample pair, extracted from the
counting argument of `PrivacyContractMinimalityPin`: both of `B`'s
per-secret counts lie strictly between `0` and the seed cardinality, and
they sum to twice `A`'s (single, by independence) per-secret count. -/
theorem counts_bounds_of_counterexample {Seed : Type*} [Fintype Seed]
    (A B : Bool → Seed → Bool) (hC : ContractAgree A B) (hD : DistAgree A B)
    (hI : Independent A) (hB : ¬ Independent B) :
    0 < countOnes B false ∧ countOnes B false < Fintype.card Seed ∧
    0 < countOnes B true ∧ countOnes B true < Fintype.card Seed ∧
    countOnes B false + countOnes B true = 2 * countOnes A false := by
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
  -- Step 4: `B`'s counts inherit the strict bounds; the sum is `hsum`
  -- read against `A`'s independence.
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
  exact ⟨hm0pos, hm0lt, hm1pos, hm1lt, hsumB⟩

/-- The sharp dependence bound: in any counterexample pair over a finite
seed of cardinality `n`, `B`'s per-secret counts of `true` outputs differ
by at most `n − 2` (stated as the two one-sided inequalities). -/
theorem dependence_gap_le_card_sub_two {Seed : Type*} [Fintype Seed]
    (A B : Bool → Seed → Bool) (hC : ContractAgree A B) (hD : DistAgree A B)
    (hI : Independent A) (hB : ¬ Independent B) :
    countOnes B false ≤ countOnes B true + (Fintype.card Seed - 2) ∧
    countOnes B true ≤ countOnes B false + (Fintype.card Seed - 2) := by
  obtain ⟨h0, h0n, h1, h1n, -⟩ := counts_bounds_of_counterexample A B hC hD hI hB
  constructor <;> omega

/-- Sharpness at `n = 4`: brick 1's counterexample pair has counts `3`
and `1`, so the gap `2` equals `4 − 2` — the bound of
`dependence_gap_le_card_sub_two` is achieved. -/
theorem gap_sharp_at_four :
    countOnes progB false
      = countOnes progB true + (Fintype.card (Bool × Bool) - 2) := by
  have h0 : countOnes progB false = 3 := by decide
  have h1 : countOnes progB true = 1 := by decide
  have hc : Fintype.card (Bool × Bool) = 4 := by decide
  omega

/-- The card-`5` sharpness example, independent side: ignores the secret,
outputs `true` on the three seeds of value `< 3` — count `3` at each
secret. -/
def progA5 : Bool → Fin 5 → Bool :=
  fun _ r => decide (r.val < 3)

/-- The card-`5` sharpness example, dependent side: count `2` at secret
`false` (seeds of value `< 2`), count `4` at secret `true` (seeds of
value `< 4`). The gap is `2 = 5 − 3`, the true maximum at odd
cardinality `5`. -/
def progB5 : Bool → Fin 5 → Bool :=
  fun s r => if s then decide (r.val < 4) else decide (r.val < 2)

theorem range_progA5 (s : Bool) : Set.range (progA5 s) = {false, true} := by
  apply Set.Subset.antisymm
  · rintro o ⟨r, rfl⟩
    cases h : progA5 s r <;> simp [h]
  · intro o ho
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ho
    rcases ho with rfl | rfl
    · exact ⟨4, by cases s <;> decide⟩
    · exact ⟨0, by cases s <;> decide⟩

theorem range_progB5 (s : Bool) : Set.range (progB5 s) = {false, true} := by
  apply Set.Subset.antisymm
  · rintro o ⟨r, rfl⟩
    cases h : progB5 s r <;> simp [h]
  · intro o ho
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ho
    rcases ho with rfl | rfl
    · exact ⟨4, by cases s <;> decide⟩
    · exact ⟨0, by cases s <;> decide⟩

/-- The card-`5` example is a genuine counterexample pair — contract
agreement, averaged-distribution agreement (`3 + 3 = 2 + 4`), `progA5`
independent, `progB5` dependent — whose gap `4 − 2 = 2` equals
`5 − 3`: at odd cardinality the extremal split of the `n − 2` bound is
unattainable, and `n − 3` is the sharp value. -/
theorem gap_at_five :
    ContractAgree progA5 progB5 ∧ DistAgree progA5 progB5 ∧
    Independent progA5 ∧ ¬ Independent progB5 ∧
    countOnes progB5 true
      = countOnes progB5 false + (Fintype.card (Fin 5) - 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [contractAgree_iff_range]
    intro s
    rw [range_progA5, range_progB5]
  · show countOnes progA5 false + countOnes progA5 true
      = countOnes progB5 false + countOnes progB5 true
    decide
  · show countOnes progA5 false = countOnes progA5 true
    decide
  · show ¬ (countOnes progB5 false = countOnes progB5 true)
    decide
  · have h0 : countOnes progB5 false = 2 := by decide
    have h1 : countOnes progB5 true = 4 := by decide
    have hc : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
    omega

end ThetLogos.PrivacyQuantitativePin
