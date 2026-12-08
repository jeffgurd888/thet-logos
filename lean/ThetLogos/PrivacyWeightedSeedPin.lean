import Mathlib.Tactic
import ThetLogos.PrivacyContractCounterexamplePin

/-!
# ThetLogos.PrivacyWeightedSeedPin — the privacy-contract puzzle: the uniformity boundary (lane grade)

Companion brick to `PrivacyContractCounterexamplePin` (brick 1),
`PrivacyContractMinimalityPin` (brick 2), and
`PrivacyContractBoundaryPin` (brick 3). Brick 2's minimality — no
counterexample on a seed of cardinality `≤ 3` — is a theorem about the
**uniform** seed: counts there are plain cardinalities of attainable
sets. This brick maps exactly where that minimality lives by passing to
a **weighted** finite seed: each seed `r` carries a positive natural
weight `w r`, and counts become weight sums. Contract agreement is
unchanged (attainable ranges do not see weights).

Two results, which together pin the boundary:

* **Existence at cardinality `3` (weighted).** On `Fin 3` with weights
  `(2, 1, 1)` (probabilities `1/2, 1/4, 1/4`), the pair
  `A = fun _ r => r = 0` (weighted count `2` at both secrets) and
  `B = fun s r => if s then r = 1 else (r = 0 ∨ r = 1)` (weighted counts
  `3` at secret `false`, `1` at secret `true`) satisfies contract
  agreement, weighted averaged-distribution agreement (`2 + 2 = 3 + 1`),
  and weighted independence of `A`, while `B` is weighted-dependent.
  So brick 2's floor of `4` drops to `3` the moment the seed is allowed
  to be non-uniform: the minimality was a uniformity phenomenon.

* **Floor at cardinality `≤ 2` (weighted).** For **any** positive
  weights on any seed type of cardinality `≤ 2`, no counterexample
  exists: contract agreement plus weighted averaged-distribution
  agreement plus weighted independence of `A` force weighted
  independence of `B`. At cardinality `2` the attainability bounds pin
  every per-secret weighted count to one of the two weights
  `{w a, w b}`, and `m₀ + m₁ = 2k` with `m₀ ≠ m₁` would force
  `w a = w b`, making the counts equal after all.

The uniform case of brick 2 is literally the special case `w ≡ 1`:
`wcountOnes_one` below shows the weighted count with constant weight `1`
is brick 1's `countOnes` on the nose.

**Ceiling card:** the weights here are natural-number weights — rational
probabilities in disguise (weight `w r` out of total weight `∑ w`).
Real-valued weights are **not** claimed. The secret and output types
remain `Bool`; nothing here generalizes them.

Lane-grade bank only; the census of record is not moved by this brick.
**NO CLAIM · dials 1/4.**
-/

namespace ThetLogos.PrivacyWeightedSeedPin

open ThetLogos.PrivacyContractCounterexamplePin

/-- The total weight of the seed space. -/
def totalWeight {Seed : Type*} [Fintype Seed] (w : Seed → ℕ) : ℕ :=
  ∑ r, w r

/-- The weighted count of `true` outputs at a secret: the sum of the
weights of the seeds on which `f` outputs `true`. -/
def wcountOnes {Seed : Type*} [Fintype Seed] (w : Seed → ℕ)
    (f : Bool → Seed → Bool) (s : Bool) : ℕ :=
  ∑ r ∈ Finset.univ.filter (fun r => f s r = true), w r

/-- Weighted averaged-distribution agreement: the total weighted counts
of `true` outputs over both secrets agree. -/
def wDistAgree {Seed : Type*} [Fintype Seed] (w : Seed → ℕ)
    (A B : Bool → Seed → Bool) : Prop :=
  wcountOnes w A false + wcountOnes w A true
    = wcountOnes w B false + wcountOnes w B true

/-- Weighted independence: the per-secret weighted counts of `true`
outputs are equal. -/
def wIndependent {Seed : Type*} [Fintype Seed] (w : Seed → ℕ)
    (f : Bool → Seed → Bool) : Prop :=
  wcountOnes w f false = wcountOnes w f true

/-- The uniform case is literal: with constant weight `1`, the weighted
count is brick 1's `countOnes`. -/
theorem wcountOnes_one {Seed : Type*} [Fintype Seed]
    (f : Bool → Seed → Bool) (s : Bool) :
    wcountOnes (fun _ => 1) f s = countOnes f s := by
  simp [wcountOnes, countOnes]

/-- The weighted count in sum-over-everything form: each seed
contributes its weight if `f` outputs `true` there, else `0`. -/
theorem wcountOnes_eq_sum_if {Seed : Type*} [Fintype Seed] (w : Seed → ℕ)
    (f : Bool → Seed → Bool) (s : Bool) :
    wcountOnes w f s = ∑ r, (if f s r = true then w r else 0) := by
  unfold wcountOnes
  rw [Finset.sum_filter]

/-- A weighted count never exceeds the total weight. -/
theorem wcountOnes_le_total {Seed : Type*} [Fintype Seed] (w : Seed → ℕ)
    (f : Bool → Seed → Bool) (s : Bool) :
    wcountOnes w f s ≤ totalWeight w := by
  unfold wcountOnes totalWeight
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun i _ _ => Nat.zero_le (w i))

/-- With positive weights, a program's weighted count at a secret is
zero iff `true` is not among its attainable outputs there. -/
theorem wcountOnes_eq_zero_iff {Seed : Type*} [Fintype Seed]
    (w : Seed → ℕ) (hw : ∀ r, 0 < w r) (f : Bool → Seed → Bool) (s : Bool) :
    wcountOnes w f s = 0 ↔ true ∉ Set.range (f s) := by
  constructor
  · intro h hmem
    obtain ⟨r, hr⟩ := hmem
    have hr_mem : r ∈ Finset.univ.filter (fun r => f s r = true) := by
      simp [hr]
    have hle : w r ≤ wcountOnes w f s :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (w i)) hr_mem
    have hwr : 0 < w r := hw r
    omega
  · intro h
    have hempty : Finset.univ.filter (fun r => f s r = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _ hfr
      exact h ⟨r, hfr⟩
    unfold wcountOnes
    rw [hempty]
    exact Finset.sum_empty

/-- With positive weights, a program's weighted count at a secret
exhausts the total weight iff `false` is not among its attainable
outputs there. -/
theorem wcountOnes_eq_total_iff {Seed : Type*} [Fintype Seed]
    (w : Seed → ℕ) (hw : ∀ r, 0 < w r) (f : Bool → Seed → Bool) (s : Bool) :
    wcountOnes w f s = totalWeight w ↔ false ∉ Set.range (f s) := by
  have hsum : wcountOnes w f s
      + ∑ r ∈ Finset.univ.filter (fun r => ¬ (f s r = true)), w r
      = totalWeight w := by
    unfold wcountOnes totalWeight
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  constructor
  · intro h hmem
    obtain ⟨r, hr⟩ := hmem
    have hr_mem : r ∈ Finset.univ.filter (fun r => ¬ (f s r = true)) := by
      simp [hr]
    have hle : w r ≤ ∑ r ∈ Finset.univ.filter (fun r => ¬ (f s r = true)), w r :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (w i)) hr_mem
    have hwr : 0 < w r := hw r
    omega
  · intro h
    have hempty : Finset.univ.filter (fun r => ¬ (f s r = true)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _ hcon
      have hfr : f s r = false := by
        cases hcase : f s r
        · rfl
        · exact absurd hcase hcon
      exact h ⟨r, hfr⟩
    rw [hempty, Finset.sum_empty] at hsum
    omega

/-! ## (a) Existence at cardinality 3 -/

/-- The weights `(2, 1, 1)` on `Fin 3` — probabilities
`(1/2, 1/4, 1/4)`. -/
def wseedW : Fin 3 → ℕ := fun r => if r = 0 then 2 else 1

theorem wseedW_pos : ∀ r, 0 < wseedW r := by
  intro r
  fin_cases r <;> decide

/-- The weighted-independent program: outputs `true` exactly on the
heavy seed `0`, ignoring the secret. Weighted count `2` at each
secret. -/
def progAw : Bool → Fin 3 → Bool := fun _ r => decide (r = 0)

/-- The weighted-dependent program: at secret `false` it fires on the
seeds `{0, 1}` (weighted count `2 + 1 = 3`); at secret `true` only on
seed `1` (weighted count `1`). -/
def progBw : Bool → Fin 3 → Bool :=
  fun s r => if s then decide (r = 1) else decide (r = 0 ∨ r = 1)

/-- The weighted counterexample pair agrees on every pointwise
contract: at each secret both programs attain both outputs. -/
theorem weighted_counterexample_contract : ContractAgree progAw progBw := by
  rw [contractAgree_iff_range]
  intro s
  apply Set.Subset.antisymm
  · intro o ho
    obtain ⟨r, hr⟩ := ho
    cases s <;> cases o
    · exact ⟨2, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · intro o ho
    obtain ⟨r, hr⟩ := ho
    cases s <;> cases o
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩

/-- The distribution half of the weighted counterexample: weighted
averaged distributions agree (`2 + 2 = 3 + 1`), `progAw` is
weighted-independent, and `progBw` is not (`3 ≠ 1`). -/
theorem weighted_counterexample_facts :
    wDistAgree wseedW progAw progBw ∧ wIndependent wseedW progAw
      ∧ ¬ wIndependent wseedW progBw := by
  refine ⟨?_, ?_, ?_⟩
  · show wcountOnes wseedW progAw false + wcountOnes wseedW progAw true
      = wcountOnes wseedW progBw false + wcountOnes wseedW progBw true
    decide
  · show wcountOnes wseedW progAw false = wcountOnes wseedW progAw true
    decide
  · show ¬ (wcountOnes wseedW progBw false = wcountOnes wseedW progBw true)
    decide

/-! ## (b) The floor at cardinality ≤ 2 -/

/-- The weighted floor: on any seed type of cardinality `≤ 2`, with
**any** positive weights, contract agreement plus weighted
averaged-distribution agreement plus weighted independence of `A`
force weighted independence of `B`. So the weighted counterexample of
part (a) at cardinality `3` is minimal in cardinality: the uniformity
boundary of brick 2's minimality is exactly `4` (uniform) versus `3`
(weighted), with `≤ 2` impossible under any weighting. -/
theorem wIndependent_of_card_le_two {Seed : Type*} [Fintype Seed]
    (w : Seed → ℕ) (hw : ∀ r, 0 < w r) (A B : Bool → Seed → Bool)
    (hcard : Fintype.card Seed ≤ 2) (hC : ContractAgree A B)
    (hD : wDistAgree w A B) (hI : wIndependent w A) :
    wIndependent w B := by
  classical
  by_contra hB
  have hranges : ∀ s, Set.range (A s) = Set.range (B s) :=
    (contractAgree_iff_range A B).mp hC
  have hne : wcountOnes w B false ≠ wcountOnes w B true := hB
  have hsum : wcountOnes w A false + wcountOnes w A true
      = wcountOnes w B false + wcountOnes w B true := hD
  have hkA : wcountOnes w A true = wcountOnes w A false :=
    (show wcountOnes w A false = wcountOnes w A true from hI).symm
  -- Step 1: `A`'s weighted count is positive; otherwise both of `B`'s
  -- weighted counts vanish.
  have hk0 : 0 < wcountOnes w A false := by
    by_contra hcon
    have hk0' : wcountOnes w A false = 0 := Nat.eq_zero_of_not_pos hcon
    have hm0 : wcountOnes w B false = 0 :=
      (wcountOnes_eq_zero_iff w hw B false).mpr (by
        rw [← hranges false]
        exact (wcountOnes_eq_zero_iff w hw A false).mp hk0')
    have hm1 : wcountOnes w B true = 0 :=
      (wcountOnes_eq_zero_iff w hw B true).mpr (by
        rw [← hranges true]
        exact (wcountOnes_eq_zero_iff w hw A true).mp (by rw [hkA]; exact hk0'))
    exact hne (by rw [hm0, hm1])
  -- Step 2: `A`'s weighted count does not exhaust the total weight;
  -- otherwise both of `B`'s weighted counts equal the total.
  have hkn : wcountOnes w A false < totalWeight w := by
    by_contra hcon
    have hkeq : wcountOnes w A false = totalWeight w :=
      le_antisymm (wcountOnes_le_total w A false) (not_lt.mp hcon)
    have hm0 : wcountOnes w B false = totalWeight w :=
      (wcountOnes_eq_total_iff w hw B false).mpr (by
        rw [← hranges false]
        exact (wcountOnes_eq_total_iff w hw A false).mp hkeq)
    have hm1 : wcountOnes w B true = totalWeight w :=
      (wcountOnes_eq_total_iff w hw B true).mpr (by
        rw [← hranges true]
        exact (wcountOnes_eq_total_iff w hw A true).mp (by rw [hkA]; exact hkeq))
    exact hne (by rw [hm0, hm1])
  -- Step 3: attainment transfers across the bridge — `A` attains both
  -- outputs at each secret, hence so does `B`; so `B`'s weighted counts
  -- inherit the strict bounds.
  have htrueAfalse : true ∈ Set.range (A false) := by
    by_contra hc
    have hz : wcountOnes w A false = 0 :=
      (wcountOnes_eq_zero_iff w hw A false).mpr hc
    omega
  have htrueAtrue : true ∈ Set.range (A true) := by
    by_contra hc
    have hz : wcountOnes w A true = 0 :=
      (wcountOnes_eq_zero_iff w hw A true).mpr hc
    omega
  have hfalseAfalse : false ∈ Set.range (A false) := by
    by_contra hc
    have heq : wcountOnes w A false = totalWeight w :=
      (wcountOnes_eq_total_iff w hw A false).mpr hc
    omega
  have hfalseAtrue : false ∈ Set.range (A true) := by
    by_contra hc
    have heq : wcountOnes w A true = totalWeight w :=
      (wcountOnes_eq_total_iff w hw A true).mpr hc
    omega
  have hm0pos : 0 < wcountOnes w B false :=
    Nat.pos_of_ne_zero (fun h0 =>
      (wcountOnes_eq_zero_iff w hw B false).mp h0 (hranges false ▸ htrueAfalse))
  have hm0lt : wcountOnes w B false < totalWeight w :=
    lt_of_le_of_ne (wcountOnes_le_total w B false)
      (fun h0 => (wcountOnes_eq_total_iff w hw B false).mp h0
        (hranges false ▸ hfalseAfalse))
  have hm1pos : 0 < wcountOnes w B true :=
    Nat.pos_of_ne_zero (fun h0 =>
      (wcountOnes_eq_zero_iff w hw B true).mp h0 (hranges true ▸ htrueAtrue))
  have hm1lt : wcountOnes w B true < totalWeight w :=
    lt_of_le_of_ne (wcountOnes_le_total w B true)
      (fun h0 => (wcountOnes_eq_total_iff w hw B true).mp h0
        (hranges true ▸ hfalseAtrue))
  -- Step 4: case split on the cardinality.
  have hcardcases : Fintype.card Seed = 0 ∨ Fintype.card Seed = 1
      ∨ Fintype.card Seed = 2 := by omega
  rcases hcardcases with h0 | h1 | h2
  · -- Cardinality `0`: every weighted count vanishes, against Step 1.
    have hempty : (Finset.univ : Finset Seed) = ∅ := by
      have hcu : (Finset.univ : Finset Seed).card = 0 := by
        rw [Finset.card_univ]; exact h0
      exact Finset.card_eq_zero.mp hcu
    have hz : wcountOnes w A false = 0 := by
      unfold wcountOnes
      rw [hempty]
      simp
    omega
  · -- Cardinality `1`: `A`'s count is `0` or the single weight,
    -- against the strict bounds of Steps 1–2.
    have hcu1 : (Finset.univ : Finset Seed).card = 1 := by
      rw [Finset.card_univ]; exact h1
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcu1
    have htotal : totalWeight w = w a := by
      show (∑ r, w r) = w a
      rw [ha, Finset.sum_singleton]
    have hkval : wcountOnes w A false = 0 ∨ wcountOnes w A false = w a := by
      rw [wcountOnes_eq_sum_if, ha]
      rw [Finset.sum_singleton]
      by_cases hfa : A false a = true
      · rw [ite_eq_left hfa]; exact Or.inr rfl
      · rw [ite_eq_right hfa]; exact Or.inl rfl
    omega
  · -- Cardinality `2`: every weighted count is one of
    -- `0, w a, w b, w a + w b`; the strict bounds leave `w a` or `w b`,
    -- and `m₀ + m₁ = 2k` with `m₀ ≠ m₁` then forces `w a = w b` —
    -- contradiction.
    have hcu2 : (Finset.univ : Finset Seed).card = 2 := by
      rw [Finset.card_univ]; exact h2
    obtain ⟨a, b, hab, hu⟩ := Finset.card_eq_two.mp hcu2
    have htotal : totalWeight w = w a + w b := by
      show (∑ r, w r) = w a + w b
      rw [hu, Finset.sum_pair hab]
    have hval : ∀ (f : Bool → Seed → Bool) (s : Bool),
        wcountOnes w f s = 0 ∨ wcountOnes w f s = w a
          ∨ wcountOnes w f s = w b ∨ wcountOnes w f s = w a + w b := by
      intro f s
      rw [wcountOnes_eq_sum_if, hu, Finset.sum_pair hab]
      by_cases hfa : f s a = true <;> by_cases hfb : f s b = true
      · rw [ite_eq_left hfa, ite_eq_left hfb]; exact Or.inr (Or.inr (Or.inr rfl))
      · rw [ite_eq_left hfa, ite_eq_right hfb]; exact Or.inr (Or.inl (by simp))
      · rw [ite_eq_right hfa, ite_eq_left hfb]; exact Or.inr (Or.inr (Or.inl (by simp)))
      · rw [ite_eq_right hfa, ite_eq_right hfb]; exact Or.inl (by simp)
    have hk2 : wcountOnes w A false = w a ∨ wcountOnes w A false = w b := by
      rcases hval A false with h | h | h | h <;> omega
    have hm0 : wcountOnes w B false = w a ∨ wcountOnes w B false = w b := by
      rcases hval B false with h | h | h | h <;> omega
    have hm1 : wcountOnes w B true = w a ∨ wcountOnes w B true = w b := by
      rcases hval B true with h | h | h | h <;> omega
    have hsumB : wcountOnes w B false + wcountOnes w B true
        = 2 * wcountOnes w A false := by omega
    rcases hk2 with hk | hk <;> rcases hm0 with h0' | h0' <;>
      rcases hm1 with h1' | h1' <;> omega

end ThetLogos.PrivacyWeightedSeedPin
