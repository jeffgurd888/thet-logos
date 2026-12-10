import Mathlib.Tactic
import ThetLogos.GibbsChannelPin
import ThetLogos.WeightRelativeEntropyPin

/-!
# ThetLogos.GibbsChannelDataProcessingPin — data processing, ACME strong-form step S3-1

Commissioned by Zero's order "build s3 and s4",
2026-12-10. This brick is **S3-1 only**: the
data-processing engine. S4 (the realizability class,
the binding to `GibbsProcess`) is not built here.

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4,
dials move 0.** MT-ACME-2's strong form stays OPEN /
FRONTIER.

## What this brick is

S1 (`GibbsChannelPin`, ledger 247) built the channel
object; REL-1 (`WeightRelativeEntropyPin`, ledger 244)
built the relative-entropy object; S2
(`GibbsChannelFlowPin`, ledger 251) defined the flow
of a channel step and consumed **no** data-processing
inequality. This brick proves that inequality, as a
theorem, never as a hypothesis or input field:

`relEntropyW (channelApply T w) (channelApply T v)
  ≤ relEntropyW w v`

for a stochastic channel `T` and probability weights
`w, v` with the reference `v` at **full support**
(`∀ i, 0 < v i`). The support side-condition is
carded plainly: it is a hypothesis of the theorem, in
the same genre as `relEntropyW_nonneg`'s full-support
hypothesis (REL-1); no claim is made here about the
boundary case where `v` has a zero coordinate.

The engine is the log-sum inequality at each output
`j`, proved from `Real.one_sub_inv_le_log_of_pos`
(`1 - t⁻¹ ≤ log t`): with `a i = T j i * w i`,
`b i = T j i * v i`, `A = ∑ i, a i`, `B = ∑ i, b i`,
each index contributes
`a i * log (A / B) + a i - (A / B) * b i
  ≤ a i * log (a i / b i)`,
and summing over `i` spends `∑ i, a i = A` and
`∑ i, b i = B` to leave `A * log (A / B)` on the
left. Summing over outputs `j`, swapping the sums,
and spending the column-sum clause `∑ j, T j i = 1`
gives the right side `relEntropyW w v` exactly — the
ratio `(T j i * w i) / (T j i * v i)` cancels
`T j i` wherever `T j i ≠ 0`, and both sides vanish
where `T j i = 0`.

## Fences

- **K-ACME2-CIRCULAR** — σ does not appear in this
  module; no clause is a sign condition on σ or on a
  component of σ. Data processing for `relEntropyW`
  under `channelApply` is a monotonicity theorem
  about a two-weight quantity, not a sign condition
  on entropy production.
- **K-ACME2-CHOSEN** — built only from base-set data
  (finite sums, `IsProbWeight`, `IsStochasticChannel`,
  `channelApply`, `relEntropyW`, `Real.log`); the
  inequality is proved, never chosen, assumed, or
  fitted, and enters no definition as a field.
- **K-ACME-DUP** — landed facts are cited, never
  re-proved: the channel object and its convention
  are S1's (`GibbsChannelPin`), the relative-entropy
  object and its support-hypothesis genre are REL-1's
  (`WeightRelativeEntropyPin`), and S2's flow
  (`GibbsChannelFlowPin`, ledger 251) is cited as
  text. The log-sum lemma below is new in-tree
  content, proved here from Mathlib's
  `Real.one_sub_inv_le_log_of_pos`.
- **K-ACME2-CONTACT** — nothing here is a proof of
  the second law or a discharge of the Second-Law
  Layer Ruling, and nothing here is modular /
  Tomita–Takesaki content; MT-ACME-1 stays FRONTIER;
  the ruling stands adopted and unproved.
- **K-OFFICE-NAME** — no object in this module
  carries an office name; the S-names belong to the
  ACME strong-form series exclusively.
- No binding to `GibbsProcess` (that is S4); no
  detailed-balance vocabulary.
-/

namespace ThetLogos

variable {ι : Type*} [Fintype ι]

/-- **The log-sum inequality at the finite seat**
(declaration 1, Tier T1 — proved): for nonnegative
`a, b : ι → ℝ` with `b i > 0` wherever `a i > 0`,
`(∑ i, a i) * log ((∑ i, a i) / (∑ i, b i))
  ≤ ∑ i, a i * log (a i / b i)`.
Route: at `A = ∑ i, a i = 0` both sides vanish. Else
`B = ∑ i, b i > 0` (some `a i > 0`, hence its
`b i > 0`), and per index
`a i * log (A / B) + a i - (A / B) * b i
  ≤ a i * log (a i / b i)`:
at `a i = 0` the right side is `0 ≥ -(A / B) * b i`;
at `a i > 0` it is `Real.one_sub_inv_le_log_of_pos`
at `t = (a i / A) / (b i / B)`, multiplied through by
`a i`, with `log t = log (a i / b i) - log (A / B)`
and `a i * t⁻¹ = (A / B) * b i`. Summing over `i`
spends both totals and leaves `A * log (A / B)`. -/
theorem logSum_le {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hab : ∀ i, 0 < a i → 0 < b i) :
    (∑ i, a i) * Real.log ((∑ i, a i) / (∑ i, b i)) ≤
      ∑ i, a i * Real.log (a i / b i) := by
  set A := ∑ i, a i with hA
  set B := ∑ i, b i with hB
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => ha i
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => hb i
  rcases eq_or_lt_of_le hA0 with hAz | hApos
  · -- A = 0: every a i = 0, both sides vanish.
    have hai : ∀ i, a i = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg
        (s := Finset.univ) (f := a) fun i _ => ha i).mp hAz.symm
      exact fun i => h i (Finset.mem_univ i)
    rw [← hAz, zero_mul]
    exact le_of_eq (Finset.sum_eq_zero fun i _ => by
      rw [hai i, zero_mul]).symm
  · -- A > 0, hence some a i > 0, hence B > 0.
    have hex : ∃ i, 0 < a i := by
      by_contra hcon
      have hcon : ∀ i, a i ≤ 0 :=
        fun i => le_of_not_gt fun h => hcon ⟨i, h⟩
      have : A ≤ 0 := by
        rw [hA]
        calc (∑ i, a i) ≤ ∑ _i : ι, (0 : ℝ) :=
              Finset.sum_le_sum fun i _ => hcon i
          _ = 0 := by simp
      linarith
    obtain ⟨i₀, hi₀⟩ := hex
    have hBpos : 0 < B := by
      rw [hB]
      exact Finset.sum_pos' (fun i _ => hb i)
        ⟨i₀, Finset.mem_univ i₀, hab i₀ hi₀⟩
    have hterm : ∀ i, a i * Real.log (A / B) + a i - (A / B) * b i ≤
        a i * Real.log (a i / b i) := by
      intro i
      rcases eq_or_lt_of_le (ha i) with h0 | hpos
      · rw [← h0]
        simp only [zero_mul, zero_add, zero_sub]
        have : 0 ≤ (A / B) * b i :=
          mul_nonneg (div_nonneg hA0 hB0) (hb i)
        linarith
      · have hbpos : 0 < b i := hab i hpos
        set t := (a i / A) / (b i / B) with ht
        have htpos : 0 < t :=
          div_pos (div_pos hpos hApos) (div_pos hbpos hBpos)
        have hlog := Real.one_sub_inv_le_log_of_pos htpos
        have hmul : a i * (1 - t⁻¹) ≤ a i * Real.log t :=
          mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
        have ht_eq : t = (a i / b i) / (A / B) := by
          rw [ht]; field_simp
        have hlogt : Real.log t =
            Real.log (a i / b i) - Real.log (A / B) := by
          rw [ht_eq,
            Real.log_div (div_ne_zero (ne_of_gt hpos) (ne_of_gt hbpos))
              (div_ne_zero (ne_of_gt hApos) (ne_of_gt hBpos))]
        have hinv : a i * t⁻¹ = (A / B) * b i := by
          rw [ht]; field_simp
        rw [hlogt, mul_sub] at hmul
        rw [mul_sub, mul_one, hinv] at hmul
        linarith
    have hsum : (∑ i, (a i * Real.log (A / B) + a i - (A / B) * b i)) ≤
        ∑ i, a i * Real.log (a i / b i) :=
      Finset.sum_le_sum fun i _ => hterm i
    have hleft : (∑ i, (a i * Real.log (A / B) + a i - (A / B) * b i))
        = A * Real.log (A / B) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum]
      show A * Real.log (A / B) + A - (A / B) * B = A * Real.log (A / B)
      rw [div_mul_cancel₀ A (ne_of_gt hBpos)]
      ring
    rw [hleft] at hsum
    exact hsum

/-- **Data processing for relative entropy under a
channel** (declaration 2, Tier T1 — proved): for a
stochastic channel `T` and probability weights
`w, v` with the reference `v` at full support,
`relEntropyW (channelApply T w) (channelApply T v)
  ≤ relEntropyW w v`.
The support side-condition `∀ i, 0 < v i` is carded
plainly on the face, in REL-1's genre; the boundary
case is not claimed. Route: the log-sum inequality
(`logSum_le`) at each output `j` with
`a i = T j i * w i`, `b i = T j i * v i` — where
`a i > 0` forces `T j i > 0`, hence
`b i = T j i * v i > 0` by full support — then sum
over `j`, cancel `T j i` in each ratio, swap the
sums, and spend the column-sum clause
`∑ j, T j i = 1` (S1's pinned convention). The
inequality is proved here; it is nowhere a
hypothesis, a field, or a chosen clause
(K-ACME2-CHOSEN), and σ does not appear
(K-ACME2-CIRCULAR). -/
theorem relEntropyW_channelApply_le {T : ι → ι → ℝ} {w v : ι → ℝ}
    (hT : IsStochasticChannel T) (hw : IsProbWeight w)
    (_hv : IsProbWeight v) (hvs : ∀ i, 0 < v i) :
    relEntropyW (channelApply T w) (channelApply T v) ≤
      relEntropyW w v := by
  have hper : ∀ j, (channelApply T w j) *
        Real.log (channelApply T w j / channelApply T v j) ≤
      ∑ i, T j i * (w i * Real.log (w i / v i)) := by
    intro j
    have hls := logSum_le (a := fun i => T j i * w i)
      (b := fun i => T j i * v i)
      (fun i => mul_nonneg (hT.1 j i) (hw.1 i))
      (fun i => mul_nonneg (hT.1 j i) (le_of_lt (hvs i)))
      (by
        intro i hai
        have hTpos : 0 < T j i := by
          rcases eq_or_lt_of_le (hT.1 j i) with h0 | hpos
          · rw [← h0, zero_mul] at hai
            exact absurd hai (lt_irrefl 0)
          · exact hpos
        exact mul_pos hTpos (hvs i))
    refine hls.trans_eq ?_
    apply Finset.sum_congr rfl
    intro i _
    by_cases hTz : T j i = 0
    · rw [hTz]; simp
    · rw [mul_div_mul_left _ _ hTz]; ring
  calc relEntropyW (channelApply T w) (channelApply T v)
      = ∑ j, (channelApply T w j) *
          Real.log (channelApply T w j / channelApply T v j) := rfl
    _ ≤ ∑ j, ∑ i, T j i * (w i * Real.log (w i / v i)) :=
        Finset.sum_le_sum fun j _ => hper j
    _ = ∑ i, ∑ j, T j i * (w i * Real.log (w i / v i)) :=
        Finset.sum_comm
    _ = ∑ i, w i * Real.log (w i / v i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_mul, hT.2 i, one_mul]
    _ = relEntropyW w v := rfl

/-- **Ceiling card for the S3-1 data-processing pin**
(declaration 3, definition, no theorem): T5 ·
NO CLAIM · DIAL-INELIGIBLE · dials 1/4, dials move 0.
This pin proves exactly two theorems: the log-sum
inequality at the finite seat, and data processing
for `relEntropyW` under `channelApply` at a
full-support reference — the support side-condition
carded plainly, the boundary case not claimed. The
inequality is proved, never a hypothesis or field
(K-ACME2-CHOSEN); σ does not appear and no clause is
a sign condition on σ (K-ACME2-CIRCULAR); S1 and
REL-1 are cited, never re-proved (K-ACME-DUP);
nothing here is a proof of the second law, a
discharge of the Second-Law Layer Ruling, or modular
content (K-ACME2-CONTACT; MT-ACME-1 FRONTIER); no
office names (K-OFFICE-NAME). No binding to
`GibbsProcess` (S4 is not built); MT-ACME-2's strong
form stays OPEN / FRONTIER. -/
def GibbsChannelDataProcessingCeiling : Prop := True

end ThetLogos
