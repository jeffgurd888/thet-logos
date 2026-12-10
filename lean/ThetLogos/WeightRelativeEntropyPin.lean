import Mathlib.Tactic
import ThetLogos.FiniteEntropy
import ThetLogos.ModularVariance

/-!
# WeightRelativeEntropyPin — Brick REL-1 of the ACME bridge program

**Program:** the ACME bridge program
(`acme-bridge-scope-2026-12-07.md`), second leg of the
MT-ACME-2 realizability scope
(`mt-acme2-realizability-scope-2026-12-09.md` §6).
The 2026-12-07 scope registered this object without
pricing it, on the B7 ground that a relative-entropy
definition with no modular theorem attached is a name
in search of its mechanism. That ground stands for the
*modular* reading; it does not block the object itself,
whose first theorems are weight-form facts the tree's
own machinery proves, and which the strong form's S2
step (channel entropy exchange) needs as a predecessor.
The brick earns its name from its theorems and its S2
predecessor role; the ceiling card carries the B7 fence
on its face.

**What the brick contains (5 declarations):**

1. `relEntropyW` — the weight-form relative entropy
   `D(w‖v) = ∑ i, w i · log (w i / v i)`, from landed
   pieces (`Real.log`, finite sums) only. Convention on
   the face: Lean's `Real.log 0 = 0` and `x / 0 = 0`
   make the sum total on all inputs; the *theorems*
   carry the support hypotheses, the definition
   carries none.
2. `relEntropyW_nonneg` — the Gibbs inequality at this
   seat: `D(w‖v) ≥ 0` for probability weights with the
   reference at full support, by the house Gibbs route
   (`Real.log_le_sub_one_of_pos`, the same lemma
   `FiniteEntropy.deficit_nonneg` is built from).
3. `relEntropyW_self` — `D(w‖w) = 0`.
4. `relEntropyW_gibbs` — the Gibbs-seat value, in
   closed form from landed pieces: the relative entropy
   between two Gibbs states of one energy function is
   `(β' − β) · ⟨E⟩_β + log Z(β') − log Z(β)`.
5. `WeightRelativeEntropyCeiling` — the ceiling card.

**A noted identity, not a declaration:** at the uniform
reference, `relEntropyW w (uniform) = log (card ι) −
entropyW w` — already in-tree in substance as
`IsProbWeight.sum_mul_log_card_mul`; REL-1 cites it,
never re-proves it (**K-ACME-DUP**).

**Binding to `entropyProduction`: NONE, and the scope
grades any claimed binding NOT STATABLE today.** σ is
defined from endpoint entropies and a free flow datum;
relative entropy is a two-weight quantity with no flow
in it. A production-as-relative-entropy theorem needs
a reference state and a channel (the strong form's
S2–S3) — exactly the missing machinery. What REL-1
honestly buys: the quantity exists in-tree with its
sign theorem and its Gibbs values, so that when S1/S2
are scoped, the entropy exchange of a channel step has
a landed object to be defined from. Predecessor value,
stated as such — not a bridge span, and not modular
content.

**Kills and fences governing this brick:**
- **K-ACME-DUP** — the uniform-reference identity is
  cited, never re-proved.
- **B7 fence (on the ceiling card)** — no tie to
  `modularOp`, the modular Hamiltonian, or any operator
  object is stated or implied; that tie is MT-ACME-1,
  FRONTIER.
- Standing: **K-ACME-OVERREAD**, **K-ACME-TRIVIAL**.

**Grade if landed:** lane-grade T1 (one definition,
three theorems over census-grade definitions, one
ceiling definition). **Dials move 0; the census of
record is untouched until a parent integration.**
-/

namespace ThetLogos

/-- **Weight-form relative entropy** (declaration 1 of
Brick REL-1): `D(w‖v) = ∑ i, w i · log (w i / v i)`.
Total on all inputs by Lean's conventions (`Real.log
0 = 0`, `x / 0 = 0`); the theorems below carry the
support hypotheses. A definition (T2): it asserts
nothing. -/
noncomputable def relEntropyW {ι : Type*} [Fintype ι] (w v : ι → ℝ) : ℝ :=
  ∑ i, w i * Real.log (w i / v i)

/-- **The Gibbs inequality, weight form** (declaration
2): for probability weights `w, v` with the reference
`v` at full support, `0 ≤ D(w‖v)`. Per-index route:
`w i − v i ≤ w i · log (w i / v i)` — at `w i = 0` the
right side is `0 ≥ −v i`; at `w i > 0` it is
`Real.log_le_sub_one_of_pos` at `v i / w i`, multiplied
through by `w i`, with `log (w i / v i) = −log (v i /
w i)`. Summing spends both normalizations. -/
theorem relEntropyW_nonneg {ι : Type*} [Fintype ι] {w v : ι → ℝ}
    (hw : IsProbWeight w) (hv : IsProbWeight v) (hvs : ∀ i, 0 < v i) :
    0 ≤ relEntropyW w v := by
  have hterm : ∀ i, w i - v i ≤ w i * Real.log (w i / v i) := by
    intro i
    rcases eq_or_lt_of_le (hw.1 i) with h0 | hpos
    · -- w i = 0: the summand vanishes, and −v i ≤ 0.
      rw [← h0]
      simp only [zero_mul, zero_sub]
      exact neg_nonpos.mpr (le_of_lt (hvs i))
    · -- w i > 0: log (v i / w i) ≤ v i / w i − 1, times w i.
      have hvi : (0:ℝ) < v i := hvs i
      have hlog := Real.log_le_sub_one_of_pos (show (0:ℝ) < v i / w i from
        div_pos hvi hpos)
      have hcancel : w i * (v i / w i) = v i := by
        rw [← mul_div_assoc]
        exact mul_div_cancel_left₀ _ (ne_of_gt hpos)
      have hmul : w i * Real.log (v i / w i) ≤ w i * (v i / w i - 1) :=
        mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
      rw [mul_sub, hcancel, mul_one] at hmul
      have hswap : Real.log (w i / v i) = - Real.log (v i / w i) := by
        rw [Real.log_div (ne_of_gt hpos) (ne_of_gt hvi),
          Real.log_div (ne_of_gt hvi) (ne_of_gt hpos)]
        ring
      rw [hswap, mul_neg]
      linarith
  have hsum : ∑ i, (w i - v i) ≤ ∑ i, w i * Real.log (w i / v i) :=
    Finset.sum_le_sum fun i _ => hterm i
  rw [Finset.sum_sub_distrib, hw.2, hv.2, sub_self] at hsum
  exact hsum

/-- **Self relative entropy vanishes** (declaration 3):
`D(w‖w) = 0` for a probability weight — at `w i = 0`
the summand is `0 · log 0 = 0`; at `w i > 0` the ratio
is `1` and `log 1 = 0`. -/
theorem relEntropyW_self {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : IsProbWeight w) : relEntropyW w w = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rcases eq_or_lt_of_le (hw.1 i) with h0 | hpos
  · rw [← h0]; simp
  · rw [div_self (ne_of_gt hpos), Real.log_one, mul_zero]

/-- **The Gibbs-seat value** (declaration 4): the
relative entropy between the Gibbs states of one
energy function at two inverse temperatures, in closed
form — `(β' − β) · ⟨E⟩_β + log Z(β') − log Z(β)`.
Pointwise, `log (p_β i / p_β' i) = (β' − β) · E i +
log Z(β') − log Z(β)` by `Real.log_div` and
`Real.log_exp`; the sum then splits against
`sum_gibbsProb` and the definition of `meanEnergy`. -/
theorem relEntropyW_gibbs {ι : Type*} [Fintype ι] [Nonempty ι]
    (E : ι → ℝ) (β β' : ℝ) :
    relEntropyW (ModularVariance.gibbsProb E β) (ModularVariance.gibbsProb E β') =
      (β' - β) * ModularVariance.meanEnergy E β + Real.log (ModularVariance.partSum E β') -
        Real.log (ModularVariance.partSum E β) := by
  have hZ : ∀ γ : ℝ, ModularVariance.partSum E γ ≠ 0 := fun γ => ne_of_gt (ModularVariance.partSum_pos E γ)
  have hpt : ∀ i, ModularVariance.gibbsProb E β i *
        Real.log (ModularVariance.gibbsProb E β i / ModularVariance.gibbsProb E β' i) =
      (β' - β) * (ModularVariance.gibbsProb E β i * E i) +
        (Real.log (ModularVariance.partSum E β') - Real.log (ModularVariance.partSum E β)) *
          ModularVariance.gibbsProb E β i := by
    intro i
    have hlog : Real.log (ModularVariance.gibbsProb E β i / ModularVariance.gibbsProb E β' i) =
        (β' - β) * E i + (Real.log (ModularVariance.partSum E β') - Real.log (ModularVariance.partSum E β)) := by
      simp only [ModularVariance.gibbsProb]
      rw [Real.log_div (div_ne_zero (Real.exp_ne_zero _) (hZ β))
          (div_ne_zero (Real.exp_ne_zero _) (hZ β')),
        Real.log_div (Real.exp_ne_zero _) (hZ β),
        Real.log_div (Real.exp_ne_zero _) (hZ β'),
        Real.log_exp, Real.log_exp]
      ring
    rw [hlog]; ring
  have hsum : (∑ i, ModularVariance.gibbsProb E β i *
        Real.log (ModularVariance.gibbsProb E β i / ModularVariance.gibbsProb E β' i)) =
      ∑ i, ((β' - β) * (ModularVariance.gibbsProb E β i * E i) +
        (Real.log (ModularVariance.partSum E β') - Real.log (ModularVariance.partSum E β)) *
          ModularVariance.gibbsProb E β i) :=
    Finset.sum_congr rfl fun i _ => hpt i
  rw [relEntropyW, hsum, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ModularVariance.sum_gibbsProb]
  unfold ModularVariance.meanEnergy ModularVariance.gibbsExpect
  ring

/-- **Ceiling card for Brick REL-1** (declaration 5,
definition, no theorem): weight form only — **no tie
to `modularOp`, the modular Hamiltonian, or any
operator object is stated or implied** (that tie is
MT-ACME-1, FRONTIER — the B7 fence); no density-form
relative entropy is defined; `relEntropyW` is not
`entropyProduction` and enters no σ statement, and any
claimed binding of the two today is NOT STATABLE (a
reference state and a channel are the missing
machinery). The brick's value is predecessor value for
the strong form's S2 step, stated as such. -/
def WeightRelativeEntropyCeiling : Prop := True

end ThetLogos
