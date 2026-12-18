import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# WhaleLaneRealExpPin — Whale Lane bite W-002: `Real.exp`, our own
exponential seat founded in-tree, a proved correspondence bridge to
Mathlib's `Real.exp` (Door 2), and a tight cluster of characterizing
lemmas — some re-proved from the series directly (Door 1), some
transferred across the bridge (Door 2)

**NO CLAIM. Dials 1/4, moved 0. Separate lane file: not imported
into the root, not committed, not pushed, no census change.
Zero sorry. Lane-grade bank only; the strict census moves only at
a parent integration (WHALE-LANE.md house rules).**

## The bite

Zero's order, 2026-12-17 16:29 EST: "dedicate a lane to eating that
whale one bite at a time until it's consumed into ours." The audit
in `WHALE-LANE.md` named bite W-002: Mathlib's `Real.exp` is the
most-referenced external *definition* in the tree (4,083 mentions
across 240 files). Per ordering rule 2, a definition is consumed by
re-founding its seat and re-proving its characterizing lemmas.

## What this file does, exactly

* **Our seat.** `whaleExp x` is defined here, in our own terms, as
  the power-series limit `∑' n : ℕ, x ^ n / (Nat.factorial n : ℝ)`.
  It is not defined as `Real.exp`, and nothing in this file assumes
  any fact about `Real.exp` as an axiom.
* **Door 2 — proved correspondence (the bridge).**
  `whaleExp_eq_exp : whaleExp x = Real.exp x` (and its function form
  `whaleExp_eq_exp_fun : whaleExp = Real.exp`), proved in-tree from
  Mathlib's own series characterization of its seat. The bridge is
  the strict-census item for the definition.
* **Door 1 — re-proved from our series directly** (no use of the
  bridge, no use of any `Real.exp` lemma): summability is recorded
  as `whaleExp_summable`; `whaleExp_zero : whaleExp 0 = 1`;
  `one_le_whaleExp_of_nonneg`, `whaleExp_pos_of_nonneg`,
  `whaleExp_ne_zero_of_nonneg` (positivity on the nonnegative half,
  read straight off the series: every term is `≥ 0` and the `n = 0`
  term is `1`).
* **Door 2 — transferred across the bridge** (statement in our seat;
  proof crosses the bridge and cites the Mathlib original, which
  stays external ground, named below): `whaleExp_add`
  (from `Real.exp_add`), `whaleExp_pos` (full range, from
  `Real.exp_pos`), `whaleExp_ne_zero` (from `Real.exp_ne_zero`),
  `whaleExp_neg` (from `Real.exp_neg`).

Count: 1 definition + 11 theorems. Axiom check (2026-12-17, lane
run): every theorem depends on exactly
`[propext, Classical.choice, Quot.sound]` — no `sorryAx`.

## The fence, on its face — what this proof stands on

An honest bite names its ground. The exp-specific still-external
ground is named piece by piece below, each piece queued as a bite
of its own — W-006, W-007, W-008 and W-009, all since consumed
in-tree (ledgers 435–438). Generic Mathlib lemmas used along the
way (routine simp and algebra facts, e.g. `zero_pow`, `zero_div`,
`div_nonneg`) are NOT itemized individually below; they are
covered only collectively by the catch-all in the last bullet.
The accounting in this section is complete for the exp-specific
ground, not for every lemma the proofs touch:

* **Bridge ground (queued as W-008):** `Real.exp_eq_exp_ℝ`
  (Mathlib's `Real.exp` is its `NormedSpace.exp ℝ` seat) and
  `NormedSpace.exp_eq_tsum_div` (that seat is the `x ^ n / n!`
  series). The bridge consumes the *definition* through exactly
  these two characterizations; re-founding the `NormedSpace.exp`
  seat itself is W-008.
* **Convergence ground (queued as W-008):**
  `Real.summable_pow_div_factorial` — the series converges for every
  real `x`. Used by `whaleExp_summable` and by the Door-1
  nonnegative-positivity cluster.
* **Transfer ground:** `Real.exp_add` — queued as **W-006** (a
  Door-1 re-proof from the series is a Cauchy-product argument;
  not attempted in this run, not papered over). `Real.exp_pos`,
  `Real.exp_ne_zero`, `Real.exp_neg` — queued as **W-007**
  (full-range positivity from the series needs the negative half,
  which the bridge currently supplies).
* **Generic tsum API ground (queued as W-009):** `tsum_eq_single`
  and `Summable.le_tsum`, the two infinite-sum facts the Door-1
  proofs bottom out on, plus the `tsum` / `Summable` machinery and
  `Nat.factorial` themselves.

## What this file does NOT do — the partial, at full rank

This is a **partial bite**, recorded as such. W-002's full scope —
the whole `Real.exp` API surface the tree cites (derivative and
`HasStrictDerivAt` facts, the `Real.log` inverse relationship,
`exp` bounds and limit facts, `Real.exp_one_eq_e`-style special
values, and Mathlib's original construction of `Real.exp` itself
via `Complex.exp`) — is **not** consumed here and stays
cited-external. What is banked is the seat, the bridge, and the
core characterizing cluster above. Nothing toward any official
statement. NO CLAIM.
-/

namespace ThetLogos

/-- **W-002 seat (ours).** Our own exponential, founded in-tree as
the power-series limit `∑' n : ℕ, x ^ n / (Nat.factorial n : ℝ)`.
Defined from the series, not from `Real.exp`. -/
noncomputable def whaleExp (x : ℝ) : ℝ :=
  ∑' n : ℕ, x ^ n / (Nat.factorial n : ℝ)

/-- **W-002 (Door 1 ground, recorded).** The series defining
`whaleExp` converges for every real `x`. Stands on Mathlib's
`Real.summable_pow_div_factorial`, named in the header and queued
as bite W-008. -/
theorem whaleExp_summable (x : ℝ) :
    Summable fun n : ℕ => x ^ n / (Nat.factorial n : ℝ) :=
  Real.summable_pow_div_factorial x

/-- **W-002 (Door 1, re-proof in-tree).** `whaleExp 0 = 1`, read
straight off our series: the `n = 0` term is `1` and every other
term is `0`. Rests on `tsum_eq_single` (W-009) applied to our
own definition, together with routine simp and algebra lemmas
(`zero_pow`, `zero_div`) for the vanishing terms — not on
`tsum_eq_single` alone; the bridge is not used. -/
theorem whaleExp_zero : whaleExp 0 = 1 := by
  unfold whaleExp
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    rw [zero_pow hn, zero_div]

/-- **W-002 (Door 1, re-proof in-tree).** For `0 ≤ x`,
`1 ≤ whaleExp x`, read straight off our series: every term is
nonnegative and the `n = 0` term is `1`, so the sum is at least
that term. Uses `Summable.le_tsum` (W-009) and
`whaleExp_summable` (W-008 ground); the bridge is not used. -/
theorem one_le_whaleExp_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ whaleExp x := by
  have h := (whaleExp_summable x).le_tsum 0
    (fun j _ => div_nonneg (pow_nonneg hx j) (Nat.cast_nonneg _))
  simpa [whaleExp] using h

/-- **W-002 (Door 1, re-proof in-tree).** Positivity of `whaleExp`
on the nonnegative half, from `one_le_whaleExp_of_nonneg`. -/
theorem whaleExp_pos_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 < whaleExp x :=
  lt_of_lt_of_le one_pos (one_le_whaleExp_of_nonneg hx)

/-- **W-002 (Door 1, re-proof in-tree).** `whaleExp x ≠ 0` on the
nonnegative half, from `whaleExp_pos_of_nonneg`. -/
theorem whaleExp_ne_zero_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    whaleExp x ≠ 0 :=
  ne_of_gt (whaleExp_pos_of_nonneg hx)

/-- **W-002 (Door 2, proved correspondence — the bridge).** Our seat
*is* Mathlib's `Real.exp`, pointwise: `whaleExp x = Real.exp x`.
Proved from Mathlib's own series characterization of its seat:
`Real.exp_eq_exp_ℝ` and `NormedSpace.exp_eq_tsum_div`, both named
in the header as still-external ground, queued as bite W-008. -/
theorem whaleExp_eq_exp (x : ℝ) : whaleExp x = Real.exp x := by
  unfold whaleExp
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- **W-002 (Door 2, the bridge, function form).**
`whaleExp = Real.exp` as functions `ℝ → ℝ`. -/
theorem whaleExp_eq_exp_fun : whaleExp = Real.exp :=
  funext whaleExp_eq_exp

/-- **W-002 (Door 2, transferred across the bridge).**
`whaleExp (x + y) = whaleExp x * whaleExp y` for all real `x, y`.
The proof crosses `whaleExp_eq_exp` and cites Mathlib's
`Real.exp_add`, which stays external ground, queued as bite W-006
(Door-1 Cauchy-product re-proof not attempted in this run). -/
theorem whaleExp_add (x y : ℝ) :
    whaleExp (x + y) = whaleExp x * whaleExp y := by
  simp only [whaleExp_eq_exp]
  exact Real.exp_add x y

/-- **W-002 (Door 2, transferred across the bridge).**
`0 < whaleExp x` for every real `x`. Crosses the bridge and cites
Mathlib's `Real.exp_pos`, external ground queued as bite W-007.
(The nonnegative half is proved Door-1 in
`whaleExp_pos_of_nonneg` above.) -/
theorem whaleExp_pos (x : ℝ) : 0 < whaleExp x := by
  rw [whaleExp_eq_exp]
  exact Real.exp_pos x

/-- **W-002 (Door 2, transferred across the bridge).**
`whaleExp x ≠ 0` for every real `x`. Crosses the bridge and cites
Mathlib's `Real.exp_ne_zero`, external ground queued as W-007. -/
theorem whaleExp_ne_zero (x : ℝ) : whaleExp x ≠ 0 := by
  rw [whaleExp_eq_exp]
  exact Real.exp_ne_zero x

/-- **W-002 (Door 2, transferred across the bridge).**
`whaleExp (-x) = (whaleExp x)⁻¹`. Crosses the bridge and cites
Mathlib's `Real.exp_neg`, external ground queued as W-007. -/
theorem whaleExp_neg (x : ℝ) : whaleExp (-x) = (whaleExp x)⁻¹ := by
  simp only [whaleExp_eq_exp]
  exact Real.exp_neg x

end ThetLogos
