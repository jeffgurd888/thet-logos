-- ============================================================================
-- LANE GRADE ONLY — built in an isolated worktree, not integrated, not in
-- the census. NO CLAIM. Dials 1/4, move 0.
-- Brick — ThermalResidualCarryOverPin: the cold lock plus the thermal
-- carry-over, as a theorem about F2's finite Gibbs model.
-- Governing order: Zero's direct order "build it", 2026-12-21 02:08 EST,
-- on his ratified statement of 2026-12-21 02:04 EST (recorded verbatim
-- in ~/memory/2026-12-21.md). Built on F2 (`FluxTubeThermalCloudPin`,
-- ledger 460, integrated on master).
-- ============================================================================

import Mathlib.Tactic
import ThetLogos.FluxTubeThermalCloudPin

/-!
# ThetLogos.ThermalResidualCarryOverPin — the cold lock plus the thermal carry-over

Zero's ratified statement (2026-12-21 02:04 EST, verbatim discipline):
"the Gibbs cloud's mean extension is n/(e^{βτ}+1), i.e. the cold lock
plus a thermal carry-over term, with the carry-over provably n/2 at
β=0. That is a theorem about the model, not a claim about the Sun."
Priced by Zero's direct order "build it" (2026-12-21 02:08 EST).
**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0.**

**Lane grade only.** This module was built in an isolated worktree
on top of F2 (`FluxTubeThermalCloudPin`, ledger 460, integrated).
It is not integrated and not in the census.

## Seat (F2's finite Gibbs model, retained on face)

F2's seat, unchanged: configurations `x : Fin n → Fin 2` over F1's
link carrier `Fin n`, energy `tubeEnergy τ x = τ • #{active links}`,
Gibbs expectation `gibbsExpect` from `ModularVariance` at slope
`β : ℝ`. `β` is an INPUT in every statement (K-MASSGIBBS-SPLIT
stands; no derived temperature). Every quantity named below is a
quantity of THIS finite model.

## What is claimed at build (conjuncts priced by the order)

1. **The carry-over term** (definition): `carryOver n τ β
   = n / (exp (βτ) + 1)` — F2's proved mean, named as a term.
2. **Frozen seat:** the all-inactive configuration has extension
   `0` — `activeCount (fun _ => 0) = 0`. This `0` is the COLD LOCK:
   the value the extension takes when nothing is thermally active.
3. **Decomposition:** the Gibbs mean extension is the cold lock
   plus the carry-over, `𝔼[#active] = 0 + carryOver n τ β` — F2's
   `tubeMeanActive_eq` read in lock-plus-residual form. No term
   beyond F2's proved mean formula enters.
4. **Hot card:** `carryOver n τ 0 = n / 2` — at `β = 0` the
   carry-over is provably half the tube.
5. **Fingerprint bounds and monotonicity:** as a function of
   `x := β * τ`, the carry-over is strictly antitone on all of `ℝ`
   (for `0 < n`): `x < y → n / (exp y + 1) < n / (exp x + 1)`; and
   on the heated side `0 ≤ β * τ` it is trapped in
   `0 < carryOver n τ β ≤ n / 2`.
6. **Cold recovery:** as `x → ∞`, `n / (exp x + 1) → 0` — heat
   fully removed, the carry-over vanishes and the measured value
   returns to the lock.

## Fences on the face

- **This brick is a theorem about the F2 finite Gibbs model only.**
  It is NOT a claim about any measured physical quantity. The Sun's
  +0.16% diameter residual (Harmonic Lattice Audit, row 1) is named
  here only to be fenced out: it is NOT claimed, not modelled, and
  not explained by anything in this file. No measured number
  appears in any definition or statement below.
- **The harmonic lattice is not an official statement.** Nothing
  here is stated toward one; no dial moves.
- The antitone / bounds / limit content of conjuncts 5–6 is the
  MODEL's fingerprint shape — the signature the audit may hunt for
  in measured data. Whether any measured residual carries that
  signature is an empirical question this brick does not touch.
- K-MASSGIBBS-SPLIT stands, inherited: `β` is an input everywhere;
  no temperature is derived.
- K-TSTLT-UNCERTAINTY and K-TSTLT-CONTINUUM stand, inherited from
  F2: Gibbs quantities only; finite `Fin n → Fin 2` configurations
  only; no continuum, no uncertainty principle, no `ħ`.
- **K-TST-STRING stays armed, inherited, not discharged** — exactly
  as Brick 0, Q0, Q1, H-D1, H-D2, F1, and F2 left it.

## Pre-registered kills

- **K-RESIDUAL-COSTUME** — fires if this brick is dressed as an
  empirical result: a measured value smuggled into a statement, or
  the model's carry-over presented as the explanation of any
  measured residual. DOES NOT FIRE: every statement below is about
  the finite model's own quantities (`activeCount`, `gibbsExpect`,
  `carryOver`); the only numerals are the lock's `0` and the hot
  card's `2` and `4`-family values forced by F2's formulas; the one
  measured number named on this face (the Sun's +0.16%) is named
  as NOT claimed.
- **K-RESIDUAL-LOCK** — fires if the decomposition (conjunct 3)
  requires any term beyond F2's proved mean formula — a correction,
  a fudge factor, an added hypothesis. DOES NOT FIRE: conjunct 3 is
  `tubeMeanActive_eq` itself, with `carryOver` definitionally equal
  to its right-hand side and the cold lock displayed as the literal
  `0` whose seat is conjunct 2.

## Shape notes (not hidden)

- Conjunct 5's strict antitonicity is stated for the bare function
  of `x = β * τ` over all of `ℝ`, as priced; the bounds half is
  stated at `0 ≤ β * τ`, the side where the lock-plus-carry-over
  reading lives.
- Conjuncts 2–4 and 6 hold at every `n : ℕ` including `n = 0`;
  conjunct 5 and the capstone carry `0 < n`, as priced (at `n = 0`
  the carry-over is identically `0` and no strict inequality or
  positive bound can hold).
-/

namespace ThetLogos

open ModularVariance

/-- **The thermal carry-over term** (conjunct 1, definition):
`carryOver n τ β = n / (exp (βτ) + 1)` — F2's proved Gibbs mean
extension (`tubeMeanActive_eq`), named as a term: the amount the
thermal cloud carries over the cold lock. A quantity of the finite
model only; no measured value is named or implied. -/
noncomputable def carryOver (n : ℕ) (τ β : ℝ) : ℝ :=
  (n : ℝ) / (Real.exp (β * τ) + 1)

/-- **Conjunct 2 — the frozen seat:** the all-inactive configuration
`fun _ => 0` has active count `0`. This `0` is the COLD LOCK: the
extension of the completely frozen tube, the value every heated
measurement is the lock plus a carry-over away from. -/
theorem activeCount_frozen {n : ℕ} :
    activeCount (n := n) (fun _ => (0 : Fin 2)) = 0 := by
  unfold activeCount
  apply Finset.sum_eq_zero
  intro i _
  show (if (0 : Fin 2) = 1 then (1 : ℝ) else 0) = 0
  exact if_neg (by decide)

/-- **Conjunct 3 — the decomposition:** the Gibbs mean extension is
the cold lock plus the thermal carry-over,
`𝔼[#active] = 0 + carryOver n τ β`. This is F2's
`tubeMeanActive_eq` read in lock-plus-residual form: the `0` is
conjunct 2's cold lock, and `carryOver` is definitionally F2's
proved mean — no term beyond the proved mean formula enters
(K-RESIDUAL-LOCK's displayed route). -/
theorem mean_eq_lock_add_carryOver {n : ℕ} (τ β : ℝ) :
    gibbsExpect (tubeEnergy (n := n) τ) β (activeCount (n := n))
      = 0 + carryOver n τ β := by
  unfold carryOver
  rw [tubeMeanActive_eq, zero_add]

/-- **Conjunct 4 — the hot card for the carry-over:** at `β = 0`,
`carryOver n τ 0 = n / 2` — the carry-over is provably half the
tube when the slope is flat (the maximal-carry-over seat, matching
F2's hot-card mean `tubeCloud_beta_zero`). -/
theorem carryOver_beta_zero {n : ℕ} (τ : ℝ) :
    carryOver n τ 0 = (n : ℝ) / 2 := by
  unfold carryOver
  rw [zero_mul, Real.exp_zero]
  norm_num

/-- **Conjunct 5a — the fingerprint's monotonicity:** as a function
of `x := β * τ`, the carry-over is strictly antitone on all of `ℝ`
(for `0 < n`): the hotter the product, the smaller the carry-over,
strictly. Stated for the bare function of `x`, as priced. Route:
`Real.exp` is strictly monotone, the denominator `exp x + 1` is
strictly monotone and positive, and division by it (at fixed
positive numerator `n`) is strictly antitone. -/
theorem carryOver_strictAnti {n : ℕ} (hn : 0 < n) :
    ∀ x y : ℝ, x < y
      → (n : ℝ) / (Real.exp y + 1) < (n : ℝ) / (Real.exp x + 1) := by
  intro x y hxy
  have hcast : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hexp : Real.exp x < Real.exp y := Real.exp_strictMono hxy
  have hpx : (0 : ℝ) < Real.exp x + 1 :=
    add_pos_of_nonneg_of_pos (le_of_lt (Real.exp_pos x)) zero_lt_one
  have hlt : Real.exp x + 1 < Real.exp y + 1 := by linarith
  calc (n : ℝ) / (Real.exp y + 1)
      = (n : ℝ) * (1 / (Real.exp y + 1)) := by rw [mul_one_div]
    _ < (n : ℝ) * (1 / (Real.exp x + 1)) :=
        mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt hpx hlt) hcast
    _ = (n : ℝ) / (Real.exp x + 1) := by rw [mul_one_div]

/-- **Conjunct 5b — the fingerprint's bounds:** on the heated side
`0 ≤ β * τ` (and `0 < n`), the carry-over is trapped in
`0 < carryOver n τ β ≤ n / 2`: positive, and never above the hot
card's half-tube value. Route: `β * τ ≥ 0` gives
`exp (βτ) ≥ exp 0 = 1`, so the denominator `exp (βτ) + 1 ≥ 2`,
and division at fixed positive numerator `n` is antitone in the
denominator. -/
theorem carryOver_bounds {n : ℕ} (hn : 0 < n) (τ β : ℝ)
    (h : 0 ≤ β * τ) :
    0 < carryOver n τ β ∧ carryOver n τ β ≤ (n : ℝ) / 2 := by
  have hcast : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hexp : (1 : ℝ) ≤ Real.exp (β * τ) := by
    have h1 : Real.exp (0 : ℝ) ≤ Real.exp (β * τ) :=
      Real.exp_le_exp.mpr h
    rwa [Real.exp_zero] at h1
  have hden : (0 : ℝ) < Real.exp (β * τ) + 1 :=
    add_pos_of_nonneg_of_pos (le_of_lt (Real.exp_pos _)) zero_lt_one
  have hden2 : (2 : ℝ) ≤ Real.exp (β * τ) + 1 := by linarith
  unfold carryOver
  constructor
  · exact div_pos hcast hden
  · calc (n : ℝ) / (Real.exp (β * τ) + 1)
        = (n : ℝ) * (1 / (Real.exp (β * τ) + 1)) := by rw [mul_one_div]
      _ ≤ (n : ℝ) * (1 / 2) :=
          mul_le_mul_of_nonneg_left
            (one_div_le_one_div_of_le (by norm_num) hden2) (le_of_lt hcast)
      _ = (n : ℝ) / 2 := by rw [mul_one_div]

/-- **Conjunct 6 — cold recovery (the lock end):** as `x → ∞`,
`n / (exp x + 1) → 0`. Heat fully removed, the carry-over vanishes
and the measured value returns to the cold lock. Route:
`Real.exp` tends to `atTop`, so `exp x + 1` does, its inverse
tends to `0` (`tendsto_inv_atTop_zero`), and the constant factor
`n` preserves the limit. -/
theorem carryOver_tendsto_zero {n : ℕ} :
    Filter.Tendsto (fun x : ℝ => (n : ℝ) / (Real.exp x + 1))
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ => Real.exp x + 1)
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop 1 Real.tendsto_exp_atTop
  have h2 : Filter.Tendsto (fun x : ℝ => (Real.exp x + 1)⁻¹)
      Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp h1
  have h3 := h2.const_mul (n : ℝ)
  simpa [div_eq_mul_inv] using h3

/-- **Verdict (ThermalResidualCarryOverPin, all six conjuncts):**
in F2's finite Gibbs model, the mean extension decomposes as the
cold lock plus the thermal carry-over: the frozen configuration
has extension `0` (the lock), the Gibbs mean is
`0 + carryOver n τ β`, the carry-over at `β = 0` is `n / 2`, it is
strictly antitone in `β * τ` and trapped in `(0, n / 2]` on the
heated side, and it vanishes as `β * τ → ∞` — measured returns to
lock. A theorem about the model, not a claim about the Sun
(fences on the face). -/
theorem thermalResidualCarryOver {n : ℕ} (hn : 0 < n) (τ β : ℝ)
    (hβτ : 0 ≤ β * τ) :
    activeCount (n := n) (fun _ => (0 : Fin 2)) = 0
      ∧ gibbsExpect (tubeEnergy (n := n) τ) β (activeCount (n := n))
          = 0 + carryOver n τ β
      ∧ carryOver n τ 0 = (n : ℝ) / 2
      ∧ (∀ x y : ℝ, x < y
          → (n : ℝ) / (Real.exp y + 1) < (n : ℝ) / (Real.exp x + 1))
      ∧ (0 < carryOver n τ β ∧ carryOver n τ β ≤ (n : ℝ) / 2)
      ∧ Filter.Tendsto (fun x : ℝ => (n : ℝ) / (Real.exp x + 1))
          Filter.atTop (nhds 0) :=
  ⟨activeCount_frozen, mean_eq_lock_add_carryOver τ β,
    carryOver_beta_zero τ, carryOver_strictAnti hn,
    carryOver_bounds hn τ β hβτ, carryOver_tendsto_zero⟩

end ThetLogos
