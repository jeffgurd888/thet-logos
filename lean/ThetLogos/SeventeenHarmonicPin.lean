import Mathlib.Tactic

/-!
# ThetLogos.SeventeenHarmonicPin — the 17th resonance harmonic in ACMD,
# level 2: certified mathematical consequences (the finite core)

**Commission: fired by Zero 2026-12-31 20:16 EST ("prove it and post it
with a doi before midnight"), on the K-17 ruling of the same evening
(2026-12-31 20:12 EST). NO CLAIM. Dial-ineligible.**

## What this brick is — and is not

K-17 distinguishes three levels: (1) structural input — a modulus is
*chosen*; (2) mathematical consequences — what follows necessarily
from the chosen structure; (3) physical derivation — the ACMD
primitives *select* the modulus. This module certifies **level 2
only**, for the modulus 17 chosen by Zero on 2026-12-31: the additive
walk, the multiplicative group, and their coupling, as machine-checked
theorems. It does **not** derive 17 from the primitives; K-17
(level 3) remains open, and nothing in this module may be cited as
progress on it beyond a certified target. The spectral face of the
same computation (roots of unity, Gauss's tower) is certified in the
companion module `SeventeenHarmonicSpectralPin`.

The governing principle (Zero, 2026-12-31): *a number is an input
until the theory proves it is an output.* Here 17 is an input.
Everything below is output — of the input, through the structure.

## Contents

- `add_walk_card`: stepping by any nonzero `a` reaches all 17 seats.
- `three_orderOf`: `3` generates `(ZMod 17)ˣ`; its order is `16 = 2^4`.
- `tick_iterate`, `tick_return`, `tick_no_return`: the coupled machine
  (advance the 17-cycle and the 16-cycle together) first realigns at
  step `272 = lcm 17 16` — a period neither cycle owns alone.
-/

namespace ThetLogos.SeventeenHarmonicPin

open Finset

instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-- The additive walk: stepping by any nonzero `a` reaches all 17 seats —
the image of the full census under `k ↦ k * a` has cardinality 17. -/
theorem add_walk_card (a : ZMod 17) (ha : a ≠ 0) :
    (Finset.univ.image (fun k : ZMod 17 => k * a)).card = 17 := by
  rw [Finset.card_image_of_injective _ (fun x y h => mul_right_cancel₀ ha h)]
  simp

/-- The unit `3` of `ZMod 17`, with its inverse `6` exhibited: `3 * 6 = 18 = 1`. -/
def threeU : (ZMod 17)ˣ := ⟨3, 6, by decide, by decide⟩

/-- `3` generates the unit group of `ZMod 17`: its order is `16 = 2^4`,
the dyadic tower living inside the prime. -/
theorem three_orderOf : orderOf threeU = 16 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) (by decide) ?_
  intro p hp hpdvd
  have hp2 : p = 2 := by
    have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
    rw [h16] at hpdvd
    have h1 : p ∣ 2 := hp.dvd_of_dvd_pow hpdvd
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h1
  subst hp2
  decide

/-- One tick of the coupled machine: advance both cycles by one. -/
def tick (p : ZMod 17 × ZMod 16) : ZMod 17 × ZMod 16 := (p.1 + 1, p.2 + 1)

/-- The coupled walk, explicitly: after `t` ticks each seat has advanced
by exactly `t` in its own cycle. -/
theorem tick_iterate (t : ℕ) (p : ZMod 17 × ZMod 16) :
    tick^[t] p = (p.1 + t, p.2 + t) := by
  induction t generalizing p with
  | zero => simp
  | succ t ih =>
      rw [Function.iterate_succ_apply, ih]
      simp only [tick, Nat.cast_succ, add_assoc]
      try rw [add_comm (1 : ZMod 17) ((t : ZMod 17)), add_comm (1 : ZMod 16) ((t : ZMod 16))]

/-- The coupled machine returns to its start at step 272. -/
theorem tick_return : tick^[272] (0, 0) = (0, 0) := by
  rw [tick_iterate]
  decide

/-- — and at no earlier positive step: 272 is the *first* return,
`lcm 17 16`, a period neither cycle owns alone. -/
theorem tick_no_return (t : ℕ) (h0 : 0 < t) (h272 : t < 272) :
    tick^[t] (0, 0) ≠ (0, 0) := by
  rw [tick_iterate]
  intro h
  have h1 : (t : ZMod 17) = 0 := by
    have hfst := congrArg Prod.fst h
    simpa using hfst
  have h2 : (t : ZMod 16) = 0 := by
    have hsnd := congrArg Prod.snd h
    simpa using hsnd
  rw [ZMod.natCast_eq_zero_iff] at h1 h2
  have hdvd : 272 ∣ t := by
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 17 16) h1 h2
    simpa using h
  have hle : 272 ≤ t := Nat.le_of_dvd h0 hdvd
  omega

end ThetLogos.SeventeenHarmonicPin
