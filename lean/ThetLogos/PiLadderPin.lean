import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# PiLadderPin — the π-ladder, defined and computed (definitions + arithmetic only)

**Lane grade only — built in an isolated worktree, not integrated, not
pushed, not in any census. NO CLAIM. Dials 1/4, moved 0.**

Origin: Zero's fragment "πEv" (2026-12-21 15:17 EST), grown on his order
(`pi-ev-seed-grown-2026-12-21.md`), scoped and priced, both tiers fired by
his tap 2026-12-21 15:20 EST.

## The audit verdict, stated on this brick's face (Tier 1, run first)

The killable test was pre-registered BEFORE any spectral data was fetched
(`pi-ev-audit-2026-12-21/PREREGISTRATION.md`): rungs π^n eV for n = −2..3,
tolerance ±0.5%, against 50 strong/famous spectral landmarks built by a fixed
rule from the NIST Atomic Spectra Database (hydrogen series limits and named
lines, strongest persistent lines, first ionization energies H–Ca + Fe).
Result (`pi-ev-audit-2026-12-21/AUDIT-REPORT.md`):

**HITS AT CHANCE LEVEL — 1 hit in 6 rungs; a random ladder does at least as
well 34.9% of the time (Monte Carlo, 20,000 ladders). The physical reading
of the ladder is KILLED at the pre-registered tolerance and landmark rule.**

The one hit: the π¹ rung (π eV = 3.141593 eV) sits +0.299% from the Ca II K
line (3933.6614 Å, 3.150984 eV), the strongest persistent line of singly
ionized calcium. Its doublet partner Ca II H sits −0.584% away, just outside
tolerance. A genuine near miss, filed on the near-miss shelf — not evidence.

**This module contains NO spectral claim and NO physical claim.** It does
not mention Ca II, NIST, or any spectrum. It defines the ladder and proves
arithmetic about it, and it states the e^π − π near miss as a recorded
decimal with its deviation computed in ℚ. That is all.

## What this brick is

* `piRung n = π ^ n` over ℝ, for `n : ℤ` — the ladder of the seed.
* The rung identities: rung 0 is 1, rung 1 is π, the ladder steps by ×π,
  negative rungs are reciprocals, every rung is positive.
* Two-sided decimal bounds on the rungs π⁻²…π³, proved from Mathlib's
  recorded bounds `3.141592 < π < 3.141593` (`Real.pi_gt_d6`,
  `Real.pi_lt_d6`) by monotonicity of powers and of inversion. The
  bounds are exactly as wide as those inputs allow — stated, not sharpened.
* The near miss, fenced exactly: `ePiMinusPiRecorded : ℚ` is the recorded
  decimal 19.99909998 of e^π − π (desk computation, `pi-ev-seed-grown`;
  the identification of this decimal with the transcendental value
  `Real.exp π − π` is a numerical fact of that computation and is NOT a
  theorem of this module). What IS proved here, in ℚ, by `norm_num`: the
  recorded value differs from 20 by exactly 0.00090002, a relative
  deviation of exactly 0.0045001% — under 0.005%, over 0.0045%.

## Fences

Definitions and arithmetic only. No spectrum, no transition, no physics,
no claim about any official statement. K-TST-STRING is not addressed by
this brick and stays armed, inherited exactly as every prior brick left it.

## Disclosure (lane iteration)

First lane compile failed and was fixed in source, proof scripts and
stated bounds only — no definition changed: (i) `piRung` marked
`noncomputable` (Real zpow is noncomputable); (ii) the π-bound lemma names first used do not exist in this Mathlib —
the bounds above use the names this Mathlib carries (`Real.pi_gt_d6`,
`Real.pi_lt_d6`, found in its `Mathlib/Analysis/Real/Pi/Bounds.lean`);
(iii) two
rational constants in the near-miss theorems were corrected by a factor of
1000 (gap 90002/10^8, deviation 45001/10^9 — the corrected values are the
ones `norm_num` verifies); (iv) the inverse-rung bounds are proved via
`one_div_lt_one_div_of_lt` in place of two lemma names this Mathlib
does not carry.
-/

namespace ThetLogos

/-- The π-ladder: rung `n` is `π ^ n` (in eV, by the seed's reading — the
unit is a label on the definition, not a claim). -/
noncomputable def piRung (n : ℤ) : ℝ := Real.pi ^ n

/-- Rung 0 is exactly 1. -/
theorem piRung_zero : piRung 0 = 1 := by
  simp [piRung]

/-- Rung 1 is exactly π — the seed itself, π eV. -/
theorem piRung_one : piRung 1 = Real.pi := by
  simp [piRung]

/-- The ladder steps by ×π: rung `n + 1` is rung `n` times π. -/
theorem piRung_succ (n : ℤ) : piRung (n + 1) = piRung n * Real.pi := by
  rw [piRung, piRung, zpow_add_one₀ Real.pi_ne_zero]

/-- Negative rungs are reciprocals of positive rungs. -/
theorem piRung_neg (n : ℤ) : piRung (-n) = (piRung n)⁻¹ := by
  simp [piRung]

/-- Every rung is positive. -/
theorem piRung_pos (n : ℤ) : 0 < piRung n := by
  exact zpow_pos Real.pi_pos n

/-- Rung 2 is π². -/
theorem piRung_two : piRung 2 = Real.pi ^ 2 := by
  norm_num [piRung]

/-- Rung 3 is π³. -/
theorem piRung_three : piRung 3 = Real.pi ^ 3 := by
  norm_num [piRung]

/-- Rung −1 is the reciprocal of π. -/
theorem piRung_neg_one : piRung (-1) = Real.pi⁻¹ := by
  simp [piRung]

/-- Rung 1 (π eV itself) lies between 3.141592 and 3.141593. -/
theorem piRung_one_bounds : 3.141592 < piRung 1 ∧ piRung 1 < 3.141593 := by
  rw [piRung_one]
  exact ⟨Real.pi_gt_d6, Real.pi_lt_d6⟩

/-- Rung 2 (π² eV) lies between 9.869600 and 9.869607. -/
theorem piRung_two_bounds : 9.869600 < piRung 2 ∧ piRung 2 < 9.869607 := by
  rw [piRung_two]
  constructor
  · have h : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 :=
      pow_lt_pow_left₀ Real.pi_gt_d6 (by norm_num) (by norm_num)
    norm_num at h ⊢; linarith
  · have h : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ Real.pi_lt_d6 Real.pi_pos.le (by norm_num)
    norm_num at h ⊢; linarith

/-- Rung 3 (π³ eV) lies between 31.006257 and 31.006287. -/
theorem piRung_three_bounds : 31.006257 < piRung 3 ∧ piRung 3 < 31.006287 := by
  rw [piRung_three]
  constructor
  · have h : (3.141592 : ℝ) ^ 3 < Real.pi ^ 3 :=
      pow_lt_pow_left₀ Real.pi_gt_d6 (by norm_num) (by norm_num)
    norm_num at h ⊢; linarith
  · have h : Real.pi ^ 3 < (3.141593 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ Real.pi_lt_d6 Real.pi_pos.le (by norm_num)
    norm_num at h ⊢; linarith

/-- Rung −1 (1/π eV) lies between 0.3183098 and 0.3183100. -/
theorem piRung_neg_one_bounds : 0.3183098 < piRung (-1) ∧ piRung (-1) < 0.3183100 := by
  rw [piRung_neg_one, ← one_div]
  constructor
  · have h1 : (1 : ℝ) / 3.141593 < 1 / Real.pi :=
      one_div_lt_one_div_of_lt Real.pi_pos Real.pi_lt_d6
    have h2 : (0.3183098 : ℝ) < 1 / 3.141593 := by
      rw [lt_div_iff₀ (by norm_num)]; norm_num
    linarith
  · have h1 : (1 : ℝ) / Real.pi < 1 / 3.141592 :=
      one_div_lt_one_div_of_lt (by norm_num) Real.pi_gt_d6
    have h2 : (1 : ℝ) / 3.141592 < 0.3183100 := by
      rw [div_lt_iff₀ (by norm_num)]; norm_num
    linarith

/-- Rung −2 (1/π² eV) lies between 0.1013211 and 0.1013213. -/
theorem piRung_neg_two_bounds : 0.1013211 < piRung (-2) ∧ piRung (-2) < 0.1013213 := by
  have h2 : piRung (-2) = (piRung 2)⁻¹ := by
    rw [show (-2 : ℤ) = -(2 : ℤ) by norm_num, piRung_neg]
  rw [h2, ← one_div]
  have hb := piRung_two_bounds
  have hpos : 0 < piRung 2 := piRung_pos 2
  constructor
  · have h1 : (1 : ℝ) / 9.869607 < 1 / piRung 2 :=
      one_div_lt_one_div_of_lt hpos hb.2
    have h3 : (0.1013211 : ℝ) < 1 / 9.869607 := by
      rw [lt_div_iff₀ (by norm_num)]; norm_num
    linarith
  · have h1 : (1 : ℝ) / piRung 2 < 1 / 9.869600 :=
      one_div_lt_one_div_of_lt (by norm_num) hb.1
    have h3 : (1 : ℝ) / 9.869600 < 0.1013213 := by
      rw [div_lt_iff₀ (by norm_num)]; norm_num
    linarith

/-- The recorded decimal of e^π − π (desk computation, see the header fence:
the identification with `Real.exp π − π` is a numerical fact of that
computation, NOT a theorem of this module). -/
def ePiMinusPiRecorded : ℚ := 1999909998 / 100000000

/-- The recorded value's exact gap below 20: 0.00090002. -/
theorem ePiMinusPiRecorded_gap : 20 - ePiMinusPiRecorded = 90002 / 100000000 := by
  rw [ePiMinusPiRecorded]
  norm_num

/-- The recorded value's relative deviation from 20 is exactly 0.0045001% —
under 0.005%, over 0.0045%: a near miss, not an equality, by its own numbers. -/
theorem ePiMinusPiRecorded_deviation :
    (20 - ePiMinusPiRecorded) / 20 = 45001 / 1000000000 ∧
    (45001 : ℚ) / 1000000000 < 5 / 100000 ∧
    (45 : ℚ) / 1000000 < 45001 / 1000000000 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [ePiMinusPiRecorded]
  norm_num

/-- The verdict this brick assembles: the ladder is defined, its rungs are
what they are, its stated bounds hold, and the recorded near miss deviates
from 20 by exactly its stated amount — nothing more is claimed. -/
theorem piLadder_verdict :
    piRung 0 = 1 ∧ piRung 1 = Real.pi ∧ (∀ n : ℤ, 0 < piRung n) ∧
    (20 - ePiMinusPiRecorded) / 20 = 45001 / 1000000000 :=
  ⟨piRung_zero, piRung_one, piRung_pos, ePiMinusPiRecorded_deviation.1⟩

end ThetLogos
