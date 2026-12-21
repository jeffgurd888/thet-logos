import Mathlib.Tactic
import ThetLogos.ThermalStringB0
import ThetLogos.TstChargeSeparatedStringPin

/-!
# ThetLogos.TstDerivedChargeStatePin — Brick 0.5 (Q0): the derived state of the sign partition (lane grade)

Priced as Q0 in §3 of the flux-tube / thermal-strings scope of
2026-12-19
(`~/workspace/proactivity/seeing-scope-flux-tube-thermal-strings-2026-12-19.md`):
Brick 0 (`TstChargeSeparatedStringPin`) derives the sign regions,
the interface, and B0's string **signature** from a charge
distribution `ρ`, but it never constructs the companion **state** —
the only constructed `ThermalStringB0.ChargeSeparatedState` in-tree
before this brick was a hand-built exam state. This brick is that
missing construction, and nothing more.

**Zero's chair-1 ruling (2026-12-20): Brick 0.5 BUILDS.** The grade
cap is fixed by that ruling: **construction + immediate seat facts
only**. Lane grade only; **NO CLAIM; dials 1/4**, moved 0 under
every outcome of this brick.

## What this construction is — and is not

`stateOfChargeSeparation` below is **A derived state of the sign
partition at the Poisson seat** — a `ChargeSeparatedState ℤ` whose
carrier is the seat `V` and whose sector assignment is Brick 0's
already-landed sign labelling `chargeSign ρ` (Brick 0 declaration
5). It is **NOT "the" TST state**: no uniqueness, no canonicity,
and no identification of this construction with any privileged
TST state is stated or claimed anywhere in this module.

## Witness choice — DISCLOSED on the face

The two designated points are obtained by `Classical.choose` from
the two attained-sign hypotheses: `pointA` is a chosen witness of
`hpos : ∃ i, 0 < ρ i` and `pointB` is a chosen witness of
`hneg : ∃ j, ρ j < 0`. **WITNESS CHOICE DISCLOSED:** there is no
canonical term for either point in the data `(ρ, hpos, hneg)`, and
none is claimed. Any other choice of witnesses gives another
derived state of the same sign partition; this module does not
choose between them and does not need to — every immediate seat
fact proved here holds for the chosen witnesses because their
sectors are forced (`1` at `pointA`, `-1` at `pointB`) by the
hypotheses they were chosen from. The priced signature is exactly
`(ρ, hpos, hneg)`: no `w`, no ground, no threshold, no grading,
no subset, and no other seat data enters the construction.

## The grade cap

The landing is capped, permanently, at: **the construction itself
plus its immediate seat facts** — the carrier and sector
assignment are the seat and its sign labelling (definitional), the
designated points carry sectors `1` and `-1`, the sector
assignment takes values only in `{-1, 0, 1}`, and one assembling
verdict conjoining those facts. **No dynamics, no grading weld
(that is Q1, separately priced and separately gated), no physical
meaning.**

## Kill tests, on the face

- **K-TST0-CHOSEN — TESTED, DOES NOT FIRE.** This kill fires if
  any ground, threshold, grading, or subset is smuggled in as
  chosen data beyond the disclosed witness choice. Audit of this
  file: the only choice anywhere in the construction is
  `Classical.choose` applied to `hpos` and to `hneg`, disclosed
  in the section above. The sector assignment is Brick 0's
  `chargeSign ρ` — a function of `ρ` alone, its split at the
  state's own zero, no threshold. No ground is chosen, no grading
  is chosen, no subset is carried. The kill therefore does not
  fire on this brick.
- **K-TST-STRING — STAYS ARMED.** This brick does not discharge
  K-TST-STRING and must not claim to: a constructed derived state
  at this seat is not the string object established in general,
  and nothing here is a theorem about the string. The kill stays
  armed exactly as Brick 0 left it.

## Must NOT decide (scope §3 Q0, carried)

This brick does **not** decide: whether the construction is *the*
TST state or a seat of it (the face above records only that it is
A derived state, not "the" state); any physical meaning; any
dynamics; the grading weld (Q1); temperature / `β`; gravity;
final naming (working label only, as on every string pin).
-/

namespace ThetLogos

/-- **Brick 0.5 — the derived state of the sign partition.**
From a charge distribution `ρ : V → ℝ` on a finite seat `V` with
both signs attained (`hpos`, `hneg`), construct Brick 0's
companion state: a `ThermalStringB0.ChargeSeparatedState ℤ` with
carrier `V`, sector assignment `chargeSign ρ` (Brick 0
declaration 5), and designated points chosen from the two
attained-sign witnesses (witness choice disclosed on the module
face — no canonical term exists or is claimed).
`sectors_distinct` is forced by the witnesses' sectors:
`chargeSign ρ` is `1` at the positive witness and `-1` at the
negative witness, and `(1 : ℤ) ≠ -1`. The signature is exactly
`(ρ, hpos, hneg)` — no `w` or other seat data enters. -/
noncomputable def stateOfChargeSeparation {V : Type} [Fintype V] (ρ : V → ℝ)
    (hpos : ∃ i, 0 < ρ i) (hneg : ∃ j, ρ j < 0) :
    ThermalStringB0.ChargeSeparatedState ℤ where
  carrier := V
  sectorOf := chargeSign ρ
  pointA := Classical.choose hpos
  pointB := Classical.choose hneg
  sectors_distinct := by
    have hpos' : 0 < ρ (Classical.choose hpos) := Classical.choose_spec hpos
    have hneg' : ρ (Classical.choose hneg) < 0 := Classical.choose_spec hneg
    have hA : chargeSign ρ (Classical.choose hpos) = 1 := by
      show (if 0 < ρ (Classical.choose hpos) then (1 : ℤ)
        else if ρ (Classical.choose hpos) < 0 then -1 else 0) = 1
      rw [if_pos hpos']
    have hB : chargeSign ρ (Classical.choose hneg) = -1 := by
      show (if 0 < ρ (Classical.choose hneg) then (1 : ℤ)
        else if ρ (Classical.choose hneg) < 0 then -1 else 0) = -1
      rw [if_neg (not_lt.mpr (le_of_lt hneg')), if_pos hneg']
    show chargeSign ρ (Classical.choose hpos) ≠ chargeSign ρ (Classical.choose hneg)
    rw [hA, hB]
    norm_num

/-- **Immediate seat fact — the carrier is the seat itself**
(definitional, `rfl`). -/
theorem stateOfChargeSeparation_carrier {V : Type} [Fintype V] (ρ : V → ℝ)
    (hpos : ∃ i, 0 < ρ i) (hneg : ∃ j, ρ j < 0) :
    (stateOfChargeSeparation ρ hpos hneg).carrier = V :=
  rfl

/-- **Immediate seat fact — the sector assignment is the sign
labelling** `chargeSign ρ` of Brick 0 declaration 5 (definitional,
`rfl`). -/
theorem stateOfChargeSeparation_sectorOf {V : Type} [Fintype V] (ρ : V → ℝ)
    (hpos : ∃ i, 0 < ρ i) (hneg : ∃ j, ρ j < 0) :
    (stateOfChargeSeparation ρ hpos hneg).sectorOf = chargeSign ρ :=
  rfl

/-- **Immediate seat fact — the positive designated point carries
sector `1`:** `chargeSign ρ` at the chosen positive witness is
`1`, by the witness's defining property. -/
theorem stateOfChargeSeparation_sector_pointA {V : Type} [Fintype V] (ρ : V → ℝ)
    (hpos : ∃ i, 0 < ρ i) (hneg : ∃ j, ρ j < 0) :
    (stateOfChargeSeparation ρ hpos hneg).sectorOf
      (stateOfChargeSeparation ρ hpos hneg).pointA = 1 := by
  have hpos' : 0 < ρ (Classical.choose hpos) := Classical.choose_spec hpos
  show chargeSign ρ (Classical.choose hpos) = 1
  show (if 0 < ρ (Classical.choose hpos) then (1 : ℤ)
    else if ρ (Classical.choose hpos) < 0 then -1 else 0) = 1
  rw [if_pos hpos']

/-- **Immediate seat fact — the negative designated point carries
sector `-1`:** `chargeSign ρ` at the chosen negative witness is
`-1`, by the witness's defining property. -/
theorem stateOfChargeSeparation_sector_pointB {V : Type} [Fintype V] (ρ : V → ℝ)
    (hpos : ∃ i, 0 < ρ i) (hneg : ∃ j, ρ j < 0) :
    (stateOfChargeSeparation ρ hpos hneg).sectorOf
      (stateOfChargeSeparation ρ hpos hneg).pointB = -1 := by
  have hneg' : ρ (Classical.choose hneg) < 0 := Classical.choose_spec hneg
  show chargeSign ρ (Classical.choose hneg) = -1
  show (if 0 < ρ (Classical.choose hneg) then (1 : ℤ)
    else if ρ (Classical.choose hneg) < 0 then -1 else 0) = -1
  rw [if_neg (not_lt.mpr (le_of_lt hneg')), if_pos hneg']

/-- **Immediate seat fact — the sign trichotomy at this state:**
every point of the derived state carries sector `1`, `0`, or
`-1` — the three parts of the sign partition, and nothing else. -/
theorem stateOfChargeSeparation_sector_trichotomy {V : Type} [Fintype V] (ρ : V → ℝ)
    (hpos : ∃ i, 0 < ρ i) (hneg : ∃ j, ρ j < 0) (i : V) :
    (stateOfChargeSeparation ρ hpos hneg).sectorOf i = 1 ∨
      (stateOfChargeSeparation ρ hpos hneg).sectorOf i = 0 ∨
      (stateOfChargeSeparation ρ hpos hneg).sectorOf i = -1 := by
  show chargeSign ρ i = 1 ∨ chargeSign ρ i = 0 ∨ chargeSign ρ i = -1
  by_cases h1 : 0 < ρ i
  · left
    show (if 0 < ρ i then (1 : ℤ) else if ρ i < 0 then -1 else 0) = 1
    rw [if_pos h1]
  · by_cases h2 : ρ i < 0
    · right; right
      show (if 0 < ρ i then (1 : ℤ) else if ρ i < 0 then -1 else 0) = -1
      rw [if_neg h1, if_pos h2]
    · right; left
      show (if 0 < ρ i then (1 : ℤ) else if ρ i < 0 then -1 else 0) = 0
      rw [if_neg h1, if_neg h2]

/-- **The assembling verdict for Brick 0.5.** The derived state of
the sign partition at the Poisson seat: its carrier is the seat,
its sector assignment is Brick 0's sign labelling `chargeSign ρ`,
its designated points carry sectors `1` and `-1` respectively,
and every sector at the state lies in `{-1, 0, 1}`. Construction
+ immediate seat facts only — the grade cap of Zero's chair-1
ruling (2026-12-20). Nothing more is claimed: no dynamics, no
grading weld, no physical meaning, and K-TST-STRING stays armed. -/
theorem stateOfChargeSeparation_verdict {V : Type} [Fintype V] (ρ : V → ℝ)
    (hpos : ∃ i, 0 < ρ i) (hneg : ∃ j, ρ j < 0) :
    (stateOfChargeSeparation ρ hpos hneg).carrier = V ∧
      (stateOfChargeSeparation ρ hpos hneg).sectorOf = chargeSign ρ ∧
      (stateOfChargeSeparation ρ hpos hneg).sectorOf
        (stateOfChargeSeparation ρ hpos hneg).pointA = 1 ∧
      (stateOfChargeSeparation ρ hpos hneg).sectorOf
        (stateOfChargeSeparation ρ hpos hneg).pointB = -1 ∧
      ∀ i : V, (stateOfChargeSeparation ρ hpos hneg).sectorOf i = 1 ∨
        (stateOfChargeSeparation ρ hpos hneg).sectorOf i = 0 ∨
        (stateOfChargeSeparation ρ hpos hneg).sectorOf i = -1 :=
  ⟨stateOfChargeSeparation_carrier ρ hpos hneg,
    stateOfChargeSeparation_sectorOf ρ hpos hneg,
    stateOfChargeSeparation_sector_pointA ρ hpos hneg,
    stateOfChargeSeparation_sector_pointB ρ hpos hneg,
    fun i => stateOfChargeSeparation_sector_trichotomy ρ hpos hneg i⟩

end ThetLogos
