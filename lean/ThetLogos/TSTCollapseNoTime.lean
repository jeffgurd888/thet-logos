import Mathlib.Tactic
import ThetLogos.TSTCollapseTimePin

/-!
# ThetLogos.TSTCollapseNoTime — Q2′: the exam

**Classification: T5 — foundational research specification.
NO CLAIM.** This module sits the exam pinned in
`ThetLogos.TSTCollapseTimePin` and reports the verdict at full
rank. Grade: lane-grade bank only. Dial effect: NONE. Dials 0/4.

## The verdict — K-Q2-NO-DYNAMICS FIRES

**The claim that a collapse time t\* = π/W derives from the TST
structure as seated is KILLED at the current seats.** The proof
is non-determination, in the pattern of Q1′'s
`no_universal_turn`: one fixed, perfectly ordinary B0 collapse
(`examCollapse`, below) admits two timed enrichments of exactly
the pinned minimal shape (`TimedCollapse`) whose master ticks
differ — π (width 1) and π/2 (width 2). A function of the B0
collapse data alone would have to return both values for the
same input. It cannot; therefore no such function exists, and
the tick is a property of the enrichment — of data the TST seats
do not carry — not of the collapse.

Read the kill at its exact scope:

* What dies: **derivability of t\* = π/W from the TST seats**
  (B0 D0.3 and everything banked on it). The bare transition
  type carries no time: no real-valued field, no generator, no
  spectrum, no flow — and this theorem shows the absence is not
  a gap in our ingenuity; the seat's data is *consistent with
  every tick*, hence determines none.
* What does NOT die: the corpus's π/W theorem itself
  (`ThetLogos.SpectralClock`, T1; `HermitianReduction`). It
  stands on its own seats, untouched. The moment a spectrum is
  supplied, its tick is π/W — but the spectrum is supplied from
  OUTSIDE TST, and routing that import through a B0-shaped
  wrapper would be exactly the built-in move the Q1′ safeguard
  forbids (**K-Q2-BUILT-IN** stays armed against it).
* What is missing, exactly — the three bridges a future seat
  would have to EARN before Q2′ can be re-asked: (1) a
  density-operator realization of the charge-separated state;
  (2) a generator/spectrum assignment for that state, from
  which a width W is read off rather than assigned; (3) a
  one-parameter flow realizing `Collapse.transition` as time
  evolution. Until a seat carries (1)–(3) as derived structure,
  Q2′'s answer at the TST seats is this kill.

The example collapse is deliberately trivial (constant
transition into `PUnit`): nothing in the argument rests on a
special feature of it. The non-determination is a property of
the SEAT — the enrichments differ only in the extra field the
seat does not constrain.
-/

namespace ThetLogos.TSTCollapseTime

open ThetLogos.ThermalStringB0

/-- The concrete B0 charge-separated state for the exam:
carrier `Fin 2`, the identity sector labeling, designated
points `0` and `1` with distinct sectors. -/
def examState : ChargeSeparatedState (Fin 2) where
  carrier := Fin 2
  sectorOf := id
  pointA := 0
  pointB := 1
  sectors_distinct := by decide

/-- The concrete B0 collapse for the exam: the exam state,
target configuration type `PUnit`, the constant transition.
Deliberately trivial — the argument rests on the seat, not on
this example. -/
def examCollapse : Collapse (Fin 2) where
  initial := examState
  config := PUnit
  transition := fun _ => PUnit.unit

/-- First timed enrichment of `examCollapse`: levels `Fin 2`,
eigenvalues `0, 1` — spectral width `1`, master tick `π`. -/
def timedA : TimedCollapse (Fin 2) (Fin 2) where
  collapse := examCollapse
  lam := fun i => (i : ℝ)

/-- Second timed enrichment of the SAME `examCollapse`:
eigenvalues `0, 2` — spectral width `2`, master tick `π / 2`.
The two enrichments differ only in `lam`, the field no TST
seat constrains. -/
def timedB : TimedCollapse (Fin 2) (Fin 2) where
  collapse := examCollapse
  lam := fun i => 2 * (i : ℝ)

/-- The width of the first enrichment is `1`, computed from
`spectralWidth_eq` (maximal level `1`, minimal level `0`). -/
theorem timedA_width : timedA.width = 1 := by
  have hi : ∀ k : Fin 2, (k : ℝ) ≤ ((1 : Fin 2) : ℝ) := by
    intro k; fin_cases k <;> simp
  have hj : ∀ k : Fin 2, ((0 : Fin 2) : ℝ) ≤ (k : ℝ) := by
    intro k; fin_cases k <;> simp
  have h := spectralWidth_eq (fun i : Fin 2 => (i : ℝ)) hi hj
  unfold TimedCollapse.width
  show spectralWidth (fun i : Fin 2 => (i : ℝ)) = 1
  rw [h]; simp

/-- The width of the second enrichment is `2`, computed from
`spectralWidth_eq` (maximal level `1`, minimal level `0`). -/
theorem timedB_width : timedB.width = 2 := by
  have hi : ∀ k : Fin 2, 2 * (k : ℝ) ≤ 2 * ((1 : Fin 2) : ℝ) := by
    intro k; fin_cases k <;> simp
  have hj : ∀ k : Fin 2, 2 * ((0 : Fin 2) : ℝ) ≤ 2 * (k : ℝ) := by
    intro k; fin_cases k <;> simp
  have h := spectralWidth_eq (fun i : Fin 2 => 2 * (i : ℝ)) hi hj
  unfold TimedCollapse.width
  show spectralWidth (fun i : Fin 2 => 2 * (i : ℝ)) = 2
  rw [h]; simp

/-- The tick of the first enrichment is `π` (master tick at
width `1`). -/
theorem timedA_tick : timedA.tick = Real.pi := by
  unfold TimedCollapse.tick masterTick
  rw [show spectralWidth timedA.lam = 1 from timedA_width, div_one]

/-- The tick of the second enrichment is `π / 2` (master tick
at width `2`). -/
theorem timedB_tick : timedB.tick = Real.pi / 2 := by
  unfold TimedCollapse.tick masterTick
  rw [show spectralWidth timedB.lam = 2 from timedB_width]

/-- **THE Q2′ VERDICT — K-Q2-NO-DYNAMICS FIRES.** No function
of the B0 collapse data derives the collapse time: the pinned
claim `DerivesCollapseTime` is false for the `Fin 2` seat,
because the single collapse `examCollapse` carries enrichments
with ticks `π` and `π / 2`, and `π ≠ π / 2`. The bare
transition type carries no time; t\* = π/W is not derivable
from the TST structure as seated. -/
theorem no_derived_collapse_time :
    ¬ ∃ timeOf : Collapse (Fin 2) → ℝ, DerivesCollapseTime timeOf := by
  rintro ⟨timeOf, h⟩
  have eA : timeOf examCollapse = Real.pi := by
    have hA := h (Fin 2) timedA
    rwa [timedA_tick] at hA
  have eB : timeOf examCollapse = Real.pi / 2 := by
    have hB := h (Fin 2) timedB
    rwa [timedB_tick] at hB
  have hpi : Real.pi = Real.pi / 2 := eA ▸ eB
  have hpos := Real.pi_pos
  linarith

end ThetLogos.TSTCollapseTime
