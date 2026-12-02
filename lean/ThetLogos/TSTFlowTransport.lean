import Mathlib.Tactic
import ThetLogos.TSTFlowPin

/-!
# ThetLogos.TSTFlowTransport — Bridge 3, Brick B3.2: FlowLaws transported

**Classification: T5 — foundational research specification.
NO CLAIM.** This module discharges `FlowLaws` (pinned in
`ThetLogos.TSTFlowPin`, Brick B3.1) for the general finite
seat, by transporting the corpus's proved clock theorems —
`phaseFlow_masterTick_apply` and `phaseFlow_masterTick_first`
(SpectralClock, Tier T1) — to the collapse flow at Bridge
2's derived spectrum. Grade: lane-grade bank only. Dial
effect: NONE. Dials 0/4.

## The transport

Everything reduces to the extremal position of the
designated pair in `sectorSign S`:

* `sectorSign_pointA` / `sectorSign_pointB` — the sign at
  the designated points is `+1` / `-1` (the second uses
  `sectors_distinct`: the points differ, since their sectors
  do);
* `sectorSign_le_one` / `neg_one_le_sectorSign` — every
  value lies in `[-1, 1]` (the B2 scale statement, read as
  bounds);
* `sectorSign_width` — hence the spectral width of the
  derived spectrum is `2`, computed by `spectralWidth_eq`,
  and the width hypothesis of the clock theorems is
  discharged by positivity.

Then `flow_laws`: identity at `t = 0` entry-wise from
`phaseFlow_apply` (the phase at time `0` is `exp 0 = 1`); the
tick flip and firstness are the two SpectralClock theorems
instantiated at `lam := sectorSign S`, `i := S.pointA`,
`j := S.pointB` — the maximal and minimal levels.

With `FlowLaws` proved, the flip correspondence pinned in
B3.1 is realized for every finite seat: the realized
collapse's transition (the tick endpoint of the flow)
negates the A–B coherence, first at the master tick.
**K-BRIDGE3-MISMATCH does NOT fire on the flip
correspondence.** The projection correspondence
(`EndpointCorrespondence`) is NOT touched here — its
verdict is the exam seat's, in B3.3.

## Kills armed on the face

* **K-BRIDGE3-MISMATCH** — armed for the projection
  correspondence only, after this brick.
* **K-Q2-BUILT-IN** — stays armed (Zero's Q1′ safeguard).
-/

namespace ThetLogos.TSTFlow

open ThetLogos.ThermalStringB0
open ThetLogos.TSTCollapseTime
open ThetLogos.TSTGenerator
open ThetLogos.TSTDensityRealization

section Transport

variable {ι : Type} (S : ChargeSeparatedState ι) [DecidableEq ι]
  [Fintype S.carrier] [DecidableEq S.carrier] [Nonempty S.carrier]

/-- The sign at the first designated point is `+1`, by the
rule's own first case. -/
theorem sectorSign_pointA : sectorSign S S.pointA = 1 := by
  rw [sectorSign, if_pos rfl]

/-- The sign at the second designated point is `-1`: it is
not the first point (their sectors differ, by the seat's own
law), and it is itself. -/
theorem sectorSign_pointB : sectorSign S S.pointB = -1 := by
  have hne : S.pointB ≠ S.pointA := by
    intro h
    apply S.sectors_distinct
    rw [h]
  rw [sectorSign, if_neg hne, if_pos rfl]

/-- Every sign value is at most `1` — the scale statement of
B2 read as a bound. -/
theorem sectorSign_le_one (i : S.carrier) : sectorSign S i ≤ 1 := by
  rw [sectorSign]
  split_ifs <;> norm_num

/-- Every sign value is at least `-1`. -/
theorem neg_one_le_sectorSign (i : S.carrier) :
    -1 ≤ sectorSign S i := by
  rw [sectorSign]
  split_ifs <;> norm_num

/-- **The derived spectrum's width is `2`, computed**: the
maximal level is `sectorSign` at `pointA` (`1`), the minimal
level is `sectorSign` at `pointB` (`-1`), and
`spectralWidth_eq` reads the gap off. -/
theorem sectorSign_width :
    ThetLogos.spectralWidth (sectorSign S) = 2 := by
  have hi : ∀ k : S.carrier, sectorSign S k ≤ sectorSign S S.pointA := by
    intro k
    rw [sectorSign_pointA]
    exact sectorSign_le_one S k
  have hj : ∀ k : S.carrier, sectorSign S S.pointB ≤ sectorSign S k := by
    intro k
    rw [sectorSign_pointB]
    exact neg_one_le_sectorSign S k
  have h := ThetLogos.spectralWidth_eq (sectorSign S) hi hj
  rw [sectorSign_pointA, sectorSign_pointB] at h
  linarith

/-- The flow at time `0` is the identity: entry-wise, the
phase is `exp 0 = 1`. -/
theorem collapseFlow_zero (ρ : Matrix S.carrier S.carrier ℂ) :
    collapseFlow S 0 ρ = ρ := by
  ext i j
  rw [collapseFlow, ThetLogos.phaseFlow_apply]
  simp

/-- **The flow laws, transported.** `FlowLaws S` holds for
every finite seat: the identity at `0` is
`collapseFlow_zero`; the tick flip is
`phaseFlow_masterTick_apply` at the extremal pair
(`pointA` maximal, `pointB` minimal, width `2 > 0`); the
firstness is `phaseFlow_masterTick_first` at the same
instantiation. -/
theorem flow_laws : FlowLaws S := by
  have hW : 0 < ThetLogos.spectralWidth (sectorSign S) := by
    rw [sectorSign_width]
    norm_num
  have hi : ∀ k : S.carrier, sectorSign S k ≤ sectorSign S S.pointA := by
    intro k
    rw [sectorSign_pointA]
    exact sectorSign_le_one S k
  have hj : ∀ k : S.carrier, sectorSign S S.pointB ≤ sectorSign S k := by
    intro k
    rw [sectorSign_pointB]
    exact neg_one_le_sectorSign S k
  refine ⟨collapseFlow_zero S, ?_, ?_⟩
  · intro ρ
    exact ThetLogos.phaseFlow_masterTick_apply (sectorSign S) hW ρ hi hj
  · intro t ht0 ht1 ρ hρ
    exact ThetLogos.phaseFlow_masterTick_first (sectorSign S) hW ρ
      hi hj ht0 ht1 hρ

end Transport

end ThetLogos.TSTFlow
