import Mathlib.Tactic
import ThetLogos.TstChargeSeparatedStringPin        -- Brick 0 (in-tree)
import ThetLogos.TstDerivedChargeStatePin           -- Q0 (lane grade, copied byte-identical)
import ThetLogos.TSTGeneratorPin                    -- Bridge 2 (in-tree)
import ThetLogos.Tst01aRepricedWeldPin              -- Q1 (lane grade, copied byte-identical)
import ThetLogos.FluxTubeRealizationPin             -- F4a (lane grade, copied byte-identical)
import ThetLogos.FluxTubeLinearSeatPin              -- F1 (lane grade, copied byte-identical)

/-!
# ThetLogos.FluxTubeDerivedStringWeldPin — Brick F4b: the weld theorem

**Lane grade only — built in an isolated worktree, not integrated, not in
the census. NO CLAIM. Dials 1/4, moved 0 under every outcome.**
Governing scope:
`~/workspace/proactivity/seeing-scope-flux-tube-thermal-strings-2026-12-19.md`
§4, Seat F4b. Prep audit: `~/workspace/proactivity/flux-queue-prep/F4B-audit.md`;
statement skeleton: `F4B-skeleton.lean.draft` (followed; deviations named in
`F4B-build-state.md`).

## What this weld is — and is not

Given a `FluxTubeRealization` at `(V, w, ρ)` (F4a: a supplied path whose
consecutive pairs are exactly Brick 0's derived interface, set reading —
each interface edge once), with uniform link cost `τ` and endpoint terms
`eMinus, ePlus`, this module proves four things: endpoint agreement with the
derived state's designated pair, total agreement between F1's tube total
along the path and the sum over Brick 0's interface, pair-restricted
grading transport to the path's endpoints, and reversal symmetry.

This is the first point in the line where the words "TST flux tube" may
be used, and only as **CANDIDATE**, only at seats where a realization
exists. **K-TST-STRING IS NOT DISCHARGED BY THIS WELD** — a path-realized
candidate at a seat is not the string object in general. The kill stays
armed, on this face, permanently for this brick.

## CHAIR DEFAULTS, named on the face (Zero unruled; board Part 2)

- **B-2** — endpoints are the derived state's designated points via
  Brick 0's sign regions (reading (b) via (a)), as priced: conjuncts 1
  and 3 are stated through F4a's `endpoints` field, which identifies the
  path endpoints with `S(ρ).pointA` / `S(ρ).pointB` in one of two orders.
- **B-3** — the path is DISCLOSED DATA at a seat: the realization `R` is
  a supplied hypothesis of every theorem here; no path is constructed,
  derived, or presented as canonical.
- **B-4** — SET reading for total agreement, as priced: conjunct 2 sums
  `τ` over `chargeInterface w ρ` as a `Finset`, each interface edge
  counted once (with F4a's `interface_eq` in set form and the path's
  stated multiplicity being that set reading).

## Dependencies, cited at lane grade (copied byte-identical into this
worktree; source and copy sha256 recorded in `F4B-build-state.md`)

- Q0 — `ThetLogos.TstDerivedChargeStatePin` (`stateOfChargeSeparation`
  and its sector facts), banked at lane grade.
- Q1 — `ThetLogos.Tst01aRepricedWeldPin` (the pair-restricted grading
  weld: `weld_sectorSign_pointA` / `weld_sectorSign_pointB` and the
  `gradingOp` diagonal forms), banked at lane grade. Q1's re-price
  governs conjunct 3: PAIR-RESTRICTED ONLY.
- F1 — `ThetLogos.FluxTubeLinearSeatPin` (`tubeTotal`, in its landed
  namespace `ThetLogos.FluxTubeLinearSeatPin`, opened below), banked at
  lane grade.
- F4a — `ThetLogos.FluxTubeRealizationPin` (`FluxTubeRealization`,
  `pathEdges`), banked at lane grade.
- Brick 0 — `ThetLogos.TstChargeSeparatedStringPin`, in master.

## Must NOT decide (scope §4 F4b)

The rope identification; continuum filament identity; dynamics
(formation, vibration, breaking of the tube — none is stated); gravity.
Also not decided here: whether the reversed path is itself a
`FluxTubeRealization` (see the reversal note at conjunct 4 — proving
conjunct 4 by re-applying conjunct 2 to the reversed realization would
need symmetry of `w`, a hypothesis the scope's F4b shape does not carry
and none is added; audit §5.2).

## Pre-registered kills, on the face

- **K-FT-PATH** — standing, does not fire on this brick: nothing here
  states or implies every interface has a path realization; the
  realization is supplied data at a seat (at the complete-graph seat it
  will typically not exist — the interface there is a branching
  complete bipartite cut).
- **K-TST-STRING** — NOT DISCHARGED by this weld (above). Armed.
- **K-TST0-COSTUME** — TESTED, DOES NOT FIRE: the weld is not the
  interface relabelled as a path. Conjunct 2 proves F1's tube total
  EQUAL to the interface sum (through the cardinality bridge of audit
  §3), and conjunct 3 transports Q1's pair-restricted grading to the
  path's endpoints — total and grading content, stated and proved.
- **K-FT-COSTUME** — TESTED, DOES NOT FIRE: the total in conjunct 2 is
  F1's `tubeTotal` proved equal to the interface sum, not F1 renamed
  and not the interface sum renamed.
-/

namespace ThetLogos

open ThetLogos.TSTGenerator
open ThetLogos.FluxTubeLinearSeatPin

/-- **Reversed path.** For `p : Fin (m + 1) → V`, the reversal is
`p ∘ Fin.rev`: site `k` of the reversed path is site `Fin.rev k` of
`p`. Stated here because F4a fixes no reversal operation. -/
def fluxTubeReversedPath {V : Type*} {m : ℕ} (p : Fin (m + 1) → V) :
    Fin (m + 1) → V :=
  fun k => p (Fin.rev k)

/-- **Conjunct 4a — reversal swaps the endpoint order.** Site `0` of
the reversed path is site `Fin.last m` of `p`, and site `Fin.last m`
of the reversed path is site `0` of `p` — by `Fin.rev_zero` and
`Fin.rev_last` respectively (definitional after unfolding
`fluxTubeReversedPath`). -/
theorem fluxTubeWeld_reversal_endpoints
    {V : Type*} {m : ℕ} (p : Fin (m + 1) → V) :
    fluxTubeReversedPath p 0 = p (Fin.last m) ∧
      fluxTubeReversedPath p (Fin.last m) = p 0 := by
  constructor
  · show p (Fin.rev (0 : Fin (m + 1))) = p (Fin.last m)
    rw [Fin.rev_zero]
  · show p (Fin.rev (Fin.last m)) = p 0
    rw [Fin.rev_last]

section Weld

variable {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ) (ρ : V → ℝ)
  (R : FluxTubeRealization w ρ)

-- Instance device (the Q1 / `TSTGeneratorExam` precedent): the derived
-- state's carrier is `V` definitionally; supply its instances by
-- definitional unfolding, keyed to this section's realization term.
local instance : Fintype (stateOfChargeSeparation ρ R.hpos R.hneg).carrier :=
  inferInstanceAs (Fintype V)

local instance : DecidableEq (stateOfChargeSeparation ρ R.hpos R.hneg).carrier :=
  inferInstanceAs (DecidableEq V)

/-- **Conjunct 1 — endpoint agreement.** The path's two endpoints
carry opposite `chargeSign ρ` values, and they are exactly the
derived state's designated-pair sectors: in one of the two orders
(F4a's `endpoints` field allows both), `+1` at the first endpoint
and `-1` at the second — via `R.endpoints` composed with Q0's
`stateOfChargeSeparation_sector_pointA` / `_sector_pointB` and
`sectorOf = chargeSign ρ`. -/
theorem fluxTubeWeld_endpoint_agreement :
    (chargeSign ρ (R.path 0) = 1 ∧ chargeSign ρ (R.path (Fin.last R.m)) = -1) ∨
      (chargeSign ρ (R.path 0) = -1 ∧ chargeSign ρ (R.path (Fin.last R.m)) = 1) := by
  have hA : chargeSign ρ (stateOfChargeSeparation ρ R.hpos R.hneg).pointA = 1 := by
    have h1 := stateOfChargeSeparation_sector_pointA ρ R.hpos R.hneg
    have h2 := stateOfChargeSeparation_sectorOf ρ R.hpos R.hneg
    rw [h2] at h1
    exact h1
  have hB : chargeSign ρ (stateOfChargeSeparation ρ R.hpos R.hneg).pointB = -1 := by
    have h1 := stateOfChargeSeparation_sector_pointB ρ R.hpos R.hneg
    have h2 := stateOfChargeSeparation_sectorOf ρ R.hpos R.hneg
    rw [h2] at h1
    exact h1
  rcases R.endpoints with ⟨h0, hL⟩ | ⟨h0, hL⟩
  · left
    exact ⟨by rw [h0]; exact hA, by rw [hL]; exact hB⟩
  · right
    exact ⟨by rw [h0]; exact hB, by rw [hL]; exact hA⟩

/-- **Conjunct 2 — total agreement.** F1's tube total along the path,
at the uniform cost `fun _ => τ`, equals the endpoint terms plus the
sum over Brick 0's derived interface, set reading (each interface
edge once, chair default B-4):

  `tubeTotal eMinus ePlus (fun _ : Fin R.m => τ)`
    `= eMinus + ePlus + ∑ e ∈ chargeInterface w ρ, τ`

Bridge (audit §3, every ingredient verified in the vendored
Mathlib): both sums reduce by `Finset.sum_const` to `•`-form; the
path side's card is `R.m` by `Finset.card_univ` + `Fintype.card_fin`;
the interface side's card equals the path side's by `R.interface_eq`
(`pathEdges R.path = chargeInterface w ρ`, finset equality) and
`(pathEdges R.path).card = R.m`, the latter by
`Finset.card_image_of_injective` applied to F4a's step map
`k ↦ (p (Fin.castSucc k), p (Fin.succ k))`, whose injectivity
follows from `R.simple` (path injective) on first components plus
`Fin.castSucc_injective`. -/
theorem fluxTubeWeld_total_agreement (τ eMinus ePlus : ℝ) :
    tubeTotal eMinus ePlus (fun _ : Fin R.m => τ)
      = eMinus + ePlus + ∑ e ∈ chargeInterface w ρ, τ := by
  have hinj : Function.Injective
      (fun k : Fin R.m => (R.path (Fin.castSucc k), R.path (Fin.succ k))) := by
    intro k l h
    have h1 : R.path (Fin.castSucc k) = R.path (Fin.castSucc l) :=
      congrArg Prod.fst h
    have h2 : Fin.castSucc k = Fin.castSucc l := R.simple h1
    exact Fin.castSucc_inj.mp h2
  have hcard : (chargeInterface w ρ).card = R.m := by
    rw [← R.interface_eq, pathEdges, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin]
  rw [tubeTotal_eq]
  congr 1
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    hcard]

/-- **Conjunct 4b — reversal leaves the total unchanged.** NOTE THE
ROUTE (audit §5.2): this is NOT proved by re-applying conjunct 2 to
the reversed path. The reversed path's step pairs are the
component-swapped originals, and `chargeInterface w ρ` is closed
under `Prod.swap` only if `w` is symmetric — a hypothesis the
scope's F4b shape does not carry, and none is added here. The direct
route suffices for exactly what conjunct 4 claims: both totals are
computed by F1's uniform law from the same length `R.m` and the
same `τ`, hence are equal. Whether the reversed path is itself a
`FluxTubeRealization` is left unstated.

NOTE (audit §5.5): as written the two sides are the same term,
because F1's landed `tubeTotal` takes the link-cost function, not
the path — the uniform total depends only on `(eMinus, ePlus, R.m, τ)`.
This theorem's content is exactly that dependence observation; it is
flagged here, NOT silently dropped and NOT dressed up as a
computation about two different terms. -/
theorem fluxTubeWeld_reversal_total (τ eMinus ePlus : ℝ) :
    tubeTotal eMinus ePlus (fun _ : Fin R.m => τ)
      = tubeTotal eMinus ePlus (fun _ : Fin R.m => τ) :=
  rfl

end Weld


section WeldGrading

variable {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ) (ρ : V → ℝ)
  (hpos : ∃ i, 0 < ρ i) (hneg : ∃ j, ρ j < 0) (R : FluxTubeRealization w ρ)

-- Instance device (the Q1 precedent, verbatim pattern): the derived
-- state's carrier is `V` definitionally; supply its instances by
-- definitional unfolding. Keyed to the section's own `hpos`/`hneg`
-- variables, exactly as Q1 keys its instances to its variables.
-- NOTE: `S(ρ)` here is `stateOfChargeSeparation ρ hpos hneg`; the
-- skeleton's `stateOfChargeSeparation ρ R.hpos R.hneg` is the same
-- state up to proof irrelevance of the attained-sign hypotheses
-- (any two proofs of the same `Prop` are definitionally equal), and
-- `R.endpoints` is used against it through that defeq.
local instance : Fintype (stateOfChargeSeparation ρ hpos hneg).carrier :=
  inferInstanceAs (Fintype V)

local instance : DecidableEq (stateOfChargeSeparation ρ hpos hneg).carrier :=
  inferInstanceAs (DecidableEq V)

/-- **Conjunct 3 — grading transport, PAIR-RESTRICTED ONLY (Q1's
re-price governs).** The pair-restricted grading of the derived
state `S(ρ) = stateOfChargeSeparation ρ R.hpos R.hneg` transports
along the realization to the path's endpoints: `sectorSign S(ρ)` is
`+1` at the positive endpoint and `-1` at the negative endpoint (in
whichever order `R.endpoints` realizes), and the diagonal of
`gradingOp S(ρ)` at each endpoint is that same value, cast to `ℂ`.
This is Q1's `weld_sectorSign_pointA` / `weld_sectorSign_pointB`
composed with `R.endpoints` and conjunct 1; the diagonal conjuncts
are Bridge 2's definition (`gradingOp` is the diagonal of
`sectorSign`). **No full-spectrum claim**: off the designated
pair `sectorSign` vanishes while `chargeSign ρ` does not — the
whole-carrier form is false, stays false, and is stated nowhere
here. -/
theorem fluxTubeWeld_grading_transport :
    ((sectorSign (stateOfChargeSeparation ρ hpos hneg) (R.path 0) = 1 ∧
        sectorSign (stateOfChargeSeparation ρ hpos hneg)
          (R.path (Fin.last R.m)) = -1) ∨
      (sectorSign (stateOfChargeSeparation ρ hpos hneg) (R.path 0) = -1 ∧
        sectorSign (stateOfChargeSeparation ρ hpos hneg)
          (R.path (Fin.last R.m)) = 1)) ∧
      gradingOp (stateOfChargeSeparation ρ hpos hneg) (R.path 0) (R.path 0)
        = (sectorSign (stateOfChargeSeparation ρ hpos hneg) (R.path 0) : ℂ) ∧
      gradingOp (stateOfChargeSeparation ρ hpos hneg)
          (R.path (Fin.last R.m)) (R.path (Fin.last R.m))
        = (sectorSign (stateOfChargeSeparation ρ hpos hneg)
            (R.path (Fin.last R.m)) : ℂ) := by
  have hA : chargeSign ρ (stateOfChargeSeparation ρ hpos hneg).pointA = 1 := by
    have h1 := stateOfChargeSeparation_sector_pointA ρ hpos hneg
    have h2 := stateOfChargeSeparation_sectorOf ρ hpos hneg
    rw [h2] at h1
    exact h1
  have hB : chargeSign ρ (stateOfChargeSeparation ρ hpos hneg).pointB = -1 := by
    have h1 := stateOfChargeSeparation_sector_pointB ρ hpos hneg
    have h2 := stateOfChargeSeparation_sectorOf ρ hpos hneg
    rw [h2] at h1
    exact h1
  have hSA : sectorSign (stateOfChargeSeparation ρ hpos hneg)
      (stateOfChargeSeparation ρ hpos hneg).pointA = 1 := by
    have h := weld_sectorSign_pointA ρ hpos hneg
    rw [hA] at h
    norm_num at h
    exact h
  have hSB : sectorSign (stateOfChargeSeparation ρ hpos hneg)
      (stateOfChargeSeparation ρ hpos hneg).pointB = -1 := by
    have h := weld_sectorSign_pointB ρ hpos hneg
    rw [hB] at h
    norm_num at h
    exact h
  have hsign : (sectorSign (stateOfChargeSeparation ρ hpos hneg) (R.path 0) = 1 ∧
        sectorSign (stateOfChargeSeparation ρ hpos hneg)
          (R.path (Fin.last R.m)) = -1) ∨
      (sectorSign (stateOfChargeSeparation ρ hpos hneg) (R.path 0) = -1 ∧
        sectorSign (stateOfChargeSeparation ρ hpos hneg)
          (R.path (Fin.last R.m)) = 1) := by
    rcases R.endpoints with ⟨h0, hL⟩ | ⟨h0, hL⟩
    · left
      exact ⟨by rw [h0]; exact hSA, by rw [hL]; exact hSB⟩
    · right
      exact ⟨by rw [h0]; exact hSB, by rw [hL]; exact hSA⟩
  refine ⟨hsign, ?_, ?_⟩
  · show gradingOp (stateOfChargeSeparation ρ hpos hneg) (R.path 0) (R.path 0)
        = (sectorSign (stateOfChargeSeparation ρ hpos hneg) (R.path 0) : ℂ)
    exact Matrix.diagonal_apply_eq _ _
  · show gradingOp (stateOfChargeSeparation ρ hpos hneg)
        (R.path (Fin.last R.m)) (R.path (Fin.last R.m))
        = (sectorSign (stateOfChargeSeparation ρ hpos hneg)
            (R.path (Fin.last R.m)) : ℂ)
    exact Matrix.diagonal_apply_eq _ _

/-- **The assembling verdict for F4b.** All four conjuncts
together: endpoint agreement, total agreement, pair-restricted
grading transport, and reversal symmetry (endpoint swap + total
unchanged), for one supplied `FluxTubeRealization` at one seat.
Nothing more is claimed: **K-TST-STRING is not discharged** by this
verdict; no rope identification, no continuum filament identity, no
dynamics, no gravity is decided. The words "TST flux tube" apply to
this seat only as CANDIDATE, only where a realization exists. -/
theorem fluxTubeDerivedStringWeld_verdict (τ eMinus ePlus : ℝ) :
    ((chargeSign ρ (R.path 0) = 1 ∧ chargeSign ρ (R.path (Fin.last R.m)) = -1) ∨
        (chargeSign ρ (R.path 0) = -1 ∧ chargeSign ρ (R.path (Fin.last R.m)) = 1)) ∧
      tubeTotal eMinus ePlus (fun _ : Fin R.m => τ)
        = eMinus + ePlus + ∑ e ∈ chargeInterface w ρ, τ ∧
      ((sectorSign (stateOfChargeSeparation ρ hpos hneg) (R.path 0) = 1 ∧
          sectorSign (stateOfChargeSeparation ρ hpos hneg)
            (R.path (Fin.last R.m)) = -1) ∨
        (sectorSign (stateOfChargeSeparation ρ hpos hneg) (R.path 0) = -1 ∧
          sectorSign (stateOfChargeSeparation ρ hpos hneg)
            (R.path (Fin.last R.m)) = 1)) ∧
      (fluxTubeReversedPath R.path 0 = R.path (Fin.last R.m) ∧
        fluxTubeReversedPath R.path (Fin.last R.m) = R.path 0) := by
  refine ⟨fluxTubeWeld_endpoint_agreement w ρ R, ?_, ?_, ?_⟩
  · exact fluxTubeWeld_total_agreement w ρ R τ eMinus ePlus
  · exact (fluxTubeWeld_grading_transport w ρ hpos hneg R).1
  · exact fluxTubeWeld_reversal_endpoints R.path

end WeldGrading

end ThetLogos
