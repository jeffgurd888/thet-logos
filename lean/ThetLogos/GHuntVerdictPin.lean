import Mathlib.Tactic
import ThetLogos.GHuntPin
import ThetLogos.GHuntScalePin
import ThetLogos.GHuntA2Pin

/-!
# GHuntVerdictPin — G-3, the verdict card of the Dial 2 hunt

Scope of record: `~/workspace/your_files/dial2-g-hunt-scope-2026-11-23.md`
(G-3). Registration pin: `ThetLogos.GHuntPin` (G-0);
scale-freedom: `ThetLogos.GHuntScalePin` (G-1); the a₂
coefficient at citation grade: `ThetLogos.GHuntA2Pin`
(G-2). This is the hunt's closing card. Lane-grade bank
only; the census of record is not moved by this brick.
NO CLAIM. Dial 2 = 0 before this hunt and 0 after it.
Working module name only — final naming is Zero's hand.

## The verdict, per seat

- **Poisson seat — NONE, proved (G-1).** The conductance
  is the weight function itself, and the Laplacian scales
  with it (`ghunt_laplacianOp_scaling`): the seat's theory
  at `c • w` is its theory at `w`, rescaled. No coupling
  exists in the seat to force. K-GHUNT-INPUT fired in
  proved form here.
- **Newton seat — NONE, proved (G-1).** The total energy
  is homogeneous of degree 1 in `G`
  (`ghunt_totalU_scaling`, with its sign law): every
  theorem at `G` holds verbatim at `cG` for `c > 0`. `G`
  is a free positive input of the seat, not a derived
  number. K-GHUNT-INPUT fired in proved form here.
- **Shadow seat — NONE (G-0's audit, fenced).** The
  shadow's weights are unit weights chosen by definition;
  the shadow line's own fences (K-SHADOW-IDENTITY and
  kin) stand untouched, and this hunt neither feeds nor
  borrows its seats.
- **The a₂ coefficient — forced, graded IMPORTED (G-2).**
  The one forced number at a gravity-shaped seat,
  `160/3` inside `a2GravCoeff`, is forced relative to the
  stated Gilkey form and graded imported-not-derived per
  GR-POSE (K-GHUNT-IMPORT). It is an expansion
  coefficient multiplying an input curvature, not a
  coupling.
- **The remaining forced ratios — forced, not
  couplings.** The Poisson factor `2` is a bookkeeping
  factor of the ordered double sum; the statistics fork
  `2` couples two Gibbs readings at a thermal seat and by
  its own fence delivers nothing to the Einstein slot.

`ghunt_verdict_card` states these verdicts as one
theorem, citing the proved bricks (K-GHUNT-DUP: cited,
never re-proved).

## The brick that could move Dial 2 — named exactly

**A proved forced ratio, in a gravity seat, with no
input mass, scale, or cutoff in its ancestry.** Nothing
less moves Dial 2; nothing in this hunt is that brick.
Its registry shadow is registered here as
`ghuntDialTwoMoverForm`: a seat graded forced
(`forcedImported` is the registry's only forced grade)
other than the a₂ coefficient seat — any genuine mover
would have to appear first in exactly that shape, and
then face the ancestry audit (K-GHUNT-SCALE) at its own
drafting. `ghunt_verdict_no_mover` proves the shadow
empty over the audited registry: the a₂ seat is the only
forced seat, and it is imported. **None was found.**
Anything beyond this hunt toward that brick is FRONTIER.

## Fences

NO CLAIM. Dials 0/4; Dial 2 = 0 under every outcome,
including this card's total success at lane grade — the
dial moves only at a parent integration on a proved
mover, and there is none. No brick of this hunt states,
values, or approximates G, κ, or any constant of nature.
No continuum statement. The hunt closes as a proved
NONE at the field-equation seats, one imported
coefficient at the expansion seat, and the mover brick
named and unfound.
-/

namespace ThetLogos

/-- **The hunt's verdict card.** One theorem citing the
proved bricks: the Poisson and Newton seats are
scale-free (G-1's theorems, cited — K-GHUNT-DUP); the
Poisson factor `2` is bookkeeping and the statistics
fork `2` is a thermal-seat ratio (G-0's frozen grades);
the a₂ coefficient stands graded imported-not-derived
(G-2's citation of the frozen grade). -/
theorem ghunt_verdict_card :
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
        (w : V → V → ℝ) (F : V → ℝ) (c : ℝ) (i : V),
        laplacianOp (fun i j => c * w i j) F i
          = c * laplacianOp w F i) ∧
    (∀ {n : ℕ} (G c : ℚ) (m x : Fin n → ℚ),
        NewtonSeatPin.totalU (c * G) m x
          = c * NewtonSeatPin.totalU G m x) ∧
    ghuntRatioGrade GHuntForcedRatio.poissonFactor2
      = GHuntRatioGrade.bookkeepingFactor ∧
    ghuntRatioGrade GHuntForcedRatio.statisticsFork2
      = GHuntRatioGrade.thermalSeatNotGravity ∧
    (ghuntSeatStatus GHuntSeat.a2Coefficient
        = GHuntSeatStatus.forcedImported ∧
      ghuntRatioGrade GHuntForcedRatio.a2Ratio
        = GHuntRatioGrade.expansionCoefficientImported) :=
  ⟨ghunt_laplacianOp_scaling, ghunt_totalU_scaling, rfl, rfl,
    ghunt_a2_grade⟩

/-- **The mover brick, as a registered form.** The
registry shadow of the one brick that could move Dial 2
— a proved forced ratio, in a gravity seat, with no
input mass, scale, or cutoff in its ancestry: a seat
graded forced other than the a₂ coefficient seat. (The
ancestry clause itself is the scope's K-GHUNT-SCALE
discipline, applied at that brick's drafting; the
registry carries the seat shape.) -/
def ghuntDialTwoMoverForm : Prop :=
  ∃ s : GHuntSeat,
    ghuntSeatStatus s = GHuntSeatStatus.forcedImported ∧
      s ≠ GHuntSeat.a2Coefficient

/-- **No mover in the audited registry.** The a₂
coefficient seat is the ONLY seat graded forced, and it
is graded imported (G-2). The mover brick's registry
shadow is empty: over every seat the hunt audited, there
is no forced seat beyond the imported one. The hunt's
NONE, stated as a theorem. -/
theorem ghunt_verdict_no_mover : ¬ ghuntDialTwoMoverForm := by
  rintro ⟨s, hs, hne⟩
  apply hne
  cases s
  · rfl
  all_goals simp [ghuntSeatStatus] at hs

end ThetLogos
