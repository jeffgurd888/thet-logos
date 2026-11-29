import Mathlib.Tactic
import ThetLogos.ThreeRoutesPin
import ThetLogos.EntropyArrowPin
import ThetLogos.ThreeRoutesBrick1

/-!
# ThetLogos.RouteFreeTestBrick — K-ROUTE-FREE, tested (bench program phase 3, brick A)

Working label only — naming is Zero's hand. Test brick for the
one carried-forward silence of the Three Routes line, fired
under Zero's bench program ("do all of them", 2026-11-28),
phase 3. Lane-grade bank only; the census of record is not
moved by this brick. NO CLAIM; T5 charter; dials 0/4.

## The kill, quoted verbatim from its registration

**K-ROUTE-FREE** (`ThetLogos.ThreeRoutesPin`, pre-registered
on the pin's face): "a route reaches a configuration whose
entropy bill no component pays (total nedEntropy decreases
along a reachability) — a perpetual-motion costume; also
wounds the Entropy-Arrow line, reported jointly."

The statement it is armed against is `noFreeRoute`: for a
sphere seat `R`, no route — standing, step, or jump — arrives
at a configuration of lower `nedEntropy` than it started
from. Its step arm IS the Entropy-Arrow conjecture on this
seat (`routeStep` is `arrowHistory`, so that arm is
`arrowNoBackwardReturn` verbatim — the shared ground is named
on the pin's face, unsoftened).

## The exact statement tested

`noFreeRoute freeRouteSeat`, on the derived sphere seat over
the Fin 3 cycle seat `freeSeatFinThree` (charge `![1, -1, 0]`,
exchange swapping 0 and 1 and fixing 2), tested through its
STEP arm: the one-step condensation history
`![1/2, 1/2, 0] → ![2, 2, 0]`. The condensation is
exch-invariant and charge-preserving (charge 0 on both
sides), hence a legal `arrowStep`; its entropy falls from
`log 2` to `-4 * log 2`. This is the Fin 3 form of the ground
on which K-ARROW already fired at census grade (the Fin 2
condensation `![1/2, 1/2] → ![2, 2]`, `EntropyArrowBrick1`):
condensation as pinned is entropy-blind downward, on the
route seat exactly as on the arrow seat. **The firing is
therefore reported JOINTLY, as the registration prescribes:
K-ROUTE-FREE fires, and the wound is the Entropy-Arrow
line's shared ground — no new wound, the same one, now
carried on the route seat as well.**

A kill firing is a successful outcome: the perpetual-motion
reading of the routes is dead at the finite level, at proof
rank, on the seat named here.
-/

namespace ThetLogos

/-- **The Fin 3 cycle seat of the test.** Charge
`![1, -1, 0]`, distant component `{0}`, exchange swapping
0 and 1 and fixing 2 — the Fin 3 analogue of the
Entropy-Arrow line's `arrowSeatFinTwo`. -/
def freeSeatFinThree : CycleSeat (Fin 3) :=
  { charge := ![1, -1, 0], distant := {0}, exch := ![1, 0, 2] }

/-- **The derived sphere seat of the test**: the canonical
derived seat (`RouteSphereSeat.ofGibbs`) over
`freeSeatFinThree`, flat landscape, `beta = 1`. Its
`routeStep` is `arrowHistory freeSeatFinThree`. -/
def freeRouteSeat : RouteSphereSeat :=
  RouteSphereSeat.ofGibbs freeSeatFinThree {0} (fun _ => 0) 1

/-- **The free route's path.** A one-step condensation
history on `freeSeatFinThree` from `![1/2, 1/2, 0]` to
`![2, 2, 0]`: the endpoint is exch-invariant (its first two
weights agree) and charge-preserving (charge `0` on both
sides), so the step is a legal condensation. -/
noncomputable def free_lower_path :
    ArrowPath freeSeatFinThree ![1 / 2, 1 / 2, 0] ![2, 2, 0] := by
  refine ⟨1, fun n => if n = 0 then ![1 / 2, 1 / 2, 0] else ![2, 2, 0],
    rfl, rfl, ?_⟩
  intro k hk
  interval_cases k
  show arrowStep freeSeatFinThree ![1 / 2, 1 / 2, 0] ![2, 2, 0]
  right
  constructor
  · funext i
    fin_cases i <;> simp [freeSeatFinThree]
  · norm_num [nedCharge, freeSeatFinThree, Fin.sum_univ_three]

/-- **The entropy bill nobody pays.** The entropy of
`![2, 2, 0]` is `-4 * log 2`, strictly below the entropy
`log 2` of `![1/2, 1/2, 0]`. -/
theorem free_lower_entropy :
    nedEntropy ![2, 2, 0] < nedEntropy ![1 / 2, 1 / 2, 0] := by
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
  have e1 : nedEntropy ![2, 2, 0] = -4 * Real.log 2 := by
    have e : nedEntropy ![2, 2, 0]
        = -(2 * Real.log 2 + 2 * Real.log 2 + 0 * Real.log 0) := by
      simp [nedEntropy, gibbsEntropy, Fin.sum_univ_three]
    rw [e]
    ring
  have e2 : nedEntropy ![1 / 2, 1 / 2, 0] = Real.log 2 := by
    have e : nedEntropy ![1 / 2, 1 / 2, 0]
        = -(1 / 2 * Real.log (1 / 2)
          + 1 / 2 * Real.log (1 / 2) + 0 * Real.log 0) := by
      simp [nedEntropy, gibbsEntropy, Fin.sum_univ_three]
    rw [e, hlog]
    ring
  rw [e1, e2]
  linarith

/-- **K-ROUTE-FREE FIRES.** `noFreeRoute` is false on
`freeRouteSeat`: its step arm fails on the one-step
condensation history `free_lower_path`, whose entropy bill
(`free_lower_entropy`) no component pays. Reported jointly
with the Entropy-Arrow line, as the kill's registration
prescribes — the step arm is `arrowNoBackwardReturn`
verbatim, and this is the same ground on which K-ARROW
fired at census grade. -/
theorem route_free_kill : ¬ noFreeRoute freeRouteSeat := by
  intro h
  have hle := h.2.1 ![1 / 2, 1 / 2, 0] ![2, 2, 0] ⟨free_lower_path⟩
  exact (not_lt_of_ge hle) free_lower_entropy

end ThetLogos
