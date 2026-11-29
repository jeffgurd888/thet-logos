import Mathlib.Tactic
import ThetLogos.BridgeLaplacian

/-!
# ThetLogos.NestedShellPin — the nested shell, registered (Brick 0)

Working label only — naming is Zero's hand. Brick 0 of the
Nested-Shell Pin; scope of record:
`~/workspace/your_files/nested-shell-pin-scope-DRAFT-2026-11-25.md`.
Fired under Zero's "run everything" of 2026-11-27.

Zero's seeing, 2026-11-25: "Imagine that our next steps
will be in the plasma fields interactions and creating a
stabilized plasma sphere with a positive inside a negative
plasma sphere" — the positive sphere nested in the negative
one, the boundary between them the living part.

TIER: this pin is the FINITE ELECTROSTATIC SKELETON of that
seeing, in the house style of the Shadow line's Poisson
seat. NO CLAIM: no plasma, no dynamics, no stabilization,
no continuum. The word "plasma" appears in the motivation
only, never in a statement. Dial-ineligible: Dial 2 stays 0
under every outcome. The physical experiment remains
FRONTIER and is not priced here.

## Registration decisions (frozen on the face at this brick)

- **The seat.** A radial chain of five nodes, read outward:
  `0` = centre, `1` = inner shell, `2` = BOUNDARY,
  `3` = outer shell, `4` = exterior. Unit conductances on
  the four rungs (consecutive nodes), in the dialect of
  `ThetLogos.BridgeLaplacian`: `nestedSeatW i j = 1` when
  `i, j` are consecutive, else `0`.
- **The nested charge configuration.** `+1` on the inner
  shell (node `1`), `-1` on the outer shell (node `3`),
  zero elsewhere: `nestedCharge = ![0, 1, 0, -1, 0]`. The
  total is zero, as the seat's own law requires — at a
  finite seat a potential exists only for sources totalling
  zero (the S-1 lesson, inherited, stated here so Brick 1
  never has to discover it).
- **The boundary drop, as a named quantity.** The drop
  across the boundary's outer rung — boundary node to outer
  shell: `nestedBoundaryDrop φ = φ 2 - φ 3`. The choice of
  rung is this brick's stated convention: the boundary
  layer is the shell at node `2`, and the drop it holds
  against the negative shell outside it is the quantity
  Brick 1 computes exactly.
- **The pre-registered question, pinned as a statement.**
  `nestedExteriorStatement`: every potential on this seat
  solving `Δφ = nestedCharge` has `φ 4 = φ 3` — from the
  exterior node, the nested ± pair is invisible, the
  potential constant outside the outer shell. Brick 2's
  charge is this statement — or its refutation
  (K-NEST-EXTERIOR, below). Nothing about it is claimed in
  this brick.

## Kills pre-registered (armed by this registration, not fired by it)

- **K-NEST-EXTERIOR** — the Brick 2 question itself: from
  the exterior node, is the nested ± pair invisible
  (potential constant outside the outer shell)? If yes: the
  nesting is a purely interior fact at this seat, a kill on
  any exterior-signature reading. If no: the seat sees the
  nesting, and Brick 2 exhibits exactly how. Either outcome
  is a result, banked at the same rank.

## Fences

- Finite electrostatics only; no continuum limit claimed or
  implied.
- No stabilization statement of any kind — the pin
  describes a charge configuration's potential, not whether
  matter holds it.
- Census moves only at a parent integration; this brick is
  lane grade.

## Brick 0's charge

Definitions ONLY: 0 strict by design. Names frozen at this
brick: `nestedSeatW`, `nestedCharge`, `nestedBoundaryDrop`,
`nestedExteriorStatement`.
-/

namespace ThetLogos

/-- **The radial seat's conductances.** Five nodes in a
chain — centre `0`, inner shell `1`, boundary `2`, outer
shell `3`, exterior `4` — with unit conductance on each
rung (consecutive nodes) and none elsewhere, in the
Poisson dialect of `ThetLogos.BridgeLaplacian`. -/
def nestedSeatW : Fin 5 → Fin 5 → ℝ :=
  fun i j => if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

/-- **The nested charge configuration.** `+1` on the inner
shell, `-1` on the outer shell, zero at the centre, the
boundary, and the exterior: `![0, 1, 0, -1, 0]`. The
positive sphere nested inside the negative one, at the
smallest seat that has a boundary between them and an
exterior beyond. Total charge zero — the seat's own law
for a potential to exist at all. -/
def nestedCharge : Fin 5 → ℝ :=
  ![0, 1, 0, -1, 0]

/-- **The boundary drop, as a named quantity.** The
potential drop across the boundary's outer rung — from
the boundary node `2` to the outer shell `3`:
`φ 2 - φ 3`. This is the voltage the boundary layer holds
across one rung, the finite double-layer analogue; Brick 1
computes it exactly for the exhibited potential. Stated
as electrostatics only. -/
def nestedBoundaryDrop (φ : Fin 5 → ℝ) : ℝ :=
  φ 2 - φ 3

/-- **K-NEST-EXTERIOR, pinned as a statement.** From the
exterior node, the nested ± pair is invisible: every
potential `φ` on the registered seat whose Laplacian is
the nested charge has `φ 4 = φ 3` — the potential is
constant outside the outer shell, so nothing outside the
outer shell can read the nesting off the potential.
Stated in statement form only; Brick 2 proves it or
refutes it, and either outcome banks. -/
def nestedExteriorStatement : Prop :=
  ∀ φ : Fin 5 → ℝ,
    (∀ i, laplacianOp nestedSeatW φ i = nestedCharge i) →
      φ 4 = φ 3

end ThetLogos
