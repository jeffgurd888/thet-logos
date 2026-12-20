import ThetLogos.TorsionResponseSeatPin
import ThetLogos.FiniteGaugePlaquetteSeatPin
import ThetLogos.GaugeTorusSeatPin

/-!
# CurvatureResponseSeatPin — TST-02 EC-3: the finite curvature
response of the ternary seat

**NO CLAIM. Dials 1/4, moved 0. Zero sorry. The strict census
moves only at parent integration. This file is built in an
isolated worktree on top of EC-1 (`TernaryTetSeatPin`) and
EC-2 (`TorsionResponseSeatPin`); it is not integrated.**

## The ruling this brick builds under

Zero, 2026-12-19 22:38 EST: "Rule it: the pair is the source,
Einstein–Cartan first." His seeing chain, same evening: the
pair, seen as an adjoint ternary, creates the torsion — then
"curvature". His ruling on the gated chair question, 22:43
EST, sharpened the naming gate for this brick: EC-3 earns the
name **curvature** ONLY over a closed 2-cell / edge product
with non-trivial path dependence — a holonomy shadow. A
relabeled commutator or a single bracket value does NOT earn
the name; that is exactly what K-EC-COSTUME exists to kill.
Scope of record: `seeing-scope-tst-02-ec-shadow-2026-12-19.md`.
The price for EC-3, from that scope: a holonomy defect around
a finite plaquette built from the ternary, standing on ledger
430's plaquette seat and 431's Bianchi shadow; theorems owed:
the defect is a function of the same ternary data; a
Bianchi-type identity holds at the seat; torsion and
curvature responses together exhaust the seat's response
budget (nothing left over, nothing double-counted).

## The seat's connection data — stated exactly

The connection data of this seat is **the ternary bracket
itself** — the same data EC-2's torsion response is built
from. An **edge transport** is one pass through the bracket
with the edge's pair state in the left outer slot and the
identity state in the right outer slot:
`curvEdge W = [emb W, M, emb 1]`. By EC-1's
`ternaryTet_pairEmb` its closed form is `W ⊗ₖ σ₃`
(`curvEdge_eq`): one pass through the Tet channel. The cell
is ledger 430's square, with 430's orientation and link
naming: bottom `b : (0,0) → (1,0)`, right `r : (1,0) → (1,1)`,
top `t : (0,1) → (1,1)`, left `l : (0,0) → (0,1)`, each link
carrying a pair state. The two path transports from `(0,0)`
to `(1,1)` are the ordered products of edge transports along
the two routes around the cell, and the **curvature
response** is their discrepancy — the holonomy defect of the
closed loop, in the same shape as 430's flux (a signed loop
sum, there additive: `bot + rgt - top - lft`; here the
difference of the two ordered path products).

## Why the name is earned at this seat — the proved properties

The word "curvature" is used in this file under the ruling's
naming gate, and it is earned by the following properties,
every one of them a kernel-checked theorem below — the name
follows the proofs, per K-EC-COSTUME:

1. **Loop content by construction.** The response is defined
   as a difference of transports around a closed 2-cell —
   not a single bracket value, and not a commutator: at a
   general cell its closed form is
   `pairEmb (r * b - t * l)` (`curvResp_eq`), the two path
   products of *four distinct edge states*; a commutator is
   the two orders of one pair, and no single bracket value
   is a loop quantity at all.
2. **Non-trivial path dependence, proved.** The two path
   transports around the pair's own cell differ
   (`curvPath_generators_ne`: `pairEmb (A† * A)` against
   `pairEmb (A * A†)`, and `A† * A ≠ A * A†` by entry), and
   swapping the two forward edges changes the transport
   (`curvPathBR_swap_ne`). This is exactly the ordering
   content ledger 430's additive seat proves it cannot see —
   its own theorem `fgpFlux_swap_bot_rgt` is the blindness,
   printed on its face. This seat sees it.
3. **A function of the ternary data, and nothing else.**
   Every edge transport is a bracket value; two passes
   through the Tet channel close back into the pair channel
   because `σ₃² = 1` (EC-1's `pairSigma3_sq`), so the defect
   is exactly `pairEmb (r * b - t * l)` — the loop read in
   the pair algebra. No geometric input enters any
   definition here beyond the bracket and the cell.
4. **Vanishing, characterized completely.**
   `curvResp_eq_zero_iff`: the defect is zero **iff the two
   path products agree** in the pair algebra,
   `r * b = t * l`. Stated honestly: this is path agreement,
   NOT pairwise commutation of the edges — agreement can
   hold without it, and the iff says exactly what is true.
5. **A Bianchi-type identity: gluing.** Glue a second cell
   to the right of the first along a shared edge (state
   `r`, the first cell's right edge and the second cell's
   left edge). The `1 × 2` rectangle's defect is the sum of
   the two cell defects, each transported along one boundary
   edge through the Tet channel (`curvRect_gluing`):
   `rect = D₂ * curvEdge b₁ + curvEdge t₂ * D₁`. The shared
   edge cancels between the two terms — telescoping, the
   discrete Stokes content — the nonabelian form of 430's
   `fgpFlux_two_plaquette` gluing and of 431's closed-surface
   telescoping (`gtpTotalFlux_vanishes`). No continuum
   Bianchi identity `D F = 0` is claimed; this gluing
   identity is the finite shadow, as 431's total-vanishing
   is the abelian one.
6. **Exhibited, nonzero.** At the pair's own cell the defect
   is the charge itself, read in the pair channel:
   `curvResp A A† A A† = - pairEmb (4 • σ₃) ≠ 0`
   (`curvResp_pair_generators`,
   `curvResp_pair_generators_ne`).

## The response budget — the price's "exhaust" clause, discharged at the pair cell

At the **pair cell** — the cell whose edges are one source
pair read around the loop, `(X, Z, X, Z)` — the defect is
the EC-2 source density itself, in the pair channel:
`curvResp X Z X Z = - pairEmb (torsionSource X Z)`
(`curvResp_pairCell`). EC-2's torsion response at the same
source is that same density in the Tet channel,
`torsionSource X Z ⊗ₖ σ₃`. The two responses are the one
source in the seat's two channels, and the channels are
disjoint: the defect always lies **in** `pairSpan`
(`curvResp_mem_pairSpan`), while the torsion response lies
**outside** it whenever the source is nonzero (EC-2's
`torsionResp_not_mem_pairSpan`) — nothing double-counted.
And nothing is left over at the pair cell: the two responses
vanish together (`curvResp_pairCell_torsion_vanish_together`,
both being EC-2's source-vanishing iff), and the defect
determines the source (`curvResp_pairCell_determines_source`,
by `pairEmb_injective`), as the torsion response does by its
own iff. Stated plainly, as a design decision of this brick:
the general cell carries **four** edge states of data, and
the budget statement above is proved at the pair cell, where
"the seat's response to one source" is a well-posed notion;
the general cell's defect is exactly the priced function of
its four edge states (`curvResp_eq`) and of nothing else.

## The dependency on ledgers 430/431 — exact, for EC-4

This brick stands on 430/431 for **forms**, and imports both
files so the dependency stands in the import graph:

* from **430** (`FiniteGaugePlaquetteSeatPin`): the cell's
  orientation and link naming, and the flux's *shape* — a
  signed sum around a closed loop, here realized as the
  difference of the two ordered path products; and the
  two-plaquette gluing *shape* (`fgpFlux_two_plaquette`).
* from **431** (`GaugeTorusSeatPin`): the Bianchi shadow's
  *shape* — telescoping cancellation of shared links, there
  the closed-surface total-vanishing.

What does NOT pass from 430/431 into this brick: their
`ℝ`-valued link data. No definition here takes a 430/431
link, flux, or gauge potential as an input; every edge
transport is a bracket value on EC-1's carrier. Whether
430/431's connection data can be **encoded inside the
ternary's evaluation map** is EC-4's weld question
(K-EC-EMERGE), and this brick does NOT settle it — it states
the dependency so the weld inherits it clean.

## Honest limitations, on the face

* **No inverse-based holonomy.** A group-valued loop product
  `l⁻¹ t⁻¹ r b` would need invertible edge transports; this
  seat's edge states include the pair's nilpotent generators
  (`A² = 0`), which have no inverse. The seat's loop object
  is the two-path defect — the multiplicative analogue of
  430's additive flux, which is likewise a signed sum and
  not a ratio. An invertible-edge holonomy seat is a
  different seat, not built here.
* **Vanishing is path agreement**, `r * b = t * l` — not
  pairwise edge commutation (see property 4).
* **The budget clause is discharged at the pair cell** in
  the form stated above; the general cell is four edge
  states, and this file does not pretend otherwise.

## Pre-registered kills — tested, outcomes on the face

* **K-EC-COSTUME — curvature in name only.** Fires if the
  response is a relabeled commutator or a single bracket
  value, with no genuine loop/path content. TESTED, DOES
  NOT FIRE: the response is *defined* as the discrepancy of
  two ordered path transports around a closed 2-cell built
  from bracket-valued edges; path dependence is proved, not
  asserted (`curvPath_generators_ne`, `curvPathBR_swap_ne`
  — the second being the exact point where 430's seat is
  proved blind); and the gluing identity (`curvRect_gluing`)
  holds, a rectangle-level statement no bare commutator
  seat carries. The one place a commutator *appears* is the
  pair cell, where the defect provably equals the negative
  embedded source — disclosed above as the budget theorem,
  with the general cell (four edge states, `r * b - t * l`)
  as the primary object.
* **K-EC-TERNARY — standing.** Nothing here reintroduces
  σ₃-of-the-pair as a third slot. The σ₃ in every closed
  form is the ternary channel's own factor, delivered by
  EC-1's `ternaryTet_pairEmb` through the bracket; the
  mediator is EC-1's, already seated.
* **K-EC-SEC — standing.** Nothing in this file derives a
  stress-energy tensor or `ρ + 3p < 0`. Both remain FRONTIER.

## The fork this brick does NOT touch

Chair question 3 — whether the torsion response vanishes
exactly at detailed balance (ledger 443's hinge), or stands
as an independent response — is **Zero's, and it is NOT
decided here**. The pair-cell joint vanishing proved below
is with EC-2's source density, not with 443's hinge; this
file proves and disproves no relation to ledger 443.

## The fence, on its face — what this seat stands on

Finite seat only: EC-1's 4×4 joint carrier over `ℂ`, explicit
matrices, one square cell and one glued rectangle of
bracket-valued edges. The Einstein–Cartan background
(curvature as holonomy of a connection; the Bianchi identity)
is **cited physics, Register 2** — context for the naming
gate, not a result of this file. Ledgers 430/431 are in-tree
proved bricks, cited as ground for the forms named above.
No continuum connection, no tetrad, **no Riemann tensor
claim, no Cartan structure equations, no Einstein–Cartan
field equations**, no `T_μν`, no SEC. The response seated
here is the finite holonomy-defect shadow of curvature at
this one seat, under the proved properties listed above —
and nothing more is claimed. NO CLAIM.
-/

namespace ThetLogos

open Matrix
open scoped Kronecker

/-- **The pair embedding preserves negation** (a helper for
the closed forms below; EC-1 seated the additive, scalar,
subtractive, and multiplicative faces of the embedding). -/
theorem pairEmb_neg (X : Matrix (Fin 2) (Fin 2) ℂ) :
    pairEmb (-X) = - pairEmb X := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [pairEmb]

/-- **The pair embedding is injective:** the pair state is
recoverable from its embedded operator, by reading the
`(·, 0)|(·, 0)` context entries, where the context factor
contributes a factor `1`. -/
theorem pairEmb_injective : Function.Injective pairEmb := by
  intro X Y h
  ext a b
  have h1 := congrFun (congrFun h (a, 0)) (b, 0)
  simpa [pairEmb] using h1

/-- The embedded operator vanishes iff the pair state does —
the zero case of `pairEmb_injective`, in the iff form the
vanishing characterizations below consume. -/
theorem pairEmb_eq_zero_iff {X : Matrix (Fin 2) (Fin 2) ℂ} :
    pairEmb X = 0 ↔ X = 0 := by
  constructor
  · intro h
    ext a b
    have h1 := congrFun (congrFun h (a, 0)) (b, 0)
    simpa [pairEmb] using h1
  · intro h
    rw [h]
    ext ⟨i, k⟩ ⟨j, l⟩
    simp [pairEmb]

/-- Kronecker multiplication distributes over a subtraction
in the left factor (entry-level; the right-factor companion
of Mathlib's `Matrix.add_kronecker`, in the subtraction form
this brick's closed forms consume). -/
theorem tetKroneckerSub (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Matrix.sub_apply, sub_mul]

/-- **The pair's generators do not commute:** `A† * A ≠
A * A†` — the ordering fact every path-dependence theorem
below stands on (by entry: the `(0,0)` entries are `0` and
`4`). -/
theorem pairAdag_mul_pairA_ne :
    pairAdag * pairA ≠ pairA * pairAdag := by
  intro h
  have h3 := congrFun (congrFun h (0 : Fin 2)) (0 : Fin 2)
  simp [pairA, pairAdag, Matrix.mul_apply, Fin.sum_univ_two] at h3

/-- **Edge transport:** one pass through the ternary bracket
with the edge's pair state in the left outer slot and the
identity state in the right outer slot,
`curvEdge W = [emb W, M, emb 1]`. This is the seat's
connection data: an edge is traversed by passing once
through the Tet channel. (A stated choice of this seat: the
edge state rides the left slot.) -/
def curvEdge (W : Matrix (Fin 2) (Fin 2) ℂ) : TetCarrier :=
  ternaryTet (pairEmb W) (pairEmb 1)

/-- **The edge transport's closed form:** one bracket pass is
the pair state carried into the ternary's σ₃ channel,
`W ⊗ₖ σ₃` — EC-1's `ternaryTet_pairEmb` at the identity. -/
theorem curvEdge_eq (W : Matrix (Fin 2) (Fin 2) ℂ) :
    curvEdge W = W ⊗ₖ pairSigma3 := by
  rw [curvEdge, ternaryTet_pairEmb, mul_one]

/-- **Path transport, bottom-then-right:** the ordered
product of edge transports along `(0,0) → (1,0) → (1,1)` —
the right edge's transport applied after the bottom edge's. -/
def curvPathBR (b r : Matrix (Fin 2) (Fin 2) ℂ) : TetCarrier :=
  curvEdge r * curvEdge b

/-- **Path transport, left-then-top:** the ordered product
along `(0,0) → (0,1) → (1,1)` — the top edge's transport
applied after the left edge's. -/
def curvPathLT (t l : Matrix (Fin 2) (Fin 2) ℂ) : TetCarrier :=
  curvEdge t * curvEdge l

/-- **The bottom-then-right path, closed form:** two passes
through the Tet channel close back into the pair channel
(`σ₃² = 1`), and the path transport is the embedded ordered
product of the edge states, `pairEmb (r * b)`. -/
theorem curvPathBR_eq (b r : Matrix (Fin 2) (Fin 2) ℂ) :
    curvPathBR b r = pairEmb (r * b) := by
  rw [curvPathBR, curvEdge_eq, curvEdge_eq,
    ← Matrix.mul_kronecker_mul, pairSigma3_sq]
  rfl

/-- **The left-then-top path, closed form:**
`pairEmb (t * l)`, by the same channel closing. -/
theorem curvPathLT_eq (t l : Matrix (Fin 2) (Fin 2) ℂ) :
    curvPathLT t l = pairEmb (t * l) := by
  rw [curvPathLT, curvEdge_eq, curvEdge_eq,
    ← Matrix.mul_kronecker_mul, pairSigma3_sq]
  rfl

/-- **The curvature response of the cell:** the holonomy
defect — the discrepancy of the two path transports around
the closed 2-cell, bottom-then-right against left-then-top.
Ledger 430's flux is this loop read additively
(`bot + rgt - top - lft`); here the loop is read in the
seat's ordered operator products, where the reading can see
path order. -/
def curvResp (b r t l : Matrix (Fin 2) (Fin 2) ℂ) : TetCarrier :=
  curvPathBR b r - curvPathLT t l

/-- **The defect's closed form:** the response is exactly
`pairEmb (r * b - t * l)` — the difference of the two path
products in the pair algebra, and a function of the four
edge states (through the bracket) and of nothing else. -/
theorem curvResp_eq (b r t l : Matrix (Fin 2) (Fin 2) ℂ) :
    curvResp b r t l = pairEmb (r * b - t * l) := by
  rw [curvResp, curvPathBR_eq, curvPathLT_eq, ← pairEmb_sub]

/-- **Vanishing, characterized completely.** The defect is
zero iff the two path products agree in the pair algebra,
`r * b = t * l`. This is path agreement — the loop closes
without discrepancy — and it is NOT pairwise commutation of
the edges: agreement of the two products is exactly what
the iff states, no more. -/
theorem curvResp_eq_zero_iff (b r t l : Matrix (Fin 2) (Fin 2) ℂ) :
    curvResp b r t l = 0 ↔ r * b = t * l := by
  rw [curvResp_eq, pairEmb_eq_zero_iff, sub_eq_zero]

/-- **Path dependence, at the generators' cell.** The two
path transports around the cell with bottom/left state `A`
and right/top state `A†` genuinely differ: the loop sees
which way around it was traversed. -/
theorem curvPath_generators_ne :
    curvPathBR pairA pairAdag ≠ curvPathLT pairA pairAdag := by
  rw [curvPathBR_eq, curvPathLT_eq]
  exact fun h => pairAdag_mul_pairA_ne (pairEmb_injective h)

/-- **Ordering sensitivity.** Swapping the two forward edges
(bottom and right) changes the path transport — the exact
path-ordering content ledger 430's additive seat is blind
to, by its own theorem `fgpFlux_swap_bot_rgt`. This seat
sees the order. -/
theorem curvPathBR_swap_ne :
    curvPathBR pairA pairAdag ≠ curvPathBR pairAdag pairA := by
  rw [curvPathBR_eq, curvPathBR_eq]
  exact fun h => pairAdag_mul_pairA_ne (pairEmb_injective h)

/-- **Orientation.** Reading the loop the other way — the
left-then-top transport against the bottom-then-right —
negates the defect, as reversing 430's loop negates its
flux (`fgpFlux_reverse_neg`). -/
theorem curvResp_reverse (b r t l : Matrix (Fin 2) (Fin 2) ℂ) :
    curvPathLT t l - curvPathBR b r = - curvResp b r t l := by
  rw [curvResp, neg_sub]

/-- **The defect at the pair cell.** When the cell's edges
are one source pair read around the loop — bottom and top
`X`, right and left `Z` — the defect is EC-2's source
density itself, embedded in the pair channel with a sign:
the loop reads the source the torsion response reads, in
the seat's other channel. -/
theorem curvResp_pairCell (X Z : Matrix (Fin 2) (Fin 2) ℂ) :
    curvResp X Z X Z = - pairEmb (torsionSource X Z) := by
  rw [curvResp_eq, torsionSource, ← pairEmb_neg, neg_sub]

/-- **Pair-cell vanishing.** At the pair cell the defect
vanishes iff EC-2's source density vanishes. -/
theorem curvResp_pairCell_eq_zero_iff
    (X Z : Matrix (Fin 2) (Fin 2) ℂ) :
    curvResp X Z X Z = 0 ↔ torsionSource X Z = 0 := by
  rw [curvResp_pairCell, neg_eq_zero, pairEmb_eq_zero_iff]

/-- **The two responses vanish together.** At the pair cell,
the curvature defect is zero iff EC-2's torsion response at
the same source is zero — both being the one source density,
read in the seat's two channels. -/
theorem curvResp_pairCell_torsion_vanish_together
    (X Z : Matrix (Fin 2) (Fin 2) ℂ) :
    curvResp X Z X Z = 0
      ↔ torsionResp (pairEmb X) (pairEmb Z) = 0 := by
  rw [curvResp_pairCell_eq_zero_iff, torsionResp_eq_zero_iff]

/-- **The defect determines the source.** At the pair cell,
equal defects give equal source densities — the pair
channel's reading of the source loses nothing, as the Tet
channel's reading (EC-2's response, by its own iff) loses
nothing. -/
theorem curvResp_pairCell_determines_source
    {X Z X' Z' : Matrix (Fin 2) (Fin 2) ℂ}
    (h : curvResp X Z X Z = curvResp X' Z' X' Z') :
    torsionSource X Z = torsionSource X' Z' := by
  rw [curvResp_pairCell, curvResp_pairCell, neg_inj] at h
  exact pairEmb_injective h

/-- **The exhibited defect at the generators.** The pair's
own cell carries the charge as its defect, in the pair
channel: `- pairEmb (4 • σ₃)`. -/
theorem curvResp_pair_generators :
    curvResp pairA pairAdag pairA pairAdag
      = - pairEmb (4 • pairSigma3) := by
  rw [curvResp_pairCell, torsionSource, pair_commutator]

/-- The exhibited defect is nonzero — the charge `4σ₃ ≠ 0`,
read through the injective embedding. -/
theorem curvResp_pair_generators_ne :
    curvResp pairA pairAdag pairA pairAdag ≠ 0 := by
  intro h
  rw [curvResp_pair_generators] at h
  have h2 : pairEmb (4 • pairSigma3) = 0 := neg_eq_zero.mp h
  rw [pairEmb_eq_zero_iff] at h2
  have h3 := congrFun (congrFun h2 (0 : Fin 2)) (0 : Fin 2)
  simp [pairSigma3] at h3

/-- **The defect lives in the pair channel.** For every
cell, the curvature response is an embedded pair operator —
it lies in `pairSpan`, the pair's binary algebra — while
EC-2's torsion response at a nonzero source lies outside
it. The seat's two responses occupy disjoint channels:
nothing is double-counted between them. -/
theorem curvResp_mem_pairSpan (b r t l : Matrix (Fin 2) (Fin 2) ℂ) :
    curvResp b r t l ∈ pairSpan := by
  rw [curvResp_eq]
  exact pairEmb_mem_pairSpan _

/-- **The rectangle defect:** the `1 × 2` rectangle of two
cells glued along the shared edge of state `r` — the first
cell `(b₁, r, t₁, l)`, the second `(b₂, r₂, t₂, r)`. Its
defect is the discrepancy of the rectangle's two diagonal
path transports: bottom-bottom-right against
left-top-top, three bracket passes each. The shared edge is
interior to the rectangle: its state (the binder `_r`)
enters the rectangle only through the gluing identity
below, not through the diagonal paths themselves. -/
def curvRect (b₁ _r t₁ l b₂ r₂ t₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    TetCarrier :=
  (curvEdge r₂ * curvEdge b₂ * curvEdge b₁)
    - (curvEdge t₂ * curvEdge t₁ * curvEdge l)

/-- **The rectangle defect's closed form:** three passes
through the Tet channel land in the σ₃ channel
(`σ₃³ = σ₃`), and the rectangle defect is the difference of
the two diagonal path products, carried on σ₃. -/
theorem curvRect_eq (b₁ r t₁ l b₂ r₂ t₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    curvRect b₁ r t₁ l b₂ r₂ t₂
      = (r₂ * b₂ * b₁ - t₂ * t₁ * l) ⊗ₖ pairSigma3 := by
  simp only [curvRect, curvEdge_eq, ← Matrix.mul_kronecker_mul,
    pairSigma3_sq, Matrix.one_mul, ← tetKroneckerSub]

/-- **The Bianchi-type identity: gluing.** The rectangle's
defect is the sum of the two cells' defects, each
transported along one boundary edge through the Tet
channel: the second cell's defect carried along the first
cell's bottom edge, plus the first cell's defect carried
along the second cell's top edge. The shared edge's state
`r` enters the two cell defects with opposite signs and
cancels between the terms — the telescoping that is 430's
`fgpFlux_two_plaquette` gluing and 431's closed-surface
vanishing, in this seat's ordered products. -/
theorem curvRect_gluing (b₁ r t₁ l b₂ r₂ t₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    curvRect b₁ r t₁ l b₂ r₂ t₂
      = curvResp b₂ r₂ t₂ r * curvEdge b₁
        + curvEdge t₂ * curvResp b₁ r t₁ l := by
  rw [curvRect_eq, curvResp_eq, curvResp_eq, curvEdge_eq,
    curvEdge_eq, pairEmb, pairEmb, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    ← Matrix.add_kronecker]
  congr 1
  noncomm_ring

/-- **The curvature response seat, assembled.** The response
is the holonomy defect of a closed 2-cell whose edges are
ternary bracket passes: its closed form is the difference
of the two ordered path products in the pair algebra; it
vanishes iff the two paths agree; the paths genuinely
differ at the generators, and swapping the forward edges
changes the transport (the ordering content 430's seat is
blind to); the gluing (Bianchi-type) identity holds across
a shared edge; at the pair cell the defect is the EC-2
source density in the pair channel, vanishing exactly when
the torsion response vanishes, exhibited at the generators
as the charge `- pairEmb (4 • σ₃) ≠ 0`; and it always lies
in the pair channel, disjoint from the torsion response's
Tet channel. The name "curvature" is carried at this seat
on exactly these proved properties — and nothing more is
claimed. -/
theorem curvatureResponseSeat_verdict :
    (∀ b r t l : Matrix (Fin 2) (Fin 2) ℂ,
        curvResp b r t l = pairEmb (r * b - t * l))
    ∧ (∀ b r t l : Matrix (Fin 2) (Fin 2) ℂ,
        curvResp b r t l = 0 ↔ r * b = t * l)
    ∧ curvPathBR pairA pairAdag ≠ curvPathLT pairA pairAdag
    ∧ curvPathBR pairA pairAdag ≠ curvPathBR pairAdag pairA
    ∧ (∀ b₁ r t₁ l b₂ r₂ t₂ : Matrix (Fin 2) (Fin 2) ℂ,
        curvRect b₁ r t₁ l b₂ r₂ t₂
          = curvResp b₂ r₂ t₂ r * curvEdge b₁
            + curvEdge t₂ * curvResp b₁ r t₁ l)
    ∧ (∀ X Z : Matrix (Fin 2) (Fin 2) ℂ,
        curvResp X Z X Z = - pairEmb (torsionSource X Z))
    ∧ (∀ X Z : Matrix (Fin 2) (Fin 2) ℂ,
        curvResp X Z X Z = 0
          ↔ torsionResp (pairEmb X) (pairEmb Z) = 0)
    ∧ curvResp pairA pairAdag pairA pairAdag
        = - pairEmb (4 • pairSigma3)
    ∧ curvResp pairA pairAdag pairA pairAdag ≠ 0
    ∧ (∀ b r t l : Matrix (Fin 2) (Fin 2) ℂ,
        curvResp b r t l ∈ pairSpan) :=
  ⟨curvResp_eq, curvResp_eq_zero_iff, curvPath_generators_ne,
   curvPathBR_swap_ne, curvRect_gluing, curvResp_pairCell,
   curvResp_pairCell_torsion_vanish_together,
   curvResp_pair_generators, curvResp_pair_generators_ne,
   curvResp_mem_pairSpan⟩

end ThetLogos
