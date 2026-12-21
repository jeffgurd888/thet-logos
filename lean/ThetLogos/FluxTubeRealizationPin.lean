import Mathlib.Tactic
import ThetLogos.ThermalStringB0
import ThetLogos.TstChargeSeparatedStringPin
import ThetLogos.TstDerivedChargeStatePin

/-!
# ThetLogos.FluxTubeRealizationPin — Brick F4a: the path datum (definitions)

**Lane grade only — built in an isolated worktree, not integrated, not in
the census. NO CLAIM. Dials 1/4, moved 0 under every outcome.**
Built 2026-12-20 at lane grade from the prep skeleton. Audit:
`~/workspace/proactivity/flux-queue-prep/F4A-audit.md`. Governing scope:
`~/workspace/proactivity/seeing-scope-flux-tube-thermal-strings-2026-12-19.md`
§4 Seat F4a, as narrowed by Zero's rulings for F4 (endpoint reading (b)-via-(a);
multiplicity reading = SET).

**CHAIR DEFAULTS, named on the face (Zero unruled; board Part 2):**
- **B-2** — endpoints are the Brick 0.5 state's designated points via
  Brick 0's sign regions (reading (b) via (a)), as priced. Stated in
  condition (ii) below.
- **B-3** — the path is DISCLOSED DATA at a seat (reading (a)), as priced:
  `path` is a supplied structure field, never derived, never canonical.
- **B-4** — B-4's set reading governs F4b; F4a's convention is stated
  consistently with the audit: condition (i) is the SET reading — consecutive
  pairs as a finset of ordered pairs equal the interface exactly, each
  interface edge counted once.

**DEPENDENCIES, cited at lane grade (copied byte-identical into this
worktree; sha256 recorded in `F4A-build-state.md`):**
- Q0 — `ThetLogos.TstDerivedChargeStatePin` (`stateOfChargeSeparation`),
  banked at lane grade.
- F1 — `ThetLogos.FluxTubeLinearSeatPin`, banked at lane grade. Per audit
  §3, F4a needs from F1 only the path/carrier grammar (`Fin (m+1) → V`);
  F1 lands no reusable path-carrier definition (its carrier is link-index
  only), so F4a keeps its own `pathEdges` and does not import F1's total,
  tension, or endpoint terms — those enter at F4b.
- Brick 0 — `ThetLogos.TstChargeSeparatedStringPin`, in master.

## What this brick is

At a Poisson seat `(V, w, ρ)` with both signs attained, Brick 0 derives the
interface `chargeInterface w ρ` — a **set of ordered edges, not a chain** — and
Brick 0.5 (Q0) constructs the derived state `S(ρ) = stateOfChargeSeparation ρ
hpos hneg` with its two designated points. This brick defines the **path datum**
that a weld (F4b) would need: an explicitly supplied finite path through `V`,
packaged together with the conditions that path must satisfy — stated here as
the seat's checklist (fields of `Prop`), **not assumed discharged**. This brick
proves nothing about any path; it fixes what a realization *is*.

## SUPPLIED, NOT DERIVED — the disclosure on the face

The path `p : Fin (m + 1) → V` is **chosen data, handed in by whoever exhibits
a realization**. Nothing in `(V, w, ρ)` determines it, nothing in this module
constructs it, and no canonicity is stated or implied. It is the second
disclosed choice at this seat, after Q0's witness choice for the designated
points; both are on faces, neither is hidden. Presenting the path as derived
or canonical fires **K-TST0-CHOSEN** and **K-FT-PATH** (below).

## The conditions (Zero's rulings for F4, stated exactly)

1. **Interface, SET reading.** The consecutive pairs of `p`, **as a finset of
   ordered pairs** (`pathEdges p`), equal `chargeInterface w ρ` **exactly**.
   Each interface edge is counted once (chair 7's set reading; scope §4 F4b
   conjunct 2): `Finset.image` collapses any repeated consecutive pair, and
   that collapse is the stated multiplicity, not an accident of the encoding.
2. **Endpoints (b)-via-(a).** The path's endpoints are the Brick 0.5 state's
   designated points — `p 0` and `p (Fin.last m)` are `S(ρ).pointA` and
   `S(ρ).pointB` **in one of the two orders**, stated as a disjunction field.
   The designated points are themselves the sign regions' witnesses (reading
   (a) reached through (b)): `pointA` carries `chargeSign ρ = 1`, `pointB`
   carries `-1` (Q0's landed seat facts).
3. **Simplicity.** `p` is injective — no repeated site. (Zero has not ruled
   otherwise; the scope prices simple as the default stated condition.)

## Honesty on the face — realizations typically FAIL to exist

At the complete-graph seat (the Poisson master law's standing hypotheses:
`w i j > 0` off the diagonal) the interface is the sign partition's **complete
bipartite cut**, which is generally **branching, NOT a path**: a single simple
path whose consecutive pairs are exactly that cut exists only in degenerate
cases (e.g. one side a singleton and the path alternating through it — which
simplicity then forbids as soon as the other side has two sites). So at that
seat **no `FluxTubeRealization` exists, in general** — and that is a fact
about the precedent's finite shadow, not a defect to be defined away. This
seat exists for seats where a realization exists, and says so. Any text
stating or implying that every interface has a path realization fires
**K-FT-PATH**.

## Must NOT decide

- No canonical path (there is none in the data).
- No path structure for the TST string in general: **MT-TST-3 stays
  registered.** This seat supplies a path as data at a seat; it does not
  derive order from `(w, ρ)`.
- Nothing of F4b: endpoint sector agreement as a theorem, total agreement,
  grading transport, reversal symmetry — all are F4b's, unstated here.
- No identification with the rope picture; no dynamics; no physical meaning;
  final naming is Zero's (working label only).

## Pre-registered kills

- **K-FT-PATH** — fires if any text states or implies every interface has a
  path realization, or if the realization's path is presented as derived
  rather than supplied.
- **K-TST0-CHOSEN** — fires if the supplied path (disclosed chosen data) is
  presented as canonical, or if any further choice is smuggled in undisclosed.
- Standing, inherited: K-TST-STRING (not discharged by this or any F4 brick),
  K-TST0-COSTUME, K-TST0-CAP.

**Grade (priced):** definitions only, lane grade; census only via a parent
integration. **Dials move 0 under every outcome.**
-/

namespace ThetLogos

/-- **The consecutive pairs of a finite path, as a finset of ordered pairs.**
For `p : Fin (m + 1) → V`, link `k : Fin m` joins `p (Fin.castSucc k)` to
`p (Fin.succ k)`; `pathEdges p` is the image of all links under that pairing.
As a `Finset`, each ordered pair appears **once** — this is the SET reading of
the realization's multiplicity (Zero's F4 ruling), stated in the definition
itself. -/
def pathEdges {V : Type*} [DecidableEq V] {m : ℕ} (p : Fin (m + 1) → V) :
    Finset (V × V) :=
  (Finset.univ : Finset (Fin m)).image
    (fun k => (p (Fin.castSucc k), p (Fin.succ k)))

/-- **Brick F4a — a flux-tube realization: a supplied path, with its
conditions stated as the seat's checklist.**

Data: the Poisson seat `(V, w, ρ)`; the attained-sign hypotheses `hpos`,
`hneg` (carried as fields because Q0's `stateOfChargeSeparation` takes them
as arguments — without them the derived state `S(ρ)` cannot be named); the
link count `m`; and the **supplied** path `path : Fin (m + 1) → V` — chosen
data, disclosed on the module face, never derived, never canonical.

The remaining fields are `Prop` conditions **to be discharged by whoever
exhibits a realization** (and used by F4b); they are not assumed, and at the
complete-graph seat they typically **cannot** all hold (module face). -/
structure FluxTubeRealization {V : Type} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (ρ : V → ℝ) where
  /-- Positive sign attained — Q0's hypothesis, carried as data so the
  derived state `S(ρ)` below is one fixed term for this realization. -/
  hpos : ∃ i, 0 < ρ i
  /-- Negative sign attained — Q0's hypothesis, carried as data. -/
  hneg : ∃ j, ρ j < 0
  /-- The number of links; the path has `m + 1` sites. -/
  m : ℕ
  /-- **The supplied path.** Chosen data, disclosed — never derived from
  `(w, ρ)`, never canonical (K-FT-PATH / K-TST0-CHOSEN). -/
  path : Fin (m + 1) → V
  /-- **Condition (i) — interface, SET reading:** the consecutive pairs of
  the path, as a finset of ordered pairs, are exactly Brick 0's derived
  interface. Each interface edge counted once. -/
  interface_eq : pathEdges path = chargeInterface w ρ
  /-- **Condition (ii) — endpoints (b)-via-(a):** the path's endpoints are
  the derived state's designated points, in one of the two orders.
  NOTE (audit P1): `pointA`/`pointB` have type `S(ρ).carrier`, definitionally
  `V` (Q0's carrier fact is `rfl`); the equalities below are stated against
  `V` on that defeq. -/
  endpoints :
    (path 0 = (stateOfChargeSeparation ρ hpos hneg).pointA ∧
      path (Fin.last m) = (stateOfChargeSeparation ρ hpos hneg).pointB) ∨
    (path 0 = (stateOfChargeSeparation ρ hpos hneg).pointB ∧
      path (Fin.last m) = (stateOfChargeSeparation ρ hpos hneg).pointA)
  /-- **Condition (iii) — simplicity:** the path visits no site twice. -/
  simple : Function.Injective path

end ThetLogos
