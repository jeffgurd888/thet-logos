import ThetLogos.CurvatureResponseSeatPin

/-!
# EmergenceWeldSeatPin — TST-02 EC-4: the emergence weld,
tested — and K-EC-EMERGE FIRES

**NO CLAIM. Dials 1/4, moved 0. Zero sorry. The strict census
moves only at parent integration. This file is built in an
isolated worktree on top of EC-1 (`TernaryTetSeatPin`), EC-2
(`TorsionResponseSeatPin`), and EC-3
(`CurvatureResponseSeatPin`); it is not integrated.**

## The ruling this brick builds under

Zero, 2026-12-19 22:38 EST: "Rule it: the pair is the source,
Einstein–Cartan first" — gravity **emerges** through the
pair's coupling to torsion, not added afterward. EC-1 seated
the Tet (the mediator outside the pair's binary algebra),
EC-2 seated the torsion response with closed form
`(X * Z − Z * X) ⊗ₖ σ₃`, and EC-3 seated the curvature
response as the two-path holonomy defect
`pairEmb (r * b − t * l)` around ledger 430's square, with a
Bianchi-type gluing identity. EC-3 closed with an exact
statement of what it did **not** do: from ledgers 430/431
only **forms** passed into the ternary seat — orientation,
link naming, the flux's shape, the gluing shape. No 430/431
`ℝ`-valued link, flux, or gauge-potential data is an input
to any EC-3 definition. This brick is the weld test the
price pre-registered: **can 430/431's connection data be
encoded inside the ternary's evaluation map, so that the
gauge seats' content is recovered from the ternary seat —
or does the gauge content live beside the ternary seat,
added afterward?** Scope of record:
`seeing-scope-tst-02-ec-shadow-2026-12-19.md`.

## The weld test, stated exactly

The ternary seat's own evaluation is **linkwise**: an edge
is evaluated by one bracket pass on that edge alone
(EC-3's `curvEdge W = [emb W, M, emb 1]`), and paths are
products of single-edge evaluations. An encoding of 430's
connection data *inside that evaluation map* — the priced
shape, gate 1 of the weld — is therefore a **link read-out**:
one function `φ` from pair states to `ℝ` (the seat's
evaluation is the same operation on every edge; it does not
know which edge it is evaluating, so a seat-forced encoding
applies one read-out linkwise), together with a **defect
read-out** `Ψ` from the carrier to `ℝ`. The weld's recovery
equation (gate 2) is:

`Ψ (curvResp b r t l) = fgpFlux (φ b) (φ r) (φ t) (φ l)`
for all pair states `b r t l`

— 430's flux of the encoded connection, recovered as a
function of EC-3's defect alone. This is the whole content
of "encoded inside the evaluation map": the seat's
*responses* (the defect, and through it the gluing identity)
must carry the gauge content. Reading a flux off the raw
edge states by 430's own formula, with the defect unused, is
not this weld — it is the parallel line of chair question 5,
where the gauge content lives beside the responses in the
edge labels. The quantification below is over **all**
functions `φ` and `Ψ` — no linearity, continuity, or
seat-nativeness is assumed — and read-outs that factor
through bracket evaluations are included, because
`curvEdge` is injective (`curvEdge_injective`, below): a
function of an edge's bracket evaluation is a function of
the edge.

## The obstruction — why the weld cannot hold at this seat

**The flux is separable; the defect is entangled.** 430's
flux is a signed sum of single-link values,
`φ b + φ r − φ t − φ l` — each term a function of one link
alone. EC-3's defect is a function of *products* of link
pairs, `pairEmb (r * b − t * l)`. Set three edges to zero —
bottom, top, left — and the defect dies identically
(`curvResp 0 r 0 0 = pairEmb (r * 0 − 0 * 0) = 0`), whatever
the fourth edge is; but the flux of the encoded connection
still carries the surviving link's read-out,
`φ 0 + φ r − φ 0 − φ 0`. The recovery equation therefore
reads `Ψ 0 = φ r − φ 0` for **every** pair state `r` — the
read-out of an arbitrary edge is forced to be a constant
(`weld_recovery_forces_constant`). Every encoded flux then
vanishes identically
(`weld_recovery_encoded_flux_eq_zero`), while 430's own
flux attains `1` (`fgpFlux_concrete_unit`) and is the
*complete* invariant of its gauge action. **No linkwise
encoding recovers 430's flux content from EC-3's defect.
K-EC-EMERGE FIRES** (`K_EC_EMERGE_fires`): at this seat, the
gauge content is **not** inside the ternary's evaluation
map. It lives beside the ternary seat — added afterward —
exactly the outcome the price named, reported here at full
volume as a proved theorem, not as a shortfall of effort.

The failure propagates through every clause of gate 2, and
each propagation is a theorem below:

* **Gluing.** 430's two-plaquette gluing
  (`fgpFlux_two_plaquette`) is an identity between fluxes;
  for encoded connections every flux in it, and the
  rectangle flux itself, is `0` — the identity survives only
  as the vacuous `0 + 0 = 0`, its content (a shared nonzero
  link cancelling between two nonzero fluxes) unrecovered
  (`weld_recovery_gluing_vacuous`).
* **The torus.** Plaquette by plaquette, every encoded
  431-flux vanishes
  (`weld_recovery_encoded_torus_flux_eq_zero`), so 431's
  closed-surface vanishing is recovered only as `0 = 0`:
  its actual content — a plaquette of flux `1` cancelled by
  a plaquette of flux `−1` across the wrap
  (`gtpFlux_spike_00`, `gtpFlux_spike_01`,
  `gtpKill_total_zero_not_each_flat`) — cannot be
  represented by any encoded connection at all
  (`weld_torus_spike_unrepresentable`).
* **The torsion side (gate 3).** Under the same encoding,
  the pair-cell flux is `0` both at the generators
  `(A, A†)`, whose EC-2 source is the charge `4σ₃ ≠ 0`, and
  at `(A, A)`, whose source is `0` — so no function of the
  encoded flux recovers EC-2's source
  (`weld_recovery_torsion_not_recovered`). The encoding
  cannot distinguish torsion from no torsion. (Structurally:
  430/431's types — `ℝ` links, `ℝ` fluxes — have no slot
  that could carry a `ℂ`-matrix source density in the first
  place.)
* **The reverse direction also fails.** The defect is not a
  function of the flux either
  (`weld_defect_not_flux_determined`): swapping the two
  forward edges leaves every encoded flux unchanged
  (430's own `fgpFlux_swap_bot_rgt` — the additive seat's
  proved blindness to path order), while the pair cell
  `(A, A†, A, A†)`, whose defect is the charge itself,
  swaps to a cell whose two path products agree and whose
  defect is zero. One flux value would have to name both.
  The two seats' loop quantities are genuinely different
  invariants: neither is a function of the other.

## The near-miss, exhibited and fenced — the shear curve

Honesty requires recording how close the ambient algebra
comes. The additive group `(ℝ, +)` **does** embed in the
pair algebra, as the unipotent shears
`shearEmb x = !![1, x; 0, 1]`, with
`shearEmb x * shearEmb y = shearEmb (x + y)`
(`shearEmb_mul`) — and on shear edges the flux **is**
recovered from the defect, by reading the `(0,1)` entry
(`shear_flux_recovery`). This is **not** the weld, for four
reasons, the decisive one a theorem:

1. **Wrong direction.** The shear map encodes 430's data
   *into* the ambient matrix algebra; the weld's gate 1
   asks for the ternary seat's data to be read *out* to
   430's. The shear curve is selected by 430's own group
   law, not by anything in the ternary seat.
2. **Not forced.** Nothing in the pair, the mediator, or
   the bracket selects the shear curve: every conjugate of
   it is another equally good embedding, and the recovered
   number is read from the pair channel — the Tet channel,
   where EC-2's response lives, contributes nothing to it
   (the defect's closed form is `pairEmb` of a product
   difference; `σ₃² = 1` has already closed the channel).
   This is 430's additive group re-declared in new notation
   inside `M₂(ℂ)` — the costume shape, exhibited here so it
   cannot be sold later as the weld.
3. **The shear sector is torsion-free — theorem.**
   Shears commute, so EC-2's source vanishes identically on
   the whole sector (`shear_torsionSource_eq_zero`), and
   the torsion response with it
   (`shear_torsionResp_eq_zero`). The one curve where a
   flux read-out can live is a curve where the
   architecture's torsion **does not exist**. The weld
   would join the gauge seat to a torsion-free shadow of
   the pair algebra — welding away the very response the
   Einstein–Cartan architecture is built around.
4. **No gauge action.** 430's flux content is inseparable
   from its gauge action (its completeness theorem is a
   statement about gauge orbits). The ternary seat defines
   no gauge action on edge states, and the shear curve
   inherits none from the bracket.

## What a future weld would need — the next price

The obstruction is exact about what is missing. A weld of
these seats would require new structure, none of it a patch
on either existing seat:

* **A seat-native abelianization.** A logarithm-type map on
  the ternary seat's *own* data, selected by the pair and
  the bracket themselves (not chosen from outside), under
  which bracket evaluations land on `ℝ` link data — a seated
  reason for a shear-type curve, or its replacement.
* **A gauge action on edge states.** EC-1–EC-3 define none.
  430's content is the invariant theory of its action
  (invariance, completeness, flat ⟺ pure gauge); a weld
  must give the ternary seat an action for the defect to be
  the invariant *of*.
* **A torsion slot on the gauge side.** 430/431's links and
  fluxes are `ℝ`-valued scalars; EC-2's source is a
  `ℂ`-matrix density. A Cartan-type gauge seat carrying
  independent torsion data is a prerequisite for gate 3 in
  *any* encoding, of any shape.
* **Invertible edges, for a holonomy-shaped weld.** The
  pair's generators are nilpotent (`A² = 0`): they have no
  inverse and no logarithm, which is why this seat's loop
  object is a two-path defect rather than a group-valued
  holonomy (EC-3's fence). An invertible sector must be
  seated before a log-chart like 430's can be reached from
  inside.

Until such a seat exists, the honest description of the
finite Einstein–Cartan shadow is: **the ternary seat carries
a proved torsion response and a proved curvature response,
in its two disjoint channels; ledgers 430/431 carry a proved
abelian gauge theory; and the two stand in parallel, meeting
in forms — orientation, loop shape, gluing shape — and not
in content.** The emergence the ruling asks for is not
proved at this seat, and its obstruction now is.

## Pre-registered kills — tested, outcomes on the face

* **K-EC-EMERGE — FIRES.** By the obstruction above: every
  linkwise encoding of 430's connection data inside the
  ternary's evaluation map, with the flux recovered as a
  function of EC-3's defect, forces the read-out constant
  and the flux identically zero — against 430's attained,
  complete, nontrivial flux. "Added afterward" (here:
  standing in parallel) is the true description at finite
  grade. Fired by name in `K_EC_EMERGE_fires` and assembled
  in the verdict.
* **K-EC-COSTUME — tested against this file itself, does
  not fire.** The shear near-miss is exhibited in this file
  precisely so that it is not mistaken for, or later sold
  as, the weld: it is fenced above as a re-declaration of
  430's group inside the ambient algebra, with its
  torsion-vanishing theorem on its face. No theorem in this
  file names the shear recovery a weld.
* **K-EC-TERNARY — standing.** Nothing here reintroduces
  σ₃-of-the-pair as a third slot; the obstruction is about
  read-outs of EC-1's seated structure, not about slots.
* **K-EC-SEC — standing.** Nothing in this file derives a
  stress-energy tensor or `ρ + 3p < 0`. Both remain
  FRONTIER.

## The fork this brick does NOT touch

Chair question 3 — whether the torsion response vanishes
exactly at detailed balance (ledger 443's hinge), or stands
as an independent response — is **Zero's, and it is NOT
decided here**. The torsion non-recovery proved below is
against 430's flux, not against 443's hinge; this file
proves and disproves no relation to ledger 443.

## The fence, on its face — what this seat stands on

Finite seats only: EC-1's 4×4 joint carrier over `ℂ`,
explicit matrices, ledger 430's single plaquette and ledger
431's 2×2 torus over `ℝ`. Ledgers 430/431 are in-tree proved
bricks, cited as ground. The Einstein–Cartan background is
**cited physics, Register 2**. No continuum connection, no
tetrad, **no Riemann tensor claim, no Cartan structure
equations, no Einstein–Cartan field equations**, no `T_μν`,
no SEC, **no physical gravity claim**. This brick's result
is a proved obstruction about two finite seats and the maps
between them — and nothing more is claimed. NO CLAIM.
-/

namespace ThetLogos

open Matrix
open scoped Kronecker

/-- **The edge evaluation is injective:** one bracket pass
`curvEdge W = W ⊗ₖ σ₃` loses nothing of the edge state —
reading the `(·, 0)|(·, 0)` context entries, where `σ₃`
contributes a factor `1`, recovers `W`. Consequence used
throughout this file: a read-out that factors through an
edge's bracket evaluation is a read-out of the edge state
itself, so the weld test's quantification over all link
read-outs `φ` covers bracket-evaluation read-outs too. -/
theorem curvEdge_injective : Function.Injective curvEdge := by
  intro X Y h
  rw [curvEdge_eq, curvEdge_eq] at h
  ext a b
  have h1 := congrFun (congrFun h (a, 0)) (b, 0)
  have hσ : pairSigma3 (0 : Fin 2) (0 : Fin 2) = 1 := by
    simp [pairSigma3]
  simp only [Matrix.kronecker_apply, hσ, mul_one] at h1
  exact h1

/-- **THE OBSTRUCTION.** Let `φ` be any link read-out (pair
states to `ℝ`) and `Ψ` any defect read-out (carrier to
`ℝ`) satisfying the weld's recovery equation — 430's flux
of the encoded connection equals `Ψ` of EC-3's defect, for
every cell. Then `φ` is **constant** and `Ψ 0 = 0`.

No hypothesis on `φ` or `Ψ` beyond the equation itself: no
linearity, no continuity, no seat-nativeness. The proof is
the separability argument: at the cell `(0, r, 0, 0)` the
defect is `pairEmb (r * 0 − 0 * 0) = 0`, so the equation
reads `Ψ 0 = φ 0 + φ r − φ 0 − φ 0 = φ r − φ 0` — the
read-out of an arbitrary edge state `r` is pinned to the
constant `Ψ 0 + φ 0`, and `r = 0` then gives `Ψ 0 = 0`. -/
theorem weld_recovery_forces_constant
    (φ : Matrix (Fin 2) (Fin 2) ℂ → ℝ) (Ψ : TetCarrier → ℝ)
    (H : ∀ b r t l : Matrix (Fin 2) (Fin 2) ℂ,
      Ψ (curvResp b r t l) = fgpFlux (φ b) (φ r) (φ t) (φ l)) :
    (∀ X : Matrix (Fin 2) (Fin 2) ℂ, φ X = φ 0) ∧ Ψ 0 = 0 := by
  have hdef : ∀ r : Matrix (Fin 2) (Fin 2) ℂ, curvResp 0 r 0 0 = 0 := by
    intro r
    rw [curvResp_eq]
    simp [pairEmb]
  have h0 : ∀ r : Matrix (Fin 2) (Fin 2) ℂ, Ψ 0 = φ r - φ 0 := by
    intro r
    have h := H 0 r 0 0
    rw [hdef r] at h
    simp only [fgpFlux] at h
    linarith
  have hΨ : Ψ 0 = 0 := by
    have h := h0 0
    linarith
  refine ⟨fun X => ?_, hΨ⟩
  have h := h0 X
  rw [hΨ] at h
  linarith

/-- **Every encoded flux vanishes.** Under any weld
encoding, the flux of every encoded connection is `0`:
the read-out is constant, and a constant connection's flux
is `c + c − c − c = 0`. The encoding recovers only the
number `0` — never any of 430's flux values. -/
theorem weld_recovery_encoded_flux_eq_zero
    (φ : Matrix (Fin 2) (Fin 2) ℂ → ℝ) (Ψ : TetCarrier → ℝ)
    (H : ∀ b r t l : Matrix (Fin 2) (Fin 2) ℂ,
      Ψ (curvResp b r t l) = fgpFlux (φ b) (φ r) (φ t) (φ l))
    (b r t l : Matrix (Fin 2) (Fin 2) ℂ) :
    fgpFlux (φ b) (φ r) (φ t) (φ l) = 0 := by
  obtain ⟨hφ, -⟩ := weld_recovery_forces_constant φ Ψ H
  simp only [hφ, fgpFlux]
  ring

/-- **K-EC-EMERGE FIRES.** There is no linkwise encoding of
430's connection data inside the ternary's evaluation map
that recovers the flux from EC-3's defect **and** attains
the flux value `1` — a value 430's own flux attains at the
unit bottom link (`fgpFlux_concrete_unit`), and one its
completeness theorem makes part of its content. Any
recovery forces the encoded flux to be the constant zero
function. The gauge content is not inside the ternary's
evaluation map at this seat: it stands beside it. This is
the pre-registered kill of the TST-02 price, fired by name,
as a theorem. -/
theorem K_EC_EMERGE_fires :
    ¬ ∃ (φ : Matrix (Fin 2) (Fin 2) ℂ → ℝ) (Ψ : TetCarrier → ℝ),
      (∀ b r t l : Matrix (Fin 2) (Fin 2) ℂ,
        Ψ (curvResp b r t l) = fgpFlux (φ b) (φ r) (φ t) (φ l))
      ∧ ∃ b r t l : Matrix (Fin 2) (Fin 2) ℂ,
          fgpFlux (φ b) (φ r) (φ t) (φ l) = 1 := by
  rintro ⟨φ, Ψ, H, b, r, t, l, h1⟩
  have hz := weld_recovery_encoded_flux_eq_zero φ Ψ H b r t l
  rw [hz] at h1
  exact zero_ne_one h1

/-- **The gluing clause, vacuous.** Under any weld
encoding, the rectangle flux of 430's two-plaquette gluing
— the encoded links `(φ B + φ B₂, φ R₂, φ T + φ T₂, φ L)`
of the `1 × 2` rectangle — is also `0`, as is each cell
flux in the gluing identity (by
`weld_recovery_encoded_flux_eq_zero`). 430's gluing
identity `fgpFlux_two_plaquette` therefore holds for
encoded connections only as `0 + 0 = 0`: the shared link's
cancellation between nonzero fluxes, which is the
identity's content, is not recovered. -/
theorem weld_recovery_gluing_vacuous
    (φ : Matrix (Fin 2) (Fin 2) ℂ → ℝ) (Ψ : TetCarrier → ℝ)
    (H : ∀ b r t l : Matrix (Fin 2) (Fin 2) ℂ,
      Ψ (curvResp b r t l) = fgpFlux (φ b) (φ r) (φ t) (φ l))
    (B T L B₂ R₂ T₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    fgpFlux (φ B + φ B₂) (φ R₂) (φ T + φ T₂) (φ L) = 0 := by
  obtain ⟨hφ, -⟩ := weld_recovery_forces_constant φ Ψ H
  simp only [hφ, fgpFlux]
  ring

/-- **The torus clause, vacuous.** Under any weld encoding,
every plaquette flux of the encoded 431 connection — the
link fields read linkwise through `φ` — vanishes, at every
plaquette of the torus. Ledger 431's closed-surface
vanishing (`gtpTotalFlux_vanishes`) is thus recovered only
in the form `0 = 0`, plaquette by plaquette. -/
theorem weld_recovery_encoded_torus_flux_eq_zero
    (φ : Matrix (Fin 2) (Fin 2) ℂ → ℝ) (Ψ : TetCarrier → ℝ)
    (H : ∀ b r t l : Matrix (Fin 2) (Fin 2) ℂ,
      Ψ (curvResp b r t l) = fgpFlux (φ b) (φ r) (φ t) (φ l))
    (Hl Vl : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (i j : Fin 2) :
    gtpFlux (fun a b => φ (Hl a b)) (fun a b => φ (Vl a b)) i j
      = 0 := by
  obtain ⟨hφ, -⟩ := weld_recovery_forces_constant φ Ψ H
  simp only [gtpFlux, hφ]
  ring

/-- **431's spike content is unrepresentable.** Ledger 431's
own seat carries a connection whose `(0, 0)` plaquette has
flux `1` at total flux `0` (`gtpFlux_spike_00`,
`gtpKill_total_zero_not_each_flat`) — the cancellation
content of the closed surface. No encoded connection, under
any weld encoding, has a `(0, 0)` plaquette flux of `1`:
every encoded plaquette flux is `0`. -/
theorem weld_torus_spike_unrepresentable
    (φ : Matrix (Fin 2) (Fin 2) ℂ → ℝ) (Ψ : TetCarrier → ℝ)
    (H : ∀ b r t l : Matrix (Fin 2) (Fin 2) ℂ,
      Ψ (curvResp b r t l) = fgpFlux (φ b) (φ r) (φ t) (φ l)) :
    ¬ ∃ (Hl Vl : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      gtpFlux (fun a b => φ (Hl a b)) (fun a b => φ (Vl a b)) 0 0
        = 1 := by
  rintro ⟨Hl, Vl, h1⟩
  have hz := weld_recovery_encoded_torus_flux_eq_zero φ Ψ H Hl Vl 0 0
  rw [hz] at h1
  exact zero_ne_one h1

/-- **The torsion side is not in the encoding (gate 3).**
Under any weld encoding there is no function `ρ` recovering
EC-2's source density from the encoded pair-cell flux: the
encoded pair-cell flux is `0` both at the generators
`(A, A†)` — source the charge `4σ₃ ≠ 0` — and at `(A, A)` —
source `0` — so any such `ρ` would have to send `0` to two
different sources. The encoding cannot distinguish torsion
from no torsion. -/
theorem weld_recovery_torsion_not_recovered
    (φ : Matrix (Fin 2) (Fin 2) ℂ → ℝ) (Ψ : TetCarrier → ℝ)
    (H : ∀ b r t l : Matrix (Fin 2) (Fin 2) ℂ,
      Ψ (curvResp b r t l) = fgpFlux (φ b) (φ r) (φ t) (φ l)) :
    ¬ ∃ ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      ∀ X Z : Matrix (Fin 2) (Fin 2) ℂ,
        ρ (fgpFlux (φ X) (φ Z) (φ X) (φ Z)) = torsionSource X Z := by
  rintro ⟨ρ, hρ⟩
  have h1 := hρ pairA pairAdag
  have h2 := hρ pairA pairA
  rw [weld_recovery_encoded_flux_eq_zero φ Ψ H pairA pairAdag pairA pairAdag] at h1
  rw [weld_recovery_encoded_flux_eq_zero φ Ψ H pairA pairA pairA pairA] at h2
  have hsrc : torsionSource pairA pairAdag ≠ 0 := by
    rw [torsionSource, pair_commutator]
    intro hzero
    have h3 := congrFun (congrFun hzero (0 : Fin 2)) (0 : Fin 2)
    simp [pairSigma3] at h3
  apply hsrc
  rw [← h1, h2]
  simp only [torsionSource, sub_self]

/-- **The reverse direction fails too.** EC-3's defect is
not a function of the encoded flux, under any linkwise
read-out `φ`: the configurations `(A, A†, A, A†)` and
`(A†, A, A, A†)` have the **same** encoded flux — swapping
the two forward links is invisible to 430's flux, by its
own theorem `fgpFlux_swap_bot_rgt` — but **different**
defects: the first is the pair cell, whose defect is the
charge itself, nonzero by EC-3's
`curvResp_pair_generators_ne`; the second's two path
products are both `A * A†`, so its defect is
`pairEmb (A * A† − A * A†) = 0`. One flux value would have
to name both the full charge and nothing. The two seats'
loop quantities are different invariants in both
directions. -/
theorem weld_defect_not_flux_determined
    (φ : Matrix (Fin 2) (Fin 2) ℂ → ℝ) :
    ¬ ∃ Θ : ℝ → TetCarrier,
      ∀ b r t l : Matrix (Fin 2) (Fin 2) ℂ,
        Θ (fgpFlux (φ b) (φ r) (φ t) (φ l)) = curvResp b r t l := by
  rintro ⟨Θ, hΘ⟩
  have h1 := hΘ pairA pairAdag pairA pairAdag
  have h2 := hΘ pairAdag pairA pairA pairAdag
  have hflux : fgpFlux (φ pairAdag) (φ pairA) (φ pairA) (φ pairAdag)
      = fgpFlux (φ pairA) (φ pairAdag) (φ pairA) (φ pairAdag) :=
    (fgpFlux_swap_bot_rgt _ _ _ _).symm
  rw [hflux] at h2
  have hdef2 : curvResp pairAdag pairA pairA pairAdag = 0 := by
    rw [curvResp_eq]
    simp [pairEmb]
  have heq := h1.symm.trans h2
  rw [hdef2] at heq
  exact curvResp_pair_generators_ne heq

/-! ## The near-miss: the shear curve, exhibited and fenced -/

/-- **The shear embedding:** the additive group `(ℝ, +)`
embedded in the pair algebra as unipotent shears,
`x ↦ !![1, x; 0, 1]`. This is 430's own group law carried
into `M₂(ℂ)` by a choice of curve — recorded here so that
its recovery theorem below can never be mistaken for the
weld (see the header: wrong direction, not forced, no gauge
action, and torsion-free by `shear_torsionResp_eq_zero`). -/
def shearEmb (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, (x : ℂ); 0, 1]

/-- **Shears multiply by adding:** the embedding is a group
homomorphism `(ℝ, +) → M₂(ℂ)` — the entire mechanism of the
near-miss, in one line. The additive law of 430's links is
reproduced by matrix multiplication **on this curve**,
because the curve was chosen for exactly that. -/
theorem shearEmb_mul (x y : ℝ) :
    shearEmb x * shearEmb y = shearEmb (x + y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shearEmb, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **The shear read-out:** the real part of the defect's
`((0,0)|(1,0))` carrier entry — the entry where
`pairEmb` places the pair state's `(0, 1)` entry. This is a
pair-channel read-out: the Tet channel contributes nothing
to it, which is part of why the recovery below is not the
weld. -/
def shearFluxRead (Y : TetCarrier) : ℝ := (Y (0, 0) (1, 0)).re

/-- **The near-miss, proved:** on shear edges, the flux
**is** recovered from EC-3's defect — the defect is
`pairEmb (shearEmb (r + b) − shearEmb (t + l))`, whose
`(0, 1)` entry is `(r + b) − (t + l)`, the flux. Read the
header before citing this theorem: it is the obstruction's
boundary marker, not its exception. The encoding is an
embedding of 430's data into the ambient algebra (the
weld's gate 1 runs the other way), the curve is not
selected by the pair or the bracket, and the sector it
lives on is torsion-free by the next two theorems. -/
theorem shear_flux_recovery (b r t l : ℝ) :
    shearFluxRead (curvResp (shearEmb b) (shearEmb r)
      (shearEmb t) (shearEmb l)) = fgpFlux b r t l := by
  rw [curvResp_eq, shearEmb_mul, shearEmb_mul]
  have hX : (shearEmb (r + b) - shearEmb (t + l)) (0 : Fin 2) (1 : Fin 2)
      = ((r + b : ℝ) : ℂ) - ((t + l : ℝ) : ℂ) := by
    simp [Matrix.sub_apply, shearEmb]
  simp only [shearFluxRead, pairEmb, Matrix.kronecker_apply,
    Matrix.one_apply_eq, mul_one]
  rw [hX]
  simp only [fgpFlux, Complex.sub_re, Complex.ofReal_re]
  ring

/-- **The shear sector is torsion-free at the source.**
Shears commute — their products depend only on the sum —
so EC-2's source density, a commutator, vanishes
identically on the whole sector: the curve where a flux
read-out can live is a curve where the pair's torsion
source does not exist. -/
theorem shear_torsionSource_eq_zero (x y : ℝ) :
    torsionSource (shearEmb x) (shearEmb y) = 0 := by
  rw [torsionSource, shearEmb_mul, shearEmb_mul, add_comm y x,
    sub_self]

/-- **The shear sector is torsion-free at the response.**
EC-2's torsion response at any two shear states is zero,
by its own source-vanishing iff. The near-miss weld would
therefore join ledger 430's gauge seat to a sector of the
pair algebra in which the Einstein–Cartan architecture's
torsion response is identically zero — the weld would weld
the torsion away. -/
theorem shear_torsionResp_eq_zero (x y : ℝ) :
    torsionResp (pairEmb (shearEmb x)) (pairEmb (shearEmb y)) = 0 :=
  (torsionResp_eq_zero_iff _ _).mpr (shear_torsionSource_eq_zero x y)

/-- **The emergence weld, assembled — K-EC-EMERGE FIRES.**
The weld test, run at full strength over arbitrary
read-outs, gives: every encoding of 430's connection data
inside the ternary's evaluation map that recovers the flux
from EC-3's defect forces the read-out constant and the
defect read-out's value at zero to vanish — so the encoded
flux is identically zero, against 430's attained and
complete flux, and **K-EC-EMERGE fires**: the gauge content
stands beside the ternary seat, not inside it. The defect
is not a function of the flux either (the ordering
obstruction). EC-2's torsion source is not recoverable from
the encoded data in the same encoding. The one place a
flux read-out exists at all — the shear curve, an embedding
of 430's own group chosen from outside the seat — is
proved, exhibited, and fenced as not-the-weld, and it is
torsion-free: EC-2's response vanishes on all of it. What a
future weld needs is priced in the header: a seat-native
abelianization, a gauge action on edge states, a torsion
slot on the gauge side, an invertible sector. The name of
this brick is the weld's; its content is the weld's proved
obstruction — a landing-grade result, reported at the same
volume as a landing. NO CLAIM. -/
theorem emergenceWeldSeat_verdict :
    (∀ (φ : Matrix (Fin 2) (Fin 2) ℂ → ℝ) (Ψ : TetCarrier → ℝ),
      (∀ b r t l : Matrix (Fin 2) (Fin 2) ℂ,
        Ψ (curvResp b r t l) = fgpFlux (φ b) (φ r) (φ t) (φ l))
      → (∀ X : Matrix (Fin 2) (Fin 2) ℂ, φ X = φ 0) ∧ Ψ 0 = 0)
    ∧ (¬ ∃ (φ : Matrix (Fin 2) (Fin 2) ℂ → ℝ) (Ψ : TetCarrier → ℝ),
        (∀ b r t l : Matrix (Fin 2) (Fin 2) ℂ,
          Ψ (curvResp b r t l) = fgpFlux (φ b) (φ r) (φ t) (φ l))
        ∧ ∃ b r t l : Matrix (Fin 2) (Fin 2) ℂ,
            fgpFlux (φ b) (φ r) (φ t) (φ l) = 1)
    ∧ (∀ φ : Matrix (Fin 2) (Fin 2) ℂ → ℝ,
        ¬ ∃ Θ : ℝ → TetCarrier,
          ∀ b r t l : Matrix (Fin 2) (Fin 2) ℂ,
            Θ (fgpFlux (φ b) (φ r) (φ t) (φ l)) = curvResp b r t l)
    ∧ (∀ (φ : Matrix (Fin 2) (Fin 2) ℂ → ℝ) (Ψ : TetCarrier → ℝ),
        (∀ b r t l : Matrix (Fin 2) (Fin 2) ℂ,
          Ψ (curvResp b r t l) = fgpFlux (φ b) (φ r) (φ t) (φ l))
        → ¬ ∃ ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
            ∀ X Z : Matrix (Fin 2) (Fin 2) ℂ,
              ρ (fgpFlux (φ X) (φ Z) (φ X) (φ Z)) = torsionSource X Z)
    ∧ (∀ b r t l : ℝ,
        shearFluxRead (curvResp (shearEmb b) (shearEmb r)
          (shearEmb t) (shearEmb l)) = fgpFlux b r t l)
    ∧ (∀ x y : ℝ,
        torsionResp (pairEmb (shearEmb x)) (pairEmb (shearEmb y)) = 0) :=
  ⟨fun φ Ψ H => weld_recovery_forces_constant φ Ψ H,
   K_EC_EMERGE_fires,
   fun φ => weld_defect_not_flux_determined φ,
   fun φ Ψ H => weld_recovery_torsion_not_recovered φ Ψ H,
   shear_flux_recovery,
   shear_torsionResp_eq_zero⟩

end ThetLogos
