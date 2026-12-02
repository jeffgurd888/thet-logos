import Mathlib.Tactic
import ThetLogos.GHuntVerdictPin
import ThetLogos.DialTwoRatioSeatPin
import ThetLogos.DialTwoAncestryPin

/-!
# ThetLogos.DialTwoRegistryCard — the ratio seat's registry card

Parent integration, 2026-12-01, on Zero's order ("Integrate the
A-1 + A-2 package"). This module is the integration-side act the
mover hunt's pricing reserved to a parent integration
(`dial2-brick-a2-pricing-2026-12-01.md` §6, surprise 4): the
two-coupling Poisson ratio seat of `DialTwoRatioSeatPin` is
folded into the census G-hunt registry (`GHuntPin` — new seat
`GHuntSeat.ratioSeat`, new status `GHuntSeatStatus.forcedDerived`,
new forced ratio `GHuntForcedRatio.poissonCouplingRatio` with its
grade), and this card states the folded verdict as theorems,
citing the transplanted bricks (K-GHUNT-DUP: cited, never
re-proved). Every pre-existing registry verdict stands exactly
as it stood: `ghunt_verdict_card` is untouched, and the original
mover form `ghuntDialTwoMoverForm` — a seat graded
`forcedImported` other than the a₂ seat — remains EMPTY
(`ghunt_verdict_no_mover`, cited below as a conjunct of this
card). The mover did not arrive in the imported shape the 2026-11-23
hunt expected; it arrived in the derived shape, and the registry
now carries both facts side by side.

## The verdict

- The ratio seat is graded `forcedDerived`: its forcing
  (`ratioSeat_mover_form_holds` — solvable iff
  `κ₁ * |V| + κ₂ = 0`, the forced ratio `κ₁ / κ₂ = −1 / |V|`,
  at `Fin 3` the displayed `−1/3`) is proved by in-tree
  theorems over the corpus's own Poisson machinery, and its
  ancestry is audited input-free at census grade by the
  ancestry card (`ratioSeat_ancestry_card`): `𝟙`
  `kernelForced`, `δₛ` `basisForced`, the pair `pairForced` —
  no input mass, scale, or cutoff anywhere in the ancestry.
  K-MOVER2-A, the route's pre-registered kill, is adjudicated
  on both teeth and fires on neither.
- **The atom ruling, on the face.** `δₛ`'s `basisForced` grade
  carries the ancestry pricing's one pre-registered ruling
  (§2.2): the atoms of the index set's subset lattice are seat
  structure. It is carried here exactly as priced, not
  introduced at integration. If Zero overrules it, `δₛ`'s
  grade reverts to open per the pricing's §3, and this seat's
  `forcedDerived` grade falls with it — that reversion is a
  ruling for Zero, recorded here so it cannot be lost.

## The two registers, stated plainly

In the G-hunt register, this seat is a gate-1 object at census
grade: a proved forced ratio, sitting as couplings in a gravity
seat, with no input mass, scale, or cutoff in its ancestry —
the exact brick G-3 named (`GHuntVerdictPin`). In the D2-audit
register, NOTHING here discharges D2-0..D2-6 under P-D2: this
seat is not a test-body × background response law, and the
D2-4 composition-variable hole stands exactly where it stood,
untouched by this package. Dial 2 therefore stands at 0 in the
audit register; whether the proved gate-1 mover moves the dial
is Zero's ruling over this card, per the standing fence — this
module grades the object, it does not move the dial.

NO CLAIM. No constant of nature is stated, valued, or
approximated anywhere in this file: `−1 / |V|` is the seat's
own coupling content, not a value of G.
-/

namespace ThetLogos

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The mover brick, in the derived shape.** The registry
shadow of the one brick that could move Dial 2, as it actually
arrived: a seat graded `forcedDerived` — forced by proved
in-tree theorems with audited input-free ancestry — other than
the a₂ coefficient seat. (The 2026-11-23 hunt's form,
`ghuntDialTwoMoverForm`, is the same shadow in the imported
shape and remains empty; the ancestry clause is discharged
for this shape by the ancestry card,
`ratioSeat_ancestry_card`.) -/
def ghuntDialTwoDerivedMoverForm : Prop :=
  ∃ s : GHuntSeat,
    ghuntSeatStatus s = GHuntSeatStatus.forcedDerived ∧
      s ≠ GHuntSeat.a2Coefficient

/-- **The folded grades.** The ratio seat stands in the census
registry graded `forcedDerived`, and its forced ratio
`−1 / |V|` stands graded `couplingInGravitySeatDerived` — the
first ratio in the registry to grade as a derived coupling in
a gravity seat. A definition read off `GHuntPin`'s frozen
grades, stated as a theorem in `ghunt_a2_grade`'s pattern. -/
theorem ghunt_ratio_seat_grade :
    ghuntSeatStatus GHuntSeat.ratioSeat
        = GHuntSeatStatus.forcedDerived ∧
    ghuntRatioGrade GHuntForcedRatio.poissonCouplingRatio
        = GHuntRatioGrade.couplingInGravitySeatDerived :=
  ⟨rfl, rfl⟩

/-- **A derived mover is found.** The derived-shape mover form
is inhabited — by the ratio seat, on its frozen registry
grade. (Its imported-shape sibling remains empty:
`ghunt_verdict_no_mover`.) -/
theorem ghunt_derived_mover_found :
    ghuntDialTwoDerivedMoverForm :=
  ⟨GHuntSeat.ratioSeat, rfl, by decide⟩

/-- **The ratio seat's registry card.** One theorem citing the
proved bricks (K-GHUNT-DUP: cited, never re-proved): the
folded registry grades; the derived mover form inhabited; the
imported mover form still empty (`ghunt_verdict_no_mover` —
every pre-existing registry verdict undisturbed); the mover
form holding at the ratio seat at a general finite seat
(`ratioSeat_mover_form_holds`); the mover form at `Fin 3`
with `−1/3` displayed (`ratioSeat_mover_form_fin3`); and the
ancestry card's three canonical grades
(`ratioSeat_ancestry_card`, whose backing theorems and whose
`δₛ` atom ruling stand on that module's face). Gate 1 of the
G-hunt register is satisfied by this seat at census grade;
the D2-audit register (D2-0..D2-6, the D2-4 hole) is not
discharged by anything here. Dial 2 = 0; the dial moves on
Zero's ruling over a proved mover, and this card is the
proved mover's registry face. -/
theorem dial_two_ratio_seat_card [Nonempty V] :
    ghuntSeatStatus GHuntSeat.ratioSeat
        = GHuntSeatStatus.forcedDerived ∧
    ghuntRatioGrade GHuntForcedRatio.poissonCouplingRatio
        = GHuntRatioGrade.couplingInGravitySeatDerived ∧
    ghuntDialTwoDerivedMoverForm ∧
    ¬ ghuntDialTwoMoverForm ∧
    ratioSeatMoverForm (V := V) ∧
    (∀ s : Fin 3,
      (∃ κ₁ κ₂ φ, ratioSeatSolves s κ₁ κ₂ φ) ∧
      (∀ κ₁ κ₂ φ, ratioSeatSolves s κ₁ κ₂ φ → κ₂ ≠ 0 →
        κ₁ / κ₂ = -1/3)) ∧
    (ratioAncestryGrade RatioPairComponent.rho1
        = RatioAncestryGrade.kernelForced ∧
     ratioAncestryGrade RatioPairComponent.rho2
        = RatioAncestryGrade.basisForced ∧
     ratioAncestryGrade RatioPairComponent.pair
        = RatioAncestryGrade.pairForced) :=
  ⟨rfl, rfl, ghunt_derived_mover_found, ghunt_verdict_no_mover,
    ratioSeat_mover_form_holds, ratioSeat_mover_form_fin3,
    rfl, rfl, rfl⟩

end ThetLogos
