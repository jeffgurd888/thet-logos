import ThetLogos.ShadowHelmholtzCompletion

/-!
# ThetLogos.AbsorptionExhibitPin — P-D: the Absorption Exhibit

Lane: P-D of the Next-Level Predictions board (Zero's commission
2026-11-26; scope of record:
`~/workspace/your_files/next-level-predictions-scope-DRAFT-2026-11-26.md`).
Working module name only — final naming is Zero's hand.

TIER: T5 design study made finite. NO CLAIM. Dial-ineligible:
dials stay 0/4 under EVERY outcome of this lane, including total
success. The physics reading — Zero's seeing of 2026-11-26:
gravity as density of acoustic absorption, a tennis ball against
a cue ball, the absorbing surface set by thermal expansion vs
contraction — stays FRONTIER under every outcome. Nothing below
constructs a gravity object, an absorption law, or a continuum
field; the lane tests one finite statement about one finite
quantity, registered below with its kill before any brick fired.

## K-ABSORPTION — registered verbatim at this firing

**K-ABSORPTION (pre-registered):** representative-dependence =
S-1 in a new coat (L15), line dead at the finite level. Physics
reading stays FRONTIER under every outcome.

## The prediction under test (finite only)

An absorption weighting on a finite seat is
representative-independent: the absorption-weighted shadow
quantity of an edge field takes the same value on every
representative of the field's Helmholtz class.

## The pinned objects (Brick 0 — registration, 0 strict by design)

(a) **The absorption weighting.** A per-node surface parameter
`s : V → ℝ` — the finite STAND-IN for the thermally-set absorbing
surface (expansion reads as larger `s`, contraction as smaller).
It is a stand-in, labelled as such: no thermal quantity is
computed anywhere in this lane. REGISTERED RULE: the absorption
weight at a node is its surface parameter itself — weight ∝ s
with proportionality constant 1 (the linear rule; `absWeight`).

(b) **The representative notion (per P-B).** Two edge fields are
representatives of one class when they differ by a gradient part:
`absRep X Y := ∃ ψ, Y = X + dropVec ψ`. By P-B
(`helmholtz_split_drop`, `helmholtz_unique_fields`), two
antisymmetric representatives of one class share the same
circulation part `Z` in the split `X = dropVec φ + Z`, and every
antisymmetric field has such a split — so "same class" here is
exactly P-B's "same circulation component."

(c) **The absorption-weighted shadow quantity.** P-B's weld
reading fixed what a field's shadow data IS: its circulation
data (`vortexComponent bd f X` — the field's circulation around
each face's boundary loop), because that data is unchanged when
the gradient part changes (`helmholtz_circulation_eq`). The
absorption-weighted shadow quantity is that same datum with each
boundary edge's contribution weighted by the absorption at the
edge's TAIL vertex — the vertex the edge leaves, whose surface
does the absorbing as the field crosses out of it:
`absComponent s bd f X`. At `s ≡ 1` it is `vortexComponent bd f X`
on the nose (proved in Brick 2), so the absorption weighting is
the ONLY new ingredient: any representative-dependence found
below is the weighting's own doing, not the seat's.

WHY NOT THE PAIRING AGAINST A POTENTIAL: the shadow pairing
`vortexPairing (dropVec φ) X` is representative-dependent in `X`
with NO absorption anywhere — shifting `X` by `dropVec ψ` moves
it by the energy pairing of `φ` and `ψ`. A kill fired on that
quantity would convict the pairing, not the absorption, so it
cannot isolate this line's question (L15 discipline: compare
against the requirement in its original words). The circulation
component is the tree's representative-independent shadow datum;
weighting IT is the absorption test.

THE S-1 TENSION, ON THE FACE: S-4's universality
(`gravShadowRelations_universal`) proves the shadow relations
hold for EVERY weighting — a shadow, by the corpus's own honesty
brick, is exactly what does not see the representative. A
purported shadow quantity that DOES see the representative is
therefore not a shadow quantity at all: it is the weighting
looking at the potential's presentation, S-1's phenomenon in a
new coat — which is precisely what K-ABSORPTION names.

## Brick map

- Brick 0 — this registration: `absWeight`, `absComponent`,
  `absRep`, `absIndependenceClaim`. 0 strict by design.
- Brick 1 — the exhibit at the smallest live seat: `Fin 4` with
  P-B's square face (the smallest seat carrying a nondegenerate
  face in `GraphFace` dress), a nonconstant absorption profile,
  and two genuine representatives whose weighted components are
  computed seat by seat.
- Brick 2 — the verdict: prove `absIndependenceClaim`, or fire
  K-ABSORPTION with the counterexample banked as a theorem,
  together with the exact boundary (where independence DOES
  hold) stated at full rank.

## Fences

- No gravity object, no `G`, no absorption law, no continuum
  limit, no thermal quantity computed. FRONTIER stays FRONTIER.
- Lane grade only; integration is the parent's ceremony.
-/

namespace ThetLogos

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The absorption weighting (registered rule).** The weight at
a node is its surface parameter itself: weight ∝ `s` with
proportionality constant 1 — the linear rule, registered here so
no later brick can quietly change it. `s` is a finite stand-in
for the thermally-set absorbing surface (see the header); no
thermal quantity is computed by this lane. -/
def absWeight (s : V → ℝ) : V → ℝ := s

/-- **The absorption-weighted shadow quantity.** The field `X`'s
circulation around the face `f`'s boundary loop
`a → b → c → d → a`, with each boundary edge's entry weighted by
the absorption weight at the edge's TAIL vertex — the vertex the
edge leaves. At the constant profile `s ≡ 1` this is
`vortexComponent bd f X` on the nose (Brick 2,
`absComponent_const`): P-B's representative-independent shadow
datum, with the absorption weighting as the only new ingredient.
-/
def absComponent (s : V → ℝ) {F : Type*} (bd : F → GraphFace V)
    (f : F) (X : V → V → ℝ) : ℝ :=
  absWeight s (bd f).a * X (bd f).a (bd f).b
    + absWeight s (bd f).b * X (bd f).b (bd f).c
    + absWeight s (bd f).c * X (bd f).c (bd f).d
    + absWeight s (bd f).d * X (bd f).d (bd f).a

/-- **Representatives of one class (per P-B).** `Y` is a
representative of `X`'s class when the two differ by a gradient
part — a drop field `dropVec ψ`. For antisymmetric fields this
is exactly "same circulation component": both split against the
same circulation part `Z`, by P-B's existence
(`helmholtz_split_drop`) and field-level uniqueness
(`helmholtz_unique_fields`). -/
def absRep (X Y : V → V → ℝ) : Prop := ∃ ψ : V → ℝ, Y = X + dropVec ψ

/-- **THE PREDICTION, pinned as one statement.** For every finite
seat, every absorption profile `s`, every face family (in
`Type`, where every face family this corpus uses lives) and
face, and every antisymmetric field `X`, every representative
`Y` of `X`'s class casts the same absorption-weighted shadow:
`absComponent s bd f X = absComponent s bd f Y`. This is the
statement Brick 2 proves or kills; K-ABSORPTION is registered
against it in the header, verbatim, before any brick fired. -/
def absIndependenceClaim : Prop :=
  ∀ (s : V → ℝ) {F : Type} (bd : F → GraphFace V) (f : F)
    (X Y : V → V → ℝ),
    (∀ i j, X j i = - X i j) → absRep X Y →
    absComponent s bd f X = absComponent s bd f Y

/-! ## Brick 1 — the exhibit at the smallest live seat

THE SEAT: `Fin 4` with P-B's square face (`vortexSquareFace`,
boundary loop `0 → 1 → 2 → 3 → 0`, family
`vortexSquareBoundary`) — the smallest seat carrying a
nondegenerate face in `GraphFace` dress (the `Fin 3` triangle
carries no nondegenerate quadruple face; V-1's header records
the seat decision). The question is live here: representatives
genuinely differ (the loop field plus a nonzero drop field), and
the absorption profile is nonconstant.

THE PROFILE: node `0` carries surface `2` — the expanded
surface, the tennis ball — and nodes `1, 2, 3` carry `1` — the
contracted surfaces, cue balls. THE FIELD: the unit circulation
around the square loop, a pure circulation part (antisymmetric,
divergence-free: its own representative, gradient part zero).
THE SHIFT: the potential `ψ = (1, 0, 0, 0)`, concentrated at the
expanded node; `loop + dropVec ψ` is a second representative of
the same class, by `absRep` with witness `ψ` itself.

THE READINGS, computed below seat by seat: the loop's
absorption-weighted component is `5` (the expanded node
contributes `2 · 1`, the rest `1 · 1` each); the shifted
representative's is `4` — the drop kills the expanded node's
edge (`1 + (0 − 1) = 0`) and doubles the closing edge
(`1 + (1 − 0) = 2`), and the weighting prices those changes
differently because the surface differs. Same class, same
circulation part, different absorption-weighted shadow. Brick 2
banks the consequence. -/

/-- The exhibit's absorption profile on `Fin 4`: node `0`
carries surface `2` (expanded — the tennis ball), nodes `1, 2, 3`
carry `1` (contracted — cue balls). Nonconstant, as the question
requires; the constant case is Brick 2's separate boundary. -/
def absExhibitProfile : Fin 4 → ℝ := fun i => if i = 0 then 2 else 1

/-- The exhibit's representative shift: the potential
`ψ = (1, 0, 0, 0)`, concentrated at the expanded node. Its drop
field is the gradient part by which the two exhibited
representatives differ. -/
def absExhibitShift : Fin 4 → ℝ := fun i => if i = 0 then 1 else 0

/-- The exhibit's circulation field: one unit of current around
the square face's boundary loop `0 → 1 → 2 → 3 → 0` — entry `1`
on each forward loop edge, `-1` on each reverse edge, `0`
elsewhere. Antisymmetric by construction and divergence-free
(one unit arrives, one unit leaves, at every node): a pure
circulation part, its own representative with gradient part
zero. -/
def absExhibitLoop : Fin 4 → Fin 4 → ℝ := fun i j =>
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3)
      ∨ (i = 3 ∧ j = 0) then 1
  else if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 2)
      ∨ (i = 0 ∧ j = 3) then -1
  else 0

/-- The loop field is antisymmetric: reversing any edge negates
its entry — checked over all sixteen ordered pairs. -/
theorem absExhibitLoop_antisymm :
    ∀ i j, absExhibitLoop j i = - absExhibitLoop i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [absExhibitLoop]

/-- The loop field is divergence-free at every node: one unit
arrives and one unit leaves — a circulation in the seat's exact
sense, hence a genuine circulation part for the class it
represents. -/
theorem absExhibitLoop_diverge_zero :
    ∀ i, diverge absExhibitLoop i = 0 := by
  intro i
  fin_cases i <;> simp [diverge, Fin.sum_univ_four, absExhibitLoop]

/-- **The exhibit, first representative.** The loop field's
absorption-weighted component at the square face is `5`:
`2·1 + 1·1 + 1·1 + 1·1`, the expanded node's edge priced at its
surface `2`. -/
theorem absComponent_exhibit_loop :
    absComponent absExhibitProfile vortexSquareBoundary ()
      absExhibitLoop = 5 := by
  norm_num [absComponent, absWeight, vortexSquareBoundary,
    vortexSquareFace, absExhibitProfile, absExhibitLoop]

/-- **The exhibit, second representative.** The shifted
representative `loop + dropVec ψ` — the same class, the same
circulation part — has absorption-weighted component `4`:
`2·0 + 1·1 + 1·1 + 1·2`. The drop field zeroes the expanded
node's edge and doubles the closing edge, and the weighting
prices the two changes differently. Kernel-checked: the two
representatives' absorption-weighted shadows differ. -/
theorem absComponent_exhibit_shifted :
    absComponent absExhibitProfile vortexSquareBoundary ()
      (absExhibitLoop + dropVec absExhibitShift) = 4 := by
  norm_num [absComponent, absWeight, vortexSquareBoundary,
    vortexSquareFace, absExhibitProfile, absExhibitLoop,
    absExhibitShift, dropVec_apply]

/-! ## Brick 2 — the verdict

K-ABSORPTION FIRES. Brick 1's two kernel-checked readings —
`5` on the loop field, `4` on its shifted representative — are
two values of the pinned quantity on one class, so the pinned
claim is false (`absIndependenceClaim_false` below): the
absorption-weighted shadow quantity DOES see the representative.
By the kill's registered text, the line is dead at the finite
level: the absorption weighting, read as a shadow, is S-1's
phenomenon in a new coat — the weighting looking at the
potential's presentation, not at the field's circulation class.

The verdict is not a shrug, and its boundary is proved, not
asserted:

- **The defect formula** (`absComponent_dropVec`): the gradient
  part's contribution to the weighted component is exactly the
  potential paired against the weight's own drops around the
  loop — `φ a·(s d − s a) + φ b·(s a − s b) + φ c·(s b − s c) +
  φ d·(s c − s d)`. With additivity (`absComponent_add`), every
  representative's reading is the circulation part's reading
  plus this defect. The defect vanishes for all `φ` iff the
  weight is constant on the loop's vertices.
- **The boundary** (`absComponent_const`,
  `absComponent_const_independent`): at a CONSTANT profile the
  weighted component is the scaled vortex component, and
  representative-independence HOLDS, for all fields and all
  representatives. Independence fails exactly where the profile
  varies — and the profile's variation is the absorption
  content itself (expanded surface vs contracted). So the
  finite statement the seeing survives as is the defect
  formula, not independence: the absorption read is a
  representative-DEPENDENT functional whose dependence is
  completely characterized. As a shadow quantity the line is
  dead (K-ABSORPTION); the physics reading was FRONTIER before
  this lane and stays FRONTIER after it — nothing here prices
  it either way. -/

/-- Additivity of the absorption-weighted component in the
field: the weighted circulation of a sum is the sum of the
weighted circulations. -/
theorem absComponent_add {F : Type*} (bd : F → GraphFace V)
    (f : F) (s : V → ℝ) (X Y : V → V → ℝ) :
    absComponent s bd f (X + Y)
      = absComponent s bd f X + absComponent s bd f Y := by
  simp only [absComponent, Pi.add_apply]
  ring

/-- **The defect formula.** A gradient part's contribution to
the absorption-weighted component is the potential paired
against the absorption weight's own drops around the face's
boundary loop: `φ a·(s d − s a) + φ b·(s a − s b) + φ c·(s b −
s c) + φ d·(s c − s d)`, writing `s v` for `absWeight s v`. The
unweighted circulation telescopes because the weight's drops
are absent (constant weight `1`); the absorption weighting
puts them back, and this is exactly — all of — what a change
of representative can move. -/
theorem absComponent_dropVec {F : Type*} (bd : F → GraphFace V)
    (f : F) (s : V → ℝ) (φ : V → ℝ) :
    absComponent s bd f (dropVec φ)
      = φ (bd f).a * (absWeight s (bd f).d - absWeight s (bd f).a)
        + φ (bd f).b * (absWeight s (bd f).a - absWeight s (bd f).b)
        + φ (bd f).c * (absWeight s (bd f).b - absWeight s (bd f).c)
        + φ (bd f).d * (absWeight s (bd f).c - absWeight s (bd f).d) := by
  simp only [absComponent, dropVec_apply]
  ring

/-- At a constant absorption profile, the weighted component is
the unweighted vortex component scaled by the constant — the
reduction registered in Brick 0, at the constant `1` and at
every constant. -/
theorem absComponent_const {F : Type*} (bd : F → GraphFace V)
    (f : F) (c : ℝ) (X : V → V → ℝ) :
    absComponent (fun _ => c) bd f X
      = c * vortexComponent bd f X := by
  simp only [absComponent, absWeight, vortexComponent,
    edgeCirculation]
  ring

/-- **The boundary of the verdict.** At a CONSTANT absorption
profile, representative-independence HOLDS — for every field
and every representative, with no antisymmetry hypothesis: the
weighted component is the scaled vortex component, and the
vortex component does not see drop fields
(`vortexComponent_dropVec`, P-B). Independence therefore fails
only where the profile genuinely varies around the loop; the
dependence the kill exhibits is exactly the profile's
variation, no more and no less. -/
theorem absComponent_const_independent {F : Type*}
    (bd : F → GraphFace V) (f : F) (c : ℝ) (X Y : V → V → ℝ)
    (h : absRep X Y) :
    absComponent (fun _ => c) bd f X
      = absComponent (fun _ => c) bd f Y := by
  obtain ⟨ψ, rfl⟩ := h
  rw [absComponent_const, absComponent_const]
  have hadd : vortexComponent bd f (X + dropVec ψ)
      = vortexComponent bd f X
        + vortexComponent bd f (dropVec ψ) := by
    simp only [vortexComponent, edgeCirculation, Pi.add_apply]
    ring
  rw [hadd, vortexComponent_dropVec, add_zero]

/-- **K-ABSORPTION — FIRED, at full rank.** The pinned claim
`absIndependenceClaim` is FALSE at the `Fin 4` seat, by proof:
were it true, Brick 1's two representatives of one class — the
loop field (antisymmetric, `absExhibitLoop_antisymm`) and its
shift by `dropVec absExhibitShift` (a representative by
`absRep`, witness the shift itself) — would cast the same
absorption-weighted shadow; the kernel computed `5` and `4`.
Representative-dependence is therefore a theorem, not a
suspicion, and by the kill registered verbatim in this module's
header the P-D line is dead at the finite level: an
absorption-weighted shadow is S-1 in a new coat (L15). The
physics reading stays FRONTIER under this outcome, exactly as
registered. Dials 0/4; no gravity object, no absorption law,
no continuum statement is made or touched by this verdict. -/
theorem absIndependenceClaim_false :
    ¬ absIndependenceClaim (V := Fin 4) := by
  intro h
  unfold absIndependenceClaim at h
  have hcon := h (F := Unit) absExhibitProfile vortexSquareBoundary ()
    absExhibitLoop (absExhibitLoop + dropVec absExhibitShift)
    absExhibitLoop_antisymm ⟨absExhibitShift, rfl⟩
  rw [absComponent_exhibit_loop, absComponent_exhibit_shifted]
    at hcon
  norm_num at hcon

end ThetLogos
