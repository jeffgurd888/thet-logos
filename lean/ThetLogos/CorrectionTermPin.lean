import Mathlib.Tactic
import ThetLogos.GravityShadowPin

/-!
# ThetLogos.CorrectionTermPin — P-A: the correction term, interrogated (T5)

Commissioned by Zero, 2026-11-26 (the Next-Level Predictions board:
"fire all lanes" → "we can wait" → "open the lanes"). Scope of
record: `~/workspace/your_files/next-level-predictions-scope-DRAFT-2026-11-26.md`,
line P-A, from the corpus once-over's hunt #5
(`~/workspace/your_files/corpus-once-over-CLUES-2026-11-26.md`, clue 3):
Shaped-Rim died in both field regimes — K-RIM4-NONE fired for
unrestricted fields and for support-restricted fields — and the
only object that never died, in any brick, is S-2's outflow
correction term, currently dismissed as bookkeeping. This pin
takes the term itself as the object.

TIER: T5 line, NO CLAIM. The finite core is T1-or-kill. Dials 0/4
under every outcome — `dropVec` is not G (the standing
K-SHADOW-OBJECT fence), and a characterization of a finite
pairing's defect is not a gravity object, not a continuum
statement, not a physical theory.

## The object, pinned by import (never redefined here)

S-2 of the Shadow line (`GravityShadowPin`, census) proved the
adjoint pairing in its only true form at this seat
(`gravShadowPairing_corrected`): for every weighting `φ` and
every edge field `X`,

`∑ i, ∑ j, dropVec φ i j * X i j
  = (∑ i, φ i * diverge X i) − ∑ i, φ i * gravShadowOutflow X i`,

where `gravShadowOutflow X i = ∑ j, X i j` is the outflow of `X`
at `i` — what `X` sends out of `i`, gathered WITHOUT the
transpose `diverge` applies. The NAIVE pairing — the left side
equal to `∑ i, φ i * diverge X i` with no correction — is the
pairing whose exactness is in question; its failure at a pair
`(φ, X)` is measured by the DEFECT (`pairingDefect`, this brick),
and the correction functional (`pairingCorrection`) is the term
S-2 subtracts. Both names below are new; the object they name is
S-2's, imported.

What the Shaped-Rim line already banked about this term, cited
not re-proved: the pumped route's total injection IS this term
(`shapedRimPump_total`), and the pumped pairing is exact by
posting it back (`shapedRimPumpedPairing_exact`) — bookkeeping,
that line's own verdict. What no line has banked: whether the
term is the UNIQUE obstruction, whether universal exactness
fails exactly when it is nonzero, and whether it is genuinely a
boundary flux. Those are this pin's charges.

## The prediction and the honest form it is pinned in

P-A's prediction, scope wording: the correction term is the
*unique* boundary-flux obstruction to the pairing's exactness —
every obstruction factors through it, and it is nonzero exactly
when exactness fails.

The pinned form (Brick 0, `pairingCorrectionCharacterization`)
states that sentence in the strongest form the S-2 material
honestly supports, with one reading made explicit on the face:
"nonzero exactly when exactness fails" is pinned at the level
of the FUNCTIONAL — universal exactness (the naive identity for
every `φ`) fails iff `gravShadowOutflow X ≠ 0`. At a single pair
`(φ, X)` the correction can vanish by orthogonality (`φ ⊥`
outflow) while exactness still fails at other weightings; the
per-pair reading would be definitional, and this pin does not
sell a definition as a characterization. The four conjuncts:

1. **Factorization.** The defect IS the correction: every
   obstruction to the naive pairing, at every `(φ, X)`, is the
   correction functional — the defect depends on `X` only
   through `gravShadowOutflow X`.
2. **Uniqueness.** `gravShadowOutflow X` is the unique node
   function representing the defect as a pairing against `φ`:
   any `u` with `pairingCorrection φ X = ∑ i, φ i * u i` for all
   `φ` equals the outflow. (Hence two fields carry the same
   defect functional iff their outflows agree.)
3. **The exactness criterion.** The naive pairing is exact for
   every weighting iff the outflow vanishes identically.
4. **Boundary-flux form.** For antisymmetric `X` — the seat's
   currents — the correction read at a region's indicator IS a
   rim flux, negated: `pairingCorrection 1_S X =
   − gravShadowRimFlux S X`. The obstruction is a boundary
   flux, not an interior accident.

And the kill's first and third arms are pinned as seat
statements (`pairingCorrectionNontrivial`,
`pairingCorrectionRepresentativeFree`): the term does not
vanish identically at the seat, and it does not vanish by
passing to the canonical mean-zero representative of a
potential's constant class — it is nonzero already there.

## The kill, pre-registered (scope wording, verbatim)

**K-CORRECTION-TRIVIAL:** "if the term vanishes, is non-unique,
or is absorbed by a change of representative, the line is dead
and the term returns to bookkeeping at full rank." The verdict
brick either proves the characterization above — in which case
none of the three arms holds — or fires this kill naming the
arm, with a theorem-grade witness where the material supports
one.

## Brick map

- Brick 0 (this brick) — registration: the two functionals and
  the three pinned statements. 0 strict by design.
- Brick 1 — the exhibit at `Fin 3`: concrete fields, the
  outflow computed, the two seat statements witnessed.
- Brick 2 — the verdict: the characterization proved, or
  K-CORRECTION-TRIVIAL fired.
-/

namespace ThetLogos

section CorrectionTermRegistration

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The defect of the naive pairing at `(φ, X)`: how far the
divergence pairing `∑ i, φ i * diverge X i` overshoots the true
edge pairing `∑ i, ∑ j, dropVec φ i j * X i j`. The naive
identity is exact at `(φ, X)` iff this is zero. -/
def pairingDefect (φ : V → ℝ) (X : V → V → ℝ) : ℝ :=
  (∑ i, φ i * diverge X i) - ∑ i, ∑ j, dropVec φ i j * X i j

/-- The correction functional: S-2's outflow correction, as a
functional of the pair `(φ, X)` — the pairing of `φ` against
`gravShadowOutflow X` (imported from `GravityShadowPin`, not
redefined). This is the term `gravShadowPairing_corrected`
subtracts, and the term the Shaped-Rim pump re-injected
(`shapedRimPump_total`). -/
def pairingCorrection (φ : V → ℝ) (X : V → V → ℝ) : ℝ :=
  ∑ i, φ i * gravShadowOutflow X i

/-- **The pinned characterization (P-A's prediction, honest
form).** The outflow correction is the unique boundary-flux
obstruction to the naive pairing's exactness: (1) the defect
factors through it — defect equals correction at every pair;
(2) the outflow is the UNIQUE node function representing the
correction as a pairing against the weighting; (3) universal
exactness holds iff the outflow vanishes identically; (4) for
antisymmetric fields the correction at a region's indicator is
the negated rim flux across the region's boundary. Registered
as a statement only in this brick — proved or killed in
Brick 2. -/
def pairingCorrectionCharacterization : Prop :=
  (∀ (φ : V → ℝ) (X : V → V → ℝ),
    pairingDefect φ X = pairingCorrection φ X) ∧
  (∀ (X : V → V → ℝ) (u : V → ℝ),
    (∀ φ : V → ℝ, pairingCorrection φ X = ∑ i, φ i * u i) →
      u = gravShadowOutflow X) ∧
  (∀ X : V → V → ℝ,
    (∀ φ : V → ℝ, (∑ i, ∑ j, dropVec φ i j * X i j)
      = ∑ i, φ i * diverge X i) ↔ gravShadowOutflow X = 0) ∧
  (∀ (X : V → V → ℝ), (∀ i j, X j i = - X i j) →
    ∀ S : Finset V,
      pairingCorrection (fun i => if i ∈ S then 1 else 0) X
        = - gravShadowRimFlux S X)

end CorrectionTermRegistration

section CorrectionTermSeatPins

/-- **Seat nontriviality (K-CORRECTION-TRIVIAL, first arm,
negated).** At the Shadow seat `Fin 3` there are a weighting
and an edge field whose correction is nonzero: the term does
not vanish identically. Registered as a statement only in
this brick — witnessed in Brick 1. -/
def pairingCorrectionNontrivial : Prop :=
  ∃ (φ : Fin 3 → ℝ) (X : Fin 3 → Fin 3 → ℝ), pairingCorrection φ X ≠ 0

/-- **Representative-freedom at the seat (K-CORRECTION-TRIVIAL,
third arm, negated).** A potential is a constant class; its
canonical representative is the mean-zero one (S-1's exhibited
potential is one). The correction is already nonzero at a
mean-zero weighting: it is not an artifact absorbed by the
choice of representative. Registered as a statement only in
this brick — witnessed in Brick 1. -/
def pairingCorrectionRepresentativeFree : Prop :=
  ∃ (φ : Fin 3 → ℝ) (X : Fin 3 → Fin 3 → ℝ),
    (∑ i, φ i) = 0 ∧ pairingCorrection φ X ≠ 0

end CorrectionTermSeatPins

/-! ## Brick 1 — the exhibit at the seat

Two concrete fields on `Fin 3`, computed end to end.

- `corrExhibitField` — a single unit sent `0 → 1`. Its outflow
  is `(1, 0, 0)`: the correction read at the constant weighting
  `1` is `1 ≠ 0`, witnessing `pairingCorrectionNontrivial`
  (the kill's first arm fails at the seat). Read at S-1's
  exhibited potential `gravShadowExhibitPotential = (2/9, −1/9,
  −1/9)` — a mean-zero weighting, the canonical representative
  of its constant class — the correction is `2/9 ≠ 0`,
  witnessing `pairingCorrectionRepresentativeFree`: the term
  survives the passage to the mean-zero representative, so it
  is not absorbed by a change of representative.
- `corrExhibitCurrent` — the unit current on the edge `0 ↔ 1`,
  antisymmetric. Its outflow is `(1, −1, 0)`; the correction at
  the indicator of the singleton region `{0}` is `1`, and the
  rim flux of the current across `{0}`'s boundary is `−1`:
  the correction at a region's indicator is the negated rim
  flux, computed here at the smallest region before Brick 2
  proves it for every region and every current.
-/

section CorrectionTermExhibit

/-- The unit edge field: a single unit sent `0 → 1`, nothing
else. The simplest field with nonzero outflow. -/
def corrExhibitField : Fin 3 → Fin 3 → ℝ :=
  fun i j => if i = 0 ∧ j = 1 then 1 else 0

/-- The unit current on the edge `0 ↔ 1`: one unit flowing
`0 → 1`, the reverse entry carrying `−1` — antisymmetric, one
of the seat's currents. -/
def corrExhibitCurrent : Fin 3 → Fin 3 → ℝ :=
  fun i j => if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 0 then -1 else 0

/-- The exhibit field's outflow, computed: `(1, 0, 0)` — the
unit sent from `0` is gathered at `0`, and nothing leaves the
rim nodes. -/
theorem corrExhibitField_outflow :
    gravShadowOutflow corrExhibitField 0 = 1 ∧
    gravShadowOutflow corrExhibitField 1 = 0 ∧
    gravShadowOutflow corrExhibitField 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    show (∑ j, corrExhibitField _ j) = _ <;>
    rw [Fin.sum_univ_three] <;>
    simp [corrExhibitField]

/-- **Witness, first arm.** `pairingCorrectionNontrivial`
holds: at the constant weighting `1` and the exhibit field,
the correction is `1 ≠ 0`. The term does not vanish
identically at the seat. -/
theorem pairingCorrectionNontrivial_proved :
    pairingCorrectionNontrivial := by
  refine ⟨fun _ => 1, corrExhibitField, ?_⟩
  obtain ⟨h0, h1, h2⟩ := corrExhibitField_outflow
  have hcorr : pairingCorrection (fun _ => (1 : ℝ)) corrExhibitField = 1 := by
    unfold pairingCorrection
    rw [Fin.sum_univ_three, h0, h1, h2]
    norm_num
  rw [hcorr]
  norm_num

/-- S-1's exhibited potential totals zero — the mean-zero
representative of its constant class, read off its banked
seat-by-seat values. -/
theorem corrExhibitPotential_sum_eq_zero :
    ∑ i, gravShadowExhibitPotential i = 0 := by
  rw [Fin.sum_univ_three]
  obtain ⟨h0, h1, h2⟩ := gravShadowExhibitPotential_values
  rw [h0, h1, h2]
  norm_num

/-- **Witness, third arm.** `pairingCorrectionRepresentativeFree`
holds: at the mean-zero exhibited potential and the exhibit
field, the correction is `2/9 ≠ 0`. The term is already nonzero
on the canonical representative — no change of representative
absorbs it. -/
theorem pairingCorrectionRepresentativeFree_proved :
    pairingCorrectionRepresentativeFree := by
  refine ⟨gravShadowExhibitPotential, corrExhibitField,
    corrExhibitPotential_sum_eq_zero, ?_⟩
  obtain ⟨h0, h1, h2⟩ := corrExhibitField_outflow
  have hcorr : pairingCorrection gravShadowExhibitPotential
      corrExhibitField = 2 / 9 := by
    unfold pairingCorrection
    rw [Fin.sum_univ_three, h0, h1, h2,
      gravShadowExhibitPotential_values.1]
    norm_num
  rw [hcorr]
  norm_num

/-- The exhibit current is antisymmetric: reversing any edge
negates its entry. -/
theorem corrExhibitCurrent_antisymm :
    ∀ i j, corrExhibitCurrent j i = - corrExhibitCurrent i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [corrExhibitCurrent]

/-- The exhibit current's outflow, computed: `(1, −1, 0)` —
what leaves `0` arrives at `1`; the current is conserved, as a
current must be, and its outflow is not zero. -/
theorem corrExhibitCurrent_outflow :
    gravShadowOutflow corrExhibitCurrent 0 = 1 ∧
    gravShadowOutflow corrExhibitCurrent 1 = -1 ∧
    gravShadowOutflow corrExhibitCurrent 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    show (∑ j, corrExhibitCurrent _ j) = _ <;>
    rw [Fin.sum_univ_three] <;>
    simp [corrExhibitCurrent]

/-- **The rim exhibit.** At the singleton region `{0}` and the
exhibit current: the correction read at the region's indicator
is `1`, and the rim flux across the region's boundary is `−1`
— the correction at an indicator is the negated rim flux,
computed at the smallest region. Brick 2 proves this for every
region and every antisymmetric field. -/
theorem corrExhibitCurrent_rim :
    pairingCorrection (fun i => if i ∈ ({0} : Finset (Fin 3)) then 1 else 0)
        corrExhibitCurrent = 1 ∧
    gravShadowRimFlux {0} corrExhibitCurrent = -1 := by
  obtain ⟨h0, h1, h2⟩ := corrExhibitCurrent_outflow
  constructor
  · unfold pairingCorrection
    rw [Fin.sum_univ_three, h0, h1, h2]
    norm_num
  · have hcomp : ({0} : Finset (Fin 3))ᶜ = {1, 2} := by decide
    show (∑ i ∈ ({0} : Finset (Fin 3)),
      ∑ j ∈ ({0} : Finset (Fin 3))ᶜ, corrExhibitCurrent j i) = -1
    rw [Finset.sum_singleton, hcomp, Finset.sum_pair (by norm_num)]
    simp [corrExhibitCurrent]

end CorrectionTermExhibit

/-! ## Brick 2 — the verdict

**The characterization is PROVED; K-CORRECTION-TRIVIAL does
not fire.** All four conjuncts of Brick 0's pinned statement
are theorems below (`pairingCorrectionCharacterization_holds`
assembles them):

1. **Factorization** (`pairingDefect_eq_pairingCorrection`):
   the defect of the naive pairing at every `(φ, X)` IS the
   correction — S-2's identity read as a statement about the
   defect. This conjunct is the banked identity restated, and
   the face says so; the characterization's new content is
   conjuncts 2–4.
2. **Uniqueness** (`pairingCorrection_unique`): the outflow is
   the unique node function representing the correction as a
   pairing against the weighting — read off at the
   single-support test weightings (`pairingCorrectionTest`),
   where the correction at `i` is the outflow at `i` itself.
   Hence (`pairingCorrection_inj`) two fields carry the same
   defect functional iff their outflows agree: the obstruction
   data is exactly the outflow, no more and no less.
3. **The exactness criterion**
   (`pairing_exact_iff_outflow_eq_zero`): the naive pairing is
   exact for every weighting iff the outflow vanishes
   identically. Universal exactness fails exactly when the
   correction functional is nonzero — the scope's sentence,
   in the functional-level form Brick 0 pinned on its face.
4. **Boundary-flux form**
   (`pairingCorrection_indicator_eq_neg_rimFlux`): for
   antisymmetric fields the correction at a region's indicator
   is the negated rim flux across the region's boundary —
   Brick 1's singleton computation, proved for every region.
   The obstruction is a boundary flux functional.

Against the kill's three arms, at full rank: the term does
not vanish (Brick 1: correction `1` at the constant weighting,
`2/9` at the mean-zero potential); it is not non-unique
(conjunct 2); it is not absorbed by a change of representative
(Brick 1: nonzero already on the canonical mean-zero
representative). The correction term is therefore NOT
bookkeeping: it is the unique boundary-flux obstruction to
the pairing's exactness, characterized. The pumped route's
verdict stands untouched — re-injecting the term balances the
books by construction — but what the pump re-injects is now a
characterized object, not a discrepancy. Dials 0/4: this is a
theorem about a finite pairing, not a gravity object.
-/

section CorrectionTermVerdict

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The single-support test weighting at `i`: `1` at `i`,
`0` elsewhere. Read against any node function it returns the
function's value at `i` — the probe that makes uniqueness a
computation. -/
def pairingCorrectionTest (i : V) : V → ℝ :=
  fun j => if j = i then 1 else 0

/-- The test weighting reads off values: pairing it against
any node function `w` (in the correction's shape) returns
`w i`. -/
theorem pairingCorrection_test_eval (w : V → ℝ) (i : V) :
    (∑ j, pairingCorrectionTest i j * w j) = w i := by
  have hterm : ∀ j, pairingCorrectionTest i j * w j
      = if j = i then w j else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp [pairingCorrectionTest]
    · simp [pairingCorrectionTest, hji]
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_ite_eq']
  simp

/-- **Conjunct 1 — factorization.** The defect of the naive
pairing at every pair `(φ, X)` IS the outflow correction.
This is S-2's corrected identity (`gravShadowPairing_corrected`,
cited) read as a statement about the defect — the hinge the
other conjuncts hang on, labelled as the restatement it is. -/
theorem pairingDefect_eq_pairingCorrection (φ : V → ℝ) (X : V → V → ℝ) :
    pairingDefect φ X = pairingCorrection φ X := by
  have h := gravShadowPairing_corrected φ X
  unfold pairingDefect pairingCorrection
  linarith [h]

/-- **Conjunct 2 — uniqueness.** `gravShadowOutflow X` is the
unique node function representing the correction as a pairing
against the weighting: any `u` with
`pairingCorrection φ X = ∑ i, φ i * u i` for every `φ` equals
the outflow. Probed at the single-support test weightings,
where the correction reads the representing value off
directly. -/
theorem pairingCorrection_unique (X : V → V → ℝ) (u : V → ℝ)
    (h : ∀ φ : V → ℝ, pairingCorrection φ X = ∑ i, φ i * u i) :
    u = gravShadowOutflow X := by
  funext i
  have hi := h (pairingCorrectionTest i)
  have hL : pairingCorrection (pairingCorrectionTest i) X
      = gravShadowOutflow X i :=
    pairingCorrection_test_eval (gravShadowOutflow X) i
  have hR : (∑ j, pairingCorrectionTest i j * u j) = u i :=
    pairingCorrection_test_eval u i
  rw [hL, hR] at hi
  exact hi.symm

/-- **Uniqueness, functional form.** Two edge fields carry
the same correction functional — the same obstruction at
every weighting — iff their outflows agree. The obstruction
data is exactly the outflow vector. -/
theorem pairingCorrection_inj (X Y : V → V → ℝ)
    (h : ∀ φ : V → ℝ, pairingCorrection φ X = pairingCorrection φ Y) :
    gravShadowOutflow X = gravShadowOutflow Y :=
  (pairingCorrection_unique X (gravShadowOutflow Y) (fun φ => h φ)).symm

/-- **Conjunct 3 — the exactness criterion.** The naive
pairing is exact for every weighting iff the outflow vanishes
identically: universal exactness fails exactly when the
correction functional is nonzero. (The Shaped-Rim line's R-1
decided the dual question — exactness for every field at a
single potential iff the potential is zero; this is the
field-side criterion that line did not state.) -/
theorem pairing_exact_iff_outflow_eq_zero (X : V → V → ℝ) :
    (∀ φ : V → ℝ, (∑ i, ∑ j, dropVec φ i j * X i j)
      = ∑ i, φ i * diverge X i) ↔ gravShadowOutflow X = 0 := by
  constructor
  · intro h
    have hzero : ∀ φ : V → ℝ,
        pairingCorrection φ X = ∑ i, φ i * (0 : V → ℝ) i := by
      intro φ
      have hdef := pairingDefect_eq_pairingCorrection φ X
      have hφ := h φ
      unfold pairingDefect at hdef
      have hcorr : pairingCorrection φ X = 0 := by linarith [hdef, hφ]
      rw [hcorr]
      simp
    exact (pairingCorrection_unique X 0 hzero).symm
  · intro h φ
    have hdef := pairingDefect_eq_pairingCorrection φ X
    have hcorr : pairingCorrection φ X = 0 := by
      simp [pairingCorrection, h]
    unfold pairingDefect at hdef
    linarith [hdef, hcorr]

/-- **Conjunct 4 — the boundary-flux form.** For an
antisymmetric edge field — a current — the correction read at
a region's indicator is the negated rim flux across the
region's boundary: the obstruction, evaluated on a region, is
exactly what flows across its rim. Proved from S-2's rim
theorem (`gravShadowDivergence_rim`, cited): under
antisymmetry the outflow is the negated divergence, the
correction at the indicator is the region total of the
outflow, and the region total of the divergence is the rim
flux. -/
theorem pairingCorrection_indicator_eq_neg_rimFlux (X : V → V → ℝ)
    (hX : ∀ i j, X j i = - X i j) (S : Finset V) :
    pairingCorrection (fun i => if i ∈ S then (1 : ℝ) else 0) X
      = - gravShadowRimFlux S X := by
  have hdiv : ∀ i, gravShadowOutflow X i = - diverge X i := by
    intro i
    show (∑ j, X i j) = - diverge X i
    rw [diverge_apply, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact hX j i
  have hterm : ∀ i, (if i ∈ S then (1 : ℝ) else 0) * gravShadowOutflow X i
      = if i ∈ S then gravShadowOutflow X i else 0 := by
    intro i
    by_cases hi : i ∈ S <;> simp [hi]
  have hstep : pairingCorrection (fun i => if i ∈ S then (1 : ℝ) else 0) X
      = ∑ i ∈ S, gravShadowOutflow X i := by
    show (∑ i, (if i ∈ S then (1 : ℝ) else 0) * gravShadowOutflow X i)
        = ∑ i ∈ S, gravShadowOutflow X i
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hstep, Finset.sum_congr rfl (fun i _ => hdiv i),
    Finset.sum_neg_distrib, gravShadowDivergence_rim X hX S]

/-- **The verdict.** Brick 0's pinned characterization holds:
the outflow correction is the unique boundary-flux
obstruction to the naive pairing's exactness. Assembled from
conjuncts 1–4 above; the kill's remaining arms are discharged
by Brick 1's witnesses. **K-CORRECTION-TRIVIAL does not
fire.** -/
theorem pairingCorrectionCharacterization_holds :
    pairingCorrectionCharacterization (V := V) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro φ X
    exact pairingDefect_eq_pairingCorrection φ X
  · intro X u h
    exact pairingCorrection_unique X u h
  · intro X
    exact pairing_exact_iff_outflow_eq_zero X
  · intro X hX S
    exact pairingCorrection_indicator_eq_neg_rimFlux X hX S

end CorrectionTermVerdict

end ThetLogos
