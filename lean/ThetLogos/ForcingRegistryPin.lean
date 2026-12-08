import Mathlib.Tactic
import ThetLogos.ThermalChargePoisson
import ThetLogos.DialTwoAncestryPin
import ThetLogos.FiniteEntropy
import ThetLogos.LatticeTransferCompact
import ThetLogos.LatticeVacuumSimple

/-!
# ThetLogos.ForcingRegistryPin — the forcing registry (lane grade)

Commissioned by Zero, 2026-12-07 20:54 EST (item 1 of the
next-focus program: "the number, the bridge, the cut") and fired
2026-12-07 21:13 EST ("build and fire all lanes"). The one brick
priced by the derived-number hunt scope
(`~/workspace/your_files/derived-number-hunt-scope-2026-12-07.md`,
§5). Lane-grade bank only; the census of record is not moved by
this brick. **NO CLAIM · dials 1/4 unchanged · Dial 1 = 0 ·
Dial 2 at Gate 1 of 4 (−1/|V| is not a value of G).**

## What this brick is

An audit instrument: an enumeration, at declaration granularity,
of every proved forcing-shaped statement in-tree — the hunt
scope's §1 mechanism (Poisson neutrality, two faces) and the §2
rows that carry the shape. Each entry is entered as (1) the
statement, **cited, never re-proved** (K-GHUNT-DUP discipline —
the card theorem below assembles the census theorems by direct
application and proves nothing over them); (2) its forced
quantity and the seat data that determines it, stated in this
face; (3) its ancestry grade, frozen in
`forcingEntryAncestryGrade`; (4) its empirical grade under the
empirical-validation scope's test standard (T1–T3), frozen in
`forcingEntryEmpiricalGrade` and stated on the entry here.

## The entries

1. **`poissonNeutrality`** — Face 1, the general forcing [T1,
   census]. `ThermalChargePoisson.exists_potential_iff_sum_eq_zero`:
   at a finite Poisson seat, a potential for a source `g` exists
   iff the total charge vanishes, `∑ i, g i = 0`. Forced
   quantity: the source's total; forced value: `0`. Seat data:
   the weight field `w` and the source `g`, both universally
   quantified. Ancestry: `inputFree`. Empirical grade: **(c)**.
2. **`poissonRatio`** — Face 2, the two-source ratio [T1,
   census]. `DialTwoAncestryPin.ratioSeat_solvable_iff_ratio_general_w`:
   the seat `L_w φ = κ₁ • 𝟙 + κ₂ • δₛ` is solvable iff
   `κ₁ * |V| + κ₂ = 0`, at every admissible `w`. Forced
   quantity: the ratio `κ₁/κ₂ = −1/|V|`. Seat data: `|V|`, the
   vertex-set cardinality. This is Face 1's specialization, not
   a second mechanism (the ratio pin cites Face 1 in both
   directions). Ancestry: `inputFree` — discharged at census
   grade by `DialTwoAncestryPin` (`ratioSeat_ancestry_card`).
   Empirical grade: **(c)** — no experiment measures a Poisson
   seat's coupling ratio; `−1/|V|` is NOT a value of G.
3. **`poissonUniqueness`** — uniqueness modulo constants [T1,
   census]. `ThermalChargePoisson.exists_add_const_of_laplacianOp_eq`:
   two potentials for the same charge differ by an additive
   constant. Forced quantity: the potential itself, determined
   up to exactly one constant. Seat data: `(w, f, f')`.
   Ancestry: `inputFree`. Empirical grade: **(c)**.
4. **`gibbsEntropyAtZero`** — the finite Gibbs-seat forcing
   [T1, internal]. `FiniteEntropy.entropyW_eq_log_card_iff`:
   a probability weight's entropy equals `log (card ι)` iff the
   weight is uniform. Forced quantity: the maximal entropy
   value, and the weight that attains it. Seat data: the
   carrier's cardinality. Ancestry: `inputFree`. Empirical
   grade: **(c)** — the quantity is the entropy of the corpus's
   own weight, judged by no apparatus.
5. **`transferGapAtZero`** — the gap forcing at `β = 0` [T1,
   internal]. `LatticeTransferCompact.transfer_gap_zero`: at
   zero coupling the transfer operator's spectrum lies in
   `{0, 1}`, so every non-vacuum spectral point has norm
   `≤ 1 − δ` with `δ = 1` admissible — the gap is exactly `1`.
   Forced quantity: the gap at `β = 0`. Seat data: the seat
   `(μG, ρ, N)` and a Hilbert basis, all carried as data.
   Ancestry: `inputFree`. Empirical grade: **(c)** — the
   identification bridge to any measured spectrum is MT-EV-6,
   pinned OPEN elsewhere; nothing here builds it.
6. **`vacuumUniqueness`** — vacuum simplicity at U(1) [T1,
   per-instance]. `LatticeVacuumSimple.vacuumSimpleU1_of_weld`:
   at every even `N ≥ 2` and every `β > 0`, the eigenvalue-`1`
   eigenspace of the circle transfer operator is exactly the
   vacuum line. Forced quantity: the vacuum's multiplicity,
   forced to one. Seat data: `(β, N)`. Ancestry: `inputFree`.
   Empirical grade: **(c)** — a forcing of multiplicity, not of
   a number nature prints.

**Every entry's empirical grade today is (c)**, and this face
says so in words, as the frozen grade function below says in
code: the corpus's forcing capacity and its measurable
counterparts are separately real and jointly empty (hunt scope
§4). MT-EV-1 — a derived number with no measured input in its
dependency cone, touching a measurable — remains OPEN and is
not manufactured by this registry.

**Ancestry discharge, stated honestly.** Each entry grades
`inputFree` on this evidence: every cited statement's binders
are seat data only — no measured mass, no PDG/CODATA constant,
no fitted parameter, no neighboring-seat substitution appears
in any cited statement (the Dial 1 acceptance certificate's §3
exclusions, applied as a statement-face test); Face 2's grade
additionally stands on `DialTwoAncestryPin`'s census-grade
cone audit; and this brick's own banking axiom check confirms
every theorem below on exactly the standard three axioms.

## Pre-registered kills, standing over this module

- **K-DN-COSTUME** — fires if any entry's "forcing" collapses,
  on inspection, to a definition restated (a computation on
  seat data presented as a determination of a free quantity).
  The hunt scope's §2 structural-integer rows (the ThreeGen /
  Census96 nullity 402, winding integers, the GoldenRatio
  family, `SumResonanceRatios`) are the standing temptation
  and are **excluded by name**: each is a computation on seat
  data, not a determination of a free quantity by seat data,
  and none is entered here.
- **K-DN-CONTACT** — fires on any text citing this registry,
  its count, or its existence as empirical progress,
  validation, or evidence toward any dial. It is a map of
  where forcing lives; every entry's empirical grade is (c).

## What this brick is not

It proves no new forcing, prints no new number, enrolls no
target, and moves no dial. Its completeness is relative to the
hunt scope's §2 inventory at HEAD `c3ee36a0` (ledger 230) — the
ceiling card is `forcingRegistryCeiling` below, a definition,
not a theorem. The closed doors of the hunt scope's §3 (Koide,
the α anchor, K-SM-SQUEEZE) are not re-opened here and no entry
is taken from behind any of them. **NO CLAIM · dials 1/4.**
-/

namespace ThetLogos

/-- **The registry's entries.** Every proved forcing-shaped
statement in-tree, at declaration granularity, per the
derived-number hunt scope's §2 inventory at HEAD `c3ee36a0`:
the one proved forcing mechanism (Poisson neutrality) in its
two faces, the Poisson uniqueness-modulo-constants, and the
three per-instance internal determinations that carry the
shape (Gibbs entropy at `β = 0`, the transfer gap at `β = 0`,
vacuum uniqueness at U(1)). The structural-integer rows are
excluded by name (K-DN-COSTUME; see the module face). -/
inductive ForcingRegistryEntry where
  | poissonNeutrality
  | poissonRatio
  | poissonUniqueness
  | gibbsEntropyAtZero
  | transferGapAtZero
  | vacuumUniqueness
  deriving DecidableEq, Repr

/-- **Ancestry grades** (in `RatioAncestryGrade`'s pattern):
`inputFree` — the entry's statement and ancestry carry no
measured mass, no PDG/CODATA constant, no fitted parameter, no
neighboring-seat substitution (the Dial 1 acceptance
certificate's §3 exclusions); `inputCarrying` — the negative
grade, available to the vocabulary and taken by no entry
today. -/
inductive ForcingAncestryGrade where
  | inputFree
  | inputCarrying
  deriving DecidableEq, Repr

/-- **The frozen ancestry grades**, read off the cited
statements under the criteria on the module face: every entry
grades `inputFree`. A definition: the record, stated once. -/
def forcingEntryAncestryGrade :
    ForcingRegistryEntry → ForcingAncestryGrade
  | _ => ForcingAncestryGrade.inputFree

/-- **Empirical grades** under the empirical-validation scope's
test standard (T1: the output is fixed before data is
consulted; T2: a named dataset judges it; T3: a miss is a
miss): `meetsTestStandard` is grade (a);
`statableWithMissingTerm` is grade (b);
`noMeasurableCounterpart` is grade (c) — the seat is not
identified with any physical system, so no experiment measures
the forced quantity. -/
inductive ForcingEmpiricalGrade where
  | meetsTestStandard
  | statableWithMissingTerm
  | noMeasurableCounterpart
  deriving DecidableEq, Repr

/-- **The frozen empirical grades**: every entry today is
grade (c), `noMeasurableCounterpart` — stated here in code as
the module face states it in words (K-DN-CONTACT: this grade
is part of the entry, and no citation of this registry may
drop it). A definition: the record, stated once. -/
def forcingEntryEmpiricalGrade :
    ForcingRegistryEntry → ForcingEmpiricalGrade
  | _ => ForcingEmpiricalGrade.noMeasurableCounterpart

/-- **The forcing registry card.** One theorem assembling the
registry (in `dial_two_ratio_seat_card`'s pattern): the two
frozen grade verdicts — every entry's ancestry `inputFree`,
every entry's empirical grade `noMeasurableCounterpart` (c) —
and the six entered statements, **cited, never re-proved**
(K-GHUNT-DUP): Face 1
(`exists_potential_iff_sum_eq_zero`), Face 2
(`ratioSeat_solvable_iff_ratio_general_w`), the uniqueness
modulo constants (`exists_add_const_of_laplacianOp_eq`), the
Gibbs entropy forcing (`entropyW_eq_log_card_iff`), the
transfer gap at `β = 0` (`transfer_gap_zero`), and vacuum
simplicity at U(1) (`vacuumSimpleU1_of_weld`). The card proves
no new forcing and prints no new number; it is the registry's
face, at lane grade. NO CLAIM; dials 1/4. -/
theorem forcing_registry_card :
    (∀ e : ForcingRegistryEntry,
      forcingEntryAncestryGrade e
        = ForcingAncestryGrade.inputFree) ∧
    (∀ e : ForcingRegistryEntry,
      forcingEntryEmpiricalGrade e
        = ForcingEmpiricalGrade.noMeasurableCounterpart) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ),
      (∀ i j, w i j = w j i) → (∀ i j, 0 ≤ w i j) →
      (∀ i j, i ≠ j → 0 < w i j) → ∀ (g : V → ℝ),
        (∃ f, laplacianOp w f = g) ↔ ∑ i, g i = 0) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (s : V)
      (κ₁ κ₂ : ℝ) (w : V → V → ℝ),
      (∀ i j, w i j = w j i) → (∀ i j, 0 ≤ w i j) →
      (∀ i j, i ≠ j → 0 < w i j) →
        ((∃ φ, laplacianOp w φ
            = κ₁ • ratioSeatRho1 + κ₂ • ratioSeatRho2 s)
          ↔ κ₁ * (Fintype.card V : ℝ) + κ₂ = 0)) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ),
      (∀ i j, w i j = w j i) → (∀ i j, 0 ≤ w i j) →
      (∀ i j, i ≠ j → 0 < w i j) → ∀ (f f' : V → ℝ),
        laplacianOp w f = laplacianOp w f' →
          ∃ c : ℝ, ∀ i, f' i = f i + c) ∧
    (∀ {ι : Type*} [Fintype ι] {w : ι → ℝ}, IsProbWeight w →
      (entropyW w = Real.log (Fintype.card ι : ℝ)
        ↔ ∀ i, w i = 1 / (Fintype.card ι : ℝ))) ∧
    (∀ {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G]
        [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
        [SecondCountableTopology G] {d : ℕ}
        (μG : MeasureTheory.Measure G)
        [MeasureTheory.IsProbabilityMeasure μG]
        [MeasureTheory.Measure.IsMulLeftInvariant μG]
        [MeasureTheory.Measure.IsMulRightInvariant μG]
        [MeasureTheory.Measure.IsInvInvariant μG]
        (ρ : G →* ↥(Matrix.unitaryGroup (Fin d) ℂ))
        {N : ℕ} [NeZero N] {ι : Type*} [Countable ι]
        (hN2 : 2 ≤ N) (hρcont : Continuous fun g => repMatrix ρ g)
        (hd : 0 < d)
        (b : HilbertBasis ι ℂ (osSpace (N := N) μG ρ 0)),
      ∃ δ > 0, ∀ lam ∈ spectrum ℂ (transferOp μG ρ hN2 hρcont 0),
        lam ≠ 1 → ‖lam‖ ≤ 1 - δ) ∧
    (∀ (β : ℝ) (hβ : 0 < β) {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
        (hN : Even N),
      VacuumSimpleU1 β hN2) := by
  refine ⟨fun e => by cases e <;> rfl,
    fun e => by cases e <;> rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V _ _ w hw hw0 hpos g
    exact exists_potential_iff_sum_eq_zero w hw hw0 hpos g
  · intro V _ _ s κ₁ κ₂ w hw hw0 hpos
    exact ratioSeat_solvable_iff_ratio_general_w s κ₁ κ₂ w hw hw0 hpos
  · intro V _ _ w hw hw0 hpos f f' h
    exact exists_add_const_of_laplacianOp_eq w hw hw0 hpos f f' h
  · intro ι _ w hw
    exact entropyW_eq_log_card_iff hw
  · intro G _ _ _ _ _ _ _ d μG _ _ _ _ ρ N _ ι _ hN2 hρcont hd b
    exact transfer_gap_zero μG ρ hN2 hρcont hd b
  · intro β hβ N _ hN2 hN
    exact vacuumSimpleU1_of_weld hβ hN2 hN

/-- **Ceiling card (definition, no theorem).** The registry is
an audit instrument: it proves no new forcing, prints no new
number, enrolls no target, and moves no dial. Its completeness
is relative to the derived-number hunt scope's §2 inventory at
HEAD `c3ee36a0` (ledger 230); a future forcing-shaped statement
enters the corpus unregistered until a successor brick enters
it here, with its ancestry and its empirical grade graded
before it is discussed. This definition carries the ceiling so
it cannot be lost; it asserts nothing beyond it. -/
def forcingRegistryCeiling : Prop := True

end ThetLogos
