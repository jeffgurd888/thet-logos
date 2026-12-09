import Mathlib
import ThetLogos.YukawaCutGrammarPin

/-!
# ThetLogos.YukawaCutCollapsePin — the collapse fence for the pair grammar (lane grade)

Priced as Brick YC-2 of the Yukawa-cut scope
(`~/workspace/your_files/yukawa-cut-scope-2026-12-07.md`,
commissioned by Zero 2026-12-07 20:54 EST as item 3 of the
next-focus program; fired under Zero's "build and fire all
lanes" order, 2026-12-07 21:13 EST), companion to Brick YC-1
(`YukawaCutGrammarPin`). Lane-grade bank only; the census of
record is not moved by this pin.

**GRAMMAR THEOREMS ONLY · NO CONDITION SUPPLIED · NO CANDIDATE ·
NOT ENROLLED · NO CLAIM · Dial 1 = 0 · Package B STILL OPEN · the
(G3) cut remains MT-EV-3, FRONTIER.**

## What this module proves, and why it exists

YC-1 froze the pair grammar — entry-shaped clauses over admitted
datum–operator pairs — and stated its own limit on its face: the
extraction `MassMap` is operator-blind, so a pair condition can
bear on the entry clauses only by excluding data outright. This
module proves the fence that prices that form exactly:

- `entryWithOperator_of_full_sections`: if a pair condition's
  `Y`-sections are inhabited at **every** datum and its
  admitted-pair clauses hold, then the datum-level condition
  whose admission at `S` is `∃ Y, C S Y` satisfies
  `koideEntryCondition` — the census entry shape itself. A pair
  condition that never excludes a datum outright is the datum
  condition in a costume; the pair grammar adds exactly the
  exclusions it performs, and nothing else.
- `entryCondition_lift` (the converse): every datum-level entry
  condition — `koideEntryCondition` itself, the census statement
  of ledger 228 — lifts to the pair shape, by the pair condition
  that ignores its operator. Under full sections the two shapes
  are therefore a proved two-way fence: the pair grammar, absent
  genuine exclusions, is the datum grammar restated.

Both directions landed at brick scale; the scope's degrade clause
(item 1 alone) was not needed and is not invoked.

## What the pair buys, stated mechanically

The next time a candidate cut is proposed — in any vocabulary —
its first grading question is now mechanical: *which data do you
exclude, and by what Yukawa-side property that is not the ray
property?* A candidate that excludes nothing is this module's
costume case (`entryWithOperator_of_full_sections`). A candidate
whose exclusion property is the ray property is the certificate's
coincidence case (kill K-YC-SMUGGLE; certificate §§3–4). The space
between those two fences is exactly MT-EV-3's shape, with both
walls proved instead of argued. **Nothing here is a step toward
filling that space** (kill K-YC-COSTUME): these theorems grade
the grammar, and the grammar was never the missing term — the
missing term is a condition, and no condition is supplied,
proposed, or brought closer by anything in this module.

## Numeral audit (every numeral in this file)

- `3` in `Fin 3` — structural: the generation index count,
  inherited from the vocabulary shape. Not a mass, a ratio, or a
  measured constant.
- `2/3` in the hypotheses of `entryWithOperator_of_full_sections`
  — the Koide target value itself, carried verbatim from the
  frozen target statement (ledger 217) through the entry shapes.
  It is the *statements'* constant, consumed by no proof step
  beyond transport.
- `1` in the proof of `entryWithOperator_of_full_sections` — the
  constant energy function `fun _ => 1` used only to exhibit one
  spectral datum outright (a datum exists at every level type,
  since a constant positive energy function always satisfies the
  datum's positivity field). A proof device for an existence
  witness; not a mass, an energy measurement, or a fitted value.
- `0` in the proof of `entryCondition_lift` — the zero matrix,
  the canonical inhabitant of `YukawaOperator S`, used only to
  exhibit an operator in the lifted pair condition's existence
  clause. A proof device; no Yukawa value is asserted by it.
- No other numeral appears. In particular: no lepton mass value,
  no PDG/CODATA constant, no fitted parameter.

## What this pin is not

- It supplies **no** condition, candidate, or extraction, and
  brings MT-EV-3 no closer. Package B remains STILL OPEN.
- It does **not** touch `koideEntryCondition`, `SpectralDatum`,
  or YC-1's pins: all stand exactly as integrated or banked, and
  any conflict between shapes is resolved in favor of the census
  statement (ledger 228).
- It enrolls **nothing**. Dial 1 = 0 before, during, and after
  this pin.

## Standing kills

- **K-YC-COSTUME** — fires on any text presenting the pair
  grammar, or these fence theorems, as progress toward a cut, a
  candidate, or Dial 1.
- **K-YC-SMUGGLE** — fires on any pair condition whose exclusion
  property is defined by, derived from, or equivalent to the
  extracted triple's ray property or Koide value (certificate
  §§3–4; K-DIAL1-COINCIDE and K-DIAL1-READBACK behind it).
- **K-YC-UNIFY** — fires on any attempt to receive the cut by
  editing, renaming, or re-defining `SpectralDatum` or
  `koideEntryCondition` (ledger 228 is settled law).
- **K-DIAL1-KOIDE-COINCIDE** / **K-DIAL1-READBACK** — standing
  over the whole Dial 1 line, unchanged.
-/

namespace ThetLogos

/-- **The collapse fence, forward direction.** Let `C` be an
operator condition at level type `ι` whose `Y`-sections are
inhabited at every datum — `C` excludes no datum outright — and
suppose the admitted-pair clauses hold for a mass map `m`:
positivity, the unique-positive-ray clause, and the Koide value
`2/3` on every admitted pair's extracted triple. Then the
datum-level condition with admission `∃ Y, C S Y` at `S`
satisfies `koideEntryCondition` — the census entry shape itself,
witnessed by the same mass map `m`.

Read at its ceiling: a pair condition with full sections **is**
the datum condition in a costume. The pair grammar of YC-1 adds
exactly the exclusions a condition performs, and a condition
performing no exclusions adds nothing. This theorem grades the
grammar; it supplies no condition and is not a step toward one
(K-YC-COSTUME). Tier T1 (grammar theorem, lane grade). -/
theorem entryWithOperator_of_full_sections {ι : Type} [Fintype ι]
    (m : MassMap ι) (C : OperatorCondition ι)
    (hsec : ∀ S : SpectralDatum ι, ∃ Y : YukawaOperator S, C S Y)
    (hpos : ∀ (S : SpectralDatum ι) (Y : YukawaOperator S), C S Y →
      ∀ i : Fin 3, 0 < m S i)
    (hray : ∀ (S S' : SpectralDatum ι) (Y : YukawaOperator S) (Y' : YukawaOperator S'),
      C S Y → C S' Y' →
      ∃ t : ℝ, 0 < t ∧ ∀ i : Fin 3, m S' i = t * m S i)
    (hval : ∀ (S : SpectralDatum ι) (Y : YukawaOperator S), C S Y →
      KoideFunctional (m S) = 2 / 3) :
    koideEntryCondition ι := by
  refine ⟨m, fun S => ∃ Y : YukawaOperator S, C S Y, ?_, ?_, ?_, ?_⟩
  · -- Admission is inhabited: a datum exists outright (constant
    -- energy `1`), and its section is inhabited by `hsec`.
    let S₀ : SpectralDatum ι := ⟨fun _ => 1, fun _ => zero_lt_one⟩
    obtain ⟨Y, hY⟩ := hsec S₀
    exact ⟨S₀, Y, hY⟩
  · intro S hS i
    obtain ⟨Y, hY⟩ := hS
    exact hpos S Y hY i
  · intro S S' hS hS'
    obtain ⟨Y, hY⟩ := hS
    obtain ⟨Y', hY'⟩ := hS'
    exact hray S S' Y Y' hY hY'
  · intro S hS
    obtain ⟨Y, hY⟩ := hS
    exact hval S Y hY

/-- **The collapse fence, converse direction (the lift).** Every
datum-level entry condition lifts to the pair shape: if
`koideEntryCondition ι` holds — the census statement of ledger
228, untouched — then `koideEntryConditionWithOperator ι` holds,
witnessed by the same mass map and by the pair condition that
ignores its operator (`C S Y := C₀ S`, whose sections are
inhabited at every datum via the zero operator).

Together with `entryWithOperator_of_full_sections` this makes
the fence two-way under full sections: the pair grammar, absent
genuine exclusions, is the datum grammar restated. A grammar
theorem about shapes; it constructs no mass map, proposes no
condition, and moves nothing toward MT-EV-3 (K-YC-COSTUME).
Tier T1 (grammar theorem, lane grade). -/
theorem entryCondition_lift {ι : Type} [Fintype ι]
    (h : koideEntryCondition ι) :
    koideEntryConditionWithOperator ι := by
  obtain ⟨m, C, hne, hpos, hray, hval⟩ := h
  refine ⟨m, fun S _Y => C S, ?_, ?_, ?_, ?_⟩
  · obtain ⟨S, hS⟩ := hne
    exact ⟨S, (0 : Matrix ι ι ℂ), hS⟩
  · intro S _Y hS i
    exact hpos S hS i
  · intro S S' _Y _Y' hS hS'
    exact hray S S' hS hS'
  · intro S _Y hS
    exact hval S hS

end ThetLogos
