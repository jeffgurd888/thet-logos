import Mathlib
import ThetLogos.DialOneMassVocabularyPin

/-!
# ThetLogos.DialOneKoideObstructionsPin — the Koide functional's obstruction facts (lane grade)

Priced as the proof-attempt brick of Package B of the Dial 1
proof-engineering plan
(`~/workspace/your_files/dial1-proof-engineering-plan-AUDITED-2026-12-06.md`;
adopted by Zero 2026-12-06 12:21 EST; Packages B and C fired
2026-12-06 13:40 EST), under the acceptance certificate
(`~/workspace/your_files/dial1-acceptance-certificate-2026-12-06.md`).
The shortlist it serves:
`~/workspace/your_files/dial1-package-b-yukawa-shortlist-2026-12-06.md`
(§§B2, B4 — templates and kill criteria written there BEFORE this
brick was attempted). Lane-grade bank only; the census of record
is not moved by this pin.

**OBSTRUCTION FACTS ONLY · NO EXTRACTION CONSTRUCTED · NO
PARAMETER FIXED · NOT ENROLLED · NO CLAIM · Dial 1 = 0 ·
dials 1/4.**

## What this module proves, and what each fact is for

Six elementary theorems about the frozen Koide functional
(`DialOneKoideTargetPin.koideQ`, read through
`DialOneMassVocabularyPin.KoideFunctional`). Each is a fact
*about the target's grammar*, proved so that two Package B
fixing claims and one Package C route can be disposed at proof
rank rather than by prose:

- `koideQ_diag` — a constant triple has Koide value exactly
  `1/3`. The computation the whole brick turns on.
- `koideQ_one_one_one`, `koideQ_one_four_nine` — two strictly
  positive triples with Koide values `1/3` and `7/18`. Together
  they are the counterexample pair that refutes **B2** (the
  positivity fixing claim): positivity holds of both triples,
  their Koide values differ, and neither is `2/3` — so
  positivity, of an operator or of an extracted triple, cannot
  force the Koide value.
- `koideFunctional_const`, `koideFunctional_const_ne_two_thirds`
  — the same computation read through the extraction grammar:
  a constant extracted triple has `KoideFunctional = 1/3 ≠ 2/3`.
- `no_extraction_of_const_triple` — **no** mass map at **no**
  datum with a constant extracted triple satisfies
  `koideExtractedTarget`. This is the obstruction core of
  Package C: the framework's only three-generation construction
  (the identical-copy triplication of `ThreeGen`, imposed on its
  face) presents the charged-lepton entry as one value copied
  three times (`DialOneExtraction.df_e_coupling` names the
  entry), so every extraction satisfying the entry audit's (G1)
  subject requirement on that datum returns a constant triple —
  and this theorem closes the target to all of them.

## Numeral audit (every numeral in this file)

- `1`, `4`, `9` in `koideQ_one_one_one` / `koideQ_one_four_nine`:
  **dimensionless arithmetic test values**, chosen as perfect
  squares so the Koide combination is exactly computable. They
  are not masses, not ratios of masses, and not measured
  constants; the charged-lepton masses appear nowhere in this
  file, in any unit or encoding.
- `1/3`, `7/18`: the *computed outputs* of the frozen `koideQ`
  at those test triples — conclusions of the theorems, not
  inputs to them.
- `2/3` in `koideFunctional_const_ne_two_thirds` and (through
  `koideExtractedTarget`) in `no_extraction_of_const_triple`:
  the frozen target's own constant, carried verbatim from
  ledger 217.
- No other numeral appears.

## What this pin is not

- It constructs **no** mass map and exhibits **no** datum; the
  extraction slot of `DialOneMassVocabularyPin` stays empty.
- It fixes **no** parameter and proposes **no** condition; the
  two Package B shapes it touches are refuted here, not
  advanced.
- Its theorems' dependency cones contain only the frozen
  `koideQ`, the Package A vocabulary, and Mathlib foundations —
  no measured mass, no PDG/CODATA constant, no fitted parameter,
  no neighboring-seat result. The refutations are therefore
  certificate-clean: they are facts about the grammar, bought
  with no empirical content.

## Standing kills

- **K-DIAL1-KOIDE-COINCIDE** — fires if any fact here is ever
  presented as a derivation of, or evidence toward, Dial 1.
  `1/3 ≠ 2/3` is the opposite of evidence toward the target.
- **K-DIAL1-READBACK** — nothing here fills the `MassMap` slot;
  `no_extraction_of_const_triple` quantifies over all maps and
  all data and grades none of them.
-/

namespace ThetLogos

/-- **The diagonal value of the Koide combination.** A constant
triple `(a, a, a)` with `a > 0` has `koideQ = 1/3` exactly:
numerator `3a`, denominator `(3√a)² = 9a`. This is the value the
identical-copy triplication's degenerate triple sits at — the
computation behind the B4 forced-value refutation and the
Package C obstruction. -/
theorem koideQ_diag {a : ℝ} (ha : 0 < a) : koideQ a a a = 1 / 3 := by
  have hsq : √a ^ 2 = a := Real.sq_sqrt ha.le
  have hsum : √a + √a + √a = 3 * √a := by ring
  have hden : (3 : ℝ) ^ 2 * a ≠ 0 := (mul_pos (by norm_num) ha).ne'
  unfold koideQ
  rw [hsum, mul_pow, hsq, show a + a + a = 3 * a by ring, div_eq_iff hden]
  ring

/-- **Counterexample partner 1 (B2).** The strictly positive
triple `(1, 1, 1)` has Koide value `1/3`. The entries are
dimensionless test values, not masses. -/
theorem koideQ_one_one_one : koideQ 1 1 1 = 1 / 3 :=
  koideQ_diag one_pos

/-- **Counterexample partner 2 (B2).** The strictly positive
triple `(1, 4, 9)` has Koide value `7/18`: numerator `14`,
denominator `(1 + 2 + 3)² = 36`. Two strictly positive triples
with different Koide values, neither equal to `2/3`, refute the
claim that positivity forces the Koide value. The entries are
dimensionless test values (perfect squares, for exact
computability), not masses. -/
theorem koideQ_one_four_nine : koideQ 1 4 9 = 7 / 18 := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h9 : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  unfold koideQ
  rw [Real.sqrt_one, h4, h9]
  norm_num

/-- **The diagonal value, read through the extraction grammar.**
A constant extracted triple has `KoideFunctional = 1/3`. -/
theorem koideFunctional_const {c : ℝ} (hc : 0 < c) :
    KoideFunctional (fun _ => c) = 1 / 3 :=
  koideQ_diag hc

/-- **The diagonal value is not the target.** A constant
extracted triple does not have `KoideFunctional = 2/3`. -/
theorem koideFunctional_const_ne_two_thirds {c : ℝ} (hc : 0 < c) :
    KoideFunctional (fun _ => c) ≠ 2 / 3 := by
  rw [koideFunctional_const hc]
  norm_num

/-- **The Package C obstruction core.** No mass map, at any
spectral datum whose extracted triple is constant, satisfies
the extracted Koide target. Any extraction that returns the
charged-lepton triple of the framework's identical-copy
triplicated datum returns a constant triple (the lepton entry
is one input copied across generations), so this closes the
canonical-datum extraction route at proof rank: the obstruction
is the degeneracy of the only three-generation datum the
framework constructs. Stated over the unified vocabulary
(Zero's ruling, 2026-12-07): mass maps and data at any level
type `ι` over the in-tree `SpectralDatum`. -/
theorem no_extraction_of_const_triple {ι : Type} [Fintype ι] {c : ℝ} (hc : 0 < c)
    (m : MassMap ι) (S : SpectralDatum ι) (hconst : ∀ i, m S i = c) :
    ¬ koideExtractedTarget m S := by
  intro h
  have h2 : KoideFunctional (m S) = 2 / 3 := h
  have hfun : m S = fun _ => c := funext hconst
  rw [hfun, koideFunctional_const hc] at h2
  norm_num at h2

end ThetLogos
