/-
# ThetForgeAbsorptionPin — FORGE-01's two not-found thet absorption facts

**LANE GRADE ONLY.** Banked in the FORGE lane (branch `forge-01`) on
2026-12-06. Not integrated; the census of record is untouched by this
module. Integration, if it ever happens, is a separate parent decision.

## Provenance

These are the two candidates of the ACMD-FORGE F01–F06 statement freeze
(2026-12-06) that the FORGE-00 manifest found **NOT IN-TREE** under any
name. Their statements are the frozen statements, character-for-character.
Their proofs were **constructed by the FORGE 0.1 engine** (ACMD-FORGE,
adopted by Zero 2026-12-06: Python enumerates candidate proofs from
generic templates; the Lean kernel alone decides) and kernel-verified
against the in-tree definitions of `ThetLogos.ThetIdentity`. No human
wrote these proof bodies. The engine's winning strategies are recorded
with each theorem below and in the FORGE-01 registry
(`hidden_files/forge/forge-01-results.json`).

## Grades, on the face

* `F05` — after unfolding `finalProjection`, the statement is
  `(θ * star θ) * θ = θ`, which is the defining identity
  `IsPartialIsometry θ` itself as parsed. The engine's proof is
  `exact h`: the hypothesis, restated through the definition. This
  theorem's whole content is its named existence in-tree; it tests the
  engine's definitional unfolding and nothing more. Graded exactly so.
* `F06` — one associativity step from the defining identity:
  `θ * (star θ * θ)` reassociates to `(θ * star θ) * θ`, and the
  identity closes it. A small corollary, graded as such.

## Fences

Assumption manifest for both: `IsPartialIsometry θ` only — no added
hypotheses, no new axioms, no `sorry`/`admit`. `#print axioms` for both:
exactly `{propext, Classical.choice, Quot.sound}` (engine run
2026-12-06; re-verified at this bank). The four sibling candidates
F01–F04 were already in-tree and were re-derived independently by the
same engine run (rediscovery benchmark, recorded in the registry);
they are **not** restated here — this module carries only the two
facts that were missing.

NO CLAIM. Dial-ineligible; dials move 0. No physical interpretation
is asserted for any of it — standard partial-isometry algebra, the
same grade the `ThetIdentity` header records for T03–T05.
-/

import ThetLogos.ThetIdentity

namespace ThetLogos
namespace ThetIdentity

/-- F06's sibling by the left door: `finalProjection θ * θ = θ`.
Frozen statement F05 (FORGE freeze, 2026-12-06). Engine proof:
strategy `exact_h` — the defining identity itself, modulo the
`finalProjection` unfold. Graded on the module's face. -/
theorem F05 {n : Type*} [Fintype n] [DecidableEq n] (θ : Matrix n n ℂ) (h : IsPartialIsometry θ) : finalProjection θ * θ = θ := by
  exact h

/-- Right absorption: `θ * initialProjection θ = θ`.
Frozen statement F06 (FORGE freeze, 2026-12-06). Engine proof:
strategy `simp_only_defs_leftassoc_then_rw_h` — unfold
`initialProjection`, reassociate by `← mul_assoc`, close by the
defining identity. One associativity step of content. -/
theorem F06 {n : Type*} [Fintype n] [DecidableEq n] (θ : Matrix n n ℂ) (h : IsPartialIsometry θ) : θ * initialProjection θ = θ := by
  simp only [initialProjection, ← mul_assoc]
  rw [h]

end ThetIdentity
end ThetLogos
