# Audit — ACMD T01–T06 Revision 9 zip (dropped material)

**Date:** 2027-01-01 · **Auditor:** desk audit lane, on Zero's order (14:15 EST)
**Source:** `~/workspace/user/files/ACMD_T01-T06_Revision_9_ooyj.zip` (md5 `ee50a024926d56257b1ca290c389fbc0`), extracted copy-only to `~/workspace/ym-zip-audit/`; zip untouched.
**Toolchain:** the authoritative tree's pinned environment — Lean `leanprover/lean4:v4.35.0-rc3`, tree Mathlib, via `lake env lean` from `~/workspace/thet-logos/lean`.
**Tier: dropped material, provenance as found in the user's uploads. NOT T1. NO CLAIM. Census untouched. Nothing integrated, committed, or pushed.**

## Headline verdict

The zip's own README disclaims machine verification ("compile candidates and have not been machine-checked") — **that disclaimer is accurate: 0 of the 3 Lean files compile as delivered** against the tree's pinned toolchain. Every failure is an import-drift or tactic finishing-step failure, **not a mathematical error**: with 6 surgical audit-side repairs (1 import line, 2 `simp` repairs, 3 `simpa` repairs — statements untouched in all probes), **every theorem in all three files compiles and stamps clean**, with all axiom footprints inside `[propext, Classical.choice, Quot.sound]` and several at zero axioms. No `sorry`/`admit`/`axiom` appears anywhere in the delivered files (grep-verified).

## Per-file results

### 1. `ACMD/ThetIdentity.lean` — FAILS AS DELIVERED (stale import); probe COMPILES + stamps clean

- **As delivered:** `error: object file '.../Mathlib/Logic/Basic.olean' of module Mathlib.Logic.Basic does not exist`. In the pinned Mathlib the module moved to `Mathlib.Basic.Logic.Basic` (source confirmed at `.lake/packages/mathlib/Mathlib/Basic/Logic/Basic.lean`). Exit 1, 24 s.
- **Content:** namespace `ACMD.ThetIdentity`; `ThetRel` (def, equality), infix `𐤈`, `ThetIdentity` (def), `thet_identity`, `thetRel_iff_eq`, `thet_equivalence`, `thetSetoid`.
- **Probe** (exactly one line changed — the import): compiles clean (one cosmetic linter warning: duplicated namespace segment in `ACMD.ThetIdentity.ThetIdentity`). Stamps:
  - `thet_identity` — **no axioms**
  - `thetRel_iff_eq` — **no axioms**
  - `thet_equivalence` — **no axioms**
  - `thetSetoid` — **no axioms**
- **Claim vs content:** README and header claims match the contents exactly, and the header is explicit that T01 is reflexive identity, "not a theorem that arbitrary objects are equal." No claim outruns content.
- **Ledger map:** T01 (Thet identity) and T02 (equivalence + Setoid) — as far as the contents support, i.e. equality-as-relation only.

### 2. `ACMD/ThetOperatorCore.lean` — FAILS AS DELIVERED (3 tactic errors); probe COMPILES + stamps clean

- **As delivered:** exit 1, 3 errors, one root cause — `simpa … using h` where simp's normal form right-associates the product while the goal is left-associated (and at the `hAdj'` sites simp does not unfold the definition to match):
  - `:32` `partialIsometry_adjoint` — after simplification `h : star v * (v * star v) = star v`, expected `star v * v * star v = star v`.
  - `:49` `partialIsometry_moorePenrosePair` (`hAdj'`) — `hAdj : IsPartialIsometry (star v)` not simplified to the expected equation.
  - `:89` `rightSupport_idempotent` (`hAdj'`) — same pattern.
- **Content:** namespace `ACMD.ThetOperatorCore`, abstract `[Ring R] [StarRing R]`: `IsPartialIsometry`, `IsMoorePenrosePair`, `leftSupport`, `rightSupport`, `IsProjection`, and 10 theorems.
- **Probe** (3 surgical proof repairs; no statement changed): compiles clean. Stamps — all 10:
  - No axioms: `partialIsometry_adjoint`, `leftSupport_idempotent`, `rightSupport_idempotent`, `leftSupport_fixes_v`, `v_fixes_rightSupport`
  - `[propext]` only: `partialIsometry_moorePenrosePair`, `leftSupport_selfAdjoint`, `rightSupport_selfAdjoint`, `leftSupport_isProjection`, `rightSupport_isProjection`
  - No `sorryAx`, nothing outside the standard triple.
- **Claim vs content:** README claims (adjoint closure; all four Moore–Penrose equations for `(v, star v)`; self-adjoint idempotent supports; support-fixing identities) are exactly the file's statements, and the header honestly declines Moore–Penrose *uniqueness*. The statements are all true and probe-proved; as delivered, 3 of the proofs do not finish.
- **Ledger map:** T03 (algebraic partial-isometry condition — abstract ring level; concrete operator realization remains open, as Zero's ledger already records), T04 (four MP equations for the pair `(v, star v)`), T05 (support projections).

### 3. `ACMD/Finite32SignAudit.lean` — FAILS AS DELIVERED (2 errors + 1 deprecation); probe COMPILES + stamps clean

- **As delivered:** exit 1 (8 m 5 s wall, I/O-bound olean loading):
  - Deprecation warning: `Mathlib.Data.Complex.Basic` → replace with `Mathlib.Basic.Complex.Basic` (loads, warning only).
  - `:47` `gradingApply_sq` — unsolved goal `chirality k * (chirality k * v k) = v k`; linter flags `mul_assoc` and `hchirality k` as unused simp args (the product is already right-associated, so the hypothesis never becomes applicable).
  - `:56` `partnerConjugation_smul` — unsolved residual commutativity goal `(starRingEnd ℂ) (v (partner k)) * (starRingEnd ℂ) a = (starRingEnd ℂ) a * (starRingEnd ℂ) (v (partner k))`.
  - No errors in `partnerConjugation_sq` or `partnerConjugation_grading_anticommutes`.
- **Content:** namespace `ACMD.Finite32SignAudit`; `H32 := Fin 32 → ℂ`, `partnerConjugation`, `gradingApply`, 4 theorems, and two Prop *definitions* — `DiracCommutesWithJ`, `DiracIsOdd` — which are obligations, not theorems.
- **Probe** (2 surgical repairs: `← mul_assoc` in the grading proof; `simp only … ; ring` in the smul proof): compiles clean. Stamps — all 4 theorems, each exactly `[propext, Classical.choice, Quot.sound]`: `partnerConjugation_sq`, `gradingApply_sq`, `partnerConjugation_smul`, `partnerConjugation_grading_anticommutes`.
- **Claim vs content:** README and header are accurate and well-fenced: J² = 1 and JΓ = −ΓJ are proved (given the stated hypotheses, including the explicit reality condition on chirality scalars); grading involutivity and antilinearity are stated as claimed; `J D_F = D_F J` and grading-oddness are left as explicit obligations and are **not** proved anywhere in the file. The file does not redeclare any `CGURD_Finite32` constants and does not touch order-zero/order-one. No claim outruns content.
- **Ledger map:** T06-layer KO-sign infrastructure (J/grading side) — generic adapter lemmas only; it is **not** the T06 bimodule/order-zero content of the later deliveries.

## Duplication / collision screen (against `lean/ThetLogos/`)

- **Name overlap (bare name, different namespace):** the tree's own `ThetLogos/ThetIdentity.lean` already declares an `IsPartialIsometry` — for concrete matrices `Matrix n n ℂ` — and `ThetLogos/ThetForgeAbsorptionPin.lean` proves the matrix-level support-fixing identities (`F05`, `F06`, via `finalProjection`/`initialProjection`), which are near-equivalents of the zip's `leftSupport_fixes_v` / `v_fixes_rightSupport` in the concrete setting. The zip's version is the abstract `*`-ring generalization under `ACMD.ThetOperatorCore`, so there is no namespace collision, but the concrete content substantially duplicates in-tree work.
- No in-tree occurrences of `ThetRel`, `thetSetoid`, `IsMoorePenrosePair`, `leftSupport`, `rightSupport`, `partnerConjugation`, `gradingApply`, `DiracCommutesWithJ`, `DiracIsOdd`, or the `ACMD.*` namespaces — no collisions for the rest.
- README cross-references check out: `RealTripleData` exists in-tree (`RealTripleDataPin.lean`, `RealTripleInstance.lean`); no in-tree Lean module mentions `CGURD`, consistent with the README's statement that the `CGURD_Finite32` source is not in the authoritative module tree.

## Bottom line

Honest dropped material with accurate self-fences and a true verification disclaimer — and, as delivered, **uncompiled and uncompilable against the current pinned Mathlib** (one moved import, one deprecated import, five broken finishing steps across two files). The underlying mathematics is sound throughout: audit probes with statements untouched prove all 18 stamped declarations, every footprint within `[propext, Classical.choice, Quot.sound]`, five at `[propext]` only and nine at no axioms at all. Any future integration would need the import updates and the five proof repairs applied to the sources themselves — not authorized here, and not done.

*Scratch + logs + probes: `~/workspace/ym-zip-audit/` (build logs `build-*.log`; probes under `probe/`, diffs against delivered sources are one import line, two simp repairs, three simpa repairs respectively).*
