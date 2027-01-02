# ACMD T01–T06 Revision 9 — dropped material, provenance record

**Tier: dropped material. NOT T1. NO CLAIM.**

This folder is the provenance record for one dropped delivery and its audit.
It is not part of the Lean tree and carries no verified status.

## Contents

- `ACMD_T01-T06_Revision_9_ooyj.zip` — the delivery exactly as received
  (archive dated 2026-11-27; uploaded byte-identical, contents unmodified).
  It contains three Lean files and a README:
  `ACMD/ThetIdentity.lean`, `ACMD/ThetOperatorCore.lean`,
  `ACMD/Finite32SignAudit.lean`.
- `audit-report-2027-01-01.md` — the desk audit of the zip, performed
  2027-01-01 on Zero's order, against the tree's pinned toolchain
  (Lean v4.35.0-rc3, tree Mathlib).

## Audit verdict (summary — the report itself governs)

- **0 of the 3 Lean files compile as delivered.**
- Every failure is an import-drift or tactic finishing-step failure,
  **not a mathematical error**: one moved import, one deprecated import,
  and five broken finishing steps across two files.
- With six surgical audit-side probe repairs (statements untouched),
  every theorem in all three files compiles and stamps clean, with all
  axiom footprints inside `[propext, Classical.choice, Quot.sound]`,
  nine of the 18 declarations at no axioms at all. No `sorry`/`admit`/
  `axiom` appears anywhere in the delivered files.
- The zip's own README disclaims machine verification; that disclaimer
  is accurate. This is a delivery failure, not necessarily a
  mathematical failure.

## Governing ruling

Repair of this material is governed by Zero's repair-ledger ruling of
2027-01-01. The audit separates into three independent questions —
mathematical integrity, Lean integrity, build integrity — and the
standard is: **prove it, compile it, or mark it open.** No mathematical
claim gets weakened merely to make Lean accept it; if a statement needs
correction, the mathematical reason is documented separately from the
engineering repair.

Repaired sources, if and when they land, live in the Lean tree under
`lean/ThetLogos/`. This folder remains what it is: the provenance
record of the material as delivered and of its audit. Nothing in this
folder is integrated, and nothing here changes the census.
