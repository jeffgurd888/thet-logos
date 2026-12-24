# D-4 DualityClosingExamPin — build state (LANE GRADE)

- Lane: duality-closing (D-line), branch `d4-duality-closing-exam`, worktree `~/workspace/thet-logos-d4`
- Base: LOCAL MERGE of the D-line tip `9f97bd0e93` (D-3) and the J-5 tip `3c0de82951`, both off master HEAD `41455d2899` (ledger 497). Merge commit `c03795b1c0`. The two chains touch disjoint modules; merge was clean. Byte-identity of the merged tree against the lane commits verified by sha256 before building: J-5 module `44ee958b…` == lane, J-4 `40bee9b7…` == lane, J-3 `cc4d6354…` == lane, D-3 `3dfbab0f…` == lane, D-2 `14a22650…` == lane, D-1 `344decfb…` == lane.
- Scope: `~/workspace/proactivity/duality-closing-saddle-scope-2026-12-23.md` §3 (closed = verdicted), §5 (brick D-4), §6 (sequencing — the verdicts D-4 waited on), §7 (kills), §8 chairs D-C1(a)/D-C3(a)/D-C4(a), §9, §10 (the forbidden sentence), §11
- Gate state at build time: J-5's verdict IN (lane grade, verified from disk — `junction_duality_exam`, all four conjuncts; "both in duality" EARNED for this construction at this finite seat; K-JUNCTION-PAIRWISE does not fire; matrix-value brick NOT invoked). X-3's verdict IN (ledger 482, on master — K-SEAM-NEGATIVE fired and characterized: positivity iff β·J ≤ 0). D-3's crux verdict IN (branch A — the obstruction stands, named).
- Status: BUILT + FENCED, lane-committed. NOT integrated, NOT in census. NO CLAIM, dials 1/4 moved 0.

## Verified result (from disk logs + confirmed process exit)

- Module: `lean/ThetLogos/DualityClosingExamPin.lean`
- sha256: `75eff57425b3523458dc3abd5edebe065bbf9f63fcf0d7c0cdf7e898d4cd5467`
- Counts (from the file): **26 theorems + 2 defs = 28 declarations** — inside the scope's D-4 price (20–32 thm + 1–2 defs).
- Targeted build: `lake build ThetLogos.DualityClosingExamPin` — **3632/3632 jobs, EXIT:0** (final run log `build-d4-targeted-3.log`; module step 124s). The `.lake` cache was primed by hardlink copy from the J-5 worktree; D-1/D-2/D-3 modules compiled from source inside the run (3630–3631/3632).
- Scoped fence: `lean/scripts/axiom-fence-d4-scoped.txt`, run via `lean/scripts/run_axiom_fence.py` — **PASS 28/28**, every axiom set exactly {propext, Classical.choice, Quot.sound}, no sorryAx (log `fence-d4.log`, json `lean/fence-d4.json`).

## Content — THE CLOSING, verdicted

`duality_closing_exam`: the finite conjunction over D-1's inventory, completed. The map: **4 EARNED** ((b) Heisenberg 458, (c) gauge 472 with its G-2 kill carried in the note, (e-uncoupled) seam pairing 475 classified as a pairing, (d) junction J-5), **1 KILLED** ((e-coupled), by K-SEAM-NEGATIVE at 482 — cited in X-3's own four statements: positivity iff β·J ≤ 0 for both families; the displayed witness strictly negative at every β·J > 0), **4 RULED-OUT** with reasons as data ((a) root, (f) Tet/EC-1, (g) Dial 4, (h) TST conditional), **0 unfilled** (`closing_no_unfilled`). The root stands in the closing theorem's own statement as ruled-out and not-earned — outside the earned part, named. The crux (D-3 branch A) is the final conjunct, cited verbatim. Anti-creep: closing names == D-1 names in order, and every entry except the two owed is byte-identical data to D-1's entry (`closing_entries_except_owed_identical`). J-C8 unmade. §10's forbidden sentence appears nowhere in the module. Kills at this brick: K-DUALITY-BY-WORD, K-CLOSING-DEPENDENCY, K-CLOSING-SCOPE-CREEP, K-DUALITY-ROOT-SMUGGLE — none fire. K-TST-STRING / K-TST-MATTER stay ARMED.

## Build incidents (disclosed, ledger-457 discipline)

- First launch died instantly: `lake: command not found` (EXIT:127) — elan PATH not set in the lane shell; PATH set, relaunched. (Same incident shape as M-2's first fence attempt and the Planck lane's P-1.)
- Attempt 1 (EXIT:1) failed on exactly two proof devices, no statement touched: (i) `closing_entries_except_owed_identical`'s `decide` hit maximum recursion depth over the entries' long note strings — fixed by a local `set_option maxRecDepth 8192 in` on that theorem only (device disclosed in the theorem's own doc comment; axioms unaffected — the fence confirms the declaration's axiom set is the standard three); (ii) `seam_uncoupled_citation`'s proof term was D-1's citation theorem unapplied — fixed by applying it (`seam_pairing_cited τ β f`).
- Attempt 2 (EXIT:1) failed on a parse error at the same theorem: the first fix placed `set_option … in` between the doc comment and the declaration, which this toolchain's parser rejects — fixed by moving the `set_option` line above the doc comment. No statement changed.
- Attempt 3: EXIT:0 (above). The build ran under heavy CPU contention with the desk's parallel root integration; wall time is not a build property and is not reported as one.
- Two linter warnings (not errors) stand in the final log: `open scoped Matrix` inside the namespace is flagged ambiguous (interpreted as `ThetLogos.Matrix`, root `Matrix` not opened) at the two Heisenberg-statement sites — the same open shape D-1 used; both citation statements elaborated to exactly the cited theorems' types (their proof terms check), so the warning is cosmetic here and is disclosed rather than silently left.
- The lane commits ride over the repo's known background auto-gc failure on unreadable object `cbc8152614…` (pre-existing repo maintenance item); the merge and lane commits were verified via `git log` and tree hashes.

## The closing's content (as designed before building)

- `closingInventory`: D-1's nine entries carried verbatim, with exactly the two owed verdict fields filled — (d) junction-two-faces := EARNED (by citation of J-5's exam), (e-coupled) seam-pairing-coupled := KILLED (by citation of X-3's K-SEAM-NEGATIVE firing). Verdict census of the closing map: 4 earned ((b), (c), (e-uncoupled), (d)), 1 killed ((e-coupled)), 4 ruled-out ((a), (f), (g), (h)), 0 unfilled.
- Citations carry the cited exams' own statements, never paraphrase: (b) and (c) and (e-uncoupled) via D-1's citation theorems (which restate 458 / 472 / 475 verbatim); (d) via J-5's `junction_duality_exam` restated verbatim; (e-coupled) via X-3's four verdict theorems restated verbatim; the crux via D-3's `nested_saddle_face_crux` restated verbatim, as the closing's final conjunct.
- The root pair (a) stands in the closing theorem's own statement as RULED-OUT and NOT EARNED — outside the conjunction's earned part, named (§5/§10; K-DUALITY-ROOT-SMUGGLE's standing test).
- J-C8's face assignment stays UNMADE: no conjunct of the closing assigns either junction face the Tet's mediating office, and the closing does not force it.
- §10 discipline: the sentence "the construction's duality is proved" is NOT written anywhere in the module, with or without the inventory; the closing theorem states the verdict map and its own boundary inside itself.

## Price check

- Scope price for D-4: 20–32 theorems + 1–2 defs. As designed: **26 theorems + 2 defs = 28 declarations**.
