#!/usr/bin/env python3
"""THE canonical census for the thet-logos corpus (Legibility Program, Step 2).

This script is the single published counting method for the repository's
headline numbers. Any census figure quoted in the README, the road map, or
a release document is the output of this script on the tree in question —
never a hand-carried sum. Run it from anywhere:

    python3 scripts/census.py

WHAT IT COUNTS (the canonical rule)

  STRICT   The number of `theorem` declarations in the top-level Lean
           modules of the corpus: the files `lean/ThetLogos/*.lean`
           (non-recursive). A declaration counts when, after stripping
           comments and string literals (see below), a line begins with
           the token `theorem`. This is the instrument of record since
           the census reset of 2026-12-14: it is a pure function of the
           tree, so any reader with a clone reproduces the same number.

  MODULES  The number of top-level `.lean` files in `lean/ThetLogos/`,
           plus 1 for the root module `lean/ThetLogos.lean`.

WHAT IT DOES NOT COUNT (stated, not silent)

  * Definitions, structures, instances, examples — not theorems.
  * Axioms — counted and policed separately by `scripts/check_axioms.py`
    against the inventory in `AXIOMS.md`.
  * `lemma` declarations — reported as an auxiliary figure (LEMMA).
  * Theorem declarations whose `theorem` keyword does NOT begin the line
    because a prefix shares the line — e.g. `@[simp] theorem foo` or
    `private theorem foo`. The strict rule cannot see these; the script
    measures and prints them every run (PREFIXED, split by class) so the
    blind spot is bounded and public, never hidden.
  * Files in subdirectories of `lean/ThetLogos/` (currently the
    `MizarPilot1/` and `MizarPilot2/` experiment folders). These are not
    modules of the library — the root module does not import them and
    MODULES does not count them. Their theorem count is printed as the
    auxiliary figure SUBDIR_THEOREMS so nothing is invisible.

STRIPPING

  Before counting, comments (line comments, block comments including
  doc comments, with nesting) and string literals are blanked to spaces
  (newlines preserved). Prose that merely mentions `theorem` — in a
  header comment, a docstring, or a string — never counts. The stripping
  function is vendored verbatim from `lean/scripts/check_no_sorry.py`
  (the zero-sorry gate) so this script has no path dependencies.

THE LEGACY CHAIN FIGURE AND THE GAP OF 5

  Before this step, the headline census was the "chain": a running sum
  of per-integration fence counts (each landed brick added the number of
  theorems its fence registry listed). The chain is a ledger, not a
  recount — it cannot be reproduced from the tree, and it disagrees with
  this script by +5 on the post-repair tree (chain 24,107 vs strict
  24,102). The difference is mechanical, and it is documented here so no
  reader meets it unexplained:

  * +2, located by name: at ledger 468 (GaugeChainSeatPin integration,
    2026-12-21) the brick's fence registry listed 9 theorems, including
    `@[simp] theorem gaugeAct_apply` and `@[simp] theorem
    gaugeAct_one_apply` (GaugeChainSeatPin.lean, lines 103 and 107).
    The attribute shares the declaration line, so the line-anchored
    script counts 7 for that module while the fence counted all 9.
  * +3, residual from before ledger 467: at the census reset of
    2026-12-14 (ledger 281) the chain and this script's rule agreed
    exactly (17,269 on that tree, verified). The ledger-467 audit
    (commit 160db60996, "RULER RECONCILIATION, NAMED NOT SMOOTHED")
    measured the chain standing 3 above the script reading on the
    ledger-466 tree, so the +3 accrued across ledgers 282–466 through
    the same fence-vs-line-anchor class of difference. The individual
    bricks cannot be isolated from this repository's local history: the
    ancestry in that range is not traversable in the local object store
    (a parent object of commit bffbbaee is absent — the long-standing
    auto-gc object loss noted in integration records). The endpoints
    and the mechanism are verified; the middle is stated, not smoothed.

  From Step 2 onward the headline number is THIS SCRIPT's output. The
  chain figure is preserved in the README's dated entries as history.

OUTPUT

  Stable `KEY=value` lines: STRICT, MODULES, LEMMA, PREFIXED_ATTR,
  PREFIXED_PRIVATE, PREFIXED_OTHER, SUBDIR_THEOREMS, FILES_SCANNED.
"""
import re
import sys
from pathlib import Path


def strip_noncode(text: str) -> str:
    """Replace comments and string literals with spaces (keeping newlines
    so line numbers survive). Handles nested Lean block comments.
    Vendored verbatim from lean/scripts/check_no_sorry.py."""
    out = []
    i, n = 0, len(text)
    while i < n:
        if text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j == -1 else j
            out.append(" " * (j - i))
            i = j
        elif text.startswith("/-", i):
            depth = 0
            j = i
            while j < n:
                if text.startswith("/-", j):
                    depth += 1
                    j += 2
                elif text.startswith("-/", j):
                    depth -= 1
                    j += 2
                    if depth == 0:
                        break
                else:
                    j += 1
            seg = text[i:j]
            out.append("".join(c if c == "\n" else " " for c in seg))
            i = j
        elif text[i] == '"':
            j = i + 1
            while j < n:
                if text[j] == "\\":
                    j += 2
                    continue
                if text[j] == '"':
                    j += 1
                    break
                j += 1
            seg = text[i:j]
            out.append("".join(c if c == "\n" else " " for c in seg))
            i = j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


REPO_ROOT = Path(__file__).resolve().parent.parent
CORPUS = REPO_ROOT / "lean" / "ThetLogos"

THEOREM_LINE = re.compile(r"^theorem\s", re.M)
LEMMA_LINE = re.compile(r"^lemma\s", re.M)
PREFIXED = re.compile(r"^(?!theorem\s)(.*\btheorem\s+)([A-Za-z_][A-Za-z0-9_']*)", re.M)


def count_file(path: Path) -> dict:
    code = strip_noncode(path.read_text(encoding="utf-8"))
    prefixed_attr = prefixed_private = prefixed_other = 0
    for m in PREFIXED.finditer(code):
        line_start = code.rfind("\n", 0, m.start()) + 1
        line = code[line_start:code.find("\n", m.start())].lstrip()
        if line.startswith("@["):
            prefixed_attr += 1
        elif line.startswith("private "):
            prefixed_private += 1
        else:
            prefixed_other += 1
    return {
        "theorem": len(THEOREM_LINE.findall(code)),
        "lemma": len(LEMMA_LINE.findall(code)),
        "attr": prefixed_attr,
        "private": prefixed_private,
        "other": prefixed_other,
    }


def main() -> int:
    top = sorted(CORPUS.glob("*.lean"))
    sub = sorted(p for p in CORPUS.rglob("*.lean") if p.parent != CORPUS)
    totals = {"theorem": 0, "lemma": 0, "attr": 0, "private": 0, "other": 0}
    for f in top:
        c = count_file(f)
        for k in totals:
            totals[k] += c[k]
    subdir_theorems = sum(count_file(f)["theorem"] for f in sub)
    print(f"STRICT={totals['theorem']}")
    print(f"MODULES={len(top) + 1}")
    print(f"LEMMA={totals['lemma']}")
    print(f"PREFIXED_ATTR={totals['attr']}")
    print(f"PREFIXED_PRIVATE={totals['private']}")
    print(f"PREFIXED_OTHER={totals['other']}")
    print(f"SUBDIR_THEOREMS={subdir_theorems}")
    print(f"FILES_SCANNED={len(top)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
