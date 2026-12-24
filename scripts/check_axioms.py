#!/usr/bin/env python3
"""check_axioms.py — fail on any axiom declaration not in the approved census.

Scans every .lean file under lean/ThetLogos/, strips comments (line
comments, nested block comments, docstrings) and string literals, then
collects real `axiom` declarations. The result is compared against the
APPROVED inventory below, which mirrors AXIOMS.md at the repo root.

Exit 0: the tree's axiom set is exactly the approved census.
Exit 1: an unapproved axiom was found, or an approved axiom is missing
        (inventory drift in either direction fails).

Usage: python3 scripts/check_axioms.py [--root PATH]
"""

import re
import sys
from pathlib import Path

# Approved inventory: (file relative to lean/ThetLogos/, declared name).
# Mirrors AXIOMS.md (2026-12-24 census, post-repair). Update both together.
APPROVED = {
    # Axioms.lean — foundational primitives
    ("Axioms.lean", "Void"),
    ("Axioms.lean", "thetPair_exists"),
    ("Axioms.lean", "N0"),
    ("Axioms.lean", "N0_tripotent"),
    # CCMAlgebraClassification.lean — conditional premise
    ("CCMAlgebraClassification.lean", "AdmitsClassifyingDirac_unpack"),
    # CausalProduct.lean — product-construction scaffold and premises
    ("CausalProduct.lean", "M"),
    ("CausalProduct.lean", "Hprod"),
    ("CausalProduct.lean", "ProdOp"),
    ("CausalProduct.lean", "prodOpRing"),
    ("CausalProduct.lean", "prodStar"),
    ("CausalProduct.lean", "prodForm"),
    ("CausalProduct.lean", "prodSmul"),
    ("CausalProduct.lean", "prodSmul_comp"),
    ("CausalProduct.lean", "prodSmul_one"),
    ("CausalProduct.lean", "prodSmul_zero_op"),
    ("CausalProduct.lean", "DprodCausal"),
    ("CausalProduct.lean", "dprod_selfadj"),
    ("CausalProduct.lean", "dprod_noncentral"),
    ("CausalProduct.lean", "ηprodCausal"),
    ("CausalProduct.lean", "ηprodCausal_sq"),
    ("CausalProduct.lean", "ηprodCausal_selfadj"),
    ("CausalProduct.lean", "Cprod"),
    ("CausalProduct.lean", "prod_coord_in_cone"),
    ("CausalProduct.lean", "prod_clifford_hermitian"),
    ("CausalProduct.lean", "prod_nonzero_causal_commutator"),
    ("CausalProduct.lean", "GloballyHyperbolicM"),
    # ConcreteBoundedTriple.lean — analytic-claim axiom
    ("ConcreteBoundedTriple.lean", "pauli_compactResolvent"),
    # N0Uniqueness.lean — scaffold + mathematical-claim axioms
    ("N0Uniqueness.lean", "n0NullDim"),
    ("N0Uniqueness.lean", "SMAlg"),
    ("N0Uniqueness.lean", "SMAlg_ring"),
    ("N0Uniqueness.lean", "sm_nullDim_eq_10"),
    ("N0Uniqueness.lean", "sm_four_sectors"),
    ("N0Uniqueness.lean", "cand1_nullDim_eq_18"),
    ("N0Uniqueness.lean", "cand2_nullDim_eq_6"),
    # SpectralAction.lean — placeholders
    ("SpectralAction.lean", "scalarCurv"),
    ("SpectralAction.lean", "lichnerowicz"),
    ("SpectralAction.lean", "heatKernelExpansion"),
    ("SpectralAction.lean", "seely_dewitt_a0"),
    ("SpectralAction.lean", "seely_dewitt_a4"),
    ("SpectralAction.lean", "spectral_action_expansion"),
    # SpectralFrontier.lean — unbounded-operator interface markers
    ("SpectralFrontier.lean", "UnboundedOp.adjoint"),
    ("SpectralFrontier.lean", "UnboundedOp.isClosed"),
    ("SpectralFrontier.lean", "ProjValuedMeasure"),
    ("SpectralFrontier.lean", "isSpectralMeasureOf"),
    ("SpectralFrontier.lean", "borelFC"),
    ("SpectralFrontier.lean", "UnboundedOp.cayley"),
}

AXIOM_RE = re.compile(r"(?m)^\s*axiom\s+([^\W\d_][\w'.]*)")


def strip_comments_and_strings(text: str) -> str:
    """Remove Lean comments and string literals, preserving newlines.

    Handles: -- line comments, nested /- -/ block comments (docstrings
    /-- -/ and module docs /-! -/ are block comments), and "..." string
    literals with backslash escapes. Char literals are not specially
    handled (a lone ' in prose only occurs inside comments/strings here,
    and identifier primes like x' must not start a literal).
    """
    out = []
    i, n = 0, len(text)
    depth = 0          # block comment nesting depth
    in_line = False    # inside -- comment
    in_str = False     # inside "..." string
    while i < n:
        c = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_line:
            if c == "\n":
                in_line = False
                out.append(c)
            i += 1
        elif depth > 0:
            if c == "/" and nxt == "-":
                depth += 1
                i += 2
            elif c == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if c == "\n":
                    out.append(c)
                i += 1
        elif in_str:
            if c == "\\":
                i += 2
            elif c == '"':
                in_str = False
                i += 1
            else:
                if c == "\n":
                    out.append(c)
                i += 1
        else:
            if c == "-" and nxt == "-":
                in_line = True
                i += 2
            elif c == "/" and nxt == "-":
                depth = 1
                i += 2
            elif c == '"':
                in_str = True
                i += 1
            else:
                out.append(c)
                i += 1
    return "".join(out)


def collect_axioms(tree: Path):
    found = set()
    for path in sorted(tree.rglob("*.lean")):
        rel = path.relative_to(tree).as_posix()
        clean = strip_comments_and_strings(path.read_text(encoding="utf-8"))
        for m in AXIOM_RE.finditer(clean):
            found.add((rel, m.group(1)))
    return found


def main(argv):
    root = Path(__file__).resolve().parent.parent
    if "--root" in argv:
        root = Path(argv[argv.index("--root") + 1]).resolve()
    tree = root / "lean" / "ThetLogos"
    if not tree.is_dir():
        print(f"FAIL: Lean tree not found at {tree}")
        return 1
    found = collect_axioms(tree)
    unapproved = sorted(found - APPROVED)
    missing = sorted(APPROVED - found)
    ok = True
    if unapproved:
        ok = False
        print("FAIL: unapproved axiom declarations (not in AXIOMS.md census):")
        for rel, name in unapproved:
            print(f"  {rel}: axiom {name}")
    if missing:
        ok = False
        print("FAIL: approved axioms missing from the tree (inventory drift):")
        for rel, name in missing:
            print(f"  {rel}: axiom {name}")
    if ok:
        print(f"PASS: {len(found)} axiom declarations, all in the approved census.")
        return 0
    print("See AXIOMS.md for the census and the maintenance rule.")
    return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
