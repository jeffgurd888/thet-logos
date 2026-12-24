# Building thet-logos from a clean checkout

This is the exact reproduction recipe for the Lean formalization
(Legibility Program, Step 2). Follow it literally; every step names what
success looks like. If a step fails in a way this document does not
describe, the document is wrong — please open an issue with the log.

## 0. Prerequisites

* `git`, and `elan` (the Lean toolchain manager,
  https://github.com/leanprover/elan). `elan` installs the pinned
  toolchain automatically on first use inside the project.
* Python 3 (for the verification scripts in §3). No Python packages are
  required — the scripts are standard-library only.
* Disk: reserve ~15 GB for the toolchain, Mathlib, and build artifacts.
* Network: needed once, to fetch the toolchain, Mathlib, and (in §2)
  Mathlib's precompiled build cache.

## 1. Get the source

```bash
git clone https://github.com/jeffgurd888/thet-logos.git
cd thet-logos
```

The Lean project lives in the `lean/` subdirectory. Everything below
happens there unless a path says otherwise.

## 2. Build

The toolchain is pinned by `lean/lean-toolchain`:

```
leanprover/lean4:v4.35.0-rc3
```

Do **not** substitute another toolchain, and do **not** run
`lake update`: the dependency pins in `lean/lake-manifest.json` are part
of the record (Mathlib is pinned at rev
`516d31250e96c4e8e76888c3d8e2e43a9642b9ee`). `lake update` would move
them.

```bash
cd lean
lake exe cache get     # fetch Mathlib's precompiled oleans (strongly recommended)
lake build             # build the ThetLogos library (the default target)
```

Expected results:

* `lake exe cache get` downloads Mathlib's prebuilt artifacts for the
  pinned revision. Without it, `lake build` compiles Mathlib from
  source first — the same final result, but many hours instead of
  minutes. If the cache fetch fails, the build still works; it is
  simply slow.
* `lake build` finishes with exit code 0 and the line
  `Build completed successfully (9782 jobs)` at the post-repair tree
  (the job count is a property of the tree; it grows as modules are
  added — at the 2026-12-24 axiom-repair tree it is 9,782).
* Wall-clock character: most modules compile in seconds. The long pole
  is the root module `ThetLogos.lean`, which imports the whole library;
  on the desk's machine that single step takes roughly 20–50 minutes,
  and a full from-scratch library build (with Mathlib already cached)
  is of the same order overall. A silent stretch while the root module
  compiles is normal, not a hang.

## 3. Verify (post-build checks)

Run from the repository root:

```bash
python3 scripts/check_axioms.py
```

Expected: exit 0 — the tree's axiom set is exactly the approved census
of 46 axiom declarations catalogued in `AXIOMS.md`. Any axiom outside
the inventory, or an approved axiom gone missing, fails the check.

```bash
python3 scripts/census.py
```

Expected output on the post-repair tree (2026-12-24):

```
STRICT=24102
MODULES=1137
LEMMA=142
PREFIXED_ATTR=76
PREFIXED_PRIVATE=80
PREFIXED_OTHER=0
SUBDIR_THEOREMS=504
FILES_SCANNED=1136
```

`STRICT` is the repository's headline census: `theorem` declarations in
the top-level modules, counted by the one published method whose full
definition — what it counts, what it excludes, and the documented
history of the legacy chain figure it replaced — is in the header of
`scripts/census.py`.

```bash
cd lean && python3 scripts/check_no_sorry.py
```

Expected: `ZERO-SORRY GATE PASS` — no `sorry` in code position anywhere
in the corpus.

## 4. Notes

* The Python engines under `python/` are a separate, older artifact;
  see `docs/REPRODUCIBILITY.md` for them. For the Lean formalization,
  this file supersedes the Lean section of that document (which named
  a stale toolchain, v4.35.0-rc2; the pin of record is the
  `lean-toolchain` file, v4.35.0-rc3).
* Nothing in the build requires an account, a key, or a service. If it
  builds and the three checks pass, you have reproduced the corpus.
