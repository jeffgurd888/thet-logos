import Mathlib.Tactic
import ThetLogos.ThreeGen
import ThetLogos.TRO

/-!
# ThetLogos.TripletGenerationPin — Dial 1 from the ternary adjointed triplet, registered (Brick 0)

Working label only — naming is Zero's hand. Brick 0 (statement
pin) of the Dial-1 ternary-triplet route; scope of record:
`~/workspace/your_files/dial1-ternary-triplet-scope-DRAFT-2026-11-27.md`
(§4 is this brick's spec). Fired by Zero's bench program
("do all of them", 2026-11-28); the route itself was ordered by
Zero's Dial-1 forcing directive, 2026-11-27 16:46 EST: "force
dial 1 to move from the Ternary adjointed triplet."

TIER: T5 scope, T1 statement form, NO CLAIM. Grade: lane-grade
bank only; **0 strict by design** — a pin poses the question in
T1 form and proves nothing. Dial effect: NONE. Brick 0 moves no
dial, enrolls nothing, claims nothing. The scope's verdict
stands on this module's face: **NO candidate enrolls, count
ZERO; WP1 stands.** Dial 1 = M-U2 (one measured number proved
as an OUTPUT of the finite structure, derived not input,
kernel-checked); a dial moves only on a proved theorem closing
part of its pre-registered statement — never by declaration,
effort, or ruling.

## What this pin poses

Two named quantities, both read off the corpus's own finite
structures with zero measured inputs:

- the **generation factor** of the Standard Model seat — the
  replication count of the one-generation block (`DF_oneGen`,
  `ThetLogos.FiniteSpectralTriple`) in the seat construction
  (`ThetLogos.ThreeGen`, where the seat's index type is
  `I96 := I32 × Fin 3` and the triplicated Dirac is
  `smDirac3diag (DF_oneGen …)`);
- the **tripotent grade count** — the cardinality of the
  self-adjoint tripotent spectrum set `{-1, 0, 1}`, whose
  containment is kernel-checked at
  `tripotent_selfadjoint_spectrum` (`ThetLogos.TRO`):
  every eigenvalue `μ` of a self-adjoint tripotent satisfies
  `μ^3 = μ`, hence `μ ∈ {-1, 0, 1}`. The self-adjointness
  hypothesis may not be dropped: `tripotent_selfadjoint_sharp`
  (same module) exhibits `Complex.I • 1`, a tripotent whose
  spectrum is `{Complex.I}` — cited here as the reason the
  grading is the SELF-ADJOINT tripotent grading.

The question posed: is the first quantity FORCED by the second
(decl 3, bare form; decl 5, structural form) — or is their
numerical agreement a coincidence (decl 4, the kill)?

## The pre-registered kill, quoted on the face

**K-DIAL1-COINCIDE** (scope §3, pre-registered before this
brick was drafted): the candidate dies as a coincidence if the
equality `genReplication = tripotentGradeCard` is merely
numerical — the two quantities are independent: seats of the
corpus's construction pattern exist with the same tripotent
grading and a different generation factor; equivalently, the
generation factor is not a function of the tripotent grading.
Brick 1 fires this kill by proving decl 4
(`dial1CoincideKill`), or refutes it by proving decl 5
(`generationForcingTarget`).

Why decl 4 is stated over replication index types: the
tripotent grading lives in the ONE-GENERATION ternary
structure (the TRO of the seat's block); replication tensors
that block with an identity on the generation index and does
not touch its TRO — `ThreeGen`'s own header states the
honesty boundary verbatim: "Triplication is IMPOSED, not
derived: nothing selects three generations from thet
primitives." A replicated seat over any finite index type `ι`
therefore carries the SAME tripotent grade card by
construction, while its generation factor is `card ι`. Decl 4
asserts such an `ι` exists with `card ι ≠ genReplication`;
decl 5 asserts the opposite determination, that some single
function of the grade card alone returns every replicated
seat's generation factor.

**Expected honest outcome, stated in advance (scope §4):**
Brick 1 attempts decl 5, fails against the
one-generation-at-a-time construction, and proves decl 4
instead — **K-DIAL1-COINCIDE fires at proof rank** and the
route closes with the reason banked. A forcing proof would be
the surprise, and would still move no dial until the WP1 test
re-runs on it.

Other kills of record on this route (scope §3, audit rank,
already fired in the scope): K-DIAL1-CIRC (on C5),
K-DIAL1-NOMATCH (on C2), K-DIAL1-PARAM (on C4/C6/C7 — the TRO
laws are n-generic).

Bank discipline: this brick is exactly 5 declarations, all
definitions; no theorem is stated or proved; the census of
record is not moved by this brick.
-/

namespace ThetLogos

/-- The corpus's generation factor, pinned as a named quantity
in its own right: the replication count of the one-generation
block in the seat construction, read off the seat's own index
data — the seat index `I96` (`ThetLogos.ThreeGen`,
`I96 := I32 × Fin 3`) against the one-generation index `I32`
(`ThetLogos.Scaffold32`). NOT assigned a literal by hand: the
value is whatever the seat's own types compute it to be. The
one-generation block being replicated is `DF_oneGen`
(`ThetLogos.FiniteSpectralTriple`), triplicated by
`smDirac3diag`. -/
def genReplication : ℕ := Fintype.card I96 / Fintype.card I32

/-- The tripotent grade count, pinned as a named quantity: the
cardinality of the self-adjoint tripotent spectrum set
`{-1, 0, 1}` — the exact set that
`tripotent_selfadjoint_spectrum` (`ThetLogos.TRO`)
kernel-checks as containing the spectrum of every self-adjoint
tripotent. `tripotent_selfadjoint_sharp` is cited on this
module's face as the reason the self-adjointness hypothesis
may not be dropped. -/
noncomputable def tripotentGradeCard : ℕ := Set.ncard ({-1, 0, 1} : Set ℂ)

/-- The forcing proposition, stated **unproved**: the bare
numerical claim that the generation factor equals the
tripotent grade count, asserted of the two named quantities
as defined. Its structural form is `generationForcingTarget`
below; this bare form alone, even if proved, would be exactly
what K-DIAL1-COINCIDE audits. -/
def generationForcedByTripotent : Prop :=
  genReplication = tripotentGradeCard

/-- **K-DIAL1-COINCIDE in provable-or-killable form**: the two
quantities are independent — there is a replicated seat of the
corpus's construction pattern (one-generation block tensored
with an identity over a finite generation index `ι`) whose
generation factor differs from the corpus seat's, while its
tripotent grading is the same one-generation grading (the
grading lives in the block; replication does not touch it).
Brick 1 fires the kill by proving this statement. -/
def dial1CoincideKill : Prop :=
  ∃ (ι : Type) (_ : Fintype ι), 0 < Fintype.card ι ∧ Fintype.card ι ≠ genReplication

/-- The Brick-1 target in structural form: the generation
factor of every replicated seat is **determined by** the
tripotent grading of the seat's TRO — some single function of
the grade card alone returns every replicated seat's
generation factor. A determination statement, not a numerical
match. Proving this (with `generationForcedByTripotent` as its
corollary at the corpus seat) is the only event on this route
that could ever speak to Dial 1, and even then only through a
WP1 re-run. -/
def generationForcingTarget : Prop :=
  ∃ f : ℕ → ℕ, ∀ (ι : Type) (_ : Fintype ι), Fintype.card ι = f tripotentGradeCard

end ThetLogos
