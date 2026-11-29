import Mathlib.Tactic
import ThetLogos.TripletGenerationPin

/-!
# ThetLogos.TripletGenerationBrick1 — Dial 1 ternary-triplet route, Brick 1 (verdict)

Working label only — naming is Zero's hand. Brick 1 of the
Dial-1 ternary-triplet route; Brick 0 is
`ThetLogos.TripletGenerationPin` (statement pin, 5 defs);
scope of record:
`~/workspace/your_files/dial1-ternary-triplet-scope-DRAFT-2026-11-27.md`
(§§3–4: the pre-registered kill and the brick spec).

TIER: T1-form verdict on a T5 scope, NO CLAIM. Grade:
lane-grade bank only. Dial effect: Dial 1 does NOT move —
**K-DIAL1-COINCIDE FIRES at proof rank** (theorem 2 below
proves Brick 0's decl 4, `dial1CoincideKill`), and decl 5
(`generationForcingTarget`) is REFUTED (theorem 3 below).
A kill firing moves no dial; and even if forcing had been
proved instead, it would still have moved no dial until a
WP1 re-run. Dial 1 = 0; dials 0/4. WP1 stands: NO candidate
enrolls, count ZERO.

## The verdict, stated plainly

The forcing target was attempted honestly first, in the
analysis recorded on Brick 0's face and in scope §4: a
single function `f` of the tripotent grade card alone would
have to return the generation factor of EVERY replicated
seat. It cannot: the replicated seats over `Fin 2` and
`Fin 3` share the same one-generation tripotent grading
(the grading lives in the block; replication does not touch
it — `ThreeGen`'s own honesty boundary: "Triplication is
IMPOSED, not derived"), so both seats present the same
input `tripotentGradeCard` to `f`, while their generation
factors are 2 and 3. No function returns two different
values at one input. Decl 5 is therefore false, proved
below as `generation_forcing_target_false`.

What is true is decl 4: a replicated seat exists whose
generation factor differs from the corpus seat's — the
seat over `Fin 2`, with factor 2 ≠ 3 = `genReplication`
(theorem 1 computes the corpus seat's factor from its own
index data, `I96` against `I32`). That is exactly the
pre-registered firing condition of **K-DIAL1-COINCIDE**
(scope §3): the tripotent 3 and the generation 3 are equal
in value with no forcing structure between them. The route
closes with the reason banked.

Bank discipline: this brick is exactly 3 theorems; the
census of record is not moved by this brick.
-/

namespace ThetLogos

/-- The corpus seat's generation factor, computed from the
seat's own index data: `Fintype.card I96 / Fintype.card I32`
with `I96 := I32 × Fin 3` and `I32 := Fin 32`, i.e. 96 / 32. -/
theorem genReplication_eq : genReplication = 3 := by
  unfold genReplication
  simp [Fintype.card_prod]

/-- **K-DIAL1-COINCIDE FIRES at proof rank** (Brick 0, decl
4): the replicated seat over the generation index `Fin 2`
carries the same one-generation tripotent grading as every
replicated seat, while its generation factor is
`Fintype.card (Fin 2) = 2`, and `2 ≠ 3 = genReplication`.
The two quantities are independent. -/
theorem dial1_coincide_kill_fires : dial1CoincideKill := by
  refine ⟨Fin 2, inferInstance, ?_, ?_⟩
  · simp
  · rw [genReplication_eq]
    simp

/-- Brick 0, decl 5 REFUTED: no single function of the
tripotent grade card returns every replicated seat's
generation factor. A putative `f` applied to the seats over
`Fin 2` and `Fin 3` would give `2 = f tripotentGradeCard`
and `3 = f tripotentGradeCard` — two different naturals
equal to the same value. -/
theorem generation_forcing_target_false : ¬ generationForcingTarget := by
  rintro ⟨f, hf⟩
  have h2 := hf (Fin 2) inferInstance
  have h3 := hf (Fin 3) inferInstance
  simp only [Fintype.card_fin] at h2 h3
  omega

end ThetLogos
