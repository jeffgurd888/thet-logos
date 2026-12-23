/-
# MaxwellianSaddleFacePin — M-2 of the Maxwellian Seat line: THE SADDLE

LANE GRADE. Built in an isolated worktree (`~/workspace/thet-logos-m2`,
branch `m2-maxwellian-saddle-face`, base master HEAD `281d1daf64`,
ledger 492). NOT integrated, NOT in the census. NO CLAIM; dials 1/4
moved 0.

## Origin

Zero's seeing 2026-12-23 10:00 EST, verbatim: "these are the primitives
to gravity" — quoted here as the line's MOTIVATION (T5), NOT as
evidence, and no statement in this module asserts it as content.
Zero's firing 2026-12-23 10:03 EST: "yes build the maxwellian seat
saddle and face".

Governing scope: `~/workspace/proactivity/maxwellian-seat-scope-2026-12-23.md`
§3 (brick M-2), §4 (the saddle: §4.1 the split, §4.2 the saddle
package, §4.3 the depth-2 nesting, §4.4 the verdict standard), §6
(kills), §7 (chair M-C4(a): complement datum with the
section-monotonicity + balance-locus package, labeled a shadow), §10
(fences). Lane brief:
`~/workspace/proactivity/maxwellian-seat-line-2026-12-23/M2-lane-brief.md`.

## What this brick proves

The Maxwellian seat's data `(r, c, l)` splits as ambient + complement:
the face sees the in-phase gain `r` and the quadrature difference
`quadDiff = c - l`, packaged as the face datum
`faceRatio = r + quadDiff * I`; what the face cannot see is the
quadrature balance `quadBalance = c + l`, the complement. The diagonal
shift `(c, l) ↦ (c + 1, l + 1)` — the derived seat `shiftSeat` — is an
exact symmetry of the face and an exact non-symmetry of the seat: at
every seat, `shiftSeat S ≠ S`, `faceRatio (shiftSeat S) = faceRatio S`,
and `quadBalance (shiftSeat S) = quadBalance S + 2`. The face is
exactly sized by its ambient, in both directions: it is a function of
the ambient pair `(r, quadDiff)` alone, and the ambient is recoverable
from it (`(faceRatio S).re = r`, `(faceRatio S).im = quadDiff`). The
saddle package: the quadrature readout strictly increases along the
leading-gain section and strictly decreases along the lagging-gain
section, and its zero locus — the balance — is exactly the diagonal
`c = l`, with the lead and lag regions characterized on either side.
The nesting iterates to depth 2: the complement pair itself splits
into the same difference and balance, and the two levels together are
lossless (`c = (d + b) / 2`, `l = (b - d) / 2`; seats with equal `r`,
`d`, `b` are equal).

## The face

The saddle here is the section-monotonicity + balance-locus package
on the quadrature readout — a labeled SHADOW (B-22) of the
duality-closing scope's grid saddle predicate, a different formal
species, not that predicate. This saddle is a COUSIN of D-2's object
in the duality-closing scope, not D-2's object in a new host: the
grammar is shared (complement datum, witness pair, exact-size
equality, verdict standard), the objects differ (D-2's complement is
a boundary section of a chain carrier with a counted non-uniqueness
engine; this seat's complement is the quadrature balance with a
symmetry engine). This brick does not fire the D-line.

The face is exactly sized by its ambient AND does not determine its
seat — the two halves are one verdict and are stated together.

This seat is a FINITE ANALOGUE ONLY — phasor algebra over ℂ at one
seat; it is not Maxwell's equations, not a field theory, and not a
statement about gravity; continuum Maxwell has no seat in this corpus
(Dec 10 atlas record).

## The verdict (scope §4.4, as landed)

EARNED, in the restricted labeled sense of scope §§4.1–4.3: the
Maxwellian seat contains a proved ill-posed saddle face — ill-posed
in the uniqueness leg, exactly sized by the ambient, saddle as the
section-monotonicity shadow, nested at depth 2. Every qualifier in
that sentence is part of the verdict.

## Kill lines

* K-SADDLE-COSTUME does not fire: the monotonicity directions, the
  balance locus, and the depth-2 nesting all land as priced; the
  shadow is labeled a shadow, never presented as the closing scope's
  grid predicate.
* K-SADDLE-WELLPOSED-SMUGGLE does not fire: the non-uniqueness
  (`faceRatio_shift` with `shiftSeat_ne`) and the exact size
  (`faceRatio_re`, `faceRatio_im`, `face_determined`) are stated
  together, at the same volume, in this header and in the module.
* K-MAXWELL-EXAM-SWAP does not fire: the witness seat is derived from
  the seat's own data by the named shift, at every seat, with no
  search and no hand-written exhibit.
* K-MAXWELL-COSTUME does not fire: no statement in this module
  presents the seat as field theory, Maxwell's equations, or gravity;
  the seeing above is quoted as motivation only.
* K-MAXWELL-CONTINUUM-SMUGGLE does not fire: every proof is ℂ/ℝ
  algebra from the seat's data; no field, manifold, differential
  equation, limit, or time variable appears.
* K-MAXWELL-DEPENDENCY does not fire: M-1 + Mathlib only; nothing
  from the D-line, the junction line, or the Gibbs machinery is
  imported.
* K-TST-STRING / K-TST-MATTER stay ARMED. NO CLAIM, dials 1/4 moved 0.
  Finite analogue only.
-/

import Mathlib.Tactic
import ThetLogos.MaxwellianSeatPin

namespace ThetLogos.MaxwellianSaddleFacePin

open ThetLogos.MaxwellianSeatPin

/-- The quadrature difference: what the face sees of the quadrature
pair — the leading gain minus the lagging gain. -/
def quadDiff (S : MaxwellianSeat) : ℝ := S.c - S.l

/-- The quadrature balance: the complement — what the face does not
see — the leading gain plus the lagging gain. -/
def quadBalance (S : MaxwellianSeat) : ℝ := S.c + S.l

/-- The face datum: the combined response ratio, as a function of the
ambient `(r, quadDiff)` alone. -/
def faceRatio (S : MaxwellianSeat) : ℂ := (S.r : ℂ) + (quadDiff S : ℂ) * Complex.I

/-- The derived shift seat: the diagonal shift on the quadrature pair,
derived from the seat's own data — gains `r, c + 1, l + 1`, positivity
by the seat's own fields. -/
def shiftSeat (S : MaxwellianSeat) : MaxwellianSeat :=
  ⟨S.r, S.c + 1, S.l + 1, S.r_pos, by linarith [S.c_pos], by linarith [S.l_pos]⟩

/-- The shift seat's leading gain is the seat's, plus one. -/
theorem shiftSeat_c (S : MaxwellianSeat) : (shiftSeat S).c = S.c + 1 := rfl

/-- The shift seat's lagging gain is the seat's, plus one. -/
theorem shiftSeat_l (S : MaxwellianSeat) : (shiftSeat S).l = S.l + 1 := rfl

/-- The witness is a genuinely different seat (via the `c`
component). -/
theorem shiftSeat_ne (S : MaxwellianSeat) : shiftSeat S ≠ S := by
  intro h
  have hc := congrArg MaxwellianSeat.c h
  rw [shiftSeat_c] at hc
  linarith

/-- The shift is invisible to the difference. -/
theorem quadDiff_shift (S : MaxwellianSeat) : quadDiff (shiftSeat S) = quadDiff S := by
  simp only [quadDiff, shiftSeat_c, shiftSeat_l]
  ring

/-- And the shift moves the complement by exactly 2: the hole is real
data. -/
theorem quadBalance_shift (S : MaxwellianSeat) :
    quadBalance (shiftSeat S) = quadBalance S + 2 := by
  simp only [quadBalance, shiftSeat_c, shiftSeat_l]
  ring

/-- THE NON-UNIQUENESS: two distinct seats, one face — the pin fails,
by a derived witness at every seat. -/
theorem faceRatio_shift (S : MaxwellianSeat) : faceRatio (shiftSeat S) = faceRatio S := by
  have hr : (shiftSeat S).r = S.r := rfl
  unfold faceRatio
  rw [hr, quadDiff_shift]

/-- The face's real part is the in-phase gain: the ambient is
recoverable from the face (first half). -/
theorem faceRatio_re (S : MaxwellianSeat) : (faceRatio S).re = S.r := by
  simp [faceRatio]

/-- The face's imaginary part is the quadrature difference: the
ambient is recoverable from the face (second half). With
`faceRatio_re`: the face is *at least* the ambient. -/
theorem faceRatio_im (S : MaxwellianSeat) : (faceRatio S).im = quadDiff S := by
  simp [faceRatio]

/-- The face is a function of the ambient alone: equal `r` and equal
quadrature difference give equal faces (the face is *at most* the
ambient). With `faceRatio_re` and `faceRatio_im`: EXACT SIZE, both
directions. -/
theorem face_determined {S₁ S₂ : MaxwellianSeat} (hr : S₁.r = S₂.r)
    (hd : quadDiff S₁ = quadDiff S₂) : faceRatio S₁ = faceRatio S₂ := by
  unfold faceRatio
  rw [hr, hd]

/-- The pass, leading section: along the leading gain (lagging gain
held), the quadrature readout strictly rises toward lead. -/
theorem quadDiff_strictMono_c {S S' : MaxwellianSeat} (hl : S'.l = S.l)
    (hc : S.c < S'.c) : quadDiff S < quadDiff S' := by
  simp only [quadDiff]
  linarith

/-- The pass, lagging section: along the lagging gain (leading gain
held), the quadrature readout strictly falls toward lag. -/
theorem quadDiff_strictAnti_l {S S' : MaxwellianSeat} (hc : S'.c = S.c)
    (hl : S.l < S'.l) : quadDiff S' < quadDiff S := by
  simp only [quadDiff]
  linarith

/-- The balance locus is exactly the diagonal: the quadrature readout
vanishes iff the two quadrature gains are equal. -/
theorem quadDiff_eq_zero_iff (S : MaxwellianSeat) : quadDiff S = 0 ↔ S.c = S.l := by
  simp only [quadDiff, sub_eq_zero]

/-- The lead region: the quadrature readout is positive iff the
leading gain exceeds the lagging gain. -/
theorem quadDiff_pos_iff (S : MaxwellianSeat) : 0 < quadDiff S ↔ S.l < S.c := by
  simp only [quadDiff, sub_pos]

/-- The lag region: the quadrature readout is negative iff the lagging
gain exceeds the leading gain. -/
theorem quadDiff_neg_iff (S : MaxwellianSeat) : quadDiff S < 0 ↔ S.c < S.l := by
  simp only [quadDiff, sub_neg]

/-- Nesting, recovery half 1: the leading gain is recovered from the
split — difference plus balance, halved. -/
theorem c_eq_of_split (S : MaxwellianSeat) :
    S.c = (quadDiff S + quadBalance S) / 2 := by
  simp only [quadDiff, quadBalance]
  ring

/-- Nesting, recovery half 2: the lagging gain is recovered from the
split — balance minus difference, halved. -/
theorem l_eq_of_split (S : MaxwellianSeat) :
    S.l = (quadBalance S - quadDiff S) / 2 := by
  simp only [quadDiff, quadBalance]
  ring

/-- The two split levels together are lossless: ambient + complement
determine the seat — the split of the split, depth 2, exhibited with
its recovery. -/
theorem seat_ext_of_split {S₁ S₂ : MaxwellianSeat} (hr : S₁.r = S₂.r)
    (hd : quadDiff S₁ = quadDiff S₂) (hb : quadBalance S₁ = quadBalance S₂) :
    S₁ = S₂ := by
  have hc : S₁.c = S₂.c := by
    rw [c_eq_of_split S₁, c_eq_of_split S₂, hd, hb]
  have hl : S₁.l = S₂.l := by
    rw [l_eq_of_split S₁, l_eq_of_split S₂, hd, hb]
  obtain ⟨r₁, c₁, l₁, _, _, _⟩ := S₁
  obtain ⟨r₂, c₂, l₂, _, _, _⟩ := S₂
  simp only [MaxwellianSeat.mk.injEq]
  exact ⟨hr, hc, hl⟩

end ThetLogos.MaxwellianSaddleFacePin
