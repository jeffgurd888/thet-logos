/-
# TernaryJunctionDualPairPin — the junction dual pair: both faces,
the stated maps between them, and the common-shift transport laws
(brick J-4)

**Lane grade only — built in an isolated worktree, not integrated, not in
the census. NO CLAIM. Dials 1/4, moved 0.**

**Scope: ~/workspace/proactivity/ternary-winding-junction-scope-2026-12-22.md
§3 brick J-4, §4 (the exam it packages for), §5 (guards), §6 (chairs).**

THE PAIR OBJECT: one seat carrying both faces — the directed readout
`J_dir` (J-2, ledger 481) and the symmetric readout `J_sym` (J-3) —
with the two **stated maps** of the correspondence, in exponent
currency:

- `symmetrize` — the directed → symmetric map: the symmetrization of
  the seat's directed data, the three mediator exponents read off the
  seat (`altSum` at the three placements). `symmetrize_eq` proves it
  lands on the symmetric face: `symmetrize P = J_sym(P.seat)`.
- `recoverDir` — the symmetric → directed recovery map: from the
  pair's symmetric-face **construction data** — the mediator-term
  family whose sum is `J_sym` — it reads back the B-mediator term
  (tube B mediating, the placement the seat itself carries).
  `recoverDir_eq` proves it lands on the directed face:
  `recoverDir P = J_dir(P.seat)`.

**The recovery design decision, stated on the face:** recovery runs
through the symmetric face's construction data (the term family), not
through the bare summed readout number. The bare readout is one
complex number; what it forgets is real, and it is priced exactly —
at the J-5 exam's fourth conjunct, where the characterizing data (the
pair of readouts) is characterized with its ambiguity named. No
theorem in this brick or the next claims a recovery of the directed
readout, let alone of the junction, from the bare symmetric number
alone.

THE TRANSPORT LAWS (the exam's third conjunct, proved here at every
seat): under a **common winding shift** — every slot's winding raised
by the same `t` (`shiftJ`) — both faces and both stated maps
transport by the *same* factor `φ(t)`:

  `J_dir(shiftJ J t) = φ(t) · J_dir(J)`,
  `J_sym(shiftJ J t) = φ(t) · J_sym(J)`,

because every mediator exponent `w_A − w_B + w_C` gains exactly `t`
(the two raised slots and the one lowered slot net `+t`). The two
naive alternatives are false and are refuted at the exam (J-5), not
here: the symmetric readout is not three times the directed (the
mediator terms are not equal in general), and neither readout is
shift-invariant for `φ(t) ≠ 1`.

**THIS BRICK EARNS NOTHING BY EXISTING, AND SAYS SO.** The pair is a
packaging brick in the house's settled shape (G-4, H-D1): a structure,
stated maps as definitions, and laws relating the packaged data to
the faces built before it. The chair's ruling — Zero, 2026-12-22
00:22 EST, "both in duality" — is **not** discharged here: duality is
earned only by the four-conjunct exam at J-5, and nothing in this
brick asserts it. The face assignment (chair J-C8) stays **UNMADE**:
nothing here identifies the directed face as generation or the
symmetric face as identity, or the reverse.

FENCES ON THE FACE: as on J-1/J-2/J-3 — finite grade only; no
physical claim; B-45 (no `x ↔ p` term; conjugation is orientation
reversal, not a conjugate variable); B-6 grammar only (built *to* the
root pair's grammar, not a seat of it); B-22 shadow names.
**K-TST-STRING stays ARMED.**

THIS BRICK'S KILL TABLE (scope §5):
- **K-JUNCTION-PAIRWISE — stays ARMED, decided only at the J-5
  exam.** The pair construction neither discharges nor triggers it;
  the exam carries both J-2's proved pairwise factorization of
  `J_dir` and J-3's exhibited three-term structure of `J_sym`.
- **K-JUNCTION-COSTUME — not engaged here:** this brick asserts no
  correspondence verdict; the exam does. If any exam conjunct fails
  there, the kill fires there, at full volume.
- **K-JUNCTION-SPECTATOR — not re-tested here:** both faces' slot
  participation was tested at their own bricks (J-2 directed, J-3
  symmetric) and neither fired.
- **K-JUNCTION-CONJ — stays armed** (J-2's seat tests stand).
- **K-JUNCTION-FACE-COSTUME — decided at J-3** (did not fire).
- **K-JUNCTION-EXAM-SWAP — J-5**, not engaged here.
- **K-TST0-COSTUME, K-Q2-BUILT-IN — standing:** the stated maps are
  definitions carrying proved landing laws (`symmetrize_eq`,
  `recoverDir_eq`); no invariant or verdict is inserted as data.

WHAT THIS BRICK PROVES:
  1. the stated maps land on the faces: `symmetrize_eq`,
     `recoverDir_eq` — each passes through J-2's proved closed form,
     not through this brick's definitions alone;
  2. the common-shift transport of both faces by the same factor
     `φ(t)`: `dirValue_shiftJ`, `symValue_shiftJ` (on
     `altSum_shiftJ`: every mediator exponent gains exactly `t`);
  3. the stated maps transport with the faces: `recoverDir_shiftJ`,
     `symmetrize_shiftJ` — the correspondence commutes with the
     common shift.
  Discharges the packaging half of scope obligation O6 for brick
  J-4; the exam half is J-5.
-/

import ThetLogos.TernaryJunctionSeatPin
import ThetLogos.TernaryJunctionDirectedFacePin
import ThetLogos.TernaryJunctionSymmetricFacePin

namespace ThetLogos.TernaryJunctionDualPairPin

open ThetLogos.TernaryJunctionSeatPin
open ThetLogos.TernaryJunctionDirectedFacePin
open ThetLogos.TernaryJunctionSymmetricFacePin

variable {n : ℕ}

/-- The junction dual pair: one seat, both faces. The pair carries
the seat and nothing else — both readouts, both stated maps, and
every law are computed or proved from the seat, never stored as
data. -/
structure TernaryJunctionPair (n : ℕ) where
  /-- The underlying junction seat (J-1), carrying both faces. -/
  seat : TernaryJunction n

/-- The common winding shift: every slot's winding raised by the
same `t`, every other register and the phase carried unchanged —
built from J-1's `tubeWithWind` at all three slots (J-3's
`withWinds` pattern, shifted instead of set). The junction operation
the exam's third conjunct transports along. -/
def shiftJ (J : TernaryJunction n) (t : ℤ) : TernaryJunction n :=
  ⟨tubeWithWind J.tubeA (J.tubeA.wind + t),
    tubeWithWind J.tubeB (J.tubeB.wind + t),
    tubeWithWind J.tubeC (J.tubeC.wind + t), J.zeta, J.zeta_prim⟩

/-- The stated directed → symmetric map, in exponent currency: the
symmetrization of the seat's directed data — the winding values of
the three mediator exponents (`altSum` at the seat and its two
cyclic re-placements). Proved to land on the symmetric face by
`symmetrize_eq`. Noncomputable because `windValue` is. -/
noncomputable def symmetrize (P : TernaryJunctionPair n) : ℂ :=
  windValue P.seat (altSum P.seat)
    + windValue P.seat (altSum (cycJ P.seat))
    + windValue P.seat (altSum (cycJ (cycJ P.seat)))

/-- The stated symmetric → directed recovery map: from the pair's
symmetric-face construction data — the mediator-term family whose
sum is the symmetric readout — the B-mediator term, read in exponent
currency as the winding value of the seat's own mediator exponent.
Proved to land on the directed face by `recoverDir_eq`. Recovery
from the bare summed readout number is **not** what this map is and
is claimed nowhere; the readout's fiber is characterized, ambiguity
named, at the J-5 exam. Noncomputable because `windValue` is. -/
noncomputable def recoverDir (P : TernaryJunctionPair n) : ℂ :=
  windValue P.seat (altSum P.seat)

/-- The common shift carries the seat's phase: winding values at a
shifted junction are the seat's own winding values. -/
theorem windValue_shiftJ (J : TernaryJunction n) (t k : ℤ) :
    windValue (shiftJ J t) k = windValue J k :=
  rfl

/-- Every mediator exponent gains exactly `t` under the common
shift: the two raised slots and the one lowered slot net `+t`. The
arithmetic heart of the transport laws. -/
theorem altSum_shiftJ (J : TernaryJunction n) (t : ℤ) :
    altSum (shiftJ J t) = altSum J + t := by
  show (J.tubeA.wind + t) - (J.tubeB.wind + t) + (J.tubeC.wind + t)
      = (J.tubeA.wind - J.tubeB.wind + J.tubeC.wind) + t
  ring

/-- Transport of the directed face: under the common winding shift
the directed readout is multiplied by `φ(t)` — the same factor the
symmetric face transports by (`symValue_shiftJ`). -/
theorem dirValue_shiftJ (J : TernaryJunction n) (t : ℤ) :
    dirValue (shiftJ J t) = windValue J t * dirValue J := by
  rw [dirValue_closed, dirValue_closed, altSum_shiftJ]
  show windValue J (altSum J + t) = windValue J t * windValue J (altSum J)
  rw [windValue_add]
  ring

/-- Transport of the symmetric face: under the common winding shift
the symmetric readout is multiplied by the same factor `φ(t)` —
each of its three mediator exponents gains exactly `t`
(`altSum_shiftJ` at the three placements, through J-3's closed
form). -/
theorem symValue_shiftJ (J : TernaryJunction n) (t : ℤ) :
    symValue (shiftJ J t) = windValue J t * symValue J := by
  rw [symValue_closed, symValue_closed]
  show windValue J ((J.tubeA.wind + t) - (J.tubeB.wind + t)
        + (J.tubeC.wind + t))
      + windValue J ((J.tubeB.wind + t) - (J.tubeC.wind + t)
        + (J.tubeA.wind + t))
      + windValue J ((J.tubeC.wind + t) - (J.tubeA.wind + t)
        + (J.tubeB.wind + t))
    = windValue J t * (windValue J (J.tubeA.wind - J.tubeB.wind
        + J.tubeC.wind)
      + windValue J (J.tubeB.wind - J.tubeC.wind + J.tubeA.wind)
      + windValue J (J.tubeC.wind - J.tubeA.wind + J.tubeB.wind))
  have e1 : (J.tubeA.wind + t) - (J.tubeB.wind + t) + (J.tubeC.wind + t)
      = (J.tubeA.wind - J.tubeB.wind + J.tubeC.wind) + t := by ring
  have e2 : (J.tubeB.wind + t) - (J.tubeC.wind + t) + (J.tubeA.wind + t)
      = (J.tubeB.wind - J.tubeC.wind + J.tubeA.wind) + t := by ring
  have e3 : (J.tubeC.wind + t) - (J.tubeA.wind + t) + (J.tubeB.wind + t)
      = (J.tubeC.wind - J.tubeA.wind + J.tubeB.wind) + t := by ring
  have w1 : windValue J ((J.tubeA.wind - J.tubeB.wind + J.tubeC.wind) + t)
      = windValue J (J.tubeA.wind - J.tubeB.wind + J.tubeC.wind)
        * windValue J t := windValue_add J _ _
  have w2 : windValue J ((J.tubeB.wind - J.tubeC.wind + J.tubeA.wind) + t)
      = windValue J (J.tubeB.wind - J.tubeC.wind + J.tubeA.wind)
        * windValue J t := windValue_add J _ _
  have w3 : windValue J ((J.tubeC.wind - J.tubeA.wind + J.tubeB.wind) + t)
      = windValue J (J.tubeC.wind - J.tubeA.wind + J.tubeB.wind)
        * windValue J t := windValue_add J _ _
  rw [e1, e2, e3, w1, w2, w3]
  ring

/-- The recovery map lands on the directed face: what `recoverDir`
reads back from the symmetric face's construction data **is** the
seat's directed readout. The proof passes through J-2's proved
closed form (`dirValue_closed`), not through this brick's
definitions alone. -/
theorem recoverDir_eq (P : TernaryJunctionPair n) :
    recoverDir P = dirValue P.seat := by
  unfold recoverDir
  exact (dirValue_closed P.seat).symm

/-- The symmetrization map lands on the symmetric face: the stated
directed → symmetric map **is** the seat's symmetric readout. The
proof passes through J-2's proved closed form at the three
placements, not through this brick's definitions alone. -/
theorem symmetrize_eq (P : TernaryJunctionPair n) :
    symmetrize P = symValue P.seat := by
  have h1 : dirValue P.seat = windValue P.seat (altSum P.seat) :=
    dirValue_closed P.seat
  have h2 : dirValue (cycJ P.seat)
      = windValue P.seat (altSum (cycJ P.seat)) :=
    dirValue_closed (cycJ P.seat)
  have h3 : dirValue (cycJ (cycJ P.seat))
      = windValue P.seat (altSum (cycJ (cycJ P.seat))) :=
    dirValue_closed (cycJ (cycJ P.seat))
  unfold symmetrize symValue
  rw [h1, h2, h3]

/-- The recovery map transports with the faces: recovering after a
common shift is the common factor times recovering before it — the
correspondence commutes with junction transport, recovery side. -/
theorem recoverDir_shiftJ (P : TernaryJunctionPair n) (t : ℤ) :
    recoverDir ⟨shiftJ P.seat t⟩ = windValue P.seat t * recoverDir P := by
  have hseat : (⟨shiftJ P.seat t⟩ : TernaryJunctionPair n).seat
      = shiftJ P.seat t := rfl
  rw [recoverDir_eq, recoverDir_eq, hseat, dirValue_shiftJ]

/-- The symmetrization map transports with the faces: symmetrizing
after a common shift is the common factor times symmetrizing before
it — the correspondence commutes with junction transport,
symmetrization side. -/
theorem symmetrize_shiftJ (P : TernaryJunctionPair n) (t : ℤ) :
    symmetrize ⟨shiftJ P.seat t⟩
      = windValue P.seat t * symmetrize P := by
  have hseat : (⟨shiftJ P.seat t⟩ : TernaryJunctionPair n).seat
      = shiftJ P.seat t := rfl
  rw [symmetrize_eq, symmetrize_eq, hseat, symValue_shiftJ]

end ThetLogos.TernaryJunctionDualPairPin
