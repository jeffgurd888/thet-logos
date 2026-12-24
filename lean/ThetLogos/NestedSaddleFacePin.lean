import Mathlib.Tactic
import ThetLogos.SaddleFaceSeatPin

/-!
# NestedSaddleFacePin — D-3 of the duality-closing line: the crux verdict

**Lane grade only — built in an isolated worktree, not integrated, not in
the census. NO CLAIM. Dials 1/4, moved 0.**

**VERDICT — BRANCH A: THE OBSTRUCTION STANDS, NAMED.** At the D-2
seat's derived nested-saddle face, the pin fails and the size is
exact, in one conjunction (`nested_saddle_face_crux`, below): two
distinct seats, derived from the seat's own data by a named shift of
the ambient alone, carry **the same face datum** — the face cannot
tell its seats apart — while each seat's face size is nevertheless
exactly its own ambient's named size function. **The construction
contains a proved ill-posed nested saddle face** — ill-posed in the
uniqueness leg, at the stated seat, in the finite analogue — standing
inside the closing as its one named obstruction, not smoothed over
by it. Chair D-C2(a): a verdict either way closes the crux; branch A
is the verdict that landed. Branch B (the door) was not built —
exactly one branch builds (scope §5) — and nothing here asserts
branch B's statement in either direction.

**Which parts carried the weight** (scope §9's standing question,
answered on the face): the **saddle** does real work — D-2's
predicate fails on the plain exhibit, so the nested-saddle face is a
genuine species, not a name for every face. The **pin failure** is
proved two ways: by a derived symmetry of the face at *every* seat
(the ambient shift below — an exact symmetry of the face and an
exact non-symmetry of the seat, the M-2 engine in this seat's
grammar), and by the counting content of §4.1 in injection form: the
fiber of the pin over any one face contains a full copy of the
ambient space (`seatWith_injective`) — the face datum's space is
smaller than the seat space over it by exactly the ambient's worth
of seats, so non-uniqueness is arithmetic before it is search. The
**exact size** is D-2's equality, re-stated at the witness seats.

**THE STANDING GUARDS, NAMED FIRST.** K-SADDLE-WELLPOSED-SMUGGLE IS
ARMED and does not fire: the witness pair shares D-2's **original,
unaugmented** face datum — no ambient tag, seat index, or size label
was added to the face anywhere in this line; the shift changes the
ambient only, and the theorems are stated about the original face
under its original name. K-DUALITY-BY-WORD and K-CLOSING-DEPENDENCY
STAY ARMED: this brick verdicts the crux only — it does **not**
state the closing, which is D-4's brick and waits on the junction
line's J-5 verdict (scope §6). K-TST-STRING and K-TST-MATTER STAY
ARMED.

**Origin:** Zero's fragment, 2026-12-23 00:27 EST, verbatim: *"now
close the whole of the duality of the construction of the Ill-posed
nested saddle seat face"*; the gloss, 00:31 EST: *"it's like saying
the hole in a donut is exactly it's size"* — the crux's
clarification, carried as his. Firing: Zero, 2026-12-24 01:12 EST,
verbatim: *"scope fire and build any and all."*

**Governing scope:** `~/workspace/proactivity/duality-closing-
saddle-scope-2026-12-23.md` §4 (the crux; §4.4 branch A), §5 (brick
D-3, branch A), §7 (pre-registered kills), §8 chairs D-C2(a) (a
verdict either way closes the crux) and D-C6(a) (the crux's content
is the uniqueness leg plus the exact size — **no stability leg is
claimed**: on finite discrete data the continuity leg is vacuous as
stated, §4.3, and its surrogate is not spent here), §9 (honest
unknowns), §11 (fences).

## Kills at this brick

* K-SADDLE-COSTUME DOES NOT FIRE: the nested-saddle predicate is
  D-2's, which fails on D-2's plain exhibit; the face verdicted
  here is a proved member of a species with proved non-members.
* K-SADDLE-WELLPOSED-SMUGGLE DOES NOT FIRE: see the guard above —
  the pin's failure is stated about the unaugmented face datum.
* K-SADDLE-TRIVIAL DOES NOT FIRE: the nesting is depth 2, exhibited
  at D-2's `nestedSeat` (a saddle on the face and a saddle on the
  face's own face); the grids are 4×4 and 2×2, never degenerate.
* K-SADDLE-SIZE-SLACK DOES NOT FIRE: the size statements at the
  witness seats are D-2's equality, re-stated — not bounds.
* K-DUALITY-BY-WORD / K-CLOSING-DEPENDENCY DO NOT FIRE: no closing
  is stated here; D-4 is not this brick and is not pre-stated by it.
* K-TST-STRING / K-TST-MATTER STAY ARMED. Finite grade only.
-/

namespace ThetLogos.NestedSaddleFacePin

open ThetLogos.SaddleFaceSeatPin

/-- The ambient shift: the seat derived from `S`'s own data by
flipping the ambient's left half at its first link (index `0`, which
exists by the seat's `2 ≤ m`) — and changing nothing else. An exact
symmetry of the face, an exact non-symmetry of the seat, at every
seat: the derived witness engine of the pin's failure, in the shape
of the Maxwellian cousin's shift, in this seat's grammar. The face
field is carried across **unchanged** — this is a shift of the
ambient alone, and no datum is added to the face
(K-SADDLE-WELLPOSED-SMUGGLE's fence). -/
def shiftAmbient (S : SaddleFaceSeat m) : SaddleFaceSeat m where
  left := Function.update S.left
    ⟨0, lt_of_lt_of_le (by norm_num) S.two_le⟩
    (S.left ⟨0, lt_of_lt_of_le (by norm_num) S.two_le⟩ + 1)
  right := S.right
  face := S.face
  two_le := S.two_le

/-- The shift changes nothing about the face: the shifted seat's
face datum is the original face datum, by construction. -/
theorem shiftAmbient_face (S : SaddleFaceSeat m) :
    (shiftAmbient S).face = S.face :=
  rfl

/-- The shift changes nothing about the right half. -/
theorem shiftAmbient_right (S : SaddleFaceSeat m) :
    (shiftAmbient S).right = S.right :=
  rfl

/-- The shift's action at the flipped link: the value there rises
by one in `Fin 2`. -/
theorem shiftAmbient_left_self (S : SaddleFaceSeat m) :
    (shiftAmbient S).left ⟨0, lt_of_lt_of_le (by norm_num) S.two_le⟩
      = S.left ⟨0, lt_of_lt_of_le (by norm_num) S.two_le⟩ + 1 := by
  simp [shiftAmbient, Function.update_self]

/-- The shift's action away from the flipped link: every other
link of the left half is unchanged. -/
theorem shiftAmbient_left_noteq (S : SaddleFaceSeat m) {i : Fin m}
    (hi : i ≠ ⟨0, lt_of_lt_of_le (by norm_num) S.two_le⟩) :
    (shiftAmbient S).left i = S.left i := by
  simp [shiftAmbient, Function.update_of_ne hi]

/-- In `Fin 2`, rising by one is never staying: the arithmetic heart
of the witness's distinctness. -/
theorem fin2_add_one_ne (a : Fin 2) : a + 1 ≠ a := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_add, Fin.val_one] at hv
  have ha := a.isLt
  omega

/-- **The shift is never the identity**: at every seat, the shifted
seat is a different seat — its left half differs at the flipped
link, where the value rose by one and `Fin 2` arithmetic forbids
the rise to be a staying. -/
theorem shiftAmbient_ne (S : SaddleFaceSeat m) :
    shiftAmbient S ≠ S := by
  intro h
  have hleft := congrArg SaddleFaceSeat.left h
  have hval := congrFun hleft
    ⟨0, lt_of_lt_of_le (by norm_num) S.two_le⟩
  rw [shiftAmbient_left_self] at hval
  exact fin2_add_one_ne _ hval

/-- The crux's three facts at *every* seat, assembled: the derived
shift shares the seat's face exactly, is never the seat, and the
seat's face size is exactly its ambient's size function. The pin
fails everywhere, not at an exhibit found by search. -/
theorem crux_at_every_seat (S : SaddleFaceSeat m) :
    (shiftAmbient S).face = S.face
      ∧ shiftAmbient S ≠ S
      ∧ faceSize S = ambientSize S.left S.right :=
  ⟨shiftAmbient_face S, shiftAmbient_ne S, face_size_determined S⟩

/-! ## The counting content: the fiber over one face -/

/-- The seat built over a named face datum `g` from an ambient pair
`(a, b)`: every ambient pair gives a seat over `g`, and the seat
remembers its ambient. The pin map — seat ↦ face — has, over each
face, a fiber at least as large as the whole ambient space; that is
§4.1's counting engine stated as an injection, the arithmetic under
the witness pair. -/
def seatWith (g : Fin m → Fin m → Fin 2) (a b : Fin m → Fin 2)
    (h : 2 ≤ m) : SaddleFaceSeat m where
  left := a
  right := b
  face := g
  two_le := h

/-- A seat built over `g` has face exactly `g`. -/
theorem seatWith_face (g : Fin m → Fin m → Fin 2) (a b : Fin m → Fin 2)
    (h : 2 ≤ m) : (seatWith g a b h).face = g :=
  rfl

/-- A seat built from `(a, b)` has left half exactly `a` — the
ambient is recoverable from the seat over the face. -/
theorem seatWith_left (g : Fin m → Fin m → Fin 2) (a b : Fin m → Fin 2)
    (h : 2 ≤ m) : (seatWith g a b h).left = a :=
  rfl

/-- A seat built from `(a, b)` has right half exactly `b`. -/
theorem seatWith_right (g : Fin m → Fin m → Fin 2) (a b : Fin m → Fin 2)
    (h : 2 ≤ m) : (seatWith g a b h).right = b :=
  rfl

/-- **The counting engine**: the map from ambient pairs to seats
over a fixed face is injective — distinct ambients give distinct
seats over the same face. The fiber of the pin over any face
therefore contains a full copy of the ambient space
(`(Fin m → Fin 2) × (Fin m → Fin 2)` seats over one face datum):
the face datum's space is smaller than the seat space above it by
exactly the ambient's worth, and the pin's non-uniqueness is a
theorem of the count, not a search result. -/
theorem seatWith_injective (g : Fin m → Fin m → Fin 2) (h : 2 ≤ m) :
    Function.Injective
      (fun p : (Fin m → Fin 2) × (Fin m → Fin 2) =>
        seatWith g p.1 p.2 h) := by
  intro p q hpq
  have hl := congrArg SaddleFaceSeat.left hpq
  have hr := congrArg SaddleFaceSeat.right hpq
  simp only [seatWith_left] at hl
  simp only [seatWith_right] at hr
  exact Prod.ext hl hr

/-- **The pin is not injective**, at any half-length the seat
admits: the face datum does not determine its seat. The
ill-posedness of the face pin, in the uniqueness leg, as a property
of the seat itself — not of an exhibit. -/
theorem pin_not_injective (S₀ : SaddleFaceSeat m) :
    ¬ Function.Injective (fun S : SaddleFaceSeat m => S.face) := by
  intro hinj
  exact shiftAmbient_ne S₀ (hinj (shiftAmbient_face S₀))

/-! ## The witness pair at the derived nested-saddle face -/

/-- The witness pair is distinct: the shifted exam seat is not the
exam seat. -/
theorem witness_distinct :
    shiftAmbient nestedSeat ≠ nestedSeat :=
  shiftAmbient_ne nestedSeat

/-- The witness pair shares its face datum exactly: the shifted
exam seat's face is the exam seat's face — D-2's original,
unaugmented face datum, under its original name. -/
theorem witness_same_face :
    (shiftAmbient nestedSeat).face = nestedSeat.face :=
  shiftAmbient_face nestedSeat

/-- The shared face is the nested-saddle face: the witness pair's
common face datum carries the depth-2 nesting (D-2's exhibit,
restated at the shifted seat through the face's invariance). -/
theorem witness_face_nested :
    HasNestedSaddle (n := 2) (shiftAmbient nestedSeat).face := by
  rw [shiftAmbient_face]
  exact nestedSeat_nested

/-- The two witness seats' face sizes agree — necessarily, since
the size is the ambient's function and both seats stand at the same
half-length; the content is the next theorem's: each is *exactly*
its own ambient's size. -/
theorem witness_sizes_agree :
    faceSize (shiftAmbient nestedSeat) = faceSize nestedSeat := by
  rw [faceSize_eq, faceSize_eq]

/-- **THE CRUX — branch A, the obstruction standing, named.** At
D-2's derived nested-saddle face (`nestedSeat`, the 4×4 exhibit):

* the face is a nested-saddle face datum, depth 2, exhibited;
* the witness pair — the exam seat and its derived ambient shift —
  is distinct as seats and identical in face datum: **the pin
  fails at the nested-saddle face**, and by `pin_not_injective` it
  fails at every seat of this host;
* the exact-size equality holds at **both** witness seats: the two
  seats the face cannot tell apart are nevertheless each exactly
  sized by their own ambients.

The conjunction is the crux of scope §4.1 at one exhibit: a face
that cannot pin its seat, whose size the surrounding construction
nevertheless determines exactly. No stability leg is claimed
(D-C6(a)); no closing is stated (D-4's brick, gated on J-5). -/
theorem nested_saddle_face_crux :
    HasNestedSaddle (n := 2) nestedSeat.face
      ∧ shiftAmbient nestedSeat ≠ nestedSeat
      ∧ (shiftAmbient nestedSeat).face = nestedSeat.face
      ∧ faceSize nestedSeat
          = ambientSize nestedSeat.left nestedSeat.right
      ∧ faceSize (shiftAmbient nestedSeat)
          = ambientSize (shiftAmbient nestedSeat).left
              (shiftAmbient nestedSeat).right
      ∧ ¬ Function.Injective (fun S : SaddleFaceSeat 4 => S.face) :=
  ⟨nestedSeat_nested, witness_distinct, witness_same_face,
    face_size_determined nestedSeat,
    face_size_determined (shiftAmbient nestedSeat),
    pin_not_injective nestedSeat⟩

end ThetLogos.NestedSaddleFacePin
