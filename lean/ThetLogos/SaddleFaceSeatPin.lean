import Mathlib.Tactic
import ThetLogos.FiniteReflectionPositivityPin

/-!
# SaddleFaceSeatPin — D-2 of the duality-closing line: the saddle-face seat

**Lane grade only — built in an isolated worktree, not integrated, not in
the census. NO CLAIM. Dials 1/4, moved 0.**

**THE STANDING GUARDS, NAMED FIRST.** K-SADDLE-COSTUME IS ARMED: the
saddle predicate below is a predicate on finite grid data — maximal
along its first section, minimal along its second — and it is **not
curvature, not negative curvature, not a torus geometry**. The finite
saddle is the grid shadow of the pass shape, labeled a shadow (B-22);
any sentence in this line calling it curvature is that kill's firing
condition. K-SADDLE-SIZE-SLACK IS ARMED: the exact-size determination
below is an **equality** — the face's size computed from the ambient,
proved equal — not a bound in either direction. K-SADDLE-TRIVIAL IS
ARMED: the seat carries `2 ≤ m` as a field, so no grid at this seat is
a single row, a single column, or a 1×1 datum, and "nested" is spent
only where a second level is exhibited (the depth-2 exhibit below).
K-TST-STRING and K-TST-MATTER STAY ARMED: no size in this module is a
mass, and no seat here is a TST string.

**Origin:** Zero's fragment, 2026-12-23 00:27 EST, verbatim: *"now
close the whole of the duality of the construction of the Ill-posed
nested saddle seat face"*; his gloss on the crux, 2026-12-23 00:31
EST, verbatim: *"it's like saying the hole in a donut is exactly it's
size"* — carried as the crux's clarification, in his words, wherever
it is carried. The gloss's carried half is the exact-size
determination (the hole's size forced by its ring); the half the
finite reading cannot carry — that the hole is *nothing but* its
size — is named in the governing scope's §4.4 and not spent here: a
face datum always has more content than its size readout, and this
module's theorems are about the size's *determination*, never the
face's identity. Firing: Zero, 2026-12-24 01:12 EST, verbatim:
*"scope fire and build any and all."*

**Governing scope:** `~/workspace/proactivity/duality-closing-
saddle-scope-2026-12-23.md` §4 (the crux: §4.1 the face as complement
datum, §4.2 the saddle and the nesting, §4.3 Hadamard's legs at
finite grade, §4.4 the verdict's two branches), §5 (brick D-2), §7
(pre-registered kills), §8 chairs D-C5(a) (the crux's host: the
seam-face seat on landed F1/F2 material — the chain's boundary
section as face, the halves as ambient) and D-C6(a) (the crux's
required content is the uniqueness leg and the exact size; no
stability leg is claimed), §11 (fences).

## The seat

A seat is the F1/F2 chain carrier split at its seam, in the shape of
ledger 475: the **ambient datum** is the chain's two halves
(`left`, `right` — functions on `Fin m` with values in `Fin 2`, the
carrier's own halves, welded back onto the chain by `Fin.append`
below and read back by 475's `seamLeft` / `seamRight`), and the
**face datum** is the boundary section's own datum: a grid
`face : Fin m → Fin m → Fin 2`, a function of the two boundary
coordinates the section presents. The seat's data splits as ambient
datum + face datum (§4.1): the face is the complement datum — the
section the halves present at their seam, not interior to either.

**The exact size.** The face's size is its grid's extent,
`faceSize S = card (Fin m × Fin m)`, and the determination theorem
below proves it **equal** to the named function of the ambient datum
alone, `ambientSize left right = card (Fin m) * card (Fin m)`: the
ambient determines the size through its own measure — the halves'
length — exactly, with no slack in either direction. Given the ring,
the hole's size is forced; what the ambient does *not* determine is
the face's content, and what the face cannot do is pin its seat —
that second half is D-3's brick, built on this seat.

**The saddle, and the nesting.** `IsSaddle g i j` is the finite pass
predicate: `g i j` maximal along its first section (over the first
coordinate, at the second fixed) and minimal along its second. The
predicate does work in both directions at the seat's smallest
nondegenerate grid (2×2): `saddleSeat`'s face has a saddle point and
`plainSeat`'s face provably has none — a predicate that held of every
datum would be K-SADDLE-COSTUME's firing condition, and it does not
hold of `plainSeat`. **Nesting:** the face has its own split — its
far block (`innerFace`, the block read through `Fin.natAdd`) is the
face's own face — and `nestedSeat` (4×4) exhibits depth 2: a saddle
on the face datum whose inner face again carries a saddle.

**Neighbour, not import:** `IllPosedNablaEntropyPin` treats
ill-posedness at a different seat (a step relation's inverse
problem); this seat's ill-posedness is a face datum's failure to pin
its seat (D-3). Neither pin's theorems are imported into the other's
seat. **Not the cousin:** the Maxwellian line's M-2 saddle (ledger
494) is a section-monotonicity package on a phasor seat — a different
formal species sharing this grammar. This brick builds the
duality-closing scope's own D-2 object, not M-2's object in a new
host.

## Kills at this brick

* K-SADDLE-COSTUME DOES NOT FIRE: the saddle predicate fails on
  `plainSeat`'s face (proved below) — it does not hold of every grid
  datum at the seat — and no statement here calls the finite saddle
  curvature or a torus geometry; it is the grid shadow of the pass
  shape, labeled a shadow.
* K-SADDLE-SIZE-SLACK DOES NOT FIRE: `face_size_determined` is an
  equality between the face's size and the named ambient function.
* K-SADDLE-TRIVIAL DOES NOT FIRE: `2 ≤ m` is a seat field (no
  degenerate grid exists at this seat), and "nested" is spent only
  at `nestedSeat`, where the second level is exhibited and proved.
* K-SADDLE-WELLPOSED-SMUGGLE DOES NOT FIRE at this brick: the face
  datum carries no ambient tag, seat index, or size label — the
  defs below are the whole face. (D-3 states the pin's failure about
  this unaugmented face.)
* K-TST-STRING / K-TST-MATTER STAY ARMED. Finite grade only: no
  PDE, no continuum ill-posedness, no backward-heat anything is
  stated or claimed (the nabla pin's K-IPNE-CONT discipline,
  inherited in local form). Landed law is cited, never modified:
  F1/F2's carrier and 475's seam and halves stand as integrated.
-/

namespace ThetLogos.SaddleFaceSeatPin

open ThetLogos.FiniteReflectionPositivityPin

/-- The saddle-face seat at half-length `m`: the ambient datum (the
chain's two halves, on the F1/F2 carrier as read at ledger 475) and
the face datum (the boundary section's grid), with nondegeneracy
carried as a field — the grid is at least 2×2, so no exhibit at this
seat is a single row, a single column, or a 1×1 datum
(K-SADDLE-TRIVIAL's standing fence). -/
structure SaddleFaceSeat (m : ℕ) where
  /-- The left half of the chain — half of the ambient datum. -/
  left : Fin m → Fin 2
  /-- The right half of the chain — half of the ambient datum. -/
  right : Fin m → Fin 2
  /-- The face datum: the boundary section's grid, a function of the
  two boundary coordinates the section presents. It carries no
  ambient tag, no seat index, and no size label
  (K-SADDLE-WELLPOSED-SMUGGLE's fence, on the face). -/
  face : Fin m → Fin m → Fin 2
  /-- Nondegeneracy: the boundary grid is at least 2×2. -/
  two_le : 2 ≤ m

/-- The seat's chain, welded from its halves onto the F1/F2 carrier:
the ambient datum assembled as one configuration of
`Fin (m + m) → Fin 2`, in ledger 475's own assembly (`Fin.append`). -/
def weld (S : SaddleFaceSeat m) : Fin (m + m) → Fin 2 :=
  Fin.append S.left S.right

/-- The welded chain's left half, read by 475's seam, is the seat's
left half: the ambient datum is the chain's own halves, not a model
of them. -/
theorem weld_left (S : SaddleFaceSeat m) :
    seamLeft (weld S) = S.left :=
  seamLeft_append S.left S.right

/-- The welded chain's right half is the seat's right half. -/
theorem weld_right (S : SaddleFaceSeat m) :
    seamRight (weld S) = S.right :=
  seamRight_append S.left S.right

/-- The face's size: the extent of its boundary grid — the number of
cells of the grid the face datum is carried on. A readout of the
face datum (of its shape, §4.4's named distinction: the size's
determination is what the crux carries, not the face's identity). -/
def faceSize (S : SaddleFaceSeat m) : ℕ :=
  Fintype.card (Fin m × Fin m)

/-- The named size function of the ambient datum alone: the ambient
determines the face's size through its own measure — the halves'
length, `card (Fin m)` in each boundary coordinate. Its value
depends on the halves only through that measure, which is the
determination's content, stated on the face. -/
def ambientSize (a : Fin m → Fin 2) (b : Fin m → Fin 2) : ℕ :=
  Fintype.card (Fin m) * Fintype.card (Fin m)

/-- The face's size, computed: `m * m`. -/
theorem faceSize_eq (S : SaddleFaceSeat m) : faceSize S = m * m := by
  simp [faceSize, Fintype.card_prod, Fintype.card_fin]

/-- The ambient size function, computed: `m * m`. -/
theorem ambientSize_eq (a : Fin m → Fin 2) (b : Fin m → Fin 2) :
    ambientSize a b = m * m := by
  simp [ambientSize, Fintype.card_fin]

/-- **The exact-size determination** (the gloss's carried half,
§4.1): the face's size is a function of the ambient datum alone,
proved as an **equality** — the size is computed from the ambient by
the named function `ambientSize`, with no slack in either direction
(K-SADDLE-SIZE-SLACK's standing test). -/
theorem face_size_determined (S : SaddleFaceSeat m) :
    faceSize S = ambientSize S.left S.right := by
  rw [faceSize_eq, ambientSize_eq]

/-- The determination in the scope's stated form: two seats with
equal ambient data have equal face sizes. -/
theorem faceSize_eq_of_ambient_eq {S₁ S₂ : SaddleFaceSeat m}
    (hl : S₁.left = S₂.left) (hr : S₁.right = S₂.right) :
    faceSize S₁ = faceSize S₂ := by
  rw [face_size_determined, face_size_determined, hl, hr]

/-- The finite saddle predicate (§4.2): the grid datum `g` has a
saddle point at `(i, j)` when `g i j` is **maximal along its first
section** (over the first coordinate, the second held at `j`) and
**minimal along its second** (over the second coordinate, the first
held at `i`) — the pass: the highest point of the low road, the
lowest point of the high road. A predicate on finite data —
checkable, exhibitable, refutable. It is not curvature. -/
def IsSaddle (g : Fin n → Fin n → Fin 2) (i j : Fin n) : Prop :=
  (∀ i', g i' j ≤ g i j) ∧ (∀ j', g i j ≤ g i j')

/-- The grid datum carries a saddle point somewhere. -/
def HasSaddle (g : Fin n → Fin n → Fin 2) : Prop :=
  ∃ i j, IsSaddle g i j

/-- The face's own face: the far block of a face grid — the block
read through `Fin.natAdd` in both coordinates. The face of the seat
has its own ambient/face split (§4.2): the near blocks are its
ambient, this far block is the boundary it presents inward, the
filling of the hole presenting its own boundary. -/
def innerFace (g : Fin (n + n) → Fin (n + n) → Fin 2) :
    Fin n → Fin n → Fin 2 :=
  fun i j => g (Fin.natAdd n i) (Fin.natAdd n j)

/-- **Nested saddle, depth 2**: the face datum carries a saddle, and
its inner face — the face's own face — again carries a saddle.
Depth is data of the exhibit: the word "nested" is spent only where
the second level is exhibited (K-SADDLE-TRIVIAL's fence). -/
def HasNestedSaddle (g : Fin (n + n) → Fin (n + n) → Fin 2) : Prop :=
  HasSaddle g ∧ HasSaddle (innerFace g)

/-! ## Exhibits at the smallest nondegenerate grid (2×2) -/

/-- The saddle exhibit seat, at the smallest nondegenerate grid:
half-length 2, ambient the zero halves, face the row-constant grid
whose top row is active — a saddle point at `(0, 0)`. -/
def saddleSeat : SaddleFaceSeat 2 where
  left := fun _ => 0
  right := fun _ => 0
  face := fun i _ => if i = 0 then 1 else 0
  two_le := by norm_num

/-- The plain exhibit seat: same ambient, face the identity grid —
provably **no** saddle point. The pair of exhibits is the
predicate's two directions of work: a predicate that held of both
would hold of everything at the seat, and K-SADDLE-COSTUME would
fire; it holds of one. -/
def plainSeat : SaddleFaceSeat 2 where
  left := fun _ => 0
  right := fun _ => 0
  face := fun i j => if i = j then 1 else 0
  two_le := by norm_num

/-- The saddle exhibit's saddle point, at `(0, 0)`: maximal along
the first section (the top row is the active row) and minimal along
the second (the top row is constant). -/
theorem saddleSeat_saddle : IsSaddle saddleSeat.face 0 0 := by
  refine ⟨?_, ?_⟩
  · intro i'
    fin_cases i' <;> decide
  · intro j'
    fin_cases j' <;> decide

/-- The saddle exhibit's face carries a saddle. -/
theorem saddleSeat_hasSaddle : HasSaddle saddleSeat.face :=
  ⟨0, 0, saddleSeat_saddle⟩

/-- The plain exhibit's face carries **no** saddle: every candidate
point fails one leg or the other — the identity grid's diagonal
peaks are each undercut along one section and overcut along the
other. The predicate does work in this direction too. -/
theorem plainSeat_no_saddle : ¬ HasSaddle plainSeat.face := by
  unfold HasSaddle IsSaddle
  decide

/-- The saddle exhibit's face size, computed: 4 cells, exactly the
ambient function's value at its halves. -/
theorem faceSize_saddleSeat : faceSize saddleSeat = 4 := by
  rw [faceSize_eq]

/-! ## The depth-2 nesting exhibit (4×4) -/

/-- The nested exhibit seat: half-length 4, ambient the zero halves,
face the grid whose first section-row is fully active and whose far
corner block again carries the saddle shape. Its face is a
nested-saddle face datum, at depth exactly 2, exhibited — not
asserted. -/
def nestedSeat : SaddleFaceSeat 4 where
  left := fun _ => 0
  right := fun _ => 0
  face := fun i j => if i = 1 then 1 else if i = 3 ∧ 2 ≤ j.val then 1 else 0
  two_le := by norm_num

/-- The nested exhibit's face carries a saddle, at `(1, 0)`: the
fully active row is maximal down its column and constant along
itself. -/
theorem nestedSeat_saddle : HasSaddle nestedSeat.face := by
  refine ⟨1, 0, ?_, ?_⟩
  · intro i'
    fin_cases i' <;> decide
  · intro j'
    fin_cases j' <;> decide

/-- The nested exhibit's inner face, computed: the far block is the
grid whose second row is active — the saddle shape again, one level
in. -/
theorem innerFace_nestedSeat :
    innerFace (n := 2) nestedSeat.face
      = fun i _ => if i = 1 then (1 : Fin 2) else 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The inner face carries its own saddle, at `(1, 0)` — the second
level of the nesting, exhibited and proved, not asserted from the
first. -/
theorem nestedSeat_inner_saddle :
    HasSaddle (innerFace (n := 2) nestedSeat.face) := by
  rw [innerFace_nestedSeat]
  exact ⟨1, 0, fun i' => by fin_cases i' <;> decide,
    fun j' => by fin_cases j' <;> decide⟩

/-- **The depth-2 nesting exhibit**: `nestedSeat`'s face is a
nested-saddle face datum — a saddle on the face, and a saddle on the
face's own face. Depth 2 is the registered minimum for the word
"nested" (scope §4.2), and it is met by exhibit, not by assertion. -/
theorem nestedSeat_nested : HasNestedSaddle (n := 2) nestedSeat.face :=
  ⟨nestedSeat_saddle, nestedSeat_inner_saddle⟩

/-- The nested exhibit's face size, computed: 16 cells, exactly the
ambient function's value at its halves. -/
theorem faceSize_nestedSeat : faceSize nestedSeat = 16 := by
  rw [faceSize_eq]

end ThetLogos.SaddleFaceSeatPin
