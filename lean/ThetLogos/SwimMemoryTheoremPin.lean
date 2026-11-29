import Mathlib.Tactic
import ThetLogos.SwimMemoryPin

/-!
# ThetLogos.SwimMemoryTheoremPin — the SWIM memory theorem (Brick 1)

Working label only — naming is Zero's hand. Brick 1 of the
Structured Water / Ice Memory Projection line; scope of
record:
`~/workspace/your_files/structured-water-ice-memory-scope-DRAFT-2026-11-24.md`.
Brick 0 (registration) is `ThetLogos.SwimMemoryPin`, banked
at lane grade (commit b73edad) and integrated at T12. Fired
under Zero's "run everything" of 2026-11-27.

TIER: T5 investigation of a finite toy. NO CLAIM — about
real water, real ice, or any physical system, under EVERY
outcome of this line, including total success. No dial
moves; no corpus object outside this line is fed by it.
The three-territory distinction of Brick 0's face rides
with this line: the words "structured water" and "ice
memory" name the investigation only, beside that
distinction, never the toy's theorems. The toy's objects
are named for what they are: cell, drive, history, readout.

## The verdict of this brick

**The memory theorem lands; neither kill fires.** The two
histories are exhibited concretely, as named lists:

- `swimHistoryUp = [2, 1/2]` — driven up past the high
  threshold (`2 ≥ hi = 1`), then left in the band at `1/2`:
  the cell ends HIGH.
- `swimHistoryDown = [0, 1/2]` — driven down to the low
  threshold (`0 ≤ lo = 0`), then left in the band at the
  same `1/2`: the cell ends LOW.

Both histories end at the same present input (`1/2`, the
last-applied value of each), and the registered readout
separates their end states (`1` against `0`). So:

- **K-SWIM-STATELESS does not fire** — the registered
  cell's state is NOT a function of its present input
  alone; at present input `1/2` it carries two states,
  one per history. There is memory at the seat, in the
  minimal definition of Brick 0, and no wider sense.
- **K-SWIM-EMPTY does not fire** — the readout separates
  the pair; the projection reads this memory.

This is the near-definitional content the scope priced in
advance ("separating two histories is what bistability
IS"); the line earns its keep in Brick 2, where the
projection's kernel — what it provably cannot see — is
characterised. Nothing here is evidence about any physical
system.
-/

namespace ThetLogos

/-- **History A: driven up, then left in the band.** The
drive `2` crosses the registered cell's high threshold
(`hi = 1`), flipping the cell high; the drive `1/2` sits
strictly between the thresholds, so the cell stays where
the first drive put it. Ends at present input `1/2`, in
the HIGH state. -/
def swimHistoryUp : List ℚ :=
  [2, 1 / 2]

/-- **History B: driven down, then left in the band.** The
drive `0` reaches the registered cell's low threshold
(`lo = 0`), flipping (holding) the cell low; the drive
`1/2` sits strictly between the thresholds, so the cell
stays low. Ends at the SAME present input `1/2` as
History A, in the LOW state. -/
def swimHistoryDown : List ℚ :=
  [0, 1 / 2]

/-- **History A ends HIGH.** By the Brick 0 recursion:
`2` flips the cell up, `1/2` leaves it there. -/
theorem swimHistoryUp_run : swimCellRun swimHistoryUp = true := by
  norm_num [swimHistoryUp, swimCellRun, swimRun, swimStep,
    List.foldl_cons, List.foldl_nil]

/-- **History B ends LOW.** By the Brick 0 recursion:
`0` holds the cell down, `1/2` leaves it there. -/
theorem swimHistoryDown_run : swimCellRun swimHistoryDown = false := by
  norm_num [swimHistoryDown, swimCellRun, swimRun, swimStep,
    List.foldl_cons, List.foldl_nil]

/-- **The two histories end at the same present input.**
Both last-applied values are `1/2` — the pair is a fair
test of memory: the present input alone cannot tell them
apart. -/
theorem swimHistory_same_input :
    swimHistoryUp.getLast? = swimHistoryDown.getLast? :=
  rfl

/-- **The readout separates the two end states.** The
projection reads History A's end state as `1` and
History B's as `0` — the memory at the seat is read by
the registered projection, not merely present in the
cell. (K-SWIM-EMPTY's test, passed.) -/
theorem swimProjection_separates :
    swimProjection swimHistoryUp ≠ swimProjection swimHistoryDown := by
  have h1 : swimProjection swimHistoryUp = 1 := by
    unfold swimProjection swimReadout
    rw [swimHistoryUp_run]
    simp
  have h2 : swimProjection swimHistoryDown = 0 := by
    unfold swimProjection swimReadout
    rw [swimHistoryDown_run]
    simp
  rw [h1, h2]
  norm_num

/-- **THE MEMORY THEOREM (Q-memory, discharged).**
`swimMemoryClaim` — the pin Brick 0 froze — is TRUE of
the registered cell: two input histories exist that end
at the same present input, leave the cell in different
states, and are separated by the registered projection.
Memory exists at the seat and is read by the projection,
in Brick 0's minimal definitions — nothing wider is
asserted. K-SWIM-STATELESS and K-SWIM-EMPTY are both
stood down by this theorem, at the same rank a kill
would have banked. -/
theorem swim_memory_theorem : swimMemoryClaim :=
  ⟨swimHistoryUp, swimHistoryDown, swimHistory_same_input,
    by rw [swimHistoryUp_run, swimHistoryDown_run]; decide,
    swimProjection_separates⟩

end ThetLogos
