import Mathlib.Tactic

/-!
# ThetLogos.StepperKnotPin — the stepper as a knot-tying program,
# at word level

**Commission: the StepperKnot brick, fired by Zero 2026-12-31
("scope it rope it build it run it"), scoped by the desk note
`stepper-knot-weave-math-physics-2026-12-31.md` §6 and the
scope file `stepper-knot-scope-2026-12-31.md`. NO CLAIM.
Dial-ineligible (pre-registered).**

## What this brick is

The desk note's bridge, stated at the only layer this tree
currently seats for it: **a braid word is a step sequence**.
A crossing is one step; a word is the stepper's run, read in
order; the tracked quantity is the word's **writhe** (exponent
sum), and the theorems prove that this tracking is exact:

- **writhe is a homomorphism** (`writhe_append`): the writhe
  of a concatenated run is the sum of the writhes — the
  tracker never drifts across a splice.
- **the per-step law** (`writhe_step`, `writhe_cons`):
  appending one crossing changes the tracked writhe by
  exactly that crossing's sign value (+1 or −1) and nothing
  else. The stepper knows its writhe after every step, from
  the step alone.
- **the mirror law** (`writhe_flipAll`): flipping every
  sign in the word negates the writhe, proved by induction
  on the word.
- **three named two-strand presets carry certificates**:
  `presetUnknot` (the empty word), `presetHopf`
  (σ₁²), `presetTrefoil` (σ₁³) have writhes 0, 2, 3 and
  lengths 0, 2, 3 in-tree (`preset*_writhe`,
  `preset_lengths`), and the certificates are pairwise
  distinct (`presets_certificates_pairwise`), so the preset
  words themselves are pairwise distinct
  (`presets_pairwise_ne`).

## Fences, carried on the face

- **The certificates are WORD-level.** Everything proved
  here is about finite lists of signed crossings and integer
  invariants computed from them: writhe and length, their
  behaviour under concatenation, single steps, replication,
  and sign-flipping. Nothing else is proved.
- **The knot names are literature identifications, cited,
  not proved, not claimed.** That the closure of the empty
  2-braid is the unknot, of σ₁² the Hopf link, and of σ₁³
  the trefoil — the (2, k) torus family — is standard knot
  theory (braid closures per Alexander's theorem; when two
  braids close to the same knot per Markov's theorem). It is
  cited here as literature (T4). It is **not** formalised,
  **not** proved in-tree, and **not** claimed by this brick.
  The preset names are labels pointing at that literature
  identification; the in-tree content is the words and
  their certificates alone.
- **Writhe here is a word invariant, not a knot
  invariant.** The writhe of a braid word depends on the
  word, not only on the knot type of its closure (it moves
  under Markov stabilisation). This brick proves the
  per-step law for the word-level quantity a stepper
  actually tracks; it does not claim writhe classifies
  knots, and the certificates distinguish these three
  words — they are not a classification of anything.
- **The application reading is FRONTIER.** "Presets for
  exact knot-tying" — a machine executing a certified word
  and thereby tying the corresponding knot — is an
  application reading of the word-level certificates. No
  machine, no tying, and no physical system is modelled or
  claimed here, and the desk note's physics correspondence
  (plasma braiding, the spacetime weave, the CMB) is
  untouched by this brick and remains FRONTIER.
- **K-STEPPERKNOT — armed, does not fire.** The kill fires
  if writhe fails to be a per-step invariant under this
  encoding, or if two named presets collide on every
  certified invariant the brick carries. Neither happens:
  `writhe_step` and `writhe_append` are proved, and the
  three presets are pairwise separated by writhe (0, 2, 3)
  and by length (0, 2, 3).
-/

namespace ThetLogos

namespace StepperKnot

/-- A single crossing step: the strand index `i : Fin n`
(read: the generator σ_{i+1}) together with its sign,
`true` for a positive crossing, `false` for a negative
one. -/
abbrev Crossing (n : ℕ) : Type :=
  Fin n × Bool

/-- A braid word: a finite step sequence of crossings.
The stepper's run *is* the word, read in order. -/
abbrev BraidWord (n : ℕ) : Type :=
  List (Crossing n)

/-- The sign value of a crossing sign: `true ↦ +1`,
`false ↦ -1`. -/
def signVal : Bool → ℤ
  | true => 1
  | false => -1

/-- The writhe (exponent sum) of a braid word: the sum of
the sign values of its crossings. A word-level quantity,
tracked exactly by the stepper as the word runs. -/
def writhe {n : ℕ} (w : BraidWord n) : ℤ :=
  (w.map fun c => signVal c.2).sum

/-- The word with every crossing sign flipped — the mirror
word at the level of signs. -/
def flipAll {n : ℕ} : BraidWord n → BraidWord n
  | [] => []
  | c :: w => (c.1, !c.2) :: flipAll w

/-- The length of a braid word: its number of steps. -/
def blength {n : ℕ} (w : BraidWord n) : ℕ :=
  w.length

theorem writhe_nil {n : ℕ} : writhe ([] : BraidWord n) = 0 := by
  simp [writhe]

theorem writhe_append {n : ℕ} (w₁ w₂ : BraidWord n) :
    writhe (w₁ ++ w₂) = writhe w₁ + writhe w₂ := by
  simp [writhe, List.map_append, List.sum_append]

theorem writhe_cons {n : ℕ} (c : Crossing n) (w : BraidWord n) :
    writhe (c :: w) = signVal c.2 + writhe w := by
  simp [writhe]

theorem writhe_step {n : ℕ} (w : BraidWord n) (c : Crossing n) :
    writhe (w ++ [c]) = writhe w + signVal c.2 := by
  rw [writhe_append]
  simp [writhe]

theorem signVal_flip (b : Bool) : signVal (!b) = -signVal b := by
  cases b <;> rfl

theorem writhe_flipAll {n : ℕ} (w : BraidWord n) :
    writhe (flipAll w) = -writhe w := by
  induction w with
  | nil => simp [flipAll, writhe]
  | cons c w ih =>
      simp only [flipAll, writhe_cons, signVal_flip, ih]
      ring

/-- The single positive generator on two strands. -/
def genPos : Crossing 1 :=
  (⟨0, by decide⟩, true)

/-- The empty two-strand preset: no steps. (Literature
identification, cited in the header: its closure is the
unknot.) -/
def presetUnknot : BraidWord 1 :=
  []

/-- The two-step two-strand preset: σ₁². (Literature
identification, cited in the header: its closure is the
Hopf link.) -/
def presetHopf : BraidWord 1 :=
  List.replicate 2 genPos

/-- The three-step two-strand preset: σ₁³. (Literature
identification, cited in the header: its closure is the
trefoil.) -/
def presetTrefoil : BraidWord 1 :=
  List.replicate 3 genPos

theorem writhe_replicate_pos (k : ℕ) :
    writhe (List.replicate k genPos) = (k : ℤ) := by
  have hg : signVal genPos.2 = 1 := rfl
  rw [writhe, List.map_replicate, hg, List.sum_replicate, nsmul_eq_mul,
    mul_one]

theorem presetUnknot_writhe : writhe presetUnknot = 0 :=
  writhe_nil

theorem presetHopf_writhe : writhe presetHopf = 2 := by
  simp only [presetHopf, writhe_replicate_pos]
  norm_num

theorem presetTrefoil_writhe : writhe presetTrefoil = 3 := by
  simp only [presetTrefoil, writhe_replicate_pos]
  norm_num

theorem presets_certificates_pairwise :
    writhe presetUnknot ≠ writhe presetHopf ∧
      writhe presetUnknot ≠ writhe presetTrefoil ∧
        writhe presetHopf ≠ writhe presetTrefoil := by
  rw [presetUnknot_writhe, presetHopf_writhe, presetTrefoil_writhe]
  norm_num

theorem presets_pairwise_ne :
    presetUnknot ≠ presetHopf ∧
      presetUnknot ≠ presetTrefoil ∧
        presetHopf ≠ presetTrefoil := by
  obtain ⟨h1, h2, h3⟩ := presets_certificates_pairwise
  exact ⟨fun h => h1 (by rw [h]), fun h => h2 (by rw [h]),
    fun h => h3 (by rw [h])⟩

theorem blength_replicate (k : ℕ) (c : Crossing 1) :
    blength (List.replicate k c) = k := by
  simp [blength, List.length_replicate]

theorem preset_lengths :
    blength presetUnknot = 0 ∧ blength presetHopf = 2 ∧
      blength presetTrefoil = 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [blength, presetUnknot, presetHopf, presetTrefoil]

end StepperKnot

end ThetLogos
