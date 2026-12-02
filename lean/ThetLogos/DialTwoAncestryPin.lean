import Mathlib.Tactic
import ThetLogos.BridgeLaplacian
import ThetLogos.ThermalChargePoisson
import ThetLogos.GHuntPin
import ThetLogos.DialTwoRatioSeatPin

/-!
# ThetLogos.DialTwoAncestryPin — Dial 2 mover hunt, Bricks A-2a + A-2b + A-2c (lane grade)

Commissioned by Zero, 2026-12-01 22:45 EST: "Fire Brick A-2a" —
the first brick of the ancestry audit priced at
`~/workspace/your_files/dial2-brick-a2-pricing-2026-12-01.md` (§5,
Brick A-2a). Brick A-2b commissioned by Zero, 2026-12-01 22:52
EST: "fire brick A-2b" — the second brick of the same pricing
(§5, Brick A-2b). Brick A-2c commissioned by Zero, 2026-12-01
22:57 EST: "Fire Brick A-2c — assign the grade" — the third
brick of the same pricing (§5, Brick A-2c): the graded card.
Lane-grade bank only; the census of record is not
moved by this brick. **NO CLAIM · Dial 2 = 0 · dials 0/4.**
Working module name only — final naming is Zero's hand.

## What this brick is

Brick A-1 (`ThetLogos.DialTwoRatioSeatPin`, lane commit `98db7b0d`)
proved the ratio seat's forcing: solvable iff `κ₁ * |V| + κ₂ = 0`,
forced ratio `κ₁/κ₂ = −1/|V|`. K-MOVER2-A's second tooth asks
whether the source pair `(𝟙, δₛ)` is canonical — justified from the
seat's own structure — or placed by definition. This brick banks
the two components' BACKING THEOREMS (pricing §5, A-2a): the six
characterizations any canonical grade must stand on. **It assigns
no grade** — the graded card is Brick A-2c, banked at the end of
this module; the pair
theorems and the Fin 3 computation are Brick A-2b, banked in the
second half of this module. These bricks are evidence, nothing
more.

## The six theorems (pricing §5, A-2a, in priced order)

1. `ratioSeat_rho1_eq_one` — `ρ₁` is the Pi ring unit.
2. `ratioSeat_ker_laplacianOp` — the kernel of the seat Laplacian
   is exactly the `𝟙` line. An ASSEMBLY of two census theorems,
   cited, never re-proved (K-GHUNT-DUP):
   `eq_const_of_laplacianOp_eq_zero` (`ThermalChargePoisson` —
   everything the operator kills is constant) and
   `laplacianOp_const` (`BridgeLaplacian` — constants are killed).
3. `ratioSeat_rho1_chargeSum` — `chargeSum 𝟙 = |V|`, promoted from
   A-1's proof-local have to a standalone, citable theorem.
4. `ratioSeat_rho2_eq_single` — A-1's hand-rolled delta is
   Mathlib's canonical basis field `Pi.single s 1`.
5. `ratioSeat_rho2_unique` — the minimal-support unit field at a
   site is unique: any field vanishing off `s` with value `1` at
   `s` IS `δₛ`. Not in the census — this brick's own proof work,
   per pricing §2.2.
6. `ratioSeat_rho2_chargeSum` — `chargeSum δₛ = 1`, promoted from
   A-1's proof-local have to a standalone, citable theorem.

## Brick A-2b — the pair theorems and the Fin 3 computation

7. `ratioSeat_solvable_imp_total` — the total theorem (pricing
   §2.3, fact 1): for EVERY second field `ρ`, solvability of
   `laplacianOp ratioSeatW φ = κ₁ • 𝟙 + κ₂ • ρ` forces
   `κ₁ * |V| + κ₂ * chargeSum ρ = 0` — a second field reaches the
   printed number only through its total charge.
8. `ratioSeat_pair_independent` — independence (fact 2): at
   `2 ≤ |V|`, `𝟙` and `δₛ` are linearly independent; the pair
   genuinely carries two couplings.
9. `ratioSeat_rho2_eq_rho1_of_card_eq_one` — the degeneration,
   proved and on the face (fact 3): at `|V| = 1`, `δₛ = 𝟙`
   literally.
10. `ratioSeat_solvable_iff_ratio_general_w` — weight-independence
    of the forcing (fact 4): at every admissible `w` (symmetric,
    nonnegative, off-diagonally positive), solvability of the pair
    seat is iff `κ₁ * |V| + κ₂ = 0`. The unit weights — graded
    `chosenByDefinition` at the shadow seat in the census
    registry, the pair's largest paper liability — never enter
    the forcing condition: a proved irrelevance. The audit's
    most important theorem.
11. `ratioSeat_solvable_imp_ratio_fin3` — the Fin 3 forcing with
    `-1/3` displayed as an explicit rational (pricing §4).
12. `ratioSeat_mover_form_fin3` — the mover form at `Fin 3`,
    stated with `-1/3` displayed (pricing §4).

## Brick A-2c — the graded card

13. `RatioPairComponent` — the audited components: `rho1`,
    `rho2`, `pair` (lane-local, in `GHuntSeat`'s pattern; the
    census registry's inductives are closed and untouched).
14. `RatioAncestryGrade` — the grade vocabulary: `kernelForced`,
    `basisForced`, `pairForced`, `placedByDefinition`, `open`
    (in `GHuntSeatStatus`'s pattern).
15. `ratioAncestryGrade` — the frozen grade, READ OFF the banked
    evidence under pricing §2's criteria stated in advance
    (Criterion N, Criterion R): `rho1 ↦ kernelForced`,
    `rho2 ↦ basisForced` (carrying pricing §2.2's pre-registered
    atom ruling), `pair ↦ pairForced`. A definition: the record,
    stated once.
16. `ratioSeat_ancestry_card` — the card theorem, in
    `ghunt_verdict_card`'s pattern: the three grade equations ∧
    their backing theorems (#2, #5, #7, #8, #10, #12) ∧ the
    §2.3 degeneration exception (#9). All three components grade
    canonical, so under pricing §3's pre-registered table the
    candidacy is ALIVE and K-MOVER2-A's second tooth does not
    fire. The card is lane-grade evidence for a parent
    integration's grading; it registers nothing and moves no
    dial.

## What this brick is not

A-2a and A-2b bank evidence; A-2c banks the grade that evidence
forces. None of the three integrates anything, registers the
seat in the census registry (a parent-integration act —
pricing §6, surprise 4), or moves Dial 2. No constant of nature is stated, valued, or approximated
anywhere in this file. **NO CLAIM · Dial 2 = 0 · dials 0/4.**
-/

namespace ThetLogos

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **A-2a #1 — `ρ₁` is the Pi ring unit.** `ratioSeatRho1 = 1` as
a field: the constant-1 field is the canonical unit of the Pi ring,
carrying no parameter but the ring unit itself (pricing Criterion
N). -/
theorem ratioSeat_rho1_eq_one : ratioSeatRho1 = (1 : V → ℝ) := by
  funext i
  simp [ratioSeatRho1]

/-- **A-2a #2 — the kernel of the seat Laplacian is exactly the
`𝟙` line.** `laplacianOp ratioSeatW F = 0 ↔ ∃ c, F = c • 𝟙`: `𝟙`
is the seat operator's own kernel direction, unit-normalized. The
two directions are census theorems, cited and assembled, never
re-proved (K-GHUNT-DUP): (⇒) `eq_const_of_laplacianOp_eq_zero`
(`ThermalChargePoisson`) — everything killed is constant, and a
constant field is a scalar multiple of `𝟙`; (⇐) `laplacianOp_const`
(`BridgeLaplacian`) — constants are killed. The side conditions on
`ratioSeatW` (symmetric, nonnegative, off-diagonally positive) are
the same discharges A-1's proofs perform. -/
theorem ratioSeat_ker_laplacianOp :
    ∀ F : V → ℝ, laplacianOp ratioSeatW F = 0
      ↔ ∃ c : ℝ, F = c • ratioSeatRho1 := by
  have hw : ∀ i j : V, ratioSeatW i j = ratioSeatW j i := by
    intro i j
    by_cases h : i = j
    · rw [h]
    · have h' : ¬ j = i := fun hj => h hj.symm
      simp [ratioSeatW, h, h']
  have hw0 : ∀ i j : V, 0 ≤ ratioSeatW i j := by
    intro i j
    by_cases h : i = j <;> simp [ratioSeatW, h]
  have hpos : ∀ i j : V, i ≠ j → 0 < ratioSeatW i j := by
    intro i j hij
    simp [ratioSeatW, hij]
  intro F
  constructor
  · intro hF
    have hconst := eq_const_of_laplacianOp_eq_zero ratioSeatW hw hw0
      hpos F hF
    by_cases hV : Nonempty V
    · obtain ⟨s⟩ := hV
      refine ⟨F s, ?_⟩
      funext i
      simp only [Pi.smul_apply, ratioSeatRho1, smul_eq_mul, mul_one]
      exact hconst i s
    · exact ⟨0, funext fun i => absurd ⟨i⟩ hV⟩
  · rintro ⟨c, rfl⟩
    have hcc : (c • ratioSeatRho1 : V → ℝ) = fun _ => c := by
      funext i
      simp [ratioSeatRho1]
    rw [hcc]
    exact laplacianOp_const ratioSeatW c

/-- **A-2a #3 — the first component's total, standalone.**
`chargeSum 𝟙 = |V|`: the constant-1 field totals the seat's
cardinality. A-1 holds this only as a proof-local have inside
`ratioSeat_source_chargeSum`; promoted here so the ancestry card
(A-2c) can cite it (pricing §6, surprise 5). -/
theorem ratioSeat_rho1_chargeSum :
    chargeSum (ratioSeatRho1 : V → ℝ) = (Fintype.card V : ℝ) := by
  rw [chargeSum_apply]
  simp [ratioSeatRho1]

/-- **A-2a #4 — A-1's delta is Mathlib's canonical basis field.**
`ratioSeatRho2 s = Pi.single s 1`: the hand-rolled `if` of A-1 is
the canonical basis vector of the Pi module — the minimal-support
field is a named structural object, not an ad hoc device. -/
theorem ratioSeat_rho2_eq_single (s : V) :
    ratioSeatRho2 s = Pi.single s 1 := by
  funext i
  by_cases h : i = s <;> simp [ratioSeatRho2, Pi.single_apply, h]

/-- **A-2a #5 — the minimal-support unit field is unique at its
site.** Any field vanishing off `s` with value `1` at `s` IS
`δₛ`. This characterization is not in the census (no `Pi.single` /
basis language exists in the Poisson seats — pricing §2.2); it is
this brick's own proof work, and it is what `δₛ`'s canonical grade
must stand on: there is exactly one minimal-support unit field at
`s`, so the component carries no hidden choice. -/
theorem ratioSeat_rho2_unique (s : V) (F : V → ℝ)
    (hoff : ∀ i, i ≠ s → F i = 0) (hs : F s = 1) :
    F = ratioSeatRho2 s := by
  funext i
  by_cases h : i = s
  · subst h
    simp [ratioSeatRho2, hs]
  · simp [ratioSeatRho2, h, hoff i h]

/-- **A-2a #6 — the second component's total, standalone.**
`chargeSum δₛ = 1` at every site: the delta's total is the ring
unit. A-1 holds this only as a proof-local have inside
`ratioSeat_source_chargeSum`; promoted here so the ancestry card
(A-2c) can cite it (pricing §6, surprise 5). -/
theorem ratioSeat_rho2_chargeSum (s : V) :
    chargeSum (ratioSeatRho2 s) = 1 := by
  rw [chargeSum_apply]
  simp [ratioSeatRho2]

/-- **A-2b #7 — the total theorem (pricing §2.3, fact 1).** For
EVERY second field `ρ`, solvability of the seat with source
`κ₁ • 𝟙 + κ₂ • ρ` forces `κ₁ * |V| + κ₂ * chargeSum ρ = 0`: the
second field's identity reaches the printed number **only through
its total charge**. `δₛ`'s total is the unit `1` (A-2a #6), so the
pair's printed number `−1/|V|` is `−(unit total)/(sum of the unit
field)`. This is the pair-level form of Criterion R: it converts
"you chose `δₛ`" into the checkable "name a parameter-free
structural field with total ∉ {0, 1} that is not built from the
pair" — and pricing §2.2's rival sweep is that check. The census
current law (`exists_potential_iff_sum_eq_zero`, the (⇒)
direction) does the work, fed the source's total charge, computed
from A-2a #3 and linearity. Cited, never re-proved (K-GHUNT-DUP).
-/
theorem ratioSeat_solvable_imp_total (κ₁ κ₂ : ℝ) (ρ : V → ℝ)
    (h : ∃ φ, laplacianOp ratioSeatW φ
      = κ₁ • ratioSeatRho1 + κ₂ • ρ) :
    κ₁ * (Fintype.card V : ℝ) + κ₂ * chargeSum ρ = 0 := by
  have hw : ∀ i j : V, ratioSeatW i j = ratioSeatW j i := by
    intro i j
    by_cases h : i = j
    · rw [h]
    · have h' : ¬ j = i := fun hj => h hj.symm
      simp [ratioSeatW, h, h']
  have hw0 : ∀ i j : V, 0 ≤ ratioSeatW i j := by
    intro i j
    by_cases h : i = j <;> simp [ratioSeatW, h]
  have hpos : ∀ i j : V, i ≠ j → 0 < ratioSeatW i j := by
    intro i j hij
    simp [ratioSeatW, hij]
  have hiff := (exists_potential_iff_sum_eq_zero ratioSeatW hw hw0
    hpos (κ₁ • ratioSeatRho1 + κ₂ • ρ)).mp h
  have hsum : chargeSum (κ₁ • ratioSeatRho1 + κ₂ • ρ)
      = κ₁ * (Fintype.card V : ℝ) + κ₂ * chargeSum ρ := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ratioSeat_rho1_chargeSum]
  rw [chargeSum_apply] at hsum
  rw [hsum] at hiff
  exact hiff

/-- **A-2b #8 — the pair is independent (pricing §2.3, fact 2).**
At `2 ≤ |V|`, `𝟙` and `δₛ` are linearly independent: a relation
`a • 𝟙 + b • δₛ = 0` evaluated at a second site `t ≠ s` (which
`2 ≤ |V|` supplies) kills `a`, and evaluation at `s` then kills
`b`. The pair genuinely carries two couplings — it is not one
field in two notations. (At `|V| = 1` independence fails, and
must: there `δₛ = 𝟙` literally — A-2b #9.) -/
theorem ratioSeat_pair_independent (s : V)
    (hcard : 2 ≤ Fintype.card V) (a b : ℝ)
    (h : a • ratioSeatRho1 + b • ratioSeatRho2 s = 0) :
    a = 0 ∧ b = 0 := by
  obtain ⟨t, ht⟩ := Fintype.exists_ne_of_one_lt_card
    (show 1 < Fintype.card V by omega) s
  have ha : a = 0 := by
    have h1 := congrFun h t
    simp [ratioSeatRho1, ratioSeatRho2, ht] at h1
    exact h1
  have hb : b = 0 := by
    have h2 := congrFun h s
    simp [ratioSeatRho1, ratioSeatRho2, ha] at h2
    exact h2
  exact ⟨ha, hb⟩

/-- **A-2b #9 — the singleton degeneration, on the face (pricing
§2.3, fact 3).** At `|V| = 1` the second component IS the first:
`δₛ = 𝟙` literally, because every site is `s`. The mover form is
unaffected (at `|V| = 1` the ratio line `κ₁ + κ₂ = 0` is the same
line A-1 proved), but pair language degenerates, and the ancestry
card (A-2c) must carry this exception explicitly or the pair
grade is overstated — so it is proved here, not footnoted. -/
theorem ratioSeat_rho2_eq_rho1_of_card_eq_one (s : V)
    (hcard : Fintype.card V = 1) :
    ratioSeatRho2 s = ratioSeatRho1 := by
  funext i
  have hi : i = s := by
    by_contra hne
    have h2 : 1 < Fintype.card V :=
      Fintype.one_lt_card_iff.mpr ⟨i, s, hne⟩
    omega
  simp [ratioSeatRho2, ratioSeatRho1, hi]

/-- **A-2b #10 — weight-independence of the forcing (pricing
§2.3, fact 4 — the audit's most important theorem).** At EVERY
admissible weight function `w` (symmetric, nonnegative,
off-diagonally positive), the pair seat's solvability is the same
iff: `κ₁ * |V| + κ₂ = 0`. The census grades the shadow seat's
unit weights `chosenByDefinition` (`GHuntPin`), and A-1's
`ratioSeatW` is the same unit-weight pattern — the pair's largest
ancestry liability on paper. But the liability does not reach the
number: the census solvability iff
(`exists_potential_iff_sum_eq_zero`) holds at general `w`, and
the forcing condition mentions only the source's total charge
(`ratioSeat_source_chargeSum`, A-1 #5 — a computation in which
`w` does not occur). The weight choice is hereby converted from
an ancestry debt into a proved irrelevance. Both directions are
the census iff, cited, never re-proved (K-GHUNT-DUP). -/
theorem ratioSeat_solvable_iff_ratio_general_w (s : V) (κ₁ κ₂ : ℝ)
    (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i)
    (hw0 : ∀ i j, 0 ≤ w i j) (hpos : ∀ i j, i ≠ j → 0 < w i j) :
    (∃ φ, laplacianOp w φ
      = κ₁ • ratioSeatRho1 + κ₂ • ratioSeatRho2 s)
      ↔ κ₁ * (Fintype.card V : ℝ) + κ₂ = 0 := by
  constructor
  · rintro ⟨φ, hφ⟩
    have hiff := (exists_potential_iff_sum_eq_zero w hw hw0 hpos
      (κ₁ • ratioSeatRho1 + κ₂ • ratioSeatRho2 s)).mp ⟨φ, hφ⟩
    have h5 := ratioSeat_source_chargeSum s κ₁ κ₂
    rw [chargeSum_apply] at h5
    rw [h5] at hiff
    exact hiff
  · intro h
    have hsum : chargeSum (κ₁ • ratioSeatRho1 + κ₂ • ratioSeatRho2 s)
        = 0 := by
      rw [ratioSeat_source_chargeSum]
      exact h
    rw [chargeSum_apply] at hsum
    exact (exists_potential_iff_sum_eq_zero w hw hw0 hpos
      (κ₁ • ratioSeatRho1 + κ₂ • ratioSeatRho2 s)).mpr hsum

/-- **A-2b #11 — the Fin 3 forcing, displayed (pricing §4).** At
`V = Fin 3`, a solvable ratio seat with `κ₂ ≠ 0` forces
`κ₁ / κ₂ = -1/3` — the rational displayed in the statement, not
left as `−1/(card)`. Proof is card arithmetic on A-1's forcing
direction (`ratioSeat_solvable_imp_ratio`, cited — K-GHUNT-DUP:
specialized, never re-proved): `Fintype.card (Fin 3) = 3`, and
`κ₁ * 3 + κ₂ = 0` at `κ₂ ≠ 0` is `κ₁ / κ₂ = -1/3`. -/
theorem ratioSeat_solvable_imp_ratio_fin3 (s : Fin 3) (κ₁ κ₂ : ℝ)
    (φ : Fin 3 → ℝ) (h : ratioSeatSolves s κ₁ κ₂ φ) (hκ₂ : κ₂ ≠ 0) :
    κ₁ / κ₂ = -1/3 := by
  have h6 := ratioSeat_solvable_imp_ratio s κ₁ κ₂ φ h
  have hcard : (Fintype.card (Fin 3) : ℝ) = 3 := by simp
  rw [hcard] at h6
  rw [div_eq_iff hκ₂]
  linarith

/-- **A-2b #12 — the mover form at Fin 3, displayed (pricing
§4).** A-1's mover form (`ratioSeatMoverForm`) specialized to
`V = Fin 3` with the forced ratio written as the explicit
rational `-1/3`: at every site the seat is solvable at some
coupling pair, and every solvable pair with `κ₂ ≠ 0` carries the
ratio `-1/3`. Existence is A-1's existence direction at the zero
pair (cited); uniqueness of the ratio is A-2b #11. Lane grade
only: **Dial 2 = 0** — whether this form, with its ancestry grade
(A-2c, not fired), moves the dial is a parent integration's
grading on Zero's ruling, not this brick's to say. -/
theorem ratioSeat_mover_form_fin3 :
    ∀ s : Fin 3,
      (∃ κ₁ κ₂ φ, ratioSeatSolves s κ₁ κ₂ φ) ∧
      (∀ κ₁ κ₂ φ, ratioSeatSolves s κ₁ κ₂ φ → κ₂ ≠ 0 →
        κ₁ / κ₂ = -1/3) := by
  intro s
  refine ⟨?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := ratioSeat_solvable_at_ratio s 0 0 (by ring)
    exact ⟨0, 0, φ, hφ⟩
  · intro κ₁ κ₂ φ hsol hκ₂
    exact ratioSeat_solvable_imp_ratio_fin3 s κ₁ κ₂ φ hsol hκ₂

/-- **A-2c #13 — the audited components.** The three objects the
ancestry audit grades: the first source field `𝟙`
(`RatioPairComponent.rho1`), the second source field `δₛ`
(`RatioPairComponent.rho2`), and the pair as a pair
(`RatioPairComponent.pair`). Lane-local vocabulary, in the census
registry's pattern (`GHuntSeat`, `GHuntPin`) — the census
registry's own inductives are closed and are not touched by this
brick (pricing §5, A-2c; §6, surprise 4). -/
inductive RatioPairComponent where
  /-- `ρ₁ = ratioSeatRho1`: the constant-1 field 𝟙. -/
  | rho1
  /-- `ρ₂ = ratioSeatRho2 s`: the unit delta δₛ at its site. -/
  | rho2
  /-- The pair `(𝟙, δₛ)` as a pair. -/
  | pair
  deriving DecidableEq, Repr

/-- **A-2c #14 — the ancestry grades.** The grade vocabulary of
the audit, in `GHuntSeatStatus`'s pattern: a component is forced
by the seat's own structure — `kernelForced` (𝟙: the operator's
kernel direction), `basisForced` (δₛ: the canonical basis field,
unique at its site), `pairForced` (the pair: its printed number
reached only through proved structural facts) — or it is
`placedByDefinition` (a placement wearing a derivation:
K-MOVER2-A's second tooth fires on this grade), or `open` (the
banked evidence does not decide; the missing theorem or ruling
is named on the card, never papered over). -/
inductive RatioAncestryGrade where
  /-- Forced as the seat operator's kernel direction (𝟙). -/
  | kernelForced
  /-- Forced as the canonical basis field, unique at its
  site (δₛ). -/
  | basisForced
  /-- Forced as a pair: the four pair facts of pricing §2.3 are
  all proved. -/
  | pairForced
  /-- Placed by definition: the component's ancestry carries a
  choice the seat's structure does not force. K-MOVER2-A's
  second tooth fires on this grade. -/
  | placedByDefinition
  /-- Undecided on the banked evidence: the missing theorem or
  ruling is named, not resolved by fiat. -/
  | open
  deriving DecidableEq, Repr

/-- **A-2c #15 — the frozen ancestry grade, as the audit found
it.** A definition, not a theorem: the record, stated once, in
`ghuntSeatStatus`'s pattern. Each value is READ OFF the banked
evidence under the criteria stated in advance (pricing §2:
Criterion N — the definition carries no real parameter but the
ring unit `1`, and for `δₛ` the site; Criterion R — no
parameter-free rival from a pair-independent structural class
prints a different ratio):

- `rho1 ↦ kernelForced`: `ratioSeatRho1 = fun _ => 1` carries no
  parameter but the unit (N), and the kernel of the seat
  Laplacian is exactly its line (A-2a #2,
  `ratioSeat_ker_laplacianOp`); every rival generator of that
  line is `c • 𝟙` with `c ≠ 1` — a chosen real, placed by
  Criterion N's own shape (R). The census settled both kernel
  directions before this audit was conceived (pricing §6,
  surprise 1).
- `rho2 ↦ basisForced`: the definition's only data are the site
  and the values `0, 1` (N); `δₛ = Pi.single s 1` (A-2a #4) and
  the minimal-support unit field is unique at its site (A-2a
  #5); site freedom is discharged by A-1's site-independence
  (`ratioSeat_ratio_site_independent`), and the named rivals
  fail (pricing §2.2: `𝟙` is the other component — the pair
  `(𝟙, 𝟙)` is dependent and prints nothing; `δₛ + δₜ` is not
  minimal and needs a second site; `𝟙 − δₛ` is defined through
  the pair, failing Criterion R(ii); `c • δₛ`, `c ≠ 1`, is
  placed by N). This grade carries the pricing's one
  pre-registered ruling (§2.2): the atoms of the index set's
  subset lattice — the minimal-support fields — are seat
  structure, the index set being the seat's ground. The ruling
  is carried here exactly as priced, not introduced at grading
  time; had it been rejected, this component would grade
  `open` — never canonical-by-fiat.
- `pair ↦ pairForced`: the four pair facts of pricing §2.3 are
  all proved — the total theorem (A-2b #7: a second field
  reaches the printed number only through its total charge,
  and `δₛ`'s total is the unit, A-2a #6), independence at
  `2 ≤ |V|` (A-2b #8), the degeneration carried on the card's
  face (A-2b #9), and weight-independence of the forcing at
  every admissible `w` (A-2b #10 — the unit weights, graded
  `chosenByDefinition` at the shadow seat, are a proved
  irrelevance). -/
def ratioAncestryGrade : RatioPairComponent → RatioAncestryGrade
  | .rho1 => .kernelForced
  | .rho2 => .basisForced
  | .pair => .pairForced

/-- **A-2c #16 — THE ANCESTRY CARD.** One theorem, in
`ghunt_verdict_card`'s pattern (`GHuntVerdictPin`): the three
frozen grade equations ∧ the proved facts that earn them
(A-2a #2 and #5; A-2b #7, #8, #10, and #12) ∧ the §2.3
degeneration exception (A-2b #9), on the face.

The grades are canonical on every component — `kernelForced`,
`basisForced`, `pairForced` — so under the pre-registered
consequence table (pricing §3) **the candidacy is ALIVE**: A-1
+ A-2 form the complete gate-1 evidence package, ready for a
parent integration's grading against G-0..G-3 / D2-0..D2-6.
K-MOVER2-A's second tooth does NOT fire: no component grades
`placedByDefinition`, and none grades `open` — `δₛ`'s grade
carries the pricing's pre-registered atom ruling (§2.2),
recorded on the grade definition above, not a ruling invented
at grading time.

The card is lane-grade. It does not register the pair in the
census registry (the registry's inductives are closed; folding
the pair in is a parent-integration act — pricing §6, surprise
4), it discharges no D2 audit criterion (pricing §7), and it
does not move Dial 2: **Dial 2 = 0** under every outcome,
including this one. -/
theorem ratioSeat_ancestry_card :
    ratioAncestryGrade RatioPairComponent.rho1
        = RatioAncestryGrade.kernelForced ∧
    ratioAncestryGrade RatioPairComponent.rho2
        = RatioAncestryGrade.basisForced ∧
    ratioAncestryGrade RatioPairComponent.pair
        = RatioAncestryGrade.pairForced ∧
    (∀ F : V → ℝ, laplacianOp ratioSeatW F = 0
      ↔ ∃ c : ℝ, F = c • ratioSeatRho1) ∧
    (∀ (s : V) (F : V → ℝ), (∀ i, i ≠ s → F i = 0) → F s = 1
      → F = ratioSeatRho2 s) ∧
    (∀ (κ₁ κ₂ : ℝ) (ρ : V → ℝ),
      (∃ φ, laplacianOp ratioSeatW φ
        = κ₁ • ratioSeatRho1 + κ₂ • ρ)
      → κ₁ * (Fintype.card V : ℝ) + κ₂ * chargeSum ρ = 0) ∧
    (∀ (s : V), 2 ≤ Fintype.card V → ∀ a b : ℝ,
      a • ratioSeatRho1 + b • ratioSeatRho2 s = 0
      → a = 0 ∧ b = 0) ∧
    (∀ (s : V) (κ₁ κ₂ : ℝ) (w : V → V → ℝ),
      (∀ i j, w i j = w j i) → (∀ i j, 0 ≤ w i j)
      → (∀ i j, i ≠ j → 0 < w i j)
      → ((∃ φ, laplacianOp w φ
          = κ₁ • ratioSeatRho1 + κ₂ • ratioSeatRho2 s)
        ↔ κ₁ * (Fintype.card V : ℝ) + κ₂ = 0)) ∧
    (∀ s : Fin 3,
      (∃ κ₁ κ₂ φ, ratioSeatSolves s κ₁ κ₂ φ) ∧
      (∀ κ₁ κ₂ φ, ratioSeatSolves s κ₁ κ₂ φ → κ₂ ≠ 0 →
        κ₁ / κ₂ = -1/3)) ∧
    (∀ s : V, Fintype.card V = 1
      → ratioSeatRho2 s = ratioSeatRho1) :=
  ⟨rfl, rfl, rfl,
    ratioSeat_ker_laplacianOp,
    fun s F hoff hs => ratioSeat_rho2_unique s F hoff hs,
    fun κ₁ κ₂ ρ h => ratioSeat_solvable_imp_total κ₁ κ₂ ρ h,
    fun s hcard a b h =>
      ratioSeat_pair_independent s hcard a b h,
    fun s κ₁ κ₂ w hw hw0 hpos =>
      ratioSeat_solvable_iff_ratio_general_w s κ₁ κ₂ w hw hw0
        hpos,
    ratioSeat_mover_form_fin3,
    fun s hcard =>
      ratioSeat_rho2_eq_rho1_of_card_eq_one s hcard⟩

end ThetLogos
