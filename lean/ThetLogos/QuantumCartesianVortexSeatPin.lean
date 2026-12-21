import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import ThetLogos.WhaleLaneSumDefPin

/-!
# QuantumCartesianVortexSeatPin — the vortex/sausage mechanism seat
for Zero's flux-tube seeing: tension through torsion, circulation
in quanta, and the wound aggregate field

**NO CLAIM. Dials 1/4, moved 0. Zero sorry. The strict census moves
only at parent integration. This file is a lane deliverable: built
and verified in an isolated worktree, NOT integrated.**

## The seeing, verbatim (Zero, 2026-12-19 23:00 EST)

"and the tension and torsion creates Quantum Cartesian Vortices of
electromagnetic flux tube thermally expanded spin wound electric
filled magnetic sausages that create a 5th wound magnetic field"

T5 origin. The chain it sits in (rope-and-torsion scope, addenda of
2026-12-19 22:48–23:00 EST): thermal pressure spins the pair; the
spinning winds the torsion; the torsion sets the string's tension;
the knot is what the Ternary creates at generation. The flux-tube
price (`seeing-scope-flux-tube-thermal-strings-2026-12-19.md`)
carried Seat F1's tension `τ` as a primitive per-unit quantity; the
22:57 EST fragment proposes `τ`'s origin — thermal pressure, via
pair-spin, through torsion. This seat tests the
**tension-through-torsion leg** of that proposal at finite grade,
and seats the 23:00 EST fragment's vortex and wound-field objects.
It is adjacent to F1, not F1 itself: no endpoint sectors, no link
energy, no identification of this seat's tension with F1's `τ`
(that identification is chair question 4 of the flux-tube scope —
Zero's, NOT decided here).

## The finite shadow

A **wound tube** (`WoundTube n`): a finite ring of cells `Fin n`
(the ACMD manner — a finite Cartesian cell type), each cell carrying
two registers:

* `elec` — the electric quantity, the *filling*;
* `mag` — the magnetic quantity, the *skin*. On a ring, cells and
  links are both indexed by `Fin n`; `mag i` is seated as the
  magnetic **increment across link `i`** (the link leaving cell
  `i`), i.e. the difference of the magnetic phase across that link.

plus two tube-level registers: `therm : ℚ`, the thermal register,
and `wind : ℤ`, the integer winding register — the spin wound count
of the tube.

The seeing's word "sausage" is its image. The formal content of
this seat is exactly the two-register wound tube above; the file
says so on its face, and nothing in the mathematics leans on the
image (K-QCV-COSTUME).

**Why the magnetic register lives on links.** The circulation of a
tube is the ring sum of the magnetic increments. If the increments
were differences of a single-valued node register, their ring sum
would telescope to zero identically and no vortex could ever exist
at the seat — the seat would be a costume by construction. Seating
the register on links is the standard discrete-circulation grammar
(the Abrikosov shadow of the flux-tube scope §1.2: circulation is
the sum of increments around the cycle) — Register-2 rhyme, cited
as rhyme only, never as evidence.

## The definitions

* **Torsion** (`qcvTorsion`): the winding register read in `ℚ` —
  the twist of the magnetic register around the ring, as a count.
* **Tension** (`qcvTension`): *derived*, `torsion · (1 + therm)`.
  A function of the torsion and the thermal register **only** —
  the thermally-expanded leg of the seeing: the thermal register
  is a genuine factor, not a decoration (Theorem 1).
* **Circulation** (`qcvCirculation`): the ring sum of the magnetic
  link increments, taken in the tree's own sum (`whaleSum`, W-005,
  ledger 448) through its proved bridge `whaleSum_eq_sum`.
* **Quantum Cartesian Vortex** (`IsQuantumCartesianVortex q T`):
  the normalized circulation `circulation / q` is a **nonzero
  integer** — discreteness is the "quantum" (the circulation comes
  in whole units of the fixed quantum `q`), circulation is the
  "vortex" (Theorem 2 characterizes it as: the circulation is a
  nonzero multiple of `q`).
* **The wound aggregate** (`woundAggregate`): the seeing's "5th
  wound magnetic field", named neutrally in code. **The fork is
  carried on this file's face, UNSETTLED:** "5th wound" reads two
  ways — (a) a *fifth* field, emergent, standing after the four
  actors and born from the tubes rather than primitive; (b) a
  field *of the fifth winding*. Zero has not ruled; this seat does
  not settle it. What the seat proves is only the grammar both
  readings share: the aggregate is **derived** from the tube's
  registers and winding (never primitive data), and it **genuinely
  depends on the winding** — not on the magnetic registers' sum
  alone (Theorem 3). The seat's form is
  `wind · (1 + circulation²)`: the factor `1 + circulation²` is
  strictly positive at every seat, so the winding can never be
  cancelled out of the aggregate by a register choice.

**HEADER AMENDMENT (ledger 455, 2026-12-20) — THE FORK ABOVE IS
NOW RULED.** The paragraph above is preserved as written at
integration (ledger 451), when the fork was unsettled. Zero has
since ruled, 2026-12-20 03:25 EST, verbatim: *"when I say wound I
meant a 5th wound wave field."* The 5th wound is reading (a): a
**fifth field — a wound-wave field** — distinct from the static
integer `wind` register on this tube. Reading (b), a field *of
the fifth winding*, is **CLOSED**. This seat's `woundAggregate`
is **NOT that field**: it is the derived aggregate of this tube's
registers and winding, and nothing in this file exhibits the
fifth field itself; exhibiting it, with wave behavior, is the
next QCV seat's (QCV-2's) priced work. This amendment touches
comments only — no theorem, proof, or name in this file changed
(the ledger-439 precedent: a correction at the same volume as a
landing, comments only, census unmoved by the amendment itself).

## What this brick proves

* **Theorem 1 — Tension through torsion, exactly**
  (`qcvTension_eq`, `qcvTension_factor`,
  `qcvTension_thermal_genuine`, `qcvTension_torsion_genuine`).
  The tension is exactly `(wind : ℚ) · (1 + therm)`; it factors
  through the pair (torsion, thermal register) and nothing else;
  and each factor genuinely enters — at nonzero winding, two tubes
  with the same torsion and different thermal registers have
  different tensions, and at a nonzero thermal factor, two tubes
  with the same thermal register and different windings have
  different tensions.
* **Theorem 2 — Vortex characterization**
  (`qcvVortex_iff`, with `uniformTube_isVortex`). At `q ≠ 0`, a
  tube is a Quantum Cartesian Vortex if and only if its
  circulation is a nonzero integer multiple of `q` — both
  directions proved. The uniform tube (every link increment equal
  to `q`) is an exhibited vortex at every `n ≥ 1`: its circulation
  is exactly `n · q`.
* **Theorem 3 — The wound aggregate is derived and
  winding-dependent** (`woundAggregate_factor`,
  `woundAggregate_winding_dependent`,
  `woundAggregate_eq_zero_iff`). The aggregate is a function of
  (winding, circulation) alone; two tubes with **identical cell
  registers** (same filling, same skin, same thermal register) and
  different windings have different aggregate values — universally,
  not at a sample; and the aggregate vanishes exactly on the
  unwound tubes (`wind = 0`).

`quantumCartesianVortex_verdict` assembles all three directions.

## Pre-registered kills — tested, outcomes on the face

* **K-QCV-COSTUME — a name without its defining property.** The
  vortex would be a costume if its finite object lacked the
  circulation quantum; the sausage if the two-register tube were
  not the formal content; the wound field if the aggregate were a
  primitive or a relabelled register sum. TESTED, DOES NOT FIRE:
  the vortex is characterized by the quantum-multiple property
  with both directions proved and a vortex exhibited; the file
  states on its face that the two-register wound tube is the
  formal content and "sausage" the seeing's image; the aggregate
  is a derived definition whose winding-dependence is a theorem.
* **K-QCV-TENSION — tension needs another input.** If the seat's
  tension could not be stated as a function of torsion and the
  thermal register alone, the tension-through-torsion leg would
  fail here. TESTED, DOES NOT FIRE: `qcvTension` is defined from
  exactly those two quantities, `qcvTension_factor` proves the
  factorization, and the two `genuine` theorems prove neither
  factor is decorative.
* **K-QCV-FIFTH — the aggregate is winding-independent.** If the
  aggregate were the magnetic registers' sum (or any register
  combination) wearing a wound name, configurations differing only
  in winding would agree on it. TESTED, DOES NOT FIRE:
  `woundAggregate_winding_dependent` proves they never agree —
  at fixed registers the aggregate is the winding times a strictly
  positive factor, so distinct windings give distinct values.

## The fence, on its face — what this seat stands on

Finite seat only: a finite ring of cells, rational registers, one
integer winding count. Totals stand on W-005's `whaleSum` seat and
its bridge; the sum and field manipulations stand on Mathlib's
big-operator and field API, named here as ground. Not a claim
about any physical flux tube, vortex, or field: no continuum
field, no gauge data, no Wilson loop, no order parameter, no flux
quantum as physics, no `T_μν`, no SEC, nothing toward any official
statement. The seeing is T5; this seat tests the finite grammar of
its objects, never its physics. NO CLAIM.
-/

namespace ThetLogos

open Finset

variable {n : ℕ}

/-- **The wound tube.** A finite ring of cells `Fin n`; each cell
carries an electric register `elec` (the filling) and a magnetic
register `mag` (the skin — seated on links: `mag i` is the magnetic
increment across the link leaving cell `i`). The tube carries a
thermal register `therm : ℚ` and an integer winding register
`wind : ℤ`, the spin wound count. This two-register wound tube is
the formal content of the seeing's "magnetic sausage"; the sausage
is the seeing's image, stated as such on the file's face. -/
structure WoundTube (n : ℕ) where
  /-- The electric register: the filling, one value per cell. -/
  elec : Fin n → ℚ
  /-- The magnetic register: the skin, seated on links — `mag i`
  is the magnetic increment across the link leaving cell `i`. -/
  mag : Fin n → ℚ
  /-- The thermal register of the tube. -/
  therm : ℚ
  /-- The winding register: the integer spin wound count. -/
  wind : ℤ

/-- **The ring total**, in the tree's own sum (W-005's `whaleSum`
seat, ledger 448): the total of a cell register around the ring. -/
def qcvSum (f : Fin n → ℚ) : ℚ := whaleSum Finset.univ f

/-- **Bridge.** The ring total in the tree's own sum is Mathlib's
`Finset.sum` over all cells — through W-005's proved bridge
`whaleSum_eq_sum`, not by resemblance. -/
theorem qcvSum_eq_sum (f : Fin n → ℚ) : qcvSum f = ∑ i, f i :=
  whaleSum_eq_sum Finset.univ f

/-- **The circulation of the tube**: the ring sum of the magnetic
link increments. This is the discrete circulation of the seat —
the sum of the magnetic differences around the ring. (Differences
of a node register would telescope to zero around a closed ring;
the register is seated on links precisely so that circulation is
a quantity, not an identity — see the file header.) -/
def qcvCirculation (T : WoundTube n) : ℚ := qcvSum T.mag

/-- **The torsion of the tube**: the winding register read in `ℚ`
— the twist of the magnetic register around the ring, as a count.
The torsion is *from* the winding register and from nothing else;
the tension derived from it is Theorem 1. -/
def qcvTorsion (T : WoundTube n) : ℚ := (T.wind : ℚ)

/-- The torsion, unfolded: it is the winding count, read in `ℚ`. -/
theorem qcvTorsion_eq (T : WoundTube n) : qcvTorsion T = (T.wind : ℚ) := rfl

/-- **The tension of the tube — DERIVED.** `torsion · (1 + therm)`:
a function of the torsion and the thermal register only. The
thermal factor is the seeing's thermal expansion: the tension is
the torsion read through the tube's thermal state. No other
register enters — not the filling, not the skin, not the
circulation (K-QCV-TENSION). -/
def qcvTension (T : WoundTube n) : ℚ := qcvTorsion T * (1 + T.therm)

/-- **Theorem 1, the formula.** The tension is exactly the winding
count times one plus the thermal register. Definitional — stated
so the seat's tension has its formula on its face. -/
theorem qcvTension_eq (T : WoundTube n) :
    qcvTension T = (T.wind : ℚ) * (1 + T.therm) := rfl

/-- **Theorem 1, the factorization.** The tension factors through
the pair (torsion, thermal register): any two tubes agreeing on
both agree on tension — no other input can move it. -/
theorem qcvTension_factor (T₁ T₂ : WoundTube n)
    (htor : qcvTorsion T₁ = qcvTorsion T₂) (hth : T₁.therm = T₂.therm) :
    qcvTension T₁ = qcvTension T₂ := by
  unfold qcvTension
  rw [htor, hth]

/-- **Theorem 1, the thermal factor genuinely enters.** At nonzero
winding, two tubes with the same torsion (the same winding) and
different thermal registers have different tensions. The thermal
register is a factor, not a decoration: thermal expansion moves
the tension exactly by the torsion times the thermal difference. -/
theorem qcvTension_thermal_genuine (T₁ T₂ : WoundTube n)
    (hwind : T₁.wind = T₂.wind) (hw : (T₁.wind : ℚ) ≠ 0)
    (hth : T₁.therm ≠ T₂.therm) :
    qcvTension T₁ ≠ qcvTension T₂ := by
  intro hEq
  apply hth
  have e1 : qcvTension T₁ = (T₁.wind : ℚ) * (1 + T₁.therm) := qcvTension_eq T₁
  have e2 : qcvTension T₂ = (T₁.wind : ℚ) * (1 + T₂.therm) := by
    rw [qcvTension_eq, hwind]
  rw [e1, e2] at hEq
  have h := mul_left_cancel₀ hw hEq
  linarith

/-- **Theorem 1, the torsion genuinely enters.** At a nonzero
thermal factor, two tubes with the same thermal register and
different windings have different tensions. The twist is a factor,
not a decoration. -/
theorem qcvTension_torsion_genuine (T₁ T₂ : WoundTube n)
    (hth : T₁.therm = T₂.therm) (hfac : 1 + T₁.therm ≠ 0)
    (hwind : T₁.wind ≠ T₂.wind) :
    qcvTension T₁ ≠ qcvTension T₂ := by
  intro hEq
  apply hwind
  have e1 : qcvTension T₁ = (T₁.wind : ℚ) * (1 + T₁.therm) := qcvTension_eq T₁
  have e2 : qcvTension T₂ = (T₂.wind : ℚ) * (1 + T₁.therm) := by
    rw [qcvTension_eq, hth]
  rw [e1, e2] at hEq
  have hq : (T₁.wind : ℚ) = (T₂.wind : ℚ) := mul_right_cancel₀ hfac hEq
  exact_mod_cast hq

/-- **A Quantum Cartesian Vortex** at unit quantum `q`: the tube's
normalized circulation `circulation / q` is a nonzero integer.
Discreteness is the "quantum" — the circulation comes in whole
units of the fixed quantum `q` — and circulation is the "vortex".
Theorem 2 below characterizes this as: the circulation is a
nonzero multiple of `q`. -/
def IsQuantumCartesianVortex (q : ℚ) (T : WoundTube n) : Prop :=
  ∃ k : ℤ, k ≠ 0 ∧ (k : ℚ) = qcvCirculation T / q

/-- **Theorem 2 — Vortex characterization.** At `q ≠ 0`, a tube is
a Quantum Cartesian Vortex if and only if its circulation is a
nonzero integer multiple of the quantum `q`. Both directions: a
nonzero integer normalized circulation multiplies back up to the
circulation (the division cancels against `q ≠ 0`), and a nonzero
multiple `k · q` normalizes to exactly `k`. -/
theorem qcvVortex_iff {q : ℚ} (hq : q ≠ 0) (T : WoundTube n) :
    IsQuantumCartesianVortex q T ↔
      ∃ k : ℤ, k ≠ 0 ∧ qcvCirculation T = (k : ℚ) * q := by
  constructor
  · rintro ⟨k, hk, hkd⟩
    refine ⟨k, hk, ?_⟩
    have h : qcvCirculation T / q * q = qcvCirculation T :=
      div_mul_cancel₀ _ hq
    rw [← hkd] at h
    exact h.symm
  · rintro ⟨k, hk, hkc⟩
    refine ⟨k, hk, ?_⟩
    rw [hkc]
    field_simp

/-- **The uniform tube**: no filling, every magnetic link increment
equal to `q`, no thermal register, winding `w`. The exhibited
vortex of the seat (Theorem 2's witness family). -/
def uniformTube (q : ℚ) (w : ℤ) : WoundTube n :=
  { elec := 0, mag := fun _ => q, therm := 0, wind := w }

/-- The uniform tube's circulation is exactly `n · q`: `n` links,
each contributing one quantum. -/
theorem qcvCirculation_uniformTube (q : ℚ) (w : ℤ) :
    qcvCirculation (uniformTube (n := n) q w) = (n : ℚ) * q := by
  unfold qcvCirculation qcvSum
  rw [whaleSum_eq_sum]
  simp [uniformTube, Finset.sum_const, nsmul_eq_mul]

/-- **Theorem 2, the exhibit.** At every `n ≥ 1` and every `q ≠ 0`,
the uniform tube is a Quantum Cartesian Vortex: its circulation
`n · q` is the nonzero multiple `n` of the quantum. The vortex
predicate is inhabited at the seat — the characterization of
Theorem 2 is not a vacuous equivalence. -/
theorem uniformTube_isVortex (hn : 0 < n) {q : ℚ} (hq : q ≠ 0) (w : ℤ) :
    IsQuantumCartesianVortex q (uniformTube (n := n) q w) := by
  rw [qcvVortex_iff hq]
  refine ⟨(n : ℤ), ?_, ?_⟩
  · exact_mod_cast hn.ne'
  · rw [qcvCirculation_uniformTube]
    push_cast
    ring

/-- **The wound aggregate** — the seeing's "5th wound magnetic
field", under a neutral code name. **The fork is carried
unsettled** (see the file header): whether this is a *fifth* field,
emergent after the four actors, or a field *of the fifth winding*
is Zero's unruled reading, and this seat does not settle it. What
is defined here is the grammar both readings share: a quantity
**derived** from the tube's winding and circulation —
`wind · (1 + circulation²)` — never primitive data of the tube.
The factor `1 + circulation²` is strictly positive at every seat,
so no register choice can cancel the winding out of the
aggregate (Theorem 3). -/
def woundAggregate (T : WoundTube n) : ℚ :=
  (T.wind : ℚ) * (1 + qcvCirculation T ^ 2)

/-- The wound aggregate, unfolded: winding times one plus the
squared circulation. Definitional — the derived form on its face. -/
theorem woundAggregate_eq (T : WoundTube n) :
    woundAggregate T = (T.wind : ℚ) * (1 + qcvCirculation T ^ 2) := rfl

/-- **Theorem 3, derived not primitive.** The aggregate factors
through the pair (winding, circulation) alone: any two tubes
agreeing on both agree on the aggregate. It is a function of the
tube's data, computed — not a register the tube carries. -/
theorem woundAggregate_factor (T₁ T₂ : WoundTube n)
    (hw : T₁.wind = T₂.wind) (hc : qcvCirculation T₁ = qcvCirculation T₂) :
    woundAggregate T₁ = woundAggregate T₂ := by
  rw [woundAggregate_eq, woundAggregate_eq, hw, hc]

/-- **Theorem 3 — The aggregate genuinely depends on the winding**
(K-QCV-FIFTH). Two tubes with **identical cell registers** — the
same filling, the same skin, the same thermal register — and
different windings have different aggregate values. Universally:
at fixed registers the circulation is fixed, so the aggregate is
the winding times the strictly positive factor
`1 + circulation²`, and distinct windings give distinct values.
The aggregate is not the registers' sum wearing a wound name. -/
theorem woundAggregate_winding_dependent (T₁ T₂ : WoundTube n)
    (he : T₁.elec = T₂.elec) (hm : T₁.mag = T₂.mag)
    (hth : T₁.therm = T₂.therm) (hwind : T₁.wind ≠ T₂.wind) :
    woundAggregate T₁ ≠ woundAggregate T₂ := by
  have hc : qcvCirculation T₁ = qcvCirculation T₂ := by
    simp only [qcvCirculation, hm]
  intro hEq
  apply hwind
  have hpos : (1 : ℚ) + qcvCirculation T₂ ^ 2 ≠ 0 := by
    have h1 := sq_nonneg (qcvCirculation T₂)
    exact ne_of_gt (by linarith)
  rw [woundAggregate_eq T₁, woundAggregate_eq T₂, hc] at hEq
  have hq : (T₁.wind : ℚ) = (T₂.wind : ℚ) := mul_right_cancel₀ hpos hEq
  exact_mod_cast hq

/-- **Theorem 3, the zero locus.** The wound aggregate vanishes
exactly on the unwound tubes: `woundAggregate T = 0 ↔ wind = 0`.
The factor `1 + circulation²` never vanishes, so the aggregate is
zero precisely when there is no winding for it to read. -/
theorem woundAggregate_eq_zero_iff (T : WoundTube n) :
    woundAggregate T = 0 ↔ T.wind = 0 := by
  rw [woundAggregate_eq]
  constructor
  · intro h
    have hpos : (1 : ℚ) + qcvCirculation T ^ 2 ≠ 0 := by
      have h1 := sq_nonneg (qcvCirculation T)
      exact ne_of_gt (by linarith)
    rcases mul_eq_zero.mp h with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hpos
  · intro h
    rw [h]
    simp

/-- **The seat, assembled.** Tension through torsion, exactly,
factoring through (torsion, thermal register) alone; the vortex
characterization — circulation a nonzero quantum multiple, both
directions; and the wound aggregate derived from the tube's data
and genuinely winding-dependent at identical registers. The three
objects of the seeing — tension from torsion, the vortex, the
wound field — each seated with its defining property proved, and
nothing more claimed. -/
theorem quantumCartesianVortex_verdict {q : ℚ} (hq : q ≠ 0)
    (T T₁ T₂ : WoundTube n)
    (htor : qcvTorsion T₁ = qcvTorsion T₂) (hth : T₁.therm = T₂.therm)
    (he : T₁.elec = T₂.elec) (hm : T₁.mag = T₂.mag)
    (hth2 : T₁.therm = T₂.therm) (hwind : T₁.wind ≠ T₂.wind) :
    qcvTension T = (T.wind : ℚ) * (1 + T.therm)
      ∧ qcvTension T₁ = qcvTension T₂
      ∧ (IsQuantumCartesianVortex q T ↔
          ∃ k : ℤ, k ≠ 0 ∧ qcvCirculation T = (k : ℚ) * q)
      ∧ woundAggregate T₁ ≠ woundAggregate T₂ :=
  ⟨qcvTension_eq T, qcvTension_factor T₁ T₂ htor hth, qcvVortex_iff hq T,
    woundAggregate_winding_dependent T₁ T₂ he hm hth2 hwind⟩

end ThetLogos
