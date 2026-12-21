import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import ThetLogos.QuantumCartesianVortexSeatPin

/-!
# WoundWaveSeatPin — QCV-2 Brick 1: the wound-wave seat

The fifth register of Zero's flux-tube seeing, seated as primitive
data with its discrete wave step — Brick 1 of the two-brick build
priced by the QCV-2 specification and feasibility investigation
(`qcv2-spec-feasibility-2026-12-20.md`, verdict FEASIBLE AS
SPECIFIED; build fired by Zero 2026-12-20 03:45 EST: "build it").

**NO CLAIM. Dials 1/4, moved 0. Zero sorry. The strict census moves
only at parent integration. This file is a lane deliverable: built
and verified in an isolated worktree, NOT integrated.**

## The seeing and the ruling

The seeing, verbatim (Zero, 2026-12-19 23:00 EST): "and the tension
and torsion creates Quantum Cartesian Vortices of electromagnetic
flux tube thermally expanded spin wound electric filled magnetic
sausages that create a 5th wound magnetic field". Ledger 451
(`QuantumCartesianVortexSeatPin`) seated the tube and carried the
"5th wound" fork on its face, unsettled. Zero ruled
(2026-12-20 03:25 EST), verbatim: "when I say wound I meant a 5th
wound wave field" — the 5th wound is a **fifth field**, a
**wound-wave field**, distinct from the static integer wind
register; the reading "a field of the fifth winding" is closed.

## The decisive question, and the earn-its-place fence

Zero's question (2026-12-20 03:29 EST): whether a wound-wave field
can be constructed with **independent degrees of freedom** and
**nontrivial dynamics** while **preserving the tube's existing
winding invariant**. His fence, verbatim: "The fifth register
must earn its place. It doesn't get a seat just because we named
it." This brick is the seat half of the answer: the register as
primitive structure data, the step as an exact definition, the
independence exhibited (not asserted), and the winding invariant
preserved *verbatim* — the step is the identity on the four old
registers, so `wind` and every 451 readout on it are not balanced
or restored but **never touched**. The dynamics half — finite
speed, exhibited travel, the conservation laws, the translation
family — is Brick 2 (`WoundWavePropagationPin`), which stands on
this file.

## The seat

A wave is second-order: a first-order local law on a single
register is advection, diffusion, or drift — it cannot oscillate.
The fifth field is therefore **one field with a two-component
state**: a pair of primitive link functions over `ℚ`, seated on the
same `Fin n` links as 451's `mag` (the wave lives where the
winding lives — a grammar rhyme only; the register is computed
from nothing in the seat):

* `wu` — the wave displacement, the field's value on each link;
* `wv` — the wave velocity, the field's rate on each link.

The dynamics is the discrete second-difference wave step at a seat
parameter `c2 : ℚ` (the squared wave speed — seat data, the way
`q` is seat data in 451), with the ring Laplacian
`(Δu)(i) = u(i+1) − 2·u(i) + u(i−1)` (indices in `Fin n`, cyclic):

* `wv'(i) = wv(i) + c2 · (Δwu)(i)`
* `wu'(i) = wu(i) + wv'(i)`

extended to the whole tube as the **identity on
`(elec, mag, therm, wind)`**.

## What this brick proves

* **Independence, exhibited** (`wave_fiber_full`,
  `waveExtend_spike_injective`, `waveExtend_spike_ne`): over every
  fixed base tube, the fifth register ranges over its **full**
  carrier — for every base `T₀` and every pair `(u, v)` there is an
  extended tube with exactly that base and that register. The
  exhibited spike family at a fixed base is pairwise distinct in
  the fifth register.
* **The costume disproof** (`no_function_computes_wave`,
  `no_function_computes_wu`): **no function of the four registers
  computes the fifth** — nor even its displacement half. Any such
  function would have to agree on the exhibited spike family,
  which agrees on the four and disagrees on the fifth. This is a
  disproof, not an assertion of primitiveness.
* **Verbatim invariance** (`waveStep_toWoundTube`,
  `waveStep_wind`, `waveStep_torsion`, `waveStep_tension`,
  `waveStep_circulation`, `waveStep_vortex`,
  `waveStep_aggregate`, and the iterate forms
  `waveStep_iterate_toWoundTube`, `waveStep_iterate_wind`,
  `waveStep_iterate_torsion`, `waveStep_iterate_tension`,
  `waveStep_iterate_circulation`, `waveStep_iterate_aggregate`):
  at every step, the base tube is *equal* — so `wind`,
  `qcvTorsion`, `qcvTension`, `qcvCirculation`, the truth value of
  `IsQuantumCartesianVortex`, and `woundAggregate` are invariant
  as stated equalities.
* **The boundary fences, as theorems** (`waveLap_eq_zero_of_one`,
  `waveStep_zero_wv`, `waveStep_zero_wu_apply`): at `n = 1` the
  ring Laplacian is identically zero (the one link is its own two
  neighbours) — no wave exists on a one-link ring; at `c2 = 0` the
  step decouples into per-link drift, its update at each link
  reading only that link's own data. These are the named
  degeneracies of the spec (§5), stated here as theorems, not
  prose. The wave claims of Brick 2 are fenced to the regime
  `0 < c2 ≤ 1` and, for the travel exhibits, `n ≥ 4`.

## Pre-registered kills — re-tested in the build

* **K-QCV2-COSTUME — the fifth register is a function of the
  existing four.** TESTED, DOES NOT FIRE against this seat:
  `no_function_computes_wave` *disproves* the existence of any
  such function (the kill fired in the investigation against the
  derived-profile candidate, whose corpse is the reason this
  register is primitive data).
* **K-QCV2-WINDING — wave dynamics cannot be defined without
  moving `wind`.** TESTED, DOES NOT FIRE: the step is the identity
  on the base, and the invariance of `wind` and of every 451
  readout is proved verbatim at every step.
* **K-QCV2-STATIC / K-QCV2-TRIVIAL** are dynamics kills; their
  re-test in the build is Brick 2's, where the step is shown to
  move the register, to change `Σ wu²` (no relabeling can), and to
  propagate it. Their boundary forms are this brick's theorems
  above: TRIVIAL fires at `c2 = 0` and at `n = 1`, exactly where
  the spec posted it — named exceptions on the face, not smoothed.

## Chair fences — NOT decided here

The spec's six chair questions are Zero's alone; this build does
not decide them. As built: `c2` stays a **parameter** (the
`c2 = 1` material of Brick 2 is a solution-family theorem, never
the seat's definition, and `c2` is never derived from `therm`);
the wave sector stays **free** — the step never reads the four
registers and nothing couples back into tension or `therm`; the
code names are the spec's neutral `wu`/`wv`; **no quantization**
is imposed on the wave sector; the small-`n` degeneracies are
face-named exceptions (theorems above), not a subtype carrier.

## The fence, on its face — what this seat stands on

Finite seat only: a finite ring of links, rational registers, one
integer winding count, one rational wave parameter. The carrier
and its readouts stand on ledger 451 (`WoundTube` and its ring
grammar); the field and sum manipulations stand on Mathlib's API,
named here as ground. The wound-wave register is **not** identified
with 451's `woundAggregate`, does not feed it, and does not rename
it — the aggregate stays a derived readout, exactly as 451's fence
requires; 451 itself is untouched, only projected to. Not a claim
about any physical field or flux tube: no continuum wave equation,
no PDE, no dispersion relation as physics. The seeing is T5; this
seat tests the finite grammar of its fifth object, never its
physics. NO CLAIM.
-/

namespace ThetLogos

open Finset

variable {n : ℕ}

/-- **The wound-wave tube.** Ledger 451's wound tube extended by
the fifth register: the wound-wave field as a two-component state
on the links — `wu`, the wave displacement (the field's value on
each link), and `wv`, the wave velocity (the field's rate on each
link). Both are **primitive structure data**: computed from
nothing else in the seat, which is exactly what the independence
theorems below exhibit and the costume disproof protects. -/
structure WoundWaveTube (n : ℕ) extends WoundTube n where
  /-- The wave displacement: the wound-wave field's value on
  each link. Primitive data. -/
  wu : Fin n → ℚ
  /-- The wave velocity: the wound-wave field's rate on each
  link. Primitive data. -/
  wv : Fin n → ℚ

/-- **The ring Laplacian**: the second difference of a link
function around the ring, `(Δu)(i) = u(i+1) − 2·u(i) + u(i−1)`,
indices in `Fin n`, cyclic. In code the two cyclic shifts are
`finRotate n` (Mathlib's rotation permutation of `Fin n`) and its
inverse — the numeral forms `i + 1`, `i − 1` on a bare `Fin n`
need a `NeZero n` instance to elaborate, and the seat is stated
for every `n`; the bridge theorem `waveLap_eq` below recovers
the displayed form wherever those numerals exist. The local rule
the wave step is generated by — no global permutation is imposed
anywhere in this seat: the rotation appears only as the two
neighbour indices of the second difference, the way `i + 1` and
`i − 1` do. -/
def waveLap (u : Fin n → ℚ) (i : Fin n) : ℚ :=
  u (finRotate n i) - 2 * u i + u ((finRotate n).symm i)

/-- The inverse rotation is the `−1` shift, wherever the numeral
form exists. -/
theorem finRotate_symm_apply_sub [NeZero n] (i : Fin n) :
    (finRotate n).symm i = i - 1 := by
  rw [Equiv.symm_apply_eq, finRotate_apply]
  exact (sub_add_cancel i 1).symm

/-- **The Laplacian, in the spec's displayed form**: wherever
`i + 1` and `i − 1` on `Fin n` exist (a `NeZero n` instance),
`waveLap` is the second difference
`u(i+1) − 2·u(i) + u(i−1)`. -/
theorem waveLap_eq [NeZero n] (u : Fin n → ℚ) (i : Fin n) :
    waveLap u i = u (i + 1) - 2 * u i + u (i - 1) := by
  simp only [waveLap, finRotate_apply, finRotate_symm_apply_sub]

/-- **The wave step** at squared wave speed `c2`: the velocity
takes the Laplacian of the displacement, the displacement takes
the new velocity, and the four old registers are **not written** —
the step is the identity on `(elec, mag, therm, wind)` by
construction. Defined for every `c2 : ℚ` and every `n`; the wave
*claims* (Brick 2) are fenced to the regime `0 < c2 ≤ 1`. -/
def waveStep (c2 : ℚ) (T : WoundWaveTube n) : WoundWaveTube n :=
  { T with
    wv := fun i => T.wv i + c2 * waveLap T.wu i
    wu := fun i => T.wu i + (T.wv i + c2 * waveLap T.wu i) }

/-- The step's velocity, pointwise: `wv` plus `c2` times the
Laplacian of `wu`. Definitional — the law on its face. -/
theorem waveStep_wv_apply (c2 : ℚ) (T : WoundWaveTube n) (i : Fin n) :
    (waveStep c2 T).wv i = T.wv i + c2 * waveLap T.wu i := rfl

/-- The step's displacement, pointwise: `wu` plus the **new**
velocity, written in the old data. Definitional. -/
theorem waveStep_wu_apply (c2 : ℚ) (T : WoundWaveTube n) (i : Fin n) :
    (waveStep c2 T).wu i = T.wu i + (T.wv i + c2 * waveLap T.wu i) := rfl

/-- The step's displacement is the old displacement plus the
step's own velocity: `wu' = wu + wv'`, the leapfrog form of the
law. -/
theorem waveStep_wu_eq_add_wv (c2 : ℚ) (T : WoundWaveTube n) (i : Fin n) :
    (waveStep c2 T).wu i = T.wu i + (waveStep c2 T).wv i := by
  rw [waveStep_wu_apply, waveStep_wv_apply]

/-- The displacement increment of one step is exactly the new
velocity: `wu' − wu = wv'`. (Brick 2's energy bookkeeping stands
on this.) -/
theorem waveStep_wu_sub (c2 : ℚ) (T : WoundWaveTube n) (i : Fin n) :
    (waveStep c2 T).wu i - T.wu i = (waveStep c2 T).wv i := by
  rw [waveStep_wu_apply, waveStep_wv_apply]
  ring

/-- **Verbatim invariance of the base.** The step does not write
the base tube at all: the projection of the stepped tube to
451's carrier is the projection of the original, *equal*, not
balanced or restored. Every invariance below is this one
equality read through 451's readouts. -/
theorem waveStep_toWoundTube (c2 : ℚ) (T : WoundWaveTube n) :
    (waveStep c2 T).toWoundTube = T.toWoundTube := rfl

/-- The winding register is invariant under the step, verbatim. -/
theorem waveStep_wind (c2 : ℚ) (T : WoundWaveTube n) :
    (waveStep c2 T).wind = T.wind := rfl

/-- The torsion is invariant under the step, verbatim. -/
theorem waveStep_torsion (c2 : ℚ) (T : WoundWaveTube n) :
    qcvTorsion (waveStep c2 T).toWoundTube = qcvTorsion T.toWoundTube := by
  rw [waveStep_toWoundTube]

/-- The tension is invariant under the step, verbatim — the wave
sector is a free sector; nothing couples back into the tension
(Chair 1, not decided here: the *decoupled* law is what is
seated). -/
theorem waveStep_tension (c2 : ℚ) (T : WoundWaveTube n) :
    qcvTension (waveStep c2 T).toWoundTube = qcvTension T.toWoundTube := by
  rw [waveStep_toWoundTube]

/-- The circulation is invariant under the step, verbatim. -/
theorem waveStep_circulation (c2 : ℚ) (T : WoundWaveTube n) :
    qcvCirculation (waveStep c2 T).toWoundTube
      = qcvCirculation T.toWoundTube := by
  rw [waveStep_toWoundTube]

/-- The vortex predicate has the same truth value after the
step: the quantization structure the winding carries is
untouched. -/
theorem waveStep_vortex (q c2 : ℚ) (T : WoundWaveTube n) :
    IsQuantumCartesianVortex q (waveStep c2 T).toWoundTube
      ↔ IsQuantumCartesianVortex q T.toWoundTube := by
  rw [waveStep_toWoundTube]

/-- The wound aggregate is invariant under the step, verbatim —
and it stays what 451 proved it is, a derived readout; the wave
register neither feeds it nor is identified with it. -/
theorem waveStep_aggregate (c2 : ℚ) (T : WoundWaveTube n) :
    woundAggregate (waveStep c2 T).toWoundTube
      = woundAggregate T.toWoundTube := by
  rw [waveStep_toWoundTube]

/-- **Verbatim invariance at every step.** The base projection
of the `k`-fold iterate of the step is the original base, for
every `k` — by induction on the one-step equality. -/
theorem waveStep_iterate_toWoundTube (c2 : ℚ) (T : WoundWaveTube n) (k : ℕ) :
    ((waveStep c2)^[k] T).toWoundTube = T.toWoundTube := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', waveStep_toWoundTube, ih]

/-- The winding register is invariant at every step. -/
theorem waveStep_iterate_wind (c2 : ℚ) (T : WoundWaveTube n) (k : ℕ) :
    ((waveStep c2)^[k] T).wind = T.wind := by
  have h := waveStep_iterate_toWoundTube c2 T k
  exact congrArg WoundTube.wind h

/-- The torsion is invariant at every step. -/
theorem waveStep_iterate_torsion (c2 : ℚ) (T : WoundWaveTube n) (k : ℕ) :
    qcvTorsion ((waveStep c2)^[k] T).toWoundTube
      = qcvTorsion T.toWoundTube := by
  rw [waveStep_iterate_toWoundTube]

/-- The tension is invariant at every step. -/
theorem waveStep_iterate_tension (c2 : ℚ) (T : WoundWaveTube n) (k : ℕ) :
    qcvTension ((waveStep c2)^[k] T).toWoundTube
      = qcvTension T.toWoundTube := by
  rw [waveStep_iterate_toWoundTube]

/-- The circulation is invariant at every step. -/
theorem waveStep_iterate_circulation (c2 : ℚ) (T : WoundWaveTube n) (k : ℕ) :
    qcvCirculation ((waveStep c2)^[k] T).toWoundTube
      = qcvCirculation T.toWoundTube := by
  rw [waveStep_iterate_toWoundTube]

/-- The wound aggregate is invariant at every step. -/
theorem waveStep_iterate_aggregate (c2 : ℚ) (T : WoundWaveTube n) (k : ℕ) :
    woundAggregate ((waveStep c2)^[k] T).toWoundTube
      = woundAggregate T.toWoundTube := by
  rw [waveStep_iterate_toWoundTube]

/-- **Extension of a base tube by a wave register.** The
extended tube carrying base `T₀` and fifth register `(u, v)` —
the exhibiting construction of the independence theorems: the
fiber over each base tube is inhabited by *every* register pair,
by construction of the structure. -/
def waveExtend (T₀ : WoundTube n) (u v : Fin n → ℚ) : WoundWaveTube n :=
  ⟨T₀, u, v⟩

/-- The extension's base is the base it extends. -/
theorem waveExtend_toWoundTube (T₀ : WoundTube n) (u v : Fin n → ℚ) :
    (waveExtend T₀ u v).toWoundTube = T₀ := rfl

/-- The extension's displacement is the register it was given. -/
theorem waveExtend_wu (T₀ : WoundTube n) (u v : Fin n → ℚ) :
    (waveExtend T₀ u v).wu = u := rfl

/-- The extension's velocity is the register it was given. -/
theorem waveExtend_wv (T₀ : WoundTube n) (u v : Fin n → ℚ) :
    (waveExtend T₀ u v).wv = v := rfl

/-- Every wound-wave tube is the extension of its own base by
its own register — the structure carries no hidden constraint
tying the fifth register to the four. -/
theorem waveExtend_eta (T : WoundWaveTube n) :
    waveExtend T.toWoundTube T.wu T.wv = T := rfl

/-- **Independence, the full fiber.** For every base tube and
every register pair, there is an extended tube with exactly that
base and exactly that fifth register: with the four held fixed,
the fifth ranges over its **whole** carrier — not a constrained
slice, not the graph of a function of the four. -/
theorem wave_fiber_full (T₀ : WoundTube n) (u v : Fin n → ℚ) :
    ∃ T : WoundWaveTube n,
      T.toWoundTube = T₀ ∧ T.wu = u ∧ T.wv = v :=
  ⟨waveExtend T₀ u v, rfl, rfl, rfl⟩

/-- **The spike**: the link function that is `h` at link `a` and
`0` at every other link. The exhibited localized disturbance of
the independence family here and of Brick 2's propagation
exhibits. -/
def waveSpike (a : Fin n) (h : ℚ) : Fin n → ℚ :=
  fun i => if i = a then h else 0

/-- The spike at its own link is its height. -/
theorem waveSpike_self (a : Fin n) (h : ℚ) : waveSpike a h a = h := by
  simp [waveSpike]

/-- The spike at any other link is zero. -/
theorem waveSpike_of_ne {a i : Fin n} (h : ℚ) (hi : i ≠ a) :
    waveSpike a h i = 0 := by
  simp [waveSpike, hi]

/-- **The spike family is injective in its height.** At any
fixed base and any fixed link, distinct heights give distinct
extended tubes — tubes that agree on all four old registers
(they share the base) and disagree on the fifth. The exhibited
family of the independence condition. -/
theorem waveExtend_spike_injective (a : Fin n) (T₀ : WoundTube n) :
    Function.Injective (fun h : ℚ => waveExtend T₀ (waveSpike a h) 0) := by
  intro h₁ h₂ he
  have hw := congrArg WoundWaveTube.wu he
  rw [waveExtend_wu, waveExtend_wu] at hw
  have hwa := congrFun hw a
  rwa [waveSpike_self, waveSpike_self] at hwa

/-- The spike family, pairwise: distinct heights at a fixed base
give distinct tubes over the **same** base. -/
theorem waveExtend_spike_ne (a : Fin n) (T₀ : WoundTube n)
    {h₁ h₂ : ℚ} (hh : h₁ ≠ h₂) :
    waveExtend T₀ (waveSpike a h₁) 0 ≠ waveExtend T₀ (waveSpike a h₂) 0 :=
  fun he => hh (waveExtend_spike_injective a T₀ he)

/-- **The costume disproof (K-QCV2-COSTUME, re-tested in the
build).** There is **no function of the four registers** that
computes the fifth register: any candidate function, evaluated
at one fixed base, would have to return both `(spike a 1, 0)` and
`(spike a 2, 0)` — the registers of two tubes over that same
base — and those differ. The fifth register is not a readout of
the tube wearing a field's name; the kill that fired against the
derived-profile candidate does not fire here, and this theorem is
the reason, proved rather than asserted. (An index `a : Fin n`
is required: on the empty ring there are no links and nothing to
disprove.) -/
theorem no_function_computes_wave (a : Fin n) :
    ¬ ∃ F : WoundTube n → (Fin n → ℚ) × (Fin n → ℚ),
      ∀ T : WoundWaveTube n, F T.toWoundTube = (T.wu, T.wv) := by
  rintro ⟨F, hF⟩
  have h1 := hF (waveExtend (⟨0, 0, 0, 0⟩ : WoundTube n) (waveSpike a 1) 0)
  have h2 := hF (waveExtend (⟨0, 0, 0, 0⟩ : WoundTube n) (waveSpike a 2) 0)
  rw [waveExtend_toWoundTube, waveExtend_wu, waveExtend_wv] at h1
  rw [waveExtend_toWoundTube, waveExtend_wu, waveExtend_wv] at h2
  have hsp : waveSpike a (1 : ℚ) = waveSpike a (2 : ℚ) :=
    (Prod.ext_iff.mp (h1.symm.trans h2)).1
  have hwa := congrFun hsp a
  rw [waveSpike_self, waveSpike_self] at hwa
  norm_num at hwa

/-- **The costume disproof, displacement half.** There is no
function of the four registers that computes even the
displacement `wu` alone. -/
theorem no_function_computes_wu (a : Fin n) :
    ¬ ∃ F : WoundTube n → (Fin n → ℚ),
      ∀ T : WoundWaveTube n, F T.toWoundTube = T.wu := by
  rintro ⟨F, hF⟩
  have h1 := hF (waveExtend (⟨0, 0, 0, 0⟩ : WoundTube n) (waveSpike a 1) 0)
  have h2 := hF (waveExtend (⟨0, 0, 0, 0⟩ : WoundTube n) (waveSpike a 2) 0)
  rw [waveExtend_toWoundTube, waveExtend_wu] at h1
  rw [waveExtend_toWoundTube, waveExtend_wu] at h2
  have hsp : waveSpike a (1 : ℚ) = waveSpike a (2 : ℚ) := h1.symm.trans h2
  have hwa := congrFun hsp a
  rw [waveSpike_self, waveSpike_self] at hwa
  norm_num at hwa

/-- **Boundary fence, `n = 1` (K-QCV2-TRIVIAL's named
exception).** On a one-link ring the Laplacian is identically
zero: the single link is its own two neighbours, so
`u − 2u + u = 0`. No wave exists on a one-link ring; the seat
says so as a theorem, on its face. -/
theorem waveLap_eq_zero_of_one (u : Fin 1 → ℚ) (i : Fin 1) :
    waveLap u i = 0 := by
  have h1 : finRotate 1 i = i := by
    rw [Fin.eq_zero (finRotate 1 i), Fin.eq_zero i]
  have h2 : (finRotate 1).symm i = i := by
    rw [Fin.eq_zero ((finRotate 1).symm i), Fin.eq_zero i]
  unfold waveLap
  rw [h1, h2]
  ring

/-- **Boundary fence, `c2 = 0` (K-QCV2-TRIVIAL's named
exception), velocity half.** At zero squared wave speed the
velocity is untouched by the step: the Laplacian term is off. -/
theorem waveStep_zero_wv (T : WoundWaveTube n) :
    (waveStep 0 T).wv = T.wv := by
  funext i
  rw [waveStep_wv_apply]
  simp

/-- **Boundary fence, `c2 = 0`, displacement half.** At zero
squared wave speed the displacement update at link `i` is
`wu i + wv i` — it reads **only link `i`'s own data**. That is
the decoupling the TRIVIAL kill guards against, exhibited at the
boundary exactly where the kill fires: with the coupling off
(`c2 = 0`), nothing travels, and the seat names it rather than
smoothing it. -/
theorem waveStep_zero_wu_apply (T : WoundWaveTube n) (i : Fin n) :
    (waveStep 0 T).wu i = T.wu i + T.wv i := by
  rw [waveStep_wu_apply]
  simp

/-- **Brick 1, assembled.** The fifth register is seated as
primitive data over the full fiber of every base tube; no
function of the four computes it; and the wave step preserves
the base tube — hence `wind` and every 451 readout on it —
verbatim, at every step. Independence and winding preservation,
the two conditions this brick carries; the dynamics condition is
Brick 2's. -/
theorem woundWaveSeat_verdict (a : Fin n) (c2 : ℚ) (T : WoundWaveTube n)
    (T₀ : WoundTube n) (u v : Fin n → ℚ) (k : ℕ) :
    (∃ S : WoundWaveTube n,
      S.toWoundTube = T₀ ∧ S.wu = u ∧ S.wv = v)
    ∧ (¬ ∃ F : WoundTube n → (Fin n → ℚ) × (Fin n → ℚ),
        ∀ S : WoundWaveTube n, F S.toWoundTube = (S.wu, S.wv))
    ∧ ((waveStep c2)^[k] T).toWoundTube = T.toWoundTube
    ∧ qcvTension ((waveStep c2)^[k] T).toWoundTube
        = qcvTension T.toWoundTube
    ∧ woundAggregate ((waveStep c2)^[k] T).toWoundTube
        = woundAggregate T.toWoundTube :=
  ⟨wave_fiber_full T₀ u v, no_function_computes_wave a,
    waveStep_iterate_toWoundTube c2 T k,
    waveStep_iterate_tension c2 T k,
    waveStep_iterate_aggregate c2 T k⟩

end ThetLogos
