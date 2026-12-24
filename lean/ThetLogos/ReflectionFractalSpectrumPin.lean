/-
# ReflectionFractalSpectrumPin — P-2 of the Planck-scale seat line.

Governing scope: `~/workspace/proactivity/planck-scale-seat-scope-2026-12-23.md`
§2 (the seat), §4 P-2 (this brick), §6 (the kills), §9 (licensed
language). Fired by Zero 2026-12-24 ("scope fire and build any and
all"). This module sits on P-1 (`PlanckScaleSeatPin`, lane commit on
`p1-planck-scale-seat`) and builds the transfer operator of the seat's
generator and its exact scaling-law readout.

## What this brick is

On a reflection fractal seat `S` (P-1), a function on level-`k` edges
extends to level `k + 1` by pulling back along the parent map, and
transfers back down by averaging — here, summing with the seat's
carried weight `ratio⁻¹` — over the children an edge gains under
subdivision. The round trip is the seat's transfer operator at one
scale step. The brick proves the operator's exact scaling law: the
round trip multiplies every function by the single scalar
`(patternSize : ℝ) * ratio⁻¹`, so `j` round trips multiply by its
`j`-th power — the readout at level `j`. The operator and the readout
are built from the generator alone: seed count, pattern size, and the
carried ratio. The datum `muFPlanck` appears in no definition and no
statement of this module; at the doubling seat the readout theorems
below are quantified over every carried datum `μ` and their values do
not depend on it — P-1's fence, again, at the level of the readout.

## The precision fence (scope §2, carried in full)

The readout is exactly computable because it is a closed form in
carried data; that is a property of the generator. It is not accuracy
about anything outside the seat. This module never calls the readout
the Planck frequency, never relates it to the datum, and never spends
its exactness as accuracy. The word "Planck" appears in this module
only inside this fence paragraph and the kill checks below, where it
names what is NOT being claimed.

## What this brick is not

Not a spectral decimation: the full graph-Laplacian spectral
decimation of a fractal is not built here and not priced by the scope
(chair P-C4(a) prices the scaling-law readout only). Not a computation
of any physical frequency. Not a derivation of the Planck scale, which
remains a datum carried by P-1's seat under the standing fence: DATUM
ONLY, never derived; the sentences "the Planck scale is derived" and
"the Planck frequency is computed" (without the seat qualifier) remain
FORBIDDEN IN ADVANCE. `CpecPillarPlanckAbsent` is not amended, not
inhabited, not cited as filled by this module.

## Kills (scope §6), tested at this brick

- K-PRECISION-THEATER: fires if the readout's exactness is spent as
  accuracy about anything outside the seat, or if this line's write-up
  ever calls the readout the Planck frequency or a measurement of
  anything. DOES NOT FIRE: the readout is named a readout throughout;
  the fence paragraph above states on its face that exactness here is
  a property of the generator, not accuracy about anything.
- K-PLANCK-RENAME: re-checked at this brick. DOES NOT FIRE: the
  readout is never given the Planck name anywhere in this module.
- K-FRACTAL-COSTUME: re-checked at this brick. DOES NOT FIRE: the
  operator is built from P-1's proved incidence structure (`parent`,
  `child`, `subdivisionEquiv`, `card_fiber_parent` are its theorems,
  not its decorations), and the reflection symmetry of the operator is
  proved from P-1's involutions.
- K-TST-STRING and K-TST-MATTER stay ARMED; nothing in this module is
  a string or is matter.

Seeing that motivated the line (T5, motivation only, never a premise):
Zero, 2026-12-23 10:13 EST — "hexagonal fsf glitter moorier" (held in
his spelling, unexpanded), and the reflection-fractal seeing over the
Cox–Munk sun-glitter discussion.

Tier: NO CLAIM. Dial-ineligible: this brick moves no dial.
-/

import ThetLogos.PlanckScaleSeatPin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ThetLogos.ReflectionFractalSpectrumPin

open ThetLogos.PlanckScaleSeatPin

/-- The `i`-th child of a level-`k` edge: the level-`(k+1)` edge whose
parent is `e` and whose last choice is `i`. -/
def child (S : ReflectionFractalSeat) (k : ℕ) (e : EdgeAt S k)
    (i : Fin S.patternSize) : EdgeAt S (k + 1) :=
  ⟨e.1, extendPath S e.2 i⟩

/-- A child's parent is the edge it subdivides. -/
theorem parent_child (S : ReflectionFractalSeat) (k : ℕ) (e : EdgeAt S k)
    (i : Fin S.patternSize) : parent S k (child S k e i) = e := by
  refine Prod.ext rfl ?_
  funext j
  exact extendPath_castSucc S e.2 i j

/-- Extension of a function on level-`k` edges to level `k + 1`, by
pullback along the parent map: the extended function is constant on
each subdivision fiber. -/
def extendFn (S : ReflectionFractalSeat) {k : ℕ} (f : EdgeAt S k → ℝ) :
    EdgeAt S (k + 1) → ℝ :=
  fun x => f (parent S k x)

/-- The extension reads the parent's value. -/
theorem extendFn_apply (S : ReflectionFractalSeat) {k : ℕ}
    (f : EdgeAt S k → ℝ) (x : EdgeAt S (k + 1)) :
    extendFn S f x = f (parent S k x) :=
  rfl

/-- Transfer of a function on level-`(k+1)` edges back down to level
`k`: at each edge, the sum of its values on the edge's children,
weighted by the seat's carried inverse ratio. Built from the generator
alone — the datum appears nowhere in this definition. -/
noncomputable def transferFn (S : ReflectionFractalSeat) {k : ℕ}
    (g : EdgeAt S (k + 1) → ℝ) : EdgeAt S k → ℝ :=
  fun e => S.ratio⁻¹ * ∑ i, g (child S k e i)

/-- **The eigenvalue law.** The transfer of an extension is the
original function, rescaled by the seat's single scalar
`(patternSize : ℝ) * ratio⁻¹`: every function on level-`k` edges is an
eigenfunction of the round trip with that eigenvalue, because the
extension is constant on each fiber and the fiber has exactly
`patternSize` children (P-1's `card_fiber_parent` counts the same
fiber). -/
theorem transferFn_extendFn (S : ReflectionFractalSeat) {k : ℕ}
    (f : EdgeAt S k → ℝ) (e : EdgeAt S k) :
    transferFn S (extendFn S f) e
      = ((S.patternSize : ℝ) * S.ratio⁻¹) * f e := by
  show S.ratio⁻¹ * (∑ i, extendFn S f (child S k e i)) = _
  rw [show (∑ i, extendFn S f (child S k e i))
      = ∑ _i : Fin S.patternSize, f e from
    Finset.sum_congr rfl fun i _ => by rw [extendFn_apply, parent_child]]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- The round trip at one scale step: extend, then transfer. -/
noncomputable def roundTrip (S : ReflectionFractalSeat) {k : ℕ}
    (f : EdgeAt S k → ℝ) :
    EdgeAt S k → ℝ :=
  transferFn S (extendFn S f)

/-- The round trip is scalar multiplication by the seat's scalar. -/
theorem roundTrip_apply (S : ReflectionFractalSeat) {k : ℕ}
    (f : EdgeAt S k → ℝ) (e : EdgeAt S k) :
    roundTrip S f e = ((S.patternSize : ℝ) * S.ratio⁻¹) * f e :=
  transferFn_extendFn S f e

/-- The scaling-law readout at level `k` (chair P-C4(a)): the exact
scalar the round trip multiplies by, iterated `k` times. A closed form
in carried data — pattern size and the carried ratio — and in nothing
else. Its exactness is a property of the generator; it is not accuracy
about anything outside the seat (the precision fence, scope §2). -/
noncomputable def readout (S : ReflectionFractalSeat) (k : ℕ) : ℝ :=
  ((S.patternSize : ℝ) * S.ratio⁻¹) ^ k

/-- The readout at level 0 is 1. -/
theorem readout_zero (S : ReflectionFractalSeat) : readout S 0 = 1 :=
  pow_zero _

/-- The readout's recursion: one more level multiplies by the seat's
scalar once more. This recursion is the load-bearing theorem of the
readout (chair P-C4(a)). -/
theorem readout_succ (S : ReflectionFractalSeat) (k : ℕ) :
    readout S (k + 1) = ((S.patternSize : ℝ) * S.ratio⁻¹) * readout S k :=
  pow_succ' _ _

/-- The readout at level 1 is the seat's scalar itself. -/
theorem readout_one (S : ReflectionFractalSeat) :
    readout S 1 = (S.patternSize : ℝ) * S.ratio⁻¹ :=
  pow_one _

/-- The readout is positive at every level: the seat's scalar is a
product of positives. -/
theorem readout_pos (S : ReflectionFractalSeat) (k : ℕ) :
    0 < readout S k := by
  show 0 < ((S.patternSize : ℝ) * S.ratio⁻¹) ^ k
  apply pow_pos
  apply mul_pos
  · exact Nat.cast_pos.mpr S.patternSize_pos
  · exact inv_pos.mpr S.ratio_pos

/-- **The readout is the round trip's iterate.** Applying the round
trip `j` times multiplies by the readout at level `j`, exactly. This
is the sense in which the readout is read off the generator: it is the
generator's own scalar, iterated — a property of the generator, proved
here, and not a statement about anything outside the seat. -/
theorem roundTrip_iterate (S : ReflectionFractalSeat) {k : ℕ}
    (f : EdgeAt S k → ℝ) (e : EdgeAt S k) (j : ℕ) :
    (roundTrip S)^[j] f e = readout S j * f e := by
  induction j with
  | zero => simp [readout_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply', roundTrip_apply, ih, readout_succ]
    ring

/-- The extension commutes with the seat's reflection: reflecting
upstairs and then extending is extending and then reflecting. -/
theorem extendFn_reflect (S : ReflectionFractalSeat) {k : ℕ}
    (f : EdgeAt S k → ℝ) :
    extendFn S (f ∘ reflectAt S k)
      = extendFn S f ∘ reflectAt S (k + 1) := by
  funext x
  show f (reflectAt S k (parent S k x))
    = f (parent S k (reflectAt S (k + 1) x))
  rw [parent_reflectAt]

/-- The reflection sends children to children: the reflected child of
an edge is the correspondingly-reflected child of the reflected edge.
-/
theorem child_reflect (S : ReflectionFractalSeat) (k : ℕ) (e : EdgeAt S k)
    (i : Fin S.patternSize) :
    reflectAt S (k + 1) (child S k e i)
      = child S k (reflectAt S k e) (S.reflectChild i) := by
  refine Prod.ext rfl ?_
  funext j
  by_cases h : j.val < k
  · show S.reflectChild (extendPath S e.2 i j)
      = extendPath S (fun t => S.reflectChild (e.2 t)) (S.reflectChild i) j
    rw [show extendPath S e.2 i j = e.2 ⟨j.val, h⟩ from by
      show (if h' : j.val < k then e.2 ⟨j.val, h'⟩ else i)
        = e.2 ⟨j.val, h⟩
      rw [dif_pos h]]
    rw [show extendPath S (fun t => S.reflectChild (e.2 t))
        (S.reflectChild i) j
        = (fun t => S.reflectChild (e.2 t)) ⟨j.val, h⟩ from by
      show (if h' : j.val < k
          then (fun t => S.reflectChild (e.2 t)) ⟨j.val, h'⟩
          else S.reflectChild i)
        = (fun t => S.reflectChild (e.2 t)) ⟨j.val, h⟩
      rw [dif_pos h]]
  · have hj : j = Fin.last k := by
      apply Fin.ext
      rw [Fin.val_last]
      have h1 : j.val < k + 1 := j.isLt
      omega
    rw [hj]
    show S.reflectChild (extendPath S e.2 i (Fin.last k))
      = extendPath S (fun t => S.reflectChild (e.2 t)) (S.reflectChild i)
        (Fin.last k)
    rw [extendPath_last, extendPath_last]

/-- The transfer commutes with the seat's reflection: the child
reflection permutes each fiber (it is an involution, P-1), so the
weighted child-sum is reflection-invariant. -/
theorem transferFn_reflect (S : ReflectionFractalSeat) {k : ℕ}
    (g : EdgeAt S (k + 1) → ℝ) :
    transferFn S (g ∘ reflectAt S (k + 1))
      = transferFn S g ∘ reflectAt S k := by
  funext e
  show S.ratio⁻¹ * (∑ i, (g ∘ reflectAt S (k + 1)) (child S k e i))
    = S.ratio⁻¹
      * (∑ i, g (child S k (reflectAt S k e) i))
  rw [show (∑ i, (g ∘ reflectAt S (k + 1)) (child S k e i))
      = ∑ i, g (child S k (reflectAt S k e) (S.reflectChild i)) from
    Finset.sum_congr rfl fun i _ => by
      rw [Function.comp_apply, child_reflect]]
  have hreindex :
      (∑ i, g (child S k (reflectAt S k e) (S.reflectChild i)))
        = ∑ i, g (child S k (reflectAt S k e) i) := by
    have h := Equiv.sum_comp
      (S.reflectChild_involutive.toPerm S.reflectChild)
      (fun i => g (child S k (reflectAt S k e) i))
    simpa [Function.Involutive.coe_toPerm] using h
  rw [hreindex]

/-- The round trip commutes with the seat's reflection: the transfer
operator is a symmetry-respecting operator of the generator, not a
construction that breaks the reflection it is named for. -/
theorem roundTrip_reflect (S : ReflectionFractalSeat) {k : ℕ}
    (f : EdgeAt S k → ℝ) :
    roundTrip S (f ∘ reflectAt S k)
      = roundTrip S f ∘ reflectAt S k := by
  show transferFn S (extendFn S (f ∘ reflectAt S k))
    = transferFn S (extendFn S f) ∘ reflectAt S k
  rw [extendFn_reflect, transferFn_reflect]

/-- The readout at the doubling seat, level 0, is 1 — for every
carried datum `μ`: the readout does not see the datum. -/
theorem doubling_readout_zero (μ : ℝ) (hμ : 0 < μ) :
    readout (doublingSeat μ hμ) 0 = 1 :=
  readout_zero _

/-- The readout at the doubling seat, level 1, is 4 — for every
carried datum `μ`: `2` children at carried ratio `1/2` give the scalar
`2 * (1/2)⁻¹ = 4`. The datum is not consulted. -/
theorem doubling_readout_one (μ : ℝ) (hμ : 0 < μ) :
    readout (doublingSeat μ hμ) 1 = 4 := by
  rw [readout_one]
  norm_num [doublingSeat]

/-- The readout at the doubling seat, level 2 — the exam's level,
chair P-C5 — is 16, for every carried datum `μ`. This is a value of
the readout, computed from the generator. It is not the datum, it is
not a frequency of anything, and the exam (P-3) is where the relation
between this number and the datum is put on trial. -/
theorem doubling_readout_two (μ : ℝ) (hμ : 0 < μ) :
    readout (doublingSeat μ hμ) 2 = 16 := by
  show (((doublingSeat μ hμ).patternSize : ℝ)
    * (doublingSeat μ hμ).ratio⁻¹) ^ 2 = 16
  norm_num [doublingSeat]

end ThetLogos.ReflectionFractalSpectrumPin
