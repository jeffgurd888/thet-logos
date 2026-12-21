/-
# GaugeChainSeatPin — the gauge-data seat on F1's chain (Seat G-1)

**Lane grade only — built in an isolated worktree, not integrated, not in
the census. NO CLAIM. Dials 1/4, moved 0.**

**Scope: ~/workspace/proactivity/gauge-data-seat-scope-DUALITY-2026-12-21.md
§4, brick G-1 (B-47 as amended 2026-12-21: gauge theory kept, built in
duality, the seat and the face with a thermal bridge; fired by Zero
2026-12-21 17:47 EST, "Fire the gauge line — G-1 through G-5").**

THE SEAT: gauge data on F1's finite chain — sites `Fin (n+1)`, links
`Fin n`, configurations `U : Fin n → G`, one group element per link, in
the exact idiom of F1 and the neighbour pins (no site object anywhere;
`n` links determine `n+1` sites). This brick is the DEFINITIONS brick of
the gauge line: the link data, the gauge action, the invariant
predicate. The faces are G-2 (Wilson) and G-3 (electric); the pairing
and the thermal bridge are G-4; the duality exam is G-5. Nothing in
this brick is a face, a pairing, or a duality statement.

THE GROUP (chair G-C1, default (a) adopted and named here on Zero's
silence at firing): `G` is an abstract group for the general bricks
G-1…G-4; the exam (G-5) is taken at `ZMod N`. No finiteness is needed
at this brick; nothing here assumes `G` abelian, finite, or nontrivial.

ENDPOINT CONVENTION (fixed on this brick's face, per scope §2): link
`i : Fin n` runs from site `Fin.castSucc i` to site `Fin.succ i`, and a
gauge transformation `g : Fin (n+1) → G` acts by
`U i ↦ g (succ i) * U i * (g (castSucc i))⁻¹` — the standard convention
of the DG campaign's seats, transported to the chain.

WHAT THIS BRICK PROVES:
  1. the action is a group action: the constant-1 transformation acts
     trivially (`gaugeAct_one_apply`), and composition is pointwise
     multiplication (`gaugeAct_comp`);
  2. constant gauge transformations act by linkwise conjugation
     (`gaugeAct_const`);
  3. the trivial configuration's stabiliser is read off EXACTLY
     (`gaugeAct_oneConfig_eq_one_iff`): `g` fixes the all-ones
     configuration iff `g` takes the same value at the two ends of
     every link;
  4. the action genuinely MOVES configurations
     (`gaugeAct_oneConfig_ne_of`): any `g` whose values differ across
     some link moves the all-ones configuration. This is the witness
     against the brick's pre-registered kill.

PRE-REGISTERED KILL — **K-GAUGE-TRIVIAL-ACTION**: if the action as
defined moves no configuration (e.g. the endpoint convention collapses
it to the identity on links), the seat is a relabelling, not a gauge
seat, and the brick closes as a kill. **VERDICT: DOES NOT FIRE.** The
action is not the identity: by (4), whenever a gauge transformation
takes different values at the two ends of some link — possible at
every `n ≥ 1` as soon as `G` has two elements to name — the all-ones
configuration is moved, and by (3) the transformations that do fix it
are exactly the linkwise-locally-constant ones, a proper, exactly
characterised subgroup, not the whole group. (At a one-element `G`
nothing can move, because there is nothing to move to; that is the
group being trivial, not the convention collapsing — the convention's
content is (3)+(4), which are group-agnostic.) The interior of a
configuration transforms by conjugation-cancellation at shared sites;
that cancellation is the Wilson face's theorem (G-2), not this brick's.

CHAIRS / DEFAULTS NAMED ON THE FACE (Zero fired the line without
ruling G-C1…G-C7 individually; the scope's defaults govern):
- G-C1 default (a): abstract `G` here; `ZMod N` at the exam.
- G-C2 default (a): open path; no closed carrier is built anywhere in
  this line (B-15, B-46 stand).
- B-6: this seat is built TO the root adjoint pair's grammar only; it
  is not a seat of the root pair, and nothing here identifies it as one.
- B-7: NO face assignment (identity/generation) is made or assumed
  anywhere in this brick; both faces, when they come, are named
  neutrally until the exam earns an assignment.
- B-45 fence: electric flux at this line is link-dual data, not a
  momentum; nothing here states or implies a conjugate pair.

STANDS ON: F1 `FluxTubeLinearSeatPin` (the carrier idiom), the DG
campaign's `LatticeGauge` / `GaugeFiniteSeatPin` (the gauge-action
convention and orbit precedent — cited, not re-proved; this seat is on
the TST line's chain, not the DG lattice). K-TST-STRING STAYS ARMED,
inherited, not discharged. "Yang–Mills", physical units, and continuum
language appear nowhere in this brick.
-/

import Mathlib.Tactic

namespace ThetLogos.GaugeChainSeatPin

variable {G : Type*} [Group G] {n : ℕ}

/-- The gauge action on a chain configuration. Link `i` runs from site
`Fin.castSucc i` to site `Fin.succ i`; a gauge transformation
`g : Fin (n+1) → G` sends `U i` to `g (succ i) * U i * (g (castSucc i))⁻¹`.
Endpoint convention fixed on this brick's face (scope §2). -/
def gaugeAct (g : Fin (n + 1) → G) (U : Fin n → G) : Fin n → G :=
  fun i => g i.succ * U i * (g i.castSucc)⁻¹

/-- A quantity `f` of a configuration is gauge-invariant when the gauge
action cannot move it. The invariant predicate of the seat, named here
per scope §4 (G-1). -/
def IsGaugeInvariant {α : Type*} (f : (Fin n → G) → α) : Prop :=
  ∀ (g : Fin (n + 1) → G) (U : Fin n → G), f (gaugeAct g U) = f U

@[simp] theorem gaugeAct_apply (g : Fin (n + 1) → G) (U : Fin n → G) (i : Fin n) :
    gaugeAct g U i = g i.succ * U i * (g i.castSucc)⁻¹ := rfl

/-- The constant-1 gauge transformation acts trivially. -/
@[simp] theorem gaugeAct_one_apply (U : Fin n → G) :
    gaugeAct (fun _ => (1 : G)) U = U := by
  funext i
  simp [gaugeAct]

/-- Composition of gauge transformations is pointwise multiplication:
the action is a group action. -/
theorem gaugeAct_comp (g h : Fin (n + 1) → G) (U : Fin n → G) :
    gaugeAct g (gaugeAct h U) = gaugeAct (g * h) U := by
  funext i
  simp only [gaugeAct_apply, Pi.mul_apply, mul_inv_rev]
  group

/-- Cancellation form of the group action: acting by `g⁻¹` undoes `g`. -/
theorem gaugeAct_inv_cancel (g : Fin (n + 1) → G) (U : Fin n → G) :
    gaugeAct g⁻¹ (gaugeAct g U) = U := by
  rw [gaugeAct_comp, inv_mul_cancel]
  exact gaugeAct_one_apply U

/-- A constant gauge transformation acts by linkwise conjugation. -/
theorem gaugeAct_const (c : G) (U : Fin n → G) (i : Fin n) :
    gaugeAct (fun _ => c) U i = c * U i * c⁻¹ := by
  simp [gaugeAct]

/-- The action on the trivial (all-ones) configuration, computed. -/
theorem gaugeAct_oneConfig (g : Fin (n + 1) → G) (i : Fin n) :
    gaugeAct g (fun _ => (1 : G)) i = g i.succ * (g i.castSucc)⁻¹ := by
  simp [gaugeAct]

/-- The trivial configuration's stabiliser, read off exactly: `g` fixes
the all-ones configuration iff `g` takes the same value at the two ends
of every link. -/
theorem gaugeAct_oneConfig_eq_one_iff (g : Fin (n + 1) → G) :
    gaugeAct g (fun _ => (1 : G)) = (fun _ => (1 : G)) ↔
      ∀ i : Fin n, g i.succ = g i.castSucc := by
  constructor
  · intro h i
    have hi := congrFun h i
    rw [gaugeAct_oneConfig] at hi
    simpa [mul_inv_eq_one] using hi
  · intro h
    funext i
    rw [gaugeAct_oneConfig, h i, mul_inv_cancel]

/-- The anti-kill witness: a gauge transformation whose values differ
across some link moves the all-ones configuration. The action is not a
relabelling — K-GAUGE-TRIVIAL-ACTION does not fire. -/
theorem gaugeAct_oneConfig_ne_of (g : Fin (n + 1) → G)
    (h : ∃ i : Fin n, g i.succ ≠ g i.castSucc) :
    gaugeAct g (fun _ => (1 : G)) ≠ (fun _ => (1 : G)) := by
  intro hEq
  rw [gaugeAct_oneConfig_eq_one_iff] at hEq
  obtain ⟨i, hi⟩ := h
  exact hi (hEq i)

/-- The seat, packaged: the gauge action is a group action (identity
and composition), constant transformations conjugate linkwise, the
trivial configuration's stabiliser is exactly the linkwise-locally-
constant transformations, and the action moves configurations whenever
a transformation varies across a link. -/
theorem gaugeChainSeat {n : ℕ} :
    (∀ (U : Fin n → G), gaugeAct (fun _ => (1 : G)) U = U) ∧
    (∀ (g h : Fin (n + 1) → G) (U : Fin n → G),
      gaugeAct g (gaugeAct h U) = gaugeAct (g * h) U) ∧
    (∀ (c : G) (U : Fin n → G) (i : Fin n),
      gaugeAct (fun _ => c) U i = c * U i * c⁻¹) ∧
    (∀ g : Fin (n + 1) → G,
      (gaugeAct g (fun _ => (1 : G)) = (fun _ => (1 : G))) ↔
        ∀ i : Fin n, g i.succ = g i.castSucc) ∧
    (∀ g : Fin (n + 1) → G, (∃ i : Fin n, g i.succ ≠ g i.castSucc) →
      gaugeAct g (fun _ => (1 : G)) ≠ (fun _ => (1 : G))) :=
  ⟨fun U => gaugeAct_one_apply U, fun g h U => gaugeAct_comp g h U,
   fun c U i => gaugeAct_const c U i,
   fun g => gaugeAct_oneConfig_eq_one_iff g,
   fun g h => gaugeAct_oneConfig_ne_of g h⟩

end ThetLogos.GaugeChainSeatPin
