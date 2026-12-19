import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic

/-!
# ThetLogos.RadialArrangementSeatPin

**Seat R1 of the radial engine chain — the arrangement.**

Zero's seeing, 2026-12-18 19:09–19:15 EST, and his governing
order, verbatim: "scope that cause it better than mine but
everything but combotronics. dual linked adjointed is in my minds
eye is like a radial engine of balance and torsion". Scoped in
`seeing-scope-dual-linked-adjointed-radial-engine-2026-12-18.md`;
chairs ruled and build authorized by Zero 2026-12-18 19:26 EST.
Combotronics is excluded by his carve-out and appears nowhere in
this chain.

Zero's definitions, in force for the whole chain:

* **Member:** an indexed algebraic component of the radial
  system, not a physical engine part.
* **Crank:** one shared cyclic phase parameter governing all
  members. No privileged driver.
* **Link:** an adjoint involution pairing opposite members,
  with the appropriate orientation reversal.

This seat (R1) carries only the arrangement: a finite family of
members indexed by `ZMod (2 * m)` — the general even case
`n = 2 * m`, with `n = 4` (`m = 2`) as the canonical first
witness, per Zero's ruling that the architecture is general
even `n` and `4` is a witness, not the law. On the indices sit:

* the **crank**: the single phase law `radAdvance`, advancing
  every member's phase by one step, stated once for all members
  — there is no member-indexed family of rules, hence no member
  whose rule differs, hence no driver (the no-privileged-member
  theorem `radShiftBy_transitive` and the uniformity of the law
  are the seat's answer to the pre-registered kill K-R4);
* the **opposite-member map** `radOpp i = i + m`, Zero's
  `σ(i) = i + n/2 (mod n)`: proved involutive (`σ² = id`,
  Zero's stated requirement) and fixed-point-free for `m ≥ 1`
  — the pairing R2 will hang its link on.

**The pre-registered kill, and how this seat answers it:**

* **K-R4** (the arrangement cannot be seated without a
  privileged member — every finite version smuggles in a
  driver): the seat answers K-R4 by construction and theorem.
  The crank is a law, not a member: `radAdvance` is one formula
  for all indices, its iterates obey the cyclic group law
  (`radShiftBy_add`), the whole arrangement returns to itself
  after `2 * m` steps (`radAdvance_period`), and any member is
  reachable from any other by a crank displacement
  (`radShiftBy_transitive`) — a displacement is a phase, not a
  member, so "which member drives" is not a question this seat
  can ask. K-R4 does not fire.

**Fence.** Finite mathematics only: a finite family under a
cyclic phase law with an opposite-member involution. This seat
is not evidence about real engines, real cranks, or any
physical system. The engine gets to prove what it is; it does
not get to decide what it means physically (Zero, 2026-12-18).
NO CLAIM; dials 1/4.
-/

namespace ThetLogos

/-- The opposite-member map of the radial arrangement: Zero's
`σ(i) = i + n/2 (mod n)` at `n = 2 * m`, i.e. `σ(i) = i + m`
in `ZMod (2 * m)`. -/
def radOpp {m : ℕ} (i : ZMod (2 * m)) : ZMod (2 * m) :=
  i + (m : ZMod (2 * m))

/-- `σ` is involutive: `σ (σ i) = i`. Zero's stated requirement
`σ²(i) = i`, proved for every even `n = 2 * m`. -/
theorem radOpp_involutive {m : ℕ} :
    Function.Involutive (radOpp (m := m)) := by
  intro i
  unfold radOpp
  rw [add_assoc]
  have h : (m : ZMod (2 * m)) + (m : ZMod (2 * m)) = 0 := by
    rw [← Nat.cast_add]
    have : m + m = 2 * m := (two_mul m).symm
    rw [this]
    exact ZMod.natCast_self (2 * m)
  rw [h, add_zero]

/-- `σ` has no fixed point when `m ≥ 1`: no member is its own
opposite. (At `m = 0` the ring collapses and the statement is
not claimed.) -/
theorem radOpp_ne_self {m : ℕ} (hm : 0 < m) (i : ZMod (2 * m)) :
    radOpp i ≠ i := by
  intro h
  unfold radOpp at h
  have hm0 : (m : ZMod (2 * m)) = 0 := by
    have := congrArg (fun j => j - i) h
    simpa using this
  rw [ZMod.natCast_eq_zero_iff] at hm0
  have hle : 2 * m ≤ m := Nat.le_of_dvd hm hm0
  omega

/-- One crank step: the configuration `x` read with every
member's phase advanced by one. One formula for all members —
the crank is a law, not a member. -/
def radAdvance {m : ℕ} {S : Type*} (x : ZMod (2 * m) → S) :
    ZMod (2 * m) → S :=
  fun i => x (i + 1)

/-- Crank displacement by an arbitrary phase `d`: the
configuration read with every phase advanced by `d`. -/
def radShiftBy {m : ℕ} {S : Type*} (d : ZMod (2 * m))
    (x : ZMod (2 * m) → S) : ZMod (2 * m) → S :=
  fun i => x (i + d)

/-- Zero displacement is no displacement. -/
theorem radShiftBy_zero {m : ℕ} {S : Type*} (x : ZMod (2 * m) → S) :
    radShiftBy 0 x = x := by
  funext i
  simp [radShiftBy]

/-- Crank displacements compose by adding phases: the crank
action is the cyclic group law, one law for every member. -/
theorem radShiftBy_add {m : ℕ} {S : Type*} (a b : ZMod (2 * m))
    (x : ZMod (2 * m) → S) :
    radShiftBy (a + b) x = radShiftBy a (radShiftBy b x) := by
  funext i
  simp [radShiftBy, add_assoc]

/-- One crank step is displacement by `1`. -/
theorem radAdvance_eq_shiftBy_one {m : ℕ} {S : Type*}
    (x : ZMod (2 * m) → S) :
    radAdvance x = radShiftBy 1 x := rfl

/-- The `k`-th iterate of the crank advances every phase by
exactly `k`. -/
theorem radAdvance_iterate {m : ℕ} {S : Type*}
    (x : ZMod (2 * m) → S) (k : ℕ) (i : ZMod (2 * m)) :
    (radAdvance^[k] x) i = x (i + (k : ZMod (2 * m))) := by
  induction k generalizing x i with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      show radAdvance^[k] x (i + 1) = x (i + ↑(k + 1))
      rw [ih]
      congr 1
      rw [Nat.cast_succ, add_assoc,
        add_comm (1 : ZMod (2 * m)) (k : ZMod (2 * m))]

/-- The crank's period is the full ring: after `2 * m` steps
the arrangement is exactly itself. -/
theorem radAdvance_period {m : ℕ} {S : Type*}
    (x : ZMod (2 * m) → S) :
    radAdvance^[2 * m] x = x := by
  funext i
  rw [radAdvance_iterate]
  have h : ((2 * m : ℕ) : ZMod (2 * m)) = 0 := ZMod.natCast_self (2 * m)
  rw [h, add_zero]

/-- No privileged member: any member is reachable from any
other by a crank displacement. The displacement is a phase of
the shared law, not a driving member — the seat has no driver
for K-R4 to find. -/
theorem radShiftBy_transitive {m : ℕ} (i j : ZMod (2 * m)) :
    ∃ d : ZMod (2 * m), i + d = j :=
  ⟨j - i, by rw [add_sub_cancel]⟩

/-- The opposite member is the half-period displacement: `σ`
is the crank turned halfway, `i + m`. -/
theorem radOpp_eq_shiftBy {m : ℕ} {S : Type*} (x : ZMod (2 * m) → S)
    (i : ZMod (2 * m)) :
    x (radOpp i) = radShiftBy (m : ZMod (2 * m)) x i := rfl

/-- Canonical witness, `n = 4` (`m = 2`): the opposite map is
`i ↦ i + 2`, computed on the nose. -/
theorem rad_witness4_opp (i : ZMod 4) :
    radOpp (m := 2) i = i + 2 := by
  unfold radOpp
  norm_num

/-- Canonical witness, `n = 4`: `σ² = id` on every member,
checked member by member. -/
theorem rad_witness4_opp_involutive (i : ZMod 4) :
    radOpp (m := 2) (radOpp (m := 2) i) = i :=
  radOpp_involutive (m := 2) i

/-- Canonical witness, `n = 4`: no member is its own
opposite, checked member by member. -/
theorem rad_witness4_opp_ne_self (i : ZMod 4) :
    radOpp (m := 2) i ≠ i :=
  radOpp_ne_self (m := 2) (by norm_num) i

end ThetLogos
