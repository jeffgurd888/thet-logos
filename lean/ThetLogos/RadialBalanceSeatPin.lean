import ThetLogos.RadialArrangementSeatPin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic

/-!
# ThetLogos.RadialBalanceSeatPin

**Seat R2 of the radial engine chain — dual linkage and
balance.** Built on R1 (`RadialArrangementSeatPin`): members
indexed by `ZMod (2 * m)`, opposite-member map `radOpp`
(Zero's `σ(i) = i + n/2 (mod n)`), general even `n = 2 * m`
with `n = 4` as canonical witness.

**Zero's correction, load-bearing, quoted on this seat's
face (2026-12-18 19:26 EST):** "Adjoint pairing must actually
produce balance. We cannot assume that adjointness alone means
cancellation. An operator and its adjoint do not generally sum
to zero. R2 must establish the additional structural condition
that makes the opposing contributions cancel. That is exactly
where the engine either earns its name or fails."

This seat is built to that correction. Contributions live in
`ℤ × ℤ`; a **link** is an additive involution
`A : (ℤ × ℤ) →+ (ℤ × ℤ)` (the adjoint transport across the
center), and a configuration `v` is **adjoint-paired** when
`v (σ i) = A (v i)` for every member `i`. The **resultant** is
the sum of all contributions at the center; the engine is
balanced iff the resultant is `0`. The seat proves:

* **Adjointness alone gives only invariance**
  (`radResultant_adjoint_apply`): if `v` is adjoint-paired,
  the resultant is `A`-invariant, `A R = R`. Nothing cancels
  yet — exactly Zero's point.
* **The additional structural condition is orientation
  reversal** (`radOrientRev`: `A x = -x` for all `x` — the
  dual's contribution, transported back across the center,
  arrives negated). With pairing **and** orientation reversal,
  balance is a theorem (`radBalance`): `R = A R = -R`, so
  `R = 0`.
* **The condition is exactly the missing piece, not a
  decoration** (`radBalance_forall_iff`): balance follows
  from adjoint pairing for *every* configuration **iff** `A`
  is orientation-reversing. The forward direction
  (`radOrientRev_of_balance_universal`) is proved off a
  configuration supported on a single pair: its resultant is
  `x + A x`, and universal balance forces `A x = -x`.
* **The counterweight** (`rad_counterweight`): the swap
  involution `A₀ (a, b) = (b, a)` — a genuine additive
  involution, adjoint in every formal sense — with an
  explicitly paired configuration on `ZMod (2 * 2)` whose resultant
  is `(2, 2) ≠ 0`. Adjoint pairing holds; orientation
  reversal fails (`A₀ (1, 0) = (0, 1) ≠ -(1, 0)`); balance
  fails with a computed value. Pairing without the condition
  does not cancel.
* **The broken-linkage exhibit** (`rad_brokenLinkage`): with
  orientation reversal in force (`A = -id`), a configuration
  on `ZMod (2 * 2)` paired everywhere except one pair, whose
  resultant is the computed leftover `(0, 1) ≠ 0`, and which
  is proved **not** paired — one broken link costs exactly
  its un-answered contribution. (The scope's R2-2.)

The scope's R2-3 (does balance force the pairing?) is answered
in the strengthened necessity form above: what balance-for-all
forces is the *condition on the link*, which is the sharper
statement — it says which links can ever balance, not merely
that this configuration does.

**The pre-registered kill, and how this seat answers it:**

* **K-R1** (the resultant vanishes for every arrangement,
  paired or not — balance is automatic and "adjointed"
  carries nothing): does not fire. The counterweight is an
  arrangement — same members, same phases — with adjoint
  pairing and a *nonzero* resultant, and the broken-linkage
  exhibit is an unpaired arrangement with a nonzero
  resultant. Balance is not automatic on this seat; it is
  forced exactly by pairing + orientation reversal, and by
  nothing less (the iff).

**Fence.** Finite mathematics only: sums over a finite ring
of members in `ℤ × ℤ`. Not evidence about real force balance,
real engines, or any physical system. The engine gets to
prove what it is; it does not get to decide what it means
physically (Zero, 2026-12-18). NO CLAIM; dials 1/4.
-/

namespace ThetLogos

/-- The resultant at the center: the sum of all members'
contributions. The engine is balanced iff this is `0`. -/
def radResultant {m : ℕ} [NeZero (2 * m)]
    (v : ZMod (2 * m) → ℤ × ℤ) : ℤ × ℤ :=
  ∑ i, v i

/-- Adjoint pairing: the opposite member's contribution is
the adjoint transport `A` of the member's contribution,
`v (σ i) = A (v i)` for every `i`. This is adjointness
*alone* — by Zero's correction, it does not by itself imply
cancellation. -/
def radPaired {m : ℕ} (A : (ℤ × ℤ) →+ (ℤ × ℤ))
    (v : ZMod (2 * m) → ℤ × ℤ) : Prop :=
  ∀ i, v (radOpp i) = A (v i)

/-- **Orientation reversal — the additional structural
condition.** The dual's contribution, transported back across
the center to be summed at the center, arrives negated:
`A x = -x` for every contribution `x`. -/
def radOrientRev (A : (ℤ × ℤ) →+ (ℤ × ℤ)) : Prop :=
  ∀ x, A x = -x

/-- The opposite-member map as a permutation of the members,
for reindexing sums. -/
def radOppEquiv {m : ℕ} : ZMod (2 * m) ≃ ZMod (2 * m) :=
  Equiv.addRight (m : ZMod (2 * m))

theorem radOppEquiv_apply {m : ℕ} (i : ZMod (2 * m)) :
    radOppEquiv i = radOpp i := rfl

/-- Adjointness alone gives only invariance of the resultant
under `A` — not cancellation. This is the formal content of
Zero's correction: `A R = R` is all the pairing buys. -/
theorem radResultant_adjoint_apply {m : ℕ} [NeZero (2 * m)]
    (A : (ℤ × ℤ) →+ (ℤ × ℤ)) (v : ZMod (2 * m) → ℤ × ℤ)
    (hpair : radPaired A v) :
    A (radResultant v) = radResultant v := by
  unfold radResultant
  rw [map_sum]
  have h : (∑ i, A (v i)) = ∑ i, v (radOpp i) :=
    Finset.sum_congr rfl fun i _ => (hpair i).symm
  rw [h]
  have step1 : (∑ i, v (radOpp i)) = ∑ i, v (radOppEquiv i) := by
    simp [radOppEquiv_apply]
  rw [step1]
  exact Equiv.sum_comp radOppEquiv v

/-- **Balance, from pairing + orientation reversal.** If `v`
is adjoint-paired and the link is orientation-reversing, the
resultant vanishes: `R = A R = -R`, hence `R = 0`. -/
theorem radBalance {m : ℕ} [NeZero (2 * m)] (A : (ℤ × ℤ) →+ (ℤ × ℤ))
    (v : ZMod (2 * m) → ℤ × ℤ) (hpair : radPaired A v)
    (hor : radOrientRev A) :
    radResultant v = 0 := by
  have h1 : A (radResultant v) = radResultant v :=
    radResultant_adjoint_apply A v hpair
  have h2 : A (radResultant v) = -radResultant v := hor _
  rw [h2] at h1
  have hf : (radResultant v).1 = 0 := by
    have h : -(radResultant v).1 = (radResultant v).1 :=
      congrArg Prod.fst h1
    omega
  have hs : (radResultant v).2 = 0 := by
    have h : -(radResultant v).2 = (radResultant v).2 :=
      congrArg Prod.snd h1
    omega
  exact Prod.ext hf hs

/-- **Necessity of the condition.** If balance follows from
adjoint pairing for *every* configuration, then `A` is
orientation-reversing. Proved off the configuration supported
on the single pair `{0, σ 0}` with values `x` and `A x`: its
resultant is `x + A x`, so universal balance forces
`A x = -x` for every `x`. -/
theorem radOrientRev_of_balance_universal {m : ℕ} [NeZero (2 * m)]
    (hm : 0 < m)
    (A : (ℤ × ℤ) →+ (ℤ × ℤ)) (hA : ∀ x, A (A x) = x)
    (huniv : ∀ v : ZMod (2 * m) → ℤ × ℤ,
      radPaired A v → radResultant v = 0) :
    radOrientRev A := by
  intro x
  have hopp0 : radOpp (0 : ZMod (2 * m)) ≠ 0 := by
    have h := radOpp_ne_self hm (0 : ZMod (2 * m))
    simpa using h
  set v : ZMod (2 * m) → ℤ × ℤ :=
    fun j => if j = 0 then x else if j = radOpp 0 then A x else 0 with hv
  have hpair : radPaired A v := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0
      have e1 : v (radOpp 0) = A x := by
        simp [hv, hopp0]
      have e2 : v (0 : ZMod (2 * m)) = x := by simp [hv]
      rw [e1, e2]
    · by_cases hjopp : j = radOpp 0
      · subst hjopp
        have e1 : v (radOpp (radOpp (0 : ZMod (2 * m)))) = x := by
          rw [radOpp_involutive]
          simp [hv]
        have e2 : v (radOpp (0 : ZMod (2 * m))) = A x := by
          simp [hv, hopp0]
        rw [e1, e2, hA]
      · have h1 : radOpp j ≠ 0 := by
          intro h
          apply hjopp
          have e : j = radOpp (radOpp j) := (radOpp_involutive j).symm
          rw [e, h]
        have h2 : radOpp j ≠ radOpp 0 :=
          fun h => hj0 (Function.Involutive.injective radOpp_involutive h)
        have e1 : v (radOpp j) = 0 := by
          simp [hv, h1, h2]
        have e2 : v j = 0 := by
          simp [hv, hj0, hjopp]
        rw [e1, e2, map_zero]
  have hsum : radResultant v = x + A x := by
    unfold radResultant
    have hsub : (∑ i, v i)
        = ∑ i ∈ ({0, radOpp 0} : Finset (ZMod (2 * m))), v i := by
      apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [hv, hj.1, hj.2]
    rw [hsub, Finset.sum_pair hopp0.symm]
    have e1 : v (0 : ZMod (2 * m)) = x := by simp [hv]
    have e2 : v (radOpp (0 : ZMod (2 * m))) = A x := by
      simp [hv, hopp0]
    rw [e1, e2]
  have hres := huniv v hpair
  rw [hsum] at hres
  exact eq_neg_of_add_eq_zero_right hres

/-- **The headline iff.** Balance follows from adjoint pairing
for every configuration **iff** the link is
orientation-reversing. The additional structural condition is
exactly — no more, no less — what makes opposing
contributions cancel. -/
theorem radBalance_forall_iff {m : ℕ} [NeZero (2 * m)] (hm : 0 < m)
    (A : (ℤ × ℤ) →+ (ℤ × ℤ)) (hA : ∀ x, A (A x) = x) :
    (∀ v : ZMod (2 * m) → ℤ × ℤ, radPaired A v → radResultant v = 0)
      ↔ radOrientRev A := by
  constructor
  · exact radOrientRev_of_balance_universal hm A hA
  · intro hor v hpair
    exact radBalance A v hpair hor

/-! ## The counterweight: adjoint pairing without the condition -/

/-- The swap transport `A₀ (a, b) = (b, a)`: a genuine
additive involution — adjoint in every formal sense — which
is **not** orientation-reversing. -/
def radSwapHom : (ℤ × ℤ) →+ (ℤ × ℤ) where
  toFun := Prod.swap
  map_zero' := rfl
  map_add' := fun _ _ => rfl

theorem radSwapHom_apply (x : ℤ × ℤ) : radSwapHom x = x.swap := rfl

theorem radSwapHom_involutive (x : ℤ × ℤ) :
    radSwapHom (radSwapHom x) = x := by
  obtain ⟨a, b⟩ := x
  rfl

theorem radSwapHom_not_orientRev : ¬ radOrientRev radSwapHom := by
  intro h
  have h1 := h (1, 0)
  rw [radSwapHom_apply] at h1
  simp at h1

/-- The counterweight configuration on `ZMod (2 * 2)`: members `0, 1`
carry `(1, 0)`; their opposites `2, 3` carry the swap
`(0, 1)`. -/
def radCounterweightCfg : ZMod (2 * 2) → ℤ × ℤ :=
  fun i => if i = 0 ∨ i = 1 then (1, 0) else (0, 1)

/-- The counterweight configuration **is** adjoint-paired
under the swap transport — pairing holds in full. -/
theorem rad_counterweight_paired :
    radPaired radSwapHom radCounterweightCfg := by
  show ∀ i : ZMod (2 * 2), radCounterweightCfg (radOpp i)
      = radSwapHom (radCounterweightCfg i)
  decide

/-- Its resultant is `(2, 2)` — computed, not asserted. -/
theorem rad_counterweight_resultant :
    radResultant radCounterweightCfg = (2, 2) := by
  show (∑ i : ZMod (2 * 2), radCounterweightCfg i) = (2, 2)
  decide

/-- **The counterweight, assembled.** Adjoint pairing holds,
orientation reversal fails, and balance fails with resultant
`(2, 2) ≠ 0`. Adjointness alone does not cancel — K-R1 does
not fire, and Zero's correction is a theorem of this seat. -/
theorem rad_counterweight :
    radPaired radSwapHom radCounterweightCfg
      ∧ ¬ radOrientRev radSwapHom
      ∧ radResultant radCounterweightCfg ≠ 0 :=
  ⟨rad_counterweight_paired, radSwapHom_not_orientRev,
   by rw [rad_counterweight_resultant]; decide⟩

/-! ## The broken-linkage exhibit -/

/-- The negation transport `A₋ x = -x`: the
orientation-reversing link itself, as an additive map. -/
def radNegHom : (ℤ × ℤ) →+ (ℤ × ℤ) where
  toFun := fun x => -x
  map_zero' := by simp
  map_add' := fun x y => neg_add x y

theorem radNegHom_apply (x : ℤ × ℤ) : radNegHom x = -x := rfl

theorem radNegHom_involutive (x : ℤ × ℤ) :
    radNegHom (radNegHom x) = x := neg_neg x

theorem radNegHom_orientRev : radOrientRev radNegHom :=
  fun x => rfl

/-- The broken-linkage configuration on `ZMod (2 * 2)`: pair
`{0, 2}` is linked (`(1, 0)` answered by `(-1, 0)`); pair
`{1, 3}` is broken — member `1` carries `(0, 1)` and its
opposite carries `0` instead of the answering `(0, -1)`. -/
def radBrokenCfg : ZMod (2 * 2) → ℤ × ℤ :=
  fun i => if i = 0 then (1, 0)
    else if i = 2 then (-1, 0)
    else if i = 1 then (0, 1)
    else (0, 0)

/-- The broken configuration is **not** paired: at member `1`
the link fails, `0 ≠ -(0, 1)`. -/
theorem rad_broken_not_paired : ¬ radPaired radNegHom radBrokenCfg := by
  intro h
  have h1 := h 1
  have e1 : radBrokenCfg (radOpp (1 : ZMod (2 * 2))) = (0, 0) := by decide
  have e2 : radNegHom (radBrokenCfg 1) = (0, -1) := by decide
  rw [e1, e2] at h1
  exact absurd h1 (by decide)

/-- Its resultant is the computed leftover `(0, 1)`: exactly
the un-answered contribution of the broken pair. -/
theorem rad_broken_resultant :
    radResultant radBrokenCfg = (0, 1) := by
  show (∑ i : ZMod (2 * 2), radBrokenCfg i) = (0, 1)
  decide

/-- **The broken-linkage exhibit, assembled** (the scope's
R2-2): with the orientation-reversing link in force, one
broken pair leaves the engine unbalanced by exactly the
contribution that went unanswered. -/
theorem rad_brokenLinkage :
    ¬ radPaired radNegHom radBrokenCfg
      ∧ radResultant radBrokenCfg = (0, 1)
      ∧ radResultant radBrokenCfg ≠ 0 :=
  ⟨rad_broken_not_paired, rad_broken_resultant,
   by rw [rad_broken_resultant]; decide⟩

end ThetLogos
