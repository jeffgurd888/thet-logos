import ThetLogos.RadialBalanceSeatPin
import Mathlib.Tactic

/-!
# ThetLogos.RadialLenzSeatPin

**Seat R4 of the radial engine chain — the Lenz link.**
Built on R2 (`RadialBalanceSeatPin`): the balanced radial
arrangement, with the orientation-reversing link in force.

Zero's seeing (2026-12-18 19:11 EST, verbatim): "lenzs law" —
Lenz's law: every imposed change is answered against itself.
Zero's R4 ruling (2026-12-18 19:26 EST): prove uniqueness of
the opposing response, or kill the claim.

The seat's experiment: the engine is balanced
(`v` adjoint-paired under an orientation-reversing link `A`,
so `radResultant v = 0` by R2). An imposed change `δ` lands
on one member `i₀`: its contribution becomes `v i₀ + δ`. The
dual member `σ i₀` responds with some `r`: its contribution
becomes `v (σ i₀) + r`. Every other member is held fixed,
and the crank's phase law (the indices, `σ`) is untouched.
The seat proves:

* **The resultant bookkeeping** (`radResponse_resultant`):
  the new resultant is exactly `δ + r` — the imposed change
  plus the response, nothing else moves.
* **Uniqueness of the opposing response**
  (`radLenz_unique`): the engine stays balanced **iff**
  `r = -δ`. Lenz's opposition is not a style choice on this
  seat; it is the *only* response compatible with balance.
  (R4-1 of the scope.)
* **The same-sign cost, computed** (`radLenz_same_sign_cost`):
  answering *with* the change (`r = δ`) leaves resultant
  `δ + δ`, which is nonzero whenever `δ ≠ 0` — balance dies
  by exactly twice the imposed change. (R4-2 of the scope.)
* **The opposing response restores the link**
  (`radLenz_restores_pairing`): with `r = -δ`, the responded
  configuration is again adjoint-paired — the dual's answer
  is precisely the one that re-links the pair, at every
  member, not only at the disturbed pair.

**The pre-registered kill, and how this seat answers it:**

* **K-R3** (a non-opposing response rule exists preserving
  both balance and the phase law — opposition is one choice
  among several): does not fire. `radLenz_unique` is an iff:
  balance after the response holds *only* for `r = -δ`, with
  the phase law fixed throughout. There is no second
  response for K-R3 to exhibit.

**Fence.** Finite mathematics only: one finite sum over
`ZMod (2 * m)` in `ℤ × ℤ`. Not evidence about Lenz's law as
physics, induced currents, or any physical system. The
engine gets to prove what it is; it does not get to decide
what it means physically (Zero, 2026-12-18). NO CLAIM;
dials 1/4.
-/

namespace ThetLogos

/-- The response configuration: member `i₀`'s contribution
takes the imposed change `δ`; its dual `σ i₀` responds with
`r`; every other member is untouched. -/
def radResponse {m : ℕ} (v : ZMod (2 * m) → ℤ × ℤ)
    (i₀ : ZMod (2 * m)) (δ r : ℤ × ℤ) : ZMod (2 * m) → ℤ × ℤ :=
  Function.update (Function.update v i₀ (v i₀ + δ)) (radOpp i₀)
    (v (radOpp i₀) + r)

/-- Resultant of a single-point update: only the updated
member's contribution changes hands. -/
theorem radResultant_update {m : ℕ} [NeZero (2 * m)]
    (v : ZMod (2 * m) → ℤ × ℤ)
    (p : ZMod (2 * m)) (b : ℤ × ℤ) :
    radResultant (Function.update v p b)
      = radResultant v - v p + b := by
  unfold radResultant
  have h1 := Finset.sum_update_of_mem (Finset.mem_univ p) v b
  rw [Finset.sdiff_singleton_eq_erase] at h1
  have h2 := Finset.add_sum_erase Finset.univ v (Finset.mem_univ p)
  have h3 : (∑ x ∈ Finset.univ.erase p, v x) = (∑ x, v x) - v p := by
    conv_rhs => rw [← h2]
    abel
  rw [h1, h3]
  abel

/-- **The resultant bookkeeping.** After the imposed change
and the dual's response, the resultant is the old resultant
plus `δ + r` — exactly the change and the answer. -/
theorem radResponse_resultant {m : ℕ} [NeZero (2 * m)] (hm : 0 < m)
    (v : ZMod (2 * m) → ℤ × ℤ) (i₀ : ZMod (2 * m))
    (δ r : ℤ × ℤ) :
    radResultant (radResponse v i₀ δ r)
      = radResultant v + δ + r := by
  have hne : radOpp i₀ ≠ i₀ := radOpp_ne_self hm i₀
  unfold radResponse
  rw [radResultant_update]
  have hw : (Function.update v i₀ (v i₀ + δ)) (radOpp i₀)
      = v (radOpp i₀) :=
    Function.update_of_ne hne _ _
  rw [hw, radResultant_update]
  abel

/-- **Uniqueness of the opposing response (R4-1).** On the
balanced engine, the responded configuration is balanced
iff the dual's response is the opposing one, `r = -δ`. -/
theorem radLenz_unique {m : ℕ} [NeZero (2 * m)] (hm : 0 < m)
    (A : (ℤ × ℤ) →+ (ℤ × ℤ)) (v : ZMod (2 * m) → ℤ × ℤ)
    (hpair : radPaired A v) (hor : radOrientRev A)
    (i₀ : ZMod (2 * m)) (δ r : ℤ × ℤ) :
    radResultant (radResponse v i₀ δ r) = 0 ↔ r = -δ := by
  have hbal : radResultant v = 0 := radBalance A v hpair hor
  rw [radResponse_resultant hm, hbal, zero_add]
  constructor
  · intro h
    exact eq_neg_of_add_eq_zero_right h
  · intro h
    rw [h, add_neg_cancel]

/-- **The same-sign cost, computed (R4-2).** Answering with
the change (`r = δ`) leaves resultant `δ + δ`. -/
theorem radLenz_same_sign_resultant {m : ℕ} [NeZero (2 * m)] (hm : 0 < m)
    (A : (ℤ × ℤ) →+ (ℤ × ℤ)) (v : ZMod (2 * m) → ℤ × ℤ)
    (hpair : radPaired A v) (hor : radOrientRev A)
    (i₀ : ZMod (2 * m)) (δ : ℤ × ℤ) :
    radResultant (radResponse v i₀ δ δ) = δ + δ := by
  have hbal : radResultant v = 0 := radBalance A v hpair hor
  rw [radResponse_resultant hm, hbal, zero_add]

/-- The same-sign cost is a real cost: for any nonzero
imposed change, the same-sign response leaves the engine
unbalanced. -/
theorem radLenz_same_sign_cost {m : ℕ} [NeZero (2 * m)] (hm : 0 < m)
    (A : (ℤ × ℤ) →+ (ℤ × ℤ)) (v : ZMod (2 * m) → ℤ × ℤ)
    (hpair : radPaired A v) (hor : radOrientRev A)
    (i₀ : ZMod (2 * m)) {δ : ℤ × ℤ} (hδ : δ ≠ 0) :
    radResultant (radResponse v i₀ δ δ) ≠ 0 := by
  rw [radLenz_same_sign_resultant hm A v hpair hor i₀ δ]
  intro h
  apply hδ
  have hf : δ.1 + δ.1 = 0 := congrArg Prod.fst h
  have hs : δ.2 + δ.2 = 0 := congrArg Prod.snd h
  exact Prod.ext (show δ.1 = 0 by omega) (show δ.2 = 0 by omega)

/-- **The opposing response restores the link.** With
`r = -δ`, the responded configuration is again
adjoint-paired — at the disturbed pair and at every other
pair. -/
theorem radLenz_restores_pairing {m : ℕ} (hm : 0 < m)
    (A : (ℤ × ℤ) →+ (ℤ × ℤ)) (hA : ∀ x, A (A x) = x)
    (v : ZMod (2 * m) → ℤ × ℤ)
    (hpair : radPaired A v) (hor : radOrientRev A)
    (i₀ : ZMod (2 * m)) (δ : ℤ × ℤ) :
    radPaired A (radResponse v i₀ δ (-δ)) := by
  have hne : radOpp i₀ ≠ i₀ := radOpp_ne_self hm i₀
  intro j
  by_cases hj0 : j = i₀
  · rw [hj0]
    have e1 : radResponse v i₀ δ (-δ) (radOpp i₀)
        = v (radOpp i₀) + -δ :=
      Function.update_self _ _ _
    have e2 : radResponse v i₀ δ (-δ) i₀ = v i₀ + δ := by
      unfold radResponse
      rw [Function.update_of_ne (Ne.symm hne)]
      exact Function.update_self _ _ _
    rw [e1, e2, map_add, hpair i₀, hor δ]
  · by_cases hjopp : j = radOpp i₀
    · rw [hjopp]
      have e1 : radResponse v i₀ δ (-δ) (radOpp (radOpp i₀))
          = v i₀ + δ := by
        rw [radOpp_involutive]
        unfold radResponse
        rw [Function.update_of_ne (Ne.symm hne)]
        exact Function.update_self _ _ _
      have e2 : radResponse v i₀ δ (-δ) (radOpp i₀)
          = v (radOpp i₀) + -δ :=
        Function.update_self _ _ _
      rw [e1, e2, map_add, hor (-δ), neg_neg, hpair i₀, hA]
    · have hσj0 : radOpp j ≠ i₀ := by
        intro h
        apply hjopp
        have e : j = radOpp (radOpp j) := (radOpp_involutive j).symm
        rw [e, h]
      have hσjopp : radOpp j ≠ radOpp i₀ :=
        fun h => hj0 (Function.Involutive.injective radOpp_involutive h)
      have e1 : radResponse v i₀ δ (-δ) (radOpp j) = v (radOpp j) := by
        unfold radResponse
        rw [Function.update_of_ne hσjopp, Function.update_of_ne hσj0]
      have e2 : radResponse v i₀ δ (-δ) j = v j := by
        unfold radResponse
        rw [Function.update_of_ne hjopp, Function.update_of_ne hj0]
      rw [e1, e2]
      exact hpair j

/-- **R4's verdict, assembled.** On the balanced radial
engine, an imposed change admits exactly one
balance-preserving response — the opposing one; the
same-sign response costs exactly `δ + δ ≠ 0`; and the
opposing response re-links the pair. K-R3 does not fire:
opposition is a theorem of the arrangement, not a choice. -/
theorem radLenz_verdict {m : ℕ} [NeZero (2 * m)] (hm : 0 < m)
    (A : (ℤ × ℤ) →+ (ℤ × ℤ)) (hA : ∀ x, A (A x) = x)
    (v : ZMod (2 * m) → ℤ × ℤ)
    (hpair : radPaired A v) (hor : radOrientRev A)
    (i₀ : ZMod (2 * m)) (δ : ℤ × ℤ) :
    (∀ r : ℤ × ℤ, radResultant (radResponse v i₀ δ r) = 0 ↔ r = -δ)
      ∧ radPaired A (radResponse v i₀ δ (-δ)) :=
  ⟨fun r => radLenz_unique hm A v hpair hor i₀ δ r,
   radLenz_restores_pairing hm A hA v hpair hor i₀ δ⟩

end ThetLogos
