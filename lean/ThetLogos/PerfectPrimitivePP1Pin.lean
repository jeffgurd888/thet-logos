import Mathlib.Tactic
import ThetLogos.PerfectPrimitivePP2Pin
import ThetLogos.PairPrimitivePin

/-!
# ThetLogos.PerfectPrimitivePP1Pin — PP-1 pair relation pin

Zero governing closure ruling 2026-12-12, per
`scope-perfect-primitives-2026-12-12.md` brick PP-1 (fired after PP-2):
**no theorem may inherit more certainty than its primitives warrant.**
Definitions are not proofs; field names are not relations; chosen
conventions are not derived necessities; conditional theorems retain
their conditions; failed closure attempts remain recorded; no circular
proof of a primitive using a consequence depending on it.

PP-2 stated the adjointness relation `IsAdjointThetPair`, proved the
bare `ThetPair` seat does not force it (countermodel recorded), built
the scalar family satisfying it, and proved the adjoint face unique
given `theta`. This brick uses that relation — K-PP-RENAME (relation
stated, never used) is the kill on watch — and proves its
uniqueness / successor / consistency consequences:

1. **Classification (consistency + determination).** Every adjoint
   pair on the `ℂ → ℂ` seat *is* a scalar pair: the relation, once
   imposed, leaves exactly one complex degree of freedom, the value
   `theta 1`. Nothing richer hides in the seat — that bound is part
   of the result, stated at full rank: adjointness on a
   one-dimensional seat forces scalar multiplication, so this pin
   certifies no operator content beyond that.
2. **Uniqueness conditions, both directions.** An adjoint pair is
   determined by the single value `theta 1`; but the pair itself is
   not unique (scalar `1` and scalar `2` both satisfy the relation).
   Uniqueness holds for the adjoint face and for determination by
   `theta 1` — not for the primitive outright.
3. **Successor construction.** Composition iterate
   `thetPairSuccessor P = (theta ∘ theta, thetaAdj ∘ thetaAdj)`
   preserves adjointness, is determined by `theta` alone, and on the
   classification is forced to `scalarThetPair (a * a)`. This is a
   legitimate successor *of the pair seat*; it is NOT Tet successor
   determination and does NOT discharge Dial 3 Gate 2.
4. **Pair-seat consistency.** The classified pair's faces
   `(a, conj a)` sit on the pair seat `ℂ × ℂ`, and they lie on the
   identity locus (`pairIdentity`, the diagonal / Tet seat of
   `PairPrimitivePin`) iff the pair is self-adjoint
   (`theta = thetaAdj`). The root object and its finite shadow now
   meet in a theorem, under the relation hypothesis retained on
   every face.

**Fences:** the relation is imposed, not forced by the bare seat
(PP-2 countermodel stands); classification is about the `ℂ → ℂ`
seat only; the scalar parameter `a` is arbitrary data, not a
derived necessity; no house axiom (`thetPair_exists`, `N0`,
`N0_tripotent`, `Void`) is consumed — checked by `#print axioms`
at banking. Tet uniqueness/successor in the strong sense and SL-R1
remain open; SL-R1 is next in Zero's order PP-2 → PP-1 → SL-R1.
Census unmoved at bank.

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0.**
-/

namespace ThetLogos

/-- **Classification** (declaration 1): every `ThetPair` satisfying
the adjointness relation is a scalar pair, with parameter forced to
be `theta 1`. The relation does the work: evaluating at `y = 1` and
`x = 1` determines both faces. Conditional theorem — the hypothesis
`IsAdjointThetPair P` is retained, because PP-2 proved the bare
seat does not supply it. -/
theorem adjointThetPair_eq_scalar {P : ThetPair}
    (hP : IsAdjointThetPair P) :
    P = scalarThetPair (P.theta 1) := by
  obtain ⟨f, g⟩ := P
  have hf : f = fun x => f 1 * x := by
    funext x
    have hx1 := hP x 1
    have h11 := hP 1 1
    simp only [map_one, one_mul, mul_one] at hx1 h11
    have hconj : (starRingEnd ℂ) (f x)
        = (starRingEnd ℂ) (f 1 * x) := by
      rw [map_mul, hx1, ← h11]
      ring
    have := congrArg (starRingEnd ℂ) hconj
    simpa using this
  have hg : g = fun y => (starRingEnd ℂ) (f 1) * y := by
    funext y
    have h1y := hP 1 y
    simp only [map_one, one_mul] at h1y
    rw [← h1y]
  simp only [scalarThetPair]
  congr 1

/-- **Determination by one value** (declaration 2): two adjoint
pairs with the same `theta 1` are the same pair. Once the relation
is imposed, a single value determines the whole primitive seat. -/
theorem adjointThetPair_determined_by_one {P Q : ThetPair}
    (hP : IsAdjointThetPair P) (hQ : IsAdjointThetPair Q)
    (h : P.theta 1 = Q.theta 1) :
    P = Q := by
  rw [adjointThetPair_eq_scalar hP, adjointThetPair_eq_scalar hQ, h]

/-- **The pair is not unique** (declaration 3): scalar `1` and
scalar `2` both satisfy the relation and differ. Uniqueness in
this brick is determination *given* `theta 1` (declaration 2) and
uniqueness of the adjoint face (PP-2) — never uniqueness of the
primitive outright. The negative bound banks beside the positives. -/
theorem adjointThetPair_not_unique :
    ∃ P Q : ThetPair, IsAdjointThetPair P ∧ IsAdjointThetPair Q
      ∧ P ≠ Q := by
  refine ⟨scalarThetPair 1, scalarThetPair 2,
    scalarThetPair_adjoint 1, scalarThetPair_adjoint 2, ?_⟩
  intro h
  have h1 := congrArg (fun P : ThetPair => P.theta 1) h
  simp [scalarThetPair] at h1

/-- **Successor construction** (declaration 4, definition): the
composition iterate of a pair — generation composed with itself,
adjoint face composed with itself. A definition, not a proof; the
next declarations prove what it does. It is a successor of the
pair seat only, not Tet successor determination. -/
def thetPairSuccessor (P : ThetPair) : ThetPair where
  theta := P.theta ∘ P.theta
  thetaAdj := P.thetaAdj ∘ P.thetaAdj

/-- **Successor preserves adjointness** (declaration 5): if `P`
satisfies the relation, so does its successor — the relation
applied twice, no extra hypothesis smuggled in. -/
theorem thetPairSuccessor_adjoint {P : ThetPair}
    (hP : IsAdjointThetPair P) :
    IsAdjointThetPair (thetPairSuccessor P) := by
  intro x y
  show (starRingEnd ℂ) (P.theta (P.theta x)) * y
    = (starRingEnd ℂ) x * P.thetaAdj (P.thetaAdj y)
  rw [hP (P.theta x) y, hP x (P.thetaAdj y)]

/-- **Successor on the scalar family** (declaration 6): the
successor of `scalarThetPair a` is `scalarThetPair (a * a)` —
consistency of the construction with the classification. -/
theorem thetPairSuccessor_scalar (a : ℂ) :
    thetPairSuccessor (scalarThetPair a) = scalarThetPair (a * a) := by
  simp only [thetPairSuccessor, scalarThetPair, map_mul]
  congr 1 <;> funext z <;> simp [Function.comp_apply] <;> ring

/-- **Successor is determined by `theta` alone** (declaration 7):
adjoint pairs with the same generation face have the same
successor, because PP-2's adjoint uniqueness fixes the adjoint
face. The successor is determined by the seat's own data, under
the relation hypothesis retained on the face. -/
theorem thetPairSuccessor_determined {P Q : ThetPair}
    (hP : IsAdjointThetPair P) (hQ : IsAdjointThetPair Q)
    (h : P.theta = Q.theta) :
    thetPairSuccessor P = thetPairSuccessor Q := by
  have hadj : P.thetaAdj = Q.thetaAdj :=
    thetaAdj_unique (f := P.theta) hP (h ▸ hQ)
  simp only [thetPairSuccessor, h, hadj]

/-- **Successor is unavoidable** (declaration 8): for an adjoint
pair, the successor is forced to be the scalar pair at
`(theta 1) * (theta 1)`. Once the primitive and relation are
fixed, the downstream object admits no choice — Zero's success
criterion for this brick, at seat scale. -/
theorem thetPairSuccessor_eq_scalar_sq {P : ThetPair}
    (hP : IsAdjointThetPair P) :
    thetPairSuccessor P
      = scalarThetPair (P.theta 1 * P.theta 1) := by
  conv_lhs => rw [adjointThetPair_eq_scalar hP]
  exact thetPairSuccessor_scalar _

/-- **Pair-seat identity locus = self-adjointness, scalar form**
(declaration 9): the faces `(a, conj a)` of a scalar pair lie on
the pair seat's identity locus (the diagonal, `pairIdentity` from
`PairPrimitivePin`) iff the pair's two faces agree as functions.
The finite shadow's Tet seat and the root pair's self-adjointness
are the same condition, read in the two vocabularies. -/
theorem scalar_pairIdentity_iff_selfAdjoint (a : ℂ) :
    pairIdentity (a, (starRingEnd ℂ) a)
      ↔ (scalarThetPair a).theta = (scalarThetPair a).thetaAdj := by
  rw [pairGen_eq_iff]
  constructor
  · intro h
    simp only [] at h
    funext x
    show a * x = (starRingEnd ℂ) a * x
    congr 1
  · intro h
    have h1 := congrFun h 1
    simpa [scalarThetPair] using h1

/-- **Pair-seat consistency, general form** (declaration 10): for
any adjoint pair, its classified faces
`(theta 1, conj (theta 1))` lie on the pair seat identity locus
iff the pair is self-adjoint. Root object and finite shadow meet
in one theorem, with the relation hypothesis retained — the
disconnect named in the audit (§1.1) is closed at this seat, and
only at this seat. -/
theorem adjoint_pairIdentity_iff_selfAdjoint {P : ThetPair}
    (hP : IsAdjointThetPair P) :
    pairIdentity (P.theta 1, (starRingEnd ℂ) (P.theta 1))
      ↔ P.theta = P.thetaAdj := by
  conv_rhs => rw [adjointThetPair_eq_scalar hP]
  exact scalar_pairIdentity_iff_selfAdjoint _

end ThetLogos
