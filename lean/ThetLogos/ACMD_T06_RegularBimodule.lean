import Mathlib

/-!
# ACMD T06 — the regular bimodule

**DESK-RECONSTRUCTED FROM ZERO'S CHAT SPEC OF 2027-01-01.** The original
module `ACMD_T06_RegularBimodule.lean` was announced in chat as a
download ("Awaiting BONES verification") but the file itself never
reached the desk. On Zero's order of 2027-01-01 13:35 EST ("build them
if needed"), this module was rebuilt at the desk from the exact theorem
statements in that spec. It is a reconstruction, not the supplied
original, and is labeled as such wherever it is cited.

Setting: an arbitrary monoid `M`, with the regular actions
`L_a(X) = a * X` and `R_b(X) = X * b`. All six identities are
corollaries of associativity (and the unit laws). The spec's intended
instance is the matrix algebra: for `M = Matrix n n ℂ`, `L` and `R`
are left and right multiplication on the matrix space, and the last
identity is the pointwise order-zero identity of the regular bimodule.
The general-monoid form proved here specialises to that instance.

This module does NOT prove order zero for the actual finite Standard
Model representation: there `π°` is built from the real structure `J`
(`smGenOp g = UJ * (smGen g).transpose * UJ`, in-tree at
`ThetLogos.MartinettiRep`), not from the regular right action, so its
commutation with `π` is a genuine per-generator-pair theorem that
remains open.

**NO CLAIM. Not T1.** Standalone algebra module, kernel-verified on
its own statements only.
-/

namespace ACMD.T06.RegularBimodule

variable {M : Type*} [Monoid M]

/-- The left regular action of `a`: `L_a(X) = a * X`. -/
def L (a : M) : M → M := fun X => a * X

/-- The right regular action of `b`: `R_b(X) = X * b`. -/
def R (b : M) : M → M := fun X => X * b

/-- The left action preserves multiplication order:
`L_{a*b} = L_a ∘ L_b`. -/
theorem leftAction_mul (a b : M) : L (a * b) = L a ∘ L b := by
  funext X
  exact mul_assoc a b X

/-- The left action is unital: `L_1 = id`. -/
theorem leftAction_one : L (1 : M) = id := by
  funext X
  exact one_mul X

/-- The right action reverses composition order:
`R_{a*b} = R_b ∘ R_a`. -/
theorem rightAction_mul (a b : M) : R (a * b) = R b ∘ R a := by
  funext X
  exact (mul_assoc X a b).symm

/-- The right action is unital: `R_1 = id`. -/
theorem rightAction_one : R (1 : M) = id := by
  funext X
  exact mul_one X

/-- Left and right actions commute: `L_a ∘ R_b = R_b ∘ L_a`. -/
theorem left_right_commute (a b : M) : L a ∘ R b = R b ∘ L a := by
  funext X
  exact (mul_assoc a X b).symm

/-- The pointwise order-zero identity of the regular bimodule:
for all `a b X`, `L_a (R_b X) = R_b (L_a X)`, i.e.
`a * (X * b) = (a * X) * b`. -/
theorem regular_bimodule_order_zero (a b X : M) :
    L a (R b X) = R b (L a X) :=
  (mul_assoc a X b).symm

end ACMD.T06.RegularBimodule
