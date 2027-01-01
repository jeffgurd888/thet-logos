import Mathlib

/-!
# ACMD T06 — Generator-to-Algebra Commutation (generator words)

**DESK-RECONSTRUCTED FROM ZERO'S CHAT SPEC OF 2027-01-01.** The original
module `ACMD_T06_GeneratorWordCommutation.lean` was announced in chat as
a download ("Awaiting BONES verification") but the file itself never
reached the desk. On Zero's order of 2027-01-01 13:35 EST ("build them
if needed"), this module was rebuilt at the desk from the exact theorem
statements in that spec. It is a reconstruction, not the supplied
original, and is labeled as such wherever it is cited.

Setting: an arbitrary monoid. The three results are the word-extension
step (step 2 of the T06 sequence in the spec): commutation of single
elements with finite products, and of two finite products ("generator
words") with each other, from pointwise pairwise commutation. Proofs
are induction on lists plus associativity, as the spec prescribes.

This module does NOT prove commutation for the concrete Standard Model
representation: generator-pair commutation in the actual representation
(step 1), closure under linear combinations (step 3), and the
identification of the represented algebras (step 4) are separate, and
the concrete order-zero theorem for the Martinetti representation
(`smGen` / `smGenOp`, in-tree at `ThetLogos.MartinettiRep`) remains
open.

**NO CLAIM. Not T1.** Standalone algebra module, kernel-verified on
its own statements only.
-/

namespace ACMD.T06.GeneratorWords

variable {M : Type*} [Monoid M]

/-- One element commutes with a finite product: if `a` commutes with
every factor of `xs`, it commutes with `xs.prod`. -/
theorem commute_with_list_prod {a : M} {xs : List M}
    (h : ∀ b ∈ xs, a * b = b * a) : a * xs.prod = xs.prod * a := by
  induction xs with
  | nil => simp
  | cons b bs ih =>
    have hb : a * b = b * a := h b List.mem_cons_self
    have ih' : a * bs.prod = bs.prod * a :=
      ih (fun c hc => h c (List.mem_cons_of_mem b hc))
    rw [List.prod_cons]
    calc a * (b * bs.prod) = (a * b) * bs.prod := (mul_assoc a b bs.prod).symm
      _ = (b * a) * bs.prod := by rw [hb]
      _ = b * (a * bs.prod) := mul_assoc b a bs.prod
      _ = b * (bs.prod * a) := by rw [ih']
      _ = (b * bs.prod) * a := (mul_assoc b bs.prod a).symm

/-- A finite product commutes with one element: if every factor of `xs`
commutes with `b`, then `xs.prod` commutes with `b`. -/
theorem list_prod_commute_with {b : M} {xs : List M}
    (h : ∀ a ∈ xs, a * b = b * a) : xs.prod * b = b * xs.prod := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have ha : a * b = b * a := h a List.mem_cons_self
    have ih' : as.prod * b = b * as.prod :=
      ih (fun c hc => h c (List.mem_cons_of_mem a hc))
    rw [List.prod_cons]
    calc (a * as.prod) * b = a * (as.prod * b) := mul_assoc a as.prod b
      _ = a * (b * as.prod) := by rw [ih']
      _ = (a * b) * as.prod := (mul_assoc a b as.prod).symm
      _ = (b * a) * as.prod := by rw [ha]
      _ = b * (a * as.prod) := mul_assoc b a as.prod

/-- Two generator words commute: if every element of `L` commutes with
every element of `R`, then `L.prod` commutes with `R.prod`. -/
theorem generator_words_commute {L R : List M}
    (h : ∀ a ∈ L, ∀ b ∈ R, a * b = b * a) :
    L.prod * R.prod = R.prod * L.prod := by
  have key : ∀ a ∈ L, R.prod * a = a * R.prod := by
    intro a ha
    exact list_prod_commute_with (b := a) (xs := R)
      (fun c hc => (h a ha c hc).symm)
  exact (commute_with_list_prod (a := R.prod) (xs := L) key).symm

end ACMD.T06.GeneratorWords
