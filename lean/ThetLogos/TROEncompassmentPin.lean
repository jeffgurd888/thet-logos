import Mathlib.Tactic
import ThetLogos.TRO

/-!
# ThetLogos.TROEncompassmentPin — P-E, the TRO encompassment (lane grade)

P-E of the Next-Level Predictions board. Scope of record:
`~/workspace/your_files/next-level-predictions-scope-DRAFT-2026-11-26.md`.
Concordance mappings #1–#2 are the correspondence being tested.
The standard-side citations for the TRO family are the
Concordance's VERIFIED ones: Zettl, “Ternary rings of
operators” (arXiv:funct-an/9405001), §4.2, Def. 4.2, and
arXiv:math/0201189, Def. 1.1.

## The prediction, registered before the bricks

Our ternary structure coincides with the standard TRO
exactly up to the axioms `IsTRO` carries, and the
encompassment stops at the standard TRO's NORM axioms.
Firsthand from `ThetLogos.TRO`: `IsTRO` carries exactly two
fields beyond the ternary operation itself — the two
associativity identities `assoc1` and `assoc2`. It carries
no norm, no completeness, and no concreteness.

**K-TRO-SEAM (pre-registered at firing):** if the
coincidence fails inside the axioms we do carry, Register 1
for the TRO family is withdrawn and re-filed.

## The two pinned statements

**(a) The correspondence statement.** For every type `T`
carrying `IsTRO`, its ternary operation satisfies the
standard TRO ternary identities — the associativity
permutation family, stated explicitly:

`{{a,b,c},d,e} = {a,{d,c,b},e}` and
`{{a,b,c},d,e} = {a,b,{c,d,e}}`.

Registered below as `StandardTernaryIdentities`. Brick 1
proves it for the carried axioms, and separately for the
in-tree scalar operation `ternary` and matrix operation
`ternaryMat`.

**(b) The seam statement.** The standard norm package is
not a consequence of the carried axioms. The standard
record carries, in particular, the ternary contraction
`‖{a,b,c}‖ ≤ ‖a‖‖b‖‖c‖` and the cubic norm identity
`‖{a,a,a}‖ = ‖a‖³`. This brick pins the cubic identity in
the form `CubicNormIdentity N` for a norm reading `N` on
the scalar TRO model, and pins the seam as
`NormSeamStatement`: some genuine norm reading — definite,
triangular, absolutely homogeneous, and even satisfying
the ternary contraction for the standard scalar ternary
product — fails the cubic identity. Brick 2 exhibits the
reading, or proves the cubic identity from the carried
axioms (the seam wider than predicted), or, if Brick 1 has
failed inside the carried axioms, banks K-TRO-SEAM.

## The registered scalar model

`scalarIsTRO` registers the in-tree scalar ternary product
as an `IsTRO` structure on `ℂ`, using only the associativity
theorems already proved in `ThetLogos.TRO`. It is a
definition, not a new instance and not a redefinition of
`ternary`.

## Brick 0's charge

Registration ONLY: 0 strict by design. Names frozen at
this brick: `scalarIsTRO`, `StandardTernaryIdentities`,
`CubicNormIdentity`, `NormReading`, `NormSeamStatement`.

TIER: finite correspondence/seam statements, T1-or-kill as
mathematics; as physics T5, NO CLAIM. Dials 0/4 under every
outcome. Lane grade only; no integration is performed here.
-/

namespace ThetLogos

/-- **The registered scalar TRO model.** The in-tree scalar
ternary product `ternary a b c = a * star b * c`, packaged
with exactly the two associativity proofs already in
`ThetLogos.TRO`. This makes the scalar operation available
as a concrete model of the carried axioms for the seam
statement; it introduces no new ternary operation. -/
@[instance_reducible]
def scalarIsTRO : IsTRO ℂ where
  ternary := ternary
  assoc1 := ternary_assoc_scalar
  assoc2 := ternary_assoc_scalar'

/-- **(a) THE CORRESPONDENCE STATEMENT, pinned.** A ternary
operation satisfies the standard TRO ternary identities
when both associativity permutations hold for all five
arguments:

`{{a,b,c},d,e} = {a,{d,c,b},e}` and
`{{a,b,c},d,e} = {a,b,{c,d,e}}`.

For an `IsTRO` these are stated using the class's own
ternary operation. Brick 1's charge is to prove this
statement from exactly the carried axioms. -/
def StandardTernaryIdentities (T : Type*) [Mul T] [Star T] [IsTRO T] :
    Prop :=
  ∀ a b c d e : T,
    IsTRO.ternary (IsTRO.ternary a b c) d e =
        IsTRO.ternary a (IsTRO.ternary d c b) e ∧
      IsTRO.ternary (IsTRO.ternary a b c) d e =
        IsTRO.ternary a b (IsTRO.ternary c d e)

/-- **The standard cubic norm identity, pinned.** For a
real-valued norm reading `N` on the scalar model, this is
the identity `‖{a,a,a}‖ = ‖a‖³`, written with the in-tree
scalar ternary product as `N (ternary a a a) = (N a)^3`
for every `a`. -/
def CubicNormIdentity (N : ℂ → ℝ) : Prop :=
  ∀ a : ℂ, N (ternary a a a) = (N a) ^ 3

/-- **A genuine norm reading for the seam test.** `N` is a
norm reading on `ℂ` when it is nonnegative, definite,
triangular, absolutely homogeneous for complex scalars,
and compatible with the standard scalar ternary product
through the standard ternary contraction
`N (ternary a b c) ≤ N a * N b * N c`. Deliberately, this
package does **not** include the cubic identity: whether
that remaining standard norm law follows is exactly the
seam question. -/
def NormReading (N : ℂ → ℝ) : Prop :=
  (∀ a : ℂ, 0 ≤ N a) ∧
    (∀ a : ℂ, N a = 0 ↔ a = 0) ∧
    (∀ a b : ℂ, N (a + b) ≤ N a + N b) ∧
    (∀ z a : ℂ, N (z • a) = ‖z‖ * N a) ∧
    (∀ a b c : ℂ,
      N (ternary a b c) ≤ N a * N b * N c)

/-- **(b) THE SEAM STATEMENT, pinned.** There is a genuine
norm reading on the scalar TRO model which fails the
standard cubic norm identity. Together with the registered
scalar `IsTRO` model, this is the formal independence
shape used by this line: the two carried associativity
axioms do not determine the cubic norm law. Brick 2's
charge is to prove this statement by exhibiting the
reading — or to refute the prediction by proving the
cubic identity from the carried axioms instead. -/
def NormSeamStatement : Prop :=
  ∃ N : ℂ → ℝ, NormReading N ∧ ¬ CubicNormIdentity N

end ThetLogos


/-!
## Brick 1 — the correspondence, proved for the carried axioms

The pinned statement (a) is discharged three times over:
abstractly for every `IsTRO` (the proof is exactly the two
carried fields — the encompassment at the algebraic level
is *identity of axiom sets*, which is the honest content
of Move 1 here), and concretely for the in-tree scalar and
matrix ternary operations, using only the associativity
theorems `ThetLogos.TRO` already carries.
-/

namespace ThetLogos

/-- **The abstract correspondence.** Every `IsTRO` satisfies
the pinned standard ternary identities. The proof uses
nothing beyond the two carried associativity fields —
inside the carried axioms, the coincidence is exact. -/
theorem tro_correspondence_abstract (T : Type*) [Mul T] [Star T] [IsTRO T] :
    StandardTernaryIdentities T :=
  fun a b c d e => ⟨IsTRO.assoc1 a b c d e, IsTRO.assoc2 a b c d e⟩

/-- **The scalar correspondence.** The in-tree scalar
ternary product `ternary a b c = a * star b * c` satisfies
both standard ternary identities — the two associativity
theorems already proved in `ThetLogos.TRO`, paired. -/
theorem tro_correspondence_scalar (a b c d e : ℂ) :
    ternary (ternary a b c) d e = ternary a (ternary d c b) e ∧
      ternary (ternary a b c) d e = ternary a b (ternary c d e) :=
  ⟨ternary_assoc_scalar a b c d e, ternary_assoc_scalar' a b c d e⟩

/-- **The matrix correspondence.** The in-tree matrix
ternary product `ternaryMat a b c = a * bᴴ * c` satisfies
both standard ternary identities — the two associativity
theorems already proved in `ThetLogos.TRO`, paired. This
is the concrete TRO seat of Concordance mapping #1. -/
theorem tro_correspondence_matrix {n : ℕ}
    (a b c d e : Matrix (Fin n) (Fin n) ℂ) :
    ternaryMat (ternaryMat a b c) d e = ternaryMat a (ternaryMat d c b) e ∧
      ternaryMat (ternaryMat a b c) d e = ternaryMat a b (ternaryMat c d e) :=
  ⟨ternaryMat_assoc a b c d e, ternaryMat_assoc2 a b c d e⟩

end ThetLogos


/-!
## Brick 2 — the seam, located

The witness is the scaled norm `N(a) = 2‖a‖` on the scalar
model. It is a genuine norm (definite, triangular,
absolutely homogeneous) and it even satisfies the standard
ternary contraction — but at `a = 1` the cubic identity
reads `2 = 8`. So the cubic norm law is not determined by
the carried associativity axioms together with the rest of
the norm package: the encompassment stops exactly at the
cubic norm identity, as predicted. The seam is located by
exhibit, not by assertion.
-/

namespace ThetLogos

/-- **The seam witness: the scaled norm.** `N(a) = 2‖a‖` —
twice the standard absolute value on `ℂ`. A genuine norm
reading (proved below), chosen because rescaling a norm
preserves every norm law in `NormReading` while moving
the cubic identity's two sides apart by different powers
of the scale. -/
noncomputable def troScaledNorm (a : ℂ) : ℝ :=
  2 * ‖a‖

/-- The scaled norm is nonnegative. -/
theorem troScaledNorm_nonneg (a : ℂ) : 0 ≤ troScaledNorm a :=
  mul_nonneg (by norm_num) (norm_nonneg a)

/-- The scaled norm is definite: it vanishes exactly at
`0`. -/
theorem troScaledNorm_eq_zero (a : ℂ) : troScaledNorm a = 0 ↔ a = 0 := by
  simp [troScaledNorm]

/-- The scaled norm satisfies the triangle inequality. -/
theorem troScaledNorm_add_le (a b : ℂ) :
    troScaledNorm (a + b) ≤ troScaledNorm a + troScaledNorm b := by
  unfold troScaledNorm
  have h := norm_add_le a b
  linarith [h]

/-- The scaled norm is absolutely homogeneous for complex
scalars. -/
theorem troScaledNorm_smul (z a : ℂ) :
    troScaledNorm (z • a) = ‖z‖ * troScaledNorm a := by
  unfold troScaledNorm
  rw [norm_smul]
  ring

/-- The scaled norm satisfies the standard ternary
contraction for the scalar ternary product:
`N (ternary a b c) ≤ N a * N b * N c`. (The left side is
`2‖a‖‖b‖‖c‖`; the right side is `8‖a‖‖b‖‖c‖`.) -/
theorem troScaledNorm_ternary_le (a b c : ℂ) :
    troScaledNorm (ternary a b c) ≤
      troScaledNorm a * troScaledNorm b * troScaledNorm c := by
  have hnorm : ‖ternary a b c‖ = ‖a‖ * ‖b‖ * ‖c‖ := by
    simp only [ternary, norm_mul, norm_star]
  unfold troScaledNorm
  rw [hnorm]
  have h0 : (0 : ℝ) ≤ ‖a‖ * ‖b‖ * ‖c‖ := by positivity
  have hR : (2 * ‖a‖) * (2 * ‖b‖) * (2 * ‖c‖)
      = 8 * (‖a‖ * ‖b‖ * ‖c‖) := by ring
  rw [hR]
  exact mul_le_mul_of_nonneg_right (by norm_num) h0

/-- **The cubic identity fails for the scaled norm.** At
`a = 1`: `ternary 1 1 1 = 1`, so the identity would read
`troScaledNorm 1 = (troScaledNorm 1)^3`, i.e. `2 = 8`. -/
theorem troScaledNorm_cubic_fails : ¬ CubicNormIdentity troScaledNorm := by
  intro h
  have h1 := h 1
  have hL : troScaledNorm (ternary 1 1 1) = 2 := by
    norm_num [troScaledNorm, ternary]
  have hR : troScaledNorm (1 : ℂ) = 2 := by
    norm_num [troScaledNorm]
  rw [hL, hR] at h1
  norm_num at h1

/-- **THE SEAM STATEMENT, proved.** The scaled norm is a
genuine norm reading on the scalar TRO model — definite,
triangular, absolutely homogeneous, ternary-contractive —
and it fails the standard cubic norm identity. The
carried associativity axioms therefore do not determine
the cubic norm law: **the seam is located exactly where
the prediction put it, at the norm axioms** — exhibited
on the scalar seat, with the full norm package minus the
cubic identity in hand. K-TRO-SEAM does not fire: Brick 1
proved the coincidence inside the carried axioms. -/
theorem norm_seam_statement : NormSeamStatement :=
  ⟨troScaledNorm,
    ⟨troScaledNorm_nonneg, troScaledNorm_eq_zero, troScaledNorm_add_le,
      troScaledNorm_smul, troScaledNorm_ternary_le⟩,
    troScaledNorm_cubic_fails⟩

end ThetLogos
