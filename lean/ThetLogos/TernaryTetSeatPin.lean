import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# TernaryTetSeatPin — TST-02 EC-1: the ternary seat, third slot =
the Tet (ledger 450)

**NO CLAIM. Dials 1/4, moved 0. Zero sorry. The strict census moves
only at parent integration.**

## The ruling this brick builds under

Zero, 2026-12-19 22:38 EST: "Rule it: the pair is the source,
Einstein–Cartan first" — the thermal-charge source is the adjoint
nilpotent pair `(A, A†)`, `[A, A†] = 4σ₃`; gravity emerges through
the pair's coupling, not added afterward; Einstein–Cartan first,
PT/Krein a separate branch. His seeing, same evening, verbatim:
"I keep seeing pair and in my minds eye it's an Adjoint ternary" /
"and the ternary adjointness creates the torsion" / "curvature".
Scope of record: `seeing-scope-tst-02-ec-shadow-2026-12-19.md`.

His ruling on the gated chair question, 2026-12-19 22:43 EST:
EC-1's third slot is **the Tet itself** — a distinct mediating
slot NOT algebraically reducible to `span{A, A†, [A, A†], I}`.
σ₃ is rejected (it is already the pair's commutator — zero
independent content), the identity face is rejected (a mere unit
adjoinment), and any state is rejected (a state is not a slot).
Exhibit an operator outside that span, or K-EC-TERNARY kills
EC-1 at the seat.

The desk consequence, flagged to Zero 22:43 EST and standing:
`{A, A†, σ₃, I}` is a basis of `M₂(ℂ)` — the span is the whole
2×2 pair seat, so no exhibit exists inside it. The Tet slot
therefore lives on a strictly larger carrier. This brick builds
that carrier: the joint carrier `Fin 2 × Fin 2` (pair factor ⊗
context factor), the pair embedded as `X ↦ X ⊗ₖ 1`, and the
mediator seated on the context factor.

## Cited vs constructed, on the face

The Pauli matrices and their algebra are **cited external**
(Register 2, textbook). The seat is ours only as **constructed
in-tree**: explicit finite matrices over `ℂ`, the joint carrier,
the exhibited mediator, and its irreducibility — all
kernel-checked here. The Kronecker API (`Matrix.kronecker`,
`Matrix.mul_kronecker_mul`, `Matrix.conjTranspose_kronecker`,
and the linearity lemmas) is Mathlib's, named here as ground.

## What this brick proves

* **EC-0, the ground floor (folded in, counted as ground).**
  The pair seat at `M₂(ℂ)`: `pairA = 2σ₊`, `pairAdag = 2σ₋`
  (and `pairAdag` is proved to be `pairAᴴ`, so the † is honest),
  `pairSigma3 = σ₃`, with the closed table `A² = 0`,
  `(A†)² = 0`, `[A, A†] = 4σ₃`, `σ₃² = 1`.
* **The exhibit (the Tet slot).** The mediator is
  `tetMediator = 1 ⊗ₖ σ₃` — the context factor's own charge
  operator, acting on the context slot alone. The coordinate
  functional `tetCoord Y = Y (0,0) (0,0) − Y (0,1) (0,1)`
  vanishes on every pair-only operator `X ⊗ₖ 1`
  (`tetCoord_pairEmb`) and takes the value `2` on the mediator
  (`tetCoord_mediator`). Hence **`tetMediator ∉ pairSpan`**
  (`tetMediator_not_mem_pairSpan`): the mediator is not a
  combination of the embedded pair data. The exhibit is a proof,
  not an assertion.
* **The pair span is exactly the pair's binary algebra.**
  `mem_pairSpan_iff`: `Y ∈ pairSpan ↔ ∃ X, Y = pairEmb X` —
  every embedded pair operator is an explicit combination of the
  four generators (`pairEmb_mem_pairSpan`, coefficients read off
  the entries of `X`), and nothing else is in the span. The span
  is closed under the binary product (`pairSpan_mul_mem`, via
  `pairEmb_mul`): sums, scalar multiples, and products of pair
  expressions never leave it.
* **The ternary bracket.** `[x, M, z] = x * M * z` with the
  mediator in the middle slot (`ternaryTet`). Proved at the
  seat: linearity in each outer slot
  (`ternaryTet_add_left/right`, `ternaryTet_smul_left/right`);
  the adjoint symmetry — starring the bracket swaps the outer
  slots (`ternaryTet_conjTranspose`, using the mediator's
  self-adjointness `tetMediator_conjTranspose`); the TRO
  para-associativity (`ternaryTet_paraAssoc`); and its value on
  pair arguments (`ternaryTet_pairEmb`):
  `[emb X, M, emb Z] = (X * Z) ⊗ₖ σ₃`. **The ternary content is
  real:** already at the identity,
  `ternaryTet 1 1 = tetMediator ∉ pairSpan`
  (`ternaryTet_one_one`, `ternaryTet_one_one_not_mem_pairSpan`)
  — the bracket reaches, at its simplest arguments, a value the
  pair's entire binary algebra cannot reach.

`ternaryTetSeat_verdict` assembles all of it.

## Pre-registered kills — tested, outcomes on the face

* **K-EC-TERNARY — the third slot is redundant.** If no
  operator outside `span{A, A†, [A, A†], I}` could be exhibited
  carrying a genuinely ternary bracket, EC-1 dies at the seat.
  TESTED, DOES NOT FIRE: `tetMediator_not_mem_pairSpan` is the
  exhibit, kernel-proved by the coordinate functional; and
  `ternaryTet_one_one_not_mem_pairSpan` shows the bracket's
  values genuinely leave the pair span — the third slot carries
  content the pair alone does not.
* **K-EC-COSTUME — names before proofs.** Not engaged by this
  brick: no response in this file is named torsion or curvature.
  Those names are EC-2's and EC-3's to earn, under the gates
  Zero sharpened 22:43 EST.
* **K-EC-SEC — standing.** Nothing in this file derives a
  stress-energy tensor or `ρ + 3p < 0`. Both remain FRONTIER
  regardless of this brick's outcome.
* **K-EC-EMERGE** is EC-4's kill; it is not tested here and
  nothing in this brick pre-judges it.

## The fence, on its face — what this seat stands on

Finite seat only: a 2×2 pair seat and a 4×4 joint carrier over
`ℂ`, explicit matrices, finite sums only in the matrix product.
The Tet slot here is the **formal mediating slot of this seat**:
the context factor's charge operator seated in the bracket's
middle slot, irreducible to the pair span by proof. Its physical
scope is bounded to the seat — no continuum, no tetrad, no
Einstein–Cartan field equations, no torsion or curvature claim,
nothing toward any official statement. The brick's choices,
stated on its face (the remaining chair questions are Zero's
alone and are NOT decided here): the joint carrier is pair ⊗
context with the pair on the left factor; the exhibited mediator
is the context factor's `σ₃`. NO CLAIM.
-/

namespace ThetLogos

open Matrix
open scoped Kronecker

/-- **The pair, raising half:** `A = 2σ₊`, the nilpotent ladder
operator of the EC-0 ground floor. The Pauli matrices are cited
external (Register 2); this explicit finite matrix is the seat
as constructed in-tree. -/
def pairA : Matrix (Fin 2) (Fin 2) ℂ := !![0, 2; 0, 0]

/-- **The pair, lowering half:** `A† = 2σ₋`. Proved below to be
`pairAᴴ` (`pairAdag_eq_conjTranspose`), so the dagger in the
pair's name is the actual conjugate transpose, not a label. -/
def pairAdag : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 2, 0]

/-- **The charge:** `σ₃`, the diagonal of the pair seat. By
Zero's ruling of 2026-12-19 22:43 EST it is NOT the ternary's
third slot — it is already `[A, A†]/4`, inside the pair's span.
It appears in this brick as the pair's commutator value and as
the context factor's operator inside the mediator. -/
def pairSigma3 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- **EC-0 ground floor:** `A² = 0`. -/
theorem pairA_sq : pairA * pairA = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairA, Matrix.mul_apply, Fin.sum_univ_two]

/-- **EC-0 ground floor:** `(A†)² = 0`. -/
theorem pairAdag_sq : pairAdag * pairAdag = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairAdag, Matrix.mul_apply, Fin.sum_univ_two]

/-- **EC-0 ground floor:** `σ₃² = 1`. -/
theorem pairSigma3_sq : pairSigma3 * pairSigma3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairSigma3, Matrix.mul_apply, Fin.sum_univ_two]

/-- **EC-0 ground floor — the pair's commutator is the charge:**
`[A, A†] = 4σ₃`. This is the thermal charge of Zero's ruling,
and it is exactly why σ₃ cannot be the third slot: it is
generated by the pair itself. -/
theorem pair_commutator :
    pairA * pairAdag - pairAdag * pairA = 4 • pairSigma3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairA, pairAdag, pairSigma3, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul] <;> norm_num

/-- The lowering half is the conjugate transpose of the raising
half: the pair `(A, A†)` is an honest adjoint pair. -/
theorem pairAdag_eq_conjTranspose : pairAdag = pairAᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairA, pairAdag, Matrix.conjTranspose_apply]

/-- **The joint carrier:** operators on `Fin 2 × Fin 2` — the
pair factor (left) jointly with the context factor (right).
Strictly larger than the pair seat; the Tet slot lives here. -/
abbrev TetCarrier := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-- **The pair's embedding into the joint carrier:** the pair
acts on its factor, the context idles. Every value of this map
is a "pair-only" operator. -/
def pairEmb (X : Matrix (Fin 2) (Fin 2) ℂ) : TetCarrier :=
  X ⊗ₖ 1

/-- **The Tet slot: the mediator.** The context factor's own
charge operator `1 ⊗ₖ σ₃`, acting on the context slot alone.
By Zero's ruling the third slot must not be reducible to the
pair span; that this one is not is proved below
(`tetMediator_not_mem_pairSpan`), not asserted. -/
def tetMediator : TetCarrier :=
  (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pairSigma3

/-- **The pair span named in the ruling:**
`span{A, A†, [A, A†], I}` carried into the joint carrier by the
embedding — the span of the four embedded generators
`pairEmb pairA`, `pairEmb pairAdag`, `pairEmb (4 • σ₃)`,
`pairEmb 1`. -/
def pairSpan : Submodule ℂ TetCarrier :=
  Submodule.span ℂ {pairEmb pairA, pairEmb pairAdag, pairEmb (4 • pairSigma3), pairEmb 1}

/-- `σ₃` is self-adjoint. -/
theorem pairSigma3_conjTranspose : pairSigma3ᴴ = pairSigma3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairSigma3, Matrix.conjTranspose_apply]

/-- The mediator is self-adjoint — the fact the bracket's
adjoint symmetry stands on. -/
theorem tetMediator_conjTranspose : tetMediatorᴴ = tetMediator := by
  simp [tetMediator, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    pairSigma3_conjTranspose]

/-- The embedding preserves addition. -/
theorem pairEmb_add (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    pairEmb (X + Y) = pairEmb X + pairEmb Y := Matrix.add_kronecker X Y 1

/-- The embedding preserves scalar multiplication. -/
theorem pairEmb_smul (c : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    pairEmb (c • X) = c • pairEmb X := Matrix.smul_kronecker c X 1

/-- The embedding preserves subtraction. -/
theorem pairEmb_sub (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    pairEmb (X - Y) = pairEmb X - pairEmb Y := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [pairEmb, Matrix.sub_apply]
  ring

/-- The embedding preserves the product: it is the pair's
algebra, carried into the joint carrier. -/
theorem pairEmb_mul (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    pairEmb (X * Y) = pairEmb X * pairEmb Y := by
  rw [pairEmb, pairEmb, pairEmb, ← Matrix.mul_kronecker_mul, mul_one]

/-- The pair's commutator, embedded: the charge of the ground
floor, seen inside the joint carrier. -/
theorem pairEmb_pair_commutator :
    pairEmb pairA * pairEmb pairAdag - pairEmb pairAdag * pairEmb pairA
      = pairEmb (4 • pairSigma3) := by
  rw [← pairEmb_mul, ← pairEmb_mul, ← pairEmb_sub, pair_commutator]

/-- **The coordinate functional** that separates the mediator
from the pair span: the `(0,0)|(0,0)` entry minus the
`(0,1)|(0,1)` entry of the joint carrier. On a pair-only
operator `X ⊗ₖ 1` both entries equal `X 0 0`; on the mediator
they are `1` and `-1`. -/
def tetCoord : TetCarrier →ₗ[ℂ] ℂ where
  toFun Y := Y (0, 0) (0, 0) - Y (0, 1) (0, 1)
  map_add' Y Z := by simp [Matrix.add_apply]; ring
  map_smul' c Y := by simp [Matrix.smul_apply, smul_eq_mul]; ring

/-- The functional vanishes on every embedded pair operator. -/
theorem tetCoord_pairEmb (X : Matrix (Fin 2) (Fin 2) ℂ) :
    tetCoord (pairEmb X) = 0 := by
  simp [tetCoord, pairEmb]

/-- The functional takes the value `2` on the mediator. -/
theorem tetCoord_mediator : tetCoord tetMediator = 2 := by
  simp [tetCoord, tetMediator, pairSigma3]
  norm_num

/-- **THE EXHIBIT.** The mediator is NOT in the pair span: it is
not a combination of the embedded `A`, `A†`, `[A, A†]`, `I`.
Proof: the pair span lies in the kernel of `tetCoord` (each
generator is an embedded pair operator, and `tetCoord` vanishes
on all of those), while `tetCoord tetMediator = 2 ≠ 0`. This is
the exhibit Zero's ruling demanded — an operator outside
`span{A, A†, [A, A†], I}`, kernel-proved. K-EC-TERNARY is tested
against exactly this statement and does not fire. -/
theorem tetMediator_not_mem_pairSpan : tetMediator ∉ pairSpan := by
  intro h
  have hsub : pairSpan ≤ LinearMap.ker tetCoord := by
    rw [pairSpan, Submodule.span_le]
    intro Y hY
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hY
    rcases hY with rfl | rfl | rfl | rfl <;>
      simp [LinearMap.mem_ker, tetCoord_pairEmb]
  have hker := hsub h
  rw [LinearMap.mem_ker, tetCoord_mediator] at hker
  exact two_ne_zero hker

/-- Every embedded pair operator is a combination of the four
generators, with explicit coefficients read off the entries of
`X`: the `(0,1)` entry prices `A`, the `(1,0)` entry prices
`A†`, the diagonal split prices `4σ₃` and `I`. This is the
2×2 basis statement of the ground floor, doing its work in the
joint carrier. -/
theorem pairEmb_mem_pairSpan (X : Matrix (Fin 2) (Fin 2) ℂ) :
    pairEmb X ∈ pairSpan := by
  have hX : pairEmb X = (X 0 1 / 2) • pairEmb pairA + (X 1 0 / 2) • pairEmb pairAdag
      + ((X 0 0 - X 1 1) / 8) • pairEmb (4 • pairSigma3)
      + ((X 0 0 + X 1 1) / 2) • pairEmb 1 := by
    ext ⟨i, k⟩ ⟨j, l⟩
    fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
      simp [pairEmb, pairA, pairAdag, pairSigma3, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul] <;> ring
  rw [hX]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_))
    (Submodule.smul_mem _ _ ?_)) (Submodule.smul_mem _ _ ?_) <;>
    exact Submodule.subset_span (by simp)

/-- **The pair span is exactly the embedded pair operators.**
Nothing is in the span except pair-only operators, and every
pair-only operator is in it. Together with
`pairSpan_mul_mem`, this pins the pair's binary algebra
exactly: it is this span, no more. -/
theorem mem_pairSpan_iff {Y : TetCarrier} :
    Y ∈ pairSpan ↔ ∃ X, Y = pairEmb X := by
  constructor
  · intro h
    refine Submodule.span_induction (s := {pairEmb pairA, pairEmb pairAdag,
      pairEmb (4 • pairSigma3), pairEmb 1}) ?_ ?_ ?_ ?_ h
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨pairA, rfl⟩
      · exact ⟨pairAdag, rfl⟩
      · exact ⟨4 • pairSigma3, rfl⟩
      · exact ⟨1, rfl⟩
    · exact ⟨0, by simp [pairEmb]⟩
    · rintro x y - - ⟨X, rfl⟩ ⟨Y, rfl⟩
      exact ⟨X + Y, (pairEmb_add X Y).symm⟩
    · rintro c x - ⟨X, rfl⟩
      exact ⟨c • X, (pairEmb_smul c X).symm⟩
  · rintro ⟨X, rfl⟩
    exact pairEmb_mem_pairSpan X

/-- **The pair span is closed under the binary product.** Any
binary expression in the embedded pair — sums, scalar
multiples, products — evaluates inside the span. This is the
closure half of the ternary-content statement: what the pair's
binary operations can reach is exactly the span, and the
bracket (below) leaves it. -/
theorem pairSpan_mul_mem {X Y : TetCarrier} (hX : X ∈ pairSpan) (hY : Y ∈ pairSpan) :
    X * Y ∈ pairSpan := by
  obtain ⟨X', rfl⟩ := mem_pairSpan_iff.mp hX
  obtain ⟨Y', rfl⟩ := mem_pairSpan_iff.mp hY
  rw [← pairEmb_mul]
  exact pairEmb_mem_pairSpan _

/-- **The ternary bracket.** `[x, M, z] = x * M * z`: the TRO
form, with the Tet slot — the mediator — in the middle slot.
The outer slots are the bracket's arguments; the middle slot is
the seat's mediating operator, fixed by the seat. -/
def ternaryTet (x z : TetCarrier) : TetCarrier := x * tetMediator * z

/-- The bracket is linear in its left outer slot. -/
theorem ternaryTet_add_left (x₁ x₂ z : TetCarrier) :
    ternaryTet (x₁ + x₂) z = ternaryTet x₁ z + ternaryTet x₂ z := by
  simp [ternaryTet, add_mul]

/-- The bracket is linear in its right outer slot. -/
theorem ternaryTet_add_right (x z₁ z₂ : TetCarrier) :
    ternaryTet x (z₁ + z₂) = ternaryTet x z₁ + ternaryTet x z₂ := by
  simp [ternaryTet, mul_add]

/-- The bracket is homogeneous in its left outer slot. -/
theorem ternaryTet_smul_left (c : ℂ) (x z : TetCarrier) :
    ternaryTet (c • x) z = c • ternaryTet x z := by
  simp [ternaryTet]

/-- The bracket is homogeneous in its right outer slot. -/
theorem ternaryTet_smul_right (c : ℂ) (x z : TetCarrier) :
    ternaryTet x (c • z) = c • ternaryTet x z := by
  simp [ternaryTet, mul_assoc]

/-- **Adjoint symmetry.** Starring the bracket swaps the outer
slots: `[x, M, z]ᴴ = [zᴴ, M, xᴴ]`. This is the TRO adjoint
symmetry at this seat, and it stands on the mediator's
self-adjointness (`tetMediator_conjTranspose`) — the middle
slot does not move under the star, which is what makes the
bracket an adjoint ternary rather than a bare triple product. -/
theorem ternaryTet_conjTranspose (x z : TetCarrier) :
    (ternaryTet x z)ᴴ = ternaryTet zᴴ xᴴ := by
  simp [ternaryTet, Matrix.conjTranspose_mul, tetMediator_conjTranspose, mul_assoc]

/-- **Para-associativity** — the ternary associativity law of a
TRO, at this seat: `[[x, M, y], M, z] = [x, M, [y, M, z]]`. -/
theorem ternaryTet_paraAssoc (x y z : TetCarrier) :
    ternaryTet (ternaryTet x y) z = ternaryTet x (ternaryTet y z) := by
  simp [ternaryTet, mul_assoc]

/-- **The bracket on pair arguments:** the bracket of two
embedded pair operators is the pair product, Kronecker the
mediator's context factor: `[emb X, M, emb Z] = (X * Z) ⊗ₖ σ₃`.
The pair factors multiply as the pair; the context factor is
where the mediator leaves its mark. -/
theorem ternaryTet_pairEmb (X Z : Matrix (Fin 2) (Fin 2) ℂ) :
    ternaryTet (pairEmb X) (pairEmb Z) = (X * Z) ⊗ₖ pairSigma3 := by
  have h1 : tetMediator * pairEmb Z = Z ⊗ₖ pairSigma3 := by
    rw [tetMediator, pairEmb, ← Matrix.mul_kronecker_mul, one_mul, Matrix.mul_one]
  rw [ternaryTet, mul_assoc, h1, pairEmb, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- At the identity arguments, the bracket is the mediator
itself. -/
theorem ternaryTet_one_one : ternaryTet 1 1 = tetMediator := by
  simp [ternaryTet]

/-- **The ternary content is real.** The bracket, already at
the identity arguments, reaches a value outside the pair span —
outside everything the pair's binary algebra (addition, scalar
multiplication, product; `pairSpan_mul_mem`) can produce. The
third slot is not notation: the bracket does with three slots
what the pair cannot do with two. -/
theorem ternaryTet_one_one_not_mem_pairSpan :
    ternaryTet 1 1 ∉ pairSpan := by
  rw [ternaryTet_one_one]
  exact tetMediator_not_mem_pairSpan

/-- **The ternary seat, assembled.** The EC-0 pair table on the
ground floor; the Tet exhibit (the mediator outside the pair
span); the pair span characterized as exactly the pair's binary
algebra; the bracket's adjoint symmetry and para-associativity;
and the bracket's reach outside the binary algebra at the
identity. The ternary seat stands, with the Tet in its third
slot — and nothing more claimed. -/
theorem ternaryTetSeat_verdict :
    pairA * pairA = 0
    ∧ pairAdag * pairAdag = 0
    ∧ pairA * pairAdag - pairAdag * pairA = 4 • pairSigma3
    ∧ pairSigma3 * pairSigma3 = 1
    ∧ tetMediator ∉ pairSpan
    ∧ (∀ Y : TetCarrier, Y ∈ pairSpan ↔ ∃ X, Y = pairEmb X)
    ∧ (∀ x z : TetCarrier, (ternaryTet x z)ᴴ = ternaryTet zᴴ xᴴ)
    ∧ (∀ x y z : TetCarrier,
        ternaryTet (ternaryTet x y) z = ternaryTet x (ternaryTet y z))
    ∧ ternaryTet 1 1 ∉ pairSpan :=
  ⟨pairA_sq, pairAdag_sq, pair_commutator, pairSigma3_sq,
    tetMediator_not_mem_pairSpan, @mem_pairSpan_iff,
    ternaryTet_conjTranspose, ternaryTet_paraAssoc,
    ternaryTet_one_one_not_mem_pairSpan⟩

end ThetLogos
