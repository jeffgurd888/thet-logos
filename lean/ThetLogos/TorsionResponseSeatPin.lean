import ThetLogos.TernaryTetSeatPin

/-!
# TorsionResponseSeatPin — TST-02 EC-2: the finite torsion
response of the ternary seat

**NO CLAIM. Dials 1/4, moved 0. Zero sorry. The strict census
moves only at parent integration. This file is built in an
isolated worktree on top of EC-1 (`TernaryTetSeatPin`); it is
not integrated.**

## The ruling this brick builds under

Zero, 2026-12-19 22:38 EST: "Rule it: the pair is the source,
Einstein–Cartan first." His ruling on the gated chair question,
22:43 EST, sharpened the naming gate for this brick: EC-2 earns
the name **Einstein–Cartan torsion** only if it reproduces
antisymmetric frame-contorsion / spin-source coupling structure
— not a relabeled commutator. Scope of record:
`seeing-scope-tst-02-ec-shadow-2026-12-19.md`. The price for
EC-2, from that scope: a finite response defined algebraically
from the ternary's charge density — algebraic in the source, not
propagated — with theorems owed: response `= 0` iff the source
density vanishes at the seat; the response is exactly the priced
function of the density, no hidden terms.

## Why the name is earned at this seat — the proved properties

The word "torsion" is used in this file under the ruling's
naming gate, and it is earned by the following properties, every
one of them a kernel-checked theorem below — the name follows
the proofs, per K-EC-COSTUME:

1. **Ternary, not binary.** The response is the antisymmetric
   part of EC-1's ternary bracket, with the Tet mediator in the
   middle slot: `torsionResp x z = [x, M, z] − [z, M, x]`. It is
   not an expression in the pair's binary algebra — proved, not
   asserted: EC-1 characterized `pairSpan` as *exactly* the
   pair's binary algebra (sums, scalar multiples, products of
   pair data never leave it), and `torsionResp_not_mem_pairSpan`
   proves the response **leaves `pairSpan` whenever the source
   is nonzero**. No relabeled commutator, and no other binary
   expression in the pair, can equal it: every such expression
   stays in the span. `torsionResp_not_product_determined`
   sharpens this: the response is not even a function of the
   pair's product — two pairs with the *same* product
   (`A, A†` versus `A·A†, 1`) carry different responses.
2. **Antisymmetric.** `torsionResp_antisymm`:
   `torsionResp z x = − torsionResp x z` — the outer-slot
   antisymmetry that is the finite shadow of contorsion's
   antisymmetric frame indices.
3. **Algebraic in the source.** The source is the pair's
   spin/charge density `torsionSource X Z = X * Z − Z * X` (on
   the pair's generators it is the charge itself:
   `torsionSource A A† = 4σ₃`, by EC-1's `pair_commutator`).
   The closed form (`torsionResp_pairEmb`) is
   `torsionResp (emb X) (emb Z) = torsionSource X Z ⊗ₖ σ₃`:
   the response **is** the source density, carried by the
   mediator into the ternary's σ₃ channel — one Kronecker
   product, no dynamics, no propagation, no differential
   operator, no hidden terms. This mirrors, as cited context
   (Register 2), real Einstein–Cartan theory, where torsion is
   algebraically constrained by spin density rather than being
   a propagated field.
4. **Source-vanishing, both directions.**
   `torsionResp_eq_zero_iff`: the response at a pair state is
   zero iff the source density is zero.
5. **Exhibited, nonzero.** At the generators,
   `torsionResp_pair_generators`:
   `torsionResp (emb A) (emb A†) = (4 • σ₃) ⊗ₖ σ₃ ≠ 0`.

## Pre-registered kills — tested, outcomes on the face

* **K-EC-COSTUME — the response is a costume.** Fires if the
  response is a relabeled commutator / pair-binary data, lacks
  the proved antisymmetry, or does not actually involve the
  mediator. TESTED, DOES NOT FIRE: the response is *defined*
  through the ternary bracket (the mediator is in its
  definition, not its commentary); the antisymmetry is proved
  (`torsionResp_antisymm`); and
  `torsionResp_not_mem_pairSpan` proves its values leave the
  pair's entire binary algebra whenever the source is nonzero —
  the exact opposite of a binary relabeling.
* **K-EC-TERNARY — standing.** Nothing here reintroduces
  σ₃-of-the-pair as a third slot. The mediator is EC-1's,
  already seated; the σ₃ in the closed form is the ternary
  channel's own factor, delivered by EC-1's
  `ternaryTet_pairEmb`, not a new slot.
* **K-EC-SEC — standing.** Nothing in this file derives a
  stress-energy tensor or `ρ + 3p < 0`. Both remain FRONTIER.

## The fork this brick does NOT touch

Chair question 3 — whether the torsion response vanishes
exactly at detailed balance (ledger 443's hinge,
`σ = 0 ↔ DetailedBalance`), or stands as an independent
response — is **Zero's, and it is NOT decided here**. The core
response is built so it presupposes neither answer: its
vanishing is characterized against the source density alone
(`torsionResp_eq_zero_iff`), and this file proves and disproves
no relation to ledger 443's hinge.

## The fence, on its face — what this seat stands on

Finite seat only: EC-1's 4×4 joint carrier over `ℂ`, explicit
matrices, the pair states and their embeddings. The Einstein–
Cartan background (torsion algebraically constrained by spin
density; contorsion antisymmetry) is **cited physics, Register
2** — context for the naming gate, not a result of this file.
No continuum connection, no tetrad, **no Cartan structure
equations claimed as such**, no Einstein–Cartan field equations,
no `T_μν`, no SEC. The response seated here is the finite
algebraic shadow of torsion at this one seat, under the proved
properties listed above — and nothing more is claimed. NO CLAIM.
-/

namespace ThetLogos

open Matrix
open scoped Kronecker

/-- **The source: the pair's spin/charge density** of an ordered
pair of pair-states — their commutator. On the pair's generators
this is the charge itself (`torsionSource A A† = 4σ₃`, by
`pair_commutator`). This is the density the response is
algebraic in: in the closed form below, the response is this
source and nothing else, carried into the ternary channel. -/
def torsionSource (X Z : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  X * Z - Z * X

/-- **The finite torsion response** on EC-1's joint carrier: the
antisymmetric part of the ternary bracket under swapping the
outer slots, with the Tet mediator in the middle slot:
`[x, M, z] − [z, M, x]`. The mediator is in the definition —
a response built from the pair's binary operations alone cannot
take this form (and, by `torsionResp_not_mem_pairSpan`, cannot
reach its values either). -/
def torsionResp (x z : TetCarrier) : TetCarrier :=
  ternaryTet x z - ternaryTet z x

/-- **Antisymmetry.** Swapping the outer slots negates the
response — the finite shadow of contorsion's antisymmetric
frame indices, proved at the seat. -/
theorem torsionResp_antisymm (x z : TetCarrier) :
    torsionResp z x = - torsionResp x z := by
  rw [torsionResp, torsionResp, neg_sub]

/-- The source density is itself antisymmetric in the pair —
the response inherits its antisymmetry from the source through
the closed form, as well as from the bracket directly. -/
theorem torsionSource_antisymm (X Z : Matrix (Fin 2) (Fin 2) ℂ) :
    torsionSource Z X = - torsionSource X Z := by
  rw [torsionSource, torsionSource, neg_sub]

/-- **The closed form (algebraicity).** At pair states, the
response is exactly the source density carried by the mediator
into the ternary's σ₃ channel: one Kronecker product of the
source with `σ₃`, the σ₃ being the one EC-1's bracket itself
delivers (`ternaryTet_pairEmb`). No hidden terms, no dynamics:
the response is a direct algebraic function of the source. -/
theorem torsionResp_pairEmb (X Z : Matrix (Fin 2) (Fin 2) ℂ) :
    torsionResp (pairEmb X) (pairEmb Z)
      = torsionSource X Z ⊗ₖ pairSigma3 := by
  rw [torsionResp, ternaryTet_pairEmb, ternaryTet_pairEmb, torsionSource]
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [Matrix.sub_apply, Matrix.kronecker_apply]
  ring

/-- **Source-vanishing, both directions.** The response at a
pair state is zero iff the source density is zero. (The forward
direction reads the source off the `(·, 0)` context entries of
the closed form, where `σ₃` contributes a factor `1`.) -/
theorem torsionResp_eq_zero_iff (X Z : Matrix (Fin 2) (Fin 2) ℂ) :
    torsionResp (pairEmb X) (pairEmb Z) = 0
      ↔ torsionSource X Z = 0 := by
  rw [torsionResp_pairEmb]
  constructor
  · intro h
    ext a b
    have h1 := congrFun (congrFun h (a, 0)) (b, 0)
    simp only [Matrix.kronecker_apply, Matrix.zero_apply] at h1
    have hσ : pairSigma3 (0 : Fin 2) (0 : Fin 2) = 1 := by
      simp [pairSigma3]
    rw [hσ, mul_one] at h1
    simpa [Matrix.zero_apply] using h1
  · intro h
    rw [h]
    simp

/-- **The response leaves the pair's binary algebra.** Whenever
the source density is nonzero, the response is **not** in
`pairSpan` — and EC-1's `mem_pairSpan_iff` characterizes
`pairSpan` as exactly the embedded pair operators, closed under
sums, scalar multiples, and products (`pairSpan_mul_mem`). So
no expression built from the pair by binary operations — no
relabeled commutator among them — can equal this response. This
is the theorem K-EC-COSTUME is tested against. (Proof: if the
closed form `S ⊗ₖ σ₃` equaled a pair-only operator `W ⊗ₖ 1`,
its two context-diagonal entries would give `S a b = W a b` and
`−S a b = W a b` at every entry, forcing `S = 0`.) -/
theorem torsionResp_not_mem_pairSpan
    {X Z : Matrix (Fin 2) (Fin 2) ℂ} (h : torsionSource X Z ≠ 0) :
    torsionResp (pairEmb X) (pairEmb Z) ∉ pairSpan := by
  rw [torsionResp_pairEmb]
  intro hmem
  rw [mem_pairSpan_iff] at hmem
  obtain ⟨W, hW⟩ := hmem
  apply h
  ext a b
  have h1 := congrFun (congrFun hW (a, 0)) (b, 0)
  have h2 := congrFun (congrFun hW (a, 1)) (b, 1)
  have hσ0 : pairSigma3 (0 : Fin 2) (0 : Fin 2) = 1 := by
    simp [pairSigma3]
  have hσ1 : pairSigma3 (1 : Fin 2) (1 : Fin 2) = -1 := by
    simp [pairSigma3]
  simp only [pairEmb, Matrix.kronecker_apply, hσ0, hσ1,
    Matrix.one_apply_eq, mul_one, mul_neg] at h1 h2
  -- h1 : S a b = W a b and h2 : -(S a b) = W a b, up to simp normal
  -- form; either way the source entry is forced to zero:
  have h3 : torsionSource X Z a b = 0 := by
    linear_combination (h1 - h2) / 2
  simpa [Matrix.zero_apply] using h3

/-- **The exhibited response at the generators.** The pair's
own `A, A†` carry the charge as their source, and the response
is that charge carried into the ternary channel:
`(4 • σ₃) ⊗ₖ σ₃`. -/
theorem torsionResp_pair_generators :
    torsionResp (pairEmb pairA) (pairEmb pairAdag)
      = (4 • pairSigma3) ⊗ₖ pairSigma3 := by
  rw [torsionResp_pairEmb, torsionSource, pair_commutator]

/-- The exhibited response is nonzero — the source at the
generators is the charge `4σ₃ ≠ 0`, and source-vanishing is an
iff. -/
theorem torsionResp_pair_generators_ne :
    torsionResp (pairEmb pairA) (pairEmb pairAdag) ≠ 0 := by
  have hsrc : torsionSource pairA pairAdag ≠ 0 := by
    rw [torsionSource, pair_commutator]
    intro hzero
    have h1 := congrFun (congrFun hzero (0 : Fin 2)) (0 : Fin 2)
    simp [pairSigma3] at h1
  exact fun hcon =>
    hsrc ((torsionResp_eq_zero_iff pairA pairAdag).mp hcon)

/-- **The response is not determined by the pair's product.**
The pairs `(A, A†)` and `(A * A†, 1)` have the *same* binary
product, but different responses — the first is the exhibited
nonzero response, the second vanishes (its source is a
commutator with `1`). So the response sees strictly more than
the pair's binary product data: it is the ternary bracket's
antisymmetric content, not a function of binary data. -/
theorem torsionResp_not_product_determined :
    ∃ X Z X' Z' : Matrix (Fin 2) (Fin 2) ℂ,
      X * Z = X' * Z'
        ∧ torsionResp (pairEmb X) (pairEmb Z)
          ≠ torsionResp (pairEmb X') (pairEmb Z') := by
  refine ⟨pairA, pairAdag, pairA * pairAdag, 1, by simp, ?_⟩
  have h2 : torsionResp (pairEmb (pairA * pairAdag)) (pairEmb 1)
      = 0 := by
    rw [torsionResp_eq_zero_iff]
    simp [torsionSource]
  intro heq
  exact torsionResp_pair_generators_ne (heq.trans h2)

/-- **The torsion response seat, assembled.** The response is
the ternary bracket's antisymmetric part (mediator in the
middle slot); at pair states it is exactly the spin/charge
source density carried into the ternary's σ₃ channel; it
vanishes iff the source vanishes; it leaves the pair's binary
algebra whenever the source is nonzero; it is not determined
by the pair's product; and at the generators it is the
exhibited `(4 • σ₃) ⊗ₖ σ₃ ≠ 0`. The name "torsion" is carried
at this seat on exactly these proved properties — and nothing
more is claimed. -/
theorem torsionResponseSeat_verdict :
    (∀ x z : TetCarrier, torsionResp z x = - torsionResp x z)
    ∧ (∀ X Z : Matrix (Fin 2) (Fin 2) ℂ,
        torsionResp (pairEmb X) (pairEmb Z)
          = torsionSource X Z ⊗ₖ pairSigma3)
    ∧ (∀ X Z : Matrix (Fin 2) (Fin 2) ℂ,
        torsionResp (pairEmb X) (pairEmb Z) = 0
          ↔ torsionSource X Z = 0)
    ∧ (∀ X Z : Matrix (Fin 2) (Fin 2) ℂ,
        torsionSource X Z ≠ 0
          → torsionResp (pairEmb X) (pairEmb Z) ∉ pairSpan)
    ∧ torsionResp (pairEmb pairA) (pairEmb pairAdag)
        = (4 • pairSigma3) ⊗ₖ pairSigma3
    ∧ torsionResp (pairEmb pairA) (pairEmb pairAdag) ≠ 0 :=
  ⟨torsionResp_antisymm, torsionResp_pairEmb,
   torsionResp_eq_zero_iff,
   fun _X _Z h => torsionResp_not_mem_pairSpan h,
   torsionResp_pair_generators, torsionResp_pair_generators_ne⟩

end ThetLogos
