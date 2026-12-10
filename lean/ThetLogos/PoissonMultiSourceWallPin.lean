import Mathlib.Tactic
import ThetLogos.ThermalChargePoisson
import ThetLogos.DialTwoRatioSeatPin
import ThetLogos.DialTwoAncestryPin

/-!
# ThetLogos.PoissonMultiSourceWallPin — the multi-source wall (Brick MTEV1-W, lane grade)

Priced by the MT-EV-1 invention scope
(`~/workspace/your_files/mt-ev1-invention-scope-2026-12-08.md`, §3,
Brick MTEV1-W), under Zero's INVENT-TO-PROVE doctrine
(2026-12-08 14:44 EST). Lane-grade bank only; the census of
record is not moved by this brick.

**Grade, on the face: T5 WALL PIN · NO CLAIM · DIAL-INELIGIBLE ·
dials 1/4, dials move 0 · MT-EV-1 stays OPEN.**

## What this brick is

Route A1 of the scope — generalize Dial 2's two-source ratio
seat (Face 2) from two source components to a constant field
plus `n ≥ 2` deltas — is the one trace-passing route to a new
forcing from Poisson neutrality, and it proves the opposite of
what it hopes: `chargeSum` is linear, so the multi-source
family's total is the single combination `κ₀ * |V| + Σₖ κₖ`,
and Face 1 (`exists_potential_iff_sum_eq_zero`, cited, never
re-proved) makes the family's solvable set exactly the solution
set of ONE linear equation in `n + 1 ≥ 3` couplings. One
equation determines one linear combination and no more.
Declaration 5 (`multiSource_underdetermined`) is the wall in
kernel-checked form: at two distinct sites, for any prescribed
ratio value `r` for `κₐ / κ₀` (with `κ₀ ≠ 0`), two solvable
coupling assignments agree on the forced combination and differ
in that ratio — exhibited explicitly, the `b` coupling
absorbing the difference. Face 2 is the boundary case `n = 1`,
where one equation in two couplings IS a ratio; adding sources
dilutes the forcing, it cannot concentrate it. A1 is closed at
lane grade so no future attempt re-buys it.

## Honest grades, per declaration

- Declarations 1–2 are data and a predicate; they assert
  nothing.
- Declaration 3 is the family's arithmetic, stated once: a
  real but elementary proof by linearity of `chargeSum` over
  the in-tree totals (`ratioSeat_rho1_chargeSum`,
  `ratioSeat_rho2_chargeSum`, both `DialTwoAncestryPin`).
- **Declaration 4 is Face 1 restated at the family** — entered
  so the wall has its exact premise in one citable place, and
  graded as a restatement on this face: K-MTEV1-COSTUME stands
  over any larger reading of it.
- Declaration 5 is the wall (above).
- Declaration 6 is the ceiling card (definition, no theorem),
  carrying the scope §3 item 6 grade verbatim.
- Declaration 7 is the missing predecessor, frozen as a
  statement-shape (definition, NOT asserted, NOT proved,
  carrying no witness): the second forcing functional whose
  derived — not chosen — existence is what an MT-EV-1 attempt
  from this mechanism would need first (scope §2, I8).

## The pre-registered kills, on the face (scope §4)

- **K-MTEV1-CHOSEN** — fires on any form of this program whose
  second constraint, coupling, weight field (beyond Poisson
  generality / `ratioSeatW`), energy, threshold, or
  identification is chosen, assumed, fitted, or stipulated
  rather than derived from base-set data and cone-audited.
- **K-MTEV1-CIRCULAR** — fires if any step's circularity trace
  cannot be completed on the face, or its conclusion is found
  among its inputs in substance; such a step grades NOT
  STATABLE and the attempt does not route around it.
- **K-MTEV1-COSTUME** — fires if this pin's content is
  presented as a new forcing: the multi-source restatement
  (declaration 4) beyond its wall grade, an interface count as
  a determination, a potential readback as a new mechanism, or
  any re-presentation of 0 or −1/|V| as a new derived number.
- **K-MTEV1-CONTACT** — fires on any text citing this pin, its
  count, or its existence as empirical progress, validation, a
  derived number, contact with a measurable, or evidence
  toward any dial. MT-EV-1 stays OPEN; −1/|V| is not a value
  of G.
- **K-MTEV1-DUP** — fires if any brick under this program
  re-proves a census theorem instead of citing it: Face 1,
  Face 2, and the uniqueness theorems are cited, never
  re-proved. This module cites throughout.
-/

namespace ThetLogos

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The multi-source family** (declaration 1 of Brick
MTEV1-W): the A1 source field at the ratio seat — a constant
coupling `κ₀` on the constant field `ratioSeatRho1`, plus a
coupling family `κ` on unit deltas `ratioSeatRho2` at the
sites `s k`, all over `ratioSeatW`'s seat. A definition; it
asserts nothing. -/
def multiSourceField (s : ι → V) (κ₀ : ℝ) (κ : ι → ℝ) : V → ℝ :=
  κ₀ • ratioSeatRho1 + ∑ k, κ k • ratioSeatRho2 (s k)

/-- **The multi-source field equation** (declaration 2 of
Brick MTEV1-W): `multiSourceSolves s κ₀ κ φ` is the field
equation `laplacianOp ratioSeatW φ = multiSourceField s κ₀ κ`,
in `ratioSeatSolves`' pattern. A definition; it asserts
nothing. -/
def multiSourceSolves (s : ι → V) (κ₀ : ℝ) (κ : ι → ℝ) (φ : V → ℝ) :
    Prop :=
  laplacianOp ratioSeatW φ = multiSourceField s κ₀ κ

/-- **The family's total charge** (declaration 3 of Brick
MTEV1-W, Tier T1 — proved): `chargeSum` of the multi-source
field is the single combination `κ₀ * |V| + Σₖ κₖ`. Proof:
linearity of `chargeSum` over the in-tree totals — the
constant field totals `|V|` (`ratioSeat_rho1_chargeSum`),
every delta totals 1 (`ratioSeat_rho2_chargeSum`), both cited
from `DialTwoAncestryPin`, never re-proved (K-MTEV1-DUP). -/
theorem multiSource_chargeSum (s : ι → V) (κ₀ : ℝ) (κ : ι → ℝ) :
    chargeSum (multiSourceField s κ₀ κ)
      = κ₀ * (Fintype.card V : ℝ) + ∑ k, κ k := by
  rw [multiSourceField, map_add, map_smul, smul_eq_mul,
    ratioSeat_rho1_chargeSum, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, smul_eq_mul, ratioSeat_rho2_chargeSum, mul_one]

/-- **Solvability is the single constraint** (declaration 4 of
Brick MTEV1-W, Tier T1 — proved): the multi-source family is
solvable if and only if `κ₀ * |V| + Σₖ κₖ = 0`. Proof:
declaration 3 fed to Face 1,
`exists_potential_iff_sum_eq_zero` (`ThermalChargePoisson`),
in both directions — cited, never re-proved (K-MTEV1-DUP).
**Honest grade: this is Face 1 restated at the family**,
entered so the wall's next theorem has its exact premise in
one citable place; K-MTEV1-COSTUME stands over any larger
reading of it. The `ratioSeatW` side conditions (symmetric /
nonnegative / strictly positive off the diagonal) are
discharged inline, replicating `DialTwoRatioSeatPin`'s
proofs, where Face 1 consumes them. -/
theorem multiSource_solvable_iff_single_constraint
    (s : ι → V) (κ₀ : ℝ) (κ : ι → ℝ) :
    (∃ φ, multiSourceSolves s κ₀ κ φ)
      ↔ κ₀ * (Fintype.card V : ℝ) + ∑ k, κ k = 0 := by
  have hw : ∀ i j : V, ratioSeatW i j = ratioSeatW j i := by
    intro i j
    by_cases h : i = j
    · rw [h]
    · have h' : ¬ j = i := fun hj => h hj.symm
      simp [ratioSeatW, h, h']
  have hw0 : ∀ i j : V, 0 ≤ ratioSeatW i j := by
    intro i j
    by_cases h : i = j <;> simp [ratioSeatW, h]
  have hpos : ∀ i j : V, i ≠ j → 0 < ratioSeatW i j := by
    intro i j hij
    simp [ratioSeatW, hij]
  have htot : (∑ i, multiSourceField s κ₀ κ i)
      = κ₀ * (Fintype.card V : ℝ) + ∑ k, κ k := by
    rw [← chargeSum_apply]
    exact multiSource_chargeSum s κ₀ κ
  constructor
  · rintro ⟨φ, hφ⟩
    have h := (exists_potential_iff_sum_eq_zero ratioSeatW hw hw0
      hpos (multiSourceField s κ₀ κ)).mp ⟨φ, hφ⟩
    rw [htot] at h
    exact h
  · intro h
    have hsum : ∑ i, multiSourceField s κ₀ κ i = 0 := by
      rw [htot]
      exact h
    exact (exists_potential_iff_sum_eq_zero ratioSeatW hw hw0
      hpos _).mpr hsum

/-- **THE WALL** (declaration 5 of Brick MTEV1-W, Tier T1 —
proved): at two distinct indices `a ≠ b`, for every `κ₀ ≠ 0`
and every prescribed target `r`, there exist two coupling
families `κ, κ'` that BOTH satisfy the single constraint
`κ₀ * |V| + Σₖ κₖ = 0` — hence, by declaration 4, both are
solvable — while `κ a = r * κ₀` and `κ' a = (r + 1) * κ₀`:
the two solvable assignments agree on the forced combination
and differ in the ratio at `a` (the last clause: their values
at `a` are unequal, since `κ₀ ≠ 0`). The assignments are
exhibited explicitly — the `b` coupling absorbs the
difference — and the finite sums are discharged by finite
arithmetic over the family's own fields. This is the proof
that the multi-source generalization of Poisson neutrality
forces exactly one linear combination of its couplings and
no individual ratio beyond the two-source case. -/
theorem multiSource_underdetermined {a b : ι} (hab : a ≠ b)
    (κ₀ : ℝ) (hκ₀ : κ₀ ≠ 0) (r : ℝ) :
    ∃ κ κ' : ι → ℝ,
      (κ₀ * (Fintype.card V : ℝ) + ∑ k, κ k = 0) ∧
      (κ₀ * (Fintype.card V : ℝ) + ∑ k, κ' k = 0) ∧
      κ a = r * κ₀ ∧ κ' a = (r + 1) * κ₀ ∧ κ a ≠ κ' a := by
  have hba : b ≠ a := fun h => hab h.symm
  have sum_eq : ∀ f : ι → ℝ, (∀ k, k ≠ a → k ≠ b → f k = 0) →
      ∑ k, f k = f a + f b := by
    intro f hf
    calc ∑ k, f k = f a + ∑ k ∈ Finset.univ.erase a, f k :=
          (Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)).symm
      _ = f a + f b := by
          congr 1
          apply Finset.sum_eq_single b
          · intro k hk hkne
            exact hf k (Finset.ne_of_mem_erase hk) hkne
          · intro hbmem
            exact (hbmem (Finset.mem_erase.mpr
              ⟨hba, Finset.mem_univ b⟩)).elim
  have key : ∀ t : ℝ,
      κ₀ * (Fintype.card V : ℝ) +
          ∑ k, (if k = a then t * κ₀
            else if k = b then -(κ₀ * (Fintype.card V : ℝ)) - t * κ₀
            else 0) = 0 := by
    intro t
    have hsum := sum_eq
      (fun k => if k = a then t * κ₀
        else if k = b then -(κ₀ * (Fintype.card V : ℝ)) - t * κ₀
        else 0)
      (by intro k hka hkb
          show (if k = a then t * κ₀
            else if k = b then -(κ₀ * (Fintype.card V : ℝ)) - t * κ₀
            else 0) = 0
          rw [if_neg hka, if_neg hkb])
    rw [hsum]
    have ha : (if a = a then t * κ₀
        else if a = b then -(κ₀ * (Fintype.card V : ℝ)) - t * κ₀
        else 0) = t * κ₀ := if_pos rfl
    have hb : (if b = a then t * κ₀
        else if b = b then -(κ₀ * (Fintype.card V : ℝ)) - t * κ₀
        else 0) = -(κ₀ * (Fintype.card V : ℝ)) - t * κ₀ := by
      rw [if_neg hba, if_pos rfl]
    show κ₀ * (Fintype.card V : ℝ) +
        ((if a = a then t * κ₀
          else if a = b then -(κ₀ * (Fintype.card V : ℝ)) - t * κ₀
          else 0) +
        (if b = a then t * κ₀
          else if b = b then -(κ₀ * (Fintype.card V : ℝ)) - t * κ₀
          else 0)) = 0
    rw [ha, hb]
    ring
  refine ⟨fun k => if k = a then r * κ₀
      else if k = b then -(κ₀ * (Fintype.card V : ℝ)) - r * κ₀ else 0,
    fun k => if k = a then (r + 1) * κ₀
      else if k = b then -(κ₀ * (Fintype.card V : ℝ)) - (r + 1) * κ₀
      else 0,
    key r, key (r + 1), if_pos rfl, if_pos rfl, ?_⟩
  show (if a = a then r * κ₀
      else if a = b then -(κ₀ * (Fintype.card V : ℝ)) - r * κ₀
      else 0)
    ≠ (if a = a then (r + 1) * κ₀
      else if a = b then -(κ₀ * (Fintype.card V : ℝ)) - (r + 1) * κ₀
      else 0)
  rw [if_pos rfl, if_pos rfl]
  intro h
  apply hκ₀
  linear_combination -h

/-- **Ceiling card for Brick MTEV1-W** (declaration 6,
definition, no theorem), carrying the scope §3 item 6 grade
verbatim: "T5 WALL PIN · NO CLAIM · DIAL-INELIGIBLE · dials
1/4, dials move 0. This pin proves that the multi-source
generalization of Poisson neutrality forces exactly one
linear combination of its couplings and no individual ratio
beyond the two-source case (Dial 2 Gate 1, which stands
untouched on its own record; −1/|V| is not a value of G). It
proves no new forcing, prints no new derived number, builds
no identification bridge, and closes no part of MT-EV-1,
which stays OPEN. Its completeness is relative to the source
families of `mt-ev1-invention-scope-2026-12-08.md` §1.2 at
HEAD `a04c2c17a` (ledger 234)." -/
def multiSourceWallCeiling : Prop := True

/-- **The missing predecessor** (declaration 7 of Brick
MTEV1-W, definition, NOT asserted, NOT proved, carrying no
witness): the statement-shape of what would have to exist
first (scope §2, I8) — a functional `Λ` on `V → ℝ`, linearly
independent of `chargeSum` on the multi-source family (the
second clause: `Λ` is no scalar multiple of `chargeSum` on
the family), whose vanishing is necessary for solvability at
the base-set ratio seat (the first clause: every solvable
multi-source field is killed by `Λ`). The family is stated
at its maximal indexing — sites ranging over `V` itself;
every finitely indexed family's fields occur among these.
The "constructed from `(V, w)` alone" ancestry condition on
`Λ` lives in this text, not in the formula: the formula
states only the functional shape, and any future brick
claiming to discharge this predecessor must additionally
pass the cone audit and the §4 kills (K-MTEV1-CHOSEN /
K-MTEV1-CIRCULAR) on its construction's face. -/
def multiSourceMissingPredecessor : Prop :=
  ∃ Λ : (V → ℝ) →ₗ[ℝ] ℝ,
    (∀ (s : V → V) (κ₀ : ℝ) (κ : V → ℝ) (φ : V → ℝ),
        multiSourceSolves s κ₀ κ φ → Λ (multiSourceField s κ₀ κ) = 0) ∧
    ¬ ∃ c : ℝ, ∀ (s : V → V) (κ₀ : ℝ) (κ : V → ℝ),
        Λ (multiSourceField s κ₀ κ)
          = c * chargeSum (multiSourceField s κ₀ κ)

end ThetLogos
