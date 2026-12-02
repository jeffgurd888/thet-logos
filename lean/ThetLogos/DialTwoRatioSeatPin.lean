import Mathlib.Tactic
import ThetLogos.ThermalChargePoisson

/-!
# ThetLogos.DialTwoRatioSeatPin — Dial 2 mover hunt, Route A, Brick A-1 (lane grade)

Commissioned by Zero, 2026-12-01 22:13 EST: "Fire Brick A-1" — the
first brick priced by the mover-hunt scope
(`~/workspace/your_files/dial2-mover-hunt-scope-2026-12-01.md`, §5,
Route A). Lane-grade bank only; the census of record is not moved
by this brick. **NO CLAIM · Dial 2 = 0 · dials 0/4.** Working module
name only — final naming is Zero's hand.

## The seat

Route A hunts where the Class L wall itself points. The wall
(`gravity_no_linear_mover`, `GravityMoverPin` — cited, never
re-proved, K-GHUNT-DUP) quantifies over a SINGLE coupling
multiplying a whole source, and its rescaling group proves a
one-coupling linear seat can print nothing. A two-coupling seat's
orbit space under that same rescaling is the RATIO. This brick
builds that seat on the corpus's own Poisson machinery — the
registry's address 1 — at a general finite seat `V`:

- unit weights `ratioSeatW` (the `gravShadowWeight` pattern of
  `GravityShadowPin`, at general `V` — the pattern is cited, the
  shadow's seats are not touched);
- two canonical source fields: `ratioSeatRho1` = 𝟙, the constant-1
  field, which is the seat operator's own kernel direction
  (`eq_const_of_laplacianOp_eq_zero`, `ThermalChargePoisson`), and
  `ratioSeatRho2 s` = δₛ, the unit delta at a distinguished site;
- the seat `ratioSeatSolves`: `laplacianOp ratioSeatW φ = κ₁ • 𝟙 +
  κ₂ • δₛ`.

## The forcing (the brick's content)

Solvability is a census theorem: `exists_potential_iff_sum_eq_zero`
(`ThermalChargePoisson`) — a potential exists iff the source lies in
`ker chargeSum`. Cited here, never re-proved (K-GHUNT-DUP). The
two-coupling source has `chargeSum (κ₁ • 𝟙 + κ₂ • δₛ) = κ₁ * |V| +
κ₂` (theorem 5 below: 𝟙 sums to `|V|`, every delta sums to 1), so
the seat is solvable iff `κ₁ * |V| + κ₂ = 0` — at exactly one ratio,

    κ₁ / κ₂ = −1 / |V|        (κ₂ ≠ 0),

and at no other. Theorems 6–8 prove the forcing direction, the
existence direction, and the ratio's independence of the
distinguished site; `ratioSeatMoverForm` (9) states the route's
mover form and theorem 10 proves it at this seat. The ratio is a
rational forced by a proved solvability theorem over canonical
data: no input mass, energy, scale, or cutoff anywhere in its
ancestry; G appears nowhere, not even as a parameter; every κ is a
bound variable. At `V = Fin 3` the forced ratio reads `−1/3`
(`Fintype.card (Fin 3) = 3` in the general statement); the dedicated
Fin 3 rational-arithmetic computation is Brick A-2's priced
content, not this brick's.

## The pre-registered kill, on the face — K-MOVER2-A

This route is RETIRED by a proved theorem of the shape: the seat is
solvable at two coupling pairs with distinct ratios
(`κ₁ * κ₂' ≠ κ₁' * κ₂`, both `κ₂, κ₂' ≠ 0`) — or by the ancestry
grade: if the field pair `(𝟙, δₛ)` cannot be justified from the
seat's own structure (kernel direction; minimal-support field)
without appealing to the printed answer, the find is graded a
placement by definition — criterion (a) failure — and the route
retires by grade. **That ancestry audit is Brick A-2. It is NOT
part of this brick and is NOT discharged by anything below.**
Site-choice arbitrariness is not available as the kill's vehicle:
theorem 8 proves the ratio site-independent.

## What this brick is and is not (scope §5, stated in advance)

Success here is: a lane-grade proved forced ratio at a registry
gravity seat with input-free ancestry — a gate-1 candidate in the
G-hunt's exact form, ready for its ancestry audit (A-2) and, beyond
it, a parent integration's grading. It is NOT a response law
(D2-0..D2-6 and the D2-4 composition-variable hole are untouched),
NOT a movement of Dial 2 (the dial moves only at a parent
integration on Zero's ruling over a proved mover), and NOT any
statement about G. No continuum statement; no constant of nature is
stated, valued, or approximated anywhere in this file.
-/

namespace ThetLogos

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The ratio seat's weights.** Unit weights at a general finite
seat `V`: zero on the diagonal, one across every distinct pair —
the `gravShadowWeight` pattern (`GravityShadowPin`), cited. The
seat is fully conducting: symmetric, nonnegative, strictly positive
off the diagonal (the side conditions are discharged inside the
proofs below, where the census Poisson theorem consumes them). -/
def ratioSeatW : V → V → ℝ :=
  fun i j => if i = j then 0 else 1

/-- **The first source field: `ρ₁ = 𝟙`.** The constant-1 field —
the Poisson seat operator's own kernel direction
(`eq_const_of_laplacianOp_eq_zero`: everything `laplacianOp`
kills is constant). Canonical at every finite seat; chosen by the
seat's structure, not by the answer it produces. -/
def ratioSeatRho1 : V → ℝ :=
  fun _ => 1

/-- **The second source field: `ρ₂ = δₛ`.** The unit delta at the
distinguished site `s`: value 1 at `s`, 0 elsewhere — the
minimal-support field on the seat. Its total is 1 at every site,
which is what makes the forced ratio site-independent
(`ratioSeat_ratio_site_independent`). -/
def ratioSeatRho2 (s : V) : V → ℝ :=
  fun i => if i = s then 1 else 0

/-- **The two-coupling ratio seat.** `ratioSeatSolves s κ₁ κ₂ φ` is
the field equation `laplacianOp ratioSeatW φ = κ₁ • 𝟙 + κ₂ • δₛ`:
the corpus's Poisson seat carrying TWO couplings at once. This is
not Class L's mover shape — `gravity_no_linear_mover` quantifies
over a single `κ` multiplying the whole source; folding this pair
into one source at overall coupling 1, the wall says the seat is
blind to the pair's overall scale, which is exactly the statement
that the ratio `κ₁/κ₂` is the seat's only visible coupling
content. The seat is linear — no self-source — so Class Q's wall
does not apply either. The definition carries no value for any
coupling: what the seat forces is what the theorems settle. -/
def ratioSeatSolves (s : V) (κ₁ κ₂ : ℝ) (φ : V → ℝ) : Prop :=
  laplacianOp ratioSeatW φ = κ₁ • ratioSeatRho1 + κ₂ • ratioSeatRho2 s

/-- **The source's total charge.** `chargeSum (κ₁ • 𝟙 + κ₂ • δₛ) =
κ₁ * |V| + κ₂`: the constant field totals the seat's cardinality,
the delta totals 1 (at any site), and `chargeSum` is linear. This
computation is the whole arithmetic of the forcing — fed to the
census solvability iff, it leaves the single condition
`κ₁ * |V| + κ₂ = 0`. -/
theorem ratioSeat_source_chargeSum (s : V) (κ₁ κ₂ : ℝ) :
    chargeSum (κ₁ • ratioSeatRho1 + κ₂ • ratioSeatRho2 s)
      = κ₁ * (Fintype.card V : ℝ) + κ₂ := by
  have h1 : chargeSum (ratioSeatRho1 : V → ℝ) = (Fintype.card V : ℝ) := by
    rw [chargeSum_apply]
    simp [ratioSeatRho1]
  have h2 : chargeSum (ratioSeatRho2 s) = 1 := by
    rw [chargeSum_apply]
    simp [ratioSeatRho2]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h1, h2,
    mul_one]

/-- **Forcing direction.** If the ratio seat is solvable at
`(κ₁, κ₂)` — any potential `φ`, any site `s` — then
`κ₁ * |V| + κ₂ = 0`: the seat admits no solvable pair off the one
ratio line. The census current law
(`exists_potential_iff_sum_eq_zero`, the (⇒) direction) does the
work; this theorem is its specialization to the two-coupling
source via `ratioSeat_source_chargeSum`. Cited, never re-proved
(K-GHUNT-DUP). -/
theorem ratioSeat_solvable_imp_ratio (s : V) (κ₁ κ₂ : ℝ) (φ : V → ℝ)
    (h : ratioSeatSolves s κ₁ κ₂ φ) :
    κ₁ * (Fintype.card V : ℝ) + κ₂ = 0 := by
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
  have h' : laplacianOp ratioSeatW φ
      = κ₁ • ratioSeatRho1 + κ₂ • ratioSeatRho2 s := h
  have hiff := (exists_potential_iff_sum_eq_zero ratioSeatW hw hw0
    hpos (κ₁ • ratioSeatRho1 + κ₂ • ratioSeatRho2 s)).mp ⟨φ, h'⟩
  have h5 := ratioSeat_source_chargeSum s κ₁ κ₂
  rw [chargeSum_apply] at h5
  rw [h5] at hiff
  exact hiff

/-- **Existence direction.** At every pair on the ratio line
(`κ₁ * |V| + κ₂ = 0`), the seat IS solvable: a potential exists.
The census existence theorem
(`exists_potential_iff_sum_eq_zero`, the (⇐) direction) does the
work, fed the same total-charge computation. Together with
`ratioSeat_solvable_imp_ratio`: the seat's solvable pairs are
exactly the ratio line — solvability at exactly one ratio. -/
theorem ratioSeat_solvable_at_ratio (s : V) (κ₁ κ₂ : ℝ)
    (h : κ₁ * (Fintype.card V : ℝ) + κ₂ = 0) :
    ∃ φ, ratioSeatSolves s κ₁ κ₂ φ := by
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
  have hsum : chargeSum (κ₁ • ratioSeatRho1 + κ₂ • ratioSeatRho2 s)
      = 0 := by
    rw [ratioSeat_source_chargeSum]
    exact h
  rw [chargeSum_apply] at hsum
  show ∃ φ, laplacianOp ratioSeatW φ
    = κ₁ • ratioSeatRho1 + κ₂ • ratioSeatRho2 s
  exact (exists_potential_iff_sum_eq_zero ratioSeatW hw hw0 hpos
    _).mpr hsum

/-- **Site independence.** The forced ratio does not depend on the
distinguished site: the seat at `s` and the seat at `t` have
exactly the same solvable pairs, because every delta totals 1 and
the forcing condition `κ₁ * |V| + κ₂ = 0` never mentions the site.
This closes site-choice arbitrariness as a vehicle for the
pre-registered kill K-MOVER2-A: a kill must come through the field
pair's ancestry (Brick A-2's audit), or not at all. -/
theorem ratioSeat_ratio_site_independent (s t : V) (κ₁ κ₂ : ℝ) :
    (∃ φ, ratioSeatSolves s κ₁ κ₂ φ)
      ↔ (∃ φ, ratioSeatSolves t κ₁ κ₂ φ) := by
  constructor
  · rintro ⟨φ, hφ⟩
    exact ratioSeat_solvable_at_ratio t κ₁ κ₂
      (ratioSeat_solvable_imp_ratio s κ₁ κ₂ φ hφ)
  · rintro ⟨φ, hφ⟩
    exact ratioSeat_solvable_at_ratio s κ₁ κ₂
      (ratioSeat_solvable_imp_ratio t κ₁ κ₂ φ hφ)

/-- **The route's mover form.** At every distinguished site: the
seat is solvable at some coupling pair, and every solvable pair
with `κ₂ ≠ 0` carries the one forced ratio `κ₁ / κ₂ = −1 / |V|`.
(The ratio is stated at `κ₂ ≠ 0` because a ratio needs its
denominator; at `κ₂ = 0` the forcing condition leaves only the
trivial pair `κ₁ = κ₂ = 0`, which carries no coupling content.)
This is the G-hunt's gate-1 shape (G-0/G-3): a proved forced ratio
sitting as couplings in a field-equation seat, with no input mass,
scale, or cutoff in its ancestry. Whether it moves Dial 2 is a
parent integration's grading on Zero's ruling — not this brick's
to say. -/
def ratioSeatMoverForm [Nonempty V] : Prop :=
  ∀ s : V,
    (∃ κ₁ κ₂ φ, ratioSeatSolves s κ₁ κ₂ φ) ∧
    (∀ κ₁ κ₂ φ, ratioSeatSolves s κ₁ κ₂ φ → κ₂ ≠ 0 →
      κ₁ / κ₂ = -1 / (Fintype.card V : ℝ))

/-- **The mover form holds at the ratio seat.** Existence from the
existence direction (the zero pair lies on the ratio line);
uniqueness of the ratio from the forcing direction: a solvable
pair obeys `κ₁ * |V| + κ₂ = 0`, which at `κ₂ ≠ 0` is exactly
`κ₁ / κ₂ = −1 / |V|`. The census Poisson theory is cited
throughout, never re-proved (K-GHUNT-DUP). Lane grade only:
**Dial 2 = 0** — this theorem is a gate-1 candidate for its
ancestry audit (Brick A-2, not fired) and a parent integration,
nothing more. -/
theorem ratioSeat_mover_form_holds [Nonempty V] :
    ratioSeatMoverForm (V := V) := by
  intro s
  refine ⟨?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := ratioSeat_solvable_at_ratio s 0 0 (by ring)
    exact ⟨0, 0, φ, hφ⟩
  · intro κ₁ κ₂ φ hsol hκ₂
    have h6 := ratioSeat_solvable_imp_ratio s κ₁ κ₂ φ hsol
    have hcard : (Fintype.card V : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos (α := V)).ne'
    rw [div_eq_div_iff hκ₂ hcard]
    linear_combination h6

end ThetLogos
