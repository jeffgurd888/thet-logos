import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic

/-!
# ThetLogos.AdjointQuarterTurnHeatGravitySeatPin

**The shape of a seeing, checked — nothing more.**

Zero's seeing, 2026-12-17 21:56 EST, verbatim: "I just realized that
gravity is adjoint 90° to heat knowing up." Zero's order, 2026-12-17
21:58 EST: "build it."

This brick formalizes the SHAPE of that seeing in a finite seat, so
the shape can be checked by the kernel. The seat is the concrete
plane `Fin 2 → ℝ` with the elementary pairing
`qtInner x y = x 0 * y 0 + x 1 * y 1`. Two distinguished unit
directions: `qtH = ![1, 0]` ("heat", the up-knowing direction) and
`qtG = ![0, 1]` ("gravity"). The quarter-turn is
`qtJ x = ![-(x 1), x 0]`.

**FENCE — printed here, binding everywhere this file is cited:**
finite seat, linear algebra only. This brick does NOT prove
anything about physical gravity, physical heat, spacetime, or
thermodynamics. The physical reading ("gravity is adjoint 90° to
heat knowing up") stays a T5 seeing, NO CLAIM, dials 1/4 moved 0.
What is proved is that the algebraic signature of "adjoint 90°" —
an isometry `J` with `J* = -J` and `J² = -id` carrying `h` to `g` —
is coherent, forces `h ⊥ g`, has orbit period exactly 4, admits no
real eigenvalue, and dies under each of its three pre-registered
kills (reflection, self-adjointness, one dimension).

**Grade: NO CLAIM · dials 1/4, moved 0.** Zero sorry. Lane file:
not imported into the root, not committed, not pushed, no census
change; parent integration owns any census update.
-/

namespace ThetLogos

/-- The finite seat: the concrete real plane. -/
abbrev QSeat := Fin 2 → ℝ

/-- The elementary pairing on the seat (the standard dot product,
written out so every fact below is checked by `ring`-level algebra). -/
def qtInner (x y : QSeat) : ℝ := x 0 * y 0 + x 1 * y 1

/-- "Heat": the up-knowing direction. -/
def qtH : QSeat := ![1, 0]

/-- "Gravity": the direction a quarter-turn away. -/
def qtG : QSeat := ![0, 1]

/-- The quarter-turn: `J (x₀, x₁) = (-x₁, x₀)`. -/
def qtJ (x : QSeat) : QSeat := ![-(x 1), x 0]

/-- The plane spanned by the pair, as the set of seat vectors the
orbit lives on: combinations `a • h + b • g`. -/
def qtPlane (x : QSeat) : Prop := ∃ a b : ℝ, x = a • qtH + b • qtG

/-! ## Component facts -/

theorem qtJ_zero_comp (x : QSeat) : qtJ x 0 = -(x 1) := by
  simp [qtJ]

theorem qtJ_one_comp (x : QSeat) : qtJ x 1 = x 0 := by
  simp [qtJ]

theorem qtH_zero : qtH 0 = 1 := by simp [qtH]

theorem qtH_one : qtH 1 = 0 := by simp [qtH]

theorem qtG_zero : qtG 0 = 0 := by simp [qtG]

theorem qtG_one : qtG 1 = 1 := by simp [qtG]

/-! ## The turn itself -/

/-- `J` is additive. -/
theorem qtJ_add (x y : QSeat) : qtJ (x + y) = qtJ x + qtJ y := by
  funext i
  fin_cases i <;> simp [qtJ, Pi.add_apply] <;> ring

/-- `J` respects real scaling. -/
theorem qtJ_smul (a : ℝ) (x : QSeat) : qtJ (a • x) = a • qtJ x := by
  funext i
  fin_cases i <;> simp [qtJ, Pi.smul_apply] <;> ring

/-- `J` respects negation. -/
theorem qtJ_neg (x : QSeat) : qtJ (-x) = - qtJ x := by
  funext i
  fin_cases i <;> simp [qtJ, Pi.neg_apply] <;> ring

/-- `J` sends heat to gravity. -/
theorem qtJ_h : qtJ qtH = qtG := by
  funext i
  fin_cases i <;> simp [qtJ, qtH, qtG]

/-- `J` sends gravity to minus heat. -/
theorem qtJ_g : qtJ qtG = -qtH := by
  funext i
  fin_cases i <;> simp [qtJ, qtH, qtG]

/-- The algebraic signature of a 90° turn: `J² = -id` on the
whole seat (hence on the plane). -/
theorem qtJ_sq (x : QSeat) : qtJ (qtJ x) = -x := by
  funext i
  fin_cases i <;> simp [qtJ, Pi.neg_apply] <;> ring

/-- The pairing is symmetric. -/
theorem qtInner_symm (x y : QSeat) : qtInner x y = qtInner y x := by
  simp [qtInner]; ring

/-- The pairing of a vector with itself is its squared length:
a sum of two squares. -/
theorem qtInner_self (x : QSeat) : qtInner x x = (x 0) ^ 2 + (x 1) ^ 2 := by
  simp [qtInner]; ring

theorem qtInner_self_nonneg (x : QSeat) : 0 ≤ qtInner x x := by
  rw [qtInner_self]; positivity

/-- The pairing is definite: only `0` has zero length. -/
theorem qtInner_self_eq_zero {x : QSeat} (hx : qtInner x x = 0) : x = 0 := by
  rw [qtInner_self] at hx
  have h0 : x 0 = 0 := by
    have := add_eq_zero_iff_of_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1))
    rw [this] at hx; exact sq_eq_zero_iff.mp hx.1
  have h1 : x 1 = 0 := by
    have := add_eq_zero_iff_of_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1))
    rw [this] at hx; exact sq_eq_zero_iff.mp hx.2
  funext i
  fin_cases i <;> simp [h0, h1]

/-- **Isometry:** `J` preserves the pairing, hence lengths. -/
theorem qtJ_isometry (x y : QSeat) :
    qtInner (qtJ x) (qtJ y) = qtInner x y := by
  simp only [qtInner, qtJ_zero_comp, qtJ_one_comp]; ring

/-- **Skew-adjointness:** `J* = -J`, i.e.
`⟪Jx, y⟫ = -⟪x, Jy⟫`. This is the "adjoint" in the seeing. -/
theorem qtJ_skew (x y : QSeat) :
    qtInner (qtJ x) y = - qtInner x (qtJ y) := by
  simp only [qtInner, qtJ_zero_comp, qtJ_one_comp]; ring

/-! ## Seat facts -/

/-- A vector is always orthogonal to its own quarter-turn —
the direct fruit of skew-adjointness plus symmetry. -/
theorem qtInner_self_turn (x : QSeat) : qtInner x (qtJ x) = 0 := by
  have h1 := qtJ_skew x x
  have h2 := qtInner_symm (qtJ x) x
  linarith

/-- **`h ⊥ g`, the 90° is exact** — proved from skew-adjointness
and `J h = g` (via `qtInner_self_turn`), not assumed. -/
theorem qtH_perp_qtG : qtInner qtH qtG = 0 := by
  have h := qtInner_self_turn qtH
  rw [qtJ_h] at h
  exact h

/-- Both directions are unit. -/
theorem qtH_unit : qtInner qtH qtH = 1 := by
  simp [qtInner, qtH]

theorem qtG_unit : qtInner qtG qtG = 1 := by
  simp [qtInner, qtG]

theorem qtH_ne_zero : qtH ≠ 0 := by
  intro hcon
  have : qtH 0 = 0 := by rw [hcon]; rfl
  rw [qtH_zero] at this
  exact one_ne_zero this

theorem qtG_ne_zero : qtG ≠ 0 := by
  intro hcon
  have : qtG 1 = 0 := by rw [hcon]; rfl
  rw [qtG_one] at this
  exact one_ne_zero this

/-- `J` is injective: an isometry with `J² = -id` has no kernel. -/
theorem qtJ_injective {x y : QSeat} (h : qtJ x = qtJ y) : x = y := by
  have h2 : qtJ (qtJ x) = qtJ (qtJ y) := by rw [h]
  rw [qtJ_sq, qtJ_sq] at h2
  exact neg_inj.mp h2

/-- **Successor determination on this plane:** the pair is
determined by either member plus `J` — `g` is `J` of `h`, and
`h` is `-J` of `g`, and anything `J` sends to `g` is `h`. -/
theorem qtPair_determined_by_h : qtG = qtJ qtH := qtJ_h.symm

theorem qtPair_determined_by_g : qtH = - qtJ qtG := by
  rw [qtJ_g]; simp

theorem qtEq_h_of_turn_eq_g {x : QSeat} (hx : qtJ x = qtG) : x = qtH :=
  qtJ_injective (by rw [hx, qtJ_h])

/-- The pairing pulls scalars out of the right argument. -/
theorem qtInner_smul_right (x y : QSeat) (a : ℝ) :
    qtInner x (a • y) = a * qtInner x y := by
  simp [qtInner, Pi.smul_apply, smul_eq_mul]; ring

/-- The pairing negates with the right argument. -/
theorem qtInner_neg_right (x y : QSeat) :
    qtInner x (-y) = - qtInner x y := by
  simp [qtInner, Pi.neg_apply]; ring

/-- **No real eigenvalues:** if `J x = λ • x` for a real `λ`,
then `x = 0`. A 90° turn turns every direction; it fixes no
real line. (Stated for the whole seat, hence on the plane.) -/
theorem qtJ_no_real_eigenvalue {x : QSeat} {lam : ℝ}
    (hx : qtJ x = lam • x) : x = 0 := by
  have hsq : qtJ (qtJ x) = (lam ^ 2) • x := by
    rw [hx, qtJ_smul, hx]
    funext i
    simp [Pi.smul_apply, smul_smul]; ring
  rw [qtJ_sq] at hsq
  have hnorm : - qtInner x x = (lam ^ 2) * qtInner x x := by
    have h := congrArg (qtInner x) hsq
    rwa [qtInner_neg_right, qtInner_smul_right] at h
  have hfactor : (1 + lam ^ 2) * qtInner x x = 0 := by linarith [hnorm]
  have hpos : (0:ℝ) < 1 + lam ^ 2 := by nlinarith [sq_nonneg lam]
  have hx0 : qtInner x x = 0 := by
    rcases mul_eq_zero.mp hfactor with h | h
    · linarith
    · exact h
  exact qtInner_self_eq_zero hx0

/-! ## The orbit: period exactly 4 -/

/-- The orbit of `h` under `J`: `h, g, -h, -g`, then back. -/
theorem qtOrbit_zero : qtJ qtH = qtG := qtJ_h

theorem qtOrbit_one : qtJ (qtJ qtH) = -qtH := by rw [qtJ_h, qtJ_g]

theorem qtOrbit_two : qtJ (qtJ (qtJ qtH)) = -qtG := by
  calc qtJ (qtJ (qtJ qtH)) = qtJ (qtJ qtG) := by rw [qtJ_h]
    _ = qtJ (-qtH) := by rw [qtJ_g]
    _ = -qtG := by rw [qtJ_neg, qtJ_h]

theorem qtOrbit_three : qtJ (qtJ (qtJ (qtJ qtH))) = qtH := by
  calc qtJ (qtJ (qtJ (qtJ qtH))) = - (qtJ (qtJ qtH)) := qtJ_sq _
    _ = - (-qtH) := by rw [qtJ_sq]
    _ = qtH := neg_neg _

/-- The four orbit points are pairwise distinct in the senses
that fix the period: none of the first three turns is already
the identity on `h`. -/
theorem qtOrbit_period_not_one : qtJ qtH ≠ qtH := by
  rw [qtJ_h]
  intro hcon
  have : qtG 1 = qtH 1 := by rw [hcon]
  rw [qtG_one, qtH_one] at this
  exact one_ne_zero this

theorem qtOrbit_period_not_two : qtJ (qtJ qtH) ≠ qtH := by
  rw [qtOrbit_one]
  intro hcon
  have h2 : (-qtH) 0 = qtH 0 := by rw [hcon]
  rw [Pi.neg_apply, qtH_zero] at h2
  norm_num at h2

theorem qtOrbit_period_not_three : qtJ (qtJ (qtJ qtH)) ≠ qtH := by
  rw [qtOrbit_two]
  intro hcon
  have h2 : (-qtG) 1 = qtH 1 := by rw [hcon]
  rw [Pi.neg_apply, qtG_one, qtH_one] at h2
  norm_num at h2

/-- `J⁴ = id` on the whole seat. -/
theorem qtJ_four (x : QSeat) : qtJ (qtJ (qtJ (qtJ x))) = x := by
  calc qtJ (qtJ (qtJ (qtJ x))) = - (qtJ (qtJ x)) := qtJ_sq _
    _ = - (-x) := by rw [qtJ_sq]
    _ = x := neg_neg _

/-! ## The pre-registered kills -/

/-- **KILL 1 — the reflection reading dies.** An operator that
acts on the pair as a reflection (`S (S h) = h`, the `S² = +id`
reading) cannot also act as the quarter-turn (`S h = g`,
`S g = -h`): the two readings disagree on `S (S h)` itself. -/
theorem kill_reflection_not_quarter_turn {S : QSeat → QSeat}
    (hact : S qtH = qtG) (gact : S qtG = -qtH)
    (hrefl : S (S qtH) = qtH) : False := by
  rw [hact, gact] at hrefl
  have h2 : (-qtH) 0 = qtH 0 := by rw [hrefl]
  rw [Pi.neg_apply, qtH_zero] at h2
  norm_num at h2

/-- **KILL 2 — self-adjointness kills the turn.** If `J` were
self-adjoint (`⟪Jx, y⟫ = ⟪x, Jy⟫` for all `x, y`) instead of
skew, then `⟪h, h⟫ = -⟪g, g⟫`, forcing `h = 0`: the seat
collapses and there is no pair. -/
theorem kill_self_adjoint_turn
    (hsa : ∀ x y : QSeat, qtInner (qtJ x) y = qtInner x (qtJ y)) :
    qtH = 0 := by
  have key : qtInner qtH qtH = - qtInner qtG qtG := by
    have step1 : qtInner qtH qtH = - qtInner qtH (qtJ qtG) := by
      rw [qtJ_g]; simp [qtInner, Pi.neg_apply]; ring
    have step2 := hsa qtH qtG
    rw [qtJ_h] at step2
    linarith [step1, step2]
  have hnn := qtInner_self_nonneg qtH
  have gnn := qtInner_self_nonneg qtG
  have hz : qtInner qtH qtH = 0 := by linarith [key, hnn, gnn]
  exact qtInner_self_eq_zero hz

/-- So the turn on this seat is genuinely not self-adjoint. -/
theorem qtJ_not_self_adjoint :
    ¬ ∀ x y : QSeat, qtInner (qtJ x) y = qtInner x (qtJ y) :=
  fun hsa => qtH_ne_zero (kill_self_adjoint_turn hsa)

/-- **KILL 3 — no quarter-turn in one dimension.** Every linear
endomorphism of a 1-dimensional real seat is a scalar `c`; the
quarter-turn equation `c² = -1` has no real solution, so no
1-dimensional seat carries the pair. The pair needs its plane. -/
theorem kill_one_dim_no_quarter_turn (c : ℝ) : c * c ≠ -1 := by
  intro hcon
  have hnn : 0 ≤ c * c := mul_self_nonneg c
  linarith

/-- Kill 3, operator form: a scalar operator on the 1-dim seat
`ℝ` itself cannot square to `-id`. -/
theorem kill_one_dim_scalar_operator (c : ℝ) (x : ℝ) :
    c * (c * x) ≠ -x ∨ x = 0 := by
  by_cases hx : x = 0
  · exact Or.inr hx
  · left
    intro hcon
    have : c * c = -1 := by
      have h2 : (c * c) * x = (-1) * x := by linarith [hcon]
      exact mul_right_cancel₀ hx (by linarith [h2])
    exact kill_one_dim_no_quarter_turn c this

/-! ## Assembly -/

/-- The seat, assembled: the finite quarter-turn seat exists and
carries every fact above at once. -/
theorem adjointQuarterTurnHeatGravitySeat_assembled :
    qtJ qtH = qtG ∧ qtJ qtG = -qtH ∧
    (∀ x : QSeat, qtJ (qtJ x) = -x) ∧
    (∀ x y : QSeat, qtInner (qtJ x) (qtJ y) = qtInner x y) ∧
    (∀ x y : QSeat, qtInner (qtJ x) y = - qtInner x (qtJ y)) ∧
    qtInner qtH qtG = 0 ∧ qtH ≠ 0 ∧ qtG ≠ 0 ∧
    (∀ x : QSeat, qtJ (qtJ (qtJ (qtJ x))) = x) :=
  ⟨qtJ_h, qtJ_g, qtJ_sq, qtJ_isometry, qtJ_skew,
   qtH_perp_qtG, qtH_ne_zero, qtG_ne_zero, qtJ_four⟩

end ThetLogos
