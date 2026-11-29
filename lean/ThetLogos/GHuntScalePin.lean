/-
# GHuntScalePin — G-1, the scale-freedom brick of the Dial 2 hunt

Commissioned by Zero, 2026-11-23 18:21 EST: "hunt dial 2."
Scope of record: `dial2-g-hunt-scope-2026-11-23.md`. The
registration pin is `GHuntPin` (G-0, banked): the audit found
no forced dimensionless ratio sitting as a coupling in a
gravity seat, and graded every coupling-shaped seat CHOSEN.
This brick proves the two field-equation seats *cannot*
force a value — the scale-freedom theorems:

- **Poisson seat** (`BridgeLaplacian`): scaling the weight
  function by any constant `c` scales the Laplacian by `c`.
  The seat's coupling is the weight function itself, and the
  operator theory at `c • w` is the theory at `w`, rescaled —
  the seat never sees its own coupling's scale.
- **Newton seat** (`NewtonSeatPin`): the pair and total
  energies are homogeneous of degree 1 in `G`. Every theorem
  of the seat at `G` holds verbatim at `c * G` (the sign
  corollary below is the transport in the seat's own
  currency, since its theorems are sign statements): the
  seat constrains no value of `G`.

These theorems ARE **K-GHUNT-INPUT firing in proved form**
at the Poisson and Newton seats — the priced, expected
outcome of the hunt (a proved NONE, not an unexplored one).

## THE WALL (carried from G-0, governing this brick)

The hunt's target is a FORCED DIMENSIONLESS COUPLING RATIO,
never G itself: proved, not defined; sitting as a coupling;
with no input mass, energy, scale, or cutoff in its
ancestry. Nothing in this module states, values, or
approximates G, κ, or any constant of nature. NO CLAIM.
PRE-REGISTERED DIAL-INELIGIBLE: Dial 2 = 0 on every outcome
of this hunt, including total success at lane grade.
Working module name only — final naming is Zero's hand.
-/

import ThetLogos.BridgeLaplacian
import ThetLogos.NewtonSeatPin

namespace ThetLogos

/-! ## The Poisson seat: the coupling is a pure scale -/

/-- **Poisson scaling, pointwise.** Scaling the conductance
`w` by a constant `c` scales the Laplacian by the same `c`,
at every node. The weight function is the seat's only
coupling-shaped content (`ohm w X i j = w i j * X i j`), and
it enters purely as a scale the seat itself never fixes. -/
theorem ghunt_laplacianOp_scaling {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (F : V → ℝ) (c : ℝ) (i : V) :
    laplacianOp (fun i j => c * w i j) F i = c * laplacianOp w F i := by
  unfold laplacianOp
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- **Poisson scaling, operator form** — the scope's stated
form: `laplacianOp (c • w) F = c • laplacianOp w F`. The
Poisson solution theory at the scaled weights is the theory
at `w` rescaled; no theorem of the seat can prefer a scale. -/
theorem ghunt_laplacianOp_scaling_fun {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (F : V → ℝ) (c : ℝ) :
    laplacianOp (fun i j => c * w i j) F = c • laplacianOp w F := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  exact ghunt_laplacianOp_scaling w F c i

/-! ## The Newton seat: the energies are homogeneous in `G` -/

/-- **Pair-law homogeneity.** `sepU` is homogeneous of
degree 1 in `G`: the pair energy at `c * G` is `c` times the
pair energy at `G`, for every separation and masses. -/
theorem ghunt_sepU_scaling (G c a b d : ℚ) :
    NewtonSeatPin.sepU (c * G) a b d = c * NewtonSeatPin.sepU G a b d := by
  unfold NewtonSeatPin.sepU
  ring

/-- **Pair-potential homogeneity**: `pairU` at `c * G` is
`c` times `pairU` at `G`, for every mass/position pair. -/
theorem ghunt_pairU_scaling (G c : ℚ) (m x : Fin 2 → ℚ) :
    NewtonSeatPin.pairU (c * G) m x = c * NewtonSeatPin.pairU G m x := by
  unfold NewtonSeatPin.pairU
  exact ghunt_sepU_scaling G c (m 0) (m 1) |x 1 - x 0|

/-- **Total-energy homogeneity**: `totalU` at `c * G` is `c`
times `totalU` at `G`, over every finite crowd. The seat's
whole energy theory rescales with `G` and therefore
constrains no value of it. -/
theorem ghunt_totalU_scaling {n : ℕ} (G c : ℚ) (m x : Fin n → ℚ) :
    NewtonSeatPin.totalU (c * G) m x = c * NewtonSeatPin.totalU G m x := by
  unfold NewtonSeatPin.totalU
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun p _ => by ring)

/-- **Sign transport (the seat constrains no value of `G`).**
For positive `c`, the total energy at `c * G` is negative
iff the total energy at `G` is — the Newton seat's theorems
are sign statements (attraction is `pairU < 0`,
`totalU < 0`), and every one of them transports verbatim
along the scaling. A seat all of whose theorems hold at
every `c * G` prefers no `G`. -/
theorem ghunt_totalU_scaling_sign {n : ℕ} (G : ℚ) (m x : Fin n → ℚ)
    {c : ℚ} (hc : 0 < c) :
    NewtonSeatPin.totalU (c * G) m x < 0 ↔ NewtonSeatPin.totalU G m x < 0 := by
  rw [ghunt_totalU_scaling]
  constructor
  · intro h
    by_contra hX
    push_neg at hX
    exact (not_lt.mpr (mul_nonneg hc.le hX)) h
  · intro h
    exact mul_neg_of_pos_of_neg hc h

end ThetLogos
