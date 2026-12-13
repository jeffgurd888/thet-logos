import Mathlib.Tactic
import ThetLogos.PoissonTotalMassBlindness

/-!
# ThetLogos.ResponseLawPoissonSeatPin — EV-B2 / MT-EV-5 Brick 1

Zero order 2026-12-11: fire EV-B2 road-to-claim (Road-to-Claim Map
2026-12-09 §8.1; Register B3/B10). MT-EV-5 = a seat carrying
test-body × background factorization WITH a composition/state
variable, whose proved law prints a band for κ or η, judged by
MICROSCOPE / Eöt-Wash / ¹⁸⁰ᵐTa under T1–T3. This brick does NOT
build that seat. It builds the first honest step and its kill:

**Brick 1 (this file):** the Poisson-seat response vocabulary —
background source `g`, test-body composition variable `c` entering
as a constant shift of the source, arbitrary readout `F` of the
canonical Poisson field — and the proved obstruction: the response
is **exactly composition-blind**, so the η-difference of any two
compositions is **exactly 0**.

**Circularity trace (invent-to-prove):** background, field, and
readout are base-set data (`ThermalChargePoisson` forcing +
`PoissonTotalMassBlindness`). The composition encoding `g + c` is
CHOSEN vocabulary, flagged on its face — and the theorem is
precisely that this chosen encoding is degenerate: it can print
only η = 0, the equivalence-principle null, by construction, not
by derivation from composition-sensitive structure. A band printed
this way would be K-GTSB-CHOSEN / readback, not MT-EV-1. Kill
**K-EV5-CONSTSHIFT** armed and landed here at proof rank: no
constant-shift composition seat can serve EV-B2. What MT-EV-5
still needs: a composition profile derived from base-set data
(non-constant, seat-owned), or a response channel that does not
factor through the Poisson field alone — neither exists in-tree
today (duplicate check 2026-12-11: GravityPoseResponse / OG /
String response laws carry no test-body × background composition
seat; response-law menu remains EMPTY of a non-degenerate entry).

**Grade: T1 obstruction over T5 vocabulary · NO CLAIM ·
DIAL-INELIGIBLE · dials 1/4, move 0. −1/|V| is NOT G; η = 0 here
is a degeneracy verdict, NOT a prediction.**
-/

namespace ThetLogos

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Poisson response seat** (declaration 1, vocabulary): a
background source on the finite seat, a test-body composition
variable entering as a constant shift, and a readout of the
canonical Poisson field. The constant-shift encoding is chosen
vocabulary — see the kill below. -/
structure ResponseLawPoissonSeat (V : Type*) [Fintype V] [DecidableEq V] where
  w : V → V → ℝ
  hw : ∀ i j, w i j = w j i
  hw0 : ∀ i j, 0 ≤ w i j
  hpos : ∀ i j, i ≠ j → 0 < w i j
  background : V → ℝ
  readout : (V → V → ℝ) → ℝ

/-- **Response at composition `c`** (declaration 2): readout of the
Poisson field of background-plus-constant-composition-shift. -/
noncomputable def ResponseLawPoissonSeat.response
    (S : ResponseLawPoissonSeat V) (c : ℝ) : ℝ :=
  S.readout (poissonField S.w S.hw S.hw0 S.hpos (fun i => S.background i + c))

/-- **η-difference** (declaration 3): response difference between
two compositions — the shape an EV-B2 band would judge. -/
noncomputable def ResponseLawPoissonSeat.etaDiff
    (S : ResponseLawPoissonSeat V) (c₁ c₂ : ℝ) : ℝ :=
  S.response c₁ - S.response c₂

/-- **Composition blindness** (declaration 4, T1): the response is
independent of the composition variable, for every seat and every
readout. Consumes `poissonField_add_const` at its landed shape. -/
theorem ResponseLawPoissonSeat.response_const
    (S : ResponseLawPoissonSeat V) (c : ℝ) :
    S.response c = S.response 0 := by
  unfold ResponseLawPoissonSeat.response
  rw [poissonField_add_const]
  simp

/-- **K-EV5-CONSTSHIFT, landed** (declaration 5, T1): the
η-difference of any two compositions at any Poisson response seat
is exactly zero. The constant-shift seat prints only the null, by
construction — degenerate, dial-ineligible, not a prediction and
not an MT-EV-1 instance. -/
theorem ResponseLawPoissonSeat.etaDiff_eq_zero
    (S : ResponseLawPoissonSeat V) (c₁ c₂ : ℝ) :
    S.etaDiff c₁ c₂ = 0 := by
  unfold ResponseLawPoissonSeat.etaDiff
  rw [S.response_const c₁, S.response_const c₂, sub_self]

end ThetLogos
