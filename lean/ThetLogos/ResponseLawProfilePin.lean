import Mathlib.Tactic
import ThetLogos.ResponseLawPoissonSeatPin

/-!
# ThetLogos.ResponseLawProfilePin — EV-B2 / MT-EV-5 Brick 2

Zero: "continue" (2026-12-11). Brick 1 landed K-EV5-CONSTSHIFT:
constant-shift composition is exactly blind. Brick 2 asks for a
composition PROFILE derived from base-set data — non-constant,
seat-owned, not chosen (K-GTSB-CHOSEN fence).

**Construction:** the seat's own contrast profile
`meanSub background` — the exact data the Poisson field is a
function of (Brick 1's ground). Composition `c` couples to that
profile: source `background + c • meanSub background`. The profile
is DERIVED (no encoding choice); the scalar coupling `c` is the
composition variable itself, flagged vocabulary.

**Results:** (i) exact scaling — the field at composition `c` is
`(1+c)` times the background field, so this seat is NOT blind
(η-difference nonzero whenever the background field and readout
see it); (ii) the fence — composition here carries NO direction
independent of the background: the whole response factors through
the single scalar `(1+c)`. A band from this seat would be a
rescaling of background data, not composition physics — NOT an
MT-EV-1 instance, NOT a prediction. MT-EV-5 remains OPEN, narrowed
again: what is still missing is a derived profile with a direction
independent of `meanSub background`, or a non-Poisson channel.

Duplicate check 2026-12-11: no in-tree profile-response seat;
GreenOperator meanSub linearity is ground, not this seat.
Grade: T1 scaling/fence over T5 vocabulary · NO CLAIM ·
DIAL-INELIGIBLE · dials 1/4. −1/|V| is NOT G.
-/

namespace ThetLogos

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Profile source** (decl 1): background plus composition `c`
coupled to the seat's own derived contrast profile. -/
noncomputable def ResponseLawPoissonSeat.profileSource
    (S : ResponseLawPoissonSeat V) (c : ℝ) : V → ℝ :=
  fun i => S.background i + c * meanSub S.background i

/-- **Profile response** (decl 2): readout of the profile field. -/
noncomputable def ResponseLawPoissonSeat.profileResponse
    (S : ResponseLawPoissonSeat V) (c : ℝ) : ℝ :=
  S.readout (poissonField S.w S.hw S.hw0 S.hpos (S.profileSource c))

/-- **Mean-subtraction of the profile source** (decl 3, T1):
exactly `(1+c)` times the background contrast. -/
theorem ResponseLawPoissonSeat.meanSub_profileSource
    (S : ResponseLawPoissonSeat V) (c : ℝ) :
    meanSub (S.profileSource c)
      = fun i => (1 + c) * meanSub S.background i := by
  have hsum : ∑ i, S.profileSource c i = ∑ i, S.background i := by
    simp only [ResponseLawPoissonSeat.profileSource,
      Finset.sum_add_distrib, ← Finset.mul_sum, sum_meanSub_eq_zero,
      mul_zero, add_zero]
  have hmean : meanVal (S.profileSource c) = meanVal S.background := by
    simp only [meanVal, hsum]
  funext i
  simp only [meanSub, hmean, ResponseLawPoissonSeat.profileSource]
  ring

/-- **Exact field scaling** (decl 4, T1): the profile field is
`(1+c)` times the background field, edge by edge. -/
theorem ResponseLawPoissonSeat.poissonField_profileSource
    (S : ResponseLawPoissonSeat V) (c : ℝ) (i j : V) :
    poissonField S.w S.hw S.hw0 S.hpos (S.profileSource c) i j
      = (1 + c) * poissonField S.w S.hw S.hw0 S.hpos S.background i j := by
  have hlap : laplacianOp S.w
        (fun k => (1 + c) * poissonPotential S.w S.hw S.hw0 S.hpos
          S.background k)
      = laplacianOp S.w
          (poissonPotential S.w S.hw S.hw0 S.hpos (S.profileSource c)) := by
    funext a
    have hscale : laplacianOp S.w
          (fun k => (1 + c) * poissonPotential S.w S.hw S.hw0 S.hpos
            S.background k) a
        = (1 + c) * laplacianOp S.w
            (poissonPotential S.w S.hw S.hw0 S.hpos S.background) a := by
      simp only [laplacianOp, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    rw [hscale, laplacianOp_poissonPotential,
      show laplacianOp S.w
          (poissonPotential S.w S.hw S.hw0 S.hpos (S.profileSource c)) a
        = meanSub (S.profileSource c) a from
        congrFun (laplacianOp_poissonPotential S.w S.hw S.hw0 S.hpos
          (S.profileSource c)) a,
      S.meanSub_profileSource c]
  have hdrop := dropVec_eq_of_laplacianOp_eq S.w S.hw S.hw0 S.hpos
    (fun k => (1 + c) * poissonPotential S.w S.hw S.hw0 S.hpos
      S.background k)
    (poissonPotential S.w S.hw S.hw0 S.hpos (S.profileSource c)) hlap
  have := congrFun (congrFun hdrop i) j
  simpa [poissonField, dropVec_smul] using this

/-- **Non-blindness** (decl 5, T1): with an edge-evaluation readout
at an edge where the background field is nonzero, distinct
compositions give distinct responses — η-difference
`(c₁ − c₂) · field ≠ 0`. Unlike Brick 1, this seat sees `c`. -/
theorem ResponseLawPoissonSeat.profile_etaDiff_ne_zero
    (S : ResponseLawPoissonSeat V) (i j : V)
    (hread : S.readout = fun F => F i j)
    (hfield : poissonField S.w S.hw S.hw0 S.hpos S.background i j ≠ 0)
    {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) :
    S.profileResponse c₁ - S.profileResponse c₂
      = (c₁ - c₂)
        * poissonField S.w S.hw S.hw0 S.hpos S.background i j
      ∧ S.profileResponse c₁ - S.profileResponse c₂ ≠ 0 := by
  have heq : S.profileResponse c₁ - S.profileResponse c₂
      = (c₁ - c₂)
        * poissonField S.w S.hw S.hw0 S.hpos S.background i j := by
    simp only [ResponseLawPoissonSeat.profileResponse, hread,
      S.poissonField_profileSource]
    ring
  exact ⟨heq, by rw [heq]; exact mul_ne_zero (sub_ne_zero.mpr hc) hfield⟩

/-- **Background-alignment fence** (decl 6, T1): every profile
response factors through the single scalar `(1+c)` applied to the
background field — composition carries no independent direction.
Any band printed here is background rescaling, not MT-EV-1. -/
theorem ResponseLawPoissonSeat.profileResponse_factors
    (S : ResponseLawPoissonSeat V) (c : ℝ) :
    S.profileResponse c
      = S.readout (fun i j => (1 + c)
          * poissonField S.w S.hw S.hw0 S.hpos S.background i j) := by
  unfold ResponseLawPoissonSeat.profileResponse
  congr 1
  funext i j
  exact S.poissonField_profileSource c i j

end ThetLogos
