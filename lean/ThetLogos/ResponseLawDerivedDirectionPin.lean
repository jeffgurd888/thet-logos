import Mathlib.Tactic
import ThetLogos.ResponseLawNonPoissonSeatPin

/-!
# ThetLogos.ResponseLawDerivedDirectionPin — EV-B2 / MT-EV-5 Brick 5

Draft at lane grade; census unmoved 17,116/890, ledger 264.
NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0. −1/|V| is NOT G.

**Scope.** Brick 4 (`ResponseLawNonPoissonSeatPin`) escaped Brick 3's
readback kill in form only: its `direction` is CHOSEN seat data and
its `c^2` coupling is chosen vocabulary, so MT-EV-5 stayed open with
one named missing term — a direction DERIVED from base-set data.
This brick prices that missing term from both sides and lands the
chosen route's kill at proof rank:

(i) **K-EV5-AFFINE-DERIVED (new, landed here):** the obvious derived
candidate — the Poisson field of an affine source
`a • background + b` — is exactly `a • backgroundField`. It is
therefore never an `IndependentDirection`, at any seat, for any
`a, b`: every direction derived from the background through the
affine/Poisson channel collapses to Brick 2's scalar rescaling.
Its normalized band is `(c₁ − c₂) + (c₁^2 − c₂^2) · a`, so the
only number it can add is the parameter `a` itself, handed back.

(ii) **K-EV5-CHOSEN (registered in `OGResponseCompositionPin`,
landed here for the Brick 4 seat):** a chosen independent
direction prints ANY prescribed band value `t ≠ 1` at the Brick 4
two-site seat (background edge `1/2`, compositions `2, 1`), by
choosing the constant direction `(t − 1)/6`. The band value is
therefore entirely a function of the choice, not of the seat:
Brick 4's `7` carries no derived content, and no chosen-direction
seat can serve MT-EV-5 / MT-EV-1. (`t = 1` is Brick 3's readback,
the one value an independent direction does not print here.)

(iii) **Same numbers, both routes:** at the concrete Brick 3 seat
the affine-derived direction with `a = 2` also prints band `7`
with direction edge `1` — Brick 4's exact numbers — while failing
independence. The number `7` is thus attainable by choice and by
affine parameter alike; it distinguishes nothing.

**Honest fences / narrowed missing term:** MT-EV-5 is narrowed,
NOT closed. What remains missing is now precise: a NON-affine
construction of a direction from base-set data (weights,
background, adjoint-pair structure) whose independence is proved,
not assumed, together with a coupling law derived rather than
stipulated (Brick 4's `c^2` remains chosen vocabulary). Any
nonlinear candidate (e.g. a quadratic source) must first show it
is not itself a chosen function wearing derived clothing —
K-EV5-CHOSEN fires on the choice of nonlinearity unless the base
set forces it. DN-1 grade (c) `noMeasurableCounterpart`; no
MT-EV-1 instance; no prediction. Duplicate check 2026-12-13: no
in-tree `affineDerivedDirection` or
arbitrary-band chosen-direction theorem; Bricks 1–4 and
K-EV5-CHOSEN's registration are cited, not re-proved.
Grade: T1 obstruction/kill over T5 vocabulary.
-/

namespace ThetLogos

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Affine-derived direction** (decl 1, vocabulary): the Poisson
field of the affine source `a • background + b` at a Brick 1 seat —
the first candidate for a direction derived from base-set data
rather than chosen. The parameters `a, b` are disclosed; the kill
below is that no choice of them yields independence. -/
noncomputable def affineDerivedDirection
    (S : ResponseLawPoissonSeat V) (a b : ℝ) : V → V → ℝ :=
  poissonField S.w S.hw S.hw0 S.hpos (fun i => a * S.background i + b)

/-- **Affine-derived direction, edgewise** (decl 2, T1): the
affine source differs from Brick 2's profile source at `a − 1` by
a constant, so by constant-shift blindness its field is Brick 2's
`(1 + (a − 1))`-rescaling of the background field — exactly
`a` times the background edge, no remainder. -/
theorem affineDerivedDirection_apply
    (S : ResponseLawPoissonSeat V) (a b : ℝ) (i j : V) :
    affineDerivedDirection S a b i j
      = a * poissonField S.w S.hw S.hw0 S.hpos S.background i j := by
  have hmean : meanSub (fun i => a * S.background i + b)
      = meanSub (S.profileSource (a - 1)) := by
    have hsrc : (fun i => a * S.background i + b)
        = fun i => S.profileSource (a - 1) i
            + (b + (a - 1) * meanVal S.background) := by
      funext i
      show a * S.background i + b
        = S.profileSource (a - 1) i
          + (b + (a - 1) * meanVal S.background)
      simp only [ResponseLawPoissonSeat.profileSource, meanSub]
      ring
    rw [hsrc, meanSub_add_const]
  unfold affineDerivedDirection
  rw [poissonField_eq_of_meanSub_eq _ _ _ _ _ _ hmean,
    S.poissonField_profileSource (a - 1) i j]
  ring

/-- **Affine-derived direction is a scalar multiple** (decl 3, T1):
as a field, the affine-derived direction is exactly
`a • backgroundField` — Brick 2's background alignment, restated
for the direction slot of the Brick 4 seat. -/
theorem affineDerivedDirection_eq_smul
    (S : ResponseLawPoissonSeat V) (a b : ℝ) :
    affineDerivedDirection S a b
      = a • poissonField S.w S.hw S.hw0 S.hpos S.background := by
  funext i j
  simp only [Pi.smul_apply, smul_eq_mul]
  exact affineDerivedDirection_apply S a b i j

/-- **K-EV5-AFFINE-DERIVED, landed** (decl 4, T1): no affine-derived
direction is ever independent — the Brick 4 seat built from the
background field and any affine-derived direction violates
`IndependentDirection` (witnessed by the scalar `a` itself).
Derivation through the affine/Poisson channel cannot supply
MT-EV-5's missing direction. -/
theorem not_independent_affineDerivedDirection
    (S : ResponseLawPoissonSeat V) (a b : ℝ) :
    ¬ (⟨poissonField S.w S.hw S.hw0 S.hpos S.background,
        affineDerivedDirection S a b⟩ :
        ResponseLawNonPoissonSeat V).IndependentDirection := by
  intro h
  exact h a (affineDerivedDirection_eq_smul S a b)

/-- **Affine-derived band is the parameter handed back** (decl 5,
T1): wherever the background edge is nonzero, the affine-derived
seat's normalized band is `(c₁ − c₂) + (c₁^2 − c₂^2) · a` — the
readback term plus the chosen parameter `a`, nothing derived. -/
theorem normalizedBand_affineDerivedDirection
    (S : ResponseLawPoissonSeat V) (a b : ℝ) (i j : V)
    (hbg : poissonField S.w S.hw S.hw0 S.hpos S.background i j ≠ 0)
    (c₁ c₂ : ℝ) :
    (⟨poissonField S.w S.hw S.hw0 S.hpos S.background,
        affineDerivedDirection S a b⟩ :
        ResponseLawNonPoissonSeat V).normalizedBand i j c₁ c₂
      = (c₁ - c₂) + (c₁ ^ 2 - c₂ ^ 2) * a := by
  rw [ResponseLawNonPoissonSeat.normalizedBand_eq _ i j hbg c₁ c₂]
  show (c₁ - c₂) + (c₁ ^ 2 - c₂ ^ 2)
      * (affineDerivedDirection S a b i j
        / poissonField S.w S.hw S.hw0 S.hpos S.background i j)
    = (c₁ - c₂) + (c₁ ^ 2 - c₂ ^ 2) * a
  rw [affineDerivedDirection_apply S a b i j,
    mul_comm a _, mul_div_cancel_left₀ _ hbg]

/-- **K-EV5-CHOSEN, landed for the Brick 4 seat** (decl 6, T1):
every prescribed band value `t ≠ 1` is printed by some independent
chosen-direction seat at compositions `2, 1` — take
`d = (t − 1)/6 ≠ 0`. The printed band is therefore a function of
the choice alone; no chosen direction derives a number, and
Brick 4's `7` is the `t = 7` instance of this arbitrariness. -/
theorem exists_chosenDirectionSeat_band_eq {t : ℝ} (ht : t ≠ 1) :
    ∃ S : ResponseLawNonPoissonSeat (Fin 2),
      S.IndependentDirection
        ∧ S.backgroundField 0 1 = 1 / 2
        ∧ S.normalizedBand 0 1 2 1 = t := by
  refine ⟨⟨fun i j => if i = j then 0 else 1 / 2,
    fun _ _ => (t - 1) / 6⟩, ?_, by norm_num, ?_⟩
  · intro a h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00
    exact sub_ne_zero.mpr ht h00
  · have hbgv : (⟨fun i j => if i = j then (0 : ℝ) else 1 / 2,
        fun _ _ => (t - 1) / 6⟩ :
        ResponseLawNonPoissonSeat (Fin 2)).backgroundField 0 1
        = 1 / 2 := by norm_num
    have hdirv : (⟨fun i j => if i = j then (0 : ℝ) else 1 / 2,
        fun _ _ => (t - 1) / 6⟩ :
        ResponseLawNonPoissonSeat (Fin 2)).direction 0 1
        = (t - 1) / 6 := rfl
    rw [ResponseLawNonPoissonSeat.normalizedBand_eq _ 0 1
      (by rw [hbgv]; norm_num) 2 1, hbgv, hdirv]
    ring

/-- **Brick 4's numbers without independence** (decl 7, T1): the
affine-derived seat at the concrete Brick 3 seat with `a = 2`
prints Brick 4's exact numbers — background edge `1/2`, direction
edge `1`, normalized band `7` — while failing independence.
The `7` distinguishes neither route and derives nothing. -/
theorem exists_affineDerivedSeat_band_seven_not_independent :
    ∃ S : ResponseLawNonPoissonSeat (Fin 2),
      S.backgroundField 0 1 = 1 / 2
        ∧ S.direction 0 1 = 1
        ∧ S.normalizedBand 0 1 2 1 = 7
        ∧ ¬ S.IndependentDirection := by
  refine ⟨⟨poissonField profileBandSeat.w profileBandSeat.hw
      profileBandSeat.hw0 profileBandSeat.hpos
      profileBandSeat.background,
    affineDerivedDirection profileBandSeat 2 0⟩,
    profileBandSeat_field, ?_, ?_,
    not_independent_affineDerivedDirection profileBandSeat 2 0⟩
  · show affineDerivedDirection profileBandSeat 2 0 0 1 = 1
    rw [affineDerivedDirection_apply, profileBandSeat_field]
    norm_num
  · rw [normalizedBand_affineDerivedDirection profileBandSeat 2 0 0 1
      (by rw [profileBandSeat_field]; norm_num) 2 1]
    norm_num

/-- **The Brick 5 kill package** (decl 8, T1): affine-derived
directions are never independent, and chosen independent
directions print any prescribed non-readback band. Between the
two, MT-EV-5's missing term is exactly a non-affine, non-chosen
derivation with a derived coupling — still open, now priced.
DN-1 grade (c); not MT-EV-1; NO CLAIM. -/
theorem ev5_derivedDirection_kill :
    (∀ (S : ResponseLawPoissonSeat V) (a b : ℝ),
      ¬ (⟨poissonField S.w S.hw S.hw0 S.hpos S.background,
          affineDerivedDirection S a b⟩ :
          ResponseLawNonPoissonSeat V).IndependentDirection)
      ∧ ∀ t : ℝ, t ≠ 1 →
        ∃ S : ResponseLawNonPoissonSeat (Fin 2),
          S.IndependentDirection
            ∧ S.backgroundField 0 1 = 1 / 2
            ∧ S.normalizedBand 0 1 2 1 = t :=
  ⟨fun S a b => not_independent_affineDerivedDirection S a b,
    fun _ ht => exists_chosenDirectionSeat_band_eq ht⟩

end ThetLogos
