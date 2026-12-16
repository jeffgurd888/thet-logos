import ThetLogos.HydrogenGibbsBridgeSeatPin

/-!
# TST-CC01-A — capacitor collapse / impulse integral seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

TST-CC01 founding line (Zero, 2026-12-15, ratified):
**`ρₑ` couples to `E`, `Δρ` couples to `g`.**
Two densities, two fields, one body-force form. Buoyancy is
a density statement: no density difference, no buoyancy —
uniform `ρ` under gravity is hydrostatic pressure gradient,
nothing rises. The force that moves hot gas is
`(ρ - ρ∞) g`; the force that moves flame ions is `ρₑ E`.

Zero's seeing (2026-12-15): the microgravity candle burns
spherical, no soot; under gravity the flame is a teardrop.
Capacitor-collapse spikes as a controlled transient that
reorganizes thermal geometry through charge-mediated force,
without assuming electrical discharge and gravitational
acceleration are the same phenomenon. Three processes kept
separate: capacitor discharge (rapid electrical release),
thermal diffusion (heat redistribution), buoyancy
(gravity-driven fluid motion).

This brick is gate CC01-A, the scalar seat (one component
along the field / gravity direction):

* Capacitor energy `E = (1/2) C V²`, charge `Q = C V`,
  exponential discharge profile `V(t) = V₀ exp (-t/τ)`,
  remaining energy `E(t) = E₀ exp (-2t/τ)`, released
  energy `E₀ - E(t)`, conservation `released + remaining
  = E₀` outright, discharge power `(2/τ) E(t)`.
* Electrical body force density `ρₑ E` and buoyancy body
  force density `Δρ g`, total `Δρ g + ρₑ E` — a real
  physical sum of two force contributions, NOT an identity
  of electromagnetism and gravity.
* Impulse integrals over duration `T` in volume `Vol`:
  `Δp_E = ∫₀ᵀ ρₑ E Vol dt`, `Δp_g = ∫₀ᵀ Δρ g Vol dt`,
  evaluated outright for constant densities/fields, total
  impulse the sum, and the matching condition: electrical
  impulse equals buoyancy impulse exactly when the
  density-field products match, `ρₑ E = Δρ g` (at positive
  volume and duration).

Kills at full volume: released energy is NOT the full
stored energy at any finite time when `E₀ > 0` (the tail
never quite empties); electrical impulse is NOT buoyancy
impulse when the density-field products differ; zero
charge density gives zero electrical force at any field —
no `ρₑ`, no coupling; zero density difference gives zero
buoyancy at any gravity — no `Δρ`, no rising.

FENCE ON ITS FACE: scalar constant-density seat. No fluid
dynamics solved, no flame geometry computed, no
electrohydrodynamic coupling proved, no claim capacitor
collapse generates gravity or reproduces buoyancy in a
real flame; the transient-vs-steady same-energy control
(CC01-C/D) is experiment, not theorem. NOT continuum
QFT/Yang–Mills/Clay. FRONTIER: CC01-B force transfer with
spatially varying `ρₑ, E`; CC01-C thermal response;
CC01-D gravity comparison experiment.
-/
namespace ThetLogos

/-! ## Capacitor energy seat -/

/-- Stored capacitor energy `E = (1/2) C V²`. -/
noncomputable def capEnergy (C V : ℝ) : ℝ := (1 / 2) * C * V ^ 2

/-- Capacitor charge `Q = C V`. -/
noncomputable def capCharge (C V : ℝ) : ℝ := C * V

theorem capEnergy_nonneg {C : ℝ} (hC : 0 ≤ C) (V : ℝ) :
    0 ≤ capEnergy C V := by
  unfold capEnergy
  positivity

theorem capEnergy_zero_voltage (C : ℝ) : capEnergy C 0 = 0 := by
  unfold capEnergy
  ring

theorem capEnergy_pos {C V : ℝ} (hC : 0 < C) (hV : V ≠ 0) :
    0 < capEnergy C V := by
  unfold capEnergy
  positivity

/-- Doubling voltage quadruples stored energy. -/
theorem capEnergy_double_voltage (C V : ℝ) :
    capEnergy C (2 * V) = 4 * capEnergy C V := by
  unfold capEnergy
  ring

/-- Parallel capacitors: energies add. -/
theorem capEnergy_parallel (C₁ C₂ V : ℝ) :
    capEnergy (C₁ + C₂) V = capEnergy C₁ V + capEnergy C₂ V := by
  unfold capEnergy
  ring

/-- Energy in charge form: `E = Q² / (2C)` at `C ≠ 0`. -/
theorem capEnergy_charge_form {C : ℝ} (hC : C ≠ 0) (V : ℝ) :
    capEnergy C V = capCharge C V ^ 2 / (2 * C) := by
  unfold capEnergy capCharge
  field_simp

/-! ## Exponential discharge profile -/

/-- Discharge voltage profile `V(t) = V₀ exp (-t/τ)`. -/
noncomputable def dischargeVoltage (V₀ τ t : ℝ) : ℝ :=
  V₀ * Real.exp (-(t / τ))

theorem dischargeVoltage_zero (V₀ τ : ℝ) :
    dischargeVoltage V₀ τ 0 = V₀ := by
  unfold dischargeVoltage
  simp

/-- Remaining energy profile: `E(t) = E₀ exp (-2t/τ)`. -/
theorem capEnergy_discharge (C V₀ τ t : ℝ) :
    capEnergy C (dischargeVoltage V₀ τ t)
      = capEnergy C V₀ * Real.exp (-(2 * t / τ)) := by
  unfold capEnergy dischargeVoltage
  rw [mul_pow, ← Real.exp_nat_mul]
  ring_nf

/-- Released energy by time `t`: `E₀ - E(t)`. -/
noncomputable def releasedEnergy (C V₀ τ t : ℝ) : ℝ :=
  capEnergy C V₀ - capEnergy C (dischargeVoltage V₀ τ t)

/-- Energy conservation outright: released + remaining = stored. -/
theorem released_add_remaining (C V₀ τ t : ℝ) :
    releasedEnergy C V₀ τ t
        + capEnergy C (dischargeVoltage V₀ τ t)
      = capEnergy C V₀ := by
  unfold releasedEnergy
  ring

theorem releasedEnergy_zero_time (C V₀ τ : ℝ) :
    releasedEnergy C V₀ τ 0 = 0 := by
  unfold releasedEnergy
  rw [dischargeVoltage_zero, sub_self]

theorem releasedEnergy_nonneg {C τ t : ℝ} (hC : 0 ≤ C)
    (hτ : 0 < τ) (ht : 0 ≤ t) (V₀ : ℝ) :
    0 ≤ releasedEnergy C V₀ τ t := by
  unfold releasedEnergy
  rw [capEnergy_discharge]
  have hexp : Real.exp (-(2 * t / τ)) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have : 0 ≤ 2 * t / τ := by positivity
    linarith
  have hE := capEnergy_nonneg hC V₀
  nlinarith [mul_le_mul_of_nonneg_left hexp hE]

theorem releasedEnergy_le_stored {C : ℝ} (hC : 0 ≤ C)
    (V₀ τ t : ℝ) :
    releasedEnergy C V₀ τ t ≤ capEnergy C V₀ := by
  unfold releasedEnergy
  have h := capEnergy_nonneg hC (dischargeVoltage V₀ τ t)
  linarith

/-- Kill: at any finite time the tail has not emptied —
released is strictly less than stored when `E₀ > 0`. -/
theorem releasedEnergy_lt_stored {C V₀ : ℝ} (hC : 0 < C)
    (hV : V₀ ≠ 0) (τ t : ℝ) :
    releasedEnergy C V₀ τ t < capEnergy C V₀ := by
  unfold releasedEnergy
  have h : 0 < capEnergy C (dischargeVoltage V₀ τ t) := by
    apply capEnergy_pos hC
    unfold dischargeVoltage
    exact mul_ne_zero hV (Real.exp_ne_zero _)
  linarith

/-- Discharge power `P(t) = (2/τ) E(t)`: the collapse rate
is set by the time constant. -/
noncomputable def dischargePower (C V₀ τ t : ℝ) : ℝ :=
  (2 / τ) * capEnergy C (dischargeVoltage V₀ τ t)

theorem dischargePower_nonneg {C τ : ℝ} (hC : 0 ≤ C)
    (hτ : 0 < τ) (V₀ t : ℝ) :
    0 ≤ dischargePower C V₀ τ t := by
  unfold dischargePower
  apply mul_nonneg _ (capEnergy_nonneg hC _)
  positivity

theorem dischargePower_zero_time (C V₀ τ : ℝ) :
    dischargePower C V₀ τ 0 = (2 / τ) * capEnergy C V₀ := by
  unfold dischargePower
  rw [dischargeVoltage_zero]

/-! ## Two densities, two fields, one body-force form -/

/-- Electrical body force density `ρₑ E`: charge density
couples to the electric field. -/
noncomputable def electricForceDensity (ρe E : ℝ) : ℝ := ρe * E

/-- Buoyancy body force density `Δρ g`: density difference
couples to gravity. -/
noncomputable def buoyancyForceDensity (Δρ g : ℝ) : ℝ := Δρ * g

/-- Total body force density: a sum of two contributions,
not an identity of the two phenomena. -/
noncomputable def totalForceDensity (Δρ g ρe E : ℝ) : ℝ :=
  buoyancyForceDensity Δρ g + electricForceDensity ρe E

theorem totalForceDensity_eq (Δρ g ρe E : ℝ) :
    totalForceDensity Δρ g ρe E = Δρ * g + ρe * E := rfl

/-- Kill: no charge density, no electrical coupling,
at any field strength. -/
theorem electricForceDensity_zero_charge (E : ℝ) :
    electricForceDensity 0 E = 0 := by
  unfold electricForceDensity
  ring

/-- Kill: no density difference, no buoyancy,
at any gravity. -/
theorem buoyancyForceDensity_zero_density (g : ℝ) :
    buoyancyForceDensity 0 g = 0 := by
  unfold buoyancyForceDensity
  ring

/-- Microgravity seat: at `g = 0` the total force is the
electrical term alone — directional motion without
buoyancy, and it is not gravity. -/
theorem totalForceDensity_microgravity (Δρ ρe E : ℝ) :
    totalForceDensity Δρ 0 ρe E = electricForceDensity ρe E := by
  unfold totalForceDensity buoyancyForceDensity
  ring

/-! ## Impulse integrals -/

/-- Electrical impulse `Δp_E = ∫₀ᵀ ρₑ E Vol dt`. -/
noncomputable def electricImpulse (ρe E Vol T : ℝ) : ℝ :=
  ∫ _t in (0 : ℝ)..T, electricForceDensity ρe E * Vol

/-- Buoyancy impulse `Δp_g = ∫₀ᵀ Δρ g Vol dt`. -/
noncomputable def buoyancyImpulse (Δρ g Vol T : ℝ) : ℝ :=
  ∫ _t in (0 : ℝ)..T, buoyancyForceDensity Δρ g * Vol

theorem electricImpulse_eq (ρe E Vol T : ℝ) :
    electricImpulse ρe E Vol T = ρe * E * Vol * T := by
  unfold electricImpulse electricForceDensity
  rw [intervalIntegral.integral_const]
  simp [smul_eq_mul]
  ring

theorem buoyancyImpulse_eq (Δρ g Vol T : ℝ) :
    buoyancyImpulse Δρ g Vol T = Δρ * g * Vol * T := by
  unfold buoyancyImpulse buoyancyForceDensity
  rw [intervalIntegral.integral_const]
  simp [smul_eq_mul]
  ring

/-- Total impulse is the sum of the two impulses. -/
theorem total_impulse_eq (Δρ g ρe E Vol T : ℝ) :
    (∫ _t in (0 : ℝ)..T, totalForceDensity Δρ g ρe E * Vol)
      = buoyancyImpulse Δρ g Vol T + electricImpulse ρe E Vol T := by
  rw [electricImpulse_eq, buoyancyImpulse_eq]
  unfold totalForceDensity buoyancyForceDensity electricForceDensity
  rw [intervalIntegral.integral_const]
  simp [smul_eq_mul]
  ring

theorem electricImpulse_zero_charge (E Vol T : ℝ) :
    electricImpulse 0 E Vol T = 0 := by
  rw [electricImpulse_eq]
  ring

theorem buoyancyImpulse_zero_density (g Vol T : ℝ) :
    buoyancyImpulse 0 g Vol T = 0 := by
  rw [buoyancyImpulse_eq]
  ring

theorem electricImpulse_zero_duration (ρe E Vol : ℝ) :
    electricImpulse ρe E Vol 0 = 0 := by
  rw [electricImpulse_eq]
  ring

/-- The matching condition, forward: equal density-field
products deliver equal impulses. -/
theorem impulse_match_of_product_match {Δρ g ρe E : ℝ}
    (h : ρe * E = Δρ * g) (Vol T : ℝ) :
    electricImpulse ρe E Vol T = buoyancyImpulse Δρ g Vol T := by
  rw [electricImpulse_eq, buoyancyImpulse_eq, h]

/-- The matching condition, reverse: at positive volume
and duration, equal impulses force the density-field
products to match — the measurable bridge. -/
theorem product_match_of_impulse_match {Δρ g ρe E Vol T : ℝ}
    (hVol : 0 < Vol) (hT : 0 < T)
    (h : electricImpulse ρe E Vol T
      = buoyancyImpulse Δρ g Vol T) :
    ρe * E = Δρ * g := by
  rw [electricImpulse_eq, buoyancyImpulse_eq] at h
  have hVT : Vol * T ≠ 0 := mul_ne_zero (ne_of_gt hVol) (ne_of_gt hT)
  have : (ρe * E) * (Vol * T) = (Δρ * g) * (Vol * T) := by
    linear_combination h
  exact mul_right_cancel₀ hVT this

/-- Kill: mismatched density-field products deliver
mismatched impulses — electrical impulse is not buoyancy
impulse for free. -/
theorem impulse_ne_of_product_ne {Δρ g ρe E Vol T : ℝ}
    (hVol : 0 < Vol) (hT : 0 < T) (h : ρe * E ≠ Δρ * g) :
    electricImpulse ρe E Vol T ≠ buoyancyImpulse Δρ g Vol T := by
  intro himp
  exact h (product_match_of_impulse_match hVol hT himp)

/-- Impulse scales linearly with duration: a persistent
field and a transient are compared by area, not peak. -/
theorem electricImpulse_add_duration (ρe E Vol T₁ T₂ : ℝ) :
    electricImpulse ρe E Vol (T₁ + T₂)
      = electricImpulse ρe E Vol T₁
        + electricImpulse ρe E Vol T₂ := by
  rw [electricImpulse_eq, electricImpulse_eq, electricImpulse_eq]
  ring

end ThetLogos
