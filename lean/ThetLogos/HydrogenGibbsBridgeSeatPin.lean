import ThetLogos.FullAssembledRPBesselSeatPin

/-!
# Ledger 334 — hydrogen-line / Gibbs bridge seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Zero's seeing (2026-12-15): the neutral hydrogen line is
basically the rainbow equivalent in radio waves, reflecting.
This brick builds the equivalent bridge into Gibbs: the
two-state spin-flip system as a Gibbs/KMS seat.

* Two-level Hamiltonian seat: ground energy `0`, excited
  energy `Δ` (the hyperfine gap). Gibbs weights at inverse
  temperature `β`: partition function `Z = 1 + exp (-βΔ)`,
  ground weight `1 / Z`, excited weight `exp (-βΔ) / Z`,
  summing to `1`, both positive.
* KMS / detailed-balance face: excited weight is exactly
  `exp (-βΔ)` times ground weight; emission flux
  (excited population × rate) equals absorption flux
  (ground population × rate × `exp (-βΔ)`) outright — net
  flux zero at equilibrium, emission/absorption population
  ratio exactly `exp (-βΔ)`.
* Line frequency as energy gap: in units `ħ = 1` the line
  frequency is the gap itself; the emitted photon carries
  exactly the gap energy.
* Doppler shift as velocity parameter: observed frequency
  `ν₀ (1 - v)` (nonrelativistic, `c = 1`) — injective in
  velocity, redshift for recession, blueshift for approach,
  velocity order reverses frequency order: position along
  the frequency axis reads velocity the way position along
  the rainbow reads color.
* Spectrum as sum of shifted lines: a finite sum of
  Gaussian line profiles at Doppler-shifted centers with
  nonnegative amplitudes is nonnegative, additive over
  cloud families, and a single cloud peaks at its center.

Kills at full volume: populations are NOT equal when
`βΔ > 0` (no flat equilibrium); the shifted line is NOT
the rest line when `v ≠ 0`; a two-cloud spectrum is NOT a
one-cloud spectrum at the shared center (amplitudes add).

FENCE ON ITS FACE: this is the finite two-state Gibbs
seat and a classical Doppler/profile spectrum model. No
quantized electromagnetic field, no radiative transfer, no
relativistic Doppler formula, no continuum limit, no mass
gap, NOT continuum QFT/Yang–Mills/Clay, and the rainbow
reading is analogy priced as order-reversal, not identity.
FRONTIER: arbitrary-degree assembled reflection positivity,
bounded-diagonal rotation-covariant reflection-positive
covariance, uniform clustering continuum limit, mass-gap
seat non-degenerate.
-/
namespace ThetLogos

/-! ## Two-level Gibbs seat -/

/-- Partition function of the two-level system, ground
energy `0`, excited energy `Δ`, inverse temperature `β`. -/
noncomputable def twoLevelZ (β Δ : ℝ) : ℝ := 1 + Real.exp (-(β * Δ))

/-- Gibbs weight of the ground (spin-aligned) state. -/
noncomputable def gibbsGround (β Δ : ℝ) : ℝ := 1 / twoLevelZ β Δ

/-- Gibbs weight of the excited (spin-flipped) state. -/
noncomputable def gibbsExcited (β Δ : ℝ) : ℝ :=
  Real.exp (-(β * Δ)) / twoLevelZ β Δ

theorem twoLevelZ_pos (β Δ : ℝ) : 0 < twoLevelZ β Δ := by
  unfold twoLevelZ
  positivity

theorem gibbsGround_pos (β Δ : ℝ) : 0 < gibbsGround β Δ := by
  unfold gibbsGround
  exact div_pos one_pos (twoLevelZ_pos β Δ)

theorem gibbsExcited_pos (β Δ : ℝ) : 0 < gibbsExcited β Δ := by
  unfold gibbsExcited
  exact div_pos (Real.exp_pos _) (twoLevelZ_pos β Δ)

theorem gibbs_weights_sum (β Δ : ℝ) :
    gibbsGround β Δ + gibbsExcited β Δ = 1 := by
  unfold gibbsGround gibbsExcited twoLevelZ
  field_simp

theorem gibbsGround_le_one (β Δ : ℝ) : gibbsGround β Δ ≤ 1 := by
  have h := gibbs_weights_sum β Δ
  have := gibbsExcited_pos β Δ
  linarith

theorem gibbsExcited_le_one (β Δ : ℝ) : gibbsExcited β Δ ≤ 1 := by
  have h := gibbs_weights_sum β Δ
  have := gibbsGround_pos β Δ
  linarith

/-- KMS face: excited weight is `exp (-βΔ)` times ground. -/
theorem gibbsExcited_eq_exp_mul_ground (β Δ : ℝ) :
    gibbsExcited β Δ = Real.exp (-(β * Δ)) * gibbsGround β Δ := by
  unfold gibbsExcited gibbsGround
  rw [mul_one_div]

/-- Emission/absorption population ratio is `exp (-βΔ)`. -/
theorem gibbs_ratio (β Δ : ℝ) :
    gibbsExcited β Δ / gibbsGround β Δ = Real.exp (-(β * Δ)) := by
  rw [gibbsExcited_eq_exp_mul_ground, mul_div_assoc,
    div_self (ne_of_gt (gibbsGround_pos β Δ)), mul_one]

theorem gibbsExcited_lt_ground {β Δ : ℝ} (h : 0 < β * Δ) :
    gibbsExcited β Δ < gibbsGround β Δ := by
  rw [gibbsExcited_eq_exp_mul_ground]
  have hexp : Real.exp (-(β * Δ)) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hg := gibbsGround_pos β Δ
  nlinarith [mul_lt_mul_of_pos_right hexp hg]

theorem gibbs_equal_at_zero_beta (Δ : ℝ) :
    gibbsGround 0 Δ = 1 / 2 ∧ gibbsExcited 0 Δ = 1 / 2 := by
  unfold gibbsGround gibbsExcited twoLevelZ
  simp
  norm_num

/-- Kill: populations are not equal at positive `βΔ`. -/
theorem gibbsExcited_ne_ground {β Δ : ℝ} (h : 0 < β * Δ) :
    gibbsExcited β Δ ≠ gibbsGround β Δ :=
  ne_of_lt (gibbsExcited_lt_ground h)

/-! ## Detailed balance: emission and absorption fluxes -/

/-- Emission flux: excited population times rate `A`. -/
noncomputable def emissionFlux (β Δ A : ℝ) : ℝ := gibbsExcited β Δ * A

/-- Absorption flux: ground population times rate `A`
times the Boltzmann factor. -/
noncomputable def absorptionFlux (β Δ A : ℝ) : ℝ :=
  gibbsGround β Δ * A * Real.exp (-(β * Δ))

/-- Detailed balance outright: the fluxes are equal. -/
theorem detailed_balance (β Δ A : ℝ) :
    emissionFlux β Δ A = absorptionFlux β Δ A := by
  unfold emissionFlux absorptionFlux
  rw [gibbsExcited_eq_exp_mul_ground]
  ring

theorem net_flux_zero (β Δ A : ℝ) :
    emissionFlux β Δ A - absorptionFlux β Δ A = 0 := by
  rw [detailed_balance, sub_self]

theorem emissionFlux_nonneg {β Δ A : ℝ} (hA : 0 ≤ A) :
    0 ≤ emissionFlux β Δ A :=
  mul_nonneg (le_of_lt (gibbsExcited_pos β Δ)) hA

/-! ## Mean energy and fluctuation -/

/-- Mean energy of the two-level Gibbs state. -/
noncomputable def twoLevelMeanEnergy (β Δ : ℝ) : ℝ :=
  Δ * gibbsExcited β Δ

theorem twoLevelMeanEnergy_nonneg {β Δ : ℝ} (hΔ : 0 ≤ Δ) :
    0 ≤ twoLevelMeanEnergy β Δ :=
  mul_nonneg hΔ (le_of_lt (gibbsExcited_pos β Δ))

theorem twoLevelMeanEnergy_le {β Δ : ℝ} (hΔ : 0 ≤ Δ) :
    twoLevelMeanEnergy β Δ ≤ Δ := by
  unfold twoLevelMeanEnergy
  nlinarith [gibbsExcited_le_one β Δ, gibbsExcited_pos β Δ]

/-- Energy variance face: `Δ² · p_ground · p_excited`. -/
theorem twoLevel_variance_face (β Δ : ℝ) :
    Δ ^ 2 * gibbsExcited β Δ - twoLevelMeanEnergy β Δ ^ 2
      = Δ ^ 2 * (gibbsGround β Δ * gibbsExcited β Δ) := by
  unfold twoLevelMeanEnergy
  have h := gibbs_weights_sum β Δ
  linear_combination (-(Δ ^ 2 * gibbsExcited β Δ)) * h

/-! ## Line frequency as energy gap, Doppler shift -/

/-- Line frequency in units `ħ = 1`: the gap itself. -/
noncomputable def lineFreq (Δ : ℝ) : ℝ := Δ

theorem lineFreq_eq_gap (Δ : ℝ) : lineFreq Δ = Δ := rfl

/-- Nonrelativistic Doppler shift, `c = 1`: recession
velocity `v` redshifts the line. -/
noncomputable def dopplerFreq (ν₀ v : ℝ) : ℝ := ν₀ * (1 - v)

theorem dopplerFreq_zero_velocity (ν₀ : ℝ) : dopplerFreq ν₀ 0 = ν₀ := by
  unfold dopplerFreq
  ring

theorem dopplerFreq_injective {ν₀ : ℝ} (hν : ν₀ ≠ 0) :
    Function.Injective (dopplerFreq ν₀) := by
  intro a b hab
  unfold dopplerFreq at hab
  have := mul_left_cancel₀ hν hab
  linarith

theorem dopplerFreq_redshift {ν₀ v : ℝ} (hν : 0 < ν₀) (hv : 0 < v) :
    dopplerFreq ν₀ v < ν₀ := by
  unfold dopplerFreq
  nlinarith

theorem dopplerFreq_blueshift {ν₀ v : ℝ} (hν : 0 < ν₀) (hv : v < 0) :
    ν₀ < dopplerFreq ν₀ v := by
  unfold dopplerFreq
  nlinarith

/-- Rainbow face: velocity order reverses frequency order —
position along the frequency axis reads velocity. -/
theorem dopplerFreq_order_reverses {ν₀ v w : ℝ} (hν : 0 < ν₀)
    (h : v < w) : dopplerFreq ν₀ w < dopplerFreq ν₀ v := by
  unfold dopplerFreq
  nlinarith

/-- Kill: shifted line is not the rest line at `v ≠ 0`. -/
theorem dopplerFreq_ne_rest {ν₀ v : ℝ} (hν : ν₀ ≠ 0) (hv : v ≠ 0) :
    dopplerFreq ν₀ v ≠ ν₀ := by
  unfold dopplerFreq
  intro h
  apply hv
  have : ν₀ * (1 - v) = ν₀ * 1 := by rw [h]; ring
  have := mul_left_cancel₀ hν this
  linarith

/-! ## Spectrum as sum of shifted lines -/

/-- Gaussian line profile. -/
noncomputable def lineProfile (x : ℝ) : ℝ := Real.exp (-(x ^ 2))

theorem lineProfile_pos (x : ℝ) : 0 < lineProfile x := by
  unfold lineProfile
  positivity

theorem lineProfile_zero : lineProfile 0 = 1 := by
  unfold lineProfile
  simp

theorem lineProfile_le_one (x : ℝ) : lineProfile x ≤ 1 := by
  unfold lineProfile
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg x]

theorem lineProfile_even (x : ℝ) : lineProfile (-x) = lineProfile x := by
  unfold lineProfile
  ring_nf

/-- Spectrum of a finite family of clouds: sum of
amplitude-weighted profiles at Doppler-shifted centers. -/
noncomputable def cloudSpectrum {ι : Type*} (s : Finset ι)
    (amp vel : ι → ℝ) (ν₀ ν : ℝ) : ℝ :=
  ∑ i ∈ s, amp i * lineProfile (ν - dopplerFreq ν₀ (vel i))

theorem cloudSpectrum_empty {ι : Type*} (amp vel : ι → ℝ) (ν₀ ν : ℝ) :
    cloudSpectrum (∅ : Finset ι) amp vel ν₀ ν = 0 := by
  unfold cloudSpectrum
  simp

theorem cloudSpectrum_nonneg {ι : Type*} (s : Finset ι)
    {amp vel : ι → ℝ} (hamp : ∀ i, 0 ≤ amp i) (ν₀ ν : ℝ) :
    0 ≤ cloudSpectrum s amp vel ν₀ ν := by
  unfold cloudSpectrum
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (hamp i) (le_of_lt (lineProfile_pos _))

theorem cloudSpectrum_singleton {ι : Type*} (i : ι)
    (amp vel : ι → ℝ) (ν₀ ν : ℝ) :
    cloudSpectrum {i} amp vel ν₀ ν
      = amp i * lineProfile (ν - dopplerFreq ν₀ (vel i)) := by
  unfold cloudSpectrum
  simp

/-- A single cloud peaks at its shifted center. -/
theorem cloudSpectrum_singleton_peak {ι : Type*} (i : ι)
    {amp vel : ι → ℝ} (hamp : 0 ≤ amp i) (ν₀ ν : ℝ) :
    cloudSpectrum {i} amp vel ν₀ ν
      ≤ cloudSpectrum {i} amp vel ν₀ (dopplerFreq ν₀ (vel i)) := by
  rw [cloudSpectrum_singleton, cloudSpectrum_singleton]
  have h1 : lineProfile (dopplerFreq ν₀ (vel i) - dopplerFreq ν₀ (vel i))
      = 1 := by
    rw [sub_self]
    exact lineProfile_zero
  rw [h1, mul_one]
  nlinarith [lineProfile_le_one (ν - dopplerFreq ν₀ (vel i)),
    lineProfile_pos (ν - dopplerFreq ν₀ (vel i))]

theorem cloudSpectrum_union {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    (hdisj : Disjoint s t) (amp vel : ι → ℝ) (ν₀ ν : ℝ) :
    cloudSpectrum (s ∪ t) amp vel ν₀ ν
      = cloudSpectrum s amp vel ν₀ ν + cloudSpectrum t amp vel ν₀ ν := by
  unfold cloudSpectrum
  exact Finset.sum_union hdisj

/-- Kill: two clouds at one center are not one cloud —
amplitudes add at the peak. -/
theorem cloudSpectrum_two_ne_one {a b : ℝ} (_ha : 0 < a) (hb : 0 < b)
    (ν₀ v : ℝ) :
    cloudSpectrum ({0, 1} : Finset ℕ)
        (fun i => if i = 0 then a else b) (fun _ => v) ν₀
        (dopplerFreq ν₀ v)
      ≠ cloudSpectrum ({0} : Finset ℕ)
        (fun i => if i = 0 then a else b) (fun _ => v) ν₀
        (dopplerFreq ν₀ v) := by
  unfold cloudSpectrum
  simp [Finset.sum_pair (show (0 : ℕ) ≠ 1 by norm_num), lineProfile_zero]
  linarith

end ThetLogos
