import Mathlib.Tactic
import ThetLogos.ConvexMixturePin

/-!
# SpinRestMassCorrelationPin — spin/rest-mass correlation seat

Ledger 285 census (ruler) 17,307/915. NO CLAIM, dials 1/4,
move 0. Plain finite seat, priced exactly: an intrinsic-spin
label `s : ℕ` carries degeneracy `2s+1` and Casimir value
`s(s+1)`; a rest-mass label `m : ℝ` carries the Euclidean
correlation `(2s+1) • exp(-m t)`. Spin sets the amplitude,
rest mass sets the decay rate, and the two factor cleanly:
the ratio over one time unit recovers `exp(-m)` independent
of spin, and the ratio over spin at fixed mass recovers the
degeneracy. Kill at same volume: amplitude and spin are NOT
separately determined by a correlation with unknown overall
normalization (`1 • C₁ = 3 • C₀` identically), zero rest
mass does not decay at all, and negative rest mass grows.
This is a finite correlation seat only — no particle, no
Wigner representation, no interacting statement is proved;
`InteractingOSMeasureStatement` /
`InteractingWightmanStatement` remain unproved. NOT a
continuum interacting QFT, NOT Yang–Mills, NOT Clay.
-/
namespace ThetLogos

/-- Intrinsic-spin degeneracy `2s+1`. -/
def spinDegeneracy (s : ℕ) : ℝ := 2 * s + 1

/-- Intrinsic-spin Casimir value `s(s+1)` at this seat. -/
def spinCasimir (s : ℕ) : ℝ := s * (s + 1)

/-- Rest-mass correlation: spin amplitude times mass decay. -/
noncomputable def spinRestMassCorrelation
    (s : ℕ) (m t : ℝ) : ℝ :=
  spinDegeneracy s * Real.exp (-m * t)

/-- Degeneracy is positive at every spin. -/
theorem spinDegeneracy_pos (s : ℕ) :
    0 < spinDegeneracy s := by
  unfold spinDegeneracy
  positivity

/-- Casimir value is nonnegative, zero exactly at spin 0
in the forward direction priced here. -/
theorem spinCasimir_nonneg (s : ℕ) :
    0 ≤ spinCasimir s := by
  unfold spinCasimir
  positivity

/-- Spin-1 Casimir value is `2`. -/
theorem spinCasimir_one : spinCasimir 1 = 2 := by
  norm_num [spinCasimir]

/-- At time zero the correlation is exactly the spin
degeneracy — rest mass has not acted yet. -/
theorem spinRestMassCorrelation_zero_time (s : ℕ) (m : ℝ) :
    spinRestMassCorrelation s m 0 = spinDegeneracy s := by
  simp [spinRestMassCorrelation]

/-- Correlation is positive at every spin, mass, and time. -/
theorem spinRestMassCorrelation_pos (s : ℕ) (m t : ℝ) :
    0 < spinRestMassCorrelation s m t :=
  mul_pos (spinDegeneracy_pos s) (Real.exp_pos _)

/-- Factorization: advancing time multiplies by the pure
rest-mass factor, spin untouched. -/
theorem spinRestMassCorrelation_add_time
    (s : ℕ) (m t u : ℝ) :
    spinRestMassCorrelation s m (t + u)
      = spinRestMassCorrelation s m t * Real.exp (-m * u) := by
  unfold spinRestMassCorrelation
  rw [show -m * (t + u) = -m * t + -m * u by ring,
    Real.exp_add]
  ring

/-- Positive rest mass decays: later correlation is
strictly below its time-zero value. -/
theorem spinRestMassCorrelation_decay (s : ℕ)
    {m t : ℝ} (hm : 0 < m) (ht : 0 < t) :
    spinRestMassCorrelation s m t
      < spinRestMassCorrelation s m 0 := by
  rw [spinRestMassCorrelation_zero_time]
  unfold spinRestMassCorrelation
  have hexp : Real.exp (-m * t) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < m * t := mul_pos hm ht
    linarith
  have hdeg := spinDegeneracy_pos s
  nlinarith [mul_lt_mul_of_pos_left hexp hdeg]

/-- Positive rest mass correlation tends to zero. -/
theorem spinRestMassCorrelation_tendsto_zero (s : ℕ)
    {m : ℝ} (hm : 0 < m) :
    Filter.Tendsto (spinRestMassCorrelation s m)
      Filter.atTop (nhds 0) := by
  have h2 : Filter.Tendsto (fun t : ℝ => Real.exp (-m * t))
      Filter.atTop (nhds 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.Tendsto.const_mul_atTop hm
        Filter.tendsto_id)).congr
      (fun t => by simp [neg_mul])
  have h3 := h2.const_mul (spinDegeneracy s)
  have hfun : (fun t : ℝ => spinDegeneracy s
        * Real.exp (-m * t))
      = spinRestMassCorrelation s m := rfl
  rw [← hfun]
  simpa only [mul_zero] using h3

/-- Rest mass is read off the correlation ratio over one
time unit, independent of spin: log-ratio is `-m`. -/
theorem spinRestMassCorrelation_log_ratio (s : ℕ)
    (m t : ℝ) :
    Real.log (spinRestMassCorrelation s m (t + 1)
      / spinRestMassCorrelation s m t) = -m := by
  rw [spinRestMassCorrelation_add_time]
  have hpos := spinRestMassCorrelation_pos s m t
  rw [mul_div_cancel_left₀ _ (ne_of_gt hpos)]
  simp [Real.log_exp]

/-- Spin is read off the correlation ratio at fixed mass
and time, against the spin-0 correlation: the degeneracy. -/
theorem spinRestMassCorrelation_spin_ratio (s : ℕ)
    (m t : ℝ) :
    spinRestMassCorrelation s m t
      / spinRestMassCorrelation 0 m t
      = spinDegeneracy s := by
  unfold spinRestMassCorrelation spinDegeneracy
  field_simp
  norm_num

/-- Kill: with unknown overall normalization, amplitude and
spin are not separately determined — spin 1 at amplitude 1
is spin 0 at amplitude 3, identically in time and mass. -/
theorem spinRestMassCorrelation_amplitude_spin_ambiguity
    (m t : ℝ) :
    spinRestMassCorrelation 1 m t
      = 3 * spinRestMassCorrelation 0 m t := by
  unfold spinRestMassCorrelation spinDegeneracy
  norm_num

/-- Kill: zero rest mass does not decay — the correlation
is the constant spin degeneracy at every time. -/
theorem spinRestMassCorrelation_zero_mass (s : ℕ) (t : ℝ) :
    spinRestMassCorrelation s 0 t = spinDegeneracy s := by
  simp [spinRestMassCorrelation]

/-- Kill: negative rest mass grows instead of decaying. -/
theorem spinRestMassCorrelation_negative_mass_grows (s : ℕ)
    {m t : ℝ} (hm : m < 0) (ht : 0 < t) :
    spinRestMassCorrelation s m 0
      < spinRestMassCorrelation s m t := by
  rw [spinRestMassCorrelation_zero_time]
  unfold spinRestMassCorrelation
  have hexp : 1 < Real.exp (-m * t) := by
    rw [Real.one_lt_exp_iff]
    have : 0 < -m * t := mul_pos (by linarith) ht
    exact this
  have hdeg := spinDegeneracy_pos s
  nlinarith [mul_lt_mul_of_pos_left hexp hdeg]

def SpinRestMassCorrelationCeiling : Prop := True
end ThetLogos
