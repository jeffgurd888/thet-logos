import Mathlib.Tactic
import ThetLogos.InfiniteRelaxationToZeroPin

/-!
# AnalyticContinuationSeatPin — Euclidean decay continued to complex time

Ledger 288 census (ruler) 17,344/918. NO CLAIM, dials 1/4,
moved 0. Plain analytic-continuation seat with logical names:
the Euclidean decay `exp(-m t)` at real time `t` is the real
restriction of the entire function `exp(-m z)` at complex time
`z`. That one function carries both faces: on the real axis it
decays (Euclidean / OS shape), on the imaginary axis it is a
unit-norm phase (Wick-rotated / Wightman shape). It is
differentiable everywhere, never zero, multiplicative in time,
and its derivative reads off `-m`. Real mass is uniquely
recovered from the value at time `1`. Kills at same volume:
complex mass is NOT recovered from one boundary value —
`m` and `m + 2πi` agree at time `1`; the continued function
is periodic in imaginary time at unit mass, so one value does
not determine the argument; zero mass is constant `1` and
never decays. This is a finite one-mode seat only — it does
NOT supply `IsBoundaryValueOf` for Schwinger distributions,
no OS reconstruction is proved, no interacting bundle is
constructed; `InteractingOSMeasureStatement` /
`InteractingWightmanStatement` remain unproved. NOT a
continuum interacting QFT, NOT Yang–Mills, NOT Clay.
-/
namespace ThetLogos

/-- Analytic continuation seat: Euclidean decay `exp(-m t)`
continued to complex time `z`, at complex mass `m`. -/
noncomputable def analyticContinuationExponential
    (m z : ℂ) : ℂ :=
  Complex.exp (-m * z)

/-- Euclidean face: at real mass and real time the continued
function is the ordinary real decay, embedded in `ℂ`. -/
theorem analyticContinuationExponential_restrict_real
    (m t : ℝ) :
    analyticContinuationExponential m t
      = (Real.exp (-m * t) : ℂ) := by
  unfold analyticContinuationExponential
  rw [show (-(m : ℂ) * (t : ℂ)) = ((-m * t : ℝ) : ℂ) by
    push_cast; ring, Complex.ofReal_exp]

/-- Time zero is vacuum normalization: value `1` at every mass. -/
theorem analyticContinuationExponential_zero_time
    (m : ℂ) :
    analyticContinuationExponential m 0 = 1 := by
  simp [analyticContinuationExponential]

/-- Multiplicative in time: continuation of a semigroup. -/
theorem analyticContinuationExponential_add_time
    (m z w : ℂ) :
    analyticContinuationExponential m (z + w)
      = analyticContinuationExponential m z
        * analyticContinuationExponential m w := by
  unfold analyticContinuationExponential
  rw [show -m * (z + w) = -m * z + -m * w by ring,
    Complex.exp_add]

/-- The continued decay never vanishes at any complex time. -/
theorem analyticContinuationExponential_ne_zero
    (m z : ℂ) :
    analyticContinuationExponential m z ≠ 0 :=
  Complex.exp_ne_zero _

/-- Analyticity at this seat: differentiable on all of `ℂ`,
for every mass. -/
theorem analyticContinuationExponential_differentiable
    (m : ℂ) :
    Differentiable ℂ (analyticContinuationExponential m) := by
  unfold analyticContinuationExponential
  exact Complex.differentiable_exp.comp
    ((differentiable_const _).mul differentiable_id)

/-- Derivative reads off the mass: `f'(z) = -m • f(z)`. -/
theorem analyticContinuationExponential_deriv
    (m z : ℂ) :
    deriv (analyticContinuationExponential m) z
      = -m * analyticContinuationExponential m z := by
  have hderiv : HasDerivAt (analyticContinuationExponential m)
      (-m * analyticContinuationExponential m z) z := by
    have h1 : HasDerivAt (fun z : ℂ => -m * z) (-m) z := by
      simpa using (hasDerivAt_id z).const_mul (-m)
    have h2 := (Complex.hasDerivAt_exp (-m * z)).comp z h1
    have hfun : analyticContinuationExponential m
        = Complex.exp ∘ HMul.hMul (-m) := by
      funext w
      simp only [analyticContinuationExponential, Function.comp_apply]
    rw [hfun]
    convert h2 using 1
    simp only [Function.comp_apply]
    ring
  exact hderiv.deriv

/-- Euclidean decay norm: at real mass and real time the norm
is the real exponential decay itself. -/
theorem analyticContinuationExponential_real_norm
    (m t : ℝ) :
    ‖analyticContinuationExponential m t‖
      = Real.exp (-m * t) := by
  rw [analyticContinuationExponential_restrict_real,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

/-- Positive real mass: the Euclidean face tends to `0` as
real time tends to infinity. -/
theorem analyticContinuationExponential_real_tendsto_zero
    {m : ℝ} (hm : 0 < m) :
    Filter.Tendsto
      (fun t : ℝ => analyticContinuationExponential m t)
      Filter.atTop (nhds 0) := by
  have hnorm : Filter.Tendsto
      (fun t : ℝ => ‖analyticContinuationExponential m t‖)
      Filter.atTop (nhds 0) := by
    simp only [analyticContinuationExponential_real_norm]
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.Tendsto.const_mul_atTop hm
        Filter.tendsto_id)).congr
      (fun t => by simp [neg_mul])
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- Wick face: at real mass and imaginary time the continued
function is a unit-norm phase — decay becomes oscillation. -/
theorem analyticContinuationExponential_wick_norm_one
    (m t : ℝ) :
    ‖analyticContinuationExponential m (Complex.I * t)‖
      = 1 := by
  unfold analyticContinuationExponential
  rw [show -(m : ℂ) * (Complex.I * (t : ℂ))
      = ((-m * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Real mass is uniquely recovered from the value at time
`1`: equal boundary values at real masses force equal masses. -/
theorem analyticContinuationExponential_real_mass_unique
    {m n : ℝ}
    (h : analyticContinuationExponential m 1
      = analyticContinuationExponential n 1) :
    m = n := by
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_cast,
    analyticContinuationExponential_restrict_real,
    analyticContinuationExponential_restrict_real] at h
  have h' : Real.exp (-m * 1) = Real.exp (-n * 1) :=
    Complex.ofReal_inj.mp h
  have := Real.exp_injective h'
  linarith

/-- Kill: complex mass is NOT recovered from one boundary
value — `m + 2πi` is a different mass with the same value
at time `1`. One point does not fix the continuation. -/
theorem analyticContinuationExponential_complex_mass_ambiguity
    (m : ℂ) :
    analyticContinuationExponential (m + 2 * Real.pi * Complex.I) 1
        = analyticContinuationExponential m 1
      ∧ m + 2 * Real.pi * Complex.I ≠ m := by
  constructor
  · unfold analyticContinuationExponential
    rw [show -(m + 2 * Real.pi * Complex.I) * 1
        = -m * 1 + -(2 * Real.pi * Complex.I) by ring,
      Complex.exp_add]
    have hexp : Complex.exp (-(2 * Real.pi * Complex.I)) = 1 :=
      Complex.exp_eq_one_iff.mpr ⟨-1, by push_cast; ring⟩
    rw [hexp, mul_one]
  · intro h
    have hpi : (2 : ℂ) * Real.pi * Complex.I = 0 := by
      have := congrArg (· - m) h
      simpa using this
    have hne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      apply mul_ne_zero _ Complex.I_ne_zero
      apply mul_ne_zero (by norm_num)
      exact_mod_cast Real.pi_ne_zero
    exact hne hpi

/-- Kill: at unit mass the continued function is periodic in
imaginary time — distinct arguments, same value. A single
boundary value does not determine where in complex time
it was taken. -/
theorem analyticContinuationExponential_imaginary_period
    (z : ℂ) :
    analyticContinuationExponential 1 (z + 2 * Real.pi * Complex.I)
        = analyticContinuationExponential 1 z
      ∧ z + 2 * Real.pi * Complex.I ≠ z := by
  constructor
  · unfold analyticContinuationExponential
    rw [show -(1 : ℂ) * (z + 2 * Real.pi * Complex.I)
        = -1 * z + -(2 * Real.pi * Complex.I) by ring,
      Complex.exp_add]
    have hexp : Complex.exp (-(2 * Real.pi * Complex.I)) = 1 :=
      Complex.exp_eq_one_iff.mpr ⟨-1, by push_cast; ring⟩
    rw [hexp, mul_one]
  · intro h
    have hpi : (2 : ℂ) * Real.pi * Complex.I = 0 := by
      have := congrArg (· - z) h
      simpa using this
    have hne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      apply mul_ne_zero _ Complex.I_ne_zero
      apply mul_ne_zero (by norm_num)
      exact_mod_cast Real.pi_ne_zero
    exact hne hpi

/-- Kill: zero mass never decays — the continuation is the
constant `1` at every complex time. Mass is the whole
content of the decay; without it there is no relaxation
and no phase. -/
theorem analyticContinuationExponential_zero_mass
    (z : ℂ) :
    analyticContinuationExponential 0 z = 1 := by
  simp [analyticContinuationExponential]

def AnalyticContinuationSeatCeiling : Prop := True
end ThetLogos
