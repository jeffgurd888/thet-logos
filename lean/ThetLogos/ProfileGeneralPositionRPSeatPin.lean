import ThetLogos.ReflectedArgumentAssemblySeatPin

/-!
# Ledger 348 — profile general-position RP: priced, killed
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledgers 333--347 named general-position reflection
positivity of the radial Bessel/Yukawa profile
`exp(-|x-y|)/|x-y|` as frontier: axis reflection positivity
was proved (ledger 333), the finite/countable spectral seat
is reflection positive in general position outright
(ledgers 338--339) but pays with rotation covariance, and
the Källén--Lehmann profile seat is reflection positive on
the axis (ledger 340). This brick settles the profile side
of that frontier, at full volume:

* **Kill.** The radial profile is NOT reflection positive
  in general position. Explicit witness: one center point
  at time `6/25` with coefficient `1`, and six octahedral
  shell points at time `3/20`, spatial radius `17/100`,
  each with coefficient `-7/50`. The reflected quadratic
  form is priced exactly in profile values and proved
  negative by rational Taylor bounds on the exponential.
  Axis reflection positivity does not survive general
  position for the profile either -- the same verdict
  ledger 337 gave the radial exponential, now for the
  Bessel/Yukawa profile itself.
* The kill extends by scaling: every mass profile
  `exp(-m r)/r` with `m > 0`, every positive scalar
  multiple, and every single-mode finite Källén--Lehmann
  kernel whose constant term is small against its mode
  weight (`c₀ < w/20`, `w > 0`) fails general-position
  reflection positivity at the same witness.
* **What survives, priced exactly:** axis reflection
  positivity (ledger 333, restated), and two-point
  general-position reflection positivity outright -- the
  reflected two-point determinant inequality
  `K(θx,y)² ≤ K(θx,x) K(θy,y)` for arbitrary upper
  half-space points, by log-convexity of the profile.
  The failure needs at least three points; the witness
  uses seven.
* **Identification obstruction:** no countable summable
  spectral kernel (ledger 339) equals the radial profile
  kernel -- equality would transport general-position
  reflection positivity to the profile. The profile
  Fourier identification frontier is not merely unproved
  at that seat; it is obstructed.

FENCE ON ITS FACE: the kill is for the radial profile
family named above (single mass mode, positive multiples,
small-constant single-mode finite mixtures). General
finite/countable mixtures with large constant term or
several masses are not decided here; no interacting
field, no OS bundle inhabited, no represented-theory mass
gap, NOT continuum QFT/Yang--Mills/Clay. FRONTIER:
interacting continuum construction, Hamiltonian gap seat,
arbitrary-measure Källén--Lehmann converse.
-/
open MeasureTheory Filter Topology
namespace ThetLogos

/-! ## The radial profile and the mass-profile kernel -/

/-- Radial Bessel/Yukawa profile `exp(-r)/r`. -/
noncomputable def profileF (r : ℝ) : ℝ :=
  Real.exp (-r) / r

theorem profileF_pos {r : ℝ} (hr : 0 < r) :
    0 < profileF r :=
  div_pos (Real.exp_pos _) hr

theorem profileF_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ profileF r := by
  rcases eq_or_lt_of_le hr with h | h
  · simp [profileF, ← h]
  · exact le_of_lt (profileF_pos h)

/-- The profile is antitone on positive separations. -/
theorem profileF_antitone {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) : profileF b ≤ profileF a := by
  unfold profileF
  apply div_le_div₀ (Real.exp_nonneg _)
    (Real.exp_le_exp.mpr (by linarith)) ha hab

/-- Mass profile kernel `exp(-m|x-y|)/|x-y|` off the
diagonal, diagonal convention `0` (the singularity is
priced, not hidden). -/
noncomputable def massProfileKernel (m : ℝ)
    (x y : Fin 4 → ℝ) : ℝ :=
  if x = y then 0
  else Real.exp (-m * Real.sqrt (euclidSqDist x y))
    / Real.sqrt (euclidSqDist x y)

theorem massProfileKernel_self (m : ℝ) (x : Fin 4 → ℝ) :
    massProfileKernel m x x = 0 := by
  simp [massProfileKernel]

theorem massProfileKernel_of_ne {m : ℝ} {x y : Fin 4 → ℝ}
    (h : x ≠ y) :
    massProfileKernel m x y
      = Real.exp (-m * Real.sqrt (euclidSqDist x y))
        / Real.sqrt (euclidSqDist x y) := by
  simp [massProfileKernel, h]

theorem massProfileKernel_symm (m : ℝ) (x y : Fin 4 → ℝ) :
    massProfileKernel m x y = massProfileKernel m y x := by
  by_cases h : x = y
  · simp [h]
  · rw [massProfileKernel_of_ne h,
      massProfileKernel_of_ne (Ne.symm h), euclidSqDist_symm]

theorem massProfileKernel_one (x y : Fin 4 → ℝ) :
    massProfileKernel 1 x y = besselYukawaKernel x y := by
  by_cases h : x = y
  · simp [h, massProfileKernel_self, besselYukawaKernel]
  · rw [massProfileKernel_of_ne h, besselYukawaKernel_of_ne h]
    ring_nf

theorem massProfileKernel_pos_of_ne {m : ℝ}
    {x y : Fin 4 → ℝ} (h : x ≠ y) :
    0 < massProfileKernel m x y := by
  rw [massProfileKernel_of_ne h]
  apply div_pos (Real.exp_pos _)
  apply Real.sqrt_pos.mpr
  have hne : euclidSqDist x y ≠ 0 := by
    intro hz
    apply h
    exact (euclidSqDist_eq_zero_iff x y).mp hz
  exact lt_of_le_of_ne (euclidSqDist_nonneg x y)
    (Ne.symm hne)

/-- Reflected points are never coincident when both times
are positive: the reflected time is negative, the other
positive. -/
theorem reflPoint_ne_of_pos {x y : Fin 4 → ℝ}
    (hx : 0 < x 0) (hy : 0 < y 0) :
    reflPoint x ≠ y := by
  intro h
  have h0 := congrFun h 0
  simp [reflPoint] at h0
  linarith

/-- Reflected mass-profile value, priced by time sum and
spatial separation. -/
theorem massProfileKernel_reflPoint {m : ℝ}
    {x y : Fin 4 → ℝ} (hx : 0 < x 0) (hy : 0 < y 0) :
    massProfileKernel m (reflPoint x) y
      = Real.exp (-m * Real.sqrt
          ((x 0 + y 0) ^ 2 + spatialSqDist x y))
        / Real.sqrt ((x 0 + y 0) ^ 2 + spatialSqDist x y) := by
  rw [massProfileKernel_of_ne (reflPoint_ne_of_pos hx hy),
    euclidSqDist_reflPoint]

theorem besselYukawaKernel_reflPoint_profileF
    {x y : Fin 4 → ℝ} (hx : 0 < x 0) (hy : 0 < y 0) :
    besselYukawaKernel (reflPoint x) y
      = profileF (Real.sqrt
          ((x 0 + y 0) ^ 2 + spatialSqDist x y)) := by
  rw [← massProfileKernel_one, massProfileKernel_reflPoint hx hy]
  unfold profileF
  ring_nf

theorem spatialSqDist_nonneg (x y : Fin 4 → ℝ) :
    0 ≤ spatialSqDist x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-! ## What survives: two-point general position -/

/-- Log-convexity of the profile at the midpoint, priced
exactly: `profileF (t+s)² ≤ profileF (2t) profileF (2s)`,
with ratio `(t+s)²/(4ts) ≥ 1`. -/
theorem profileF_midpoint_sq_le {t s : ℝ}
    (ht : 0 < t) (hs : 0 < s) :
    profileF (t + s) ^ 2
      ≤ profileF (2 * t) * profileF (2 * s) := by
  unfold profileF
  have hexp : Real.exp (-(2 * t)) * Real.exp (-(2 * s))
      = Real.exp (-(t + s)) ^ 2 := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [div_pow, div_mul_div_comm, hexp]
  apply div_le_div_of_nonneg_left
    (sq_nonneg _) (by positivity)
  have h : (2 * t) * (2 * s) ≤ (t + s) ^ 2 := by
    nlinarith [sq_nonneg (t - s)]
  exact h

/-- **Two-point general-position reflection positivity**,
determinant form, outright for arbitrary upper half-space
points: the spatial separation only helps. -/
theorem besselYukawaKernel_two_point_det
    {x y : Fin 4 → ℝ} (hx : 0 < x 0) (hy : 0 < y 0) :
    besselYukawaKernel (reflPoint x) y ^ 2
      ≤ besselYukawaKernel (reflPoint x) x
        * besselYukawaKernel (reflPoint y) y := by
  have hsp : spatialSqDist x x = 0 := by
    unfold spatialSqDist
    simp
  have hsp' : spatialSqDist y y = 0 := by
    unfold spatialSqDist
    simp
  rw [besselYukawaKernel_reflPoint_profileF hx hy,
    besselYukawaKernel_reflPoint_profileF hx hx,
    besselYukawaKernel_reflPoint_profileF hy hy, hsp, hsp']
  have hxx : Real.sqrt ((x 0 + x 0) ^ 2 + 0) = 2 * x 0 := by
    rw [show (x 0 + x 0) ^ 2 + 0 = (2 * x 0) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  have hyy : Real.sqrt ((y 0 + y 0) ^ 2 + 0) = 2 * y 0 := by
    rw [show (y 0 + y 0) ^ 2 + 0 = (2 * y 0) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  rw [hxx, hyy]
  refine le_trans ?_ (profileF_midpoint_sq_le hx hy)
  apply pow_le_pow_left₀
    (profileF_nonneg (Real.sqrt_nonneg _))
  apply profileF_antitone (by linarith : (0:ℝ) < x 0 + y 0)
  have hnn : 0 ≤ (x 0 + y 0) ^ 2 + spatialSqDist x y := by
    nlinarith [spatialSqDist_nonneg x y, sq_nonneg (x 0 + y 0)]
  rw [Real.le_sqrt (by linarith : (0:ℝ) ≤ x 0 + y 0) hnn]
  nlinarith [spatialSqDist_nonneg x y]

/-- Two-point reflected form with real coefficients is
nonnegative, outright. -/
theorem besselYukawaKernel_two_point_form_nonneg
    {x y : Fin 4 → ℝ} (hx : 0 < x 0) (hy : 0 < y 0)
    (a b : ℝ) :
    0 ≤ a ^ 2 * besselYukawaKernel (reflPoint x) x
      + 2 * a * b * besselYukawaKernel (reflPoint x) y
      + b ^ 2 * besselYukawaKernel (reflPoint y) y := by
  set A := besselYukawaKernel (reflPoint x) x with hA
  set B := besselYukawaKernel (reflPoint y) y with hB
  set C := besselYukawaKernel (reflPoint x) y with hC
  have hdet : C ^ 2 ≤ A * B :=
    besselYukawaKernel_two_point_det hx hy
  have hApos : 0 < A := by
    rw [hA, besselYukawaKernel_reflPoint_profileF hx hx]
    apply profileF_pos
    apply Real.sqrt_pos.mpr
    nlinarith [spatialSqDist_nonneg x x]
  have hCpos : 0 < C := by
    rw [hC, besselYukawaKernel_reflPoint_profileF hx hy]
    apply profileF_pos
    apply Real.sqrt_pos.mpr
    nlinarith [spatialSqDist_nonneg x y]
  have hBpos : 0 < B := by
    rw [hB, besselYukawaKernel_reflPoint_profileF hy hy]
    apply profileF_pos
    apply Real.sqrt_pos.mpr
    nlinarith [spatialSqDist_nonneg y y]
  have h1 : 0 ≤ A * (a + b * C / A) ^ 2 :=
    mul_nonneg (le_of_lt hApos) (sq_nonneg _)
  have h2 : 0 ≤ b ^ 2 * (B - C ^ 2 / A) := by
    apply mul_nonneg (sq_nonneg b)
    rw [sub_nonneg, div_le_iff₀ hApos]
    nlinarith [hdet]
  have hexpand : A * (a + b * C / A) ^ 2
        + b ^ 2 * (B - C ^ 2 / A)
      = a ^ 2 * A + 2 * a * b * C + b ^ 2 * B := by
    field_simp
    ring
  linarith [h1, h2]

/-- Axis reflection positivity of the profile (ledger 333),
restated at this seat for the contrast. -/
theorem profile_axis_reflected_psd {k : ℕ}
    (t : Fin k → ℝ) (ht : ∀ i, 0 < t i) (c : Fin k → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
        * ((besselYukawaKernel (reflPoint (axisPoint (t i)))
            (axisPoint (t j)) : ℝ) : ℂ)) = r :=
  besselYukawaKernel_axis_reflected_psd t ht c

/-! ## Numeric profile bounds by rational Taylor estimates -/

/-- Upper profile bound from a Taylor lower bound on
`exp a` at a rational `a ≤ r`. -/
theorem profileF_le_of_taylor {r a q : ℝ}
    (hr : 0 < r) (ha : 0 < a) (har : a ≤ r) (hq : 0 < q)
    (h : 1 / (q * a)
      ≤ ∑ i ∈ Finset.range 7, a ^ i / i.factorial) :
    profileF r ≤ q := by
  have hexp : (∑ i ∈ Finset.range 7, a ^ i / i.factorial)
      ≤ Real.exp r :=
    le_trans (Real.sum_le_exp_of_nonneg (le_of_lt ha) 7)
      (Real.exp_le_exp.mpr har)
  have h1 : (1 : ℝ) ≤ q * r * Real.exp r := by
    have hqa : (0 : ℝ) < q * a := mul_pos hq ha
    have h2 : (1 : ℝ) ≤ q * a * Real.exp r := by
      calc (1 : ℝ) = q * a * (1 / (q * a)) := by field_simp
        _ ≤ q * a * Real.exp r :=
            mul_le_mul_of_nonneg_left (le_trans h hexp)
              (le_of_lt hqa)
    refine le_trans h2 ?_
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg r)
    exact mul_le_mul_of_nonneg_left har (le_of_lt hq)
  unfold profileF
  rw [div_le_iff₀ hr, Real.exp_neg,
    inv_le_iff_one_le_mul₀ (Real.exp_pos r)]
  exact h1

/-- Lower profile bound from a Taylor upper bound on
`exp b` at a rational `r ≤ b ≤ 1`. -/
theorem profileF_ge_of_taylor {r b q : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hb1 : b ≤ 1) (hrb : r ≤ b)
    (hq : 0 < q)
    (h : (∑ i ∈ Finset.range 7, b ^ i / i.factorial)
        + b ^ 7 * 8 / (Nat.factorial 7 * 7)
      ≤ 1 / (q * b)) :
    q ≤ profileF r := by
  have hexp : Real.exp r
      ≤ (∑ i ∈ Finset.range 7, b ^ i / i.factorial)
        + b ^ 7 * 8 / (Nat.factorial 7 * 7) := by
    refine le_trans (Real.exp_le_exp.mpr hrb) ?_
    have h' := Real.exp_bound' (le_of_lt hb) hb1
      (n := 7) (by norm_num)
    refine le_trans h' (le_of_eq ?_)
    norm_num [Finset.sum_range_succ]
  have h1 : q * r * Real.exp r ≤ 1 := by
    have hqb : (0 : ℝ) < q * b := mul_pos hq hb
    have h2 : q * b * Real.exp r ≤ 1 := by
      have h3 : Real.exp r ≤ 1 / (q * b) := le_trans hexp h
      calc q * b * Real.exp r
          ≤ q * b * (1 / (q * b)) :=
            mul_le_mul_of_nonneg_left h3 (le_of_lt hqb)
        _ = 1 := by field_simp
    refine le_trans ?_ h2
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg r)
    exact mul_le_mul_of_nonneg_left hrb (le_of_lt hq)
  unfold profileF
  rw [le_div_iff₀ hr, Real.exp_neg,
    ← mul_one ((Real.exp r)⁻¹),
    le_inv_mul_iff₀ (Real.exp_pos r)]
  calc Real.exp r * (q * r) = q * r * Real.exp r := by ring
    _ ≤ 1 := h1

theorem profileF_center_le :
    profileF (Real.sqrt (144 / 625)) ≤ 3223 / 2500 := by
  apply profileF_le_of_taylor (a := 12 / 25)
    (Real.sqrt_pos.mpr (by norm_num)) (by norm_num) _ (by norm_num)
  · norm_num [Finset.sum_range_succ]
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num

theorem profileF_shell_le :
    profileF (Real.sqrt (9 / 100)) ≤ 4939 / 2000 := by
  apply profileF_le_of_taylor (a := 3 / 10)
    (Real.sqrt_pos.mpr (by norm_num)) (by norm_num) _ (by norm_num)
  · norm_num [Finset.sum_range_succ]
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num

theorem profileF_adjacent_le :
    profileF (Real.sqrt (739 / 5000)) ≤ 17713 / 10000 := by
  apply profileF_le_of_taylor (a := 961 / 2500)
    (Real.sqrt_pos.mpr (by norm_num)) (by norm_num) _ (by norm_num)
  · norm_num [Finset.sum_range_succ]
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num

theorem profileF_opposite_le :
    profileF (Real.sqrt (257 / 1250)) ≤ 876 / 625 := by
  apply profileF_le_of_taylor (a := 2267 / 5000)
    (Real.sqrt_pos.mpr (by norm_num)) (by norm_num) _ (by norm_num)
  · norm_num [Finset.sum_range_succ]
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num

theorem profileF_center_shell_ge :
    3839 / 2500 ≤ profileF (Real.sqrt (181 / 1000)) := by
  apply profileF_ge_of_taylor (b := 851 / 2000)
    (Real.sqrt_pos.mpr (by norm_num)) (by norm_num) (by norm_num)
    _ (by norm_num)
  · norm_num [Finset.sum_range_succ]
  · calc Real.sqrt (181 / 1000)
        ≤ Real.sqrt ((851 / 2000 : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by norm_num)
      _ = 851 / 2000 := Real.sqrt_sq (by norm_num)

/-! ## The octahedral witness -/

/-- Witness points: center at time `6/25`, octahedral
shell at time `3/20`, spatial radius `17/100`. -/
noncomputable def octaWitnessPoint : Fin 7 → Fin 4 → ℝ :=
  ![![6 / 25, 0, 0, 0],
    ![3 / 20, 17 / 100, 0, 0],
    ![3 / 20, -17 / 100, 0, 0],
    ![3 / 20, 0, 17 / 100, 0],
    ![3 / 20, 0, -17 / 100, 0],
    ![3 / 20, 0, 0, 17 / 100],
    ![3 / 20, 0, 0, -17 / 100]]

/-- Witness coefficients: `1` at the center, `-7/50` on
each shell point. -/
noncomputable def octaWitnessCoeff : Fin 7 → ℂ :=
  ![1, ((-7 / 50 : ℝ) : ℂ), ((-7 / 50 : ℝ) : ℂ),
    ((-7 / 50 : ℝ) : ℂ), ((-7 / 50 : ℝ) : ℂ),
    ((-7 / 50 : ℝ) : ℂ), ((-7 / 50 : ℝ) : ℂ)]

theorem octaWitnessPoint_time_pos (i : Fin 7) :
    0 < octaWitnessPoint i 0 := by
  fin_cases i <;> simp [octaWitnessPoint]

theorem octaWitnessCoeff_sum :
    ∑ i, octaWitnessCoeff i = 4 / 25 := by
  simp [octaWitnessCoeff, Finset.sum_fin_eq_sum_range,
    Finset.sum_range_succ]
  norm_num

theorem octaWitnessCoeff_conj (i : Fin 7) :
    (starRingEnd ℂ) (octaWitnessCoeff i)
      = octaWitnessCoeff i := by
  fin_cases i <;>
    simp only [octaWitnessCoeff] <;>
    exact Complex.conj_ofReal _

/-- The exact real value of the witness reflected form,
in profile values at the five pair distances. -/
noncomputable def octaWitnessValue : ℝ :=
  profileF (Real.sqrt (144 / 625))
    - 42 / 25 * profileF (Real.sqrt (181 / 1000))
    + 49 / 2500 * (6 * profileF (Real.sqrt (9 / 100))
      + 24 * profileF (Real.sqrt (739 / 5000))
      + 6 * profileF (Real.sqrt (257 / 1250)))

theorem octaWitnessValue_neg : octaWitnessValue < 0 := by
  unfold octaWitnessValue
  have h1 := profileF_center_le
  have h2 := profileF_shell_le
  have h3 := profileF_adjacent_le
  have h4 := profileF_opposite_le
  have h5 := profileF_center_shell_ge
  linarith [h1, h2, h3, h4, h5]

/-- Reflected kernel values at the witness, by pair type:
center-center, center-shell, shell diagonal, shell
adjacent, shell opposite. -/
theorem octaWitness_kernel (i j : Fin 7) :
    besselYukawaKernel (reflPoint (octaWitnessPoint i))
        (octaWitnessPoint j)
      = ![![profileF (Real.sqrt (144 / 625)),
            profileF (Real.sqrt (181 / 1000)),
            profileF (Real.sqrt (181 / 1000)),
            profileF (Real.sqrt (181 / 1000)),
            profileF (Real.sqrt (181 / 1000)),
            profileF (Real.sqrt (181 / 1000)),
            profileF (Real.sqrt (181 / 1000))],
          ![profileF (Real.sqrt (181 / 1000)),
            profileF (Real.sqrt (9 / 100)),
            profileF (Real.sqrt (257 / 1250)),
            profileF (Real.sqrt (739 / 5000)),
            profileF (Real.sqrt (739 / 5000)),
            profileF (Real.sqrt (739 / 5000)),
            profileF (Real.sqrt (739 / 5000))],
          ![profileF (Real.sqrt (181 / 1000)),
            profileF (Real.sqrt (257 / 1250)),
            profileF (Real.sqrt (9 / 100)),
            profileF (Real.sqrt (739 / 5000)),
            profileF (Real.sqrt (739 / 5000)),
            profileF (Real.sqrt (739 / 5000)),
            profileF (Real.sqrt (739 / 5000))],
          ![profileF (Real.sqrt (181 / 1000)),
            profileF (Real.sqrt (739 / 5000)),
            profileF (Real.sqrt (739 / 5000)),
            profileF (Real.sqrt (9 / 100)),
            profileF (Real.sqrt (257 / 1250)),
            profileF (Real.sqrt (739 / 5000)),
            profileF (Real.sqrt (739 / 5000))],
          ![profileF (Real.sqrt (181 / 1000)),
            profileF (Real.sqrt (739 / 5000)),
            profileF (Real.sqrt (739 / 5000)),
            profileF (Real.sqrt (257 / 1250)),
            profileF (Real.sqrt (9 / 100)),
            profileF (Real.sqrt (739 / 5000)),
            profileF (Real.sqrt (739 / 5000))],
          ![profileF (Real.sqrt (181 / 1000)),
            profileF (Real.sqrt (739 / 5000)),
            profileF (Real.sqrt (739 / 5000)),
            profileF (Real.sqrt (739 / 5000)),
            profileF (Real.sqrt (739 / 5000)),
            profileF (Real.sqrt (9 / 100)),
            profileF (Real.sqrt (257 / 1250))],
          ![profileF (Real.sqrt (181 / 1000)),
            profileF (Real.sqrt (739 / 5000)),
            profileF (Real.sqrt (739 / 5000)),
            profileF (Real.sqrt (739 / 5000)),
            profileF (Real.sqrt (739 / 5000)),
            profileF (Real.sqrt (257 / 1250)),
            profileF (Real.sqrt (9 / 100))]] i j := by
  have hti := octaWitnessPoint_time_pos i
  have htj := octaWitnessPoint_time_pos j
  rw [besselYukawaKernel_reflPoint_profileF hti htj]
  fin_cases i <;> fin_cases j <;>
    simp [octaWitnessPoint, spatialSqDist, Fin.sum_univ_three] <;>
    norm_num

/-- The witness reflected form, priced exactly. -/
theorem octaWitness_form :
    (∑ i, ∑ j, (starRingEnd ℂ) (octaWitnessCoeff i)
        * octaWitnessCoeff j
        * ((besselYukawaKernel
            (reflPoint (octaWitnessPoint i))
            (octaWitnessPoint j) : ℝ) : ℂ))
      = (octaWitnessValue : ℂ) := by
  simp only [octaWitness_kernel, octaWitnessCoeff_conj]
  simp [octaWitnessCoeff, octaWitnessValue,
    Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
  ring

/-- **Kill.** The radial Bessel/Yukawa profile is not
reflection positive in general position. Axis reflection
positivity (ledger 333) and two-point general-position
reflection positivity survive; seven points kill the
general statement. -/
theorem besselYukawaKernel_not_reflectionPositive_general :
    ¬ ∀ {k : ℕ} (p : Fin k → Fin 4 → ℝ),
      (∀ i, 0 < p i 0) → ∀ a : Fin k → ℂ,
      ∃ r : ℝ, 0 ≤ r ∧
        (∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
          * ((besselYukawaKernel (reflPoint (p i))
              (p j) : ℝ) : ℂ)) = r := by
  intro h
  obtain ⟨r, hr, heq⟩ := h octaWitnessPoint
    octaWitnessPoint_time_pos octaWitnessCoeff
  rw [octaWitness_form] at heq
  have hreal : octaWitnessValue = r := by
    exact_mod_cast heq
  linarith [octaWitnessValue_neg, hr]

/-! ## Extensions of the kill -/

/-- General-position reflection positivity of a kernel,
in the form used throughout the seat pins. -/
def ReflectionPositiveGeneral
    (K : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) : Prop :=
  ∀ {k : ℕ} (p : Fin k → Fin 4 → ℝ),
    (∀ i, 0 < p i 0) → ∀ a : Fin k → ℂ,
    ∃ r : ℝ, 0 ≤ r ∧
      (∑ i, ∑ j, (starRingEnd ℂ) (a i) * a j
        * ((K (reflPoint (p i)) (p j) : ℝ) : ℂ)) = r

theorem reflectionPositiveGeneral_bessel_false :
    ¬ ReflectionPositiveGeneral besselYukawaKernel :=
  besselYukawaKernel_not_reflectionPositive_general

/-- Quantitative margin of the witness: the form is at
most `-1/500`, not merely negative. -/
theorem octaWitnessValue_le_neg :
    octaWitnessValue ≤ -1 / 500 := by
  unfold octaWitnessValue
  have h1 := profileF_center_le
  have h2 := profileF_shell_le
  have h3 := profileF_adjacent_le
  have h4 := profileF_opposite_le
  have h5 := profileF_center_shell_ge
  linarith [h1, h2, h3, h4, h5]

theorem octaWitness_form_smul (a : ℝ) :
    (∑ i, ∑ j, (starRingEnd ℂ) (octaWitnessCoeff i)
        * octaWitnessCoeff j
        * (((a * besselYukawaKernel
            (reflPoint (octaWitnessPoint i))
            (octaWitnessPoint j)) : ℝ) : ℂ))
      = (a * octaWitnessValue : ℝ) := by
  have h : (∑ i, ∑ j, (starRingEnd ℂ) (octaWitnessCoeff i)
        * octaWitnessCoeff j
        * (((a * besselYukawaKernel
            (reflPoint (octaWitnessPoint i))
            (octaWitnessPoint j)) : ℝ) : ℂ))
      = (a : ℂ) * ∑ i, ∑ j,
          (starRingEnd ℂ) (octaWitnessCoeff i)
            * octaWitnessCoeff j
            * ((besselYukawaKernel
                (reflPoint (octaWitnessPoint i))
                (octaWitnessPoint j) : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  rw [h, octaWitness_form]
  push_cast
  ring

/-- Every positive scalar multiple of the profile fails
general-position reflection positivity at the witness. -/
theorem smul_bessel_not_reflectionPositive_general
    {a : ℝ} (ha : 0 < a) :
    ¬ ReflectionPositiveGeneral
      (fun x y => a * besselYukawaKernel x y) := by
  intro h
  obtain ⟨r, hr, heq⟩ := h octaWitnessPoint
    octaWitnessPoint_time_pos octaWitnessCoeff
  rw [octaWitness_form_smul] at heq
  have hreal : a * octaWitnessValue = r := by
    exact_mod_cast heq
  nlinarith [octaWitnessValue_neg, ha, hr]

theorem spatialSqDist_div (x y : Fin 4 → ℝ) (m : ℝ) :
    spatialSqDist (fun c => x c / m) (fun c => y c / m)
      = spatialSqDist x y / m ^ 2 := by
  unfold spatialSqDist
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro c _
  show (x c.succ / m - y c.succ / m) ^ 2
    = (x c.succ - y c.succ) ^ 2 / m ^ 2
  rw [← sub_div, div_pow]

/-- Scaling the witness by `1/m` prices the mass-`m`
profile at `m` times the unit profile. -/
theorem massProfileKernel_scaled_witness {m : ℝ}
    (hm : 0 < m) (i j : Fin 7) :
    massProfileKernel m
        (reflPoint (fun c => octaWitnessPoint i c / m))
        (fun c => octaWitnessPoint j c / m)
      = m * besselYukawaKernel
          (reflPoint (octaWitnessPoint i))
          (octaWitnessPoint j) := by
  have hti := octaWitnessPoint_time_pos i
  have htj := octaWitnessPoint_time_pos j
  rw [massProfileKernel_reflPoint
      (x := fun c => octaWitnessPoint i c / m)
      (y := fun c => octaWitnessPoint j c / m)
      (by exact div_pos hti hm) (by exact div_pos htj hm),
    besselYukawaKernel_reflPoint_profileF hti htj,
    spatialSqDist_div]
  have harg : (octaWitnessPoint i 0 / m
        + octaWitnessPoint j 0 / m) ^ 2
      + spatialSqDist (octaWitnessPoint i)
          (octaWitnessPoint j) / m ^ 2
      = ((octaWitnessPoint i 0 + octaWitnessPoint j 0) ^ 2
        + spatialSqDist (octaWitnessPoint i)
            (octaWitnessPoint j)) / m ^ 2 := by
    field_simp
  have hnn : (0:ℝ) ≤ (octaWitnessPoint i 0
        + octaWitnessPoint j 0) ^ 2
      + spatialSqDist (octaWitnessPoint i)
          (octaWitnessPoint j) := by
    nlinarith [spatialSqDist_nonneg (octaWitnessPoint i)
      (octaWitnessPoint j),
      sq_nonneg (octaWitnessPoint i 0 + octaWitnessPoint j 0)]
  rw [harg, Real.sqrt_div hnn, Real.sqrt_sq (le_of_lt hm)]
  unfold profileF
  have hd : Real.sqrt ((octaWitnessPoint i 0
        + octaWitnessPoint j 0) ^ 2
      + spatialSqDist (octaWitnessPoint i)
          (octaWitnessPoint j)) ≠ 0 := by
    apply ne_of_gt
    apply Real.sqrt_pos.mpr
    nlinarith [spatialSqDist_nonneg (octaWitnessPoint i)
      (octaWitnessPoint j)]
  field_simp

/-- **Kill, every mass.** Every mass profile
`exp(-m r)/r` with `m > 0` fails general-position
reflection positivity. -/
theorem massProfileKernel_not_reflectionPositive_general
    {m : ℝ} (hm : 0 < m) :
    ¬ ReflectionPositiveGeneral (massProfileKernel m) := by
  intro h
  obtain ⟨r, hr, heq⟩ := h
    (fun i c => octaWitnessPoint i c / m)
    (fun i => div_pos (octaWitnessPoint_time_pos i) hm)
    octaWitnessCoeff
  have hform : (∑ i, ∑ j,
        (starRingEnd ℂ) (octaWitnessCoeff i)
          * octaWitnessCoeff j
          * ((massProfileKernel m
              (reflPoint (fun c => octaWitnessPoint i c / m))
              (fun c => octaWitnessPoint j c / m) : ℝ) : ℂ))
      = (m * octaWitnessValue : ℝ) := by
    simp only [massProfileKernel_scaled_witness hm]
    exact octaWitness_form_smul m
  rw [hform] at heq
  have hreal : m * octaWitnessValue = r := by
    exact_mod_cast heq
  nlinarith [octaWitnessValue_neg, hm, hr]

/-- Single-mode finite Källén--Lehmann kernel at the
witness: constant term plus mode weight times profile. -/
theorem klKernel_single_witness (c0 w : ℝ) (i j : Fin 7) :
    klKernel c0 ![w] ![1]
        (reflPoint (octaWitnessPoint i))
        (octaWitnessPoint j)
      = c0 + w * besselYukawaKernel
          (reflPoint (octaWitnessPoint i))
          (octaWitnessPoint j) := by
  have hne := reflPoint_ne_of_pos
    (octaWitnessPoint_time_pos i)
    (octaWitnessPoint_time_pos j)
  unfold klKernel klProfile
  simp only [hne, ↓reduceIte]
  rw [besselYukawaKernel_of_ne hne]
  simp
  ring

theorem klKernel_single_witness_form (c0 w : ℝ) :
    (∑ i, ∑ j, (starRingEnd ℂ) (octaWitnessCoeff i)
        * octaWitnessCoeff j
        * ((klKernel c0 ![w] ![1]
            (reflPoint (octaWitnessPoint i))
            (octaWitnessPoint j) : ℝ) : ℂ))
      = ((c0 * (4 / 25) ^ 2 + w * octaWitnessValue : ℝ)
          : ℂ) := by
  have hsplit : (∑ i, ∑ j,
        (starRingEnd ℂ) (octaWitnessCoeff i)
          * octaWitnessCoeff j
          * ((klKernel c0 ![w] ![1]
              (reflPoint (octaWitnessPoint i))
              (octaWitnessPoint j) : ℝ) : ℂ))
      = (c0 : ℂ) * (∑ i, octaWitnessCoeff i)
          * (∑ j, octaWitnessCoeff j)
        + (w : ℂ) * (octaWitnessValue : ℂ) := by
    have hterm : ∀ i j : Fin 7,
        (starRingEnd ℂ) (octaWitnessCoeff i)
            * octaWitnessCoeff j
            * ((klKernel c0 ![w] ![1]
                (reflPoint (octaWitnessPoint i))
                (octaWitnessPoint j) : ℝ) : ℂ)
          = (c0 : ℂ) * (octaWitnessCoeff i
              * octaWitnessCoeff j)
            + (w : ℂ) * ((starRingEnd ℂ)
                (octaWitnessCoeff i) * octaWitnessCoeff j
                * ((besselYukawaKernel
                    (reflPoint (octaWitnessPoint i))
                    (octaWitnessPoint j) : ℝ) : ℂ)) := by
      intro i j
      rw [klKernel_single_witness, octaWitnessCoeff_conj]
      push_cast
      ring
    have hconst : (∑ i, ∑ j, (c0 : ℂ)
            * (octaWitnessCoeff i * octaWitnessCoeff j))
          = (c0 : ℂ) * (∑ i, octaWitnessCoeff i)
              * (∑ j, octaWitnessCoeff j) := by
      calc (∑ i, ∑ j, (c0 : ℂ)
              * (octaWitnessCoeff i * octaWitnessCoeff j))
            = (c0 : ℂ) * ∑ i, ∑ j,
                octaWitnessCoeff i * octaWitnessCoeff j := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
          _ = (c0 : ℂ) * (∑ i, octaWitnessCoeff i)
                * (∑ j, octaWitnessCoeff j) := by
              rw [← Finset.sum_mul_sum]
              ring
    have hmode : (∑ i, ∑ j, (w : ℂ)
            * ((starRingEnd ℂ) (octaWitnessCoeff i)
              * octaWitnessCoeff j
              * ((besselYukawaKernel
                  (reflPoint (octaWitnessPoint i))
                  (octaWitnessPoint j) : ℝ) : ℂ)))
          = (w : ℂ) * (octaWitnessValue : ℂ) := by
      rw [← octaWitness_form, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    simp only [hterm, Finset.sum_add_distrib]
    rw [hconst, hmode]
  rw [hsplit, octaWitnessCoeff_sum]
  push_cast
  ring

/-- **Kill, small-constant single mode.** A single-mode
finite Källén--Lehmann kernel with positive mode weight
and constant term below a twentieth of the weight fails
general-position reflection positivity at the witness.
Large constant terms and several masses are not decided
here. -/
theorem klKernel_single_not_reflectionPositive_general
    {c0 w : ℝ} (hw : 0 < w) (hc0 : c0 < w / 20) :
    ¬ ReflectionPositiveGeneral (klKernel c0 ![w] ![1]) := by
  intro h
  obtain ⟨r, hr, heq⟩ := h octaWitnessPoint
    octaWitnessPoint_time_pos octaWitnessCoeff
  rw [klKernel_single_witness_form] at heq
  have hreal : c0 * (4 / 25) ^ 2 + w * octaWitnessValue
      = r := by
    exact_mod_cast heq
  nlinarith [octaWitnessValue_le_neg, hw, hc0, hr]

/-- **Identification obstruction.** No countable summable
spectral kernel equals the radial profile kernel:
equality would transport general-position reflection
positivity (ledger 339) to the profile. -/
theorem continuumModeKernel_ne_besselYukawaKernel
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k)) :
    continuumModeKernel w k ≠ besselYukawaKernel := by
  intro hEq
  obtain ⟨r, hr, heq⟩ := continuumModeKernel_reflected_psd
    hw k hsum octaWitnessPoint octaWitnessPoint_time_pos
    octaWitnessCoeff
  have hform : (∑ i, ∑ j,
        (starRingEnd ℂ) (octaWitnessCoeff i)
          * octaWitnessCoeff j
          * ((continuumModeKernel w k
              (reflPoint (octaWitnessPoint i))
              (octaWitnessPoint j) : ℝ) : ℂ))
      = (octaWitnessValue : ℂ) := by
    simp only [hEq]
    exact octaWitness_form
  rw [hform] at heq
  have hreal : octaWitnessValue = r := by
    exact_mod_cast heq
  linarith [octaWitnessValue_neg, hr]

/-- **Seat package.** Axis reflection positivity and
two-point general-position reflection positivity survive;
general-position reflection positivity of the profile,
every positive-mass profile, and small-constant
single-mode mixtures is killed; the countable spectral
seat cannot be identified with the profile. NO CLAIM,
dials 1/4, moved 0. -/
theorem profile_general_position_rp_seat :
    (∀ {k : ℕ} (t : Fin k → ℝ), (∀ i, 0 < t i) →
      ∀ c : Fin k → ℂ, ∃ r : ℝ, 0 ≤ r ∧
        (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
          * ((besselYukawaKernel
              (reflPoint (axisPoint (t i)))
              (axisPoint (t j)) : ℝ) : ℂ)) = r)
    ∧ (∀ {x y : Fin 4 → ℝ}, 0 < x 0 → 0 < y 0 →
        besselYukawaKernel (reflPoint x) y ^ 2
          ≤ besselYukawaKernel (reflPoint x) x
            * besselYukawaKernel (reflPoint y) y)
    ∧ ¬ ReflectionPositiveGeneral besselYukawaKernel
    ∧ (∀ m : ℝ, 0 < m →
        ¬ ReflectionPositiveGeneral (massProfileKernel m))
    ∧ (∀ {w : ℕ → ℝ}, (∀ m, 0 ≤ w m) →
        ∀ k : ℕ → Fin 3 → ℝ,
        Summable (continuumModeWeight w k) →
        continuumModeKernel w k ≠ besselYukawaKernel) :=
  ⟨fun t ht c => profile_axis_reflected_psd t ht c,
   fun hx hy => besselYukawaKernel_two_point_det hx hy,
   reflectionPositiveGeneral_bessel_false,
   fun _ hm => massProfileKernel_not_reflectionPositive_general hm,
   fun hw k hsum =>
     continuumModeKernel_ne_besselYukawaKernel hw k hsum⟩

end ThetLogos
