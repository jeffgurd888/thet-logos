import ThetLogos.BernsteinSufficiencySeatPin
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Ledger 353 — Bernstein weak-limit extraction seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledger 352 proved Bernstein sufficiency at the finite and
countable atomic seats and named the full Bernstein theorem
as frontier: an arbitrary completely monotone `g` is the
Laplace numerator of a finite positive spectral measure.
This brick builds that extraction outright:

* Bernstein approximants at step `h = 1/s`, level
  `N = s^3`: atomic measures `ρ_s` on the unit interval
  with weights `C(N,k) D_h^{N-k} g(kh)` (nonnegative by
  complete monotonicity, summing to `g(0)` exactly) at
  atoms `(k/N)^s`.
* Falling-factorial moments are exact:
  `Σ_k w_k (k)_j/(N)_j = g(jh)` for every `j ≤ N`, by the
  binomial identity
  `C(N,k)(k)_j = (N)_j C(N-j,k-j)` and mass conservation
  of the shifted approximant.
* The approximant Laplace sums converge to `g(r)` for
  every `r > 0`: `(k/N)^{sr}` differs from the falling
  ratio at `j = ⌈sr⌉` and at `j = ⌊sr⌋` by
  `O(r^2/s) + O(1/(sr))` uniformly in `k`, and
  `g(⌊sr⌋/s) ≥ g(r) ≥ g(⌈sr⌉/s)` by antitonicity, so
  the sums squeeze to `g(r)` with no continuity of `g`
  assumed.
* Weak-limit extraction: the `ρ_s` are finite measures
  of fixed mass `g(0)` on the compact unit interval, so
  Prokhorov compactness gives a cluster point `ρ` with
  `∫ y^r dρ = g(r)` for every `r > 0`.
* Pushforward by `m = -log y` (discarding the atom at
  `y = 0`, which is mass escaped to infinity) gives a
  finite positive spectral measure `μ` on `[0, ∞)` with
  `klMeasureLaplace μ r = g(r)` for every `r > 0` and
  total mass at most `g(0)`. Hence every completely
  monotone numerator is a ledger-351 represented profile
  `c₀ + g(r)/r` on `(0, ∞)`.

Kills at full volume: mass conservation at `r = 0` fails
in general -- `g = 1` at `0`, `0` beyond, is completely
monotone, `g(0) = 1`, yet every representing measure is
`0`; the missing mass is the atom at `y = 0`, mass at
infinite spectral parameter. Complete monotonicity does
not imply continuity at the origin.

FENCE ON ITS FACE: representation is proved for
`r > 0`; at `r = 0` only total mass `≤ g(0)` is
claimed, and the kill shows equality is false in
general. Uniqueness of the representing measure is not
claimed. No general-position profile reflection
positivity (killed at ledger 348), no interacting
field, no represented-theory mass gap. NOT continuum
QFT/Yang--Mills/Clay. FRONTIER: interacting permutation
symmetry, measure realization, Hamiltonian completion,
Laplace uniqueness.
-/
open MeasureTheory Filter Topology
namespace ThetLogos

/-! ## Bernstein approximant weights at general step -/

/-- Bernstein approximant weight at step `h`:
`w_{N,k} = C(N,k) D_h^{N-k} g(kh)`. Ledger 352 is
`h = 1`. -/
noncomputable def bernsteinStepWeight (g : ℝ → ℝ)
    (h : ℝ) (N k : ℕ) : ℝ :=
  (N.choose k : ℝ)
    * cmForwardDiff g (N - k) (k * h) h

theorem bernsteinStepWeight_nonneg {g : ℝ → ℝ}
    (hg : CompletelyMonotone g) {h : ℝ} (hh : 0 ≤ h)
    (N k : ℕ) :
    0 ≤ bernsteinStepWeight g h N k := by
  unfold bernsteinStepWeight
  apply mul_nonneg (by positivity)
  exact hg (N - k) (mul_nonneg (by positivity) hh) hh

/-- Mass conservation at every step: the level-`N`
weights sum to `g(0)` exactly, for arbitrary `g`. -/
theorem sum_bernsteinStepWeight (g : ℝ → ℝ) (h : ℝ)
    (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1),
        bernsteinStepWeight g h N k = g 0 := by
  have hterm : ∀ k : ℕ,
      bernsteinStepWeight g h N k
        = bernsteinWeight (fun x => g (h * x)) N k := by
    intro k
    unfold bernsteinStepWeight bernsteinWeight
    rw [cmForwardDiff_scale]
    ring_nf
  rw [Finset.sum_congr rfl
    (fun k _ => hterm k), sum_bernsteinWeight]
  simp

/-! ## Falling-factorial moments, exact -/

/-- Falling-factorial ratio `(k)_j/(N)_j`. -/
noncomputable def fallingRatio (N k j : ℕ) : ℝ :=
  (k.descFactorial j : ℝ) / (N.descFactorial j : ℝ)

theorem fallingRatio_nonneg (N k j : ℕ) :
    0 ≤ fallingRatio N k j := by
  unfold fallingRatio
  positivity

theorem fallingRatio_le_one {N k j : ℕ} (hk : k ≤ N) :
    fallingRatio N k j ≤ 1 := by
  unfold fallingRatio
  rcases Nat.eq_zero_or_pos (N.descFactorial j) with h0 | hpos
  · rw [h0]
    simp
  · rw [div_le_one (by exact_mod_cast hpos)]
    have hmono : ∀ (a b t : ℕ), a ≤ b →
        a.descFactorial t ≤ b.descFactorial t := by
      intro a b t hab
      induction t with
      | zero => simp
      | succ t ih =>
          rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
          exact Nat.mul_le_mul (by omega) ih
    exact_mod_cast hmono k N j hk

theorem fallingRatio_eq_zero_of_lt {N k j : ℕ}
    (h : k < j) : fallingRatio N k j = 0 := by
  unfold fallingRatio
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]
  simp

/-- The binomial identity behind the falling moments:
`C(N,k)(k)_j = (N)_j C(N-j,k-j)`. -/
theorem choose_mul_descFactorial {N k j : ℕ} (hjk : j ≤ k) :
    N.choose k * k.descFactorial j
      = N.descFactorial j * (N - j).choose (k - j) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose]
  have h := Nat.choose_mul (n := N) (k := k)
    (s := j) hjk
  calc N.choose k * (Nat.factorial j * k.choose j)
        = Nat.factorial j * (N.choose k * k.choose j) := by ring
      _ = Nat.factorial j * (N.choose j * (N - j).choose (k - j)) := by
          rw [h]
      _ = Nat.factorial j * N.choose j * (N - j).choose (k - j) := by
          ring

/-- **Exact falling moments.** The Bernstein approximant
at step `h`, level `N`, has falling-factorial moment
`g(jh)` at every `j ≤ N`, for arbitrary `g`. -/
theorem sum_bernsteinStepWeight_mul_fallingRatio
    (g : ℝ → ℝ) (h : ℝ) {N j : ℕ} (hj : j ≤ N) :
    ∑ k ∈ Finset.range (N + 1),
        bernsteinStepWeight g h N k
          * fallingRatio N k j
      = g (j * h) := by
  have hNpos : (0 : ℝ) < N.descFactorial j := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  have hterm : ∀ k : ℕ, j ≤ k → k ≤ N →
      bernsteinStepWeight g h N k
          * fallingRatio N k j
        = bernsteinStepWeight
            (fun x => g (x + j * h)) h (N - j) (k - j) := by
    intro k hjk hkN
    unfold bernsteinStepWeight fallingRatio
    have hid : (N.choose k : ℝ)
          * (k.descFactorial j : ℝ)
        = (N.descFactorial j : ℝ)
          * ((N - j).choose (k - j) : ℝ) := by
      exact_mod_cast choose_mul_descFactorial hjk
    have hdiff : cmForwardDiff g (N - k) (k * h) h
        = cmForwardDiff (fun x => g (x + j * h))
            (N - j - (k - j)) (((k - j : ℕ) : ℝ) * h) h := by
      rw [cmForwardDiff_shift]
      have e1 : N - j - (k - j) = N - k := by omega
      have e2 : ((k - j : ℕ) : ℝ) * h + j * h = k * h := by
        rw [Nat.cast_sub hjk]
        ring
      rw [e1, e2]
    rw [hdiff]
    have hrw : (N.choose k : ℝ)
          * cmForwardDiff (fun x => g (x + j * h))
            (N - j - (k - j)) (((k - j : ℕ) : ℝ) * h) h
          * ((k.descFactorial j : ℝ)
            / (N.descFactorial j : ℝ))
        = (((N.choose k : ℝ)
            * (k.descFactorial j : ℝ))
            / (N.descFactorial j : ℝ))
          * cmForwardDiff (fun x => g (x + j * h))
            (N - j - (k - j)) (((k - j : ℕ) : ℝ) * h) h := by
      ring
    rw [hrw, hid, mul_comm (N.descFactorial j : ℝ)
      ((N - j).choose (k - j) : ℝ),
      mul_div_cancel_right₀ _ hNpos.ne']
  have hsum : ∑ k ∈ Finset.range (N + 1),
        bernsteinStepWeight g h N k
          * fallingRatio N k j
      = ∑ i ∈ Finset.range (N - j + 1),
          bernsteinStepWeight
            (fun x => g (x + j * h)) h (N - j) i := by
    have hsplit := Finset.sum_Ico_consecutive
      (fun k => bernsteinStepWeight g h N k
        * fallingRatio N k j)
      (Nat.zero_le j) (by omega : j ≤ N + 1)
    have hzero : ∑ k ∈ Finset.Ico 0 j,
        bernsteinStepWeight g h N k
          * fallingRatio N k j = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_Ico] at hk
      rw [fallingRatio_eq_zero_of_lt hk.2, mul_zero]
    have hmain : ∑ k ∈ Finset.range (N + 1),
          bernsteinStepWeight g h N k
            * fallingRatio N k j
        = ∑ k ∈ Finset.Ico j (N + 1),
            bernsteinStepWeight g h N k
              * fallingRatio N k j := by
      rw [Finset.range_eq_Ico, ← hsplit, hzero, zero_add]
    rw [hmain, Finset.sum_Ico_eq_sum_range]
    have e : N + 1 - j = N - j + 1 := by omega
    rw [e]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have := hterm (j + i) (by omega) (by omega)
    rwa [Nat.add_sub_cancel_left] at this
  rw [hsum, sum_bernsteinStepWeight]
  simp

/-! ## Error bounds: powers versus falling ratios -/

theorem abs_prod_sub_prod_le_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, a i ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ i ∈ s, b i ∈ Set.Icc (0 : ℝ) 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i|
      ≤ ∑ i ∈ s, |a i - b i| := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi,
        Finset.sum_insert hi]
      have hai := ha i (Finset.mem_insert_self i s)
      have hbi := hb i (Finset.mem_insert_self i s)
      have hpa : ∏ j ∈ s, a j ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨Finset.prod_nonneg
          (fun j hj => (ha j (Finset.mem_insert_of_mem hj)).1),
         Finset.prod_le_one₀
          (fun j hj => (ha j (Finset.mem_insert_of_mem hj)).1)
          (fun j hj => (ha j (Finset.mem_insert_of_mem hj)).2)⟩
      have ih' := ih
        (fun j hj => ha j (Finset.mem_insert_of_mem hj))
        (fun j hj => hb j (Finset.mem_insert_of_mem hj))
      have hsplit : a i * ∏ j ∈ s, a j
            - b i * ∏ j ∈ s, b j
          = (a i - b i) * ∏ j ∈ s, a j
            + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) := by
        ring
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      have e1 : |(a i - b i) * ∏ j ∈ s, a j|
          ≤ |a i - b i| := by
        rw [abs_mul, abs_of_nonneg hpa.1]
        exact mul_le_of_le_one_right (abs_nonneg _) hpa.2
      have e2 : |b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)|
          ≤ ∑ j ∈ s, |a j - b j| := by
        rw [abs_mul, abs_of_nonneg hbi.1]
        calc b i * |∏ j ∈ s, a j - ∏ j ∈ s, b j|
            ≤ 1 * ∑ j ∈ s, |a j - b j| :=
              mul_le_mul hbi.2 ih' (abs_nonneg _) zero_le_one
          _ = ∑ j ∈ s, |a j - b j| := one_mul _
      exact add_le_add e1 e2

theorem fallingRatio_eq_prod {N k j : ℕ}
    (hjk : j ≤ k) (hjN : j ≤ N) :
    fallingRatio N k j
      = ∏ i ∈ Finset.range j,
          ((k : ℝ) - i) / ((N : ℝ) - i) := by
  have key : ∀ j : ℕ, j ≤ k → j ≤ N →
      fallingRatio N k j
        = ∏ i ∈ Finset.range j,
            ((k : ℝ) - i) / ((N : ℝ) - i) := by
    intro j
    induction j with
    | zero =>
        intro _ _
        simp [fallingRatio]
    | succ j ih =>
        intro hjk hjN
        have hjk' : j ≤ k := by omega
        have hjN' : j ≤ N := by omega
        rw [Finset.prod_range_succ, ← ih hjk' hjN']
        unfold fallingRatio
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ,
          Nat.cast_mul, Nat.cast_mul,
          Nat.cast_sub hjk', Nat.cast_sub hjN']
        rw [mul_div_mul_comm, mul_comm]
  exact key j hjk hjN

/-- Powers approximate falling ratios uniformly:
`|(k/N)^j - (k)_j/(N)_j| ≤ j^2/N`. -/
theorem abs_pow_sub_fallingRatio_le {N k j : ℕ}
    (hN : 0 < N) (hk : k ≤ N) (hj : j ≤ N) :
    |(k / N : ℝ) ^ j - fallingRatio N k j|
      ≤ (j : ℝ) ^ 2 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  by_cases hjk : j ≤ k
  · rw [fallingRatio_eq_prod hjk hj]
    have hprod : (k / N : ℝ) ^ j
        = ∏ i ∈ Finset.range j, (k / N : ℝ) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hprod]
    refine (abs_prod_sub_prod_le_sum (Finset.range j)
      ?_ ?_).trans ?_
    · intro i _
      constructor
      · positivity
      · rw [div_le_one hN']
        exact_mod_cast hk
    · intro i hi
      rw [Finset.mem_range] at hi
      have hiN : (i : ℝ) < N := by
        exact_mod_cast (by omega : i < N)
      constructor
      · apply div_nonneg _ (by linarith)
        have : (i : ℝ) ≤ k := by exact_mod_cast (by omega)
        linarith
      · rw [div_le_one (by linarith : (0 : ℝ) < N - i)]
        have : (k : ℝ) ≤ N := by exact_mod_cast hk
        linarith
    · refine (Finset.sum_le_sum (g := fun _ => (j : ℝ) / N) fun i hi => ?_).trans ?_
      · rw [Finset.mem_range] at hi
        have hiN : (i : ℝ) < N := by
          exact_mod_cast (by omega : i < N)
        have hik : (i : ℝ) ≤ k := by
          exact_mod_cast (by omega)
        have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk
        have hdiff : (k / N : ℝ)
              - ((k : ℝ) - i) / ((N : ℝ) - i)
            = ((i : ℝ) / N) * (((N : ℝ) - k) / ((N : ℝ) - i)) := by
          have hNi : ((N : ℝ) - i) ≠ 0 := by linarith
          field_simp
          ring
        have hnn : 0 ≤ (k / N : ℝ)
            - ((k : ℝ) - i) / ((N : ℝ) - i) := by
          rw [hdiff]
          apply mul_nonneg (by positivity)
          apply div_nonneg (by linarith) (by linarith)
        rw [abs_of_nonneg hnn, hdiff]
        have hle : ((N : ℝ) - k) / ((N : ℝ) - i) ≤ 1 := by
          rw [div_le_one (by linarith : (0 : ℝ) < N - i)]
          linarith
        calc ((i : ℝ) / N) * (((N : ℝ) - k) / ((N : ℝ) - i))
            ≤ ((i : ℝ) / N) * 1 :=
              mul_le_mul_of_nonneg_left hle (by positivity)
          _ = (i : ℝ) / N := mul_one _
          _ ≤ (j : ℝ) / N := by
              apply div_le_div_of_nonneg_right _ hN'.le
              exact_mod_cast hi.le
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hN'.le
        have hj' : (0 : ℝ) ≤ j := by positivity
        nlinarith
  · have hkj : k < j := Nat.lt_of_not_le hjk
    rw [fallingRatio_eq_zero_of_lt hkj, sub_zero,
      abs_of_nonneg (by positivity)]
    have hj1 : 1 ≤ j := by omega
    have hkj' : (k : ℝ) / N ≤ j / N := by
      apply div_le_div_of_nonneg_right _ hN'.le
      exact_mod_cast hkj.le
    have hjN' : (j : ℝ) / N ≤ 1 := by
      rw [div_le_one hN']
      exact_mod_cast hj
    calc (k / N : ℝ) ^ j ≤ (j / N : ℝ) ^ j :=
          pow_le_pow_left₀ (by positivity) hkj' j
      _ ≤ j / N :=
          pow_le_of_le_one (by positivity) hjN'
            (by omega : j ≠ 0)
      _ ≤ (j : ℝ) ^ 2 / N := by
          apply div_le_div_of_nonneg_right _ hN'.le
          have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
          nlinarith

theorem rpow_mul_neg_log_le {x a : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ha : 0 < a) :
    x ^ a * (-Real.log x) ≤ 1 / a := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · simp only [Real.zero_rpow ha.ne', Real.log_zero,
      neg_zero, mul_zero]
    exact one_div_nonneg.mpr ha.le
  · have hlog : Real.log x ≤ 0 :=
      Real.log_nonpos hx0 hx1
    set t := -a * Real.log x with ht
    have ht0 : 0 ≤ t := by
      rw [ht]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hlog
    have hexp : x ^ a = Real.exp (-t) := by
      rw [Real.rpow_def_of_pos hxpos a, ht]
      congr 1
      ring
    have hlog' : -Real.log x = t / a := by
      rw [ht]
      field_simp
    rw [hexp, hlog']
    have h1 : t * Real.exp (-t) ≤ 1 := by
      have h2 : t + 1 ≤ Real.exp t :=
        Real.add_one_le_exp t
      have h3 : Real.exp (-t) = (Real.exp t)⁻¹ := by
        rw [Real.exp_neg]
      rw [h3]
      rw [mul_inv_le_iff₀ (Real.exp_pos t)]
      linarith
    calc Real.exp (-t) * (t / a)
        = (t * Real.exp (-t)) / a := by ring
      _ ≤ 1 / a :=
          div_le_div_of_nonneg_right h1 ha.le

/-- Real powers are Lipschitz in the exponent on
`[0,1]`, with constant `1 / min a b`. -/
theorem abs_rpow_sub_rpow_le {x a b : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (ha : 0 < a) (hb : 0 < b) :
    |x ^ a - x ^ b| ≤ |a - b| / min a b := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · simp only [Real.zero_rpow ha.ne', Real.zero_rpow hb.ne',
      sub_self, abs_zero]
    exact div_nonneg (abs_nonneg _) (le_min ha.le hb.le)
  · wlog hab : a ≤ b generalizing a b with H
    · have h := H hb ha (not_le.mp hab).le
      rw [abs_sub_comm (x ^ a) (x ^ b), abs_sub_comm a b,
        min_comm]
      exact h
    · have hle : x ^ b ≤ x ^ a :=
        Real.rpow_le_rpow_of_exponent_ge hxpos hx1 hab
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ x ^ a - x ^ b),
        abs_of_nonpos (by linarith : a - b ≤ 0),
        min_eq_left hab]
      have hfact : x ^ a - x ^ b
          = x ^ a * (1 - x ^ (b - a)) := by
        have : x ^ b = x ^ a * x ^ (b - a) := by
          rw [← Real.rpow_add hxpos]
          congr 1
          ring
        rw [this]
        ring
      rw [hfact]
      have h1 : 1 - x ^ (b - a)
          ≤ (b - a) * (-Real.log x) := by
        have hexp : x ^ (b - a)
            = Real.exp (Real.log x * (b - a)) :=
          Real.rpow_def_of_pos hxpos (b - a)
        rw [hexp]
        have h2 := Real.add_one_le_exp
          (Real.log x * (b - a))
        have hlog : Real.log x ≤ 0 :=
          Real.log_nonpos hx0 hx1
        nlinarith
      calc x ^ a * (1 - x ^ (b - a))
          ≤ x ^ a * ((b - a) * (-Real.log x)) :=
            mul_le_mul_of_nonneg_left h1
              (Real.rpow_nonneg hx0 a)
        _ = (b - a) * (x ^ a * (-Real.log x)) := by ring
        _ ≤ (b - a) * (1 / a) :=
            mul_le_mul_of_nonneg_left
              (rpow_mul_neg_log_le hx0 hx1 ha)
              (by linarith)
        _ = -(a - b) / a := by
            field_simp
            ring

/-! ## Approximant Laplace sums converge to `g(r)` -/

/-- The Bernstein approximant Laplace sum at scale `s`:
weights at step `1/s`, level `s^3`, atoms `(k/s^3)^s`
read at exponent `r`. -/
noncomputable def bernsteinApproxSum (g : ℝ → ℝ)
    (s : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (s ^ 3 + 1),
    bernsteinStepWeight g (1 / s) (s ^ 3) k
      * ((k : ℝ) / (s ^ 3)) ^ ((s : ℝ) * r)

theorem bernsteinApproxSum_abs_sub_le {g : ℝ → ℝ}
    (hg : CompletelyMonotone g) {s : ℕ} (hs : 1 ≤ s)
    {r : ℝ} (hr : 0 < r) (hsr : 1 ≤ (s : ℝ) * r)
    (hN : Nat.ceil ((s : ℝ) * r) ≤ s ^ 3) :
    |bernsteinApproxSum g s r - g r|
      ≤ g 0 * (((s : ℝ) * r + 1) ^ 2 / (s ^ 3)
        + 2 / ((s : ℝ) * r)) := by
  set N := s ^ 3 with hNdef
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hNpos : 0 < N := by positivity
  have hg0 : 0 ≤ g 0 := hg.nonneg le_rfl
  -- Comparison with the falling moment at level `j`.
  have hcompare : ∀ j : ℕ, j ≤ N →
      (j : ℝ) ≤ (s : ℝ) * r + 1 →
      (s : ℝ) * r / 2 ≤ j →
      |(s : ℝ) * r - j| ≤ 1 →
      |bernsteinApproxSum g s r - g (j * (1 / s))|
        ≤ g 0 * (((s : ℝ) * r + 1) ^ 2 / (s ^ 3)
          + 2 / ((s : ℝ) * r)) := by
    intro j hjN hjle hjge hdiff1
    have hmoment := sum_bernsteinStepWeight_mul_fallingRatio
      g (1 / s) hjN
    have hterm : ∀ k ∈ Finset.range (N + 1),
        |bernsteinStepWeight g (1 / s) N k
            * ((k : ℝ) / N) ^ ((s : ℝ) * r)
          - bernsteinStepWeight g (1 / s) N k
            * fallingRatio N k j|
          ≤ bernsteinStepWeight g (1 / s) N k
            * (((s : ℝ) * r + 1) ^ 2 / (s ^ 3)
              + 2 / ((s : ℝ) * r)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hkN : k ≤ N := by omega
      have hw : 0 ≤ bernsteinStepWeight g (1 / s) N k :=
        bernsteinStepWeight_nonneg hg (by positivity) N k
      have hx0 : (0 : ℝ) ≤ (k : ℝ) / N := by positivity
      have hx1 : (k : ℝ) / N ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hNpos)]
        exact_mod_cast hkN
      have hjpos : (0 : ℝ) < j := by
        have : (0 : ℝ) < (s : ℝ) * r / 2 := by positivity
        linarith
      have hpow : |((k : ℝ) / N) ^ ((s : ℝ) * r)
            - ((k : ℝ) / N) ^ (j : ℝ)|
          ≤ 2 / ((s : ℝ) * r) := by
        refine (abs_rpow_sub_rpow_le hx0 hx1
          (by positivity) hjpos).trans ?_
        have hmin : (s : ℝ) * r / 2
            ≤ min ((s : ℝ) * r) (j : ℝ) :=
          le_min (by linarith) hjge
        have hdiff : |(s : ℝ) * r - j| ≤ 1 := hdiff1
        calc |(s : ℝ) * r - j|
              / min ((s : ℝ) * r) (j : ℝ)
            ≤ 1 / ((s : ℝ) * r / 2) := by
              refine (div_le_div_of_nonneg_right hdiff
                (le_min (by positivity) hjpos.le)).trans ?_
              exact one_div_le_one_div_of_le
                (by positivity) hmin
          _ = 2 / ((s : ℝ) * r) := by
              field_simp
      have hfall : |((k : ℝ) / N) ^ (j : ℝ)
            - fallingRatio N k j|
          ≤ ((s : ℝ) * r + 1) ^ 2 / (s ^ 3) := by
        rw [Real.rpow_natCast]
        refine (abs_pow_sub_fallingRatio_le hNpos hkN
          hjN).trans ?_
        have eN : (N : ℝ) = (s : ℝ) ^ 3 := by
          rw [hNdef]; push_cast; ring
        rw [eN]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hj0 : (0 : ℝ) ≤ j := by positivity
        nlinarith [hjle, hj0]
      have hfact : bernsteinStepWeight g (1 / s) N k
            * ((k : ℝ) / N) ^ ((s : ℝ) * r)
          - bernsteinStepWeight g (1 / s) N k
            * fallingRatio N k j
          = bernsteinStepWeight g (1 / s) N k
            * (((k : ℝ) / N) ^ ((s : ℝ) * r)
              - fallingRatio N k j) := by ring
      rw [hfact, abs_mul, abs_of_nonneg hw]
      apply mul_le_mul_of_nonneg_left _ hw
      calc |((k : ℝ) / N) ^ ((s : ℝ) * r)
              - fallingRatio N k j|
          ≤ |((k : ℝ) / N) ^ ((s : ℝ) * r)
              - ((k : ℝ) / N) ^ (j : ℝ)|
            + |((k : ℝ) / N) ^ (j : ℝ)
              - fallingRatio N k j| := by
            have := abs_add_le
              (((k : ℝ) / N) ^ ((s : ℝ) * r)
                - ((k : ℝ) / N) ^ (j : ℝ))
              (((k : ℝ) / N) ^ (j : ℝ)
                - fallingRatio N k j)
            have e : ((k : ℝ) / N) ^ ((s : ℝ) * r)
                  - ((k : ℝ) / N) ^ (j : ℝ)
                + (((k : ℝ) / N) ^ (j : ℝ)
                  - fallingRatio N k j)
                = ((k : ℝ) / N) ^ ((s : ℝ) * r)
                  - fallingRatio N k j := by ring
            rwa [e] at this
        _ ≤ 2 / ((s : ℝ) * r)
            + ((s : ℝ) * r + 1) ^ 2 / (s ^ 3) :=
            add_le_add hpow hfall
        _ = ((s : ℝ) * r + 1) ^ 2 / (s ^ 3)
            + 2 / ((s : ℝ) * r) := by ring
    have hsumw : ∑ k ∈ Finset.range (N + 1),
          bernsteinStepWeight g (1 / s) N k = g 0 :=
      sum_bernsteinStepWeight g (1 / s) N
    calc |bernsteinApproxSum g s r - g (j * (1 / s))|
        = |∑ k ∈ Finset.range (N + 1),
            (bernsteinStepWeight g (1 / s) N k
              * ((k : ℝ) / N) ^ ((s : ℝ) * r)
            - bernsteinStepWeight g (1 / s) N k
              * fallingRatio N k j)| := by
          rw [← hmoment, Finset.sum_sub_distrib]
          unfold bernsteinApproxSum
          have eN : (N : ℝ) = (s : ℝ) ^ 3 := by
            rw [hNdef]; push_cast; ring
          rw [← eN]
      _ ≤ ∑ k ∈ Finset.range (N + 1),
            |bernsteinStepWeight g (1 / s) N k
              * ((k : ℝ) / N) ^ ((s : ℝ) * r)
            - bernsteinStepWeight g (1 / s) N k
              * fallingRatio N k j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (N + 1),
            bernsteinStepWeight g (1 / s) N k
              * (((s : ℝ) * r + 1) ^ 2 / (s ^ 3)
                + 2 / ((s : ℝ) * r)) :=
          Finset.sum_le_sum hterm
      _ = g 0 * (((s : ℝ) * r + 1) ^ 2 / (s ^ 3)
            + 2 / ((s : ℝ) * r)) := by
          rw [← Finset.sum_mul, hsumw]
  -- Squeeze between floor and ceiling moments.
  set jf := Nat.floor ((s : ℝ) * r) with hjf
  set jc := Nat.ceil ((s : ℝ) * r) with hjc
  have hfloor_le : (jf : ℝ) ≤ (s : ℝ) * r :=
    Nat.floor_le (by positivity)
  have hceil_ge : (s : ℝ) * r ≤ jc := Nat.le_ceil _
  have hceil_le : (jc : ℝ) ≤ (s : ℝ) * r + 1 := by
    have := Nat.ceil_lt_add_one (by positivity :
      (0 : ℝ) ≤ (s : ℝ) * r)
    linarith
  have hfloor_ge : (s : ℝ) * r / 2 ≤ jf := by
    have h1 : (1 : ℝ) ≤ jf := by
      exact_mod_cast (Nat.one_le_floor_iff _).mpr hsr
    have h2 : (s : ℝ) * r - 1 < jf := by
      have := Nat.lt_floor_add_one ((s : ℝ) * r)
      linarith
    by_cases hsr2 : (s : ℝ) * r ≤ 2 <;> linarith
  have hfN : jf ≤ N := le_trans (Nat.floor_le_ceil _) hN
  have hdiff_f : |(s : ℝ) * r - jf| ≤ 1 := by
    rw [abs_le]
    have h2 : (s : ℝ) * r - 1 < jf := by
      have := Nat.lt_floor_add_one ((s : ℝ) * r)
      linarith
    constructor <;> linarith
  have hdiff_c : |(s : ℝ) * r - jc| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hbound_f := hcompare jf hfN
    (by linarith) hfloor_ge hdiff_f
  have hbound_c := hcompare jc hN hceil_le
    (by linarith) hdiff_c
  have hgf : g r ≤ g (jf * (1 / s)) := by
    apply hg.antitone _ _
    · positivity
    · rw [mul_one_div, div_le_iff₀ hs']
      calc (jf : ℝ) ≤ (s : ℝ) * r := hfloor_le
        _ = r * s := by ring
  have hgc : g (jc * (1 / s)) ≤ g r := by
    apply hg.antitone hr.le _
    rw [mul_one_div, le_div_iff₀ hs']
    calc r * s = (s : ℝ) * r := by ring
      _ ≤ jc := hceil_ge
  rw [abs_le] at hbound_f hbound_c ⊢
  constructor <;> linarith [hbound_f.1, hbound_f.2,
    hbound_c.1, hbound_c.2]

theorem bernsteinApproxSum_tendsto {g : ℝ → ℝ}
    (hg : CompletelyMonotone g) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => bernsteinApproxSum g (n + 1) r)
      atTop (nhds (g r)) := by
  obtain ⟨T, hT⟩ := exists_nat_gt
    (max (r + 2) (1 / r))
  have hbound : ∀ᶠ n : ℕ in atTop,
      dist (bernsteinApproxSum g (n + 1) r) (g r)
        ≤ (g 0 * ((r + 1) ^ 2 + 2 / r)) / (n + 1) := by
    filter_upwards [eventually_ge_atTop T] with n hn
    set s := n + 1 with hsdef
    have hsT : (T : ℝ) < s := by
      have : T < s := by omega
      exact_mod_cast this
    have hs1 : 1 ≤ s := by omega
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs1
    have hsr : 1 ≤ (s : ℝ) * r := by
      have h1 : 1 / r < s :=
        lt_of_le_of_lt (le_max_right _ _) (hT.trans hsT)
      rw [div_lt_iff₀ hr] at h1
      linarith
    have hceilN : Nat.ceil ((s : ℝ) * r) ≤ s ^ 3 := by
      apply Nat.ceil_le.mpr
      have h1 : r + 2 < s :=
        lt_of_le_of_lt (le_max_left _ _) (hT.trans hsT)
      have h2 : (s : ℝ) * r + 1 ≤ (s : ℝ) ^ 3 := by
        have hs2 : (2 : ℝ) ≤ s := by linarith
        nlinarith [mul_pos hs' hr, sq_nonneg ((s:ℝ) - 1)]
      have h3 := Nat.ceil_lt_add_one (by positivity :
        (0 : ℝ) ≤ (s : ℝ) * r)
      push_cast
      linarith
    have hest := bernsteinApproxSum_abs_sub_le hg hs1 hr
      hsr hceilN
    rw [dist_eq_norm, Real.norm_eq_abs]
    refine hest.trans ?_
    have hg0 : 0 ≤ g 0 := hg.nonneg le_rfl
    have e1 : ((s : ℝ) * r + 1) ^ 2 / (s ^ 3)
        ≤ (r + 1) ^ 2 / s := by
      have hle : (s : ℝ) * r + 1 ≤ s * (r + 1) := by
        have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
        nlinarith
      calc ((s : ℝ) * r + 1) ^ 2 / (s ^ 3)
          ≤ (s * (r + 1)) ^ 2 / (s ^ 3) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            apply pow_le_pow_left₀ _ hle
            positivity
        _ = (r + 1) ^ 2 / s := by
            field_simp
    have e2 : 2 / ((s : ℝ) * r) = (2 / r) / s := by
      field_simp
    calc g 0 * (((s : ℝ) * r + 1) ^ 2 / (s ^ 3)
            + 2 / ((s : ℝ) * r))
        ≤ g 0 * ((r + 1) ^ 2 / s + (2 / r) / s) := by
          apply mul_le_mul_of_nonneg_left _ hg0
          rw [e2]
          exact add_le_add e1 le_rfl
      _ = (g 0 * ((r + 1) ^ 2 + 2 / r)) / (n + 1) := by
          rw [hsdef]
          push_cast
          field_simp
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall
    fun n => dist_nonneg) hbound
  refine Tendsto.congr' ?_
    ((tendsto_const_div_atTop_nhds_zero_nat
      (C := g 0 * ((r + 1) ^ 2 + 2 / r))).comp
      (tendsto_add_atTop_nat 1))
  filter_upwards with n
  simp [Nat.cast_add]

/-! ## Approximant measures on the unit interval -/

/-- Bernstein approximant measure at scale `n + 1`:
atomic on `[0,1]` with the step-`1/(n+1)` weights at
atoms `(k/(n+1)^3)^(n+1)`. -/
noncomputable def bernsteinApproxMeasure (g : ℝ → ℝ)
    (n : ℕ) : Measure (Set.Icc (0 : ℝ) 1) :=
  Measure.sum fun k =>
    ENNReal.ofReal
        (if k ≤ (n + 1) ^ 3 then
          bernsteinStepWeight g (1 / ((n + 1 : ℕ) : ℝ))
            ((n + 1) ^ 3) k
         else 0)
      • Measure.dirac
        ⟨min (((k : ℝ) / ((n + 1) ^ 3)) ^ (n + 1)) 1,
          ⟨le_min (by positivity) zero_le_one,
            min_le_right _ _⟩⟩

theorem bernsteinApproxMeasure_univ {g : ℝ → ℝ}
    (hg : CompletelyMonotone g) (n : ℕ) :
    bernsteinApproxMeasure g n Set.univ
      = ENNReal.ofReal (g 0) := by
  unfold bernsteinApproxMeasure
  rw [Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ k : ℕ,
      (ENNReal.ofReal
          (if k ≤ (n + 1) ^ 3 then
            bernsteinStepWeight g (1 / ((n + 1 : ℕ) : ℝ))
              ((n + 1) ^ 3) k
           else 0)
        • Measure.dirac
          (⟨min (((k : ℝ) / ((n + 1) ^ 3)) ^ (n + 1)) 1,
            ⟨le_min (by positivity) zero_le_one,
              min_le_right _ _⟩⟩ :
            Set.Icc (0 : ℝ) 1)) Set.univ
        = ENNReal.ofReal
            (if k ≤ (n + 1) ^ 3 then
              bernsteinStepWeight g (1 / ((n + 1 : ℕ) : ℝ))
                ((n + 1) ^ 3) k
             else 0) := by
    intro k
    simp
  rw [tsum_congr hterm]
  rw [tsum_eq_sum (s := Finset.range ((n + 1) ^ 3 + 1))
    (fun k hk => by
      rw [Finset.mem_range] at hk
      rw [ite_eq_right (by omega : ¬ k ≤ (n + 1) ^ 3)]
      simp)]
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · congr 1
    have hsum := sum_bernsteinStepWeight g
      (1 / ((n + 1 : ℕ) : ℝ)) ((n + 1) ^ 3)
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [ite_eq_left (by omega)]
  · intro k _
    by_cases hk : k ≤ (n + 1) ^ 3
    · rw [ite_eq_left hk]
      exact bernsteinStepWeight_nonneg hg
        (by positivity) _ _
    · rw [ite_eq_right hk]

theorem bernsteinApproxMeasure_integral_rpow
    {g : ℝ → ℝ} (hg : CompletelyMonotone g)
    (n : ℕ) {r : ℝ} (_hr : 0 < r) :
    ∫ y : Set.Icc (0 : ℝ) 1, (y : ℝ) ^ r
        ∂(bernsteinApproxMeasure g n)
      = bernsteinApproxSum g (n + 1) r := by
  unfold bernsteinApproxMeasure bernsteinApproxSum
  rw [integral_sum_dirac
    (fun k => ENNReal.ofReal_ne_top)]
  rw [tsum_eq_sum (s := Finset.range ((n + 1) ^ 3 + 1))
    (fun k hk => by
      rw [Finset.mem_range] at hk
      rw [ite_eq_right (by omega : ¬ k ≤ (n + 1) ^ 3)]
      simp)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have hkN : k ≤ (n + 1) ^ 3 := by omega
  rw [ite_eq_left hkN]
  have hw : 0 ≤ bernsteinStepWeight g
        (1 / ((n + 1 : ℕ) : ℝ)) ((n + 1) ^ 3) k :=
    bernsteinStepWeight_nonneg hg (by positivity) _ _
  rw [ENNReal.toReal_ofReal hw, smul_eq_mul]
  congr 1
  have hbase : (0 : ℝ) ≤ (k : ℝ) / ((n + 1) ^ 3) := by
    positivity
  have hbase1 : (k : ℝ) / ((n + 1) ^ 3) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hkN
  have hmin : min (((k : ℝ) / ((n + 1) ^ 3)) ^ (n + 1)) 1
      = ((k : ℝ) / ((n + 1) ^ 3)) ^ (n + 1) :=
    min_eq_left (pow_le_one₀ hbase hbase1)
  simp only [hmin]
  rw [← Real.rpow_natCast _ (n + 1),
    ← Real.rpow_mul hbase]
  congr 2
  push_cast
  ring

/-- Approximant as a finite measure of mass `g(0)`. -/
noncomputable def bernsteinApproxFiniteMeasure
    {g : ℝ → ℝ} (hg : CompletelyMonotone g)
    (n : ℕ) : FiniteMeasure (Set.Icc (0 : ℝ) 1) :=
  ⟨bernsteinApproxMeasure g n, ⟨by
    rw [bernsteinApproxMeasure_univ hg]
    exact ENNReal.ofReal_lt_top⟩⟩

theorem bernsteinApproxFiniteMeasure_mass
    {g : ℝ → ℝ} (hg : CompletelyMonotone g) (n : ℕ) :
    (bernsteinApproxFiniteMeasure hg n).mass
      = ⟨g 0, hg.nonneg le_rfl⟩ := by
  unfold FiniteMeasure.mass bernsteinApproxFiniteMeasure
  rw [FiniteMeasure.mk_apply,
    bernsteinApproxMeasure_univ hg]
  apply NNReal.eq
  exact ENNReal.toReal_ofReal (hg.nonneg le_rfl)

/-! ## Weak-limit extraction on the unit interval -/

/-- The unit interval as a type, for bounded continuous
test functions. -/
abbrev bernsteinUnitInterval : Type :=
  ↥(Set.Icc (0 : ℝ) 1)

theorem continuous_integral_rpow_finiteMeasure
    {r : ℝ} (hr : 0 < r) :
    Continuous (fun μ : FiniteMeasure (Set.Icc (0 : ℝ) 1) =>
      ∫ y : Set.Icc (0 : ℝ) 1, (y : ℝ) ^ r
        ∂(μ : Measure (Set.Icc (0 : ℝ) 1))) := by
  set f : BoundedContinuousFunction bernsteinUnitInterval
      NNReal :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun y => ⟨(y : ℝ) ^ r,
          Real.rpow_nonneg y.2.1 r⟩,
        Continuous.subtype_mk
          ((Real.continuous_rpow_const hr.le).comp
            continuous_subtype_val) _⟩
      1 (fun x y => by
        have hx : (x : ℝ) ^ r ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨Real.rpow_nonneg x.2.1 r,
            Real.rpow_le_one x.2.1 x.2.2 hr.le⟩
        have hy : (y : ℝ) ^ r ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨Real.rpow_nonneg y.2.1 r,
            Real.rpow_le_one y.2.1 y.2.2 hr.le⟩
        rw [NNReal.dist_eq]
        show |(x : ℝ) ^ r - (y : ℝ) ^ r| ≤ 1
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])
    with hf
  have heq : (fun μ : FiniteMeasure (Set.Icc (0 : ℝ) 1) =>
        ∫ y : Set.Icc (0 : ℝ) 1, (y : ℝ) ^ r
          ∂(μ : Measure (Set.Icc (0 : ℝ) 1)))
      = fun μ => ((μ.testAgainstNN f : NNReal) : ℝ) := by
    funext μ
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall
        fun y => Real.rpow_nonneg y.2.1 r)
      (((Real.continuous_rpow_const hr.le).comp
        continuous_subtype_val).measurable
          |>.aestronglyMeasurable)]
    unfold FiniteMeasure.testAgainstNN
    congr 1
    apply lintegral_congr_ae
    filter_upwards with y
    let n : NNReal :=
      ⟨(y : ℝ) ^ r, Real.rpow_nonneg y.2.1 r⟩
    show ENNReal.ofReal (n : ℝ) = (n : ENNReal)
    exact ENNReal.ofReal_coe_nnreal
  rw [heq]
  exact NNReal.continuous_coe.comp
    (FiniteMeasure.continuous_testAgainstNN_eval f)

/-- **Weak-limit extraction.** Every completely monotone
`g` is the `r`-moment function of a finite measure `ρ`
on `[0,1]` of mass `g(0)`, for every `r > 0`. -/
theorem exists_unitInterval_measure_rpow_eq
    {g : ℝ → ℝ} (hg : CompletelyMonotone g) :
    ∃ ρ : FiniteMeasure (Set.Icc (0 : ℝ) 1),
      ρ.mass = ⟨g 0, hg.nonneg le_rfl⟩
      ∧ ∀ r : ℝ, 0 < r →
        ∫ y : Set.Icc (0 : ℝ) 1, (y : ℝ) ^ r
            ∂(ρ : Measure (Set.Icc (0 : ℝ) 1)) = g r := by
  have hcompact := isCompact_setOfPred_finiteMeasure_eq_of_compactSpace
    (Set.Icc (0 : ℝ) 1) ⟨g 0, hg.nonneg le_rfl⟩
  have hmem : Filter.map
        (fun n => bernsteinApproxFiniteMeasure hg n) atTop
      ≤ 𝓟 {μ : FiniteMeasure (Set.Icc (0 : ℝ) 1) |
          μ.mass = ⟨g 0, hg.nonneg le_rfl⟩} := by
    rw [le_principal_iff, mem_map]
    filter_upwards with n
    exact bernsteinApproxFiniteMeasure_mass hg n
  obtain ⟨ρ, hρmass, hcluster⟩ :=
    hcompact.exists_mapClusterPt hmem
  refine ⟨ρ, hρmass, fun r hr => ?_⟩
  set F : FiniteMeasure (Set.Icc (0 : ℝ) 1) → ℝ :=
    fun μ => ∫ y : Set.Icc (0 : ℝ) 1, (y : ℝ) ^ r
      ∂(μ : Measure (Set.Icc (0 : ℝ) 1)) with hF
  have hFcont : Continuous F :=
    continuous_integral_rpow_finiteMeasure hr
  have hclusterF : ClusterPt (F ρ)
      (Filter.map
        (F ∘ fun n => bernsteinApproxFiniteMeasure hg n)
        atTop) :=
    hcluster.map hFcont.continuousAt tendsto_map
  have htendsto : Tendsto
        (F ∘ fun n => bernsteinApproxFiniteMeasure hg n)
        atTop (nhds (g r)) := by
    have heq : (F ∘ fun n =>
          bernsteinApproxFiniteMeasure hg n)
        = fun n => bernsteinApproxSum g (n + 1) r := by
      funext n
      exact bernsteinApproxMeasure_integral_rpow hg n hr
    rw [heq]
    exact bernsteinApproxSum_tendsto hg hr
  haveI : NeBot (nhds (F ρ) ⊓ Filter.map
      (F ∘ fun n => bernsteinApproxFiniteMeasure hg n)
      atTop) := hclusterF
  exact tendsto_nhds_unique inf_le_left
    (inf_le_right.trans htendsto)

/-! ## Pushforward to the spectral measure -/

/-- Spectral measure of a unit-interval measure:
pushforward by `m = -log y`, discarding the atom at
`y = 0` (mass escaped to infinite spectral parameter). -/
noncomputable def spectralMeasureOfUnitInterval
    (ρ : FiniteMeasure (Set.Icc (0 : ℝ) 1)) : Measure ℝ :=
  Measure.map (fun y : Set.Icc (0 : ℝ) 1 =>
      -Real.log (y : ℝ))
    ((ρ : Measure (Set.Icc (0 : ℝ) 1)).restrict
      {y : Set.Icc (0 : ℝ) 1 | 0 < (y : ℝ)})

theorem measurable_neg_log_unitInterval :
    Measurable (fun y : Set.Icc (0 : ℝ) 1 =>
      -Real.log (y : ℝ)) :=
  measurable_neg.comp
    (Real.measurable_log.comp measurable_subtype_coe)

theorem spectralMeasureOfUnitInterval_ae_nonneg
    (ρ : FiniteMeasure (Set.Icc (0 : ℝ) 1)) :
    ∀ᵐ m ∂(spectralMeasureOfUnitInterval ρ), 0 ≤ m := by
  unfold spectralMeasureOfUnitInterval
  rw [ae_map_iff
    measurable_neg_log_unitInterval.aemeasurable
    measurableSet_Ici]
  filter_upwards [ae_restrict_mem
    (measurableSet_lt measurable_const
      measurable_subtype_coe)] with y hy
  have hlog : Real.log (y : ℝ) ≤ 0 :=
    Real.log_nonpos y.2.1 y.2.2
  linarith

theorem spectralMeasureOfUnitInterval_isFinite
    (ρ : FiniteMeasure (Set.Icc (0 : ℝ) 1)) :
    IsFiniteMeasure (spectralMeasureOfUnitInterval ρ) := by
  refine ⟨?_⟩
  unfold spectralMeasureOfUnitInterval
  rw [Measure.map_apply measurable_neg_log_unitInterval
    MeasurableSet.univ]
  refine lt_of_le_of_lt (measure_mono (Set.subset_univ _))
    ?_
  exact measure_lt_top _ _

theorem spectralMeasureOfUnitInterval_laplace
    (ρ : FiniteMeasure (Set.Icc (0 : ℝ) 1))
    {r : ℝ} (hr : 0 < r) :
    klMeasureLaplace (spectralMeasureOfUnitInterval ρ) r
      = ∫ y : Set.Icc (0 : ℝ) 1, (y : ℝ) ^ r
          ∂(ρ : Measure (Set.Icc (0 : ℝ) 1)) := by
  unfold klMeasureLaplace spectralMeasureOfUnitInterval
  have hsm : AEStronglyMeasurable
        (fun m : ℝ => Real.exp (-m * r))
        (Measure.map (fun y : Set.Icc (0 : ℝ) 1 =>
            -Real.log (y : ℝ))
          ((ρ : Measure (Set.Icc (0 : ℝ) 1)).restrict
            {y : Set.Icc (0 : ℝ) 1 | 0 < (y : ℝ)})) :=
    (Real.continuous_exp.comp
      ((continuous_id.neg).mul continuous_const))
        |>.aestronglyMeasurable
  rw [integral_map
    measurable_neg_log_unitInterval.aemeasurable hsm]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := {y : Set.Icc (0 : ℝ) 1 | 0 < (y : ℝ)})
    (f := fun y : Set.Icc (0 : ℝ) 1 => (y : ℝ) ^ r)
    (fun y hy => by
      simp only [Set.mem_ofPred_eq, not_lt] at hy
      have : (y : ℝ) = 0 := le_antisymm hy y.2.1
      rw [this, Real.zero_rpow hr.ne'])]
  apply setIntegral_congr_fun
    (measurableSet_lt measurable_const
      measurable_subtype_coe)
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy
  show Real.exp (- -Real.log (y : ℝ) * r) = (y : ℝ) ^ r
  rw [Real.rpow_def_of_pos hy]
  congr 1
  ring

theorem spectralMeasureOfUnitInterval_total_le
    {g : ℝ → ℝ} (hg : CompletelyMonotone g)
    (ρ : FiniteMeasure (Set.Icc (0 : ℝ) 1))
    (hρ : ρ.mass = ⟨g 0, hg.nonneg le_rfl⟩) :
    ((spectralMeasureOfUnitInterval ρ) Set.univ).toReal
      ≤ g 0 := by
  have hle : spectralMeasureOfUnitInterval ρ Set.univ
      ≤ (ρ : Measure (Set.Icc (0 : ℝ) 1)) Set.univ := by
    unfold spectralMeasureOfUnitInterval
    rw [Measure.map_apply measurable_neg_log_unitInterval
      MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ]
    exact measure_mono (Set.subset_univ _)
  refine (ENNReal.toReal_mono
    (measure_ne_top (ρ : Measure (Set.Icc (0 : ℝ) 1))
      Set.univ) hle)
    |>.trans_eq ?_
  have : ((ρ.mass : NNReal) : ℝ) = g 0 := by
    rw [hρ]
    rfl
  exact this

/-! ## Full Bernstein representation -/

/-- **Full Bernstein weak-limit extraction.** Every
completely monotone `g` is represented on `(0, ∞)` by a
finite positive spectral measure of total mass at most
`g(0)`: `g(r) = ∫ exp(-mr) dμ(m)` for `r > 0`. No
continuity of `g` is assumed. -/
theorem bernstein_weakLimit_extraction
    {g : ℝ → ℝ} (hg : CompletelyMonotone g) :
    ∃ μ : Measure ℝ,
      IsFiniteMeasure μ
      ∧ (∀ᵐ m ∂μ, 0 ≤ m)
      ∧ (μ Set.univ).toReal ≤ g 0
      ∧ ∀ r : ℝ, 0 < r → klMeasureLaplace μ r = g r := by
  obtain ⟨ρ, hρmass, hρ⟩ :=
    exists_unitInterval_measure_rpow_eq hg
  exact ⟨spectralMeasureOfUnitInterval ρ,
    spectralMeasureOfUnitInterval_isFinite ρ,
    spectralMeasureOfUnitInterval_ae_nonneg ρ,
    spectralMeasureOfUnitInterval_total_le hg ρ hρmass,
    fun r hr => by
      rw [spectralMeasureOfUnitInterval_laplace ρ hr]
      exact hρ r hr⟩

/-- Profile form: `c₀ + g(r)/r` is an arbitrary-measure
Källén--Lehmann profile on `(0, ∞)` for every `c₀`. -/
theorem bernstein_profile_representation
    {g : ℝ → ℝ} (hg : CompletelyMonotone g) :
    ∃ μ : Measure ℝ,
      IsFiniteMeasure μ
      ∧ (∀ᵐ m ∂μ, 0 ≤ m)
      ∧ (μ Set.univ).toReal ≤ g 0
      ∧ ∀ (c0 r : ℝ), 0 < r →
        klMeasureProfile c0 μ r = c0 + g r / r := by
  obtain ⟨μ, hfin, hae, htotal, hrep⟩ :=
    bernstein_weakLimit_extraction hg
  refine ⟨μ, hfin, hae, htotal, fun c0 r hr => ?_⟩
  unfold klMeasureProfile
  rw [hrep r hr]

/-! ## Kill: mass conservation at the origin fails -/

theorem cmForwardDiff_congr_nonneg {g f : ℝ → ℝ}
    (h : ∀ x : ℝ, 0 ≤ x → g x = f x) :
    ∀ (k : ℕ) {r h' : ℝ}, 0 ≤ r → 0 ≤ h' →
      cmForwardDiff g k r h' = cmForwardDiff f k r h' := by
  intro k
  induction k with
  | zero =>
      intro r h' hr _
      rw [cmForwardDiff_zero, cmForwardDiff_zero,
        h r hr]
  | succ k ih =>
      intro r h' hr hh'
      rw [cmForwardDiff_succ, cmForwardDiff_succ,
        ih hr hh', ih (by linarith) hh']

/-- The indicator at the origin: `1` at `r ≤ 0`, `0`
beyond. Completely monotone, discontinuous at `0`. -/
noncomputable def indicatorAtOrigin : ℝ → ℝ :=
  fun r => if r ≤ 0 then 1 else 0

theorem indicatorAtOrigin_zero : indicatorAtOrigin 0 = 1 := by
  unfold indicatorAtOrigin
  rw [ite_eq_left le_rfl]

theorem indicatorAtOrigin_pos {r : ℝ} (hr : 0 < r) :
    indicatorAtOrigin r = 0 := by
  unfold indicatorAtOrigin
  rw [ite_eq_right (not_le.mpr hr)]

theorem completelyMonotone_indicatorAtOrigin :
    CompletelyMonotone indicatorAtOrigin := by
  apply completelyMonotone_of_tendsto
    (g := fun n x => Real.exp (-(n : ℝ) * max x 0))
  · intro n k r h hr hh
    have hcong := cmForwardDiff_congr_nonneg
      (g := fun x => Real.exp (-(n : ℝ) * max x 0))
      (f := fun x => Real.exp (-(n : ℝ) * x))
      (fun x hx => by rw [max_eq_left hx]) k hr hh
    rw [hcong]
    exact completelyMonotone_exp (Nat.cast_nonneg n)
      k hr hh
  · intro x
    by_cases hx : x ≤ 0
    · have hmax : max x 0 = 0 := max_eq_right hx
      simp only [hmax, mul_zero, Real.exp_zero]
      rw [indicatorAtOrigin, ite_eq_left hx]
      exact tendsto_const_nhds
    · have hxpos : 0 < x := not_le.mp hx
      have hmax : max x 0 = x := max_eq_left hxpos.le
      simp only [hmax]
      rw [indicatorAtOrigin_pos hxpos]
      have heq : (fun n : ℕ => Real.exp (-(n : ℝ) * x))
          = fun n => (Real.exp (-x)) ^ n := by
        funext n
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [heq]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one
        (Real.exp_nonneg _) (by
          rw [← Real.exp_zero]
          exact Real.exp_lt_exp.mpr (by linarith))

/-- **Kill.** Every finite positive representing measure
of the indicator at the origin is zero: the unit mass at
`g(0) = 1` has escaped to infinite spectral parameter. -/
theorem indicatorAtOrigin_representing_measure_eq_zero
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hae : ∀ᵐ m ∂μ, 0 ≤ m)
    (hrep : ∀ r : ℝ, 0 < r →
      klMeasureLaplace μ r = indicatorAtOrigin r) :
    μ = 0 := by
  have h1 : ∫ m, Real.exp (-m * 1) ∂μ = 0 := by
    have := hrep 1 one_pos
    unfold klMeasureLaplace at this
    rw [indicatorAtOrigin_pos one_pos] at this
    exact this
  have hint : Integrable (fun m => Real.exp (-m * 1)) μ :=
    integrable_exp_neg_mul_of_ae_nonneg hae zero_le_one
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall
      fun m => Real.exp_nonneg _) hint).mp h1
  have huniv : μ Set.univ = 0 := by
    have hset : {m : ℝ | ¬ Real.exp (-m * 1) = 0}
        = Set.univ := by
      ext m
      simp [Real.exp_ne_zero]
    have hfail : ∀ᵐ m ∂μ, Real.exp (-m * 1) = 0 :=
      hae0.mono fun m hm => by simp at hm
    have := ae_iff.mp hfail
    rwa [hset] at this
  ext s _
  simp only [Measure.coe_zero, Pi.zero_apply]
  exact le_antisymm
    (by rw [← huniv]; exact measure_mono (Set.subset_univ s))
    bot_le

/-- **Kill.** Mass conservation at `r = 0` is false in
general: no representing measure of a completely
monotone `g` need have total mass exactly `g(0)`. -/
theorem bernstein_mass_conservation_fails :
    ¬ ∀ g : ℝ → ℝ, CompletelyMonotone g →
      ∃ μ : Measure ℝ,
        IsFiniteMeasure μ
        ∧ (∀ᵐ m ∂μ, 0 ≤ m)
        ∧ (μ Set.univ).toReal = g 0
        ∧ ∀ r : ℝ, 0 < r → klMeasureLaplace μ r = g r := by
  intro hall
  obtain ⟨μ, hfin, hae, htotal, hrep⟩ :=
    hall indicatorAtOrigin
      completelyMonotone_indicatorAtOrigin
  haveI := hfin
  have hμ : μ = 0 :=
    indicatorAtOrigin_representing_measure_eq_zero hae hrep
  rw [hμ] at htotal
  simp [indicatorAtOrigin_zero] at htotal

/-! ## Assembled seat -/

/-- **Ledger 353 seat.** Full Bernstein weak-limit
extraction: every completely monotone `g` is represented
on `(0, ∞)` by a finite positive spectral measure of
total mass `≤ g(0)`, profile form included; mass
conservation at the origin is killed by the indicator
example. Fence: representation only for `r > 0`;
uniqueness not claimed; no general-position profile
reflection positivity, no interacting field, no
represented-theory mass gap. NOT continuum
QFT/Yang--Mills/Clay. FRONTIER: interacting permutation
symmetry, measure realization, Hamiltonian completion,
Laplace uniqueness. -/
theorem bernstein_weakLimit_extraction_seat
    {g : ℝ → ℝ} (hg : CompletelyMonotone g) :
    (∃ μ : Measure ℝ,
      IsFiniteMeasure μ
      ∧ (∀ᵐ m ∂μ, 0 ≤ m)
      ∧ (μ Set.univ).toReal ≤ g 0
      ∧ ∀ r : ℝ, 0 < r → klMeasureLaplace μ r = g r)
    ∧ (∃ μ : Measure ℝ,
      IsFiniteMeasure μ
      ∧ (∀ᵐ m ∂μ, 0 ≤ m)
      ∧ (μ Set.univ).toReal ≤ g 0
      ∧ ∀ (c0 r : ℝ), 0 < r →
        klMeasureProfile c0 μ r = c0 + g r / r)
    ∧ ¬ ∀ g' : ℝ → ℝ, CompletelyMonotone g' →
      ∃ μ : Measure ℝ,
        IsFiniteMeasure μ
        ∧ (∀ᵐ m ∂μ, 0 ≤ m)
        ∧ (μ Set.univ).toReal = g' 0
        ∧ ∀ r : ℝ, 0 < r →
          klMeasureLaplace μ r = g' r :=
  ⟨bernstein_weakLimit_extraction hg,
    bernstein_profile_representation hg,
    bernstein_mass_conservation_fails⟩

end ThetLogos
