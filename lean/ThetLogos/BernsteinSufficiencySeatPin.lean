import ThetLogos.ArbitraryMeasureKLConverseSeatPin

/-!
# Ledger 352 — Bernstein sufficiency seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledger 351 proved the necessary conditions every represented
Källén--Lehmann profile obeys and named Bernstein
sufficiency as frontier: that an arbitrary completely
monotone numerator arises from a positive spectral measure.
This brick builds the sufficiency direction at the seats
where it is kernel-checkable outright:

* Complete monotonicity is defined in the same
  forward-difference form ledger 351 proved necessary:
  every iterated forward difference
  `Dᵏg(r) = Dᵏ⁻¹g(r) - Dᵏ⁻¹g(r+h)` is nonnegative.
  Represented numerators are completely monotone, and the
  class is closed under addition, nonnegative scaling,
  shifts, nonnegative rescaling of the argument, and
  pointwise limits. Exponentials `exp(-mr)` are completely
  monotone exactly at nonnegative mass; constants exactly
  at nonnegative height.
* Sufficiency, finite seat: every finite nonnegative
  exponential sum `∑ᵢ wᵢ exp(-mᵢr)` with `wᵢ, mᵢ ≥ 0` is
  the Laplace numerator of an explicit finite positive
  spectral measure (weighted Dirac masses), supported on
  nonnegative masses. Hence it is completely monotone and
  its profile `c₀ + g(r)/r` is a ledger-351 represented
  profile.
* Sufficiency, countable seat: every summable nonnegative
  exponential series `∑'ₙ wₙ exp(-mₙr)` likewise arises
  from an explicit finite positive spectral measure, with
  total mass `∑'ₙ wₙ`. This is exactly the countable seat
  of ledgers 340/351, now read in the sufficiency
  direction.
* Bernstein approximant weights: for completely monotone
  `g`, the weights
  `w_{N,k} = C(N,k) D^{N-k}g(k)` (unit step) are
  nonnegative and sum to `g(0)` exactly, for every `N`.
  These are the atomic weights of the classical Bernstein
  approximants; their nonnegativity and mass conservation
  are proved outright here.
* Kills at full volume: negative mass and negative
  constant are not completely monotone; a completely
  monotone `g` with `g(0) = 0` vanishes on `[0, ∞)`; a
  completely monotone `g` vanishing at some `r ≥ 0`
  vanishes at every larger argument.

FENCE ON ITS FACE: sufficiency is proved at the finite
and countable atomic seats, plus the Bernstein approximant
weights' nonnegativity and exact mass conservation. The
full Bernstein theorem -- that an arbitrary completely
monotone function is represented, via weak-limit extraction
from the approximants -- remains FRONTIER, named here, not
claimed. No general-position profile reflection positivity
(killed at ledger 348), no interacting field, no
represented-theory mass gap. NOT continuum
QFT/Yang--Mills/Clay. FRONTIER: full Bernstein weak-limit
extraction, interacting permutation symmetry, measure
realization, Hamiltonian completion.
-/
open MeasureTheory Filter Topology
namespace ThetLogos

/-! ## Complete monotonicity, forward-difference form -/

/-- Iterated forward difference, ledger-351 sign
convention: `D⁰g(r) = g(r)`,
`Dᵏ⁺¹g(r) = Dᵏg(r) - Dᵏg(r+h)`. -/
def cmForwardDiff (g : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, r, _ => g r
  | k + 1, r, h =>
      cmForwardDiff g k r h - cmForwardDiff g k (r + h) h

/-- Complete monotonicity on `[0, ∞)` in
forward-difference form. -/
def CompletelyMonotone (g : ℝ → ℝ) : Prop :=
  ∀ (k : ℕ) {r h : ℝ}, 0 ≤ r → 0 ≤ h →
    0 ≤ cmForwardDiff g k r h

theorem cmForwardDiff_zero (g : ℝ → ℝ) (r h : ℝ) :
    cmForwardDiff g 0 r h = g r := rfl

theorem cmForwardDiff_succ (g : ℝ → ℝ) (k : ℕ)
    (r h : ℝ) :
    cmForwardDiff g (k + 1) r h
      = cmForwardDiff g k r h
        - cmForwardDiff g k (r + h) h := rfl

theorem cmForwardDiff_add (g f : ℝ → ℝ) :
    ∀ (k : ℕ) (r h : ℝ),
      cmForwardDiff (fun x => g x + f x) k r h
        = cmForwardDiff g k r h
          + cmForwardDiff f k r h := by
  intro k
  induction k with
  | zero => intro r h; rfl
  | succ k ih =>
      intro r h
      rw [cmForwardDiff_succ, cmForwardDiff_succ,
        cmForwardDiff_succ, ih, ih]
      ring

theorem cmForwardDiff_smul (c : ℝ) (g : ℝ → ℝ) :
    ∀ (k : ℕ) (r h : ℝ),
      cmForwardDiff (fun x => c * g x) k r h
        = c * cmForwardDiff g k r h := by
  intro k
  induction k with
  | zero => intro r h; rfl
  | succ k ih =>
      intro r h
      rw [cmForwardDiff_succ, cmForwardDiff_succ, ih, ih]
      ring

theorem cmForwardDiff_const (c : ℝ) :
    ∀ (k : ℕ) (r h : ℝ),
      cmForwardDiff (fun _ => c) k r h
        = if k = 0 then c else 0 := by
  intro k
  cases k with
  | zero => intro r h; rfl
  | succ k =>
      intro r h
      rw [cmForwardDiff_succ]
      cases k with
      | zero => simp [cmForwardDiff_zero]
      | succ k =>
          have ih : ∀ r h : ℝ,
              cmForwardDiff (fun _ => c) (k + 1) r h = 0 := by
            intro r h
            induction k generalizing r with
            | zero => simp [cmForwardDiff_succ,
                cmForwardDiff_zero]
            | succ k ih =>
                rw [cmForwardDiff_succ, ih, ih]
                simp
          rw [ih, ih]
          simp

theorem cmForwardDiff_exp (m : ℝ) :
    ∀ (k : ℕ) (r h : ℝ),
      cmForwardDiff (fun x => Real.exp (-m * x)) k r h
        = Real.exp (-m * r)
          * (1 - Real.exp (-m * h)) ^ k := by
  intro k
  induction k with
  | zero => intro r h; simp [cmForwardDiff_zero]
  | succ k ih =>
      intro r h
      rw [cmForwardDiff_succ, ih, ih, pow_succ]
      have hexp : Real.exp (-m * (r + h))
          = Real.exp (-m * r) * Real.exp (-m * h) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      ring

theorem completelyMonotone_exp {m : ℝ} (hm : 0 ≤ m) :
    CompletelyMonotone (fun x => Real.exp (-m * x)) := by
  intro k r h hr hh
  rw [cmForwardDiff_exp]
  apply mul_nonneg (Real.exp_nonneg _)
  apply pow_nonneg
  have hexp : Real.exp (-m * h) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have := mul_nonneg hm hh
    linarith
  linarith

/-- **Kill.** Negative mass is not completely monotone:
the first forward difference at `r = 0, h = 1` is
negative. -/
theorem not_completelyMonotone_exp_neg {m : ℝ}
    (hm : m < 0) :
    ¬ CompletelyMonotone (fun x => Real.exp (-m * x)) := by
  intro hcm
  have h1 := hcm 1 (r := 0) (h := 1) le_rfl zero_le_one
  rw [cmForwardDiff_exp] at h1
  simp only [pow_one] at h1
  have hexp : 1 < Real.exp (-m * 1) := by
    rw [← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    simp
    linarith
  have : Real.exp (-m * (0 : ℝ))
      * (1 - Real.exp (-m * 1)) < 0 := by
    apply mul_neg_of_pos_of_neg (Real.exp_pos _)
    linarith
  linarith

theorem completelyMonotone_const {c : ℝ} (hc : 0 ≤ c) :
    CompletelyMonotone (fun _ => c) := by
  intro k r h hr hh
  rw [cmForwardDiff_const]
  split
  · exact hc
  · exact le_rfl

/-- **Kill.** A negative constant is not completely
monotone, already at order zero. -/
theorem not_completelyMonotone_const_neg {c : ℝ}
    (hc : c < 0) :
    ¬ CompletelyMonotone (fun _ => c) := by
  intro hcm
  have h0 := hcm 0 (r := 0) (h := 0) le_rfl le_rfl
  rw [cmForwardDiff_zero] at h0
  linarith

/-! ## Structure of the completely monotone class -/

theorem CompletelyMonotone.nonneg {g : ℝ → ℝ}
    (hg : CompletelyMonotone g) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ g r := by
  have := hg 0 (r := r) (h := 0) hr le_rfl
  rwa [cmForwardDiff_zero] at this

theorem CompletelyMonotone.antitone {g : ℝ → ℝ}
    (hg : CompletelyMonotone g) {r s : ℝ}
    (hr : 0 ≤ r) (hrs : r ≤ s) : g s ≤ g r := by
  have h1 := hg 1 (r := r) (h := s - r) hr (by linarith)
  rw [cmForwardDiff_succ, cmForwardDiff_zero,
    cmForwardDiff_zero] at h1
  have : r + (s - r) = s := by ring
  rw [this] at h1
  linarith

theorem CompletelyMonotone.diff_le {g : ℝ → ℝ}
    (hg : CompletelyMonotone g) :
    ∀ (k : ℕ) {r h : ℝ}, 0 ≤ r → 0 ≤ h →
      cmForwardDiff g k r h ≤ g r := by
  intro k
  induction k with
  | zero =>
      intro r h hr hh
      rw [cmForwardDiff_zero]
  | succ k ih =>
      intro r h hr hh
      rw [cmForwardDiff_succ]
      have hnn := hg k (r := r + h) (h := h)
        (by linarith) hh
      have hle := ih hr hh
      linarith

theorem CompletelyMonotone.add {g f : ℝ → ℝ}
    (hg : CompletelyMonotone g)
    (hf : CompletelyMonotone f) :
    CompletelyMonotone (fun x => g x + f x) := by
  intro k r h hr hh
  rw [cmForwardDiff_add]
  exact add_nonneg (hg k hr hh) (hf k hr hh)

theorem CompletelyMonotone.smul {c : ℝ} (hc : 0 ≤ c)
    {g : ℝ → ℝ} (hg : CompletelyMonotone g) :
    CompletelyMonotone (fun x => c * g x) := by
  intro k r h hr hh
  rw [cmForwardDiff_smul]
  exact mul_nonneg hc (hg k hr hh)

theorem cmForwardDiff_shift (g : ℝ → ℝ) (a : ℝ) :
    ∀ (k : ℕ) (r h : ℝ),
      cmForwardDiff (fun x => g (x + a)) k r h
        = cmForwardDiff g k (r + a) h := by
  intro k
  induction k with
  | zero => intro r h; rfl
  | succ k ih =>
      intro r h
      rw [cmForwardDiff_succ, cmForwardDiff_succ, ih, ih]
      congr 2
      ring

theorem CompletelyMonotone.shift {g : ℝ → ℝ}
    (hg : CompletelyMonotone g) {a : ℝ} (ha : 0 ≤ a) :
    CompletelyMonotone (fun x => g (x + a)) := by
  intro k r h hr hh
  rw [cmForwardDiff_shift]
  exact hg k (by linarith) hh

theorem cmForwardDiff_scale (g : ℝ → ℝ) (c : ℝ) :
    ∀ (k : ℕ) (r h : ℝ),
      cmForwardDiff (fun x => g (c * x)) k r h
        = cmForwardDiff g k (c * r) (c * h) := by
  intro k
  induction k with
  | zero => intro r h; rfl
  | succ k ih =>
      intro r h
      rw [cmForwardDiff_succ, cmForwardDiff_succ, ih, ih]
      congr 2
      ring

theorem CompletelyMonotone.scale {g : ℝ → ℝ}
    (hg : CompletelyMonotone g) {c : ℝ} (hc : 0 ≤ c) :
    CompletelyMonotone (fun x => g (c * x)) := by
  intro k r h hr hh
  rw [cmForwardDiff_scale]
  exact hg k (mul_nonneg hc hr) (mul_nonneg hc hh)

/-- The completely monotone class is closed under
pointwise limits. -/
theorem completelyMonotone_of_tendsto {g : ℕ → ℝ → ℝ}
    {f : ℝ → ℝ} (hg : ∀ n, CompletelyMonotone (g n))
    (hlim : ∀ x, Tendsto (fun n => g n x) atTop
      (nhds (f x))) :
    CompletelyMonotone f := by
  have hdiff : ∀ (k : ℕ) (r h : ℝ),
      Tendsto (fun n => cmForwardDiff (g n) k r h) atTop
        (nhds (cmForwardDiff f k r h)) := by
    intro k
    induction k with
    | zero =>
        intro r h
        simpa [cmForwardDiff_zero] using hlim r
    | succ k ih =>
        intro r h
        have := (ih r h).sub (ih (r + h) h)
        simpa [cmForwardDiff_succ] using this
  intro k r h hr hh
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    (hdiff k r h)
    (Filter.Eventually.of_forall
      fun n => hg n k hr hh)

/-! ## Necessity: represented numerators are CM -/

theorem klMeasureLaplace_cmForwardDiff_eq
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ m ∂μ, 0 ≤ m) :
    ∀ (k : ℕ) {r h : ℝ}, 0 ≤ r → 0 ≤ h →
      cmForwardDiff (klMeasureLaplace μ) k r h
        = klForwardDiff μ r h k := by
  intro k
  induction k with
  | zero =>
      intro r h hr hh
      rw [cmForwardDiff_zero, klForwardDiff_zero]
  | succ k ih =>
      intro r h hr hh
      rw [cmForwardDiff_succ, ih hr hh,
        ih (by linarith) hh,
        klForwardDiff_succ hμ hr hh]

theorem completelyMonotone_klMeasureLaplace
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ m ∂μ, 0 ≤ m) :
    CompletelyMonotone (klMeasureLaplace μ) := by
  intro k r h hr hh
  rw [klMeasureLaplace_cmForwardDiff_eq hμ k hr hh]
  exact klForwardDiff_nonneg hμ hh k

/-! ## Sufficiency: atomic spectral measures -/

/-- Weighted Dirac spectral measure of a countable
exponential series. -/
noncomputable def klAtomicMeasure (w m : ℕ → ℝ) :
    Measure ℝ :=
  Measure.sum fun n =>
    ENNReal.ofReal (w n) • Measure.dirac (m n)

theorem klAtomicMeasure_laplace {w m : ℕ → ℝ}
    (hw : ∀ n, 0 ≤ w n) (r : ℝ) :
    klMeasureLaplace (klAtomicMeasure w m) r
      = ∑' n, w n * Real.exp (-m n * r) := by
  unfold klMeasureLaplace klAtomicMeasure
  rw [integral_sum_dirac
    (fun n => ENNReal.ofReal_ne_top)]
  apply tsum_congr
  intro n
  simp [ENNReal.toReal_ofReal (hw n), smul_eq_mul]

theorem klAtomicMeasure_ae_nonneg {w m : ℕ → ℝ}
    (hm : ∀ n, 0 ≤ m n) :
    ∀ᵐ x ∂(klAtomicMeasure w m), 0 ≤ x := by
  unfold klAtomicMeasure
  exact Measure.ae_sum_iff.mpr fun n =>
    Measure.ae_smul_measure
      ((ae_dirac_iff measurableSet_Ici).mpr (hm n)) _

theorem klAtomicMeasure_univ {w m : ℕ → ℝ} :
    klAtomicMeasure w m Set.univ
      = ∑' n, ENNReal.ofReal (w n) := by
  unfold klAtomicMeasure
  rw [Measure.sum_apply _ MeasurableSet.univ]
  apply tsum_congr
  intro n
  simp

/-- **Bernstein sufficiency, countable seat.** Every
summable nonnegative exponential series is the Laplace
numerator of an explicit finite positive spectral measure
supported on nonnegative masses, of total mass `∑' w`. -/
theorem bernstein_sufficiency_countable {w m : ℕ → ℝ}
    (hw : ∀ n, 0 ≤ w n) (hm : ∀ n, 0 ≤ m n)
    (hsum : Summable w) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ
      ∧ (∀ᵐ x ∂μ, 0 ≤ x)
      ∧ (μ Set.univ).toReal = ∑' n, w n
      ∧ ∀ r : ℝ, klMeasureLaplace μ r
          = ∑' n, w n * Real.exp (-m n * r) := by
  refine ⟨klAtomicMeasure w m, ⟨?_⟩,
    klAtomicMeasure_ae_nonneg hm, ?_,
    fun r => klAtomicMeasure_laplace hw r⟩
  · rw [klAtomicMeasure_univ]
    exact hsum.tsum_ofReal_lt_top
  · rw [klAtomicMeasure_univ,
      ENNReal.tsum_toReal_eq
        (fun n => ENNReal.ofReal_ne_top)]
    apply tsum_congr
    intro n
    exact ENNReal.toReal_ofReal (hw n)

/-- **Bernstein sufficiency, finite seat.** Every finite
nonnegative exponential sum is the Laplace numerator of
an explicit finite positive spectral measure supported on
nonnegative masses. -/
theorem bernstein_sufficiency_finite {N : ℕ}
    {w m : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hm : ∀ n, 0 ≤ m n)
    (hfin : ∀ n, N ≤ n → w n = 0) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ
      ∧ (∀ᵐ x ∂μ, 0 ≤ x)
      ∧ ∀ r : ℝ, klMeasureLaplace μ r
          = ∑ i ∈ Finset.range N,
              w i * Real.exp (-m i * r) := by
  have hsum : Summable w :=
    summable_of_ne_finset_zero
      (s := Finset.range N)
      (fun n hn => hfin n
        (Nat.le_of_not_lt
          (fun hlt => hn (Finset.mem_range.mpr hlt))))
  obtain ⟨μ, hfinμ, hae, -, hlap⟩ :=
    bernstein_sufficiency_countable hw hm hsum
  refine ⟨μ, hfinμ, hae, fun r => ?_⟩
  rw [hlap r]
  exact tsum_eq_sum
    (fun n hn => by
      rw [hfin n (Nat.le_of_not_lt
        (fun hlt => hn (Finset.mem_range.mpr hlt)))]
      simp)

theorem completelyMonotone_finite_exp_sum {N : ℕ}
    {w m : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hm : ∀ n, 0 ≤ m n)
    (hfin : ∀ n, N ≤ n → w n = 0) :
    CompletelyMonotone
      (fun r => ∑ i ∈ Finset.range N,
        w i * Real.exp (-m i * r)) := by
  obtain ⟨μ, hfinμ, hae, hlap⟩ :=
    bernstein_sufficiency_finite hw hm hfin
  have hfun : (fun r => ∑ i ∈ Finset.range N,
        w i * Real.exp (-m i * r))
      = klMeasureLaplace μ :=
    funext fun r => (hlap r).symm
  rw [hfun]
  exact completelyMonotone_klMeasureLaplace hae

theorem completelyMonotone_countable_exp_series
    {w m : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hm : ∀ n, 0 ≤ m n) (hsum : Summable w) :
    CompletelyMonotone
      (fun r => ∑' n, w n * Real.exp (-m n * r)) := by
  obtain ⟨μ, hfinμ, hae, -, hlap⟩ :=
    bernstein_sufficiency_countable hw hm hsum
  have hfun : (fun r => ∑' n, w n * Real.exp (-m n * r))
      = klMeasureLaplace μ :=
    funext fun r => (hlap r).symm
  rw [hfun]
  exact completelyMonotone_klMeasureLaplace hae

/-! ## Bernstein approximant weights -/

/-- Bernstein approximant weight
`w_{N,k} = C(N,k) D^{N-k}g(k)` at unit step. -/
noncomputable def bernsteinWeight (g : ℝ → ℝ)
    (N k : ℕ) : ℝ :=
  (N.choose k : ℝ)
    * cmForwardDiff g (N - k) (k : ℝ) 1

theorem bernsteinWeight_nonneg {g : ℝ → ℝ}
    (hg : CompletelyMonotone g) (N k : ℕ) :
    0 ≤ bernsteinWeight g N k := by
  unfold bernsteinWeight
  apply mul_nonneg (by positivity)
  exact hg (N - k) (by positivity) zero_le_one

/-- Mass conservation of the Bernstein approximants:
the weights at level `N` sum to `g(0)` exactly, for
arbitrary `g` (complete monotonicity is only needed for
nonnegativity). -/
theorem sum_bernsteinWeight (g : ℝ → ℝ) :
    ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1),
        bernsteinWeight g N k = g 0 := by
  intro N
  induction N with
  | zero =>
      simp [bernsteinWeight, cmForwardDiff_zero]
  | succ N ih =>
      -- Pascal split of the level-(N+1) weights.
      have hterm : ∀ k : ℕ, k ≤ N + 1 →
          bernsteinWeight g (N + 1) k
            = (if k ≤ N then
                (N.choose k : ℝ)
                  * cmForwardDiff g (N + 1 - k) (k : ℝ) 1
               else 0)
              + (if 1 ≤ k then
                (N.choose (k - 1) : ℝ)
                  * cmForwardDiff g (N + 1 - k) (k : ℝ) 1
               else 0) := by
        intro k hk
        unfold bernsteinWeight
        rcases Nat.eq_zero_or_pos k with rfl | hk1
        · simp [Nat.choose]
        · by_cases hkN : k ≤ N
          · rw [ite_eq_left hkN, ite_eq_left (by omega : 1 ≤ k)]
            have hchoose : ((N + 1).choose k : ℝ)
                = (N.choose k : ℝ)
                  + (N.choose (k - 1) : ℝ) := by
              have hpascal := Nat.choose_succ_succ
                N (k - 1)
              rw [show (k - 1).succ = k from
                Nat.succ_pred_eq_of_pos hk1] at hpascal
              rw [add_comm] at hpascal
              exact_mod_cast hpascal
            rw [hchoose]
            ring
          · have hk' : k = N + 1 := by omega
            subst hk'
            simp [Nat.choose_self]
      rw [Finset.sum_congr rfl
        (fun k hk => hterm k
          (Nat.le_of_lt_succ (Finset.mem_range.mp hk))),
        Finset.sum_add_distrib]
      -- First part: level-N weights minus shifted terms.
      have hfirst : ∑ k ∈ Finset.range (N + 2),
            (if k ≤ N then
              (N.choose k : ℝ)
                * cmForwardDiff g (N + 1 - k) (k : ℝ) 1
             else 0)
          = g 0 - ∑ k ∈ Finset.range (N + 1),
              (N.choose k : ℝ)
                * cmForwardDiff g (N - k) ((k : ℝ) + 1) 1 := by
        rw [Finset.sum_range_succ]
        simp only [show ¬ (N + 1 ≤ N) from by omega,
          ite_false, add_zero]
        have hsplit : ∀ k ∈ Finset.range (N + 1),
            (if k ≤ N then
              (N.choose k : ℝ)
                * cmForwardDiff g (N + 1 - k) (k : ℝ) 1
             else 0)
            = bernsteinWeight g N k
              - (N.choose k : ℝ)
                * cmForwardDiff g (N - k) ((k : ℝ) + 1) 1 := by
          intro k hk
          have hkN : k ≤ N :=
            Nat.le_of_lt_succ (Finset.mem_range.mp hk)
          rw [ite_eq_left hkN]
          unfold bernsteinWeight
          have hdiff : cmForwardDiff g (N + 1 - k)
                (k : ℝ) 1
              = cmForwardDiff g (N - k) (k : ℝ) 1
                - cmForwardDiff g (N - k) ((k : ℝ) + 1) 1 := by
            have h1 : N + 1 - k = (N - k) + 1 := by omega
            rw [h1, cmForwardDiff_succ]
          rw [hdiff]
          ring
        rw [Finset.sum_congr rfl hsplit,
          Finset.sum_sub_distrib, ih]
      -- Second part: reindex to the shifted terms.
      have hsecond : ∑ k ∈ Finset.range (N + 2),
            (if 1 ≤ k then
              (N.choose (k - 1) : ℝ)
                * cmForwardDiff g (N + 1 - k) (k : ℝ) 1
             else 0)
          = ∑ k ∈ Finset.range (N + 1),
              (N.choose k : ℝ)
                * cmForwardDiff g (N - k) ((k : ℝ) + 1) 1 := by
        rw [Finset.sum_range_succ']
        simp only [show ¬ (1 ≤ 0) from by omega,
          ite_false, add_zero]
        apply Finset.sum_congr rfl
        intro k hk
        have hkN : k ≤ N :=
          Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        rw [ite_eq_left (by omega : 1 ≤ k + 1)]
        have h1 : N + 1 - (k + 1) = N - k := by omega
        have h2 : k + 1 - 1 = k := by omega
        rw [h1, h2]
        push_cast
        ring_nf
      rw [hfirst, hsecond]
      ring

/-! ## Kills -/

/-- **Kill.** A completely monotone function vanishing at
the origin vanishes on `[0, ∞)`: there is no nonzero
represented numerator of total mass zero. -/
theorem CompletelyMonotone.eq_zero_of_zero_eq_zero
    {g : ℝ → ℝ} (hg : CompletelyMonotone g)
    (h0 : g 0 = 0) {r : ℝ} (hr : 0 ≤ r) : g r = 0 := by
  have hnn := hg.nonneg hr
  have hle := hg.antitone le_rfl hr
  rw [h0] at hle
  linarith

/-- **Kill.** A completely monotone function vanishing at
some `r ≥ 0` vanishes at every larger argument. -/
theorem CompletelyMonotone.eq_zero_of_eq_zero
    {g : ℝ → ℝ} (hg : CompletelyMonotone g)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s)
    (h0 : g r = 0) : g s = 0 := by
  have hnn := hg.nonneg (le_trans hr hrs)
  have hle := hg.antitone hr hrs
  rw [h0] at hle
  linarith

/-! ## The sufficiency seat, assembled -/

/-- The Bernstein sufficiency seat on one face: finite
and countable nonnegative exponential series are
represented by explicit finite positive spectral measures
supported on nonnegative masses (hence completely
monotone, with ledger-351 profiles), represented
numerators are completely monotone, and the Bernstein
approximant weights of a completely monotone function are
nonnegative with exact mass conservation. Full Bernstein
weak-limit extraction is not claimed. -/
theorem bernstein_sufficiency_seat :
    (∀ {N : ℕ} {w m : ℕ → ℝ}, (∀ n, 0 ≤ w n) →
      (∀ n, 0 ≤ m n) → (∀ n, N ≤ n → w n = 0) →
      ∃ μ : Measure ℝ, IsFiniteMeasure μ
        ∧ (∀ᵐ x ∂μ, 0 ≤ x)
        ∧ ∀ r : ℝ, klMeasureLaplace μ r
            = ∑ i ∈ Finset.range N,
                w i * Real.exp (-m i * r))
    ∧ (∀ {w m : ℕ → ℝ}, (∀ n, 0 ≤ w n) →
      (∀ n, 0 ≤ m n) → Summable w →
      ∃ μ : Measure ℝ, IsFiniteMeasure μ
        ∧ (∀ᵐ x ∂μ, 0 ≤ x)
        ∧ (μ Set.univ).toReal = ∑' n, w n
        ∧ ∀ r : ℝ, klMeasureLaplace μ r
            = ∑' n, w n * Real.exp (-m n * r))
    ∧ (∀ {μ : Measure ℝ} [IsFiniteMeasure μ],
      (∀ᵐ x ∂μ, 0 ≤ x) →
      CompletelyMonotone (klMeasureLaplace μ))
    ∧ (∀ {g : ℝ → ℝ}, CompletelyMonotone g →
      ∀ N : ℕ, (∀ k, 0 ≤ bernsteinWeight g N k)
        ∧ ∑ k ∈ Finset.range (N + 1),
            bernsteinWeight g N k = g 0) :=
  ⟨fun hw hm hfin =>
      bernstein_sufficiency_finite hw hm hfin,
    fun hw hm hsum =>
      bernstein_sufficiency_countable hw hm hsum,
    fun hμ => completelyMonotone_klMeasureLaplace hμ,
    fun hg N => ⟨fun k => bernsteinWeight_nonneg hg N k,
      sum_bernsteinWeight _ N⟩⟩

end ThetLogos
