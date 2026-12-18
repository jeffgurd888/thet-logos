import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# ThetLogos.ConcreteThermoPressureSeatPin

**Concrete thermodynamic pressure: convergence proved for
two concrete finite-range models — and nothing else.**

Census at lane start (parent-supplied): 22,686 strict /
1,053 modules. **Grade: NO CLAIM · dials 1/4, move 0.**
Zero sorry. No root / fence / commit / push from this lane;
parent integration owns any census update.

## Model 1: zero coupling (independent sites)

Sites do not interact at all. Adding one site with
single-site weights `u, v > 0` multiplies the partition
function by the single-site partition function `u + v`:

`zeroPartition u v 0 = 1`,
`zeroPartition u v (n+1) = (u + v) * zeroPartition u v n`,

hence `zeroPartition u v n = (u + v) ^ n` exactly, and the
finite-volume pressure `(log Z n) / n` is **exactly**
`log (u + v)` at every `n ≥ 1` — convergence is not an
asymptotic hope here, the sequence is constant. Concrete
instance `u = v = 1`: `Z n = 2 ^ n`, pressure `log 2`.

## Model 2: finite-range (nearest-neighbour) 1D Ising

The concrete ferromagnetic bond on two spin states:
aligned bonds have weight `2`, anti-aligned bonds weight
`1` — i.e. bond energies `E(s,t) = -log 2` if `s = t`,
`E(s,t) = 0` if `s ≠ t`, and transfer weights
`T s t = exp (-E(s,t))`. The transfer matrix is the
concrete positive symmetric matrix

`T = !![2, 1; 1, 2]`.

* *Perron data, proved directly:* `T *ᵥ ![1, 1] = 3 • ![1, 1]`
  and `T *ᵥ ![1, -1] = 1 • ![1, -1]`; every eigenvalue of
  `T` is `3` or `1` (explicit `2 × 2` elimination), and an
  eigenvalue with a strictly positive eigenvector is
  forced to be the Perron eigenvalue `3`. So `3` is the
  Perron eigenvalue, with strictly positive eigenvector
  `![1, 1]`, strictly dominating the only other
  eigenvalue `1`.
* *Powers, closed form:*
  `T ^ n = !![(3^n+1)/2, (3^n-1)/2; (3^n-1)/2, (3^n+1)/2]`
  by induction.
* *Periodic chain:* `Z n = tr (T ^ n) = 3 ^ n + 1`
  exactly, and the pressure converges:
  `(log (3^n + 1)) / n → log 3 = log (Perron eigenvalue)`,
  by the squeeze `0 ≤ log (1 + 3^{-n}) ≤ 3^{-n}`.
* *Open chain:* the sum of all entries of `T ^ n` is
  `2 * 3 ^ n` exactly (the all-ones vector is the Perron
  eigenvector), and its pressure also converges to
  `log 3`. Boundary conditions change the finite-volume
  partition function and do not change the limiting
  pressure, at this concrete seat.

## Kills, at full volume

* *Finite volume is not the limit:* at every `n ≥ 1` the
  periodic pressure is **strictly larger** than `log 3`
  (`3^n + 1 > 3^n`); equality holds only in the limit.
* *The subdominant eigenvalue does not control the
  pressure:* the eigenvalue `1` would give pressure
  `log 1 = 0 ≠ log 3`.
* *Pressure is not model-independent:* the zero-coupling
  model above has limiting pressure `log 2 ≠ log 3`, so
  the statement "every positive partition sequence has
  pressure tending to `log 3`" is **false**, proved with
  that concrete countermodel. In particular the 1D Ising
  value `log 3` proved here is a property of this matrix,
  not of local models in general.

## Frontier / not claimed

**2D is NOT claimed:** no two-dimensional Ising model, no
square-lattice transfer matrix, no Onsager pressure, no
critical temperature or phase transition in any dimension
is constructed or asserted anywhere in this file. Also
not claimed: pressure convergence for general couplings
`J, h, β` (only the concrete weights `2, 1` above),
general finite-range interactions beyond nearest
neighbour, infinite-range or mean-field models, limiting
Gibbs states / DLR, thermodynamic limits of any other
model, continuum limits, Yang–Mills, Clay. Two concrete
models, their exact partition functions, one Perron
eigenvalue, two pressure limits, three kills — that is
the whole face.
-/

open Filter Topology Matrix

namespace ThetLogos

/-! ## Finite-volume pressure, for any partition sequence -/

/-- Finite-volume pressure of a partition sequence:
`(log Z n) / n`. -/
noncomputable def fvPressure (Z : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.log (Z n) / n

theorem fvPressure_apply (Z : ℕ → ℝ) (n : ℕ) :
    fvPressure Z n = Real.log (Z n) / n :=
  rfl

/-! ## Model 1: zero coupling -/

/-- Zero-coupling partition function, built site by site:
each added independent site multiplies by the
single-site partition function `u + v`. -/
def zeroPartition (u v : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (u + v) * zeroPartition u v n

theorem zeroPartition_zero (u v : ℝ) :
    zeroPartition u v 0 = 1 :=
  rfl

theorem zeroPartition_succ (u v : ℝ) (n : ℕ) :
    zeroPartition u v (n + 1) = (u + v) * zeroPartition u v n :=
  rfl

/-- Closed form: `Z n = (u + v) ^ n` exactly. -/
theorem zeroPartition_eq_pow (u v : ℝ) (n : ℕ) :
    zeroPartition u v n = (u + v) ^ n := by
  induction n with
  | zero => simp [zeroPartition_zero]
  | succ k ih =>
    rw [zeroPartition_succ, ih, pow_succ]
    ring

theorem zeroPartition_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (n : ℕ) : 0 < zeroPartition u v n := by
  rw [zeroPartition_eq_pow]
  positivity

/-- Zero-coupling pressure is *exactly* `log (u + v)` at
every positive volume — the sequence is constant. -/
theorem zeroPressure_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    {n : ℕ} (hn : n ≠ 0) :
    fvPressure (zeroPartition u v) n = Real.log (u + v) := by
  rw [fvPressure_apply, zeroPartition_eq_pow, Real.log_pow]
  field_simp

/-- **Zero-coupling pressure convergence.** The pressure
of the independent-site model converges to
`log (u + v)`. -/
theorem zeroPressure_tendsto {u v : ℝ} (hu : 0 < u)
    (hv : 0 < v) :
    Tendsto (fvPressure (zeroPartition u v)) atTop
      (nhds (Real.log (u + v))) := by
  apply Tendsto.congr' _ tendsto_const_nhds
  exact eventually_atTop.mpr ⟨1, fun n hn =>
    (zeroPressure_eq hu hv (by omega : n ≠ 0)).symm⟩

/-- Concrete instance: weights `1, 1` give `Z n = 2 ^ n`. -/
theorem zeroPartition_one_one (n : ℕ) :
    zeroPartition 1 1 n = 2 ^ n := by
  rw [zeroPartition_eq_pow]
  norm_num

/-- Concrete instance: the pressure is `log 2` at every
positive volume, hence converges to `log 2`. -/
theorem zeroPressure_one_one_tendsto :
    Tendsto (fvPressure (zeroPartition 1 1)) atTop
      (nhds (Real.log 2)) := by
  have h := zeroPressure_tendsto (u := 1) (v := 1)
    one_pos one_pos
  norm_num at h
  exact h

/-! ## Model 2: the concrete 1D Ising transfer matrix -/

/-- Bond weight of the concrete 1D Ising seat: `2` for
aligned states, `1` for anti-aligned states. This is
`exp (-E(s,t))` for the bond energy `E = -log 2` on
aligned bonds and `E = 0` on anti-aligned bonds. -/
def isingBondWeight (s t : Fin 2) : ℝ :=
  if s = t then 2 else 1

theorem isingBondWeight_self (s : Fin 2) :
    isingBondWeight s s = 2 :=
  if_pos rfl

theorem isingBondWeight_ne {s t : Fin 2} (h : s ≠ t) :
    isingBondWeight s t = 1 :=
  if_neg h

theorem isingBondWeight_pos (s t : Fin 2) :
    0 < isingBondWeight s t := by
  unfold isingBondWeight
  split <;> norm_num

/-- The concrete nearest-neighbour Ising transfer
matrix `T = !![2, 1; 1, 2]`. -/
def isingT : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2, 1; 1, 2]

theorem isingT_apply (s t : Fin 2) :
    isingT s t = isingBondWeight s t := by
  fin_cases s <;> fin_cases t <;>
    simp [isingT, isingBondWeight]

theorem isingT_symm : isingTᵀ = isingT := by
  ext s t
  fin_cases s <;> fin_cases t <;> simp [isingT]

/-! ### Perron data -/

/-- The all-ones vector is an eigenvector with
eigenvalue `3`. -/
theorem isingT_mulVec_one :
    isingT *ᵥ ![1, 1] = (3 : ℝ) • ![1, 1] := by
  ext i
  fin_cases i <;> simp [isingT, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two] <;> norm_num

/-- The alternating vector is an eigenvector with
eigenvalue `1`. -/
theorem isingT_mulVec_alternating :
    isingT *ᵥ ![1, -1] = (1 : ℝ) • ![1, -1] := by
  ext i
  fin_cases i <;> simp [isingT, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two] <;> norm_num

/-- Powers preserve the Perron eigenvector:
`T ^ n *ᵥ ![1, 1] = 3 ^ n • ![1, 1]`. -/
theorem isingT_pow_mulVec_one (n : ℕ) :
    (isingT ^ n) *ᵥ ![1, 1] = (3 : ℝ) ^ n • ![1, 1] := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih,
      Matrix.mulVec_smul, isingT_mulVec_one, smul_smul]
    congr 1

/-- **Eigenvalue classification (`2 × 2` elimination).**
Every eigenvalue of the concrete transfer matrix is
`3` or `1`. -/
theorem isingT_eigenvalue_eq_three_or_one {μ : ℝ}
    {x : Fin 2 → ℝ} (hx : x ≠ 0)
    (h : isingT *ᵥ x = μ • x) : μ = 3 ∨ μ = 1 := by
  have h0 : 2 * x 0 + x 1 = μ * x 0 := by
    have := congrFun h 0
    simpa [isingT, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] using this
  have h1 : x 0 + 2 * x 1 = μ * x 1 := by
    have := congrFun h 1
    simpa [isingT, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] using this
  have hsum : (μ - 3) * (x 0 + x 1) = 0 := by linarith
  have hdiff : (μ - 1) * (x 0 - x 1) = 0 := by linarith
  rcases mul_eq_zero.mp hsum with hs | hs
  · exact Or.inl (by linarith)
  · rcases mul_eq_zero.mp hdiff with hd | hd
    · exact Or.inr (by linarith)
    · exfalso
      apply hx
      funext i
      fin_cases i <;> simp_all <;> linarith

/-- **Perron uniqueness at this seat:** an eigenvalue
carrying a strictly positive eigenvector is `3`. Hence
`3`, with positive eigenvector `![1, 1]`, is *the*
Perron eigenvalue of `T`. -/
theorem isingT_eigenvalue_of_pos_eigenvector {μ : ℝ}
    {x : Fin 2 → ℝ} (hx : ∀ i, 0 < x i)
    (h : isingT *ᵥ x = μ • x) : μ = 3 := by
  have hx0 : x ≠ 0 := by
    intro hzero
    have := hx 0
    rw [hzero] at this
    simp at this
  rcases isingT_eigenvalue_eq_three_or_one hx0 h with h3 | h1
  · exact h3
  · exfalso
    have h0 : 2 * x 0 + x 1 = μ * x 0 := by
      have := congrFun h 0
      simpa [isingT, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] using this
    rw [h1] at h0
    have hx1 := hx 1
    have hx0' := hx 0
    nlinarith

/-- The Perron eigenvalue strictly dominates the only
other eigenvalue: `1 < 3`. -/
theorem isingT_subdominant_lt_perron : (1 : ℝ) < 3 := by
  norm_num

/-! ### Powers, partition functions, pressure -/

/-- **Closed form for the powers of `T`.** -/
theorem isingT_pow (n : ℕ) :
    isingT ^ n = !![(3 ^ n + 1) / 2, (3 ^ n - 1) / 2;
      (3 ^ n - 1) / 2, (3 ^ n + 1) / 2] := by
  induction n with
  | zero =>
    simp [isingT, Matrix.one_fin_two]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [isingT, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring

/-- Periodic-chain partition function: the trace of
`T ^ n`. -/
noncomputable def isingPeriodicZ (n : ℕ) : ℝ :=
  (isingT ^ n).trace

/-- `Z n = 3 ^ n + 1` exactly. -/
theorem isingPeriodicZ_eq (n : ℕ) :
    isingPeriodicZ n = 3 ^ n + 1 := by
  rw [isingPeriodicZ, isingT_pow]
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]

theorem isingPeriodicZ_pos (n : ℕ) : 0 < isingPeriodicZ n := by
  rw [isingPeriodicZ_eq]
  positivity

/-- Open-chain partition function: the sum of all
entries of `T ^ n` (free boundary conditions). -/
noncomputable def isingOpenZ (n : ℕ) : ℝ :=
  ∑ i, ∑ j, (isingT ^ n) i j

/-- `Z_open n = 2 * 3 ^ n` exactly, from the closed form
for `T ^ n`. -/
theorem isingOpenZ_eq (n : ℕ) : isingOpenZ n = 2 * 3 ^ n := by
  rw [isingOpenZ, isingT_pow]
  simp [Fin.sum_univ_two]
  ring

theorem isingOpenZ_pos (n : ℕ) : 0 < isingOpenZ n := by
  rw [isingOpenZ_eq]
  positivity

/-- The log-partition of the periodic chain splits as
`n * log 3 + log (1 + 3^{-n})`. -/
theorem isingPeriodicZ_log_eq (n : ℕ) :
    Real.log (isingPeriodicZ n)
      = n * Real.log 3 + Real.log (1 + ((3 : ℝ) ^ n)⁻¹) := by
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  rw [isingPeriodicZ_eq]
  have hfactor : (3 : ℝ) ^ n + 1
      = 3 ^ n * (1 + ((3 : ℝ) ^ n)⁻¹) := by
    field_simp
  rw [hfactor, Real.log_mul (ne_of_gt h3) (by positivity),
    Real.log_pow]

/-- The log-partition excess over `n * log 3` for the
periodic chain is `log (1 + 3^{-n})`, squeezed between
`0` and `3^{-n}`. -/
theorem periodic_log_excess_bounds (n : ℕ) :
    0 ≤ Real.log (isingPeriodicZ n) - n * Real.log 3
      ∧ Real.log (isingPeriodicZ n) - n * Real.log 3
        ≤ ((3 : ℝ) ^ n)⁻¹ := by
  have hlog := isingPeriodicZ_log_eq n
  constructor
  · rw [hlog]
    have : 0 ≤ Real.log (1 + ((3 : ℝ) ^ n)⁻¹) :=
      Real.log_nonneg (by
        have : (0:ℝ) ≤ ((3 : ℝ) ^ n)⁻¹ := by positivity
        linarith)
    linarith
  · rw [hlog]
    have hle : Real.log (1 + ((3 : ℝ) ^ n)⁻¹)
        ≤ ((3 : ℝ) ^ n)⁻¹ := by
      have h := Real.log_le_sub_one_of_pos
        (x := 1 + ((3 : ℝ) ^ n)⁻¹) (by positivity)
      linarith
    linarith

/-- **Periodic pressure convergence to the Perron
pressure.** `(log (3^n + 1)) / n → log 3`. -/
theorem isingPeriodicPressure_tendsto :
    Tendsto (fvPressure isingPeriodicZ) atTop
      (nhds (Real.log 3)) := by
  have hdiff : Tendsto
      (fun n => fvPressure isingPeriodicZ n - Real.log 3)
      atTop (nhds 0) := by
    apply squeeze_zero_norm' (a := fun n => (1 / 3 : ℝ) ^ n)
    · rw [eventually_atTop]
      refine ⟨1, fun n hn => ?_⟩
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      obtain ⟨hlo, hhi⟩ := periodic_log_excess_bounds n
      have hdiff_eq : fvPressure isingPeriodicZ n - Real.log 3
          = (Real.log (isingPeriodicZ n)
              - n * Real.log 3) / n := by
        rw [fvPressure_apply]
        field_simp
      rw [hdiff_eq, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0:ℝ) ≤
          (Real.log (isingPeriodicZ n) - n * Real.log 3) / n)]
      calc (Real.log (isingPeriodicZ n) - n * Real.log 3) / n
          ≤ ((3 : ℝ) ^ n)⁻¹ / n :=
            div_le_div_of_nonneg_right hhi hnpos.le
        _ ≤ ((3 : ℝ) ^ n)⁻¹ :=
            div_le_self (by positivity) hn1
        _ = (1 / 3 : ℝ) ^ n := by
            rw [one_div, inv_pow]
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num) (by norm_num)
  have h := hdiff.add_const (Real.log 3)
  simpa using h

/-- **Open-chain pressure convergence to the same Perron
pressure.** Boundary conditions move the finite-volume
partition function, not the limit. -/
theorem isingOpenPressure_tendsto :
    Tendsto (fvPressure isingOpenZ) atTop
      (nhds (Real.log 3)) := by
  have heq : ∀ n ≥ 1,
      fvPressure isingOpenZ n
        = Real.log 3 + Real.log 2 / n := by
    intro n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [fvPressure_apply, isingOpenZ_eq,
      Real.log_mul (by norm_num) (by positivity : (3:ℝ) ^ n ≠ 0),
      Real.log_pow]
    field_simp
    ring
  refine Tendsto.congr'
    (f₁ := fun n : ℕ => Real.log 3 + Real.log 2 / n) ?_ ?_
  · exact eventually_atTop.mpr ⟨1, fun n hn => (heq n hn).symm⟩
  · have hdiv : Tendsto (fun n : ℕ => Real.log 2 / n) atTop
        (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have h : Tendsto (fun n : ℕ => Real.log 3 + Real.log 2 / n)
        atTop (nhds (Real.log 3 + 0)) :=
      tendsto_const_nhds.add hdiv
    simpa using h

/-! ## Kills -/

/-- **Kill: finite-volume pressure is not the limit.**
At every `n ≥ 1` the periodic pressure is strictly
above `log 3`. -/
theorem isingPeriodicPressure_gt {n : ℕ} (hn : 1 ≤ n) :
    Real.log 3 < fvPressure isingPeriodicZ n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv : (0 : ℝ) < ((3 : ℝ) ^ n)⁻¹ := by positivity
  have hpos : 0 < Real.log (1 + ((3 : ℝ) ^ n)⁻¹) :=
    Real.log_pos (by linarith)
  rw [fvPressure_apply, isingPeriodicZ_log_eq,
    lt_div_iff₀ hnpos]
  calc Real.log 3 * n = n * Real.log 3
        + Real.log (1 + ((3 : ℝ) ^ n)⁻¹)
        - Real.log (1 + ((3 : ℝ) ^ n)⁻¹) := by ring
    _ < n * Real.log 3
        + Real.log (1 + ((3 : ℝ) ^ n)⁻¹) := by linarith

theorem isingPeriodicPressure_ne {n : ℕ} (hn : 1 ≤ n) :
    fvPressure isingPeriodicZ n ≠ Real.log 3 :=
  ne_of_gt (isingPeriodicPressure_gt hn)

/-- **Kill: the subdominant eigenvalue does not give
the pressure.** `log 1 = 0 ≠ log 3`. -/
theorem subdominant_pressure_ne_perron :
    Real.log (1 : ℝ) ≠ Real.log 3 := by
  rw [Real.log_one]
  have h : Real.log 2 < Real.log 3 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have h2 : (0:ℝ) < Real.log 2 :=
    Real.log_pos (by norm_num)
  positivity

/-- **Kill: pressure is not model-independent.** The
assertion that every positive partition sequence has
pressure tending to `log 3` is false: the concrete
zero-coupling sequence `2 ^ n` has pressure tending to
`log 2 ≠ log 3`. Hence the 1D Ising value proved above
does not transfer to other models — in particular no
2D pressure is claimed or implied by this file. -/
theorem pressure_not_model_independent :
    ¬ ∀ Z : ℕ → ℝ, (∀ n, 0 < Z n) →
      Tendsto (fvPressure Z) atTop (nhds (Real.log 3)) := by
  intro hall
  have hlim := hall (zeroPartition 1 1)
    (fun n => zeroPartition_pos one_pos one_pos n)
  have hlim2 := zeroPressure_one_one_tendsto
  have heq : Real.log 3 = Real.log 2 :=
    tendsto_nhds_unique hlim hlim2
  have hlt : Real.log 2 < Real.log 3 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-! ## The seat, assembled -/

/-- **Concrete thermo pressure seat, assembled.**
Zero-coupling pressure is exactly `log (u + v)` at every
volume and converges to it; the concrete nearest-
neighbour 1D Ising transfer matrix `!![2, 1; 1, 2]` has
Perron eigenvalue `3` with positive eigenvector
`![1, 1]`, its only other eigenvalue is `1`, its
periodic partition function is `3 ^ n + 1` and its open
partition function is `2 * 3 ^ n`, and both pressures
converge to `log 3`; while finite-volume pressure is
never equal to the limit, the subdominant eigenvalue
does not give the pressure, and pressure is not
model-independent. No 2D model is claimed. -/
theorem concreteThermoPressureSeat_assembled
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (∀ n : ℕ, n ≠ 0 →
        fvPressure (zeroPartition u v) n = Real.log (u + v))
      ∧ Tendsto (fvPressure (zeroPartition u v)) atTop
          (nhds (Real.log (u + v)))
      ∧ isingT *ᵥ ![1, 1] = (3 : ℝ) • ![1, 1]
      ∧ isingT *ᵥ ![1, -1] = (1 : ℝ) • ![1, -1]
      ∧ (∀ (μ : ℝ) (x : Fin 2 → ℝ), (∀ i, 0 < x i) →
          isingT *ᵥ x = μ • x → μ = 3)
      ∧ (∀ n : ℕ, isingPeriodicZ n = 3 ^ n + 1)
      ∧ (∀ n : ℕ, isingOpenZ n = 2 * 3 ^ n)
      ∧ Tendsto (fvPressure isingPeriodicZ) atTop
          (nhds (Real.log 3))
      ∧ Tendsto (fvPressure isingOpenZ) atTop
          (nhds (Real.log 3))
      ∧ (∀ n : ℕ, 1 ≤ n →
          Real.log 3 < fvPressure isingPeriodicZ n)
      ∧ Real.log (1 : ℝ) ≠ Real.log 3
      ∧ ¬ ∀ Z : ℕ → ℝ, (∀ n, 0 < Z n) →
          Tendsto (fvPressure Z) atTop (nhds (Real.log 3)) :=
  ⟨fun _ hn => zeroPressure_eq hu hv hn,
    zeroPressure_tendsto hu hv,
    isingT_mulVec_one,
    isingT_mulVec_alternating,
    fun _ _ hx h => isingT_eigenvalue_of_pos_eigenvector hx h,
    isingPeriodicZ_eq,
    isingOpenZ_eq,
    isingPeriodicPressure_tendsto,
    isingOpenPressure_tendsto,
    fun _ hn => isingPeriodicPressure_gt hn,
    subdominant_pressure_ne_perron,
    pressure_not_model_independent⟩

end ThetLogos
