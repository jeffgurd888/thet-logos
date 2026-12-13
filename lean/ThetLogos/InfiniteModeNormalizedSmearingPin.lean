import Mathlib.Tactic
import ThetLogos.InfiniteModeTwoPointLimitPin

/-!
# ThetLogos.InfiniteModeNormalizedSmearingPin — Rung 3a Brick 3

**Banked lane-grade; census unmoved 17,089 strict / 886 modules,
ledger 263. NO CLAIM, dials 1/4.** Not imported into
`ThetLogos.lean`; integration is a separate parent step.

Brick 3a-2 (`InfiniteModeTwoPointLimitPin`, cited) banked:
fixed-support two-point constant in the seat (scaling exponent 0),
exact `c²` scaling under real rescaling, and the obstruction that
the seat-growing uniform vector `(1,…,1)` at seat `e` has two-point
exactly `e`, hence no finite limit. This brick answers that
obstruction at the uniform seat only: the normalized growing-support
smearing `(1/√e) • (1,…,1)` (`e > 0`) has two-point exactly `1` at
every seat, hence converges to `1`, with a uniform bound `≤ 1`.
The exponent `-1/2` is forced, not chosen: for real `c` at seat
`e > 0`, `c²·e = 1 ↔ |c| = 1/√e`, and in general the scaled uniform
two-point tends to `(L : ℂ)` iff `cₑ²·e → L` in `ℝ`. Failed
closures retained: unnormalized (`c = 1`, cited) and any constant
nonzero scaling both diverge — exponent `0` does not close for
growing support.

**Fences / open:** MT-CONT-1 (forcedness of the tower family) and
MT-CONT-3 general uniform control over arbitrary seat-dependent
smearing remain open; MT-CONT-2 is discharged here only for the
uniform growing-support family and its real rescalings, not in
general. NOT a continuum distribution, NOT QFT, NOT Wightman,
no test-function space. Rung 3b PARK, not discharged.

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0.**
-/

namespace ThetLogos

open scoped InnerProductSpace
open Filter Topology

/-- **Scaled uniform two-point, exact** (declaration 1): real
rescaling `c` of the uniform vector at seat `e` has diagonal
two-point exactly `c²·e` (Brick 3a-2 `c²` law and uniform value
`e`, both cited). This is the formula every later declaration
reads. -/
theorem finiteField_twoPoint_uniform_scaled (c : ℝ) (e : ℕ) :
    ⟪fockVac e, finiteField ((c : ℂ) • (fun _ : Fin e => (1 : ℂ)))
        (finiteField ((c : ℂ) • (fun _ : Fin e => (1 : ℂ)))
          (fockVac e))⟫_ℂ
      = ((c ^ 2 * (e : ℝ) : ℝ) : ℂ) := by
  rw [finiteField_twoPoint_real_smul, finiteField_twoPoint_uniform]
  push_cast
  ring

/-- **Normalized growing-support two-point is exactly 1**
(declaration 2, headline): at every seat `e > 0`, the uniform
vector scaled by `1/√e` has diagonal two-point exactly `1` —
the `e` from growing support and the `(1/√e)² = 1/e` from the
scaling cancel exactly, with no remainder. -/
theorem finiteField_twoPoint_normalized_uniform_eq_one
    {e : ℕ} (he : 0 < e) :
    ⟪fockVac e,
        finiteField (((1 / Real.sqrt (e : ℝ) : ℝ) : ℂ)
            • (fun _ : Fin e => (1 : ℂ)))
          (finiteField (((1 / Real.sqrt (e : ℝ) : ℝ) : ℂ)
              • (fun _ : Fin e => (1 : ℂ)))
            (fockVac e))⟫_ℂ
      = 1 := by
  have heR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  have hreal : (1 / Real.sqrt (e : ℝ)) ^ 2 * (e : ℝ) = 1 := by
    rw [div_pow, one_pow, Real.sq_sqrt heR.le]
    exact one_div_mul_cancel (ne_of_gt heR)
  rw [finiteField_twoPoint_uniform_scaled, hreal]
  simp

/-- **Normalized two-point converges** (declaration 3): along
seats `n + 1` (so every seat is positive), the normalized
uniform two-point sequence is constant `1`, hence tends to `1`
— a finite, nonzero limit for growing support, in contrast to
the unnormalized divergence of Brick 3a-2. -/
theorem finiteField_twoPoint_normalized_uniform_tendsto :
    Tendsto (fun n : ℕ =>
        ⟪fockVac (n + 1),
          finiteField (((1 / Real.sqrt ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)
              • (fun _ : Fin (n + 1) => (1 : ℂ)))
            (finiteField (((1 / Real.sqrt ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)
                • (fun _ : Fin (n + 1) => (1 : ℂ)))
              (fockVac (n + 1)))⟫_ℂ)
      atTop (𝓝 1) := by
  have hconst : ∀ n : ℕ,
      ⟪fockVac (n + 1),
          finiteField (((1 / Real.sqrt ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)
              • (fun _ : Fin (n + 1) => (1 : ℂ)))
            (finiteField (((1 / Real.sqrt ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)
                • (fun _ : Fin (n + 1) => (1 : ℂ)))
              (fockVac (n + 1)))⟫_ℂ
        = 1 :=
    fun n => finiteField_twoPoint_normalized_uniform_eq_one
      (Nat.succ_pos n)
  simp only [hconst]
  exact tendsto_const_nhds

/-- **Scaling exponent `-1/2` is forced** (declaration 4): at
seat `e > 0`, a real scaling `c` gives unit two-point
(`c²·e = 1`, by declaration 1) iff `|c| = 1/√e`. The two signs
are the only freedom; the magnitude — hence the exponent — is
determined by the seat, not chosen. -/
theorem finiteField_twoPoint_uniform_scaling_eq_one_iff
    {e : ℕ} (he : 0 < e) (c : ℝ) :
    c ^ 2 * (e : ℝ) = 1 ↔ |c| = 1 / Real.sqrt (e : ℝ) := by
  have heR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  have hnorm : (1 / Real.sqrt (e : ℝ)) ^ 2 = 1 / (e : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt heR.le]
  constructor
  · intro h
    have hsq : c ^ 2 = (1 / Real.sqrt (e : ℝ)) ^ 2 := by
      rw [hnorm, ← h]
      field_simp
    have habs := (sq_eq_sq_iff_abs_eq_abs c _).mp hsq
    rwa [abs_of_nonneg (show (0 : ℝ) ≤ 1 / Real.sqrt (e : ℝ) by positivity)] at habs
  · intro h
    have hsq : c ^ 2 = (1 / Real.sqrt (e : ℝ)) ^ 2 :=
      (sq_eq_sq_iff_abs_eq_abs c _).mpr (by
        rw [h, abs_of_nonneg (show (0 : ℝ) ≤ 1 / Real.sqrt (e : ℝ) by positivity)])
    rw [hsq, hnorm]
    exact one_div_mul_cancel (ne_of_gt heR)

/-- **Limit characterization for rescaled uniform smearing**
(declaration 5): for any real scaling sequence `cₑ`, the scaled
uniform two-point tends to `(L : ℂ)` iff `cₑ²·e → L` in `ℝ`
(declaration 1 at every seat). So a finite nonzero limit holds
exactly when `cₑ²·e` stabilizes at a nonzero value — the
`1/√e` rate of declaration 4 is the unit case `L = 1`. -/
theorem finiteField_twoPoint_uniform_scaled_tendsto_iff
    (c : ℕ → ℝ) (L : ℝ) :
    Tendsto (fun e : ℕ =>
        ⟪fockVac e,
          finiteField ((c e : ℂ) • (fun _ : Fin e => (1 : ℂ)))
            (finiteField ((c e : ℂ) • (fun _ : Fin e => (1 : ℂ)))
              (fockVac e))⟫_ℂ)
      atTop (𝓝 (L : ℂ))
    ↔ Tendsto (fun e : ℕ => c e ^ 2 * (e : ℝ)) atTop (𝓝 L) := by
  simp only [finiteField_twoPoint_uniform_scaled]
  exact Filter.tendsto_ofReal_iff

/-- **Uniform bound for the normalized family** (declaration 6):
the normalized uniform two-point has norm `≤ 1` at every
positive seat (in fact `= 1`, declaration 2) — the normalized
family is uniformly controlled, unlike the unnormalized family
whose norm is the seat itself. General uniform control over
arbitrary smearing (MT-CONT-3) is not claimed. -/
theorem finiteField_twoPoint_normalized_uniform_norm_le_one :
    ∀ e : ℕ, 0 < e →
      ‖⟪fockVac e,
          finiteField (((1 / Real.sqrt (e : ℝ) : ℝ) : ℂ)
              • (fun _ : Fin e => (1 : ℂ)))
            (finiteField (((1 / Real.sqrt (e : ℝ) : ℝ) : ℂ)
                • (fun _ : Fin e => (1 : ℂ)))
              (fockVac e))⟫_ℂ‖ ≤ 1 := by
  intro e he
  rw [finiteField_twoPoint_normalized_uniform_eq_one he]
  simp

/-- **Failed closure: unnormalized growing support diverges**
(declaration 7, cited): with no scaling, the uniform two-point
has no finite limit (Brick 3a-2 obstruction, cited verbatim) —
normalization is load-bearing, not cosmetic. -/
theorem finiteField_twoPoint_unnormalized_uniform_no_limit
    (L : ℂ) :
    ¬ Tendsto (fun e : ℕ =>
        ⟪fockVac e, finiteField (fun _ : Fin e => (1 : ℂ))
            (finiteField (fun _ : Fin e => (1 : ℂ)) (fockVac e))⟫_ℂ)
      atTop (𝓝 L) :=
  finiteField_twoPoint_uniform_no_limit L

/-- **Failed closure: constant nonzero scaling diverges**
(declaration 8): exponent `0` fails for growing support at
every constant `c ≠ 0`, not only `c = 1` — the norm `c²·e`
(declaration 1) tends to `atTop`, so no finite limit exists.
Together with declaration 4 this pins `-1/2` between the
diverging constant scalings and the unit normalization. -/
theorem finiteField_twoPoint_uniform_const_scaled_no_limit
    {c : ℝ} (hc : c ≠ 0) (L : ℂ) :
    ¬ Tendsto (fun e : ℕ =>
        ⟪fockVac e,
          finiteField ((c : ℂ) • (fun _ : Fin e => (1 : ℂ)))
            (finiteField ((c : ℂ) • (fun _ : Fin e => (1 : ℂ)))
              (fockVac e))⟫_ℂ)
      atTop (𝓝 L) := by
  simp only [finiteField_twoPoint_uniform_scaled]
  intro hlim
  have hnorm := hlim.norm
  have heq : ∀ e : ℕ,
      ‖((c ^ 2 * (e : ℝ) : ℝ) : ℂ)‖ = c ^ 2 * (e : ℝ) := by
    intro e
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  simp only [heq] at hnorm
  have hpos : (0 : ℝ) < c ^ 2 :=
    lt_of_le_of_ne (by positivity) (Ne.symm (pow_ne_zero 2 hc))
  have htop : Tendsto (fun e : ℕ => c ^ 2 * (e : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hpos
  exact not_tendsto_atTop_of_tendsto_nhds hnorm htop

/-- **Ceiling card for Brick 3a-3** (declaration 9, definition,
no theorem): normalized uniform growing-support smearing has
two-point exactly `1` at every positive seat, converges to `1`,
is uniformly bounded by `1`, and the `-1/2` exponent is forced
(`c²·e = 1 ↔ |c| = 1/√e`; general limit iff `cₑ²·e → L`);
unnormalized and constant-nonzero scalings diverge. MT-CONT-1
and general MT-CONT-3 remain open; MT-CONT-2 discharged for the
uniform family only. NOT continuum, NOT QFT, NOT Wightman;
Rung 3b PARK. NO CLAIM; dials 1/4, move 0. -/
def InfiniteModeNormalizedSmearingCeiling : Prop := True

end ThetLogos
