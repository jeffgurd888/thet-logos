import ThetLogos.InteractingPermutationSymmetrySeatPin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Ledger 355 — measure realization
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledgers 349--354 named measure realization as frontier: the
interacting Schwartz Schwinger family is the algebraic
quartic-cumulant deformation of the free Gaussian family,
with two- and four-point cumulants only, and ledger 349
killed positivity of the truncated family at the single
witness `λ = -1`. This brick settles the frontier at the
one-test-function marginal seat, by a kill at full volume
for every nonzero connected four-point cumulant -- the
Marcinkiewicz obstruction at this seat, proved
elementarily from the moment series, fence on its face:

* **Self moments and their exponential series.** For a
  pairing value `b` and connected four-point value
  `c = λ κ`, the self moments `mₙ` of the quartic-cumulant
  family obey `m₀ = 1`, `m₁ = m₃ = 0`, `m₂ = b`,
  `m₄ = 3b² + c`, every odd moment vanishing, and the
  four-step recurrence
  `m_{n+4} = (n+3) b m_{n+2}
    + (c/6) (n+3)(n+2)(n+1) mₙ`.
  The exponential coefficients `aₙ = mₙ / n!` obey
  `a_{n+4} = (b a_{n+2} + (c/6) aₙ) / (n+4)`, hence decay
  faster than every geometric: for every `R > 0` some `K`
  prices `|aₙ| ≤ K / Rⁿ` at every degree. The even series
  `F(s) = ∑' n, a_{2n} s^{2n}` therefore converges
  everywhere, obeys the ODE
  `F'(s) = (b s + c s³/6) F(s)` with `F(0) = 1`, and is
  exactly `exp (b s²/2 + c s⁴/24)`. Flipping the sign of
  `b` flips the sign of every even coefficient by parity,
  so the alternating series is
  `exp (-b s²/2 + c s⁴/24)`.
* **Measure realization killed for `c ≠ 0`.** If a finite
  positive measure `μ` on `ℝ` has every moment integrable
  with `∫ xⁿ dμ = mₙ`, then termwise integration of the
  cosh and cos series -- justified by the coefficient
  decay -- gives, at every `s`,
  `∫ cosh (s x) dμ = exp (b s²/2 + c s⁴/24)` and
  `∫ cos (s x) dμ = exp (-b s²/2 + c s⁴/24)`.
  The zeroth moment prices the total mass at `1` and the
  second at `b ≥ 0`. If `c < 0` the cosh integral is
  `exp` of a quartic tending to `-∞`, hence below `1` at
  large `s`, contradicting `cosh ≥ 1`. If `c > 0` the cos
  integral is `exp` of a quartic tending to `+∞`, hence
  above `1` at large `s`, contradicting `|cos| ≤ 1`.
  So a realizing measure forces `c = 0` and `b ≥ 0`:
  the truncated quartic-cumulant family is a
  positive-measure moment family only in the Gaussian
  case. Kills at full volume: negative connected
  cumulant not realizable, positive connected cumulant
  not realizable, negative pairing value not realizable.
* **Schwartz marginal.** Applied to the interacting
  Schwartz Schwinger family of ledger 349 at one test
  function `f`, a realizing marginal measure forces
  `λ ∫ f⁴ = 0`; at every nonzero coupling and every
  `f` with `∫ f⁴ > 0` there is no positive measure on
  `ℝ` whose moments are the interacting self moments.
  The zero seat is realized outright: Dirac mass at `0`
  has the `b = c = 0` moments.

FENCE ON ITS FACE: one-test-function marginal seat only --
a finite positive measure on `ℝ` realizing the self
moments of the truncated quartic-cumulant family. No
measure on field configurations constructed or excluded
beyond its one-dimensional marginals, no Gaussian
converse constructed at `b > 0`, `c = 0`, no OS bundle
inhabited, no interacting field as a represented theory,
no represented-theory mass gap, NOT continuum
QFT/Yang--Mills/Clay. Euclidean covariance (E1, the
single-mode rotation witness of ledger 338) stands.
FRONTIER: Hamiltonian completion, Laplace uniqueness,
Gaussian converse at the marginal seat.
-/
open MeasureTheory Filter Topology
open scoped SchwartzMap
namespace ThetLogos

/-! ## Self moments of the quartic-cumulant family -/

/-- Self moment at pairing value `b` and connected
four-point value `c`: the quartic-cumulant moment of
`n` copies of one argument. -/
noncomputable def quarticSelfMoment (b c : ℝ) (n : ℕ) : ℝ :=
  quarticMoment (fun _ _ : Unit => b)
    (fun _ _ _ _ : Unit => c) 1 (List.replicate n ())

/-- Exponential coefficient `aₙ = mₙ / n!` of the self
moments. -/
noncomputable def quarticSelfCoeff (b c : ℝ) (n : ℕ) : ℝ :=
  quarticSelfMoment b c n / (n.factorial : ℝ)

/-- Even exponential series of the self moments. -/
noncomputable def quarticExpSeries (b c s : ℝ) : ℝ :=
  ∑' n : ℕ, quarticSelfCoeff b c (2 * n) * s ^ (2 * n)

/-- **Replicate recurrence, generic.** The quartic-cumulant
moment of `n + 4` copies of one argument, priced by the
moments of `n + 2` and `n` copies. -/
theorem quarticMoment_replicate_add_four {α : Type*}
    (B : α → α → ℝ) (κ : α → α → α → α → ℝ)
    (lam : ℝ) (f : α) (n : ℕ) :
    quarticMoment B κ lam (List.replicate (n + 4) f)
      = ((n + 3 : ℕ) : ℝ) * B f f
          * quarticMoment B κ lam (List.replicate (n + 2) f)
        + (lam / 6)
          * (((n + 3) * (n + 2) * (n + 1) : ℕ) : ℝ)
          * κ f f f f
          * quarticMoment B κ lam (List.replicate n f) := by
  have hcons : List.replicate (n + 4) f
      = f :: List.replicate (n + 3) f := rfl
  rw [hcons, quarticMoment_cons, eraseSum_replicate,
    tripleEraseSum_replicate]
  have e1 : n + 3 - 1 = n + 2 := by omega
  have e3 : n + 3 - 3 = n := by omega
  rw [e1, e3]
  push_cast
  ring

theorem quarticSelfMoment_zero (b c : ℝ) :
    quarticSelfMoment b c 0 = 1 :=
  quarticMoment_nil _ _ _

theorem quarticSelfMoment_one (b c : ℝ) :
    quarticSelfMoment b c 1 = 0 :=
  quarticMoment_singleton _ _ _ _

theorem quarticSelfMoment_two (b c : ℝ) :
    quarticSelfMoment b c 2 = b :=
  quarticMoment_pair _ _ _ _ _

theorem quarticSelfMoment_three (b c : ℝ) :
    quarticSelfMoment b c 3 = 0 :=
  quarticMoment_triple _ _ _ _ _ _

theorem quarticSelfMoment_four (b c : ℝ) :
    quarticSelfMoment b c 4 = 3 * b ^ 2 + c := by
  have h := quarticMoment_self_four
    (fun _ _ : Unit => b) (fun _ _ _ _ : Unit => c) 1 ()
  simpa [quarticSelfMoment] using h

theorem quarticSelfMoment_six (b c : ℝ) :
    quarticSelfMoment b c 6 = 15 * b ^ 3 + 15 * c * b := by
  have h := quarticMoment_self_six
    (fun _ _ : Unit => b) (fun _ _ _ _ : Unit => c) 1 ()
  simpa [quarticSelfMoment] using h

theorem quarticSelfMoment_odd (b c : ℝ) {n : ℕ}
    (hn : Odd n) : quarticSelfMoment b c n = 0 := by
  unfold quarticSelfMoment
  apply quarticMoment_odd
  simpa using hn

/-- **Self-moment recurrence.** -/
theorem quarticSelfMoment_add_four (b c : ℝ) (n : ℕ) :
    quarticSelfMoment b c (n + 4)
      = ((n + 3 : ℕ) : ℝ) * b * quarticSelfMoment b c (n + 2)
        + (c / 6)
          * (((n + 3) * (n + 2) * (n + 1) : ℕ) : ℝ)
          * quarticSelfMoment b c n := by
  unfold quarticSelfMoment
  rw [quarticMoment_replicate_add_four]
  push_cast
  ring

/-- The interacting Schwartz self moments are the self
moments at `b = S₂(f,f)`, `c = λ ∫ f⁴`. -/
theorem schwartzInteracting_replicate (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (lam : ℝ) (f : SchwartzTest4)
    (n : ℕ) :
    schwartzInteracting w k lam (List.replicate n f)
      = quarticSelfMoment (schwartzSmeared w k f f)
          (lam * contactCumulant f f f f) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      match n with
      | 0 =>
          simp [schwartzInteracting_nil, quarticSelfMoment_zero]
      | 1 =>
          simp [schwartzInteracting_one, quarticSelfMoment_one]
      | 2 =>
          simp [schwartzInteracting_two, quarticSelfMoment_two]
      | 3 =>
          simp [schwartzInteracting_three,
            quarticSelfMoment_three]
      | n + 4 =>
          have ih2 := ih (n + 2) (by omega)
          have ih0 := ih n (by omega)
          unfold schwartzInteracting at ih2 ih0 ⊢
          rw [quarticMoment_replicate_add_four,
            quarticSelfMoment_add_four, ih2, ih0]
          push_cast
          ring

/-! ## Exponential coefficients: recurrence and decay -/

theorem quarticSelfCoeff_zero (b c : ℝ) :
    quarticSelfCoeff b c 0 = 1 := by
  simp [quarticSelfCoeff, quarticSelfMoment_zero]

theorem quarticSelfCoeff_two (b c : ℝ) :
    quarticSelfCoeff b c 2 = b / 2 := by
  simp [quarticSelfCoeff, quarticSelfMoment_two]

/-- **Coefficient recurrence.** -/
theorem quarticSelfCoeff_add_four (b c : ℝ) (n : ℕ) :
    quarticSelfCoeff b c (n + 4)
      = (b * quarticSelfCoeff b c (n + 2)
          + c * quarticSelfCoeff b c n / 6)
        / (n + 4 : ℝ) := by
  unfold quarticSelfCoeff
  rw [quarticSelfMoment_add_four]
  have hfact4 : ((n + 4).factorial : ℝ)
      = (n + 4 : ℝ) * (n + 3 : ℝ)
        * ((n + 2).factorial : ℝ) := by
    rw [show n + 4 = (n + 3) + 1 from rfl,
      show n + 3 = (n + 2) + 1 from rfl,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hfact2 : ((n + 2).factorial : ℝ)
      = (n + 2 : ℝ) * (n + 1 : ℝ)
        * (n.factorial : ℝ) := by
    rw [show n + 2 = (n + 1) + 1 from rfl,
      show n + 1 = n + 1 from rfl,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hf2 : ((n + 2).factorial : ℝ) ≠ 0 := by positivity
  have hf0 : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn4 : (n + 4 : ℝ) ≠ 0 := by positivity
  have hn3 : (n + 3 : ℝ) ≠ 0 := by positivity
  rw [hfact4]
  field_simp
  rw [hfact2]
  push_cast
  ring

/-- Multiplied coefficient recurrence, division-free. -/
theorem quarticSelfCoeff_add_four_mul (b c : ℝ) (n : ℕ) :
    (n + 4 : ℝ) * quarticSelfCoeff b c (n + 4)
      = b * quarticSelfCoeff b c (n + 2)
        + c * quarticSelfCoeff b c n / 6 := by
  rw [quarticSelfCoeff_add_four]
  field_simp

/-- **Coefficient decay.** The exponential coefficients
decay faster than every geometric. -/
theorem quarticSelfCoeff_abs_le (b c : ℝ) {R : ℝ}
    (hR : 0 < R) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ,
      |quarticSelfCoeff b c n| ≤ K / R ^ n := by
  set T : ℝ := |b| * R ^ 2 + |c| * R ^ 4 / 6 with hTdef
  obtain ⟨N, hN⟩ := exists_nat_ge T
  set K : ℝ := ∑ i ∈ Finset.range (N + 4),
    |quarticSelfCoeff b c i| * R ^ i with hKdef
  have hKterm : ∀ i : ℕ, i < N + 4 →
      |quarticSelfCoeff b c i| * R ^ i ≤ K := by
    intro i hi
    apply Finset.single_le_sum
      (f := fun i => |quarticSelfCoeff b c i| * R ^ i)
    · intro j _
      positivity
    · exact Finset.mem_range.mpr hi
  have hK1 : 1 ≤ K := by
    have h := hKterm 0 (by omega)
    simpa [quarticSelfCoeff_zero] using h
  refine ⟨K, hK1, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      by_cases hn : n < N + 4
      · have h := hKterm n hn
        rw [le_div_iff₀ (pow_pos hR n)]
        calc |quarticSelfCoeff b c n| * R ^ n ≤ K := h
          _ = K := rfl
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 :=
          ⟨n - 4, by omega⟩
        have hm : N ≤ m := by omega
        have ih2 := ih (m + 2) (by omega)
        have ih0 := ih m (by omega)
        rw [quarticSelfCoeff_add_four]
        have hm4 : (0 : ℝ) < m + 4 := by positivity
        rw [abs_div, abs_of_pos hm4, div_le_iff₀ hm4]
        have hnum : |b * quarticSelfCoeff b c (m + 2)
              + c * quarticSelfCoeff b c m / 6|
            ≤ |b| * (K / R ^ (m + 2))
              + |c| * (K / R ^ m) / 6 := by
          refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
          · rw [abs_mul]
            exact mul_le_mul_of_nonneg_left ih2 (abs_nonneg b)
          · rw [abs_div, abs_mul]
            have h6 : |(6 : ℝ)| = 6 := by norm_num
            rw [h6]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left ih0 (abs_nonneg c))
              (by norm_num)
        refine le_trans hnum ?_
        have hTle : T ≤ m + 4 := le_trans hN (by exact_mod_cast (le_trans hm (by omega)))
        have hK0 : 0 ≤ K := le_trans zero_le_one hK1
        have hRpow : (0 : ℝ) < R ^ (m + 4) := pow_pos hR _
        rw [div_mul_eq_mul_div, le_div_iff₀ hRpow]
        have heq : (|b| * (K / R ^ (m + 2))
              + |c| * (K / R ^ m) / 6) * R ^ (m + 4)
            = K * T := by
          rw [hTdef]
          field_simp
          ring
        rw [heq]
        calc K * T ≤ K * (m + 4 : ℝ) :=
              mul_le_mul_of_nonneg_left hTle hK0
          _ = K * (m + 4 : ℝ) := rfl

/-- The even exponential series converges everywhere. -/
theorem quarticExpSeries_summable (b c s : ℝ) :
    Summable fun n : ℕ =>
      quarticSelfCoeff b c (2 * n) * s ^ (2 * n) := by
  obtain ⟨K, hK1, hK⟩ :=
    quarticSelfCoeff_abs_le b c (R := |s| + 1) (by positivity)
  have hr : |s| / (|s| + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [abs_nonneg s]
  apply Summable.of_norm_bounded
    (g := fun n : ℕ => K * ((|s| / (|s| + 1)) ^ 2) ^ n)
  · exact (summable_geometric_of_lt_one
      (by positivity) (pow_lt_one₀ (by positivity) hr (by norm_num))).mul_left K
  · intro n
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have h1 := hK (2 * n)
    have h2 : |s| ^ (2 * n) / (|s| + 1) ^ (2 * n)
        = ((|s| / (|s| + 1)) ^ 2) ^ n := by
      rw [← pow_mul, div_pow]
    calc |quarticSelfCoeff b c (2 * n)| * |s| ^ (2 * n)
        ≤ (K / (|s| + 1) ^ (2 * n)) * |s| ^ (2 * n) :=
          mul_le_mul_of_nonneg_right h1
            (pow_nonneg (abs_nonneg s) _)
      _ = K * ((|s| / (|s| + 1)) ^ 2) ^ n := by
          have : (K / (|s| + 1) ^ (2 * n)) * |s| ^ (2 * n)
              = K * (|s| ^ (2 * n) / (|s| + 1) ^ (2 * n)) := by
            ring
          rw [this, h2]

theorem quarticExpSeries_zero (b c : ℝ) :
    quarticExpSeries b c 0 = 1 := by
  unfold quarticExpSeries
  rw [tsum_eq_single 0]
  · simp [quarticSelfCoeff_zero]
  · intro n hn
    have : 0 < 2 * n := by omega
    simp [this.ne']

/-- **Parity flip.** Negating the pairing value negates
every second even coefficient. -/
theorem quarticSelfCoeff_even_neg_left (b c : ℝ) (n : ℕ) :
    quarticSelfCoeff (-b) c (2 * n)
      = (-1) ^ n * quarticSelfCoeff b c (2 * n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      match n with
      | 0 => simp [quarticSelfCoeff_zero]
      | 1 =>
          simp [quarticSelfCoeff_two]
          ring
      | n + 2 =>
          have ih1 := ih (n + 1) (by omega)
          have ih0 := ih n (by omega)
          have e1 : 2 * (n + 2) = 2 * n + 4 := by omega
          have e2 : 2 * (n + 1) = 2 * n + 2 := by omega
          rw [e1, quarticSelfCoeff_add_four,
            quarticSelfCoeff_add_four]
          rw [e2] at ih1
          rw [ih1, ih0]
          have hpow : (-1 : ℝ) ^ (n + 2) = (-1) ^ n := by
            rw [pow_add]
            norm_num
          rw [hpow]
          field_simp
          ring

/-! ## The exponential series: ODE and closed form -/

/-- **ODE for the even exponential series.** -/
theorem quarticExpSeries_hasDerivAt (b c s : ℝ) :
    HasDerivAt (quarticExpSeries b c)
      ((b * s + c * s ^ 3 / 6) * quarticExpSeries b c s) s := by
  set R0 : ℝ := |s| + 1 with hR0def
  have hR0 : 0 < R0 := by positivity
  have hsR : s ∈ Set.Ioo (-R0) R0 := by
    refine ⟨?_, ?_⟩ <;> simp only [hR0def] <;> linarith [neg_abs_le s, le_abs_self s]
  obtain ⟨K, hK1, hK⟩ :=
    quarticSelfCoeff_abs_le b c (R := R0 + 1) (by positivity)
  have hr : R0 / (R0 + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  set u : ℕ → ℝ := fun n =>
    K * (2 * n) * ((R0 / (R0 + 1)) ^ 2) ^ n with hudef
  have hu : Summable u := by
    have h := (summable_pow_mul_geometric_of_norm_lt_one 1
      (r := (R0 / (R0 + 1)) ^ 2)
      (by rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (by positivity)]
          exact pow_lt_one₀ (by positivity) hr (by norm_num))).mul_left (2 * K)
    refine h.congr fun n => ?_
    simp [hudef]
    ring
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu
    isOpen_Ioo isPreconnected_Ioo
    (g := fun n y => quarticSelfCoeff b c (2 * n) * y ^ (2 * n))
    (g' := fun n y =>
      quarticSelfCoeff b c (2 * n) * (2 * n) * y ^ (2 * n - 1))
    (t := Set.Ioo (-R0) R0) (y₀ := s) ?hg ?hg' hsR
    (quarticExpSeries_summable b c s) hsR
  · -- identify the derivative sum by the coefficient recurrence
    have hF : HasSum (fun n : ℕ =>
          quarticSelfCoeff b c (2 * n) * s ^ (2 * n))
        (quarticExpSeries b c s) :=
      (quarticExpSeries_summable b c s).hasSum
    have hD : HasSum (fun n : ℕ =>
          quarticSelfCoeff b c (2 * n) * (2 * n)
            * s ^ (2 * n - 1))
        ((b * s + c * s ^ 3 / 6) * quarticExpSeries b c s) := by
      have hshift : HasSum (fun n : ℕ =>
            quarticSelfCoeff b c (2 * (n + 2)) * (2 * ((n + 2 : ℕ) : ℝ))
              * s ^ (2 * (n + 2) - 1))
          ((b * s + c * s ^ 3 / 6) * quarticExpSeries b c s
            - b * s) := by
        have hterm : ∀ n : ℕ,
            quarticSelfCoeff b c (2 * (n + 2)) * (2 * ((n + 2 : ℕ) : ℝ))
                * s ^ (2 * (n + 2) - 1)
              = b * s * (quarticSelfCoeff b c (2 * (n + 1))
                    * s ^ (2 * (n + 1)))
                + (c / 6) * s ^ 3
                  * (quarticSelfCoeff b c (2 * n)
                    * s ^ (2 * n)) := by
          intro n
          have hrec := quarticSelfCoeff_add_four_mul b c (2 * n)
          have e1 : 2 * (n + 2) = 2 * n + 4 := by omega
          have e2 : 2 * (n + 1) = 2 * n + 2 := by omega
          have e3 : 2 * n + 4 - 1 = 2 * n + 3 := by omega
          rw [e1, e3]
          have hcast : (2 * ((n + 2 : ℕ) : ℝ))
              = (2 * n : ℝ) + 4 := by push_cast; ring
          rw [hcast]
          have := congrArg (fun z => z * s ^ (2 * n + 3)) hrec
          rw [e2]
          have hpow1 : s ^ (2 * n + 3)
              = s * s ^ (2 * n + 2) := by
            rw [pow_succ']
          have hpow2 : s ^ (2 * n + 3)
              = s ^ 3 * s ^ (2 * n) := by
            rw [← pow_add]; congr 1; omega
          calc quarticSelfCoeff b c (2 * n + 4)
                * ((2 * n : ℝ) + 4) * s ^ (2 * n + 3)
              = ((2 * n : ℝ) + 4)
                  * quarticSelfCoeff b c (2 * n + 4)
                  * s ^ (2 * n + 3) := by ring
            _ = (b * quarticSelfCoeff b c (2 * n + 2)
                  + c * quarticSelfCoeff b c (2 * n) / 6)
                  * s ^ (2 * n + 3) := by
                have hmul := congrArg
                  (fun z => z * s ^ (2 * n + 3)) hrec
                convert hmul using 1
                push_cast
                ring
            _ = b * s * (quarticSelfCoeff b c (2 * n + 2)
                    * s ^ (2 * n + 2))
                  + (c / 6) * s ^ 3
                    * (quarticSelfCoeff b c (2 * n)
                      * s ^ (2 * n)) := by
                have hpow3 : s ^ (2 * n + 2)
                    = s ^ 2 * s ^ (2 * n) := by
                  rw [← pow_add]; congr 1; omega
                rw [hpow2, hpow3]; ring
        have hbs : HasSum (fun n : ℕ =>
              b * s * (quarticSelfCoeff b c (2 * (n + 1))
                * s ^ (2 * (n + 1))))
            (b * s * quarticExpSeries b c s - b * s) := by
          have h1 : HasSum (fun n : ℕ =>
                b * s * (quarticSelfCoeff b c (2 * n)
                  * s ^ (2 * n)))
              (b * s * quarticExpSeries b c s) :=
            hF.mul_left (b * s)
          have h2 := (hasSum_nat_add_iff
            (f := fun n : ℕ =>
              b * s * (quarticSelfCoeff b c (2 * n)
                * s ^ (2 * n)))
            (g := b * s * quarticExpSeries b c s - b * s) 1).mpr ?_
          · refine h2.congr fun n => ?_
            simp
          · have he0 : b * s
                * (quarticSelfCoeff b c (2 * 0) * s ^ (2 * 0))
                = b * s := by
              simp [quarticSelfCoeff_zero]
            simpa [Finset.sum_range_one, quarticSelfCoeff_zero]
              using h1
        have hc : HasSum (fun n : ℕ =>
              (c / 6) * s ^ 3
                * (quarticSelfCoeff b c (2 * n)
                  * s ^ (2 * n)))
            ((c / 6) * s ^ 3 * quarticExpSeries b c s) :=
          hF.mul_left ((c / 6) * s ^ 3)
        have hsum := hbs.add hc
        have hcong : HasSum (fun n : ℕ =>
              quarticSelfCoeff b c (2 * (n + 2))
                * (2 * ((n + 2 : ℕ) : ℝ))
                * s ^ (2 * (n + 2) - 1))
            (b * s * quarticExpSeries b c s - b * s
              + (c / 6) * s ^ 3
                * quarticExpSeries b c s) :=
          (tendsto_congr
            (fun t => Finset.sum_congr rfl
              fun n _ => (hterm n).symm)).mp hsum
        convert hcong using 1
        ring
      have hD0 : quarticSelfCoeff b c (2 * 0) * (2 * 0)
          * s ^ (2 * 0 - 1) = 0 := by simp
      have hD1 : quarticSelfCoeff b c (2 * 1) * (2 * 1)
          * s ^ (2 * 1 - 1) = b * s := by
        simp [quarticSelfCoeff_two]
      have hsum2 : (∑ i ∈ Finset.range 2,
            quarticSelfCoeff b c (2 * i) * (2 * i)
              * s ^ (2 * i - 1)) = b * s := by
        have htmp : (∑ i ∈ Finset.range 2,
              quarticSelfCoeff b c (2 * i) * (2 * i)
                * s ^ (2 * i - 1))
            = 0 + (b / 2) * 2 * s := by
          simp [Finset.sum_range_succ, quarticSelfCoeff_two]
        rw [htmp]
        ring
      have hfin := (hasSum_nat_add_iff
        (f := fun n : ℕ =>
          quarticSelfCoeff b c (2 * n) * (2 * n)
            * s ^ (2 * n - 1))
        (g := (b * s + c * s ^ 3 / 6)
          * quarticExpSeries b c s - b * s) 2).mp hshift
      rw [hsum2] at hfin
      simpa using hfin
    rw [hD.tsum_eq] at hderiv
    exact hderiv
  case hg =>
    intro n y _
    by_cases hn : n = 0
    · subst hn
      simp only [Nat.cast_zero, mul_zero, zero_mul, pow_zero,
        mul_one]
      exact hasDerivAt_const y _
    · have h := (hasDerivAt_pow (2 * n) y).const_mul
        (quarticSelfCoeff b c (2 * n))
      refine h.congr_deriv ?_
      push_cast
      ring
  case hg' =>
    intro n y hy
    have hyR : |y| < R0 := by
      have := hy
      simp only [Set.mem_Ioo] at this
      rw [abs_lt]
      constructor <;> linarith [this.1, this.2]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
    have h1 := hK (2 * n)
    have hcast : |(2 * (n : ℝ))| = 2 * n :=
      abs_of_nonneg (by positivity)
    rw [hcast]
    have hy2 : |y| ^ (2 * n - 1) ≤ R0 ^ (2 * n - 1) :=
      pow_le_pow_left₀ (abs_nonneg y) hyR.le _
    calc |quarticSelfCoeff b c (2 * n)| * (2 * n)
          * |y| ^ (2 * n - 1)
        ≤ (K / (R0 + 1) ^ (2 * n)) * (2 * n)
            * R0 ^ (2 * n - 1) := by
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ 2 * n by positivity))
            hy2 (pow_nonneg (abs_nonneg y) _)
            (show (0:ℝ) ≤ K / (R0 + 1) ^ (2 * n) * (2 * n) by positivity)
      _ ≤ u n := by
          simp only [hudef]
          have hR1 : (0 : ℝ) < R0 + 1 := by positivity
          have hpow : R0 ^ (2 * n - 1) ≤ R0 ^ (2 * n) := by
            exact pow_le_pow_right₀
              (by simp [hR0def])
              (by omega)
          have hK0 : 0 ≤ K := le_trans zero_le_one hK1
          calc (K / (R0 + 1) ^ (2 * n)) * (2 * n)
                * R0 ^ (2 * n - 1)
              ≤ (K / (R0 + 1) ^ (2 * n)) * (2 * n)
                  * R0 ^ (2 * n) := by
                exact mul_le_mul_of_nonneg_left hpow
                  (mul_nonneg
                    (div_nonneg hK0 (pow_nonneg (le_of_lt hR1) _))
                    (mul_nonneg (by norm_num) (Nat.cast_nonneg n)))
            _ = K * (2 * n)
                  * ((R0 / (R0 + 1)) ^ 2) ^ n := by
                have hpow2 : ((R0 / (R0 + 1)) ^ 2) ^ n
                    = R0 ^ (2 * n) / (R0 + 1) ^ (2 * n) := by
                  rw [← pow_mul, div_pow]
                rw [hpow2]
                field_simp

/-- **Closed form of the even exponential series.** -/
theorem quarticExpSeries_eq_exp (b c s : ℝ) :
    quarticExpSeries b c s
      = Real.exp (b * s ^ 2 / 2 + c * s ^ 4 / 24) := by
  set F : ℝ → ℝ := quarticExpSeries b c with hFdef
  set G : ℝ → ℝ := fun t =>
    F t * Real.exp (-(b * t ^ 2 / 2 + c * t ^ 4 / 24)) with hGdef
  have hGderiv : ∀ t : ℝ, HasDerivAt G 0 t := by
    intro t
    have hF := quarticExpSeries_hasDerivAt b c t
    have hp : HasDerivAt
        (fun t => -(b * t ^ 2 / 2 + c * t ^ 4 / 24))
        (-(b * t + c * t ^ 3 / 6)) t := by
      have h1 := ((hasDerivAt_pow 2 t).const_mul (b / 2)).add
        ((hasDerivAt_pow 4 t).const_mul (c / 24))
      have h2 := h1.neg
      refine (h2.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards with x
        simp only [Pi.neg_apply, Pi.add_apply]
        ring
      · push_cast
        ring
    have hexp := hp.exp
    have hmul := hF.mul hexp
    refine (hmul.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with x
      simp [hGdef, hFdef]
    · ring
  have hGdiff : Differentiable ℝ G :=
    fun t => (hGderiv t).differentiableAt
  have hconst : ∀ t : ℝ, G t = G 0 := by
    intro t
    exact is_const_of_deriv_eq_zero hGdiff
      (fun t => (hGderiv t).deriv) t 0
  have hGs : F s
      * Real.exp (-(b * s ^ 2 / 2 + c * s ^ 4 / 24)) = 1 := by
    have hG0 : G 0 = 1 := by
      simp [hGdef, hFdef, quarticExpSeries_zero]
    have h : G s = 1 := by rw [hconst s, hG0]
    simpa [hGdef] using h
  calc F s = F s
        * Real.exp (-(b * s ^ 2 / 2 + c * s ^ 4 / 24))
        * Real.exp (b * s ^ 2 / 2 + c * s ^ 4 / 24) := by
        rw [mul_assoc, ← Real.exp_add]
        simp
    _ = Real.exp (b * s ^ 2 / 2 + c * s ^ 4 / 24) := by
        rw [hGs, one_mul]

/-- **Alternating series closed form** (the cos side). -/
theorem quarticExpSeries_alternating_eq_exp (b c s : ℝ) :
    (∑' n : ℕ, (-1) ^ n * quarticSelfCoeff b c (2 * n)
        * s ^ (2 * n))
      = Real.exp (-b * s ^ 2 / 2 + c * s ^ 4 / 24) := by
  have h : (∑' n : ℕ, (-1) ^ n * quarticSelfCoeff b c (2 * n)
        * s ^ (2 * n))
      = quarticExpSeries (-b) c s := by
    unfold quarticExpSeries
    apply tsum_congr
    intro n
    rw [quarticSelfCoeff_even_neg_left]
  rw [h, quarticExpSeries_eq_exp]

/-! ## Measure realization: the kill -/

/-- Even self moments of a realizing measure are
nonnegative, hence so are the even coefficients. -/
theorem quarticSelfCoeff_even_nonneg_of_moments
    {μ : Measure ℝ} [IsFiniteMeasure μ] {b c : ℝ}
    (hmom : ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂μ
      = quarticSelfMoment b c n) (n : ℕ) :
    0 ≤ quarticSelfCoeff b c (2 * n) := by
  unfold quarticSelfCoeff
  apply div_nonneg _ (by positivity)
  rw [← hmom (2 * n)]
  apply integral_nonneg
  intro x
  exact Even.pow_nonneg ⟨n, by ring⟩ x

/-- Summable integral norms for the even series terms
under a realizing measure. -/
theorem summable_integral_norm_even_term
    {μ : Measure ℝ} [IsFiniteMeasure μ] {b c : ℝ}
    (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
    (hmom : ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂μ
      = quarticSelfMoment b c n) (s : ℝ) :
    Summable fun n : ℕ =>
      ∫ x : ℝ, ‖(s * x) ^ (2 * n)
        / ((2 * n).factorial : ℝ)‖ ∂μ := by
  have hterm : ∀ n : ℕ,
      (∫ x : ℝ, ‖(s * x) ^ (2 * n)
          / ((2 * n).factorial : ℝ)‖ ∂μ)
        = |quarticSelfCoeff b c (2 * n) * s ^ (2 * n)| := by
    intro n
    have hpoint : ∀ x : ℝ,
        ‖(s * x) ^ (2 * n) / ((2 * n).factorial : ℝ)‖
          = (|s| ^ (2 * n) / ((2 * n).factorial : ℝ))
            * x ^ (2 * n) := by
      intro x
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul,
        mul_pow]
      have hfact : |((2 * n).factorial : ℝ)|
          = ((2 * n).factorial : ℝ) :=
        abs_of_nonneg (by positivity)
      rw [hfact]
      have hx : |x| ^ (2 * n) = x ^ (2 * n) := by
        rw [← abs_pow,
          abs_of_nonneg (Even.pow_nonneg ⟨n, by ring⟩ x)]
      rw [hx]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpoint),
      integral_const_mul, hmom (2 * n)]
    unfold quarticSelfCoeff
    rw [abs_mul, abs_pow]
    have hcoeff := quarticSelfCoeff_even_nonneg_of_moments
      hmom n
    have hm : 0 ≤ quarticSelfMoment b c (2 * n) := by
      rw [← hmom (2 * n)]
      apply integral_nonneg
      intro x
      exact Even.pow_nonneg ⟨n, by ring⟩ x
    rw [abs_of_nonneg (div_nonneg hm (by positivity))]
    ring
  simp_rw [hterm]
  exact summable_abs_iff.mpr
    (quarticExpSeries_summable b c s)

/-- **Cosh integral of a realizing measure**, exact. -/
theorem integral_cosh_eq_exp_of_moments
    {μ : Measure ℝ} [IsFiniteMeasure μ] {b c : ℝ}
    (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
    (hmom : ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂μ
      = quarticSelfMoment b c n) (s : ℝ) :
    ∫ x : ℝ, Real.cosh (s * x) ∂μ
      = Real.exp (b * s ^ 2 / 2 + c * s ^ 4 / 24) := by
  have hintterm : ∀ n : ℕ, Integrable
      (fun x : ℝ => (s * x) ^ (2 * n)
        / ((2 * n).factorial : ℝ)) μ := by
    intro n
    have h := (hint (2 * n)).const_mul
      (s ^ (2 * n) / ((2 * n).factorial : ℝ))
    refine h.congr ?_
    filter_upwards with x
    rw [mul_pow]
    ring
  have hsum := integral_tsum_of_summable_integral_norm
    hintterm (summable_integral_norm_even_term hint hmom s)
  have hpoint : (fun x : ℝ => Real.cosh (s * x))
      = fun x : ℝ => ∑' n : ℕ, (s * x) ^ (2 * n)
          / ((2 * n).factorial : ℝ) := by
    funext x
    rw [Real.cosh_eq_tsum]
  rw [hpoint, ← hsum]
  have hterm : ∀ n : ℕ,
      (∫ x : ℝ, (s * x) ^ (2 * n)
          / ((2 * n).factorial : ℝ) ∂μ)
        = quarticSelfCoeff b c (2 * n) * s ^ (2 * n) := by
    intro n
    have hpoint : ∀ x : ℝ,
        (s * x) ^ (2 * n) / ((2 * n).factorial : ℝ)
          = (s ^ (2 * n) / ((2 * n).factorial : ℝ))
            * x ^ (2 * n) := by
      intro x
      rw [mul_pow]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpoint),
      integral_const_mul, hmom (2 * n)]
    unfold quarticSelfCoeff
    ring
  simp_rw [hterm]
  exact quarticExpSeries_eq_exp b c s

/-- **Cos integral of a realizing measure**, exact. -/
theorem integral_cos_eq_exp_of_moments
    {μ : Measure ℝ} [IsFiniteMeasure μ] {b c : ℝ}
    (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
    (hmom : ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂μ
      = quarticSelfMoment b c n) (s : ℝ) :
    ∫ x : ℝ, Real.cos (s * x) ∂μ
      = Real.exp (-b * s ^ 2 / 2 + c * s ^ 4 / 24) := by
  have hintterm : ∀ n : ℕ, Integrable
      (fun x : ℝ => (-1) ^ n * (s * x) ^ (2 * n)
        / ((2 * n).factorial : ℝ)) μ := by
    intro n
    have h := (hint (2 * n)).const_mul
      ((-1) ^ n * s ^ (2 * n) / ((2 * n).factorial : ℝ))
    refine h.congr ?_
    filter_upwards with x
    rw [mul_pow]
    ring
  have hsumnorm : Summable fun n : ℕ =>
      ∫ x : ℝ, ‖(-1) ^ n * (s * x) ^ (2 * n)
        / ((2 * n).factorial : ℝ)‖ ∂μ := by
    have h := summable_integral_norm_even_term hint hmom s
    refine h.congr fun n => ?_
    apply integral_congr_ae
    filter_upwards with x
    rw [show (-1 : ℝ) ^ n * (s * x) ^ (2 * n)
        / ((2 * n).factorial : ℝ)
      = (-1) ^ n * ((s * x) ^ (2 * n)
        / ((2 * n).factorial : ℝ)) by ring]
    simp only [Real.norm_eq_abs, abs_mul, abs_pow]
    simp
  have hsum := integral_tsum_of_summable_integral_norm
    hintterm hsumnorm
  have hpoint : (fun x : ℝ => Real.cos (s * x))
      = fun x : ℝ => ∑' n : ℕ, (-1) ^ n * (s * x) ^ (2 * n)
          / ((2 * n).factorial : ℝ) := by
    funext x
    rw [Real.cos_eq_tsum]
  rw [hpoint, ← hsum]
  have hterm : ∀ n : ℕ,
      (∫ x : ℝ, (-1) ^ n * (s * x) ^ (2 * n)
          / ((2 * n).factorial : ℝ) ∂μ)
        = (-1) ^ n * quarticSelfCoeff b c (2 * n)
          * s ^ (2 * n) := by
    intro n
    have hpoint : ∀ x : ℝ,
        (-1) ^ n * (s * x) ^ (2 * n)
            / ((2 * n).factorial : ℝ)
          = ((-1) ^ n * s ^ (2 * n)
              / ((2 * n).factorial : ℝ)) * x ^ (2 * n) := by
      intro x
      rw [mul_pow]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpoint),
      integral_const_mul, hmom (2 * n)]
    unfold quarticSelfCoeff
    ring
  simp_rw [hterm]
  exact quarticExpSeries_alternating_eq_exp b c s

/-- Total mass of a realizing measure is one. -/
theorem measure_univ_toReal_eq_one_of_moments
    {μ : Measure ℝ} [IsFiniteMeasure μ] {b c : ℝ}
    (hmom : ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂μ
      = quarticSelfMoment b c n) :
    (μ Set.univ).toReal = 1 := by
  have h := hmom 0
  simp [quarticSelfMoment_zero] at h
  exact h

/-- **Pairing value of a realizing measure is
nonnegative.** Kill: negative pairing not realizable. -/
theorem pairing_nonneg_of_moments
    {μ : Measure ℝ} [IsFiniteMeasure μ] {b c : ℝ}
    (hmom : ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂μ
      = quarticSelfMoment b c n) :
    0 ≤ b := by
  have h := hmom 2
  rw [quarticSelfMoment_two] at h
  rw [← h]
  apply integral_nonneg
  intro x
  positivity

/-- **Measure realization kill.** A finite positive
measure realizing the quartic-cumulant self moments
forces the connected four-point value to vanish:
negative `c` dies against `cosh ≥ 1`, positive `c`
dies against `|cos| ≤ 1`. -/
theorem connected_eq_zero_of_moments
    {μ : Measure ℝ} [IsFiniteMeasure μ] {b c : ℝ}
    (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
    (hmom : ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂μ
      = quarticSelfMoment b c n) :
    c = 0 := by
  by_contra hc
  rcases lt_or_gt_of_ne hc with hcneg | hcpos
  · -- c < 0: cosh integral below one at large s
    set t : ℝ := 12 * |b| / |c| + 1 with htdef
    have ht : 0 < t := by positivity
    set s : ℝ := Real.sqrt t with hsdef
    have hs2 : s ^ 2 = t := Real.sq_sqrt ht.le
    have hexp : b * s ^ 2 / 2 + c * s ^ 4 / 24 < 0 := by
      have hcabs : |c| = -c := abs_of_neg hcneg
      have h4 : s ^ 4 = t ^ 2 := by
        rw [← hs2]; ring
      rw [hs2, h4]
      have hkey : b / 2 < |c| * t / 24 := by
        rw [htdef]
        have hc0 : (0 : ℝ) < |c| := abs_pos.mpr hc
        field_simp
        nlinarith [le_abs_self b, abs_nonneg b, hc0]
      have : b * t / 2 + c * t ^ 2 / 24
          = t * (b / 2 - |c| * t / 24) := by
        rw [hcabs]; ring
      rw [this]
      exact mul_neg_of_pos_of_neg ht (by linarith)
    have hcosh := integral_cosh_eq_exp_of_moments
      hint hmom s
    have hge : (1 : ℝ) ≤ ∫ x : ℝ, Real.cosh (s * x) ∂μ := by
      rw [hcosh, ← quarticExpSeries_eq_exp]
      unfold quarticExpSeries
      have h0 : quarticSelfCoeff b c (2 * 0) * s ^ (2 * 0)
          = 1 := by simp [quarticSelfCoeff_zero]
      calc (1 : ℝ)
          = quarticSelfCoeff b c (2 * 0) * s ^ (2 * 0) :=
            h0.symm
        _ ≤ ∑' n : ℕ, quarticSelfCoeff b c (2 * n)
              * s ^ (2 * n) := by
            apply Summable.le_tsum
              (quarticExpSeries_summable b c s) 0
            intro n _
            exact mul_nonneg
              (quarticSelfCoeff_even_nonneg_of_moments hmom n)
              (Even.pow_nonneg ⟨n, by ring⟩ s)
    have hlt : Real.exp (b * s ^ 2 / 2 + c * s ^ 4 / 24)
        < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr hexp
    rw [hcosh] at hge
    linarith
  · -- c > 0: cos integral above one at large s
    set t : ℝ := 12 * |b| / c + 1 with htdef
    have ht : 0 < t := by positivity
    set s : ℝ := Real.sqrt t with hsdef
    have hs2 : s ^ 2 = t := Real.sq_sqrt ht.le
    have hexp : 0 < -b * s ^ 2 / 2 + c * s ^ 4 / 24 := by
      have h4 : s ^ 4 = t ^ 2 := by
        rw [← hs2]; ring
      rw [hs2, h4]
      have hkey : b / 2 < c * t / 24 := by
        rw [htdef]
        field_simp
        nlinarith [le_abs_self b, abs_nonneg b, hcpos]
      have : -b * t / 2 + c * t ^ 2 / 24
          = t * (-b / 2 + c * t / 24) := by ring
      rw [this]
      exact mul_pos ht (by linarith)
    have hcos := integral_cos_eq_exp_of_moments
      hint hmom s
    have hle : |∫ x : ℝ, Real.cos (s * x) ∂μ| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      have hintcos : Integrable
          (fun x : ℝ => Real.cos (s * x)) μ := by
        refine Integrable.of_bound (by fun_prop) 1 ?_
        filter_upwards with x
        rw [Real.norm_eq_abs]
        exact Real.abs_cos_le_one _
      calc ‖∫ x : ℝ, Real.cos (s * x) ∂μ‖
          ≤ ∫ x : ℝ, ‖Real.cos (s * x)‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _x : ℝ, (1 : ℝ) ∂μ := by
            apply integral_mono hintcos.norm
              (integrable_const 1)
            intro x
            show ‖Real.cos (s * x)‖ ≤ 1
            rw [Real.norm_eq_abs]
            exact Real.abs_cos_le_one _
        _ = 1 := by
            simp only [integral_const, smul_eq_mul, mul_one]
            exact measure_univ_toReal_eq_one_of_moments hmom
    have hgt : (1 : ℝ)
        < Real.exp (-b * s ^ 2 / 2 + c * s ^ 4 / 24) := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr hexp
    rw [hcos] at hle
    have := le_trans (le_abs_self _) hle
    linarith

/-- **Necessary conditions, packaged:** realization
forces `c = 0` and `b ≥ 0` -- Gaussian case only. -/
theorem measure_realization_necessary
    {μ : Measure ℝ} [IsFiniteMeasure μ] {b c : ℝ}
    (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
    (hmom : ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂μ
      = quarticSelfMoment b c n) :
    c = 0 ∧ 0 ≤ b :=
  ⟨connected_eq_zero_of_moments hint hmom,
    pairing_nonneg_of_moments hmom⟩

/-- **Schwartz marginal kill.** At nonzero coupling and
`∫ f⁴ > 0`, no finite positive measure on `ℝ` has the
interacting Schwartz self moments at `f`. -/
theorem schwartzInteracting_no_measure_realization
    (w : ℕ → ℝ) (k : ℕ → Fin 3 → ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (f : SchwartzTest4)
    (hf : 0 < ∫ x, (f x) ^ 4)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
    (hmom : ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂μ
      = schwartzInteracting w k lam (List.replicate n f)) :
    False := by
  have hmom' : ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂μ
      = quarticSelfMoment (schwartzSmeared w k f f)
          (lam * contactCumulant f f f f) n := by
    intro n
    rw [hmom n, schwartzInteracting_replicate]
  have hc := connected_eq_zero_of_moments hint hmom'
  rw [contact_self_eq_pow] at hc
  exact mul_ne_zero hlam (ne_of_gt hf) hc

/-- **Zero seat realized outright:** Dirac mass at zero
has the `b = c = 0` self moments. -/
theorem dirac_zero_realizes :
    ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂(Measure.dirac 0)
      = quarticSelfMoment 0 0 n := by
  intro n
  match n with
  | 0 => simp [quarticSelfMoment_zero]
  | 1 => simp [quarticSelfMoment_one]
  | 2 => simp [quarticSelfMoment_two]
  | 3 => simp [quarticSelfMoment_three]
  | n + 4 =>
      have hrec := quarticSelfMoment_add_four 0 0 n
      simp at hrec
      rw [hrec]
      simp

/-- **Measure realization seat, packaged.** Necessary
conditions at every realizing measure, the Schwartz
marginal kill at nonzero coupling, and the zero seat
realized outright. No field-configuration measure is
constructed or excluded beyond its marginals; no
Gaussian converse at `b > 0, c = 0` is claimed. -/
theorem measure_realization_seat :
    (∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (b c : ℝ),
      (∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ) →
      (∀ n : ℕ, ∫ x : ℝ, x ^ n ∂μ
        = quarticSelfMoment b c n) →
      c = 0 ∧ 0 ≤ b)
    ∧ (∀ (w : ℕ → ℝ) (k : ℕ → Fin 3 → ℝ) (lam : ℝ),
        lam ≠ 0 → ∀ f : SchwartzTest4,
        0 < ∫ x, (f x) ^ 4 →
        ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
        (∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ) →
        (∀ n : ℕ, ∫ x : ℝ, x ^ n ∂μ
          = schwartzInteracting w k lam
              (List.replicate n f)) → False)
    ∧ (∀ n : ℕ, ∫ x : ℝ, x ^ n ∂(Measure.dirac 0)
        = quarticSelfMoment 0 0 n) := by
  refine ⟨fun μ _ b c hint hmom =>
      measure_realization_necessary hint hmom,
    fun w k lam hlam f hf μ _ hint hmom =>
      schwartzInteracting_no_measure_realization
        w k hlam f hf μ hint hmom,
    dirac_zero_realizes⟩

end ThetLogos
