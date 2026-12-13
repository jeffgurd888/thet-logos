import Mathlib.Tactic
import Mathlib.Analysis.Complex.Basic
import ThetLogos.FiniteWeylConjugateSeatPin

/-!
# ThetLogos.FiniteWeylRobertsonPin — Q3 brick (bank lane-grade)

Conjugate/Robertson remainder of the post-265 queue
(`scope-post265-queue-2026-12-13.md`, Brick Q3), finite honest
slice: inner product + unitarity at general `N`, and a
non-vacuous, saturated Robertson instance at the one seat where
the raw Weyl pair is self-adjoint (`N = 2`), with the general-`N`
obstruction proved, not waved at. Builds on
`FiniteWeylConjugateSeatPin` (ledger 264), whose face named this
remainder: conjugate momentum seat proper, non-vacuous Robertson
bound, `ħ`, quantum tunneling, plus unbuilt
inner-product/unitarity and Fourier duality. This brick takes
only the finite slice named above.

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0.
Banked lane-grade; census unmoved at bank (17,129/891, ledger
265; Q1/Q2 banked lane-grade, not integrated).** Not imported by
the root; integration is a separate act.

Governing ruling: **no theorem inherits more certainty than its
primitives warrant.** Conditions retained on the face; failed
closures recorded; no primitive proved from itself.

## Duplicate check (tree, 2026-12-13, per scope)

- `Robertson` hits only BR-3 `dirac_robertson_clause_obstruction`
  (RHS identically `0`, vacuous) and the Weyl pin's fences. No
  inner product, norm, unitarity, variance, or self-adjointness
  for `weylClock`/`weylShift` anywhere; no non-vacuous Robertson
  instance in tree. Names `weylInner`, `robertsonState` have zero
  hits before this file.

## Seat

Cycle `ZMod N`, seat space `ZMod N → ℂ` as in the Weyl pin, now
with the standard inner product added here (decl 1, explicit
sum, no PiLp/EuclideanSpace structure): disclosed as seat
structure added by this brick — the Weyl pin had none. Phase
datum `ω : ℂ` retained bare with `ω ^ N = 1` on the face where
needed; **no value of `ω` is derived, no phase `exp (2πi/N)` is
constructed, and no value of `ħ` appears or is claimed
(K-WEYL-HBAR stands).**

At `N = 2`, `ω = -1`, clock and shift are the Pauli Z/X pair in
Weyl clothing; say so on the face, no rename credit. The state
`ψ = (1, i)/√2` (decl 6) is chosen seat data, disclosed
(K-ROB-CHOSEN).

## What is proved

1. **Clock is norm-preserving** (decl 2): `ω ^ N = 1`, `N ≥ 1`
   gives `‖ω‖ = 1`, hence
   `weylInner (weylClock ω f) (weylClock ω f) = weylInner f f`.
2. **Shift is norm-preserving** (decl 3), reindexing
   `k ↦ k - 1` on `ZMod N`. Decls 2–3: finite conjugate
   kinematics is unitary; the cited Weyl relation is untouched.
3. **Adjoints** (decl 4): clock adjoint is clock at `conj ω`;
   shift adjoint is the inverse shift `fun k => g (k + 1)`.
4. **`N = 2` self-adjointness** (decl 5): at `ω = -1`, clock
   and shift are each self-adjoint w.r.t. `weylInner`
   (`conj (-1) = -1`; shift is its own inverse on `ZMod 2`).
5. **Concrete state, expectations, variances** (decls 6–7):
   `ψ = (1, i)/√2` (chosen, disclosed);
   `⟪ψ, Zψ⟫ = ⟪ψ, Xψ⟫ = 0`, `⟪ψ, ψ⟫ = ⟪Zψ, Zψ⟫ =
   ⟪Xψ, Xψ⟫ = 1`, so both variances
   `Re ⟪Aψ, Aψ⟫ - ‖⟪ψ, Aψ⟫‖² = 1` exactly.
6. **Commutator expectation + non-vacuous Robertson, saturated**
   (decl 8, headline): `⟪ψ, (Z∘X - X∘Z) ψ⟫ = 2i` exactly, and
   `Var Z · Var X = 1 = (1/4) · ‖⟪ψ, [Z,X] ψ⟫‖²`, hence `≥`
   with RHS `= 1 ≠ 0`. First non-vacuous Robertson bound in
   tree; contrast BR-3, where chirality forced RHS `= 0`
   identically. **K-ROB-CS-RENAME armed and answered on face**:
   the general Robertson inequality is Cauchy–Schwarz; no
   general-inequality decl is claimed as content. The content
   is exactly: at the finite conjugate seat the bound is
   non-vacuous and saturated, where BR-3's seat made it
   vacuous.
7. **General-`N` obstruction** (decl 9, failed closure): if
   `conj ω ≠ ω` (e.g. a primitive root at `N ≥ 3`), `weylClock
   ω` is NOT self-adjoint w.r.t. `weylInner` (test vector
   supported at `k = 1`). Raw Weyl operators yield a Robertson
   pair only at `N ≤ 2`; general `N` needs Hermitian
   generators — a chosen log branch / phase operator, which is
   chosen data until derived. This is where MT-TSTLT-1
   actually lives; not discharged here.

## Fences / kills

- **K-WEYL-HBAR stands**: `ω = -1`, `ψ`, and the value `1` are
  seat normalization, not `ħ`; no `exp (2πi/N)` construction,
  no phase derived, no `ħ` value anywhere in this file.
- **K-ROB-CHOSEN**: state and seat chosen, disclosed on the
  face of decls 6–8. Saturation at a chosen state is a seat
  computation, not a derived uncertainty principle.
- **K-ROB-CS-RENAME**: as answered in item 6 above; the
  general inequality is Cauchy–Schwarz and is not claimed.
- Cloud variance is still not an uncertainty principle
  (K-TSTLT-UNCERTAINTY stands); Q3 does not retroactively
  promote it.

## Open (named, not closed here)

- **MT-TSTLT-1 / MT-SLACK-1 remainder**: conjugate momentum
  seat `(p_ℓ, p_θ)` proper, derived `ħ`, quantum tunneling
  `exp (-S_E / ħ)`, Fourier duality, continuum limit — all
  still open.
- Hermitian generators at general `N` (log branch / phase
  operator) and any derivation of them from base-set data:
  unbuilt, none claimed.
-/

namespace ThetLogos

/-- **Inner product** (declaration 1): standard explicit-sum
inner product on `ZMod N → ℂ`, conjugate-linear in the first
argument. Seat structure added here; the Weyl pin had none. -/
def weylInner {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) : ℂ :=
  ∑ k, (starRingEnd ℂ) (f k) * g k

/-- **Clock is norm-preserving** (declaration 2): under the
retained hypothesis `ω ^ N = 1` at `N ≥ 1`, `‖ω‖ = 1` and the
clock preserves `weylInner f f`. `ω` retained bare, no phase
value, no `ħ` (K-WEYL-HBAR). -/
theorem weylClock_norm_preserving {N : ℕ} [NeZero N] {ω : ℂ}
    (hω : ω ^ N = 1) (f : ZMod N → ℂ) :
    weylInner (weylClock ω f) (weylClock ω f) = weylInner f f := by
  have hnorm : ‖ω‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hω (NeZero.ne N)
  have hconj : (starRingEnd ℂ) ω * ω = 1 := by
    have h := Complex.conj_mul' ω
    rw [hnorm] at h
    simpa using h
  unfold weylInner weylClock
  apply Finset.sum_congr rfl
  intro k _
  have hterm : (starRingEnd ℂ) (ω ^ k.val * f k)
        * (ω ^ k.val * f k)
      = ((starRingEnd ℂ) ω * ω) ^ k.val
        * ((starRingEnd ℂ) (f k) * f k) := by
    rw [map_mul, map_pow]
    ring
  rw [hterm, hconj, one_pow, one_mul]

/-- **Shift is norm-preserving** (declaration 3): reindexing
`k ↦ k - 1` on `ZMod N`. With decl 2, finite conjugate
kinematics is unitary. -/
theorem weylShift_norm_preserving {N : ℕ} [NeZero N]
    (f : ZMod N → ℂ) :
    weylInner (weylShift f) (weylShift f) = weylInner f f := by
  unfold weylInner weylShift
  let e : ZMod N ≃ ZMod N :=
    ⟨fun k => k - 1, fun k => k + 1,
      fun k => by simp, fun k => by simp⟩
  exact Equiv.sum_comp e (fun j => (starRingEnd ℂ) (f j) * f j)

/-- **Adjoints** (declaration 4): clock adjoint is the clock at
`conj ω`; shift adjoint is the inverse shift
`fun k => g (k + 1)`. -/
theorem weyl_adjoints {N : ℕ} [NeZero N] {ω : ℂ}
    (f g : ZMod N → ℂ) :
    weylInner (weylClock ω f) g
        = weylInner f (weylClock ((starRingEnd ℂ) ω) g)
      ∧ weylInner (weylShift f) g
        = weylInner f (fun k => g (k + 1)) := by
  constructor
  · unfold weylInner weylClock
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, map_pow]
    ring
  · unfold weylInner weylShift
    have hterm : ∀ k : ZMod N,
        (starRingEnd ℂ) (f (k - 1)) * g k
          = (starRingEnd ℂ) (f (k - 1)) * g ((k - 1) + 1) := by
      intro k
      rw [sub_add_cancel]
    refine Eq.trans (Finset.sum_congr rfl (fun k _ => hterm k)) ?_
    let e : ZMod N ≃ ZMod N :=
      ⟨fun k => k - 1, fun k => k + 1,
        fun k => by simp, fun k => by simp⟩
    exact Equiv.sum_comp e
      (fun j => (starRingEnd ℂ) (f j) * g (j + 1))

/-- **`N = 2` self-adjointness** (declaration 5): at `ω = -1`
the clock and shift — the Pauli Z/X pair in Weyl clothing, no
rename credit — are each self-adjoint w.r.t. `weylInner`. -/
theorem weyl_N_two_selfAdjoint (f g : ZMod 2 → ℂ) :
    weylInner (weylClock (-1 : ℂ) f) g
        = weylInner f (weylClock (-1 : ℂ) g)
      ∧ weylInner (weylShift f) g
        = weylInner f (weylShift g) := by
  obtain ⟨hclock, hshift⟩ := weyl_adjoints (ω := (-1 : ℂ)) f g
  constructor
  · simpa using hclock
  · refine hshift.trans ?_
    congr 1
    funext k
    show g (k + 1) = g (k - 1)
    congr 1
    have h : ∀ j : ZMod 2, j + 1 = j - 1 := by decide
    exact h k

/-- **Concrete state** (declaration 6): `ψ = (1, i)/√2` on
`ZMod 2`, chosen seat data, disclosed (K-ROB-CHOSEN). The
`√2` is normalization of a chosen state, not a derived
constant and not `ħ` (K-WEYL-HBAR). -/
noncomputable def robertsonState : ZMod 2 → ℂ :=
  fun k => if k = 0 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    else Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

/-- **Expectations and variances at `ψ`** (declaration 7):
`⟪ψ, Zψ⟫ = ⟪ψ, Xψ⟫ = 0`, `⟪ψ, ψ⟫ = ⟪Zψ, Zψ⟫ = ⟪Xψ, Xψ⟫
= 1`, hence both variances
`Re ⟪Aψ, Aψ⟫ - ‖⟪ψ, Aψ⟫‖² = 1` exactly, for `Z = weylClock
(-1)` and `X = weylShift` (Pauli pair in Weyl clothing).
Chosen seat and state (K-ROB-CHOSEN). -/
theorem robertsonState_expectations_variances :
    weylInner robertsonState (weylClock (-1 : ℂ) robertsonState)
        = 0
      ∧ weylInner robertsonState (weylShift robertsonState) = 0
      ∧ weylInner robertsonState robertsonState = 1
      ∧ weylInner (weylClock (-1 : ℂ) robertsonState)
          (weylClock (-1 : ℂ) robertsonState) = 1
      ∧ weylInner (weylShift robertsonState)
          (weylShift robertsonState) = 1
      ∧ (weylInner (weylClock (-1 : ℂ) robertsonState)
            (weylClock (-1 : ℂ) robertsonState)).re
          - ‖weylInner robertsonState
              (weylClock (-1 : ℂ) robertsonState)‖ ^ 2 = 1
      ∧ (weylInner (weylShift robertsonState)
            (weylShift robertsonState)).re
          - ‖weylInner robertsonState
              (weylShift robertsonState)‖ ^ 2 = 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by
    decide
  have hsum : ∀ h : ZMod 2 → ℂ, ∑ k, h k = h 0 + h 1 := by
    intro h
    rw [huniv]
    simp [Finset.sum_insert, Finset.sum_singleton]
  set c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hc_def
  have hc2 : c ^ 2 = 1 / 2 := by
    have hc2r : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hc_def, ← Complex.ofReal_pow, hc2r]
    simp
  have hψ0 : robertsonState 0 = c := by
    simp [robertsonState, hc_def]
  have hψ1 : robertsonState 1 = Complex.I * c := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [robertsonState, hc_def, h10]
  have hv1 : (1 : ZMod 2).val = 1 := by decide
  have hZ0 : weylClock (-1 : ℂ) robertsonState 0 = c := by
    simp [weylClock, hψ0]
  have hZ1 : weylClock (-1 : ℂ) robertsonState 1
      = -(Complex.I * c) := by
    simp [weylClock, hψ1, hv1]
  have hX0 : weylShift robertsonState 0 = Complex.I * c := by
    have h : (0 : ZMod 2) - 1 = 1 := by decide
    simp [weylShift, h, hψ1]
  have hX1 : weylShift robertsonState 1 = c := by
    simp [weylShift, hψ0]
  have hconj_c : (starRingEnd ℂ) c = c := by
    simp [hc_def]
  have hconj_Ic : (starRingEnd ℂ) (Complex.I * c)
      = -(Complex.I * c) := by
    rw [map_mul, hconj_c]
    simp [Complex.conj_I]
  have hinner : ∀ a b : ZMod 2 → ℂ,
      weylInner a b
        = (starRingEnd ℂ) (a 0) * b 0
          + (starRingEnd ℂ) (a 1) * b 1 := by
    intro a b
    unfold weylInner
    exact hsum _
  have eZ : weylInner robertsonState
      (weylClock (-1 : ℂ) robertsonState) = 0 := by
    rw [hinner, hψ0, hψ1, hZ0, hZ1, hconj_c, hconj_Ic]
    have : c * c + -(Complex.I * c) * -(Complex.I * c) = 0 := by
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (c ^ 2) * hI
    exact this
  have eX : weylInner robertsonState (weylShift robertsonState)
      = 0 := by
    rw [hinner, hψ0, hψ1, hX0, hX1, hconj_c, hconj_Ic]
    ring
  have eψ : weylInner robertsonState robertsonState = 1 := by
    rw [hinner, hψ0, hψ1, hconj_c, hconj_Ic]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination 2 * hc2 - (c ^ 2) * hI
  have eZZ : weylInner (weylClock (-1 : ℂ) robertsonState)
      (weylClock (-1 : ℂ) robertsonState) = 1 := by
    rw [hinner, hZ0, hZ1, hconj_c]
    have hconj_neg : (starRingEnd ℂ) (-(Complex.I * c))
        = Complex.I * c := by
      rw [map_neg, hconj_Ic, neg_neg]
    rw [hconj_neg]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination 2 * hc2 - (c ^ 2) * hI
  have eXX : weylInner (weylShift robertsonState)
      (weylShift robertsonState) = 1 := by
    rw [hinner, hX0, hX1, hconj_c, hconj_Ic]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination 2 * hc2 - (c ^ 2) * hI
  refine ⟨eZ, eX, eψ, eZZ, eXX, ?_, ?_⟩ <;> simp [eZ, eX, eZZ, eXX]

/-- **Commutator expectation + non-vacuous Robertson, saturated**
(declaration 8, headline): `⟪ψ, (Z∘X - X∘Z) ψ⟫ = 2i` exactly
and `Var Z · Var X = 1 = (1/4) · ‖⟪ψ, [Z,X] ψ⟫‖²`, hence `≥`
with RHS `= 1 ≠ 0` — first non-vacuous Robertson bound in tree,
against BR-3's identically-zero RHS. K-ROB-CS-RENAME answered
on face: the general inequality is Cauchy–Schwarz and is not
claimed; the content is non-vacuity + saturation at this finite
seat. Chosen seat/state (K-ROB-CHOSEN); the value `1` is seat
normalization, not `ħ` (K-WEYL-HBAR). -/
theorem robertson_saturated_N_two :
    weylInner robertsonState
        (fun k => weylClock (-1 : ℂ) (weylShift robertsonState) k
          - weylShift (weylClock (-1 : ℂ) robertsonState) k)
      = 2 * Complex.I
    ∧ ((weylInner (weylClock (-1 : ℂ) robertsonState)
            (weylClock (-1 : ℂ) robertsonState)).re
          - ‖weylInner robertsonState
              (weylClock (-1 : ℂ) robertsonState)‖ ^ 2)
        * ((weylInner (weylShift robertsonState)
              (weylShift robertsonState)).re
            - ‖weylInner robertsonState
                (weylShift robertsonState)‖ ^ 2)
      = 1
    ∧ ((weylInner (weylClock (-1 : ℂ) robertsonState)
            (weylClock (-1 : ℂ) robertsonState)).re
          - ‖weylInner robertsonState
              (weylClock (-1 : ℂ) robertsonState)‖ ^ 2)
        * ((weylInner (weylShift robertsonState)
              (weylShift robertsonState)).re
            - ‖weylInner robertsonState
                (weylShift robertsonState)‖ ^ 2)
      = (1 / 4 : ℝ) * ‖weylInner robertsonState
          (fun k => weylClock (-1 : ℂ)
              (weylShift robertsonState) k
            - weylShift (weylClock (-1 : ℂ) robertsonState) k)‖ ^ 2
    ∧ (1 / 4 : ℝ) * ‖weylInner robertsonState
          (fun k => weylClock (-1 : ℂ)
              (weylShift robertsonState) k
            - weylShift (weylClock (-1 : ℂ) robertsonState) k)‖ ^ 2
        ≠ 0 := by
  obtain ⟨-, -, -, -, -, hvarZ, hvarX⟩ :=
    robertsonState_expectations_variances
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by
    decide
  have hsum : ∀ h : ZMod 2 → ℂ, ∑ k, h k = h 0 + h 1 := by
    intro h
    rw [huniv]
    simp [Finset.sum_insert, Finset.sum_singleton]
  set c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hc_def
  have hc2 : c ^ 2 = 1 / 2 := by
    have hc2r : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hc_def, ← Complex.ofReal_pow, hc2r]
    simp
  have hψ0 : robertsonState 0 = c := by
    simp [robertsonState, hc_def]
  have hψ1 : robertsonState 1 = Complex.I * c := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [robertsonState, hc_def, h10]
  have hv1 : (1 : ZMod 2).val = 1 := by decide
  have hcomm0 : weylClock (-1 : ℂ) (weylShift robertsonState) 0
        - weylShift (weylClock (-1 : ℂ) robertsonState) 0
      = 2 * (Complex.I * c) := by
    have h01 : (0 : ZMod 2) - 1 = 1 := by decide
    simp only [weylClock, weylShift, h01, hψ1, hv1,
      ZMod.val_zero, pow_zero, pow_one]
    ring
  have hcomm1 : weylClock (-1 : ℂ) (weylShift robertsonState) 1
        - weylShift (weylClock (-1 : ℂ) robertsonState) 1
      = -(2 * c) := by
    have h10 : (1 : ZMod 2) - 1 = 0 := by decide
    have h01 : (0 : ZMod 2) - 1 = 1 := by decide
    simp only [weylClock, weylShift, h10, hψ0, hv1,
      ZMod.val_zero, pow_zero, pow_one]
    ring
  have hconj_c : (starRingEnd ℂ) c = c := by
    simp [hc_def]
  have hconj_Ic : (starRingEnd ℂ) (Complex.I * c)
      = -(Complex.I * c) := by
    rw [map_mul, hconj_c]
    simp [Complex.conj_I]
  have hcomm : weylInner robertsonState
        (fun k => weylClock (-1 : ℂ) (weylShift robertsonState) k
          - weylShift (weylClock (-1 : ℂ) robertsonState) k)
      = 2 * Complex.I := by
    unfold weylInner
    rw [hsum]
    simp only []
    rw [hψ0, hψ1, hcomm0, hcomm1, hconj_c, hconj_Ic]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (4 * Complex.I) * hc2
  have hnorm : ‖(2 : ℂ) * Complex.I‖ ^ 2 = 4 := by
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [norm_mul, h2, Complex.norm_I]
    norm_num
  refine ⟨hcomm, by rw [hvarZ, hvarX]; norm_num, ?_, ?_⟩
  · rw [hvarZ, hvarX, hcomm, hnorm]
    norm_num
  · rw [hcomm, hnorm]
    norm_num

/-- **General-`N` obstruction** (declaration 9, failed
closure): if `conj ω ≠ ω` — e.g. a primitive root at `N ≥ 3` —
`weylClock ω` is NOT self-adjoint w.r.t. `weylInner`, witnessed
by the test vector supported at `k = 1`. Raw Weyl operators
yield a Robertson pair only at `N ≤ 2`; general `N` needs
Hermitian generators (chosen log branch / phase operator),
chosen data until derived. MT-TSTLT-1 not discharged. -/
theorem weylClock_not_selfAdjoint_of_conj_ne {N : ℕ} [NeZero N]
    (hN : 2 ≤ N) {ω : ℂ} (hω : (starRingEnd ℂ) ω ≠ ω) :
    ¬ ∀ f g : ZMod N → ℂ,
      weylInner (weylClock ω f) g = weylInner f (weylClock ω g) := by
  intro h
  have hv1 : (1 : ZMod N).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  let e1 : ZMod N → ℂ := fun k => if k = 1 then 1 else 0
  have hL : weylInner (weylClock ω e1) e1
      = (starRingEnd ℂ) ω := by
    unfold weylInner
    rw [Finset.sum_eq_single (1 : ZMod N)]
    · simp [e1, weylClock, hv1]
    · intro b _ hb
      simp [e1, hb]
    · simp
  have hR : weylInner e1 (weylClock ω e1) = ω := by
    unfold weylInner
    rw [Finset.sum_eq_single (1 : ZMod N)]
    · simp [e1, weylClock, hv1]
    · intro b _ hb
      simp [e1, hb]
    · simp
  exact hω (hL.symm.trans ((h e1 e1).trans hR))

/-- **Ceiling card** (declaration 10, definition, no theorem):
inner product + unitarity at general `N`; self-adjoint Pauli
Z/X pair and saturated non-vacuous Robertson `Var Z · Var X = 1
= (1/4)‖⟪ψ,[Z,X]ψ⟫‖²` at the chosen `N = 2`, `ψ = (1,i)/√2`
seat; general-`N` clock not self-adjoint when `conj ω ≠ ω`.
K-WEYL-HBAR / K-ROB-CHOSEN / K-ROB-CS-RENAME on face; conjugate
momentum seat, derived `ħ`, tunneling, Fourier duality still
open (MT-TSTLT-1 / MT-SLACK-1). NO CLAIM; dials 1/4, move 0. -/
def FiniteWeylRobertsonCeiling : Prop := True

end ThetLogos
