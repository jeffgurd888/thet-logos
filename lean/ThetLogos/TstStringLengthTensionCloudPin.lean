import Mathlib.Tactic
import ThetLogos.ModularVariance

/-!
# ThetLogos.TstStringLengthTensionCloudPin — TST string length/tension/cloud

Zero seeing 2026-12-12 17:16 EST, held in substance: 1-dimensional
string, length and tension determined by thermal charge separation,
Heisenberg uncertainty probability cloud. Scope:
`scope-tst-string-length-tension-cloud-2026-12-12.md`.
**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0.
Census unmoved at bank (16,989/871, ledger 262, fence
3580/3580).**

Governing ruling: **no theorem inherits more certainty than its
primitives warrant.** Conditions retained on the face; failed
closures recorded; no primitive proved from itself.

## Duplicate check (tree, 2026-12-12, per scope)

- `ThermalStringB0`: signature stipulated, no length/tension/cloud.
  Cited, not rebuilt.
- `TstChargeSeparatedStringPin`: boundary/interface from `ρ` sign
  partition; no length, tension, Gibbs cloud. Cited.
- `StringSeatPin`/`StringResponsePin`/`SpinChargeStringPin`: Gibbs
  over string configurations, bend/spin energies; no
  tension-as-ratio, no dipole length mean/variance formulas. Cited.
- `ModularVariance`: `gibbsProb`/`gibbsExpect`/`gibbsVar` API.
  Cited, never re-proved.
- `DiracGibbsBridgePin` (BR-3): Robertson RHS identically `0` at the
  chiral seat, bound vacuous. Cited as the uncertainty obstruction
  in declaration 10.
- Names `lengthLevels`/`separationEnergy`/`meanLength`/`cloudVar`
  have zero hits in-tree before this file (grep 2026-12-12).

New content: tension derived as the energy-increment /
length-increment ratio at a two-level dipole seat, closed-form
thermal mean length and cloud variance, and failed closures. Not a
rename of any of the above.

## Seat (finite, bare units, retained on face)

Separation `s : ℝ` (charge-separation magnitude, bare — no value,
no units claimed; the physical seat reads `s > 0`, theorems keep
the weakest hypothesis that carries them). Length levels
`L = ![0, s]`. Separation energy `E = ![0, s^2]` (quadratic
Dirichlet form at unit conductance `w = 1`, retained seat datum).
Gibbs cloud `p = gibbsProb E β` over `Fin 2`. `β` retained.

## What is proved

1. **Tension determined by separation** (decl 6): the ratio
   `(E 1 - E 0)/(L 1 - L 0)` equals `s` at every `s` (at `s = 0`
   both increments vanish and the ratio is junk `0 = s`), and
   `tension` is strictly monotone — larger separation, larger
   tension, no free tension parameter at this seat.
2. **Mean length closed form** (decl 7):
   `meanLength s β = s / (exp (β * s^2) + 1)` — the thermal cloud
   sits between the two length levels, pulled toward `0` as
   `β * s^2` grows.
3. **Cloud variance closed form + genuine spread** (decl 8):
   `cloudVar s β = s^2 * exp (β * s^2) / (exp (β * s^2) + 1)^2`,
   strictly positive whenever `s ≠ 0`, at every `β` — the cloud
   never collapses to a point at finite `β`.
4. **Hot seat** (decl 9): `β = 0` gives mean `s/2`, variance
   `s^2/4` — maximal-spread seat of the two-level cloud.
5. **Failed closures** (decl 10): (a) `s` alone does not determine
   mean length (`β = 0` vs `β = 1` at the same `s = 1` differ);
   (b) cloud-variance positivity is NOT an uncertainty principle:
   there is no positive universal floor `c` with
   `c ≤ cloudVar s β` at all seats, and no conjugate observable
   exists at this seat — per BR-3 the Robertson RHS is identically
   `0` at the chiral seat, so any `Δx · Δp ≥ ħ/2` statement here
   would be chosen, not derived. The kill fires; the cloud is
   Gibbs variance only.

## Kills on face

- K-TSTLT-RENAME: tension/length are not relabels — the ratio and
  the mean/variance formulas are proved from the seat data.
- K-TSTLT-CHOSEN: `s`, `β`, `w = 1`, and the quadratic form are
  retained seat data, not derived; the bare-unit identification
  `ℓ = s` is fenced, no units claimed.
- K-TSTLT-UNCERTAINTY: no Heisenberg principle claimed; cloud =
  Gibbs variance only (decl 10b).
- K-TSTLT-CONTINUUM: `Fin 2` seat; no continuum string, no `α'`,
  no spectrum.
- K-TSTLT-VALUE: no valued tension, length, or `ħ`.

## Open / frontier

MT-TSTLT-1: conjugate momentum seat + non-vacuous Robertson (needs
a noncommuting pair with nonzero commutator expectation — BR-3
shows the chiral seat fails). MT-TSTLT-2: length levels beyond
`Fin 2` / chain ordering (MT-TST-3 standing); tension from `w ≠ 1`
conductance generality.
-/

namespace ThetLogos

open ModularVariance

/-- **Length levels** (declaration 1, definition): the two length
levels of the dipole seat, `L = ![0, s]`, `s` the bare separation
magnitude (retained seat datum, no value, no units). -/
def lengthLevels (s : ℝ) : Fin 2 → ℝ := ![0, s]

/-- **Separation energy** (declaration 2, definition):
`E = ![0, s^2]`, the quadratic Dirichlet form at unit conductance
`w = 1` (retained seat datum, K-TSTLT-CHOSEN). -/
def separationEnergy (s : ℝ) : Fin 2 → ℝ := ![0, s ^ 2]

/-- **Tension** (declaration 3, definition): the
energy-increment / length-increment ratio between the two levels,
`(E 1 - E 0) / (L 1 - L 0)`. Defined as a ratio, not stipulated —
its value is declaration 6. -/
noncomputable def tension (s : ℝ) : ℝ :=
  (separationEnergy s 1 - separationEnergy s 0)
    / (lengthLevels s 1 - lengthLevels s 0)

/-- **Mean length** (declaration 4, definition): the Gibbs
expectation of the length observable under the cloud
`gibbsProb (separationEnergy s) β` (`ModularVariance` API cited). -/
noncomputable def meanLength (s β : ℝ) : ℝ :=
  gibbsExpect (separationEnergy s) β (lengthLevels s)

/-- **Cloud variance** (declaration 5, definition): the Gibbs
variance of the length observable — the spread of the thermal
cloud. Gibbs variance only, no uncertainty principle
(K-TSTLT-UNCERTAINTY). -/
noncomputable def cloudVar (s β : ℝ) : ℝ :=
  gibbsVar (separationEnergy s) β (lengthLevels s)

/-- **Tension determined by separation** (declaration 6):
`tension s = s` at every `s` (for `s ≠ 0` the ratio
`s^2 / s = s`; at `s = 0` the junk ratio `0 / 0 = 0 = s`), and
`tension` is strictly monotone. No free tension parameter exists
at this seat: separation fixes tension outright. -/
theorem tension_eq_and_strictMono :
    (∀ s : ℝ, tension s = s) ∧ StrictMono tension := by
  have h : ∀ s : ℝ, tension s = s := by
    intro s
    by_cases hs : s = 0
    · simp [tension, separationEnergy, lengthLevels, hs]
    · simp only [tension, separationEnergy, lengthLevels,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [sub_zero, sub_zero]
      exact (div_eq_iff hs).mpr (by ring)
  exact ⟨h, fun a b hab => by rw [h a, h b]; exact hab⟩

/-- **Mean length closed form** (declaration 7):
`meanLength s β = s / (exp (β * s^2) + 1)`. The cloud mean is the
upper length level weighted by its Gibbs probability
`1 / (exp (β * s^2) + 1)`. -/
theorem meanLength_eq (s β : ℝ) :
    meanLength s β = s / (Real.exp (β * s ^ 2) + 1) := by
  have ha : (0:ℝ) < Real.exp (β * s ^ 2) := Real.exp_pos _
  have h1 : Real.exp (β * s ^ 2) + 1 ≠ 0 := by positivity
  simp only [meanLength, gibbsExpect, gibbsProb, partSum,
    separationEnergy, lengthLevels, Fin.sum_univ_two,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [show (-(β * (0:ℝ))) = 0 by ring, Real.exp_zero,
    show (-(β * s ^ 2)) = -(β * s ^ 2) from rfl, Real.exp_neg]
  field_simp; ring

/-- **Cloud variance closed form + genuine spread**
(declaration 8): `cloudVar s β = s^2 * exp (β * s^2) /
(exp (β * s^2) + 1)^2`, and `0 < cloudVar s β` whenever
`s ≠ 0`, at every `β` — the cloud has genuine spread at every
finite inverse temperature. -/
theorem cloudVar_eq_and_pos (s β : ℝ) :
    cloudVar s β
        = s ^ 2 * Real.exp (β * s ^ 2) / (Real.exp (β * s ^ 2) + 1) ^ 2
      ∧ (s ≠ 0 → 0 < cloudVar s β) := by
  have ha : (0:ℝ) < Real.exp (β * s ^ 2) := Real.exp_pos _
  have h1 : Real.exp (β * s ^ 2) + 1 ≠ 0 := by positivity
  have hmean := meanLength_eq s β
  have heq : cloudVar s β
      = s ^ 2 * Real.exp (β * s ^ 2) / (Real.exp (β * s ^ 2) + 1) ^ 2 := by
    simp only [cloudVar, gibbsVar, gibbsExpect, gibbsProb, partSum,
      separationEnergy, lengthLevels, Fin.sum_univ_two,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show (-(β * (0:ℝ))) = 0 by ring, Real.exp_zero, Real.exp_neg]
    -- the inner expectation is `meanLength s β` unfolded; rewrite
    -- it via the closed form before clearing denominators
    have hinner : (1 / (1 + (Real.exp (β * s ^ 2))⁻¹)) * 0
        + ((Real.exp (β * s ^ 2))⁻¹ / (1 + (Real.exp (β * s ^ 2))⁻¹)) * s
        = s / (Real.exp (β * s ^ 2) + 1) := by
      field_simp; ring
    rw [hinner]
    field_simp; ring
  refine ⟨heq, fun hs => ?_⟩
  rw [heq]
  exact div_pos (mul_pos (sq_pos_of_ne_zero hs) ha)
    (pow_pos (by positivity) 2)

/-- **Hot seat** (declaration 9): at `β = 0` the cloud is uniform
over the two levels — mean `s / 2`, variance `s^2 / 4`, the
maximal-spread seat of the two-level cloud. -/
theorem beta_zero (s : ℝ) :
    meanLength s 0 = s / 2 ∧ cloudVar s 0 = s ^ 2 / 4 := by
  constructor
  · rw [meanLength_eq]
    simp only [zero_mul, Real.exp_zero]
    ring
  · rw [(cloudVar_eq_and_pos s 0).1]
    simp only [zero_mul, Real.exp_zero]
    ring

/-- **Failed closures** (declaration 10):
(a) `s` alone does not determine mean length — at the same
separation `s = 1`, `β = 0` and `β = 1` give different means, so
the cloud mean is a function of `(s, β)`, never of `s` alone.
(b) Heisenberg seat card: cloud-variance positivity is NOT an
uncertainty principle. There is no positive universal floor `c`
bounding `cloudVar` below at all seats (at `β = 0`,
`s = Real.sqrt c` the variance is `c / 4 < c`), no conjugate
observable exists at this seat, and per BR-3
(`DiracGibbsBridgePin`) the Robertson RHS is identically `0` at
the chiral seat — any `Δx · Δp ≥ ħ/2` statement here would be
chosen, not derived. K-TSTLT-UNCERTAINTY fires; MT-TSTLT-1 open. -/
theorem failed_closures :
    meanLength 1 0 ≠ meanLength 1 1
      ∧ ¬ ∃ c : ℝ, 0 < c ∧ ∀ s β : ℝ, s ≠ 0 → c ≤ cloudVar s β := by
  constructor
  · rw [(beta_zero 1).1, meanLength_eq]
    simp only [one_pow, mul_one]
    have he : (1:ℝ) < Real.exp 1 := by
      have := Real.add_one_le_exp (1:ℝ)
      linarith
    have hpos : (0:ℝ) < Real.exp 1 + 1 := by positivity
    intro h
    have h2 : (1:ℝ) / (Real.exp 1 + 1) < 1 / 2 := by
      apply one_div_lt_one_div_of_lt (by norm_num)
      linarith
    rw [← h] at h2
    norm_num at h2
  · rintro ⟨c, hc, hfloor⟩
    have hs : Real.sqrt c ≠ 0 := by
      exact Real.sqrt_ne_zero'.mpr hc
    have h := hfloor (Real.sqrt c) 0 hs
    rw [(beta_zero (Real.sqrt c)).2, Real.sq_sqrt (le_of_lt hc)] at h
    linarith

end ThetLogos
