import Mathlib.Tactic
import ThetLogos.OGResponsePin
import ThetLogos.OGResponse

namespace ThetLogos

/-!
# ThetLogos.OGResponseCompositionPin — EV5-1, the composition factorization

**Commission:** Brick EV5-1 of the MT-EV-5 scope
(`mt-ev5-response-law-scope-2026-12-09.md`, §§2, 3, 5), the first
brick of EV-B2 step (i) on the Road to Claim map. Built at lane
grade in an isolated worktree; census moves only at parent
integration.

**Grade, on the face: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4,
dials move 0.** Dial 2 stands at Gate 1 of 4 on its own record;
the D2 register (D2-0..D2-6) closes only by P-D2 audit, which no
brick performs.

## What this pin proves

Over the OG-RL line's frozen apparatus (`OGResponsePin`, Zero's
rulings of 2026-11-17; content landed in `OGResponse`): the
charged action factors as

`ogChargedAction D B q σ n x = B.m * ogAction D ⟨1⟩ n x
  − q * ∑ k, ogChargePotential D σ (x k)`

(declaration 1), so charged stationarity for bodies `B B'` and
charges `q q'` with `q * B'.m = q' * B.m` coincide exactly
(declaration 2) — the charged response factors exactly through
the composition ratio `q/m` — and the factorization is sharp at
the pin's witness datum (declaration 3, assembled by citing
`og_countermodel`, never re-proved).

## Circularity trace (scope §3, summarized)

- I1: `OGResponseDatum`, `OGBody`, `ogAction`, `ogStationary` —
  frozen by Zero's 2026-11-17 rulings in `OGResponsePin`; cited,
  not chosen. **Passes.**
- I2: `ogChargedAction`, `ogChargedStationary`,
  `ogChargePotential` — the pin's own countermodel apparatus,
  frozen in the same rulings; this brick adds no channel.
  **Passes.**
- I3: `ogAction_scaling`, `og_countermodel` — landed theorems of
  `OGResponse`; cited, never re-proved (K-EV5-DUP). **Passes.**
- I4: the ratio `q/m` is NOT an input: it is what declaration 2
  proves the response factors through. The action's mass term
  scales with `m`, its charge term does not scale at all, so the
  ratio is the scaling structure's forced joint invariant;
  `ogChargedStationary` is defined without any ratio, and the
  factorization could have failed. **Passes.**
- I5: no measured η, no MICROSCOPE bound, no dataset value
  enters the dependency cone. **Passes by absence.**
- I6: no new body field or datum extension is taken; the
  composition variable is carried as the charged action's
  body-side parameter, exactly as the pin made it.

## Pre-registered kills (scope §5, carried on the face)

- **K-EV5-CHOSEN** — fires on any form of this program whose
  composition variable, channel, kernel, or criterion is chosen,
  fitted, or stipulated rather than taken from the OG-RL line's
  frozen apparatus and landed theorems.
- **K-EV5-COSTUME** — fires on any presentation of OG-RL's
  already-landed universality (mass alone) as MT-EV-5 content:
  MT-EV-5's content here is the joint `(m, q)` factorization and
  its sharpness, nothing earlier.
- **K-EV5-CONTACT** — fires on any text citing this pin or its
  η-criterion as an equivalence-principle result, a measured η,
  empirical progress, validation, or evidence toward any dial.
- **K-EV5-BAND** — fires on any claim of a nonzero-width band or
  a κ band from this brick: none is printed; the criterion is
  exact.
- **K-EV5-DUP** — fires if this brick re-proves a landed theorem
  instead of citing it (`og_universality`, `og_countermodel`,
  `ogAction_scaling`, the EL form are cited, never re-proved).

The standing **K-OG-RL-*** registry (AMEND, SHADOW, UNIV,
SECOND, VAC, SIGN, STRIP, SCOPE) and the **K-OG-*** registry
apply in full, unamended.

## Contents (4 declarations)

- `ogChargedAction_factor` — the charged action, factored.
- `ogChargedStationary_ratio_congr` — **the factorization**:
  charged stationarity depends on `(m, q)` only through `q/m`.
- `ogChargedStationary_eta_witness` — **sharpness**, by citation
  of `og_countermodel` at the witness datum.
- `OGResponseCompositionCeiling` — the ceiling card.
-/

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- **The charged action, factored.** The charged action of a
body `B` of mass `m` is the mass times the unit-mass body's
uncharged action, minus `q` times the charge-potential sum: the
mass enters only as the single scalar factor on the uncharged
part (via the landed `ogAction_scaling` at the unit-mass body),
and the charge sum is already mass-free by the pin's frozen
definition of `ogChargedAction`. -/
theorem ogChargedAction_factor (D : OGResponseDatum V)
    (B : OGBody V) (q : ℝ) (σ : V → ℝ) (n : ℕ)
    (x : Fin (n + 1) → V) :
    ogChargedAction D B q σ n x =
      B.m * ogAction D (⟨1, one_pos⟩ : OGBody V) n x -
        q * ∑ k, ogChargePotential D σ (x k) := by
  have hbody : (⟨B.m * 1, mul_pos B.hm one_pos⟩ : OGBody V) = B := by
    obtain ⟨m, hm⟩ := B
    simp
  have hscale := ogAction_scaling D (⟨1, one_pos⟩ : OGBody V)
    B.hm n x
  rw [hbody] at hscale
  unfold ogChargedAction
  rw [hscale]
  congr 1
  rw [Finset.mul_sum]

/-- **THE FACTORIZATION.** For bodies `B B'` and charges `q q'`
with `q * B'.m = q' * B.m` (the cross-multiplied form of
`q / B.m = q' / B'.m`, stated without division), charged
stationarity under `(B, q)` is charged stationarity under
`(B', q')`, for every datum, second field, step count, and
path: the two charged actions are positive scalar multiples of
one another family-by-family — `B'.m • A_B = B.m • A_B'` by
declaration 1 and the hypothesis — so every variational
inequality of one is an inequality of the other. The charged
response at this seat factors exactly through the composition
ratio `q/m`, proved, not stipulated. -/
theorem ogChargedStationary_ratio_congr (D : OGResponseDatum V)
    (B B' : OGBody V) (q q' : ℝ) (h : q * B'.m = q' * B.m)
    (σ : V → ℝ) (n : ℕ) (x : Fin (n + 1) → V) :
    ogChargedStationary D B q σ n x ↔
      ogChargedStationary D B' q' σ n x := by
  have key : ∀ z : Fin (n + 1) → V,
      B'.m * ogChargedAction D B q σ n z =
        B.m * ogChargedAction D B' q' σ n z := by
    intro z
    rw [ogChargedAction_factor D B q σ n z,
      ogChargedAction_factor D B' q' σ n z]
    linear_combination
      - (∑ k, ogChargePotential D σ (z k)) * h
  constructor
  · intro hst k hk1 hk2 y
    have h' := hst k hk1 hk2 y
    have hscaled : B.m * ogChargedAction D B' q' σ n
          (Function.update x k y) ≥
        B.m * ogChargedAction D B' q' σ n x := by
      rw [← key (Function.update x k y), ← key x]
      exact mul_le_mul_of_nonneg_left h' B'.hm.le
    exact le_of_mul_le_mul_left hscaled B.hm
  · intro hst k hk1 hk2 y
    have h' := hst k hk1 hk2 y
    have hscaled : B'.m * ogChargedAction D B q σ n
          (Function.update x k y) ≥
        B'.m * ogChargedAction D B q σ n x := by
      rw [key (Function.update x k y), key x]
      exact mul_le_mul_of_nonneg_left h' B.hm.le
    exact le_of_mul_le_mul_left hscaled B'.hm

/-- **SHARPNESS.** At the pin's Fin 2 witness datum, with
`σ = ogWitnessDatum.ρ` and `n = 2`, there exist one body `B`,
charges `q₁ ≠ q₂`, and a path `x` stationary under `q₁` and not
under `q₂`: since the body is one and its mass is positive,
`q₁ ≠ q₂` gives `q₁ / B.m ≠ q₂ / B.m` — bodies whose
composition ratios differ can differ in response, at a named
datum, in-tree. Assembled by pure citation of the landed
`og_countermodel` (its statement IS this form at the witness
datum); nothing is re-proved (K-EV5-DUP). Declarations 2 and 3
together are the η-criterion at this seat: stationary-path sets
agree whenever the ratios agree (everywhere), and can disagree
when they differ (witnessed). -/
theorem ogChargedStationary_eta_witness :
    ∃ (B : OGBody (Fin 2)) (q₁ q₂ : ℝ) (x : Fin (2 + 1) → Fin 2),
      q₁ ≠ q₂ ∧
        ogChargedStationary ogWitnessDatum B q₁
          ogWitnessDatum.ρ 2 x ∧
        ¬ ogChargedStationary ogWitnessDatum B q₂
          ogWitnessDatum.ρ 2 x :=
  og_countermodel

/-- **The ceiling card** (definition, no theorem). T5 · NO
CLAIM · DIAL-INELIGIBLE · dials 1/4, dials move 0. This pin
proves that the charged response of the OG-RL seat factors
exactly through the composition ratio q/m of the body, and
that the factorization is sharp at the pin's witness datum. It
prints NO band of nonzero width and no κ band: the criterion is
exact, and whether MT-EV-5's 'band' wording accepts the exact
form is a register decision, not this pin's. It identifies
nothing with the measured Eötvös parameter or any dataset:
MICROSCOPE / Eöt-Wash / ¹⁸⁰ᵐTa judge EV-B2's step (iii), which
this pin is not. The D2 register (D2-0..D2-6) closes only by
P-D2 audit, which no brick performs; Dial 2 stands at Gate 1 of
4 on its own record. The uncharged universality of OG-RL-2
stands untouched on its own record and is not re-graded by
this pin. -/
def OGResponseCompositionCeiling : Prop :=
  True

end ThetLogos
