import Mathlib.Tactic
import ThetLogos.ThermalizationBridgePin
import ThetLogos.GreenKubo

/-!
# ThetLogos.OnsagerFDTBridgePin — BR-R Onsager–FDT response

BR-R Onsager reciprocity / fluctuation–dissipation brick, banked
lane-grade 2026-12-12. Scope:
`scope-bridge-lineup-completeness-2026-12-12.md` (BR-R).
**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0.
Census unmoved at bank (16,989/871, ledger 262).**

Governing ruling: **no theorem inherits more certainty than its
primitives warrant.** Conditions are retained on the face. The
response coefficient is *defined* from the time-ordered
equilibrium correlation (decl 3), which is NOT symmetric on its
face; symmetry is earned only under detailed balance (decl 4),
and the coefficient earns the name "response" only by being
identified with the actual derivative of a Gibbs-tilted mean
(decl 6). Invariance without detailed balance does not suffice
(decl 8, proved countermodel), and one-step response need not
be dissipative even under detailed balance (decl 9, proved
obstruction).

## Duplicate check (firsthand, tree grep 2026-12-12)

`Onsager`, `reciprocity`, `eqCorr`, `onsagerCoeff`,
`tiltedMean` have zero content hits in-tree (the lineup audit's
absent list: reciprocity and fluctuation–dissipation do not
stand). Standing piers cited, never re-proved:

- BR-T `ThermalizationBridgePin` (commit `7b37b7c92`) —
  `DetailedBalance`, `detailedBalance_fixes`, `heatBathChannel`
  and its card. Detailed balance is BR-T's datum, spent here,
  never re-derived.
- `GreenKubo.gkSum_eq_diffusivity` — the Kubo sum of lag
  covariances equals Rung-1 diffusivity, cited in decl 9 as
  the standing seat where summed-correlation dissipation
  lives; never re-proved, and decl 9 shows why the sum (not
  the one-step coefficient) is the dissipative object.
- `channelApply`, `IsStochasticChannel`, `IsProbWeight`
  (`GibbsChannelPin`, `FiniteEntropy`) — cited.

## What is proved (finite seat)

Seat: finite `ι`, channel `T : ι → ι → ℝ` (`T j i` = weight
of `i → j`, BR-0/BR-T convention), equilibrium weight `v`,
observables `A B : ι → ℝ`, inverse-temperature seat datum `β`.

1. **Time-ordered equilibrium correlation** (decls 1–3):
   `eqCorr T v A B = ∑ i j, v i · T j i · A j · B i` is
   `⟨A(X₁) B(X₀)⟩` — `B` at the earlier time, `A` one step
   later. The definition is visibly time-asymmetric; nothing
   in it forces `eqCorr T v A B = eqCorr T v B A`. The
   Onsager coefficient is the connected form
   `L(A,B) = β·(eqCorr T v A B − ⟨A⟩_v·⟨B⟩_v)`.
2. **Onsager reciprocity under detailed balance** (decl 4):
   if `T` satisfies BR-T detailed balance w.r.t. `v`, then
   `eqCorr T v A B = eqCorr T v B A` and `L(A,B) = L(B,A)`.
   Symmetry is a theorem spending detailed balance termwise,
   not a property of the definition (K-BRR-RENAME).
3. **FDT: response = β · correlation decay** (decls 5–6):
   tilt the equilibrium by a force `f` coupled to `B`,
   `v_f i ∝ v i · exp(β·B i·f)`, run one channel step, and
   read the mean of `A` (`tiltedMean`, decl 5). Its
   derivative at `f = 0` — the linear response, computed,
   not postulated — equals `L(A,B)`, provided `v` is a
   probability weight fixed by `T` (invariance retained;
   detailed balance is one earned route to it, BR-T cited).
   So the response to a force on `B` is `β` times the
   connected equilibrium correlation of `A` one step after
   `B`: fluctuation–dissipation at the finite seat.
4. **Correlation decay at the heat-bath seat** (decl 7): for
   BR-T's resampling mixture `heatBathChannel α v`,
   `L(A,B) = (1 − α)·β·(⟨A·B⟩_v − ⟨A⟩_v·⟨B⟩_v)` — the
   static susceptibility `β·Cov_v(A,B)` decayed by the
   explicit factor `1 − α` over the step, strictly smaller
   when `β > 0`, `0 < α < 1`, `Cov_v(A,B) > 0`; and `L` is
   symmetric there (detailed balance cited from BR-T's card).
5. **Counterexample without detailed balance** (decl 8): the
   cyclic shift on `Fin 3` with uniform `v` is stochastic
   and fixes `v`, yet does NOT satisfy detailed balance, and
   `L(![1,0,0], ![0,1,0]) = −1/9 ≠ 2/9 = L(![0,1,0], ![1,0,0])`
   at `β = 1`. Invariance alone does not earn reciprocity;
   detailed balance is load-bearing, not decoration.
6. **Failed closure: no one-step positivity** (decl 9): the
   flip channel on `Fin 2` with uniform `v` satisfies
   detailed balance, yet `L(A,A) = −1 < 0` for `A = ![1,−1]`
   at `β = 1`. The one-step coefficient is not a dissipation
   rate and `σ ≥ 0` is not read off it; the dissipative
   summed-correlation statement is Green–Kubo's, cited.

## Kills / fences, on the face

- **K-BRR-RENAME**: symmetry by definition of `L` would be a
  rename; here `L` is built from the time-ordered correlation
  and decl 8 exhibits a seat where `L(A,B) ≠ L(B,A)`, so
  decl 4's symmetry has content exactly where detailed
  balance holds. Likewise decl 6 identifies `L` with a
  computed derivative; `L` is not merely *called* response.
- **K-BRR-CHOSEN**: `β`, `v`, `T`, `A`, `B`, `α` are seat
  data. The force coupling is the Gibbs tilt along `B`
  (retained coupling form, decl 5); no physical force,
  temperature, flux, or timescale is derived or valued, and
  no observable is identified with a physical current.
- **K-BRR-PARITY**: observables are treated as even under
  time reversal. Casimir sign factors for odd observables
  are not constructed and not claimed; reciprocity here is
  the even–even finite form only.
- **K-BRR-LIMIT**: one channel step, finite seat. No
  continuum Kubo integral, no Johnson–Nyquist clause (that
  is BR-4's, via this brick), no transport cross-terms
  (BR-X), no entropy-production positivity from `L` alone
  (decl 9). Green–Kubo is cited, never re-proved.
- σ remains entropy *production* (Second-Law Layer Ruling),
  never a synonym; no `c`/`ℏ`/`G`/`k_B` values anywhere.
-/

namespace ThetLogos

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- **Equilibrium mean** (declaration 1, definition):
`eqMean v A = ∑ i, v i · A i`. A definition; it asserts
nothing. -/
def eqMean (v A : ι → ℝ) : ℝ :=
  ∑ i, v i * A i

/-- **Time-ordered equilibrium correlation** (declaration 2,
definition): `eqCorr T v A B = ∑ i j, v i · T j i · A j · B i`
— `B` read at the earlier state `i`, `A` read one channel
step later at `j`, weighted by the equilibrium `v` and the
transition `T j i`. Visibly time-asymmetric on its face:
nothing in the definition forces symmetry in `A, B`
(K-BRR-RENAME; decl 8 separates). -/
def eqCorr (T : ι → ι → ℝ) (v A B : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * T j i * A j * B i

/-- **Onsager response coefficient** (declaration 3,
definition): `L(A,B) = β·(eqCorr T v A B − ⟨A⟩_v·⟨B⟩_v)`,
`β` times the connected one-step equilibrium correlation.
Defined from the correlation, not from a response experiment;
decl 6 earns the name by identifying it with the derivative
of the Gibbs-tilted mean. `β` is seat data (K-BRR-CHOSEN). -/
def onsagerCoeff (T : ι → ι → ℝ) (v : ι → ℝ) (β : ℝ)
    (A B : ι → ℝ) : ℝ :=
  β * (eqCorr T v A B - eqMean v A * eqMean v B)

/-- **Onsager reciprocity under detailed balance**
(declaration 4): if `T` satisfies BR-T detailed balance
w.r.t. `v` (retained datum, spent termwise), then the
time-ordered correlation is symmetric,
`eqCorr T v A B = eqCorr T v B A`, and hence the Onsager
coefficient is reciprocal, `L(A,B) = L(B,A)` for every `β`.
Route: swap the finite sums and rewrite each pairwise flux
`v j · T i j = v i · T j i` by detailed balance. Symmetry is
proved, not defined (K-BRR-RENAME); decl 8 shows it fails
without detailed balance even when `v` is invariant.
Even observables only (K-BRR-PARITY). -/
theorem onsager_reciprocity_of_detailedBalance
    {T : ι → ι → ℝ} {v A B : ι → ℝ} {β : ℝ}
    (hDB : DetailedBalance T v) :
    eqCorr T v A B = eqCorr T v B A ∧
    onsagerCoeff T v β A B = onsagerCoeff T v β B A := by
  have hcorr : eqCorr T v A B = eqCorr T v B A := by
    show (∑ i, ∑ j, v i * T j i * A j * B i)
      = ∑ i, ∑ j, v i * T j i * B j * A i
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    have h := hDB j i
    -- h : v j * T i j = v i * T j i
    calc v i * T j i * A j * B i
        = (v j * T i j) * A j * B i := by rw [← h]
      _ = v j * T i j * B i * A j := by ring
  exact ⟨hcorr, by
    show β * (eqCorr T v A B - eqMean v A * eqMean v B)
      = β * (eqCorr T v B A - eqMean v B * eqMean v A)
    rw [hcorr, mul_comm (eqMean v A) (eqMean v B)]⟩

/-- **Gibbs-tilted one-step mean** (declaration 5,
definition): tilt the equilibrium `v` by force `f` coupled
to observable `B`, `v_f i = v i · exp((β·B i)·f) / Z(f)`,
run one channel step `T`, and read the mean of `A`. The
coupling form is retained seat data (K-BRR-CHOSEN); decl 6
computes its derivative at `f = 0`. -/
noncomputable def tiltedMean (T : ι → ι → ℝ) (v : ι → ℝ)
    (β : ℝ) (A B : ι → ℝ) (f : ℝ) : ℝ :=
  ∑ j, A j * channelApply T
    (fun i => v i * Real.exp ((β * B i) * f)
      / ∑ k, v k * Real.exp ((β * B k) * f)) j

/-- **Fluctuation–dissipation at the finite seat**
(declaration 6): the linear response — the derivative at
`f = 0` of the Gibbs-tilted one-step mean of `A` under a
force coupled to `B` (decl 5) — equals the Onsager
coefficient `L(A,B) = β·(eqCorr T v A B − ⟨A⟩_v·⟨B⟩_v)`,
provided `v` is a probability weight fixed by `T`
(invariance retained on the face; detailed balance is one
earned route to it via BR-T's `detailedBalance_fixes`,
cited, not re-proved). Response is thereby `β` times the
connected equilibrium correlation decay over one step,
computed from the tilt, never postulated (K-BRR-RENAME).
No positivity is claimed for `L` (decl 9). -/
theorem fdt_tiltedMean_hasDerivAt
    {T : ι → ι → ℝ} {v A B : ι → ℝ} {β : ℝ}
    (hv : IsProbWeight v) (hfix : channelApply T v = v) :
    HasDerivAt (tiltedMean T v β A B)
      (onsagerCoeff T v β A B) 0 := by
  -- Numerator and partition function of the tilted mean.
  set c : ι → ℝ := fun i => (∑ j, A j * T j i) * v i with hc
  set N : ℝ → ℝ := fun f =>
    ∑ i, c i * Real.exp ((β * B i) * f) with hN
  set Z : ℝ → ℝ := fun f =>
    ∑ i, v i * Real.exp ((β * B i) * f) with hZ
  have hfun : tiltedMean T v β A B = fun f => N f / Z f := by
    funext f
    show (∑ j, A j * (∑ i, T j i
        * (v i * Real.exp ((β * B i) * f) / Z f)))
      = (∑ i, c i * Real.exp ((β * B i) * f)) / Z f
    calc (∑ j, A j * (∑ i, T j i
            * (v i * Real.exp ((β * B i) * f) / Z f)))
        = ∑ j, ∑ i, A j * (T j i
            * (v i * Real.exp ((β * B i) * f) / Z f)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
      _ = ∑ i, ∑ j, A j * (T j i
            * (v i * Real.exp ((β * B i) * f) / Z f)) :=
          Finset.sum_comm
      _ = ∑ i, c i * Real.exp ((β * B i) * f) / Z f := by
          apply Finset.sum_congr rfl
          intro i _
          have hterm : ∀ j : ι,
              A j * (T j i * (v i * Real.exp ((β * B i) * f) / Z f))
                = (A j * T j i)
                  * ((v i * Real.exp ((β * B i) * f)) / Z f) :=
            fun j => by ring
          rw [Finset.sum_congr rfl (fun j _ => hterm j),
            ← Finset.sum_mul]
          show (∑ j, A j * T j i)
              * ((v i * Real.exp ((β * B i) * f)) / Z f)
            = c i * Real.exp ((β * B i) * f) / Z f
          rw [hc]
          ring
      _ = (∑ i, c i * Real.exp ((β * B i) * f)) / Z f := by
          rw [Finset.sum_div]
  -- Derivatives of the finite exponential sums at `f = 0`.
  have hexp : ∀ a : ℝ,
      HasDerivAt (fun f : ℝ => Real.exp (a * f)) a 0 := by
    intro a
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).exp
  have hN' : HasDerivAt N (∑ i, c i * (β * B i)) 0 := by
    show HasDerivAt (fun f => ∑ i, c i * Real.exp ((β * B i) * f))
      (∑ i, c i * (β * B i)) 0
    apply HasDerivAt.fun_sum
    intro i _
    simpa using (hexp (β * B i)).const_mul (c i)
  have hZ' : HasDerivAt Z (∑ i, v i * (β * B i)) 0 := by
    show HasDerivAt (fun f => ∑ i, v i * Real.exp ((β * B i) * f))
      (∑ i, v i * (β * B i)) 0
    apply HasDerivAt.fun_sum
    intro i _
    simpa using (hexp (β * B i)).const_mul (v i)
  have hZ0 : Z 0 = 1 := by
    show (∑ i, v i * Real.exp ((β * B i) * (0 : ℝ))) = 1
    simp [hv.2]
  have hN0 : N 0 = eqMean v A := by
    show (∑ i, c i * Real.exp ((β * B i) * (0 : ℝ))) = eqMean v A
    simp only [mul_zero, Real.exp_zero, mul_one]
    show (∑ i, (∑ j, A j * T j i) * v i) = ∑ j, v j * A j
    have hexp : ∀ i : ι, (∑ j, A j * T j i) * v i
        = ∑ j, A j * T j i * v i :=
      fun i => Finset.sum_mul _ _ _
    rw [Finset.sum_congr rfl (fun i _ => hexp i),
      Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have hfixj : (∑ i, T j i * v i) = v j := congrFun hfix j
    calc (∑ i, A j * T j i * v i)
        = A j * ∑ i, T j i * v i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = v j * A j := by rw [hfixj]; ring
  have hN'val : (∑ i, c i * (β * B i)) = β * eqCorr T v A B := by
    show (∑ i, (∑ j, A j * T j i) * v i * (β * B i))
      = β * ∑ i, ∑ j, v i * T j i * A j * B i
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum,
      show (∑ j, A j * T j i) * v i * (β * B i)
          = ∑ j, (A j * T j i) * (v i * (β * B i)) from by
        rw [mul_assoc, Finset.sum_mul]]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hZ'val : (∑ i, v i * (β * B i)) = β * eqMean v B := by
    show (∑ i, v i * (β * B i)) = β * ∑ i, v i * B i
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hquot := hN'.div hZ' (by rw [hZ0]; norm_num)
  rw [hfun]
  convert hquot using 1
  show onsagerCoeff T v β A B
    = ((∑ i, c i * (β * B i)) * Z 0
      - N 0 * (∑ i, v i * (β * B i))) / Z 0 ^ 2
  rw [hZ0, hN0, hN'val, hZ'val]
  show β * (eqCorr T v A B - eqMean v A * eqMean v B)
    = (β * eqCorr T v A B * 1
      - eqMean v A * (β * eqMean v B)) / 1 ^ 2
  ring

/-- **Correlation decay at the BR-T heat-bath seat**
(declaration 7): for the resampling mixture
`heatBathChannel α v` with `0 < α < 1` and probability
weight `v`, the Onsager coefficient is the static
susceptibility decayed by the explicit factor `1 − α`,
`L(A,B) = (1 − α)·β·(⟨A·B⟩_v − ⟨A⟩_v·⟨B⟩_v)`, strictly
below the static value `β·Cov_v(A,B)` when `β > 0` and
`Cov_v(A,B) > 0`; and `L` is reciprocal there, detailed
balance cited from BR-T's `heatBathChannel_card`, never
re-proved. `α` is chosen seat data (K-BRR-CHOSEN). -/
theorem heatBath_onsager_decay
    {α β : ℝ} {v A B : ι → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hv : IsProbWeight v) :
    onsagerCoeff (heatBathChannel α v) v β A B
      = (1 - α) * (β * ((∑ i, v i * (A i * B i))
          - eqMean v A * eqMean v B)) ∧
    (0 < β → 0 < (∑ i, v i * (A i * B i))
        - eqMean v A * eqMean v B →
      onsagerCoeff (heatBathChannel α v) v β A B
        < β * ((∑ i, v i * (A i * B i))
            - eqMean v A * eqMean v B)) ∧
    onsagerCoeff (heatBathChannel α v) v β A B
      = onsagerCoeff (heatBathChannel α v) v β B A := by
  obtain ⟨-, hDB, -, -, -⟩ := heatBathChannel_card hα0 hα1 hv
  have hcorr : eqCorr (heatBathChannel α v) v A B
      = (1 - α) * (∑ i, v i * (A i * B i))
        + α * (eqMean v A * eqMean v B) := by
    show (∑ i, ∑ j, v i * heatBathChannel α v j i * A j * B i)
      = (1 - α) * (∑ i, v i * (A i * B i))
        + α * (eqMean v A * eqMean v B)
    have hinner : ∀ i : ι,
        (∑ j, v i * heatBathChannel α v j i * A j * B i)
          = (1 - α) * (v i * (A i * B i))
            + α * eqMean v A * (v i * B i) := by
      intro i
      have hexp : ∀ j : ι,
          v i * heatBathChannel α v j i * A j * B i
            = (1 - α) * (v i * B i)
                * (if j = i then A j else 0)
              + α * (v i * B i) * (v j * A j) := by
        intro j
        show v i * ((1 - α) * (if j = i then (1 : ℝ) else 0)
            + α * v j) * A j * B i = _
        by_cases h : j = i
        · subst h
          simp
          ring
        · rw [if_neg h, if_neg h]
          ring
      rw [Finset.sum_congr rfl (fun j _ => hexp j),
        Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
      have hdelta : (∑ j, (if j = i then A j else (0 : ℝ)))
          = A i := by
        rw [Finset.sum_ite_eq' Finset.univ i A]
        simp
      rw [hdelta]
      show (1 - α) * (v i * B i) * A i
          + α * (v i * B i) * eqMean v A
        = (1 - α) * (v i * (A i * B i))
          + α * eqMean v A * (v i * B i)
      ring
    rw [Finset.sum_congr rfl (fun i _ => hinner i),
      Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    show (1 - α) * (∑ i, v i * (A i * B i))
        + α * eqMean v A * eqMean v B
      = (1 - α) * (∑ i, v i * (A i * B i))
        + α * (eqMean v A * eqMean v B)
    ring
  have hL : onsagerCoeff (heatBathChannel α v) v β A B
      = (1 - α) * (β * ((∑ i, v i * (A i * B i))
          - eqMean v A * eqMean v B)) := by
    show β * (eqCorr (heatBathChannel α v) v A B
        - eqMean v A * eqMean v B) = _
    rw [hcorr]
    ring
  refine ⟨hL, ?_,
    (onsager_reciprocity_of_detailedBalance hDB).2⟩
  intro hβ hcov
  rw [hL]
  have hpos : 0 < β * ((∑ i, v i * (A i * B i))
      - eqMean v A * eqMean v B) := mul_pos hβ hcov
  nlinarith [mul_pos hα0 hpos]

/-- **Counterexample: invariance without detailed balance**
(declaration 8, the separation): the cyclic shift
`!![0,0,1;1,0,0;0,1,0]` on `Fin 3` with uniform weight
`v = ![1/3,1/3,1/3]` is stochastic and fixes `v`, yet does
NOT satisfy detailed balance, and reciprocity fails with
explicit values at `β = 1`:
`L(![1,0,0], ![0,1,0]) = −1/9 ≠ 2/9 = L(![0,1,0], ![1,0,0])`.
Invariance alone therefore does not earn Onsager symmetry;
detailed balance in decl 4 is load-bearing
(K-BRR-RENAME). -/
theorem cyclicShift_reciprocity_counterexample :
    IsStochasticChannel
        (!![0, 0, 1; 1, 0, 0; 0, 1, 0] : Fin 3 → Fin 3 → ℝ) ∧
    channelApply
        (!![0, 0, 1; 1, 0, 0; 0, 1, 0] : Fin 3 → Fin 3 → ℝ)
        ![1 / 3, 1 / 3, 1 / 3] = ![1 / 3, 1 / 3, 1 / 3] ∧
    ¬ DetailedBalance
        (!![0, 0, 1; 1, 0, 0; 0, 1, 0] : Fin 3 → Fin 3 → ℝ)
        ![1 / 3, 1 / 3, 1 / 3] ∧
    onsagerCoeff
        (!![0, 0, 1; 1, 0, 0; 0, 1, 0] : Fin 3 → Fin 3 → ℝ)
        ![1 / 3, 1 / 3, 1 / 3] 1 ![1, 0, 0] ![0, 1, 0]
      = -1 / 9 ∧
    onsagerCoeff
        (!![0, 0, 1; 1, 0, 0; 0, 1, 0] : Fin 3 → Fin 3 → ℝ)
        ![1 / 3, 1 / 3, 1 / 3] 1 ![0, 1, 0] ![1, 0, 0]
      = 2 / 9 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro j i
    fin_cases j <;> fin_cases i <;> norm_num
  · intro i
    fin_cases i <;>
      simp [Fin.sum_univ_three] <;> norm_num
  · funext j
    fin_cases j <;>
      simp [channelApply, Fin.sum_univ_three] <;> norm_num
  · intro hDB
    have h := hDB 0 1
    norm_num at h
  · norm_num [onsagerCoeff, eqCorr, eqMean, Fin.sum_univ_three]
  · norm_num [onsagerCoeff, eqCorr, eqMean, Fin.sum_univ_three]

/-- **Failed closure: one-step response need not dissipate**
(declaration 9, obstruction): the flip channel
`!![0,1;1,0]` on `Fin 2` with uniform weight satisfies
detailed balance (so reciprocity holds there by decl 4),
yet `L(A,A) = −1 < 0` for `A = ![1,−1]` at `β = 1`. The
one-step Onsager coefficient is therefore not a dissipation
rate, and no `σ ≥ 0` is read off it. The dissipative
summed-correlation statement is the standing Green–Kubo
identity `gkSum = diffusivity` at `a² < 1`, cited here and
never re-proved — dissipation lives in the lag sum, not in
the single-step coefficient (K-BRR-LIMIT). -/
theorem flip_onsager_negative_greenKubo_cited :
    DetailedBalance
        (!![0, 1; 1, 0] : Fin 2 → Fin 2 → ℝ)
        ![1 / 2, 1 / 2] ∧
    onsagerCoeff
        (!![0, 1; 1, 0] : Fin 2 → Fin 2 → ℝ)
        ![1 / 2, 1 / 2] 1 ![1, -1] ![1, -1] = -1 ∧
    ∀ a σ : ℝ, a ^ 2 < 1 →
      GreenKubo.gkSum a σ
        = DiscreteLangevin.diffusivity a σ := by
  refine ⟨?_, ?_, fun a σ ha =>
    GreenKubo.gkSum_eq_diffusivity a σ ha⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  · simp [onsagerCoeff, eqCorr, eqMean, Fin.sum_univ_two]
    norm_num

/-- **Ceiling card** (declaration 10, definition): T5 ·
NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0. Finite
time-ordered correlation + reciprocity under detailed
balance + FDT derivative identity + heat-bath decay factor
+ invariance-without-detailed-balance countermodel +
negative one-step response obstruction only; Casimir parity
signs, Johnson–Nyquist (BR-4), transport cross-terms
(BR-X), continuum Kubo integral, and dissipation positivity
from `L` alone all fenced, none claimed. -/
def OnsagerFDTBridgeCeiling : Prop := True

end ThetLogos
