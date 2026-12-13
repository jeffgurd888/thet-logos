import Mathlib.Tactic
import ThetLogos.BridgeCompletion
import ThetLogos.OnsagerFDTBridgePin
import ThetLogos.ThermalTemporalBridgePin

/-!
# ThetLogos.FaradayFluctuationBridgePin — BR-4 Faraday fluctuation

BR-4 Faraday fluctuation bridge + Johnson–Nyquist clause,
banked lane-grade 2026-12-12. Scope:
`thermal-bridges-program-2026-12-12.md` (BR-4),
`scope-bridge-lineup-completeness-2026-12-12.md` (Johnson–
Nyquist as a clause inside BR-4 via BR-R). Depends on BR-0
(template, banked `fcd531f6e`), BR-T (thermalization, banked
`7b37b7c92`), BR-1 (Maxwell–Planck, banked `45c410304`;
mode seat not reused — flux seat here is independent), and
BR-R (Onsager–FDT, banked `f0455184196`). **Grade: T5 ·
NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0. Census
unmoved at bank (16,989/871, ledger 262).**

Governing ruling: **no theorem inherits more certainty than
its primitives warrant.** Conditions are retained on the
face; the generic-Gibbs rename test is run as a proved
countermodel (decl 9), not asserted away.

## Duplicate check (firsthand, tree grep 2026-12-12)

`FaradayFluctuation`, `emfStep`, `emfNoise`, `fluxVar`,
`Johnson`, `Nyquist` have zero content hits in-tree (the
only `Nyquist` hits are BR-R's fence naming this brick).
Standing piers cited, never re-proved:

- `BridgeCompletion` §9 graph-Faraday storey —
  `inducedEMF`, `inducedEMF_of_hasDerivAt`
  (EMF = −dΦ/dt), `faceFluxOf_dropVec` (potential flux
  vanishes, discrete Stokes). Decl 4 welds the discrete
  step EMF to that definition; graph-Faraday bookkeeping,
  not Maxwell theory (its own header fence, inherited).
- BR-R `OnsagerFDTBridgePin` — `eqMean`, `onsagerCoeff`,
  `tiltedMean`, `fdt_tiltedMean_hasDerivAt` (response =
  computed derivative of the Gibbs-tilted mean),
  `heatBath_onsager_decay` (explicit `1 − α` factor).
  The Nyquist clause (decl 7) is spent through these.
- BR-T `ThermalizationBridgePin` — `heatBathChannel` and
  its card (stochastic / detailed-balanced / primitive).
- BR-0 `ThermalTemporalBridgePin` — residual antitone;
  ledger-262 `infoLayer_nonneg` for per-step `σ ≥ 0`.
- `ModularVariance.gibbsProb` — finite Gibbs weight,
  positivity and normalization cited.

## What is proved (finite seat)

Seat: finite flux states `ι`, flux observable `Φ : ι → ℝ`,
inductive seat energy `E i = Φ i ^ 2 / (2 * L)` with `L` a
bare seat datum (the inductance reading needs `0 < L`,
decl 5; no value, no units claimed), inverse temperature
`β`, step duration `τ ≠ 0`, BR-T heat-bath channel
`heatBathChannel α w*` at the flux Gibbs weight
`w* = gibbsProb E β`. Temperature below is `β⁻¹`
definitional, in `k_B = 1` seat units; no `k_B` value.

1. **Faraday weld** (decl 4): a potential-only face flux
   vanishes (cited discrete Stokes), and the discrete step
   EMF `emfStep Φ τ i j = −(Φ j − Φ i) / τ` (decl 2) is
   exactly the graph `inducedEMF` of the affine flux curve
   interpolating the step — the sign and the flux
   difference are the cited EMF = −dΦ/dt, not a relabel.
2. **Flux Gibbs shape** (decl 5): weight ratio
   `w* j / w* i = exp(−β·(E j − E i))` with
   `E j − E i = (Φ j ^ 2 − Φ i ^ 2) / (2 * L)` explicit,
   and at `β > 0`, `L > 0` larger `|Φ|` is strictly
   lighter — the quadratic inductive shape does work a
   generic energy ladder does not carry.
3. **EMF fluctuation at the heat-bath seat** (decl 6):
   equilibrium mean step EMF is `0`, and mean-square EMF
   (decl 3) is `⟨EMF²⟩ = (2α / τ²) · Var_{w*}(Φ)`
   (decl 1 variance). The factor `2` is the two
   independent flux draws of a resampling step minus each
   other; the `α` is the probability the step actually
   moves. Neither factor is in a generic Gibbs variance.
4. **Johnson–Nyquist clause via BR-R FDT** (decl 7): the
   flux response coefficient is earned as the derivative
   of BR-R's Gibbs-tilted mean (`fdt_tiltedMean_hasDerivAt`
   cited), equals `(1 − α)·β·Var_{w*}(Φ)`
   (`heatBath_onsager_decay` cited), hence the finite
   variance–temperature identity
   `Var_{w*}(Φ) = β⁻¹ · (L(Φ,Φ) / (1 − α))` and
   `⟨EMF²⟩ = (2α / (τ²(1 − α))) · (β⁻¹ · L(Φ,Φ))`:
   EMF noise power is temperature `β⁻¹` times a retained
   response coefficient. Fenced honestly: the coefficient
   `L(Φ,Φ)/(1 − α)` is itself `β`-dependent at a finite
   seat — this is `Var = T·χ(β)` with `χ` the earned
   response, NOT equipartition `Var = const·T` with a
   temperature-independent constant, and NOT the continuum
   `4k_BTRΔf` (no resistance, bandwidth, or spectral
   density is constructed; `α`, `τ` are seat data).
5. **Channel card + production** (decl 8): the heat-bath
   channel at `w*` is stochastic, detailed-balanced,
   fixes `w*`, primitive (BR-T cited), residual antitone
   (BR-0 cited), per-step production `σ n ≥ 0`
   (ledger-262 DPI cited, never re-proved).
6. **Rename-kill countermodel** (decl 9): at the concrete
   seat `Φ = ![−1, 1]`, `L = β = τ = 1`, `Var_{w*}(Φ) = 1`
   yet EMF noise is `0` at `α = 0` (no step movement) and
   `1` at `α = 1/2`; and with the same Gibbs weight and
   temperature, constant flux `![1, 1]` gives noise `0` at
   `α = 1/2`. The generic Gibbs state and temperature
   alone do NOT determine EMF fluctuation — flux coupling
   and the time-step channel are load-bearing. That is
   the Faraday content; without it K-BR4-RENAME fires.

## Kills / fences, on the face

- **K-BR4-RENAME**: decls 4 + 6 + 7 + 9 are the joint —
  EMF welded to cited graph Faraday, mean-square EMF
  computed from the flux-difference observable with its
  `2α/τ²` factor, temperature entering only through the
  BR-R response identity, and decl 9 proving the generic
  Gibbs variance does not determine the noise. Generic
  clauses (decl 8) are BR-0/BR-T citations, not sold as
  Faraday content.
- **K-BR4-CHOSEN**: `Φ`, `L`, `β`, `α`, `τ` are seat
  data. Heat-bath rates are constructed from `w*` and
  chosen `α` (BR-T); no resistance, relaxation rate,
  timescale, or inductance value is derived or claimed.
  The Nyquist coefficient is retained seat data, never a
  derived universal constant.
- **K-BR4-LIMIT**: finite seat, one channel step. No
  continuum Maxwell PDE, no EMF spectral density, no
  `4k_BTRΔf`, no equipartition with temperature-
  independent coefficient. MT-FAR-TH is narrowed, not
  discharged: Gibbs weight on flux configurations and
  the finite Nyquist identity stand; a derived
  resistance/timescale and continuum fluctuation spectrum
  remain open.
- `σ` is entropy *production* (Second-Law Layer Ruling),
  never a synonym; no `c`/`ℏ`/`k_B` values anywhere.
-/

namespace ThetLogos

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- **Flux variance** (declaration 1, definition):
`fluxVar v Φ = ⟨Φ²⟩_v − ⟨Φ⟩_v²`, in BR-R's connected-
correlation form so decl 7 spends `heatBath_onsager_decay`
without translation. A definition; asserts nothing. -/
def fluxVar (v Φ : ι → ℝ) : ℝ :=
  (∑ i, v i * (Φ i * Φ i)) - eqMean v Φ * eqMean v Φ

/-- **Discrete step EMF** (declaration 2, definition):
`emfStep Φ τ i j = −(Φ j − Φ i) / τ` — minus the flux
change over one step of duration `τ`. The sign is
Faraday's; decl 4 welds this to the cited graph
`inducedEMF`. `τ` is seat data (K-BR4-CHOSEN). -/
noncomputable def emfStep (Φ : ι → ℝ) (τ : ℝ) (i j : ι) : ℝ :=
  -(Φ j - Φ i) / τ

/-- **Mean-square EMF / EMF noise power** (declaration 3,
definition): `emfNoise T v Φ τ = ∑ i j, v i · T j i ·
(emfStep Φ τ i j)²` — equilibrium mean square of the step
EMF under weight `v` and one channel step `T`. A
definition; its values are decls 6, 7, 9. -/
noncomputable def emfNoise (T : ι → ι → ℝ) (v Φ : ι → ℝ) (τ : ℝ) : ℝ :=
  ∑ i, ∑ j, v i * T j i * (emfStep Φ τ i j) ^ 2

/-- **Faraday weld** (declaration 4): potential-only face
flux vanishes (cited `faceFluxOf_dropVec`, discrete
Stokes), and the discrete step EMF is exactly the graph
`inducedEMF` (cited `inducedEMF_of_hasDerivAt`,
EMF = −dΦ/dt) of the affine flux curve interpolating the
step `i → j` over duration `τ ≠ 0` (retained). The EMF
observable is thereby the cited Faraday object read at a
finite step, not a renamed difference (K-BR4-RENAME). -/
theorem emfStep_eq_inducedEMF {V F : Type*} [Fintype V] [DecidableEq V]
    (bd : F → GraphFace V) (pot : V → ℝ) (f : F)
    (Φ : ι → ℝ) {τ : ℝ} (hτ : τ ≠ 0) (i j : ι) (t : ℝ) :
    faceFluxOf bd (fun a b => pot b - pot a) f = 0 ∧
    inducedEMF (fun s _ => Φ i + s * ((Φ j - Φ i) / τ)) f t
      = emfStep Φ τ i j := by
  refine ⟨faceFluxOf_dropVec bd f pot, ?_⟩
  have hderiv : HasDerivAt
      (fun s : ℝ => Φ i + s * ((Φ j - Φ i) / τ))
      ((Φ j - Φ i) / τ) t := by
    simpa using ((hasDerivAt_id t).mul_const
      ((Φ j - Φ i) / τ)).const_add (Φ i)
  rw [inducedEMF_of_hasDerivAt _ (fun _ => (Φ j - Φ i) / τ)
    t (fun _ => hderiv) f]
  show -((Φ j - Φ i) / τ) = -(Φ j - Φ i) / τ
  rw [neg_div]

/-- **Flux Gibbs shape** (declaration 5): at the inductive
seat energy `E i = Φ i ^ 2 / (2 * L)`, the Gibbs weight
ratio is `exp(−β·(E j − E i))` with the energy difference
in explicit quadratic flux form
`(Φ j ^ 2 − Φ i ^ 2) / (2 * L)`, and at `β > 0`, `L > 0`
(retained; the inductance reading) strictly larger `|Φ|`
is strictly lighter. The quadratic shape is the pier
content; `L` bare, no value (K-BR4-CHOSEN). -/
theorem fluxGibbs_ratio_strictAnti {Φ : ι → ℝ} {L β : ℝ}
    (hβ : 0 < β) (hL : 0 < L) (i j : ι) :
    ModularVariance.gibbsProb (fun k => Φ k ^ 2 / (2 * L)) β j
        / ModularVariance.gibbsProb
            (fun k => Φ k ^ 2 / (2 * L)) β i
      = Real.exp (-(β * ((fun k => Φ k ^ 2 / (2 * L)) j
          - (fun k => Φ k ^ 2 / (2 * L)) i))) ∧
    (fun k => Φ k ^ 2 / (2 * L)) j
        - (fun k => Φ k ^ 2 / (2 * L)) i
      = (Φ j ^ 2 - Φ i ^ 2) / (2 * L) ∧
    (|Φ i| < |Φ j| →
      ModularVariance.gibbsProb (fun k => Φ k ^ 2 / (2 * L)) β j
        < ModularVariance.gibbsProb
            (fun k => Φ k ^ 2 / (2 * L)) β i) := by
  have hZ : ModularVariance.partSum
      (fun k => Φ k ^ 2 / (2 * L)) β ≠ 0 :=
    ModularVariance.partSum_ne_zero _ _
  refine ⟨?_, by ring, fun habs => ?_⟩
  · unfold ModularVariance.gibbsProb
    rw [div_div_div_cancel_right₀ hZ, ← Real.exp_sub]
    congr 1
    ring
  · have hsq : Φ i ^ 2 < Φ j ^ 2 := sq_lt_sq.mpr habs
    have hE : (fun k => Φ k ^ 2 / (2 * L)) i
        < (fun k => Φ k ^ 2 / (2 * L)) j := by
      show Φ i ^ 2 / (2 * L) < Φ j ^ 2 / (2 * L)
      exact div_lt_div_of_pos_right hsq (by linarith)
    unfold ModularVariance.gibbsProb
    apply div_lt_div_of_pos_right _
      (ModularVariance.partSum_pos _ _)
    apply Real.exp_lt_exp.mpr
    have hmul := mul_lt_mul_of_pos_left hE hβ
    show -(β * (Φ j ^ 2 / (2 * L)))
      < -(β * (Φ i ^ 2 / (2 * L)))
    linarith

/-- **EMF fluctuation at the heat-bath seat**
(declaration 6): for probability weight `v`, step duration
`τ ≠ 0` (retained), and BR-T's resampling mixture
`heatBathChannel α v` (any `α`; the physical range is
decls 7–8), equilibrium mean step EMF is `0` and
mean-square EMF is `⟨EMF²⟩ = (2α / τ²) · fluxVar v Φ`.
The `2` is the two independent flux draws of a resampling
step; the `α` is the step actually moving — Faraday/step
content a generic Gibbs variance does not carry
(K-BR4-RENAME, tested in decl 9). -/
theorem heatBath_emf_mean_noise {α τ : ℝ} {v Φ : ι → ℝ}
    (hv : IsProbWeight v) (hτ : τ ≠ 0) :
    (∑ i, ∑ j, v i * heatBathChannel α v j i
        * emfStep Φ τ i j) = 0 ∧
    emfNoise (heatBathChannel α v) v Φ τ
      = (2 * α / τ ^ 2) * fluxVar v Φ := by
  have hmean_term : ∀ i j : ι,
      v i * heatBathChannel α v j i * emfStep Φ τ i j
        = -(α / τ) * (v i * v j * (Φ j - Φ i)) := by
    intro i j
    by_cases h : j = i
    · subst h
      simp [emfStep]
    · simp only [heatBathChannel, emfStep, if_neg h]
      field_simp
      ring
  have hnoise_term : ∀ i j : ι,
      v i * heatBathChannel α v j i * (emfStep Φ τ i j) ^ 2
        = (α / τ ^ 2) * (v i * v j * (Φ j - Φ i) ^ 2) := by
    intro i j
    by_cases h : j = i
    · subst h
      simp [emfStep]
    · simp only [heatBathChannel, emfStep, if_neg h]
      field_simp
      ring
  have hdouble_mean :
      (∑ i, ∑ j, v i * v j * (Φ j - Φ i)) = 0 := by
    have hexp : ∀ i j : ι, v i * v j * (Φ j - Φ i)
        = v i * (v j * Φ j) - (v i * Φ i) * v j :=
      fun i j => by ring
    rw [Finset.sum_congr rfl
      (fun i _ => Finset.sum_congr rfl
        (fun j _ => hexp i j))]
    simp [Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hv.2, eqMean]
  have hdouble_noise :
      (∑ i, ∑ j, v i * v j * (Φ j - Φ i) ^ 2)
        = 2 * fluxVar v Φ := by
    have hexp : ∀ i j : ι, v i * v j * (Φ j - Φ i) ^ 2
        = v i * (v j * (Φ j * Φ j))
          - 2 * (v i * Φ i) * (v j * Φ j)
          + (v i * (Φ i * Φ i)) * v j :=
      fun i j => by ring
    rw [Finset.sum_congr rfl
      (fun i _ => Finset.sum_congr rfl
        (fun j _ => hexp i j))]
    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, hv.2, fluxVar,
      eqMean]
    ring
  constructor
  · rw [Finset.sum_congr rfl
      (fun i _ => Finset.sum_congr rfl
        (fun j _ => hmean_term i j))]
    simp only [← Finset.mul_sum]
    rw [hdouble_mean, mul_zero]
  · show (∑ i, ∑ j, v i * heatBathChannel α v j i
        * (emfStep Φ τ i j) ^ 2) = _
    rw [Finset.sum_congr rfl
      (fun i _ => Finset.sum_congr rfl
        (fun j _ => hnoise_term i j))]
    simp only [← Finset.mul_sum]
    rw [hdouble_noise]
    ring

/-- **Johnson–Nyquist clause via BR-R FDT** (declaration
7): at the flux Gibbs weight `w*`, `β > 0`, `0 < α < 1`,
`τ ≠ 0` (all retained), the flux response coefficient is
the computed derivative of BR-R's Gibbs-tilted mean
(cited `fdt_tiltedMean_hasDerivAt`; invariance from BR-T's
card), equals `(1 − α)·β·fluxVar w* Φ` (cited
`heatBath_onsager_decay`), and hence the finite
variance–temperature identity
`fluxVar w* Φ = β⁻¹ · (L(Φ,Φ) / (1 − α))` and EMF noise
`⟨EMF²⟩ = (2α / (τ²(1 − α))) · (β⁻¹ · L(Φ,Φ))` —
temperature `β⁻¹` (`k_B = 1` seat units, definitional)
times a retained response coefficient. The coefficient
is `β`-dependent at a finite seat: `Var = T·χ(β)`, not
equipartition with a temperature-independent constant,
and not continuum `4k_BTRΔf` (K-BR4-LIMIT). -/
theorem faraday_nyquist_fdt {Φ : ι → ℝ} {L β α τ : ℝ}
    (hβ : 0 < β) (hα0 : 0 < α) (hα1 : α < 1) (hτ : τ ≠ 0) :
    HasDerivAt
        (tiltedMean
          (heatBathChannel α
            (ModularVariance.gibbsProb
              (fun k => Φ k ^ 2 / (2 * L)) β))
          (ModularVariance.gibbsProb
            (fun k => Φ k ^ 2 / (2 * L)) β) β Φ Φ)
        (onsagerCoeff
          (heatBathChannel α
            (ModularVariance.gibbsProb
              (fun k => Φ k ^ 2 / (2 * L)) β))
          (ModularVariance.gibbsProb
            (fun k => Φ k ^ 2 / (2 * L)) β) β Φ Φ) 0 ∧
    onsagerCoeff
          (heatBathChannel α
            (ModularVariance.gibbsProb
              (fun k => Φ k ^ 2 / (2 * L)) β))
          (ModularVariance.gibbsProb
            (fun k => Φ k ^ 2 / (2 * L)) β) β Φ Φ
      = (1 - α) * (β * fluxVar
          (ModularVariance.gibbsProb
            (fun k => Φ k ^ 2 / (2 * L)) β) Φ) ∧
    fluxVar (ModularVariance.gibbsProb
          (fun k => Φ k ^ 2 / (2 * L)) β) Φ
      = β⁻¹ * (onsagerCoeff
          (heatBathChannel α
            (ModularVariance.gibbsProb
              (fun k => Φ k ^ 2 / (2 * L)) β))
          (ModularVariance.gibbsProb
            (fun k => Φ k ^ 2 / (2 * L)) β) β Φ Φ
          / (1 - α)) ∧
    emfNoise
          (heatBathChannel α
            (ModularVariance.gibbsProb
              (fun k => Φ k ^ 2 / (2 * L)) β))
          (ModularVariance.gibbsProb
            (fun k => Φ k ^ 2 / (2 * L)) β) Φ τ
      = (2 * α / (τ ^ 2 * (1 - α))) * (β⁻¹ * onsagerCoeff
          (heatBathChannel α
            (ModularVariance.gibbsProb
              (fun k => Φ k ^ 2 / (2 * L)) β))
          (ModularVariance.gibbsProb
            (fun k => Φ k ^ 2 / (2 * L)) β) β Φ Φ) := by
  have hv : IsProbWeight (ModularVariance.gibbsProb
      (fun k => Φ k ^ 2 / (2 * L)) β) :=
    ⟨fun i => (ModularVariance.gibbsProb_pos _ _ i).le,
      ModularVariance.sum_gibbsProb _ _⟩
  obtain ⟨-, -, hfix, -, -⟩ := heatBathChannel_card hα0 hα1 hv
  have hcoeff : onsagerCoeff
        (heatBathChannel α
          (ModularVariance.gibbsProb
            (fun k => Φ k ^ 2 / (2 * L)) β))
        (ModularVariance.gibbsProb
          (fun k => Φ k ^ 2 / (2 * L)) β) β Φ Φ
      = (1 - α) * (β * fluxVar
          (ModularVariance.gibbsProb
            (fun k => Φ k ^ 2 / (2 * L)) β) Φ) :=
    (heatBath_onsager_decay hα0 hα1 hv).1
  have hnoise := (heatBath_emf_mean_noise (α := α) (Φ := Φ) hv hτ).2
  have hβ' : β ≠ 0 := ne_of_gt hβ
  have hα' : (1 : ℝ) - α ≠ 0 := by linarith
  refine ⟨fdt_tiltedMean_hasDerivAt hv hfix, hcoeff, ?_, ?_⟩
  · rw [hcoeff]
    field_simp
  · rw [hnoise, hcoeff]
    field_simp

/-- **Channel card + entropy production** (declaration 8):
BR-T's heat-bath mixture at the flux Gibbs weight `w*`,
`0 < α < 1` chosen (K-BR4-CHOSEN), is stochastic,
detailed-balanced w.r.t. `w*`, fixes `w*`, is primitive
(BR-T card cited), residual is antitone along iterates
from every probability `w` (BR-0 cited), and per-step
production `σ n ≥ 0` (ledger-262 `infoLayer_nonneg`,
DPI cited, never re-proved). Generic clauses, cited —
not Faraday content (K-BR4-RENAME). -/
theorem faradayHeatBath_card {Φ : ι → ℝ} {L β α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    {w : ι → ℝ} (hw : IsProbWeight w) :
    IsStochasticChannel
        (heatBathChannel α
          (ModularVariance.gibbsProb
            (fun k => Φ k ^ 2 / (2 * L)) β)) ∧
    DetailedBalance
        (heatBathChannel α
          (ModularVariance.gibbsProb
            (fun k => Φ k ^ 2 / (2 * L)) β))
        (ModularVariance.gibbsProb
          (fun k => Φ k ^ 2 / (2 * L)) β) ∧
    channelApply
        (heatBathChannel α
          (ModularVariance.gibbsProb
            (fun k => Φ k ^ 2 / (2 * L)) β))
        (ModularVariance.gibbsProb
          (fun k => Φ k ^ 2 / (2 * L)) β)
      = ModularVariance.gibbsProb
          (fun k => Φ k ^ 2 / (2 * L)) β ∧
    IsPrimitiveChannel
        (heatBathChannel α
          (ModularVariance.gibbsProb
            (fun k => Φ k ^ 2 / (2 * L)) β))
        (ModularVariance.gibbsProb
          (fun k => Φ k ^ 2 / (2 * L)) β) ∧
    Antitone (residualInfo
      (heatBathChannel α
        (ModularVariance.gibbsProb
          (fun k => Φ k ^ 2 / (2 * L)) β))
      (fun k => Φ k ^ 2 / (2 * L)) β w) ∧
    ∀ n : ℕ, 0 ≤ infoLayer
      (heatBathChannel α
        (ModularVariance.gibbsProb
          (fun k => Φ k ^ 2 / (2 * L)) β))
      (fun k => Φ k ^ 2 / (2 * L)) β w n := by
  have hv : IsProbWeight (ModularVariance.gibbsProb
      (fun k => Φ k ^ 2 / (2 * L)) β) :=
    ⟨fun i => (ModularVariance.gibbsProb_pos _ _ i).le,
      ModularVariance.sum_gibbsProb _ _⟩
  obtain ⟨hstoch, hDB, hfix, hprim, -⟩ :=
    heatBathChannel_card hα0 hα1 hv
  exact ⟨hstoch, hDB, hfix, hprim,
    thermalTemporal_residual_antitone hstoch hw hfix,
    fun n => infoLayer_nonneg hstoch hw hfix n⟩

/-- **Rename-kill countermodel** (declaration 9, the
generic-Gibbs test): at `Φ = ![−1, 1]`, `L = β = τ = 1`
(bare seat values), `fluxVar w* Φ = 1`, yet EMF noise is
`0` at `α = 0` and `1` at `α = 1/2`; and with the same
Gibbs weight and temperature, constant flux `![1, 1]`
gives noise `0` at `α = 1/2`. Temperature and the generic
Gibbs state alone do not determine EMF fluctuation —
flux coupling and step movement are load-bearing
(K-BR4-RENAME survived, not assumed away). -/
theorem faraday_noise_not_genericGibbs :
    fluxVar
        (ModularVariance.gibbsProb
          (fun k : Fin 2 => (![-1, 1] k) ^ 2 / (2 * (1 : ℝ))) 1)
        ![-1, 1] = 1 ∧
    emfNoise
        (heatBathChannel 0
          (ModularVariance.gibbsProb
            (fun k : Fin 2 => (![-1, 1] k) ^ 2 / (2 * (1 : ℝ))) 1))
        (ModularVariance.gibbsProb
          (fun k : Fin 2 => (![-1, 1] k) ^ 2 / (2 * (1 : ℝ))) 1)
        ![-1, 1] 1 = 0 ∧
    emfNoise
        (heatBathChannel (1 / 2)
          (ModularVariance.gibbsProb
            (fun k : Fin 2 => (![-1, 1] k) ^ 2 / (2 * (1 : ℝ))) 1))
        (ModularVariance.gibbsProb
          (fun k : Fin 2 => (![-1, 1] k) ^ 2 / (2 * (1 : ℝ))) 1)
        ![-1, 1] 1 = 1 ∧
    emfNoise
        (heatBathChannel (1 / 2)
          (ModularVariance.gibbsProb
            (fun k : Fin 2 => (![-1, 1] k) ^ 2 / (2 * (1 : ℝ))) 1))
        (ModularVariance.gibbsProb
          (fun k : Fin 2 => (![-1, 1] k) ^ 2 / (2 * (1 : ℝ))) 1)
        ![1, 1] 1 = 0 := by
  have hw : ∀ i : Fin 2, ModularVariance.gibbsProb
      (fun k : Fin 2 => (![-1, 1] k) ^ 2 / 2) 1 i
      = 1 / 2 := by
    intro i
    fin_cases i <;>
      norm_num [ModularVariance.gibbsProb,
        ModularVariance.partSum, Fin.sum_univ_two] <;>
      rw [div_eq_iff (by positivity)] <;> ring
  have hv : IsProbWeight (ModularVariance.gibbsProb
      (fun k : Fin 2 => (![-1, 1] k) ^ 2 / (2 * (1 : ℝ))) 1) :=
    ⟨fun i => (ModularVariance.gibbsProb_pos _ _ i).le,
      ModularVariance.sum_gibbsProb _ _⟩
  have hvar : fluxVar
      (ModularVariance.gibbsProb
        (fun k : Fin 2 => (![-1, 1] k) ^ 2 / (2 * (1 : ℝ))) 1)
      ![-1, 1] = 1 := by
    simp [fluxVar, eqMean, Fin.sum_univ_two, hw]
    norm_num
  have hvar_const : fluxVar
      (ModularVariance.gibbsProb
        (fun k : Fin 2 => (![-1, 1] k) ^ 2 / (2 * (1 : ℝ))) 1)
      ![1, 1] = 0 := by
    simp [fluxVar, eqMean, Fin.sum_univ_two, hw]
    norm_num
  refine ⟨hvar, ?_, ?_, ?_⟩
  · rw [(heatBath_emf_mean_noise (α := (0 : ℝ)) hv
      one_ne_zero).2, hvar]
    norm_num
  · rw [(heatBath_emf_mean_noise (α := (1 / 2 : ℝ)) hv
      one_ne_zero).2, hvar]
    norm_num
  · rw [(heatBath_emf_mean_noise (α := (1 / 2 : ℝ)) hv
      one_ne_zero).2, hvar_const]
    norm_num

/-- **Ceiling card** (declaration 10, definition): T5 ·
NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0. Finite
flux Gibbs seat + graph-Faraday EMF weld + mean-square
EMF identity + Johnson–Nyquist clause via BR-R FDT +
`σ ≥ 0` channel card + generic-Gibbs rename countermodel
only; continuum Maxwell/EMF spectrum, derived resistance
or timescale, equipartition constant, and valued
constants all fenced, none claimed. MT-FAR-TH narrowed,
not discharged. -/
def FaradayFluctuationBridgeCeiling : Prop := True

end ThetLogos
