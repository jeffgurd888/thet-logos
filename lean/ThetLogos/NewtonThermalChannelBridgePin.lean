import Mathlib.Tactic
import ThetLogos.NewtonSeatPin
import ThetLogos.ThermalizationBridgePin

/-!
# ThetLogos.NewtonThermalChannelBridgePin — BR-2 Newton thermal channel

BR-2 Newton thermal channel, banked lane-grade 2026-12-12.
Scope: `thermal-bridges-program-2026-12-12.md` (BR-2),
`scope-bridge-lineup-completeness-2026-12-12.md`.
Depends on BR-0 (template, banked `fcd531f6e`) and BR-T
(thermalization, banked `7b37b7c92`). **Grade: T5 ·
NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0. Census
unmoved at bank (16,989/871, ledger 262).**

Governing ruling: **no theorem inherits more certainty than
its primitives warrant.** Conditions retained on the face;
failed closure recorded; no primitive proved from itself.

## Duplicate check (firsthand, tree grep 2026-12-12)

`NewtonThermal`, Newton heat-bath, and channel-on-`sepEnergy`
names have zero content hits in-tree. Standing piers cited,
never re-proved:

- `NewtonSeatPin` — `sepU`/`pairU`/`totalU`
  (`U = −G·Σ_{i<j} mᵢmⱼ/dᵢⱼ`, `G` a bare parameter, no
  value), `sepEnergy` `U(d) = −(G·m₀·m₁)/d`,
  `sepEnergy_strictMono`, `sepGap_pos`, `cold_collapse`,
  `hot_washout`, `totalU_fin_two`. Decl 2 welds the channel
  seat's energy to that pair/total potential; decls 5–7 read
  the cited cold collapse at the channel's fixed point.
- BR-0 `ThermalTemporalBridgePin` — residual antitone /
  per-step `σ ≥ 0` from cited DPI (`infoLayer_nonneg`,
  ledger 262), cited in decls 5–6, never restated as new.
- BR-T `ThermalizationBridgePin` — detailed balance,
  one-step Doeblin primitivity, `heatBathChannel` and its
  card, `primitive_iterates_converge`,
  `identity_detailedBalance_not_primitive`, cited in
  decls 6–7 and 9. The concrete nontrivial channel here is
  BR-T's heat-bath mixture instantiated at the Newton
  separation seat, not a new dynamics.

## What is proved (finite seat)

Seat: finite separation ladder `D : Fin k → ℚ`, strictly
increasing, positive; masses `m₀ m₁ > 0`; `G > 0` a bare
rational parameter — **no value of Newton's constant is
stated anywhere**; inverse temperature `β`; Gibbs weight
`w* = gibbsProb (sepEnergy G m₀ m₁ D) β` over separations.

1. **Energy weld** (decl 2): the seat energy at separation
   `D j` is the cast of `NewtonSeatPin.pairU` (equivalently
   `totalU`, the crowd of two) at placements `![0, D j]` —
   the channel thermalizes over Newton's potential itself,
   not a relabelled generic energy.
2. **Newton ratio law** (decl 3): for any two separations,
   `w* j / w* i = exp(−β·(U(D j) − U(D i)))`, with the
   potential difference in explicit inverse-separation form
   `G·m₀·m₁·(1/D i − 1/D j)`. This is the pier content a
   generic Gibbs template does not carry.
3. **Closer is heavier** (decl 4): at `β > 0`, `i < j`
   implies `w* j < w* i` — attraction read as strict Gibbs
   ordering along the ladder (cited `sepEnergy_strictMono`
   spent, not re-proved).
4. **Channel card + cold collapse at the fixed point**
   (decl 5): any stochastic channel on separations fixing
   `w*` (hypothesis retained) has antitone residual,
   per-step production `σ n ≥ 0` (BR-0/DPI cited), and its
   fixed-point iterates are constantly `w*`, so the cited
   cold-collapse bound `1 − (k−1)e^{−β·gap} ≤ w* 0` holds
   at every fixed-point iterate — cold concentrates the
   pair at closest approach, read at the fixed point.
5. **Heat-bath instance** (decls 6–7): BR-T's resampling
   mixture at `w*` is stochastic, detailed-balanced, fixes
   `w*`, primitive with `ε = α`, contracts `L¹` by `1 − α`,
   iterates converge in `L¹` to `w*` with unique fixed
   probability weight, residual antitone, `σ ≥ 0`. At the
   concrete seat `G = m₀ = m₁ = 1` (bare seat values, not a
   measured constant), `D j = j + 1` on `Fin 2`, `β = 1`,
   `α = 1/2`, from `w = ![0, 1]` it is neither identity nor
   reset, `w* 1 < w* 0`, and the cold bound is numeric:
   `1 − e^{−1/2} ≤ w* 0` (gap `1/2` computed).
6. **Hot washout** (decl 8): at `β = 0` the fixed weight is
   uniform `1/k` — Newton data washed out (cited).
7. **Failed closure** (decl 9): the identity channel on
   separations is detailed-balanced w.r.t. `w*` and fixes
   it, yet is not primitive (`k ≥ 2`) — a channel on the
   Newton seat alone, even detailed-balanced, does not
   thermalize; primitivity is the missing datum, exactly
   BR-0/BR-T's distinction at this seat.

## Kills / fences, on the face

- **K-BR2-RENAME**: generic Gibbs/channel clauses (decls 5–6
  residual/`σ`/convergence parts) are BR-0/BR-T citations,
  not sold as Newton content. The claimed joint is decls
  2 + 3 + 4 + the fixed-point cold-collapse read (decl 5)
  + numeric instance (decl 7): energy welded to `pairU`,
  ratio in inverse-separation form, strict ordering,
  collapse bound at the fixed point.
- **K-BR2-CHOSEN** (= K-GTSB-CHOSEN at this seat): `G`,
  `m₀`, `m₁`, `D`, `β`, `α`, `T`, `w` are seat data. The
  heat-bath rates are constructed from `w*` and chosen `α`
  (BR-T); no transition rate, timescale, or fall rate is
  derived from the primitives or claimed. Metropolis
  acceptance ratios are not constructed.
- **Chair 1 NOT spent**: this is a channel on the separation
  seat, NOT Zero's fall-dynamics primitive. No orbits, no
  force vector, no `β`-fall rate, no time evolution of
  positions; MT-NEWT-TH (time evolution +
  temperature-dependent response, gravothermal negative
  heat capacity) remains open/unstatable here — cold
  collapse is its cited finite shadow, labelled as such.
- **K-BR2-GVALUE**: `G` is a bare positive parameter
  throughout; the concrete `G = 1` is a seat choice in
  rational units, never Newton's measured constant.
  `−1/|V|` is NOT `G`; Dial 2 gate 1/4 unmoved.
- **K-BR2-LIMIT**: convergence is `L¹` under BR-T
  minorization only; `D(w_n ‖ w*) → 0`, continuum,
  spectral-gap, and mixing-time claims are not made.
  `σ` is entropy *production* (Second-Law Layer Ruling),
  never a synonym; no `c`/`ℏ` values anywhere.
-/

namespace ThetLogos

open NewtonSeatPin

/-- **Newton thermal weight** (declaration 1, definition):
the Gibbs weight over the finite separation ladder `D` at
energy `U(d) = sepEnergy G m₀ m₁ D` and inverse temperature
`β`. A definition; it asserts nothing — content is decls
2–9. `G` bare, no value (K-BR2-GVALUE). -/
noncomputable def newtonThermalWeight {k : ℕ} (G m₀ m₁ : ℚ)
    (D : Fin k → ℚ) (β : ℝ) : Fin k → ℝ :=
  ModularVariance.gibbsProb (sepEnergy G m₀ m₁ D) β

/-- **Energy weld** (declaration 2): at positive separation
`D j`, the channel seat's energy is the cast of
`NewtonSeatPin.pairU` at masses `![m₀, m₁]` and placements
`![0, D j]`, equivalently of `totalU` (the crowd of two,
`totalU_fin_two` cited) — the Gibbs seat thermalizes over
Newton's pairwise potential `U = −G·m₀·m₁/d` itself. -/
theorem sepEnergy_eq_pairU_totalU_cast {k : ℕ} {G m₀ m₁ : ℚ}
    {D : Fin k → ℚ} (hD : ∀ j, 0 < D j) (j : Fin k) :
    sepEnergy G m₀ m₁ D j
      = ((pairU G ![m₀, m₁] ![0, D j] : ℚ) : ℝ) ∧
    sepEnergy G m₀ m₁ D j
      = ((totalU G ![m₀, m₁] ![0, D j] : ℚ) : ℝ) := by
  have hpair : pairU G ![m₀, m₁] ![0, D j]
      = -(G * m₀ * m₁) / D j := by
    unfold pairU sepU
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    rw [sub_zero, abs_of_pos (hD j)]
    ring
  constructor
  · unfold sepEnergy
    rw [hpair]
    push_cast
    ring
  · rw [totalU_fin_two]
    unfold sepEnergy
    rw [hpair]
    push_cast
    ring

/-- **Newton ratio law** (declaration 3): the Gibbs weight
ratio between two separations is
`exp(−β·(U(D j) − U(D i)))`, and the potential difference
is the explicit inverse-separation form
`G·m₀·m₁·(1/D i − 1/D j)` (cast to `ℝ`). Pier content:
the ratio is fixed by Newton's `1/d` shape, not by a
generic energy ladder. `G` bare (K-BR2-GVALUE). -/
theorem newtonThermalWeight_ratio {k : ℕ} {G m₀ m₁ : ℚ}
    {D : Fin k → ℚ} (hD : ∀ j, 0 < D j) (β : ℝ) (i j : Fin k) :
    newtonThermalWeight G m₀ m₁ D β j
        / newtonThermalWeight G m₀ m₁ D β i
      = Real.exp (-(β * (sepEnergy G m₀ m₁ D j
          - sepEnergy G m₀ m₁ D i))) ∧
    sepEnergy G m₀ m₁ D j - sepEnergy G m₀ m₁ D i
      = ((G * m₀ * m₁ * (1 / D i - 1 / D j) : ℚ) : ℝ) := by
  haveI : Nonempty (Fin k) := ⟨i⟩
  have hZ : ModularVariance.partSum (sepEnergy G m₀ m₁ D) β ≠ 0 :=
    ModularVariance.partSum_ne_zero _ _
  constructor
  · unfold newtonThermalWeight ModularVariance.gibbsProb
    rw [div_div_div_cancel_right₀ hZ, ← Real.exp_sub]
    congr 1
    ring
  · unfold sepEnergy
    have hi : (D i : ℝ) ≠ 0 := by
      exact_mod_cast ne_of_gt (hD i)
    have hj : (D j : ℝ) ≠ 0 := by
      exact_mod_cast ne_of_gt (hD j)
    push_cast
    field_simp
    ring

/-- **Closer is heavier** (declaration 4): at `β > 0` with
positive masses, positive bare `G`, and a strictly
increasing positive separation ladder, `i < j` implies
`w* j < w* i` — attraction as strict Gibbs ordering.
Route: cited `sepEnergy_strictMono` spent through the
Gibbs exponential; monotonicity not re-proved. -/
theorem newtonThermalWeight_strictAnti {k : ℕ} {G m₀ m₁ : ℚ}
    (hG : 0 < G) (hm₀ : 0 < m₀) (hm₁ : 0 < m₁)
    {D : Fin k → ℚ} (hDpos : ∀ j, 0 < D j)
    (hD : StrictMono D) {β : ℝ} (hβ : 0 < β)
    {i j : Fin k} (hij : i < j) :
    newtonThermalWeight G m₀ m₁ D β j
      < newtonThermalWeight G m₀ m₁ D β i := by
  have hE : sepEnergy G m₀ m₁ D i < sepEnergy G m₀ m₁ D j :=
    sepEnergy_strictMono hG hm₀ hm₁ hDpos hD hij
  haveI : Nonempty (Fin k) := ⟨i⟩
  unfold newtonThermalWeight ModularVariance.gibbsProb
  apply div_lt_div_of_pos_right _
    (ModularVariance.partSum_pos _ _)
  apply Real.exp_lt_exp.mpr
  have := mul_lt_mul_of_pos_left hE hβ
  linarith

/-- **Channel card + cold collapse at the fixed point**
(declaration 5): any stochastic channel `T` on separations
fixing `w*` (hypothesis retained, K-BR2-CHOSEN) with
probability `w` has antitone residual and per-step
production `σ n ≥ 0` (BR-0 / ledger-262 DPI cited, never
re-proved), and — at `β ≥ 0`, `k ≥ 2`, positive ladder —
every fixed-point iterate is `w*` itself, so the cited
`cold_collapse` bound `1 − (k−1)e^{−β·gap} ≤ w* 0` holds
along all of them: cold concentrates the pair at closest
approach, read at the fixed point. No convergence from
fixing alone (decl 9). -/
theorem newtonThermal_channel_card {k : ℕ} {G m₀ m₁ : ℚ}
    (hG : 0 < G) (hm₀ : 0 < m₀) (hm₁ : 0 < m₁)
    {D : Fin k → ℚ} (hDpos : ∀ j, 0 < D j)
    (hD : StrictMono D) (hk : 2 ≤ k) {β : ℝ} (hβ : 0 ≤ β)
    {T : Fin k → Fin k → ℝ} {w : Fin k → ℝ}
    (hT : IsStochasticChannel T) (hw : IsProbWeight w)
    (hfix : channelApply T (newtonThermalWeight G m₀ m₁ D β)
      = newtonThermalWeight G m₀ m₁ D β) :
    Antitone (residualInfo T (sepEnergy G m₀ m₁ D) β w) ∧
    (∀ n : ℕ, 0 ≤ infoLayer T (sepEnergy G m₀ m₁ D) β w n) ∧
    ∀ n : ℕ, (channelApply T)^[n]
        (newtonThermalWeight G m₀ m₁ D β)
      = newtonThermalWeight G m₀ m₁ D β ∧
      1 - ((k : ℝ) - 1)
          * Real.exp (-(β * sepGap G m₀ m₁ D hk))
        ≤ ((channelApply T)^[n]
            (newtonThermalWeight G m₀ m₁ D β)) ⟨0, by omega⟩ := by
  haveI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hfix' : channelApply T
        (ModularVariance.gibbsProb (sepEnergy G m₀ m₁ D) β)
      = ModularVariance.gibbsProb (sepEnergy G m₀ m₁ D) β := hfix
  have hcold := cold_collapse hG hm₀ hm₁ hDpos hD hk hβ
  refine ⟨thermalTemporal_residual_antitone hT hw hfix',
    fun n => infoLayer_nonneg hT hw hfix' n, fun n => ?_⟩
  have hiter : (channelApply T)^[n]
        (newtonThermalWeight G m₀ m₁ D β)
      = newtonThermalWeight G m₀ m₁ D β := by
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      exact hfix
  exact ⟨hiter, by rw [hiter]; exact hcold⟩

/-- **Heat-bath instance at the Newton seat** (declaration
6): BR-T's resampling mixture `heatBathChannel α w*`,
`0 < α < 1` chosen (K-BR2-CHOSEN), is stochastic,
detailed-balanced w.r.t. `w*`, fixes `w*`, is primitive
with `ε = α`, contracts `L¹` distance to `w*` by `1 − α`,
its iterates converge in `L¹` to `w*` from every
probability `w` with unique fixed probability weight
(BR-T cited), and residual is antitone with `σ n ≥ 0`
(BR-0 cited). `L¹` only (K-BR2-LIMIT); no fall dynamics,
Chair 1 unspent. -/
theorem newtonHeatBath_card {k : ℕ} (hk : 0 < k)
    {G m₀ m₁ : ℚ} {D : Fin k → ℚ} {β α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    {w : Fin k → ℝ} (hw : IsProbWeight w) :
    IsStochasticChannel
        (heatBathChannel α (newtonThermalWeight G m₀ m₁ D β)) ∧
    DetailedBalance
        (heatBathChannel α (newtonThermalWeight G m₀ m₁ D β))
        (newtonThermalWeight G m₀ m₁ D β) ∧
    channelApply
        (heatBathChannel α (newtonThermalWeight G m₀ m₁ D β))
        (newtonThermalWeight G m₀ m₁ D β)
      = newtonThermalWeight G m₀ m₁ D β ∧
    IsPrimitiveChannel
        (heatBathChannel α (newtonThermalWeight G m₀ m₁ D β))
        (newtonThermalWeight G m₀ m₁ D β) ∧
    (∑ j, |channelApply
          (heatBathChannel α (newtonThermalWeight G m₀ m₁ D β))
          w j - newtonThermalWeight G m₀ m₁ D β j|)
      ≤ (1 - α) * ∑ i, |w i - newtonThermalWeight G m₀ m₁ D β i| ∧
    Filter.Tendsto
      (fun n : ℕ => ∑ j,
        |((channelApply
            (heatBathChannel α
              (newtonThermalWeight G m₀ m₁ D β)))^[n] w) j
          - newtonThermalWeight G m₀ m₁ D β j|)
      Filter.atTop (nhds 0) ∧
    (∀ u : Fin k → ℝ, IsProbWeight u →
      channelApply
          (heatBathChannel α (newtonThermalWeight G m₀ m₁ D β)) u
        = u → u = newtonThermalWeight G m₀ m₁ D β) ∧
    Antitone (residualInfo
      (heatBathChannel α (newtonThermalWeight G m₀ m₁ D β))
      (sepEnergy G m₀ m₁ D) β w) ∧
    ∀ n : ℕ, 0 ≤ infoLayer
      (heatBathChannel α (newtonThermalWeight G m₀ m₁ D β))
      (sepEnergy G m₀ m₁ D) β w n := by
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hv : IsProbWeight (newtonThermalWeight G m₀ m₁ D β) :=
    ⟨fun i => (ModularVariance.gibbsProb_pos _ _ i).le,
      ModularVariance.sum_gibbsProb _ _⟩
  obtain ⟨hstoch, hDB, hfix, hprim, hcontract⟩ :=
    heatBathChannel_card hα0 hα1 hv
  obtain ⟨-, -, -, -, hconv, huniq⟩ :=
    primitive_iterates_converge hstoch hv hw hDB hprim
  have hfix' : channelApply
        (heatBathChannel α (newtonThermalWeight G m₀ m₁ D β))
        (ModularVariance.gibbsProb (sepEnergy G m₀ m₁ D) β)
      = ModularVariance.gibbsProb (sepEnergy G m₀ m₁ D) β := hfix
  exact ⟨hstoch, hDB, hfix, hprim, hcontract w hw, hconv,
    huniq, thermalTemporal_residual_antitone hstoch hw hfix',
    fun n => infoLayer_nonneg hstoch hw hfix' n⟩

/-- **Concrete nontrivial instance** (declaration 7): at
`G = m₀ = m₁ = 1` (bare seat values in rational units,
never Newton's measured constant, K-BR2-GVALUE),
`D j = j + 1` on `Fin 2`, `β = 1`, `α = 1/2`, the
heat-bath channel from `w = ![0, 1]` (all weight at the
far separation) satisfies `T w ≠ w` (not identity) and
`T w ≠ w*` (not reset), the closer separation is strictly
heavier (`w* 1 < w* 0`, decl 4), and cold collapse is
numeric with computed gap `1/2`: `1 − e^{−1/2} ≤ w* 0`
(cited `cold_collapse` spent). Rates constructed from
`w*` and chosen `α` (K-BR2-CHOSEN). -/
theorem newtonHeatBath_concrete_nontrivial :
    channelApply
        (heatBathChannel (1 / 2)
          (newtonThermalWeight 1 1 1
            (fun j : Fin 2 => (j.val : ℚ) + 1) 1)) ![0, 1]
      ≠ ![0, 1] ∧
    channelApply
        (heatBathChannel (1 / 2)
          (newtonThermalWeight 1 1 1
            (fun j : Fin 2 => (j.val : ℚ) + 1) 1)) ![0, 1]
      ≠ newtonThermalWeight 1 1 1
          (fun j : Fin 2 => (j.val : ℚ) + 1) 1 ∧
    newtonThermalWeight 1 1 1
        (fun j : Fin 2 => (j.val : ℚ) + 1) 1 1
      < newtonThermalWeight 1 1 1
          (fun j : Fin 2 => (j.val : ℚ) + 1) 1 0 ∧
    1 - Real.exp (-(1 / 2 : ℝ))
      ≤ newtonThermalWeight 1 1 1
          (fun j : Fin 2 => (j.val : ℚ) + 1) 1 0 := by
  set D : Fin 2 → ℚ := fun j => (j.val : ℚ) + 1 with hDdef
  have hDpos : ∀ j : Fin 2, 0 < D j := by
    intro j
    show (0 : ℚ) < (j.val : ℚ) + 1
    positivity
  have hDmono : StrictMono D := by
    intro a b hab
    show (a.val : ℚ) + 1 < (b.val : ℚ) + 1
    have : a.val < b.val := hab
    exact_mod_cast Nat.add_lt_add_right this 1
  have hv0 : 0 < newtonThermalWeight 1 1 1 D 1 0 :=
    ModularVariance.gibbsProb_pos _ _ _
  have hact : channelApply
        (heatBathChannel (1 / 2) (newtonThermalWeight 1 1 1 D 1))
        ![0, 1] 0
      = (1 / 2) * newtonThermalWeight 1 1 1 D 1 0 := by
    show (∑ i, heatBathChannel (1 / 2)
        (newtonThermalWeight 1 1 1 D 1) 0 i * ![0, 1] i)
      = (1 / 2) * newtonThermalWeight 1 1 1 D 1 0
    rw [Fin.sum_univ_two]
    simp [heatBathChannel]
  have hgap : sepGap 1 1 1 D (by norm_num) = 1 / 2 := by
    unfold sepGap sepEnergy
    norm_num [hDdef]
  have hcold := cold_collapse (G := 1) (m₀ := 1) (m₁ := 1)
    (D := D) (by norm_num) (by norm_num) (by norm_num)
    hDpos hDmono (by norm_num) (β := 1) (by norm_num)
  rw [hgap] at hcold
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    rw [hact] at h0
    change (1 / 2) * newtonThermalWeight 1 1 1 D 1 0 = 0 at h0
    linarith
  · intro h
    have h0 := congrFun h 0
    rw [hact] at h0
    linarith
  · exact newtonThermalWeight_strictAnti (by norm_num)
      (by norm_num) (by norm_num) hDpos hDmono (by norm_num)
      (by decide)
  · have h0 : (⟨0, by norm_num⟩ : Fin 2) = 0 := rfl
    rw [h0] at hcold
    norm_num at hcold ⊢
    exact hcold

/-- **Hot washout at the seat** (declaration 8): at
`β = 0` the Newton thermal weight is uniform, `1/k` at
every separation — the potential data is washed out
(cited `hot_washout`). The cold/hot pair brackets the
seat; neither end is a dynamics. -/
theorem newtonThermalWeight_hot_washout {k : ℕ} (hk : 0 < k)
    {G m₀ m₁ : ℚ} {D : Fin k → ℚ} (j : Fin k) :
    newtonThermalWeight G m₀ m₁ D 0 j = 1 / (k : ℝ) :=
  hot_washout hk j

/-- **Failed closure: identity on separations does not
thermalize** (declaration 9): for `k ≥ 2` the identity
channel is stochastic, detailed-balanced w.r.t. `w*`, and
fixes `w*`, yet is NOT primitive in BR-T's sense (cited
`identity_detailedBalance_not_primitive`). A channel on
the Newton seat — even detailed-balanced, even fixing the
cold-collapse weight — earns no convergence; primitivity
is the missing datum. Chair 1 remains unspent: nothing
here falls. -/
theorem newton_identity_not_primitive {k : ℕ} (hk : 2 ≤ k)
    {G m₀ m₁ : ℚ} {D : Fin k → ℚ} {β : ℝ} :
    IsStochasticChannel (channelId : Fin k → Fin k → ℝ) ∧
    DetailedBalance (channelId : Fin k → Fin k → ℝ)
      (newtonThermalWeight G m₀ m₁ D β) ∧
    channelApply (channelId : Fin k → Fin k → ℝ)
        (newtonThermalWeight G m₀ m₁ D β)
      = newtonThermalWeight G m₀ m₁ D β ∧
    ¬ IsPrimitiveChannel (channelId : Fin k → Fin k → ℝ)
        (newtonThermalWeight G m₀ m₁ D β) := by
  haveI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨hDB, hprim⟩ := identity_detailedBalance_not_primitive
    (v := newtonThermalWeight G m₀ m₁ D β)
    (fun i => ModularVariance.gibbsProb_pos _ _ i)
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by
      intro h
      have := congrArg Fin.val h
      change (0 : ℕ) = 1 at this
      exact Nat.zero_ne_one this⟩
  exact ⟨channelId_isStochastic, hDB, channelApply_id _, hprim⟩

/-- **Ceiling card** (declaration 10, definition): T5 ·
NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0. Finite
channel on separations + Gibbs fixed point at `U(d)` +
ratio/ordering + cold collapse read at the fixed point +
BR-T heat-bath instance + identity distinction only;
Chair 1 fall primitive NOT spent, no orbits, no force, no
`β`-fall rate, no `G` value, MT-NEWT-TH open, continuum
and gravothermal claims fenced, none made. -/
def NewtonThermalChannelBridgeCeiling : Prop := True

end ThetLogos
