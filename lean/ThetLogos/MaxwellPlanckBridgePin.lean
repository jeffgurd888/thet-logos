import Mathlib.Tactic
import ThetLogos.MaxwellQuadSpectrum
import ThetLogos.ThermalTemporalBridgePin

/-!
# ThetLogos.MaxwellPlanckBridgePin — BR-1 Maxwell–Planck mode weld

BR-1 Maxwell–Planck mode weld, banked lane-grade 2026-12-12.
Scope: `thermal-bridges-program-2026-12-12.md` (BR-1),
`scope-bridge-lineup-completeness-2026-12-12.md`.
**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0.
Census unmoved at bank (16,989/871, ledger 262).**

Governing ruling: **no theorem inherits more certainty than its
primitives warrant.** Conditions are retained on the face;
failed closures are recorded as theorems (decls 8–9); no
primitive is proved from itself; no circularity — the Maxwell
spectrum and the Planck occupation are cited standing piers,
and the weld is their composition at one finite seat.

## Duplicate check (firsthand, tree grep 2026-12-12)

`MaxwellPlanck` / Maxwell–Planck adjacency: zero hits. Standing
piers cited, never re-proved:

- `MaxwellQuadSpectrum` (MAX-3) — `maxwellTransverseEig N k`
  `= 4·∑ᵢ sin²(π(kᵢ).val/N)`, `clause1`: at Even `N` it is an
  eigenvalue of `maxwellOp N` at every spatial momentum `k`,
  and `0` is an eigenvalue (gauge/longitudinal mode);
  `modeSin3_pos`, `maxwellTransverseEig_zero`, `clause5`
  (gap value at `k = (1,0,0)`).
- `KernelHeatPlanckBridge` (KHP) — `meanOccupation_eq_planck`
  (KHP-2: mean occupation of a mode of energy `E > 0` at
  `β > 0` is `planckFactor β E`), `gibbsMeanEnergy_eq`
  (KHP-4: total mean energy is the Planck sum; zero-point
  excluded by that module's standing flag).
- `ThermalTemporalBridgePin` (BR-0, `fcd531f6e`) — template
  card: residual antitone/nonnegative, per-step production
  `σ n = infoLayer … n ≥ 0` from cited DPI, certificate
  zero-iff fixed iterate; identity countermodel (its decl 7)
  and reset inhabitation retained by citation.
- `ThermalizationBridgePin` (BR-T, `7b37b7c92`) — convergence
  is earned only under detailed balance + primitivity; this
  brick claims no convergence and assumes neither.

## What is proved (finite seat, one joint)

Seat: Even `N` (so `N ≥ 2`), spatial momenta
`k : Fin 3 → ZMod N`, `k ≠ 0`, mode energies
`E k = maxwellTransverseEig N k`, `β > 0`.

1. Every nonzero momentum carries a strictly positive mode
   energy (decl 1) — the positivity hypothesis KHP needs is
   earned from the spectrum, not assumed.
2. `E k` is an eigenvalue of `maxwellOp N` (cited) and the
   mode's mean occupation is the Planck factor at `E k`
   (decl 2). MT-MAX-TH is discharged at this finite seat in
   exactly this form: occupation per Maxwell eigenvalue.
3. The weld does not collapse to a scalar rename: distinct
   momenta carry distinct energies with strictly ordered
   occupations — `E(1,1,0) = 2·E(1,0,0) > E(1,0,0) > 0` and
   occupation strictly decreases in mode energy (decls 3–4).
   Axis degeneracy is also recorded: `E(1,0,0) = E(0,1,0)`
   with equal occupations (decl 7) — degeneracy across axes,
   non-degeneracy across shells; neither is hidden.
4. Total mean energy over all nonzero momenta is the Planck
   mode sum (decl 5, KHP-4 cited).
5. Joint card (decl 6): at the same seat, under a stochastic
   channel `T` fixing the Gibbs weight at the mode energies
   (hypothesis retained) and full support along iterates
   (retained), BR-0's template clauses — residual antitone,
   `σ n ≥ 0` per step, certificate zero-iff fixed iterate —
   hold together with per-mode eigenvalue/occupation and the
   total Planck sum. `σ` is entropy *production* per step
   (Second-Law Layer Ruling), never a synonym.
6. **Failed closures, recorded.** The zero/gauge mode is
   excluded by force, not cosmetics: `E 0 = 0`, positivity
   fails, and the Planck factor there is the junk value `0`
   (decl 8) — the longitudinal sector is not thermalized by
   this weld. And `σ ≥ 0` alone still buys no equilibrium:
   the identity channel on the mode seat fixes `w*`, has
   `σ n = 0` and constant iterates from `w ≠ w*` (decl 9,
   BR-0's countermodel transported to this seat). Convergence
   needs BR-T's primitivity, not assumed here.

## Kills / fences, on the face

- **K-BR1-RENAME / degeneracy kill**: if the spectrum
  collapsed to one scalar, decl 4 would be false; it is
  proved, so the mode structure does work. Conversely decl 7
  fences any claim that distinct momenta give distinct
  occupations.
- **K-BR1-CHOSEN**: `N`, `β`, `T`, `w` are seat data /
  retained hypotheses, never derived; mode energies are the
  standing operator's eigenvalues, not chosen numbers.
- **K-BR1-CONTINUUM**: no continuum mode density, no
  Stefan–Boltzmann/Wien law, no `c`/`ℏ` or valued constant;
  finite `N`, finite mode sum only.
- **K-BR1-FARADAY**: no time coupling, no EMF/flux
  fluctuation — that is BR-4's seat, not this brick's.
- **K-BR1-LIMIT**: no convergence/limit language; decl 9
  proves the retained hypotheses cannot support it.
- Zero-point energy excluded exactly as KHP flags it; the
  ladder reading of mean energy is never identified with a
  site mean energy at `w*` (BR-0 weld-fork precision).
-/

namespace ThetLogos

/-- **Nonzero momenta have positive mode energy**
(declaration 1): at `N ≥ 2`, `k ≠ 0` implies
`0 < maxwellTransverseEig N k`. Some component is nonzero,
its sine profile is positive (`modeSin3_pos`, cited), and
every term of the spectral sum is a square. This earns the
positivity hypothesis the Planck occupation clause needs. -/
theorem maxwellPlanck_eig_pos {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {k : Fin 3 → ZMod N} (hk : k ≠ 0) :
    0 < maxwellTransverseEig N k := by
  obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
    by_contra h
    push Not at h
    exact hk (funext h)
  unfold maxwellTransverseEig
  apply mul_pos (by norm_num)
  apply Finset.sum_pos'
  · intro i _
    exact sq_nonneg _
  · exact ⟨j, Finset.mem_univ j,
      sq_pos_of_pos (modeSin3_pos hN k j hj)⟩

/-- **Planck occupation per Maxwell eigenvalue**
(declaration 2): at Even `N`, `β > 0`, and `k ≠ 0`, the
transverse value `maxwellTransverseEig N k` is an eigenvalue
of `maxwellOp N` (MAX-3 `clause1`, cited) and the mean
occupation of that mode is `planckFactor β (E k)` (KHP-2
`meanOccupation_eq_planck`, cited; positivity from decl 1).
MT-MAX-TH discharged at this finite seat, in this form only. -/
theorem maxwellPlanck_occupation {N : ℕ} [NeZero N]
    (hN : Even N) {β : ℝ} (hβ : 0 < β)
    {k : Fin 3 → ZMod N} (hk : k ≠ 0) :
    Module.End.HasEigenvalue (maxwellOp N)
        (maxwellTransverseEig N k) ∧
      meanOccupation β (maxwellTransverseEig N k)
        = planckFactor β (maxwellTransverseEig N k) := by
  have hEven := hN
  obtain ⟨r, hr⟩ := hN
  have h2 : 2 ≤ N := by
    have hN0 : N ≠ 0 := NeZero.ne N
    omega
  exact ⟨(clause1 hEven k).1,
    meanOccupation_eq_planck (maxwellPlanck_eig_pos h2 hk) hβ⟩

/-- **Planck factor strictly decreases in mode energy**
(declaration 3): at `β > 0`, `0 < E₁ < E₂` implies
`planckFactor β E₂ < planckFactor β E₁`. The occupation
ordering decl 4 reads off the spectrum; proved from the
factor's definition and strict monotonicity of `exp`. -/
theorem maxwellPlanck_factor_strictAnti {β E₁ E₂ : ℝ}
    (hβ : 0 < β) (hE₁ : 0 < E₁) (h : E₁ < E₂) :
    planckFactor β E₂ < planckFactor β E₁ := by
  unfold planckFactor
  apply one_div_lt_one_div_of_lt
  · have : (1 : ℝ) < Real.exp (β * E₁) := by
      rw [Real.one_lt_exp_iff]
      exact mul_pos hβ hE₁
    linarith
  · have hexp : Real.exp (β * E₁) < Real.exp (β * E₂) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h hβ)
    linarith

/-- **Distinct modes, distinct energies, ordered occupations**
(declaration 4 — the degeneracy/rename kill, survived): at
`N ≥ 2`, `β > 0`, the momenta `k₁ = (1,0,0)` and
`k₂ = (1,1,0)` are both nonzero, `E k₂ = 2 · E k₁`,
`0 < E k₁`, and the mean occupation at `k₂` is strictly
below that at `k₁`. The spectrum does not collapse to a
scalar; mode structure does work in the weld. -/
theorem maxwellPlanck_distinct_modes {N : ℕ} [NeZero N]
    (hN : 2 ≤ N) {β : ℝ} (hβ : 0 < β) :
    ∃ k₁ k₂ : Fin 3 → ZMod N, k₁ ≠ 0 ∧ k₂ ≠ 0 ∧
      maxwellTransverseEig N k₂
        = 2 * maxwellTransverseEig N k₁ ∧
      0 < maxwellTransverseEig N k₁ ∧
      meanOccupation β (maxwellTransverseEig N k₂)
        < meanOccupation β (maxwellTransverseEig N k₁) := by
  have hv1 : ((1 : ZMod N)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (by omega : 1 < N)]
  have hone : (1 : ZMod N) ≠ 0 := by
    intro h
    rw [h, ZMod.val_zero] at hv1
    exact one_ne_zero hv1.symm
  have heig₁ : maxwellTransverseEig N ![1, 0, 0]
      = 4 * Real.sin (Real.pi / (N : ℝ)) ^ 2 := by
    unfold maxwellTransverseEig
    rw [Fin.sum_univ_three]
    simp [hv1]
  have heig₂ : maxwellTransverseEig N ![1, 1, 0]
      = 2 * (4 * Real.sin (Real.pi / (N : ℝ)) ^ 2) := by
    unfold maxwellTransverseEig
    rw [Fin.sum_univ_three]
    simp [hv1]
    ring
  have hk₁ : (![1, 0, 0] : Fin 3 → ZMod N) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp at this
    exact hone this
  have hk₂ : (![1, 1, 0] : Fin 3 → ZMod N) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp at this
    exact hone this
  have hpos : 0 < maxwellTransverseEig N ![1, 0, 0] :=
    maxwellPlanck_eig_pos hN hk₁
  refine ⟨![1, 0, 0], ![1, 1, 0], hk₁, hk₂,
    by rw [heig₁, heig₂], hpos, ?_⟩
  rw [meanOccupation_eq_planck
        (maxwellPlanck_eig_pos hN hk₂) hβ,
    meanOccupation_eq_planck hpos hβ]
  apply maxwellPlanck_factor_strictAnti hβ hpos
  rw [heig₁] at hpos
  rw [heig₁, heig₂]
  linarith

/-- **Total mean energy is the Planck mode sum**
(declaration 5): at `N ≥ 2`, `β > 0`, the total mean energy
over all nonzero momenta is
`∑ k ≠ 0, E k · planckFactor β (E k)`. KHP-4
(`gibbsMeanEnergy_eq`, cited) at the mode family
`k ↦ maxwellTransverseEig N k` over the subtype `k ≠ 0`;
positivity per mode is decl 1. Zero-point excluded, per
KHP's standing flag. -/
theorem maxwellPlanck_total_energy {N : ℕ} [NeZero N]
    (hN : 2 ≤ N) {β : ℝ} (hβ : 0 < β) :
    gibbsMeanEnergy
        (fun k : {k : Fin 3 → ZMod N // k ≠ 0} =>
          maxwellTransverseEig N k.1) β
      = ∑ k : {k : Fin 3 → ZMod N // k ≠ 0},
          maxwellTransverseEig N k.1
            * planckFactor β (maxwellTransverseEig N k.1) :=
  gibbsMeanEnergy_eq β hβ
    (fun k => maxwellPlanck_eig_pos hN k.2)

set_option linter.style.haveILetI false in
/-- **BR-1 joint card** (declaration 6): at Even `N`,
`β > 0`, under a stochastic channel `T` on the nonzero-mode
seat fixing the Gibbs weight at the mode energies
(hypothesis retained — existence of a nontrivial such `T`
is BR-T's seat, not claimed here), probability `w`, and
full support along iterates (retained): every mode energy
is a `maxwellOp N` eigenvalue with Planck occupation, total
mean energy is the Planck mode sum, residual is antitone,
per-step production `σ n ≥ 0` (BR-0 template, cited; sign
from DPI, never assumed), and the certificate vanishes
exactly at fixed iterates. No convergence (decl 9). -/
theorem maxwellPlanck_card {N : ℕ} [NeZero N] (hN : Even N)
    {β : ℝ} (hβ : 0 < β)
    {T : {k : Fin 3 → ZMod N // k ≠ 0}
      → {k : Fin 3 → ZMod N // k ≠ 0} → ℝ}
    {w : {k : Fin 3 → ZMod N // k ≠ 0} → ℝ}
    (hT : IsStochasticChannel T) (hw : IsProbWeight w)
    (hinv : channelApply T
        (ModularVariance.gibbsProb
          (fun k : {k : Fin 3 → ZMod N // k ≠ 0} =>
            maxwellTransverseEig N k.1) β)
      = ModularVariance.gibbsProb
          (fun k : {k : Fin 3 → ZMod N // k ≠ 0} =>
            maxwellTransverseEig N k.1) β)
    (hs : ∀ n j, 0 < channelApply T ((channelApply T)^[n] w) j) :
    (∀ k : {k : Fin 3 → ZMod N // k ≠ 0},
      Module.End.HasEigenvalue (maxwellOp N)
          (maxwellTransverseEig N k.1) ∧
        meanOccupation β (maxwellTransverseEig N k.1)
          = planckFactor β (maxwellTransverseEig N k.1)) ∧
    gibbsMeanEnergy
        (fun k : {k : Fin 3 → ZMod N // k ≠ 0} =>
          maxwellTransverseEig N k.1) β
      = ∑ k : {k : Fin 3 → ZMod N // k ≠ 0},
          maxwellTransverseEig N k.1
            * planckFactor β (maxwellTransverseEig N k.1) ∧
    Antitone (residualInfo T
      (fun k : {k : Fin 3 → ZMod N // k ≠ 0} =>
        maxwellTransverseEig N k.1) β w) ∧
    (∀ n, 0 ≤ infoLayer T
      (fun k : {k : Fin 3 → ZMod N // k ≠ 0} =>
        maxwellTransverseEig N k.1) β w n) ∧
    (∀ n, 0 ≤ planckCert T ((channelApply T)^[n] w) ∧
      (planckCert T ((channelApply T)^[n] w) = 0 ↔
        channelApply T ((channelApply T)^[n] w)
          = (channelApply T)^[n] w)) := by
  have hEven := hN
  obtain ⟨r, hr⟩ := hN
  have h2 : 2 ≤ N := by
    have hN0 : N ≠ 0 := NeZero.ne N
    omega
  have hv1 : ((1 : ZMod N)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (by omega : 1 < N)]
  haveI : Nonempty {k : Fin 3 → ZMod N // k ≠ 0} :=
    ⟨⟨![1, 0, 0], by
      intro h
      have h0 := congrFun h 0
      simp only [Matrix.cons_val_zero, Pi.zero_apply] at h0
      rw [h0, ZMod.val_zero] at hv1
      exact one_ne_zero hv1.symm⟩⟩
  have hcard := thermalTemporal_template_card hβ
    (fun k => maxwellPlanck_eig_pos h2 k.2) hT hw hinv hs
  exact ⟨fun k => maxwellPlanck_occupation hEven hβ k.2,
    maxwellPlanck_total_energy h2 hβ,
    hcard.1, hcard.2.2.1, hcard.2.2.2.1⟩

/-- **Axis degeneracy, recorded** (declaration 7): at
`N ≥ 2`, `β > 0`, the distinct nonzero momenta `(1,0,0)`
and `(0,1,0)` carry equal mode energies and equal Planck
occupations. Degeneracy across axes stands beside decl 4's
non-degeneracy across shells; distinct momenta do not in
general give distinct occupations, and no such claim is
made anywhere in this brick. -/
theorem maxwellPlanck_axis_degeneracy {N : ℕ} [NeZero N]
    (hN : 2 ≤ N) {β : ℝ} (_hβ : 0 < β) :
    ∃ k₁ k₂ : Fin 3 → ZMod N, k₁ ≠ k₂ ∧ k₁ ≠ 0 ∧ k₂ ≠ 0 ∧
      maxwellTransverseEig N k₁ = maxwellTransverseEig N k₂ ∧
      meanOccupation β (maxwellTransverseEig N k₁)
        = meanOccupation β (maxwellTransverseEig N k₂) ∧
      0 < maxwellTransverseEig N k₁ := by
  have hv1 : ((1 : ZMod N)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (by omega : 1 < N)]
  have hone : (1 : ZMod N) ≠ 0 := by
    intro h
    rw [h, ZMod.val_zero] at hv1
    exact one_ne_zero hv1.symm
  have heig₁ : maxwellTransverseEig N ![1, 0, 0]
      = 4 * Real.sin (Real.pi / (N : ℝ)) ^ 2 := by
    unfold maxwellTransverseEig
    rw [Fin.sum_univ_three]
    simp [hv1]
  have heig₂ : maxwellTransverseEig N ![0, 1, 0]
      = 4 * Real.sin (Real.pi / (N : ℝ)) ^ 2 := by
    unfold maxwellTransverseEig
    rw [Fin.sum_univ_three]
    simp [hv1]
  have hk₁ : (![1, 0, 0] : Fin 3 → ZMod N) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp at this
    exact hone this
  have hk₂ : (![0, 1, 0] : Fin 3 → ZMod N) ≠ 0 := by
    intro h
    have := congrFun h 1
    simp at this
    exact hone this
  have hne : (![1, 0, 0] : Fin 3 → ZMod N) ≠ ![0, 1, 0] := by
    intro h
    have := congrFun h 0
    simp at this
    exact hone this
  refine ⟨![1, 0, 0], ![0, 1, 0], hne, hk₁, hk₂,
    by rw [heig₁, heig₂], ?_,
    maxwellPlanck_eig_pos hN hk₁⟩
  rw [heig₁, heig₂]

/-- **Failed closure: the zero/gauge mode carries no Planck
occupation** (declaration 8). At Even `N`, `0` is an
eigenvalue of `maxwellOp N` (cited) and
`maxwellTransverseEig N 0 = 0` (cited), so the positivity
hypothesis of decl 2 fails there and the Planck factor is
the junk value `0`. The exclusion of `k = 0` from the mode
seat is forced; the longitudinal sector is not thermalized
by this weld, and no occupation is claimed for it. -/
theorem maxwellPlanck_zero_mode_obstruction {N : ℕ} [NeZero N]
    (hN : Even N) (β : ℝ) :
    Module.End.HasEigenvalue (maxwellOp N) 0 ∧
    maxwellTransverseEig N (0 : Fin 3 → ZMod N) = 0 ∧
    ¬ 0 < maxwellTransverseEig N (0 : Fin 3 → ZMod N) ∧
    planckFactor β (maxwellTransverseEig N (0 : Fin 3 → ZMod N))
      = 0 := by
  refine ⟨(clause1 hN 0).2, maxwellTransverseEig_zero, ?_, ?_⟩
  · rw [maxwellTransverseEig_zero]
    exact lt_irrefl 0
  · rw [maxwellTransverseEig_zero]
    simp [planckFactor]

set_option linter.style.haveILetI false in
/-- **Failed closure: `σ ≥ 0` buys no equilibrium at the
Maxwell seat** (declaration 9). At Even `N`, the identity
channel on the nonzero-mode seat is stochastic, fixes the
Gibbs weight `w*` at the mode energies, and from a
probability weight `w ≠ w*` every iterate is `w` itself
with per-step production `σ n = 0`. Monotone residual and
vanishing production, without BR-T primitivity (not
assumed), prove no convergence to `w*` — BR-0's countermodel
transported to this seat, conditions retained. -/
theorem maxwellPlanck_identity_countermodel {N : ℕ} [NeZero N]
    (hN : Even N) (β : ℝ) :
    ∃ T : {k : Fin 3 → ZMod N // k ≠ 0}
        → {k : Fin 3 → ZMod N // k ≠ 0} → ℝ,
      ∃ w : {k : Fin 3 → ZMod N // k ≠ 0} → ℝ,
        IsStochasticChannel T ∧ IsProbWeight w ∧
        channelApply T
            (ModularVariance.gibbsProb
              (fun k : {k : Fin 3 → ZMod N // k ≠ 0} =>
                maxwellTransverseEig N k.1) β)
          = ModularVariance.gibbsProb
              (fun k : {k : Fin 3 → ZMod N // k ≠ 0} =>
                maxwellTransverseEig N k.1) β ∧
        w ≠ ModularVariance.gibbsProb
              (fun k : {k : Fin 3 → ZMod N // k ≠ 0} =>
                maxwellTransverseEig N k.1) β ∧
        ∀ n : ℕ, (channelApply T)^[n] w = w ∧
          infoLayer T
            (fun k : {k : Fin 3 → ZMod N // k ≠ 0} =>
              maxwellTransverseEig N k.1) β w n = 0 := by
  obtain ⟨r, hr⟩ := hN
  have h2 : 2 ≤ N := by
    have hN0 : N ≠ 0 := NeZero.ne N
    omega
  have hv1 : ((1 : ZMod N)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (by omega : 1 < N)]
  have hone : (1 : ZMod N) ≠ 0 := by
    intro h
    rw [h, ZMod.val_zero] at hv1
    exact one_ne_zero hv1.symm
  have hk₁ : (![1, 0, 0] : Fin 3 → ZMod N) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp at this
    exact hone this
  have hk₂ : (![0, 1, 0] : Fin 3 → ZMod N) ≠ 0 := by
    intro h
    have := congrFun h 1
    simp at this
    exact hone this
  classical
  haveI : Nonempty {k : Fin 3 → ZMod N // k ≠ 0} :=
    ⟨⟨![1, 0, 0], hk₁⟩⟩
  refine ⟨fun j i => if j = i then (1 : ℝ) else 0,
    Pi.single ⟨![1, 0, 0], hk₁⟩ 1, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro j i
      show 0 ≤ (if j = i then (1 : ℝ) else 0)
      split_ifs <;> norm_num
    · intro i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · simp
  · constructor
    · intro i
      rw [Pi.single_apply]
      split_ifs <;> norm_num
    · simp
  · exact thermalTemporal_identityChannel_apply _
  · intro h
    have hne : (⟨![0, 1, 0], hk₂⟩ :
        {k : Fin 3 → ZMod N // k ≠ 0})
        ≠ ⟨![1, 0, 0], hk₁⟩ := by
      intro hh
      have := congrFun (Subtype.ext_iff.mp hh) 0
      simp at this
      exact hone this.symm
    have hb := congrFun h ⟨![0, 1, 0], hk₂⟩
    rw [Pi.single_eq_of_ne hne] at hb
    have hpos := ModularVariance.gibbsProb_pos
      (fun k : {k : Fin 3 → ZMod N // k ≠ 0} =>
        maxwellTransverseEig N k.1) β ⟨![0, 1, 0], hk₂⟩
    rw [← hb] at hpos
    exact lt_irrefl 0 hpos
  · intro n
    have hiter : ∀ m : ℕ,
        (channelApply (fun j i :
            {k : Fin 3 → ZMod N // k ≠ 0} =>
          if j = i then (1 : ℝ) else 0))^[m]
            (Pi.single ⟨![1, 0, 0], hk₁⟩ 1)
          = Pi.single ⟨![1, 0, 0], hk₁⟩ 1 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih]
        exact thermalTemporal_identityChannel_apply _
    refine ⟨hiter n, ?_⟩
    unfold infoLayer residualInfo
    rw [hiter n, hiter (n + 1), sub_self]

/-- **Ceiling card** (declaration 10, definition): T5 ·
NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0. Finite
Maxwell spectrum + Planck occupation composition only; no
continuum/Stefan–Boltzmann/Wien content, no Faraday time
coupling (BR-4), no convergence without BR-T primitivity,
no longitudinal-sector occupation, no valued constants. -/
def MaxwellPlanckBridgeCeiling : Prop := True

end ThetLogos
