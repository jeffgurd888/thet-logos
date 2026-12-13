import Mathlib.Tactic
import ThetLogos.ThermalBetaTimeDictionaryPin
import ThetLogos.PlanckCertificatePin
import ThetLogos.KernelHeatPlanckBridge

/-!
# ThetLogos.ThermalTemporalBridgePin — BR-0 template bridge

BR-0 Einstein–Planck–Gibbs template bridge, banked lane-grade
2026-12-12. Scope: `scope-bridge-thermal-temporal-2026-12-12.md`,
`thermal-bridges-program-2026-12-12.md`,
`scope-bridge-lineup-completeness-2026-12-12.md`.
**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0.
Census unmoved at bank (16,989/871, ledger 262).**

Governing ruling: **no theorem inherits more certainty than its
primitives warrant.** Definitions, field names, and chosen
conventions are not proofs; conditional theorems retain their
conditions on the face; failed closures are recorded as theorems
(decl 7); no primitive is proved from itself.

## Duplicate check (firsthand, tree grep 2026-12-12)

No module composes certificate + iterates + Planck fixed point +
per-step production at one seat; `ThermalTemporalBridge` /
template-bridge names have zero hits. Standing piers cited,
never re-proved:

- `EinsteinPlanckGibbsWeldPin` — static weld, statistics fork
  `U_P − U_F = 2·U_P(2β)`; no time evolution, no production.
- `KernelHeatPlanckBridge` (KHP) — mean occupation = Planck
  factor, `gibbsMeanEnergy_eq` Planck sum (decl 4 instantiates).
- `PlanckCertificatePin` (Field 5) — `planckCert`, zero-iff
  fixed point, reset channel (decls 3, 8 instantiate).
- `GibbsChannelSignPin` / DPI — iterate-antitone sign (decl 1).
- `ThermalBetaTimeDictionaryPin` (ledger 262) — `residualInfo`,
  `infoLayer`, layer nonnegativity, conditional β↔t dictionary
  with failed closure (β alone does not determine it). This
  brick reuses its residual/layer names, never restates them.
- KMS / modular thermal time (`KMSBridge`, `ThermalClock`) —
  temporal pier cited in prose; no modular claim is made here,
  and step count is not identified with modular time (MT-BR-4).

## What is proved (finite seat, one joint)

Seat: finite modes `lam : ι → ℝ`, `lam > 0`, `β > 0`, Planck/Gibbs
weight `w* = gibbsProb lam β`, stochastic channel `T` with
`T w* = w*` (**hypothesis retained**, existence for a nontrivial
`T` not claimed — MT-BR-2), probability initial weight `w`,
iterates `w_n = T^[n] w`, residual `R n = D(w_n ‖ w*)`
(`residualInfo`), per-step production `σ n = R n − R (n+1)`
(`infoLayer`).

1. `R` is antitone and bounded below by `0` (decls 1–2).
2. Certificate along the sequence: `C_T(w_n) ≥ 0`, zero iff
   `w_n` is a fixed point of `T` — under a retained full-support
   hypothesis on the next iterate (decl 3).
3. Mode-family mean energy at the seat is the Planck sum
   `gibbsMeanEnergy lam β = ∑ i, lam i · planckFactor β (lam i)`
   (decl 4, KHP-4 cited). **Precision:** this is the bosonic
   ladder reading; it is NOT `ModularVariance.meanEnergy` at
   `w*` (the finite-site reading) — the weld's fork proves the
   two readings differ, and they are never identified here.
4. All clauses at the same seat, conditions retained (decl 5,
   the template card BR-1…BR-4 instantiate).
5. **Failed closure, recorded** (decl 7): the identity channel
   satisfies every template hypothesis, yet `R n = R 0 > 0` for
   all `n`, `σ n = 0`, and `C_T(w_n) = 0` with `w_n ≠ w*`.
   Monotonicity + certificate-vanishing do NOT yield convergence
   or equilibrium; primitivity/uniqueness (MT-BR-1) is genuinely
   missing data, not a formality. Certificate zero means fixed
   point, never `w*`, without uniqueness.
6. The seat is inhabited by the reset channel (decl 8, cited):
   hypotheses are satisfiable, by a trivial channel only —
   a concrete nontrivial thermalizing `T` remains MT-BR-2.

## Einstein card (absence, never bridged)

The Einstein/spacetime pier is ABSENT as equations and is carded
by citation only, exactly as in `EinsteinPlanckGibbsWeldPin`:
the spectral action's a₂ slot (`a2GravCoeff`, `cpecEinsteinSlotCoeff`)
is occupied, separated, nonzero, and IMPORTED, not derived;
W4 Planck–Einstein is registered UNSTATABLE
(`CpecW4PlanckEinsteinAbsent`) — no manifold, no metric, no
stress-energy tensor, no field equation is statable in-tree.
This brick states, feeds, and bounds none of it. MT-BR-3 stands.

## Kills / fences, on the face

- **K-BR-RENAME**: residual/layer/certificate definitions and
  single-pier instantiations alone are not content; the claimed
  joint is decl 5 (all clauses, one seat) plus decl 7 (the
  countermodel bounding what the template can ever conclude).
- **K-BR-C**: no `c`, `ℏ`, `G`, or valued constant in any
  statement; `lam`, `β`, `T`, `w` are seat data/hypotheses.
- **K-BR-EINSTEIN**: any reading of this brick as deriving or
  bridging Einstein equations / spacetime is void on sight.
- **K-BR-SYNONYM**: `σ n` is entropy *production* per step
  (Second-Law Layer Ruling), never an entropy-non-decrease
  synonym; Clausius/Kelvin forms are not adopted by naming.
- **K-BR-LIMIT**: no convergence/limit language; decl 7 proves
  the template hypotheses cannot support it (MT-BR-1 open).
- MT-BR-2 (nontrivial `T`), MT-BR-3 (spacetime admission),
  MT-BR-4 (β↔t dictionary; ledger 262's conditional form and
  its failed closure stand) — all open, none assumed.
-/

namespace ThetLogos

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- **Residual is antitone along iterates** (declaration 1):
under stochastic `T`, probability `w`, and Gibbs invariance
`T w* = w*` (hypothesis retained), `R` is antitone in `n`.
Route: cited iterate DPI
(`relEntropyW_channelApply_iterate_succ_le_of_invariant`) at
the Gibbs reference, whose probability/full-support facts are
`ModularVariance`'s, cited. Monotone only — no limit (K-BR-LIMIT). -/
theorem thermalTemporal_residual_antitone {T : ι → ι → ℝ}
    {lam : ι → ℝ} {β : ℝ} {w : ι → ℝ}
    (hT : IsStochasticChannel T) (hw : IsProbWeight w)
    (hinv : channelApply T (ModularVariance.gibbsProb lam β)
      = ModularVariance.gibbsProb lam β) :
    Antitone (residualInfo T lam β w) := by
  apply antitone_nat_of_succ_le
  intro n
  have hv : IsProbWeight (ModularVariance.gibbsProb lam β) :=
    ⟨fun i => (ModularVariance.gibbsProb_pos lam β i).le,
      ModularVariance.sum_gibbsProb lam β⟩
  have h := relEntropyW_channelApply_iterate_succ_le_of_invariant
    hT hw hv (fun i => ModularVariance.gibbsProb_pos lam β i)
    hinv n
  unfold residualInfo
  exact h

/-- **Residual is bounded below** (declaration 2): `0 ≤ R n`
for every `n`, cited Gibbs inequality at the full-support
Gibbs reference; iterates stay probability weights by S1
(`channelApply_isProbWeight`, cited). Antitone + bounded below
is all the template earns — decl 7 shows no limit follows. -/
theorem thermalTemporal_residual_nonneg {T : ι → ι → ℝ}
    {lam : ι → ℝ} {β : ℝ} {w : ι → ℝ}
    (hT : IsStochasticChannel T) (hw : IsProbWeight w) (n : ℕ) :
    0 ≤ residualInfo T lam β w n := by
  have hprob : IsProbWeight ((channelApply T)^[n] w) := by
    induction n with
    | zero => exact hw
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact channelApply_isProbWeight hT ih
  have hv : IsProbWeight (ModularVariance.gibbsProb lam β) :=
    ⟨fun i => (ModularVariance.gibbsProb_pos lam β i).le,
      ModularVariance.sum_gibbsProb lam β⟩
  unfold residualInfo
  exact relEntropyW_nonneg hprob hv
    (fun i => ModularVariance.gibbsProb_pos lam β i)

/-- **Certificate along the temporal sequence** (declaration 3):
at each iterate `w_n`, `0 ≤ C_T(w_n)` and `C_T(w_n) = 0` iff
`w_n` is a fixed point of `T`. Field 5's certificate
(`planckCert_nonneg`, `planckCert_eq_zero_iff_fixed`, cited)
read along iterates; full support of `T w_n` is a retained
hypothesis, and zero means fixed point — NOT `w*` — absent
uniqueness (decl 7). -/
theorem thermalTemporal_cert_along_iterates {T : ι → ι → ℝ}
    {w : ι → ℝ} (hT : IsStochasticChannel T) (hw : IsProbWeight w)
    (hs : ∀ n j, 0 < channelApply T ((channelApply T)^[n] w) j)
    (n : ℕ) :
    0 ≤ planckCert T ((channelApply T)^[n] w) ∧
    (planckCert T ((channelApply T)^[n] w) = 0 ↔
      channelApply T ((channelApply T)^[n] w)
        = (channelApply T)^[n] w) := by
  have hprob : IsProbWeight ((channelApply T)^[n] w) := by
    induction n with
    | zero => exact hw
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact channelApply_isProbWeight hT ih
  exact ⟨planckCert_nonneg hT hprob (hs n),
    planckCert_eq_zero_iff_fixed hT hprob (hs n)⟩

/-- **Planck mean energy at the seat** (declaration 4): for
positive modes at `β > 0`, the mode-family mean energy is the
Planck sum. KHP-4 (`gibbsMeanEnergy_eq`) cited, never
re-proved. Ladder reading only; the finite-site mean energy
at `w*` is a different number (weld fork) and is not claimed. -/
theorem thermalTemporal_planck_mean_energy {lam : ι → ℝ}
    {β : ℝ} (hβ : 0 < β) (hlam : ∀ i, 0 < lam i) :
    gibbsMeanEnergy lam β
      = ∑ i, lam i * planckFactor β (lam i) :=
  gibbsMeanEnergy_eq β hβ hlam

/-- **BR-0 template card** (declaration 5, the joint): at one
seat — positive modes, `β > 0`, stochastic `T` fixing the
Planck/Gibbs weight `w*` (hypothesis retained), probability
`w`, full support along iterates (retained) — residual is
antitone and nonnegative, per-step production `σ n ≥ 0`
(ledger-262 `infoLayer_nonneg`, cited; sign from DPI, never
assumed), the certificate vanishes exactly at fixed iterates,
and mode-family mean energy is the Planck sum. This is the
shape BR-1…BR-4 instantiate; a bridge whose named pier adds
nothing beyond this card dies by K-BR-RENAME. -/
theorem thermalTemporal_template_card {T : ι → ι → ℝ}
    {lam : ι → ℝ} {β : ℝ} {w : ι → ℝ}
    (hβ : 0 < β) (hlam : ∀ i, 0 < lam i)
    (hT : IsStochasticChannel T) (hw : IsProbWeight w)
    (hinv : channelApply T (ModularVariance.gibbsProb lam β)
      = ModularVariance.gibbsProb lam β)
    (hs : ∀ n j, 0 < channelApply T ((channelApply T)^[n] w) j) :
    Antitone (residualInfo T lam β w) ∧
    (∀ n, 0 ≤ residualInfo T lam β w n) ∧
    (∀ n, 0 ≤ infoLayer T lam β w n) ∧
    (∀ n, 0 ≤ planckCert T ((channelApply T)^[n] w) ∧
      (planckCert T ((channelApply T)^[n] w) = 0 ↔
        channelApply T ((channelApply T)^[n] w)
          = (channelApply T)^[n] w)) ∧
    gibbsMeanEnergy lam β
      = ∑ i, lam i * planckFactor β (lam i) :=
  ⟨thermalTemporal_residual_antitone hT hw hinv,
    fun n => thermalTemporal_residual_nonneg hT hw n,
    fun n => infoLayer_nonneg hT hw hinv n,
    fun n => thermalTemporal_cert_along_iterates hT hw hs n,
    thermalTemporal_planck_mean_energy hβ hlam⟩

/-- **Identity channel fixes every weight** (declaration 6,
auxiliary for the countermodel): the diagonal channel
`T j i = if j = i then 1 else 0` is stochastic and
`channelApply T u = u` for every `u`. -/
theorem thermalTemporal_identityChannel_apply (u : ι → ℝ) :
    channelApply (fun j i => if j = i then (1 : ℝ) else 0) u
      = u := by
  funext j
  show (∑ i, (if j = i then (1 : ℝ) else 0) * u i) = u j
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp only [if_neg (Ne.symm hij), zero_mul]
  · simp

/-- **Failed closure recorded: template hypotheses do not
yield convergence or equilibrium** (declaration 7). At the
concrete seat `lam = ![1, 2]`, `β = 1`, the identity channel
is stochastic, fixes `w*`, and from `w = ![1, 0] ≠ w*` every
iterate is `w` itself: residual stays at its positive initial
value, `σ n = 0`, and `C_T(w_n) = 0` although `w_n ≠ w*`.
Hence monotone residual + vanishing production + vanishing
certificate, without primitivity/uniqueness (MT-BR-1), prove
neither `R n → 0` nor equilibrium. No circular rescue: the
missing term is named, not assumed. -/
theorem thermalTemporal_identity_countermodel :
    ∃ T : Fin 2 → Fin 2 → ℝ, ∃ w : Fin 2 → ℝ,
      IsStochasticChannel T ∧ IsProbWeight w ∧
      channelApply T (ModularVariance.gibbsProb ![1, 2] 1)
        = ModularVariance.gibbsProb ![1, 2] 1 ∧
      w ≠ ModularVariance.gibbsProb ![1, 2] 1 ∧
      ∀ n : ℕ, (channelApply T)^[n] w = w ∧
        planckCert T ((channelApply T)^[n] w) = 0 ∧
        infoLayer T ![1, 2] 1 w n = 0 ∧
        residualInfo T ![1, 2] 1 w n
          = residualInfo T ![1, 2] 1 w 0 ∧
        0 < residualInfo T ![1, 2] 1 w 0 := by
  classical
  refine ⟨fun j i => if j = i then (1 : ℝ) else 0, ![1, 0],
    ?_, ?_, ?_, ?_, ?_⟩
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
      fin_cases i <;> simp
    · simp [Fin.sum_univ_two]
  · exact thermalTemporal_identityChannel_apply _
  · intro h
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_one] at h1
    have hpos := ModularVariance.gibbsProb_pos ![1, 2] 1 1
    rw [← h1] at hpos
    exact lt_irrefl 0 hpos
  · intro n
    have hw : IsProbWeight (![1, 0] : Fin 2 → ℝ) := by
      constructor
      · intro i
        fin_cases i <;> simp
      · simp [Fin.sum_univ_two]
    have hiter : ∀ k : ℕ,
        (channelApply (fun j i : Fin 2 =>
          if j = i then (1 : ℝ) else 0))^[k] ![1, 0] = ![1, 0] := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        exact thermalTemporal_identityChannel_apply _
    have hv : IsProbWeight
        (ModularVariance.gibbsProb ![1, 2] (1 : ℝ)) :=
      ⟨fun i => (ModularVariance.gibbsProb_pos _ _ i).le,
        ModularVariance.sum_gibbsProb _ _⟩
    have hDpos : 0 < residualInfo
        (fun j i : Fin 2 => if j = i then (1 : ℝ) else 0)
        ![1, 2] 1 ![1, 0] 0 := by
      unfold residualInfo
      simp only [Function.iterate_zero, id]
      have hnonneg := relEntropyW_nonneg hw hv
        (fun i => ModularVariance.gibbsProb_pos _ _ i)
      rcases eq_or_lt_of_le hnonneg with h0 | hpos
      · exfalso
        have hEq := (relEntropyW_eq_zero_iff hw hv
          (fun i => ModularVariance.gibbsProb_pos _ _ i)).mp
          h0.symm
        have h1 := congrFun hEq 1
        simp only [Matrix.cons_val_one] at h1
        have hpos := ModularVariance.gibbsProb_pos ![1, 2] 1 1
        rw [← h1] at hpos
        exact lt_irrefl 0 hpos
      · exact hpos
    refine ⟨hiter n, ?_, ?_, ?_, hDpos⟩
    · rw [hiter n]
      unfold planckCert
      rw [thermalTemporal_identityChannel_apply]
      exact relEntropyW_self hw
    · unfold infoLayer residualInfo
      rw [hiter n, hiter (n + 1), sub_self]
    · unfold residualInfo
      rw [hiter n]
      simp

/-- **Seat inhabited, trivially** (declaration 8): the
reset-to-`w*` channel (Field 5, cited) is stochastic, fixes
`w*`, and carries every probability weight to `w*` in one
step. Template hypotheses are satisfiable; that the only
constructed instance is trivial is MT-BR-2, carded, and no
nontrivial thermalizing channel is claimed. -/
theorem thermalTemporal_reset_inhabited (lam : ι → ℝ) (β : ℝ) :
    ∃ T : ι → ι → ℝ, IsStochasticChannel T ∧
      channelApply T (ModularVariance.gibbsProb lam β)
        = ModularVariance.gibbsProb lam β ∧
      ∀ w : ι → ℝ, IsProbWeight w →
        channelApply T w = ModularVariance.gibbsProb lam β := by
  have hv : IsProbWeight (ModularVariance.gibbsProb lam β) :=
    ⟨fun i => (ModularVariance.gibbsProb_pos lam β i).le,
      ModularVariance.sum_gibbsProb lam β⟩
  exact ⟨resetChannel (ModularVariance.gibbsProb lam β),
    resetChannel_isStochastic hv,
    channelApply_resetChannel hv,
    fun _ hw => channelApply_resetChannel hw⟩

/-- **Ceiling card** (declaration 9, definition): T5 ·
NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0. Finite
template composition + identity countermodel + reset
inhabitation only; no convergence (MT-BR-1), no nontrivial
channel (MT-BR-2), no spacetime/Einstein content (MT-BR-3,
absence carded in header), no β↔t identification (MT-BR-4),
no `c`/`ℏ`/`G` values, σ is production not synonym. -/
def ThermalTemporalBridgeCeiling : Prop := True

end ThetLogos
