import Mathlib.Tactic
import ThetLogos.ThermalTemporalBridgePin

/-!
# ThetLogos.ThermalizationBridgePin — BR-T thermalization

BR-T detailed-balance / primitivity brick, banked lane-grade
2026-12-12. Scope: `scope-bridge-lineup-completeness-2026-12-12.md`
(BR-T), `thermal-bridges-program-2026-12-12.md`.
**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0.
Census unmoved at bank (16,989/871, ledger 262).**

Governing ruling: **no theorem inherits more certainty than its
primitives warrant.** Conditions are retained on the face; the
failed closure BR-0 recorded (identity channel: every template
hypothesis, no convergence) is closed here only by naming the
extra datum it lacked — minorization — and proving the identity
channel does not have it (decl 9). No circularity: contraction
is proved from the minorization inequality, never assumed.

## Duplicate check (firsthand, tree grep 2026-12-12)

`detailedBalance`, `heatBath`, `metropolis`, `resampling`, and
channel-primitivity names have zero content hits in-tree (the
lineup audit's absent list). Standing piers cited, never
re-proved:

- BR-0 `ThermalTemporalBridgePin` (commit `fcd531f6e`) — template
  card, residual antitone / per-step `σ ≥ 0` from cited DPI,
  identity countermodel proving MT-BR-1 necessity. Decl 8
  instantiates its residual/layer clauses; decl 9 supplies the
  distinction its countermodel pointed at.
- DPI / sigma sign (`GibbsChannelSignPin`, ledger-262
  `infoLayer_nonneg`) — cited through BR-0, never restated.
- `channelId`, `channelApply_id`, `channelApply_isProbWeight`
  (`GibbsChannelPin`), reset channel (`PlanckCertificatePin`) —
  cited; the instance here is neither identity nor reset
  (decl 8 proves both distinctions at a concrete seat).
- Gibbs weight facts (`ModularVariance.gibbsProb_pos`,
  `sum_gibbsProb`) — cited.

## What is proved (finite seat)

Seat: finite `ι`, stochastic channel `T : ι → ι → ℝ`
(`T j i` = weight of `i → j`, BR-0 convention), reference
probability weight `v` (instantiated at `w* = gibbsProb E β`
in decl 8).

1. **Detailed balance fixes the reference** (decls 1–2):
   `v i · T j i = v j · T i j` for all `i j`, plus stochasticity,
   implies `channelApply T v = v`. This is the earned route to
   BR-0's retained invariance hypothesis — for channels that
   satisfy detailed balance, which is itself retained data.
2. **One-step Doeblin primitivity contracts** (decls 3–5):
   if `ε · v j ≤ T j i` for all `i j` with `0 < ε ≤ 1`
   (**explicit hypothesis retained**, decl 3) and `T` fixes
   `v`, then one step contracts the `L¹` distance to `v` by
   the explicit finite factor `1 − ε` (decl 4), iterates obey
   `‖Tⁿw − v‖₁ ≤ (1 − ε)ⁿ ‖w − v‖₁` and hence
   `‖Tⁿw − v‖₁ → 0` (decl 5), and the fixed probability
   weight is unique (decl 5). This is the convergence
   MT-BR-1 lacked — earned only under minorization.
3. **Concrete nontrivial instance** (decls 6–8): the
   heat-bath / resampling mixture
   `T j i = (1 − α)·δ j i + α · v j`, `0 < α < 1`, is
   stochastic, satisfies detailed balance w.r.t. `v`, fixes
   `v`, is primitive with `ε = α`, and contracts by `1 − α`
   (decl 7). At the concrete seat `lam = ![1, 2]`, `β = 1`,
   `α = 1/2`, `w = ![1, 0]`, it is neither identity nor reset
   (`T w ≠ w`, `T w ≠ w*`), closing MT-BR-2's "trivial only"
   gap at this seat, and BR-0's residual-antitone / `σ ≥ 0`
   clauses hold along its iterates (decl 8, cited).
4. **Identity distinction** (decl 9): the identity channel
   satisfies detailed balance w.r.t. every full-support `v`
   yet is NOT primitive in the decl-3 sense whenever two
   distinct states exist. Detailed balance alone therefore
   does not thermalize — exactly BR-0's failed closure,
   now with the missing datum named and separated.

## Kills / fences, on the face

- **K-BRT-RENAME**: detailed balance alone is not content
  (decl 9: identity has it); the claimed joint is decls
  2 + 4 + 5 (fixing, explicit contraction, convergence +
  uniqueness) with decls 8–9 separating instance from
  countermodel. Where Gibbs-invariance already suffices
  (BR-0 clauses), detailed balance is not re-sold as progress.
- **K-BRT-CHOSEN**: `α`, `ε`, `v`, `lam`, `β`, `w` are seat
  data. The heat-bath rates are *constructed from* `v` and a
  chosen mixing weight `α`; neither `α` nor the rates are
  derived from the primitives, and no physical transition
  rate, temperature, or timescale is claimed. Metropolis
  acceptance ratios are not constructed here.
- **K-BRT-PRIMITIVE-SCOPE**: decl 3 is one-step Doeblin
  minorization, strictly stronger than power-primitivity
  (some iterate strictly positive). Equivalence is not
  claimed; that a general primitive channel contracts is
  NOT proved here and remains open data, not a formality.
- **K-BRT-LIMIT**: convergence proved is `L¹` convergence
  under minorization only. `D(w_n ‖ w*) → 0` is not
  separately claimed (residual monotonicity is BR-0's,
  cited); no continuum, spectral-gap, or mixing-time claim.
- MT-BR-3 (spacetime), MT-BR-4 (β↔t dictionary) untouched;
  σ is entropy *production* (Second-Law Layer Ruling),
  never a synonym; no `c`/`ℏ`/`G` values anywhere.
-/

namespace ThetLogos

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- **Detailed balance** (declaration 1, definition): `T`
satisfies detailed balance w.r.t. reference weight `v` when
every pairwise flux balances, `v i · T j i = v j · T i j`
for all `i j`. A definition; it asserts nothing, and decl 9
shows the identity channel satisfies it — content comes
only in the joint with primitivity (K-BRT-RENAME). -/
def DetailedBalance (T : ι → ι → ℝ) (v : ι → ℝ) : Prop :=
  ∀ i j, v i * T j i = v j * T i j

/-- **Detailed balance fixes the reference** (declaration 2):
a stochastic channel satisfying detailed balance w.r.t. `v`
fixes `v`. Route: each output entry
`∑ i, T j i · v i = ∑ i, v j · T i j = v j · ∑ i, T i j = v j`
by detailed balance termwise and the column-sum clause.
This earns BR-0's retained invariance hypothesis for such
channels; detailed balance itself remains retained data. -/
theorem detailedBalance_fixes {T : ι → ι → ℝ} {v : ι → ℝ}
    (hT : IsStochasticChannel T) (hDB : DetailedBalance T v) :
    channelApply T v = v := by
  funext j
  show (∑ i, T j i * v i) = v j
  calc (∑ i, T j i * v i)
      = ∑ i, v j * T i j := by
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_comm (T j i) (v i)]
        exact hDB i j
    _ = v j * ∑ i, T i j := by rw [Finset.mul_sum]
    _ = v j := by rw [hT.2 j, mul_one]

/-- **One-step Doeblin primitivity** (declaration 3,
definition): `T` is primitive w.r.t. `v` when some explicit
`ε` with `0 < ε ≤ 1` minorises every transition,
`ε · v j ≤ T j i` for all `i j` — every step resamples at
least an `ε`-share of `v`, from every input. **Hypothesis
retained wherever used**; strictly stronger than
power-primitivity, equivalence not claimed
(K-BRT-PRIMITIVE-SCOPE). -/
def IsPrimitiveChannel (T : ι → ι → ℝ) (v : ι → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ j i, ε * v j ≤ T j i

/-- **Minorization contracts `L¹` distance by `1 − ε`**
(declaration 4): if stochastic `T` fixes probability weight
`v` and the explicit minorization `ε · v j ≤ T j i` holds
(hypothesis retained, not smuggled), then for every
probability weight `w`,
`∑ j, |T w j − v j| ≤ (1 − ε) · ∑ i, |w i − v i|`.
Route: `T w j − v j = ∑ i, (T j i − ε · v j)(w i − v i)`
(fixing + equal total mass), triangle inequality, then the
residual kernel `T j i − ε · v j ≥ 0` has column sums
exactly `1 − ε`. Finite contraction factor, proved. -/
theorem minorized_L1_contraction {T : ι → ι → ℝ}
    {v w : ι → ℝ} {ε : ℝ}
    (hT : IsStochasticChannel T) (hv : IsProbWeight v)
    (hw : IsProbWeight w)
    (hfix : channelApply T v = v)
    (hmin : ∀ j i, ε * v j ≤ T j i) :
    (∑ j, |channelApply T w j - v j|)
      ≤ (1 - ε) * ∑ i, |w i - v i| := by
  have hfixj : ∀ j, (∑ i, T j i * v i) = v j :=
    fun j => congrFun hfix j
  have hsumd : (∑ i, (w i - v i)) = 0 := by
    rw [Finset.sum_sub_distrib, hw.2, hv.2, sub_self]
  have hrepr : ∀ j, channelApply T w j - v j
      = ∑ i, (T j i - ε * v j) * (w i - v i) := by
    intro j
    show (∑ i, T j i * w i) - v j
      = ∑ i, (T j i - ε * v j) * (w i - v i)
    have hexp : ∀ i : ι, (T j i - ε * v j) * (w i - v i)
        = T j i * w i - T j i * v i - ε * v j * (w i - v i) :=
      fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => hexp i),
      Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsumd, mul_zero, sub_zero, hfixj j]
  calc (∑ j, |channelApply T w j - v j|)
      = ∑ j, |∑ i, (T j i - ε * v j) * (w i - v i)| := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hrepr j]
    _ ≤ ∑ j, ∑ i, |(T j i - ε * v j) * (w i - v i)| :=
        Finset.sum_le_sum fun j _ =>
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, ∑ j, (T j i - ε * v j) * |w i - v i| := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hmin j i))]
    _ = ∑ i, (1 - ε) * |w i - v i| := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_mul]
        have hcol : (∑ j, (T j i - ε * v j)) = 1 - ε := by
          rw [Finset.sum_sub_distrib, hT.2 i, ← Finset.mul_sum,
            hv.2, mul_one]
        rw [hcol]
    _ = (1 - ε) * ∑ i, |w i - v i| := by
        rw [Finset.mul_sum]

/-- **Primitive iterates converge in `L¹`, fixed point
unique** (declaration 5): under stochasticity, detailed
balance w.r.t. probability weight `v` (so `T` fixes `v`,
decl 2), and primitivity (decl 3, retained), there is an
explicit `ε ∈ (0, 1]` with
`‖Tⁿw − v‖₁ ≤ (1 − ε)ⁿ ‖w − v‖₁` for all `n`, hence
`‖Tⁿw − v‖₁ → 0`, and every fixed probability weight
equals `v`. This is MT-BR-1's convergence, earned only
under minorization; `D(w_n ‖ v) → 0` is not separately
claimed (K-BRT-LIMIT). -/
theorem primitive_iterates_converge {T : ι → ι → ℝ}
    {v w : ι → ℝ}
    (hT : IsStochasticChannel T) (hv : IsProbWeight v)
    (hw : IsProbWeight w) (hDB : DetailedBalance T v)
    (hprim : IsPrimitiveChannel T v) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      (∀ n : ℕ, (∑ j, |((channelApply T)^[n] w) j - v j|)
        ≤ (1 - ε) ^ n * ∑ i, |w i - v i|) ∧
      Filter.Tendsto
        (fun n : ℕ => ∑ j, |((channelApply T)^[n] w) j - v j|)
        Filter.atTop (nhds 0) ∧
      (∀ u : ι → ℝ, IsProbWeight u →
        channelApply T u = u → u = v) := by
  obtain ⟨ε, hε, hε1, hmin⟩ := hprim
  have hfix : channelApply T v = v := detailedBalance_fixes hT hDB
  have hprob : ∀ n : ℕ, IsProbWeight ((channelApply T)^[n] w) := by
    intro n
    induction n with
    | zero => exact hw
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact channelApply_isProbWeight hT ih
  have hbound : ∀ n : ℕ,
      (∑ j, |((channelApply T)^[n] w) j - v j|)
        ≤ (1 - ε) ^ n * ∑ i, |w i - v i| := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      calc (∑ j, |channelApply T ((channelApply T)^[k] w) j - v j|)
          ≤ (1 - ε)
              * ∑ i, |((channelApply T)^[k] w) i - v i| :=
            minorized_L1_contraction hT hv (hprob k) hfix hmin
        _ ≤ (1 - ε) * ((1 - ε) ^ k * ∑ i, |w i - v i|) :=
            mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hε1)
        _ = (1 - ε) ^ (k + 1) * ∑ i, |w i - v i| := by
            rw [pow_succ']; ring
  refine ⟨ε, hε, hε1, hbound, ?_, ?_⟩
  · apply squeeze_zero
      (fun n => Finset.sum_nonneg fun j _ => abs_nonneg _) hbound
    have hgeo : Filter.Tendsto (fun n : ℕ => (1 - ε) ^ n)
        Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one
        (sub_nonneg.mpr hε1) (by linarith)
    simpa using hgeo.mul_const (∑ i, |w i - v i|)
  · intro u hu hfu
    have hstep := minorized_L1_contraction hT hv hu hfix hmin
    rw [hfu] at hstep
    have hL1nn : 0 ≤ ∑ i, |u i - v i| :=
      Finset.sum_nonneg fun i _ => abs_nonneg _
    have hL1 : (∑ i, |u i - v i|) = 0 := by
      by_contra hne
      have hpos : 0 < ∑ i, |u i - v i| := lt_of_le_of_ne hL1nn
        (Ne.symm hne)
      nlinarith [mul_pos hε hpos]
    funext j
    have hj : |u j - v j| = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => abs_nonneg (u i - v i))).mp hL1 j
        (Finset.mem_univ j)
      exact h
    have : u j - v j = 0 := abs_eq_zero.mp hj
    linarith

/-- **Heat-bath / resampling mixture channel** (declaration
6, definition): `heatBathChannel α v j i =
(1 − α)·δ j i + α · v j` — with weight `1 − α` stay, with
weight `α` resample from the reference `v`. `α` is chosen
seat data, not derived (K-BRT-CHOSEN); rates are constructed
from `v`, never presented as physical transition rates. -/
def heatBathChannel (α : ℝ) (v : ι → ℝ) : ι → ι → ℝ :=
  fun j i => (1 - α) * (if j = i then (1 : ℝ) else 0) + α * v j

/-- **Heat-bath card** (declaration 7): for `0 < α < 1` and
probability weight `v`, the resampling mixture is stochastic,
satisfies detailed balance w.r.t. `v`, fixes `v` (decl 2),
is primitive with explicit `ε = α` (decl 3), and contracts
every probability weight's `L¹` distance to `v` by the
explicit factor `1 − α` (decl 4). All conditions retained;
`α` chosen, not derived (K-BRT-CHOSEN). -/
theorem heatBathChannel_card {α : ℝ} {v : ι → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hv : IsProbWeight v) :
    IsStochasticChannel (heatBathChannel α v) ∧
    DetailedBalance (heatBathChannel α v) v ∧
    channelApply (heatBathChannel α v) v = v ∧
    IsPrimitiveChannel (heatBathChannel α v) v ∧
    ∀ w : ι → ℝ, IsProbWeight w →
      (∑ j, |channelApply (heatBathChannel α v) w j - v j|)
        ≤ (1 - α) * ∑ i, |w i - v i| := by
  have hstoch : IsStochasticChannel (heatBathChannel α v) := by
    constructor
    · intro j i
      show 0 ≤ (1 - α) * (if j = i then (1 : ℝ) else 0) + α * v j
      apply add_nonneg
      · apply mul_nonneg (by linarith)
        split_ifs <;> norm_num
      · exact mul_nonneg hα0.le (hv.1 j)
    · intro i
      show ((∑ j, ((1 - α) * (if j = i then (1 : ℝ) else 0)
        + α * v j)) = 1)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hv.2, mul_one]
      have hdelta : (∑ j, (if j = i then (1 : ℝ) else 0)) = 1 := by
        rw [Finset.sum_eq_single i]
        · rw [if_pos rfl]
        · intro j _ hji
          rw [if_neg hji]
        · intro h
          exact absurd (Finset.mem_univ i) h
      rw [hdelta, mul_one]
      ring
  have hDB : DetailedBalance (heatBathChannel α v) v := by
    intro i j
    show v i * ((1 - α) * (if j = i then (1 : ℝ) else 0) + α * v j)
      = v j * ((1 - α) * (if i = j then (1 : ℝ) else 0) + α * v i)
    by_cases h : j = i
    · subst h
      simp
    · rw [if_neg h, if_neg (fun hh : i = j => h hh.symm)]
      ring
  have hfix : channelApply (heatBathChannel α v) v = v :=
    detailedBalance_fixes hstoch hDB
  have hmin : ∀ j i, α * v j ≤ heatBathChannel α v j i := by
    intro j i
    show α * v j
      ≤ (1 - α) * (if j = i then (1 : ℝ) else 0) + α * v j
    apply le_add_of_nonneg_left
    apply mul_nonneg (by linarith)
    split_ifs <;> norm_num
  exact ⟨hstoch, hDB, hfix,
    ⟨α, hα0, hα1.le, hmin⟩,
    fun w hw => minorized_L1_contraction hstoch hv hw hfix hmin⟩

/-- **Concrete nontrivial instance at the Gibbs seat**
(declaration 8): at `lam = ![1, 2]`, `β = 1`, `α = 1/2`,
the heat-bath channel w.r.t. `w* = gibbsProb ![1, 2] 1`
is stochastic, detailed-balanced, primitive, and from
`w = ![1, 0]` satisfies `T w ≠ w` (not identity) and
`T w ≠ w*` (not reset) — MT-BR-2's trivial-only gap closed
at this seat — while BR-0's residual is antitone and
per-step production `σ n ≥ 0` along its iterates (cited
through BR-0 / ledger-262 DPI, never re-proved). Rates are
constructed from `w*` and chosen `α = 1/2`
(K-BRT-CHOSEN), not derived. -/
theorem heatBath_gibbs_concrete_nontrivial :
    IsStochasticChannel
        (heatBathChannel (1 / 2)
          (ModularVariance.gibbsProb ![1, 2] 1)) ∧
    DetailedBalance
        (heatBathChannel (1 / 2)
          (ModularVariance.gibbsProb ![1, 2] 1))
        (ModularVariance.gibbsProb ![1, 2] 1) ∧
    IsPrimitiveChannel
        (heatBathChannel (1 / 2)
          (ModularVariance.gibbsProb ![1, 2] 1))
        (ModularVariance.gibbsProb ![1, 2] 1) ∧
    channelApply
        (heatBathChannel (1 / 2)
          (ModularVariance.gibbsProb ![1, 2] 1)) ![1, 0]
      ≠ ![1, 0] ∧
    channelApply
        (heatBathChannel (1 / 2)
          (ModularVariance.gibbsProb ![1, 2] 1)) ![1, 0]
      ≠ ModularVariance.gibbsProb ![1, 2] 1 ∧
    Antitone (residualInfo
      (heatBathChannel (1 / 2)
        (ModularVariance.gibbsProb ![1, 2] 1)) ![1, 2] 1 ![1, 0]) ∧
    ∀ n : ℕ, 0 ≤ infoLayer
      (heatBathChannel (1 / 2)
        (ModularVariance.gibbsProb ![1, 2] 1)) ![1, 2] 1 ![1, 0] n := by
  have hv : IsProbWeight
      (ModularVariance.gibbsProb ![1, 2] (1 : ℝ)) :=
    ⟨fun i => (ModularVariance.gibbsProb_pos _ _ i).le,
      ModularVariance.sum_gibbsProb _ _⟩
  have hw : IsProbWeight (![1, 0] : Fin 2 → ℝ) := by
    constructor
    · intro i
      fin_cases i <;> simp
    · simp [Fin.sum_univ_two]
  obtain ⟨hstoch, hDB, hfix, hprim, -⟩ :=
    heatBathChannel_card (α := 1 / 2) (by norm_num) (by norm_num) hv
  have hact : channelApply
        (heatBathChannel (1 / 2)
          (ModularVariance.gibbsProb ![1, 2] 1)) ![1, 0] 1
      = (1 / 2) * ModularVariance.gibbsProb ![1, 2] 1 1 := by
    show (∑ i, heatBathChannel (1 / 2)
        (ModularVariance.gibbsProb ![1, 2] 1) 1 i * ![1, 0] i)
      = (1 / 2) * ModularVariance.gibbsProb ![1, 2] 1 1
    rw [Fin.sum_univ_two]
    simp [heatBathChannel]
  have hv1 : 0 < ModularVariance.gibbsProb ![1, 2] (1 : ℝ) 1 :=
    ModularVariance.gibbsProb_pos _ _ _
  refine ⟨hstoch, hDB, hprim, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrFun h 1
    rw [hact] at h1
    change (1 / 2) * ModularVariance.gibbsProb ![1, 2] 1 1 = 0 at h1
    linarith
  · intro h
    have h1 := congrFun h 1
    rw [hact] at h1
    linarith
  · exact thermalTemporal_residual_antitone hstoch hw hfix
  · intro n
    exact infoLayer_nonneg hstoch hw hfix n

/-- **Identity: detailed balance without primitivity**
(declaration 9, the BR-0 distinction): for every
full-support reference `v`, the identity channel satisfies
detailed balance w.r.t. `v`, yet — whenever two distinct
states exist — it is NOT primitive in the decl-3 sense.
Detailed balance alone does not thermalize; BR-0's identity
countermodel (residual frozen positive, `σ = 0`) is
separated from decl 8's instance exactly by the
minorization datum. No convergence is claimed from
detailed balance alone, ever (K-BRT-RENAME). -/
theorem identity_detailedBalance_not_primitive {v : ι → ℝ}
    (hvs : ∀ i, 0 < v i) (hcard : ∃ a b : ι, a ≠ b) :
    DetailedBalance (channelId : ι → ι → ℝ) v ∧
    ¬ IsPrimitiveChannel (channelId : ι → ι → ℝ) v := by
  obtain ⟨a, b, hab⟩ := hcard
  constructor
  · intro i j
    show v i * (if j = i then (1 : ℝ) else 0)
      = v j * (if i = j then (1 : ℝ) else 0)
    by_cases h : j = i
    · subst h
      simp
    · rw [if_neg h, if_neg (fun hh : i = j => h hh.symm)]
      simp
  · rintro ⟨ε, hε, -, hmin⟩
    have hle := hmin a b
    have hid : (channelId : ι → ι → ℝ) a b = 0 := by
      show (if a = b then (1 : ℝ) else 0) = 0
      rw [if_neg hab]
    rw [hid] at hle
    have hpos : 0 < ε * v a := mul_pos hε (hvs a)
    linarith

/-- **Ceiling card** (declaration 10, definition): T5 ·
NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0. Finite
detailed balance + one-step Doeblin minorization +
explicit `L¹` contraction/convergence/uniqueness + one
constructed nontrivial instance + identity distinction
only; power-primitivity equivalence, `D → 0`, Metropolis
rates, spectral gap, continuum, spacetime (MT-BR-3), and
β↔t identification (MT-BR-4) all fenced, none claimed. -/
def ThermalizationBridgeCeiling : Prop := True

end ThetLogos
