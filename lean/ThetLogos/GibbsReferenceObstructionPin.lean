import Mathlib.Tactic
import ThetLogos.GibbsChannelRealizabilityPin
import ThetLogos.PlanckCertificatePin

/-!
# ThetLogos.GibbsReferenceObstructionPin — P-S4-1 uniqueness test

**Ruling of record (Zero, 2026-12-11):** P-S4-1 stays open under
Reading 2 — prove the S4 reference must be the Gibbs state via
uniqueness. Reading 1 PROHIBITED (no pinning by construction,
K-CHOSEN). Reading 3 (general by design) only as post-obstruction
fallback. Scope: `scope-ps41-uniqueness-test-2026-12-11.md`.

**Verdict: Reading 2 OBSTRUCTS.** "Reference must be Gibbs" splits:
(A) fixed seat `v = gibbsProb E β` for named `E, β` — FALSE,
countermodel below; (B) existential seat `∃ E β, v = gibbsProb E β`
— TRUE but trivial, true of every full-support weight with no class
condition and no uniqueness used, `E` reverse-engineered from `v`.
Uniqueness does not weld the reference to Gibbs form: the reset
channel at arbitrary full-support `v` (Field 5 construction) has
unique fixed point `v` and realizes a process at reference `v`.
Reading 3 is therefore the standing state: S4 general by design,
Gibbs seat one proved instance (Field 5, ledger 255).

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0.**

Fences: CIRCULAR (no σ sign assumed or stated); CHOSEN (Reading 1
not used; `E := -log v` carded as representation, not discovery);
DUP (`isChannelRealized_id`, `resetChannel_isStochastic`,
`channelApply_resetChannel` cited, never re-proved); CONTACT (no
second-law/modular content, MT-ACME-1 FRONTIER); OFFICE-NAME (plain
name); tautology fence (no `Tw = w` hypothesis except fixed-point
conclusions).
-/

namespace ThetLogos

/-- **Zero-energy Gibbs weight on Bool is uniform**
(declaration 1): `gibbsProb 0 β b = 1/2` for every `β, b`. -/
theorem gibbsProb_zero_energy_bool (β : ℝ) (b : Bool) :
    ModularVariance.gibbsProb (0 : Bool → ℝ) β b = 1 / 2 := by
  unfold ModularVariance.gibbsProb ModularVariance.partSum
  simp

/-- **Fixed-seat forcing is false** (declaration 2, obstruction):
there is a full-support probability reference `v` on Bool,
`v ≠ gibbsProb 0 β`, realized by the S4 class (identity channel,
trivial process, S4's `isChannelRealized_id` cited). The class
conditions do not force the reference to a named Gibbs seat. -/
theorem reference_not_forced_gibbs (β : ℝ) :
    ∃ v : Bool → ℝ, ∃ hv : IsProbWeight v, (∀ i, 0 < v i) ∧
      v ≠ ModularVariance.gibbsProb (0 : Bool → ℝ) β ∧
      IsChannelRealized (⟨v, v, 0, hv, hv⟩ : GibbsProcess Bool) := by
  have hv : IsProbWeight (fun b : Bool => if b then 2 / 3 else 1 / 3) :=
    ⟨fun b => by cases b <;> norm_num,
     by rw [Fintype.sum_bool]; norm_num⟩
  have hvs : ∀ i, (0 : ℝ) < (fun b : Bool => if b then 2 / 3 else 1 / 3) i :=
    fun b => by cases b <;> norm_num
  refine ⟨_, hv, hvs, ?_, isChannelRealized_id hv hvs⟩
  intro h
  have hfalse := congrFun h false
  rw [gibbsProb_zero_energy_bool] at hfalse
  simp at hfalse

/-- **Uniqueness does not force Gibbs form** (declaration 3,
obstruction): for EVERY full-support probability `v`, the reset
channel at `v` is stochastic with unique fixed point `v` (Field 5
construction, cited), and some process is S4-realized at reference
`v` with that channel as dynamics. Adding Field-5 uniqueness to
the class conditions still admits arbitrary `v`. -/
theorem unique_fixed_reference_arbitrary {ι : Type*} [Fintype ι]
    {v : ι → ℝ} (hv : IsProbWeight v) (hvs : ∀ i, 0 < v i) :
    IsStochasticChannel (resetChannel v) ∧
    (∀ u : ι → ℝ, IsProbWeight u → channelApply (resetChannel v) u = u →
      u = v) ∧
    ∃ P : GibbsProcess ι, ∃ T : ι → ι → ℝ,
      T = resetChannel v ∧ IsStochasticChannel T ∧ IsProbWeight v ∧
      (∀ i, 0 < v i) ∧ channelApply T v = v ∧
      P.final = channelApply T P.initial ∧
      P.entropyFlow = (entropyW P.final - entropyW P.initial)
        - (relEntropyW P.initial v - relEntropyW P.final v) := by
  refine ⟨resetChannel_isStochastic hv, ?_, ?_⟩
  · intro u hu hfix
    rw [channelApply_resetChannel hu] at hfix
    exact hfix.symm
  · refine ⟨⟨v, v,
      (entropyW v - entropyW v)
        - (relEntropyW v v - relEntropyW v v), hv, hv⟩,
      resetChannel v, rfl, resetChannel_isStochastic hv, hv, hvs,
      channelApply_resetChannel hv, (channelApply_resetChannel hv).symm,
      rfl⟩

/-- **Existential-seat reading is trivial** (declaration 4): every
full-support probability `v` equals `gibbsProb (-log v) 1`. No
class condition, no uniqueness — `E` is reverse-engineered from
`v` (CHOSEN ancestry if read as discovery; carded as
representation only). -/
theorem fullSupport_eq_gibbsProb_some {ι : Type*} [Fintype ι]
    {v : ι → ℝ} (hv : IsProbWeight v) (hvs : ∀ i, 0 < v i) :
    v = ModularVariance.gibbsProb (fun i => -Real.log (v i)) 1 := by
  funext i
  unfold ModularVariance.gibbsProb ModularVariance.partSum
  have hexp : ∀ j, Real.exp (-(1 * (-Real.log (v j)))) = v j := by
    intro j
    rw [show -(1 * (-Real.log (v j))) = Real.log (v j) by ring]
    exact Real.exp_log (hvs j)
  rw [hexp i, Finset.sum_congr rfl (fun j _ => hexp j), hv.2, div_one]

/-- **Ceiling card for P-S4-1** (declaration 5, definition, no
theorem): Reading 2 obstructs — fixed-seat Gibbs forcing false
(countermodel), existential-seat true-but-trivial, uniqueness
admits arbitrary reference. Reading 1 prohibited and unused.
Reading 3 stands as authorized fallback: S4 general by design,
Gibbs seat one proved instance via Field 5. No σ, no second-law
content, MT-ACME-1 FRONTIER. NO CLAIM; dials 1/4, move 0. -/
def GibbsReferenceObstructionCeiling : Prop := True

end ThetLogos
