import Mathlib.Tactic
import ThetLogos.ThermalizationBridgePin
import ThetLogos.GibbsChannelDataProcessingPin
import ThetLogos.BoltzmannShannonPin

/-!
# ThetLogos.LandauerBridgePin — BR-L Landauer–Shannon erasure

BR-L erasure bridge, strengthened replacement banked
2026-12-12 after audit against
`scope-bridge-lineup-completeness-2026-12-12.md`: the
ledger-263 version defined `landauerHeat k T = k * T * log 2`
and proved sign/monotonicity of the definition — the
K-LG-LANDAUER shape restated with no erasure channel and no
bath coupling (K-BRL-RENAME). This version builds the
erasure channel on the binary seat, computes the entropy
drop from the cited Boltzmann–Shannon uniform value, and
derives the bath cost as a relative-entropy difference
against the bath Gibbs weight (SL-R2 identity cited):
erasure raises `D(·‖gibbsProb E β)` by
`log 2 + β·(E 0 - ⟨E⟩_uniform)`, exactly `log 2` at the
degenerate seat, and no bath-coupled channel — stochastic
and fixing the bath Gibbs weight, the BR-T detailed-balance
route included — can perform the erasure, by cited data
processing. The heat form `Q ≥ (log 2)/β` at `β > 0` is
the same bound in heat units (`k_B = 1` seat units, no
valued constant).

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4,
move 0.** Governing ruling: no theorem inherits more
certainty than its primitives warrant. `E, β` are bath seat
data (K-BRL-CHOSEN); no demon/Szilard bookkeeping, no
measurement-cost claim, no continuum bath (K-BRL-LIMIT).
-/

namespace ThetLogos

/-- **Erasure channel** (declaration 1, definition): on
the binary seat, every input is reset to state `0`:
`erasureChannel j i = if j = 0 then 1 else 0`. A
definition; decl 2 proves it stochastic and erasing,
decl 9 that it is not bath-coupled. -/
def erasureChannel : Fin 2 → Fin 2 → ℝ :=
  fun j _ => if j = 0 then 1 else 0

/-- **Erasure channel card** (declaration 2): stochastic,
sends the uniform bit `![1/2, 1/2]` to the erased weight
`![1, 0]`, and fixes the erased weight. -/
theorem erasureChannel_card :
    IsStochasticChannel erasureChannel
      ∧ channelApply erasureChannel ![1 / 2, 1 / 2] = ![1, 0]
      ∧ channelApply erasureChannel ![1, 0] = ![1, 0] := by
  refine ⟨⟨fun j i => by
      show 0 ≤ (if j = 0 then (1 : ℝ) else 0)
      split_ifs <;> norm_num,
    fun i => by
      show (∑ j, (if j = 0 then (1 : ℝ) else 0)) = 1
      norm_num [Fin.sum_univ_two]⟩, ?_, ?_⟩ <;>
    · funext j
      fin_cases j <;>
        norm_num [Fin.sum_univ_two, channelApply,
          erasureChannel]

/-- **Entropy drop of erasure** (declaration 3): the
uniform bit carries entropy `log 2` (Boltzmann–Shannon
uniform value cited, `entropyW`/`gibbsEntropy` the same
functional), the erased weight carries `0`; the drop is
exactly `log 2 > 0`, computed, not defined. -/
theorem erasure_entropy_drop :
    entropyW (![1 / 2, 1 / 2] : Fin 2 → ℝ) = Real.log 2
      ∧ entropyW (![1, 0] : Fin 2 → ℝ) = 0
      ∧ 0 < Real.log 2 := by
  refine ⟨?_, ?_, Real.log_pos (by norm_num)⟩
  · have h : entropyW (![1 / 2, 1 / 2] : Fin 2 → ℝ)
        = gibbsEntropy (uniformProb 2) := by
      unfold entropyW gibbsEntropy uniformProb
      norm_num [Fin.sum_univ_two]
      ring
    rw [h, gibbsEntropy_uniform 2 (by norm_num)]
    norm_num
  · unfold entropyW
    norm_num [Fin.sum_univ_two]

/-- **Bath cost of erasure, general levels**
(declaration 4): against the bath Gibbs weight at levels
`E` and inverse temperature `β`, erasure raises relative
entropy by `log 2 + β·(E 0 - ⟨E⟩_uniform)` — SL-R2's
`relEntropyW_gibbsProb` identity cited at both endpoints,
entropy values from decl 3. The level-splitting term is
the part the shape-only version could not see. -/
theorem relEntropy_erasure_cost {E : Fin 2 → ℝ} {β : ℝ} :
    relEntropyW ![1, 0] (ModularVariance.gibbsProb E β)
        - relEntropyW ![1 / 2, 1 / 2]
            (ModularVariance.gibbsProb E β)
      = Real.log 2 + β * (E 0
          - weightMeanEnergy ![1 / 2, 1 / 2] E) := by
  have hu : IsProbWeight (![1 / 2, 1 / 2] : Fin 2 → ℝ) :=
    ⟨fun i => by fin_cases i <;> norm_num,
      by norm_num [Fin.sum_univ_two]⟩
  have he : IsProbWeight (![1, 0] : Fin 2 → ℝ) :=
    ⟨fun i => by fin_cases i <;> norm_num,
      by norm_num [Fin.sum_univ_two]⟩
  rw [relEntropyW_gibbsProb he, relEntropyW_gibbsProb hu,
    erasure_entropy_drop.1, erasure_entropy_drop.2.1]
  have hmean : weightMeanEnergy (![1, 0] : Fin 2 → ℝ) E
      = E 0 := by
    unfold weightMeanEnergy
    norm_num [Fin.sum_univ_two]
  rw [hmean]
  ring

/-- **Degenerate-seat cost** (declaration 5): at constant
levels `E ≡ c` the bath cost of erasing one bit is exactly
`log 2` in entropy units, at every `β` — the Landauer
bound as a computed relative-entropy difference, with the
reversible value attained as an identity, not a limit. -/
theorem relEntropy_erasure_cost_degenerate
    {c β : ℝ} :
    relEntropyW ![1, 0]
          (ModularVariance.gibbsProb (fun _ => c) β)
        - relEntropyW ![1 / 2, 1 / 2]
            (ModularVariance.gibbsProb (fun _ => c) β)
      = Real.log 2 := by
  rw [relEntropy_erasure_cost]
  have hmean : weightMeanEnergy (![1 / 2, 1 / 2] : Fin 2 → ℝ)
        (fun _ => c) = c := by
    unfold weightMeanEnergy
    norm_num [Fin.sum_univ_two]
    ring
  rw [hmean]
  simp

/-- **No bath-coupled erasure** (declaration 6): a
stochastic channel fixing the bath Gibbs weight at the
degenerate seat — in particular any BR-T detailed-balanced
bath channel, invariance earned by `detailedBalance_fixes`
cited — cannot send the uniform bit to the erased weight.
Route: cited data processing bounds
`D(T·uniform ‖ w*) ≤ D(uniform ‖ w*)`, while decl 5 puts
`D(erased ‖ w*)` exactly `log 2 > 0` above it. Erasure
therefore needs driving beyond bath coupling; the dumped
entropy is at least the decl-5 cost. -/
theorem bathChannel_cannot_erase
    {c β : ℝ} {T : Fin 2 → Fin 2 → ℝ}
    (hT : IsStochasticChannel T)
    (hfix : channelApply T
        (ModularVariance.gibbsProb (fun _ : Fin 2 => c) β)
      = ModularVariance.gibbsProb (fun _ : Fin 2 => c) β) :
    channelApply T ![1 / 2, 1 / 2] ≠ ![1, 0] := by
  intro herase
  have hu : IsProbWeight (![1 / 2, 1 / 2] : Fin 2 → ℝ) :=
    ⟨fun i => by fin_cases i <;> norm_num,
      by norm_num [Fin.sum_univ_two]⟩
  have hw : IsProbWeight
      (ModularVariance.gibbsProb (fun _ : Fin 2 => c) β) :=
    ⟨fun i => le_of_lt
        (ModularVariance.gibbsProb_pos (fun _ : Fin 2 => c) β i),
      ModularVariance.sum_gibbsProb (fun _ : Fin 2 => c) β⟩
  have hdpi := relEntropyW_channelApply_le hT hu hw
    (fun i => ModularVariance.gibbsProb_pos (fun _ : Fin 2 => c) β i)
  rw [hfix, herase] at hdpi
  have hcost := relEntropy_erasure_cost_degenerate
    (c := c) (β := β)
  have hlog : 0 < Real.log 2 := erasure_entropy_drop.2.2
  linarith

/-- **Heat form of the bound** (declaration 7): at
`β > 0`, any heat dump `Q` whose bath entropy gain `β·Q`
covers the degenerate-seat cost satisfies
`(log 2)/β ≤ Q`, and `Q = (log 2)/β` attains it exactly
— the reversible limit as an equality case in heat units
(`k_B = 1`, `β⁻¹` read as temperature definitionally). -/
theorem landauer_heat_bound {β Q : ℝ} (hβ : 0 < β)
    (hQ : Real.log 2 ≤ β * Q) :
    Real.log 2 / β ≤ Q
      ∧ β * (Real.log 2 / β) = Real.log 2 := by
  constructor
  · rw [div_le_iff₀ hβ]
    linarith [hQ]
  · rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hβ)]

/-- **Heat-bath channel does not erase** (declaration 8):
the BR-T resampling channel at the uniform bath weight
fixes the uniform bit (card cited), so its output entropy
stays `log 2` — thermalization and erasure are opposite
directions at this seat, proved, not asserted. -/
theorem heatBath_no_erasure {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    channelApply (heatBathChannel α ![1 / 2, 1 / 2])
        ![1 / 2, 1 / 2] = ![1 / 2, 1 / 2]
      ∧ entropyW (channelApply
          (heatBathChannel α ![1 / 2, 1 / 2])
          ![1 / 2, 1 / 2]) = Real.log 2 := by
  have hu : IsProbWeight (![1 / 2, 1 / 2] : Fin 2 → ℝ) :=
    ⟨fun i => by fin_cases i <;> norm_num,
      by norm_num [Fin.sum_univ_two]⟩
  have hfix := (heatBathChannel_card hα0 hα1 hu).2.2.1
  exact ⟨hfix, by rw [hfix]; exact erasure_entropy_drop.1⟩

/-- **Failed closure: erasure alone is not bath-coupled**
(declaration 9): the erasure channel does not fix the
uniform bath weight and its isolated entropy change is
`-log 2 < 0` — without the bath accounting of decls 4–7
there is no Landauer cost in the channel itself; the cost
lives in the coupling. This is the clause the shape-only
version lacked. -/
theorem erasure_no_bath_failed_closure :
    channelApply erasureChannel ![1 / 2, 1 / 2]
        ≠ ![1 / 2, 1 / 2]
      ∧ entropyW (![1, 0] : Fin 2 → ℝ)
          - entropyW (![1 / 2, 1 / 2] : Fin 2 → ℝ)
        = -Real.log 2 := by
  constructor
  · rw [erasureChannel_card.2.1]
    intro h
    have := congrFun h 0
    norm_num at this
  · rw [erasure_entropy_drop.1, erasure_entropy_drop.2.1]
    ring

/-- **Ceiling card for BR-L** (declaration 10, definition,
no theorem): T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4,
move 0. Erasure channel constructed, entropy drop computed
from Boltzmann–Shannon cited, bath cost derived as
relative-entropy difference via SL-R2 cited, bath-coupled
erasure obstructed via DPI cited, heat form with equality
case. Kills: K-BRL-RENAME / K-LG-LANDAUER (channel + bath
coupling present, decls 2/4/6), K-BRL-CHOSEN (`E, β` seat
data), K-BRL-VALUE/LIMIT (no `k_B` value, finite binary
seat, no demon bookkeeping). -/
def LandauerBridgeCeiling : Prop := True

end ThetLogos
