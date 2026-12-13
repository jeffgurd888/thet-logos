import Mathlib.Tactic
import ThetLogos.ThermalizationBridgePin

/-!
# ThetLogos.JarzynskiCrooksBridgePin — BR-J Jarzynski–Crooks

BR-J fluctuation bridge, strengthened replacement banked
2026-12-12 after audit against
`scope-bridge-lineup-completeness-2026-12-12.md`: the
ledger-263 version retained the Crooks ratio as a hypothesis
`p i = q i * exp (β * (W i - ΔF))` over bare weights — the
path measure and `ΔF` were chosen to force the identity
(K-BRJ-RENAME/CHOSEN), with no bath or channel coupling.
This version derives both Crooks and Jarzynski from seat
data only: initial Gibbs weight at energies `E`, protocol
switch `E → E'` with work `W i = E' i - E i` read at the
pre-switch state (BR-C work bookkeeping: energy change at
fixed state, heat only in the channel step after), then one
bath channel step `T` satisfying BR-T detailed balance
w.r.t. the final Gibbs weight. `ΔF` is the difference of
free energies `F = -β⁻¹ log Z` built from the cited
`partSum`, never defined from the work average.

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4,
move 0.** Governing ruling: no theorem inherits more
certainty than its primitives warrant. `E, E', β, T` are
seat data (K-BRJ-CHOSEN); no continuum protocol, no valued
constants (K-BRJ-VALUE/LIMIT). Reverse channel is the same
`T` read backwards under detailed balance — no separate
reverse dynamics is constructed, and multi-step protocols
remain open.
-/

namespace ThetLogos

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- **Protocol free energy** (declaration 1, definition):
`F(E, β) = -β⁻¹ · log Z(E, β)` from the cited partition
sum. A definition; decl 6 shows a constant energy shift
moves it by exactly the shift, so it is not fitted to the
work average. -/
noncomputable def protocolFreeEnergy (E : ι → ℝ) (β : ℝ) : ℝ :=
  -β⁻¹ * Real.log (ModularVariance.partSum E β)

/-- **Switch work** (declaration 2, definition): work of
the sudden protocol switch `E → E'` performed at state
`i`, `W i = E' i - E i`. Heat is not in this term; it
belongs to the channel step that follows (BR-C
bookkeeping). -/
def switchWork (E E' : ι → ℝ) (i : ι) : ℝ := E' i - E i

/-- **Crooks ratio derived from detailed balance**
(declaration 3): forward path weight
`gibbsProb E β i · T j i` (Gibbs start, switch, bath step)
equals reverse path weight `gibbsProb E' β j · T i j`
times `exp (β · (W i - ΔF))`, where
`ΔF = F(E', β) - F(E, β)`. The ratio is not retained: it
is spent from BR-T detailed balance w.r.t. the final Gibbs
weight plus the Gibbs weight formulas, termwise. -/
theorem crooks_ratio_of_detailedBalance
    {E E' : ι → ℝ} {β : ℝ} {T : ι → ι → ℝ}
    (hβ : β ≠ 0)
    (hDB : DetailedBalance T (ModularVariance.gibbsProb E' β))
    (i j : ι) :
    ModularVariance.gibbsProb E β i * T j i
      = (ModularVariance.gibbsProb E' β j * T i j)
        * Real.exp (β * (switchWork E E' i
            - (protocolFreeEnergy E' β
              - protocolFreeEnergy E β))) := by
  have hZ : ModularVariance.partSum E β ≠ 0 :=
    ModularVariance.partSum_ne_zero E β
  have hZ' : ModularVariance.partSum E' β ≠ 0 :=
    ModularVariance.partSum_ne_zero E' β
  have hexpΔF : Real.exp (-(β * (protocolFreeEnergy E' β
        - protocolFreeEnergy E β)))
      = ModularVariance.partSum E' β
        / ModularVariance.partSum E β := by
    unfold protocolFreeEnergy
    have h1 : -(β * (-β⁻¹
          * Real.log (ModularVariance.partSum E' β)
          - -β⁻¹ * Real.log (ModularVariance.partSum E β)))
        = Real.log (ModularVariance.partSum E' β)
          - Real.log (ModularVariance.partSum E β) := by
      have hββ : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ
      linear_combination
        (Real.log (ModularVariance.partSum E' β)
          - Real.log (ModularVariance.partSum E β)) * hββ
    rw [h1, ← Real.log_div hZ' hZ,
      Real.exp_log (div_pos
        (ModularVariance.partSum_pos E' β)
        (ModularVariance.partSum_pos E β))]
  have hsplit : Real.exp (β * (switchWork E E' i
        - (protocolFreeEnergy E' β - protocolFreeEnergy E β)))
      = Real.exp (β * switchWork E E' i)
        * Real.exp (-(β * (protocolFreeEnergy E' β
            - protocolFreeEnergy E β))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit, hexpΔF]
  have hdb := hDB i j
  -- hdb : gibbsProb E' β i * T j i = gibbsProb E' β j * T i j
  rw [← hdb]
  have hgibbs : ModularVariance.gibbsProb E β i
      = ModularVariance.gibbsProb E' β i
        * (Real.exp (β * switchWork E E' i)
          * (ModularVariance.partSum E' β
            / ModularVariance.partSum E β)) := by
    have hexp : Real.exp (-(β * E i))
        = Real.exp (-(β * E' i))
          * Real.exp (β * (E' i - E i)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    unfold ModularVariance.gibbsProb switchWork
    rw [hexp]
    field_simp
  rw [hgibbs]
  ring

/-- **Jarzynski equality over channel paths**
(declaration 4): the forward path average of
`exp (-β · W i)` — Gibbs start, switch work, one stochastic
bath step — equals `exp (-β · ΔF)`. The channel drops out
only through its column sums (spent, not assumed away);
the Gibbs start is load-bearing (decl 8). -/
theorem jarzynski_of_gibbs_channel
    {E E' : ι → ℝ} {β : ℝ} {T : ι → ι → ℝ}
    (hβ : β ≠ 0) (hT : IsStochasticChannel T) :
    (∑ i, ∑ j, ModularVariance.gibbsProb E β i * T j i
        * Real.exp (-β * switchWork E E' i))
      = Real.exp (-β * (protocolFreeEnergy E' β
          - protocolFreeEnergy E β)) := by
  have hZ : ModularVariance.partSum E β ≠ 0 :=
    ModularVariance.partSum_ne_zero E β
  have hZ' : ModularVariance.partSum E' β ≠ 0 :=
    ModularVariance.partSum_ne_zero E' β
  have hcollapse : ∀ i : ι,
      (∑ j, ModularVariance.gibbsProb E β i * T j i
          * Real.exp (-β * switchWork E E' i))
        = ModularVariance.gibbsProb E β i
          * Real.exp (-β * switchWork E E' i) := by
    intro i
    rw [← Finset.sum_mul]
    have : (∑ j, ModularVariance.gibbsProb E β i * T j i)
        = ModularVariance.gibbsProb E β i := by
      rw [← Finset.mul_sum, hT.2 i, mul_one]
    rw [this]
  rw [Finset.sum_congr rfl (fun i _ => hcollapse i)]
  have hterm : ∀ i : ι,
      ModularVariance.gibbsProb E β i
          * Real.exp (-β * switchWork E E' i)
        = Real.exp (-(β * E' i))
          / ModularVariance.partSum E β := by
    intro i
    unfold ModularVariance.gibbsProb switchWork
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i),
    ← Finset.sum_div]
  have hsum : (∑ i, Real.exp (-(β * E' i)))
      = ModularVariance.partSum E' β := rfl
  rw [hsum]
  unfold protocolFreeEnergy
  have h1 : -β * (-β⁻¹
        * Real.log (ModularVariance.partSum E' β)
        - -β⁻¹ * Real.log (ModularVariance.partSum E β))
      = Real.log (ModularVariance.partSum E' β)
        - Real.log (ModularVariance.partSum E β) := by
    have hββ : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ
    linear_combination
      (Real.log (ModularVariance.partSum E' β)
        - Real.log (ModularVariance.partSum E β)) * hββ
  rw [h1, ← Real.log_div hZ' hZ,
    Real.exp_log (div_pos
      (ModularVariance.partSum_pos E' β)
      (ModularVariance.partSum_pos E β))]

/-- **Mean work bound** (declaration 5): at `β > 0` the
forward path mean work is at least `ΔF`, from decl 4 via
the exponential tangent `1 + x ≤ exp x` summed against the
Gibbs start (channel collapsed by column sums). Equality
is not characterized here; decl 6 is the reversible
constant-shift seat where it is exact. -/
theorem meanWork_ge_freeEnergy
    {E E' : ι → ℝ} {β : ℝ} {T : ι → ι → ℝ}
    (hβ : 0 < β) (hT : IsStochasticChannel T) :
    protocolFreeEnergy E' β - protocolFreeEnergy E β
      ≤ ∑ i, ∑ j, ModularVariance.gibbsProb E β i * T j i
          * switchWork E E' i := by
  set ΔF := protocolFreeEnergy E' β - protocolFreeEnergy E β
    with hΔF
  have hmean : (∑ i, ∑ j, ModularVariance.gibbsProb E β i
        * T j i * switchWork E E' i)
      = ∑ i, ModularVariance.gibbsProb E β i
          * switchWork E E' i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul, ← Finset.mul_sum, hT.2 i, mul_one]
  rw [hmean]
  have hJ := jarzynski_of_gibbs_channel (E := E) (E' := E') (ne_of_gt hβ) hT
  have hcollapse : (∑ i, ∑ j, ModularVariance.gibbsProb E β i
        * T j i * Real.exp (-β * switchWork E E' i))
      = ∑ i, ModularVariance.gibbsProb E β i
          * Real.exp (-β * switchWork E E' i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul, ← Finset.mul_sum, hT.2 i, mul_one]
  rw [hcollapse] at hJ
  have hexp : ∀ i : ι,
      Real.exp (-β * ΔF) * (1 - β * (switchWork E E' i - ΔF))
        ≤ Real.exp (-β * switchWork E E' i) := by
    intro i
    have h := Real.add_one_le_exp (-β * (switchWork E E' i - ΔF))
    have hpos : 0 < Real.exp (-β * ΔF) := Real.exp_pos _
    have hsplit : Real.exp (-β * switchWork E E' i)
        = Real.exp (-β * ΔF)
          * Real.exp (-β * (switchWork E E' i - ΔF)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hpos)
    convert hmul using 1
    ring
  have hp : ∀ i : ι, 0 ≤ ModularVariance.gibbsProb E β i :=
    fun i => le_of_lt (ModularVariance.gibbsProb_pos E β i)
  have hsum : (∑ i, ModularVariance.gibbsProb E β i
        * (Real.exp (-β * ΔF)
          * (1 - β * (switchWork E E' i - ΔF))))
      ≤ ∑ i, ModularVariance.gibbsProb E β i
          * Real.exp (-β * switchWork E E' i) :=
    Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (hexp i) (hp i))
  rw [hJ] at hsum
  have hmean2 : (∑ i, ModularVariance.gibbsProb E β i
        * (Real.exp (-β * ΔF)
          * (1 - β * (switchWork E E' i - ΔF))))
      = Real.exp (-β * ΔF)
        * (1 - β * ((∑ i, ModularVariance.gibbsProb E β i
            * switchWork E E' i) - ΔF)) := by
    have hterm : ∀ i : ι,
        ModularVariance.gibbsProb E β i
            * (Real.exp (-β * ΔF)
              * (1 - β * (switchWork E E' i - ΔF)))
          = Real.exp (-β * ΔF)
              * ModularVariance.gibbsProb E β i
            - Real.exp (-β * ΔF) * β
              * (ModularVariance.gibbsProb E β i
                  * switchWork E E' i
                - ΔF * ModularVariance.gibbsProb E β i) := by
      intro i; ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i),
      Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ModularVariance.sum_gibbsProb]
    ring
  rw [hmean2] at hsum
  have hpos : 0 < Real.exp (-β * ΔF) := Real.exp_pos _
  have hle : Real.exp (-β * ΔF)
        * (1 - β * ((∑ i, ModularVariance.gibbsProb E β i
            * switchWork E E' i) - ΔF))
      ≤ Real.exp (-β * ΔF) * 1 := by simpa using hsum
  have h2 : 1 - β * ((∑ i, ModularVariance.gibbsProb E β i
        * switchWork E E' i) - ΔF) ≤ 1 :=
    le_of_mul_le_mul_left hle hpos
  nlinarith

/-- **Constant-shift seat** (declaration 6): shifting all
levels by `c` shifts the free energy by exactly `c` and
the switch work is constantly `c` — the reversible seat
where Jarzynski and the mean bound are equalities, and the
check that `ΔF` is not fitted to the average. -/
theorem freeEnergy_const_shift
    {E : ι → ℝ} {β c : ℝ} (hβ : β ≠ 0) :
    protocolFreeEnergy (fun i => E i + c) β
        - protocolFreeEnergy E β = c
      ∧ ∀ i, switchWork E (fun i => E i + c) i = c := by
  refine ⟨?_, fun i => by show E i + c - E i = c; ring⟩
  have hZ : ModularVariance.partSum E β ≠ 0 :=
    ModularVariance.partSum_ne_zero E β
  have hpart : ModularVariance.partSum (fun i => E i + c) β
      = Real.exp (-(β * c)) * ModularVariance.partSum E β := by
    unfold ModularVariance.partSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Real.exp_add]
    congr 1
    ring
  unfold protocolFreeEnergy
  rw [hpart, Real.log_mul (Real.exp_ne_zero _)
    hZ, Real.log_exp]
  have hβc : β⁻¹ * (β * c) = c := by
    rw [← mul_assoc, inv_mul_cancel₀ hβ, one_mul]
  linear_combination hβc

/-- **Path measures are genuine** (declaration 7): forward
path weights and reverse path weights both sum to `1` —
Gibbs normalization and channel column sums spent, so the
Crooks ratio in decl 3 compares two probability measures,
not two bare weight functions. -/
theorem crooks_path_measures_normalized
    {E E' : ι → ℝ} {β : ℝ} {T : ι → ι → ℝ}
    (hT : IsStochasticChannel T) :
    (∑ i, ∑ j, ModularVariance.gibbsProb E β i * T j i) = 1
      ∧ (∑ j, ∑ i, ModularVariance.gibbsProb E' β j
          * T i j) = 1 := by
  constructor
  · rw [Finset.sum_congr rfl (g := fun i =>
        ModularVariance.gibbsProb E β i) (fun i _ => by
        rw [← Finset.mul_sum, hT.2 i, mul_one]),
      ModularVariance.sum_gibbsProb]
  · rw [Finset.sum_congr rfl (g := fun j =>
        ModularVariance.gibbsProb E' β j) (fun j _ => by
        rw [← Finset.mul_sum, hT.2 j, mul_one]),
      ModularVariance.sum_gibbsProb]

/-- **Failed closure: non-Gibbs start** (declaration 8):
with a pure start `![1, 0]` instead of the Gibbs weight at
`E = 0`, `E' = ![0, 1]`, `β = 1`, identity channel, the
exponential work average is `1 ≠ exp (-ΔF) = (1 + e⁻¹)/2`.
The Gibbs start in decl 4 is load-bearing, not decoration. -/
theorem jarzynski_counterexample_no_gibbs :
    (∑ i, ∑ j, (![1, 0] : Fin 2 → ℝ) i
        * (if j = i then (1 : ℝ) else 0)
        * Real.exp (-1 * switchWork (fun _ : Fin 2 => (0 : ℝ)) ![0, 1] i))
      ≠ Real.exp (-1 * (protocolFreeEnergy ![0, 1] 1
          - protocolFreeEnergy (fun _ : Fin 2 => (0 : ℝ)) 1)) := by
  have hJ := jarzynski_of_gibbs_channel (E := (fun _ : Fin 2 => (0 : ℝ)))
    (E' := ![0, 1]) (β := 1)
    (T := fun j i => if j = i then (1 : ℝ) else 0) (by norm_num)
    ⟨fun j i => by
        show 0 ≤ (if j = i then (1 : ℝ) else 0)
        split_ifs <;> norm_num,
      fun i => by
        rw [Finset.sum_eq_single i]
        · show (if i = i then (1 : ℝ) else 0) = 1
          rw [if_pos rfl]
        · intro j _ hji
          show (if j = i then (1 : ℝ) else 0) = 0
          rw [if_neg hji]
        · intro h; exact absurd (Finset.mem_univ i) h⟩
  have hLHS : (∑ i, ∑ j, (![1, 0] : Fin 2 → ℝ) i
        * (if j = i then (1 : ℝ) else 0)
        * Real.exp (-1 * switchWork (fun _ : Fin 2 => (0 : ℝ)) ![0, 1] i))
      = 1 := by
    norm_num [Fin.sum_univ_two, switchWork]
  have hRHS : Real.exp (-1 * (protocolFreeEnergy ![0, 1] 1
        - protocolFreeEnergy (fun _ : Fin 2 => (0 : ℝ)) 1))
      = (1 + Real.exp (-1)) / 2 := by
    rw [← hJ]
    have hgibbs : ∀ i : Fin 2,
        ModularVariance.gibbsProb (fun _ : Fin 2 => (0 : ℝ)) 1 i
          = 1 / 2 := by
      intro i
      unfold ModularVariance.gibbsProb
        ModularVariance.partSum
      norm_num [Fin.sum_univ_two]
    rw [Finset.sum_congr rfl (g := fun i =>
        (1 / 2 : ℝ) * Real.exp (-1
          * switchWork (fun _ : Fin 2 => (0 : ℝ)) ![0, 1] i)) (fun i _ => by
        rw [Finset.sum_eq_single i]
        · rw [if_pos rfl, hgibbs i]; ring
        · intro j _ hji; rw [if_neg hji]; ring
        · intro h; exact absurd (Finset.mem_univ i) h)]
    norm_num [Fin.sum_univ_two, switchWork]
    ring
  rw [hLHS, hRHS]
  have hexp : Real.exp (-1 : ℝ) < 1 := by
    rw [Real.exp_lt_one_iff]; norm_num
  have hpos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
  intro h
  linarith

/-- **Failed closure: no detailed balance, no Crooks**
(declaration 9): at the degenerate seat `E = E' = 0`
(so `W = 0`, `ΔF = 0`, both Gibbs weights uniform) the
erasure-shaped channel `T j i = if j = 0 then 1 else 0`
breaks the Crooks identity at `i = 1, j = 0`:
`1/2 ≠ 0`. Detailed balance in decl 3 is load-bearing. -/
theorem crooks_counterexample_no_detailedBalance :
    ModularVariance.gibbsProb (fun _ : Fin 2 => (0 : ℝ)) 1 1
        * (if (0 : Fin 2) = 0 then (1 : ℝ) else 0)
      ≠ (ModularVariance.gibbsProb (fun _ : Fin 2 => (0 : ℝ)) 1 0
          * (if (1 : Fin 2) = 0 then (1 : ℝ) else 0))
        * Real.exp (1 * (switchWork (fun _ : Fin 2 => (0 : ℝ))
              (fun _ : Fin 2 => (0 : ℝ)) 1
            - (protocolFreeEnergy (fun _ : Fin 2 => (0 : ℝ)) 1
              - protocolFreeEnergy (fun _ : Fin 2 => (0 : ℝ)) 1))) := by
  have hgibbs : ∀ i : Fin 2,
      ModularVariance.gibbsProb (fun _ : Fin 2 => (0 : ℝ)) 1 i
        = 1 / 2 := by
    intro i
    unfold ModularVariance.gibbsProb ModularVariance.partSum
    norm_num [Fin.sum_univ_two]
  simp only [hgibbs]
  norm_num [switchWork]

/-- **Ceiling card for BR-J** (declaration 10, definition,
no theorem): T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4,
move 0. Crooks and Jarzynski derived from Gibbs start +
switch work + detailed-balanced bath step; `ΔF` from
`partSum`, never fitted (decl 6); path measures normalized
(decl 7); both hypotheses load-bearing (decls 8–9).
Kills: K-BRJ-RENAME (ratio derived, not retained),
K-BRJ-CHOSEN (`E, E', β, T` seat data, rates not derived),
K-BRJ-VALUE/LIMIT (no constants, finite one-step protocol,
multi-step and continuum protocols open). -/
def JarzynskiCrooksBridgeCeiling : Prop := True

end ThetLogos
