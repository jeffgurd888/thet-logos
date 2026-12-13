import Mathlib.Tactic
import ThetLogos.PerfectPrimitiveSLR2Pin
import ThetLogos.GibbsChannelSignPin

/-!
# ThetLogos.ThermalBetaTimeDictionaryPin — MT-BR-4 β↔t dictionary

Zero, 2026-12-12: "we can formalize this in Lean" — time as
relaxation rate / residual information layers of thermal
evolution. Governing ruling: **no theorem may inherit more
certainty than its primitives warrant.**

## Duplicate check (firsthand)

`GibbsClock.conversion` (ThermalClock) already proves
laboratory time = β × thermal (modular) time at the Gibbs
seat — cited in spirit, never re-proved, and this brick does
not restate it. MT-BR-4's open joint was different: thermal
time vs temporal *step count* of a relaxation channel.
No prior module owns residual-information layers along
channel iterates or a step-count dictionary. DPI/sign
(`GibbsChannelSignPin`), Gibbs weight (`ModularVariance`),
flow derivation (SL-R2) cited, never re-proved.

## What is proved (finite seat)

Seat: finite `ι`, bath `(E, β)`, stochastic channel `T`
fixing `gibbsProb E β` (hypothesis retained), initial
probability weight `w`. Residual information at step `n`:
`R n = D(T^[n] w ‖ gibbsProb E β)`; layer deposited at
step `n`: `σ n = R n − R (n+1)`.

1. **Layers are nonnegative** (decl 3): `0 ≤ σ n`, sign
   from cited DPI, never assumed.
2. **Layer accounting is exact** (decl 4):
   `∑ n < N, σ n = R 0 − R N` — deposited layers plus
   residual information equal the initial residual.
   Time's sediment, accounted to the last unit; no
   convergence/limit claimed (MT-BR-1 stands).
3. **Conditional dictionary** (decls 5–7): given a step
   laboratory duration `δ` (seat data, chosen — see
   fence), thermal elapsed time after `N` steps is
   `N·δ/β`, satisfies `β · thermal = N·δ` (the
   GibbsClock conversion shape at step count), and is
   the *unique* thermal reading with that property.
4. **Failed closure, recorded as theorem** (decl 8):
   β alone does NOT determine the dictionary — same β,
   step durations 1 and 2 give different thermal elapsed
   times. Relaxation rate is channel/step data, not a
   consequence of β. Any β↔t identification must earn
   its step-duration (or channel-rate) datum.

## Kills / fences, on the face

- **K-BR4-RENAME**: residual/layer definitions alone are
  not content; decls 3, 4, 7, 8 are the claimed joint.
- **K-BR4-CHOSEN**: `δ`, `T`, `E`, `β`, `w`, and Gibbs
  invariance of `T` are seat data/hypotheses, retained.
  Decl 8 proves δ cannot be derived from β.
- **K-BR4-VALUE**: no physical time, spacetime, c, ℏ, or
  convergence claimed; "time is residual layers" is
  Zero's seeing — this brick proves finite layer
  accounting and a conditional, unique dictionary.

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4,
move 0. Census unmoved at bank.**
-/

namespace ThetLogos

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- **Residual information** (declaration 1, definition):
relative entropy of the `n`-th channel iterate to the bath
Gibbs weight. Asserts nothing. -/
noncomputable def residualInfo (T : ι → ι → ℝ) (E : ι → ℝ)
    (β : ℝ) (w : ι → ℝ) (n : ℕ) : ℝ :=
  relEntropyW ((channelApply T)^[n] w)
    (ModularVariance.gibbsProb E β)

/-- **Information layer** (declaration 2, definition):
residual information deposited at step `n`,
`σ n = R n − R (n+1)`. That it is nonnegative is
declaration 3, a theorem, not this definition. -/
noncomputable def infoLayer (T : ι → ι → ℝ) (E : ι → ℝ)
    (β : ℝ) (w : ι → ℝ) (n : ℕ) : ℝ :=
  residualInfo T E β w n - residualInfo T E β w (n + 1)

/-- **Layers are nonnegative** (declaration 3): under
stochastic `T`, probability `w`, and Gibbs invariance of
`T` (hypothesis retained, K-BR4-CHOSEN), every deposited
layer satisfies `0 ≤ σ n`. Route: cited iterate-antitone
DPI (`relEntropyW_channelApply_iterate_succ_le_of_invariant`)
at the Gibbs reference, whose probability/full-support
facts are `ModularVariance`'s, cited. -/
theorem infoLayer_nonneg {T : ι → ι → ℝ} {E : ι → ℝ}
    {β : ℝ} {w : ι → ℝ}
    (hT : IsStochasticChannel T) (hw : IsProbWeight w)
    (hinv : channelApply T (ModularVariance.gibbsProb E β)
      = ModularVariance.gibbsProb E β) (n : ℕ) :
    0 ≤ infoLayer T E β w n := by
  have hv : IsProbWeight (ModularVariance.gibbsProb E β) :=
    ⟨fun i => (ModularVariance.gibbsProb_pos E β i).le,
      ModularVariance.sum_gibbsProb E β⟩
  have h := relEntropyW_channelApply_iterate_succ_le_of_invariant
    hT hw hv (fun i => ModularVariance.gibbsProb_pos E β i)
    hinv n
  unfold infoLayer residualInfo
  linarith

/-- **Layer accounting is exact** (declaration 4):
`∑ n ∈ Finset.range N, σ n = R 0 − R N`, unconditional
telescoping — deposited layers plus residual `R N` equal
initial residual `R 0`. No convergence claimed. -/
theorem infoLayers_telescope (T : ι → ι → ℝ) (E : ι → ℝ)
    (β : ℝ) (w : ι → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, infoLayer T E β w n
      = residualInfo T E β w 0 - residualInfo T E β w N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    unfold infoLayer
    ring

/-- **Thermal elapsed time** (declaration 5, definition):
after `N` steps of laboratory duration `δ` at inverse
temperature `β`, thermal elapsed `N·δ/β`. `δ` is seat
data (K-BR4-CHOSEN); declaration 8 proves β alone does
not determine it. -/
noncomputable def thermalElapsed (β δ : ℝ) (N : ℕ) : ℝ :=
  N * δ / β

/-- **Dictionary equation** (declaration 6): at `β ≠ 0`,
`β · thermalElapsed β δ N = N·δ` — laboratory elapsed is
β times thermal elapsed, the GibbsClock conversion shape
read at step count. -/
theorem beta_mul_thermalElapsed {β δ : ℝ} (hβ : β ≠ 0)
    (N : ℕ) :
    β * thermalElapsed β δ N = N * δ := by
  unfold thermalElapsed
  field_simp

/-- **Dictionary uniqueness** (declaration 7): at `β ≠ 0`,
`thermalElapsed β δ N` is the unique thermal reading `s`
with `β·s = N·δ`. Given `(β, δ, N)` the dictionary is
forced, not chosen among alternatives. -/
theorem thermalElapsed_unique {β δ s : ℝ} (hβ : β ≠ 0)
    {N : ℕ} (hs : β * s = N * δ) :
    s = thermalElapsed β δ N := by
  unfold thermalElapsed
  field_simp
  linarith [hs]

/-- **β alone does not determine the dictionary**
(declaration 8, failed closure recorded): for every
`β > 0` there are positive step durations `δ₁ ≠ δ₂` with
different thermal elapsed times after one step. The
relaxation/step rate is extra data; no β↔t identification
is forced by β itself (K-BR4-CHOSEN, proved). -/
theorem beta_alone_not_determine_dictionary {β : ℝ}
    (hβ : 0 < β) :
    ∃ δ₁ δ₂ : ℝ, 0 < δ₁ ∧ 0 < δ₂ ∧ δ₁ ≠ δ₂ ∧
      thermalElapsed β δ₁ 1 ≠ thermalElapsed β δ₂ 1 := by
  refine ⟨1, 2, one_pos, by norm_num, by norm_num, ?_⟩
  unfold thermalElapsed
  simp only [Nat.cast_one, one_mul]
  intro h
  have hβ' : β ≠ 0 := ne_of_gt hβ
  field_simp at h
  linarith

/-- **Combined seat card** (declaration 9): at one bath
`(E, β)`, `β > 0`, with stochastic Gibbs-invariant `T`,
probability `w`, and step duration `δ`: every layer is
nonnegative, layer accounting telescopes exactly, and
the dictionary equation holds — relaxation layers and
β↔t reading at the same seat, conditions retained. -/
theorem betaTimeDictionary_card {T : ι → ι → ℝ}
    {E : ι → ℝ} {β δ : ℝ} {w : ι → ℝ}
    (hβ : 0 < β) (hT : IsStochasticChannel T)
    (hw : IsProbWeight w)
    (hinv : channelApply T (ModularVariance.gibbsProb E β)
      = ModularVariance.gibbsProb E β) (N : ℕ) :
    (∀ n, 0 ≤ infoLayer T E β w n) ∧
    (∑ n ∈ Finset.range N, infoLayer T E β w n
      = residualInfo T E β w 0 - residualInfo T E β w N) ∧
    β * thermalElapsed β δ N = N * δ :=
  ⟨fun n => infoLayer_nonneg hT hw hinv n,
    infoLayers_telescope T E β w N,
    beta_mul_thermalElapsed (ne_of_gt hβ) N⟩

/-- **Ceiling card** (declaration 10, definition):
T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0.
Finite layer accounting + conditional unique dictionary
+ β-alone countermodel only; no physical time, spacetime,
convergence (MT-BR-1), or step-duration derivation. -/
def ThermalBetaTimeDictionaryCeiling : Prop := True

end ThetLogos
