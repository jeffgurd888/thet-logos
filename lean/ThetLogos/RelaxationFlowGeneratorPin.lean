import Mathlib.Tactic
import ThetLogos.DialTwoRatioSeatPin
import ThetLogos.PerfectPrimitiveSLR2Pin

/-!
# ThetLogos.RelaxationFlowGeneratorPin — flow-term seat (lane grade)

Zero, 2026-12-12: "build it and run it" — the fixed ratio
`κ₁/κ₂ = −1/|V|` (`DialTwoRatioSeatPin`, cited) read as the
flow term of thermal-charge-separation relaxation, with
entropy production `σ ≥ 0` (`PerfectPrimitiveSLR2Pin`, cited).
Governing ruling: **no theorem may inherit more certainty
than its primitives warrant.**

## The joint (what is new, and only this)

One finite seat `V` carries both piers, welded at the
potential: the ratio seat's potential `φ` *is* the bath
energy `E` of the relaxation process. Consequences proved
here, none re-proving a pier:

1. **Separation form** (decl 3): at any solvable pair the
   source is exactly
   `κ₂ • (δₛ − |V|⁻¹ • 𝟙)` — a separated charge: unit
   charge at `s`, uniform compensating background, total
   charge zero. The fixed ratio is precisely the
   compensation rate; off-ratio sources are unsolvable
   (cited forcing), so separation-with-compensation is
   the only source shape this seat admits.
2. **Ratio** (decl 4): `κ₁/κ₂ = −1/|V|` at `κ₂ ≠ 0`,
   cited mover form, restated at the seat.
3. **Relaxation** (decls 5–6): the seat's process is
   SL-R2's `bathDerivedProcess` at energy `φ`; its flow
   is forced `β·Δ⟨φ⟩` (no flow datum chosen) and
   `σ =` relative-entropy drop toward `gibbsProb φ β`,
   `σ ≥ 0`, cited DPI. Equilibrium (certificate zero)
   is the Gibbs weight of the potential itself.
4. **Nonempty** (decl 7): seat inhabited (identity
   channel, `κ₂ = 1`, `κ₁ = −1/|V|`), so the seat is
   not vacuous — but at the identity channel relaxation
   is trivial (`σ = 0` there is NOT claimed as content;
   nontrivial-channel existence is not proved here).

## Kills / fences, on the face

- **K-FLOW-RENAME**: if the weld added nothing beyond
  conjunction of the two piers, this brick retires.
  The separation form (decl 3) and `φ`-as-energy
  identification are the claimed joint; judge them.
- **K-FLOW-CHOSEN**: `β`, channel `T`, initial weight,
  and Gibbs-invariance of `T` are seat *data/hypotheses*,
  retained on the face — not derived. A channel that
  does not fix `gibbsProb φ β` is outside this seat;
  no theorem here manufactures one.
- **K-FLOW-VALUE**: `−1/|V|` is NOT a value of `G`, not
  a response law (D2-4 composition hole untouched), not
  spacetime, not gravity. "Generator of spacetime" is
  Zero's seeing, recorded as such; this brick proves a
  finite seat where compensation rate and relaxation
  sign coexist. Dial 2 gates 2–4 untouched.
- Duplicate check: no prior `RelaxationFlow*` module;
  ratio, DPI, flow derivation cited, never re-proved.

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4,
move 0. Census unmoved at bank.**
-/

namespace ThetLogos

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- **The relaxation-flow seat** (declaration 1,
structure): ratio-seat data `(s, κ₁, κ₂, φ)` with
`ratioSeatSolves`, plus relaxation data `(T, β, initial)`
with channel/probability/invariance conditions retained
as fields (K-FLOW-CHOSEN). The weld: bath energy is `φ`
itself — there is no separate `E` field to choose. -/
structure RelaxationFlowSeat (V : Type*) [Fintype V]
    [DecidableEq V] where
  s : V
  κ₁ : ℝ
  κ₂ : ℝ
  φ : V → ℝ
  T : V → V → ℝ
  β : ℝ
  initial : V → ℝ
  solves : ratioSeatSolves s κ₁ κ₂ φ
  channel : IsStochasticChannel T
  initial_prob : IsProbWeight initial
  gibbs_inv : channelApply T (ModularVariance.gibbsProb φ β)
    = ModularVariance.gibbsProb φ β

/-- **The seat's relaxation process** (declaration 2,
definition): SL-R2's bath-derived process at energy `φ`.
No flow datum exists in the construction. -/
noncomputable def RelaxationFlowSeat.process
    (S : RelaxationFlowSeat V) : GibbsProcess V :=
  bathDerivedProcess S.T S.channel S.φ S.β S.initial_prob

/-- **Separation form** (declaration 3, headline): the
source is a separated charge with uniform compensation,
`laplacianOp W φ = κ₂ • (δₛ − |V|⁻¹ • 𝟙)`. Route: cited
forcing gives `κ₁·|V| + κ₂ = 0`, i.e. `κ₁ = −κ₂/|V|`;
substitute into the seat equation. The fixed ratio is
the compensation rate that makes total charge zero —
separation is admissible exactly at that rate. -/
theorem RelaxationFlowSeat.source_separation
    (S : RelaxationFlowSeat V) :
    laplacianOp ratioSeatW S.φ
      = S.κ₂ • (ratioSeatRho2 S.s
          - (Fintype.card V : ℝ)⁻¹ • ratioSeatRho1) := by
  have hline := ratioSeat_solvable_imp_ratio S.s S.κ₁ S.κ₂
    S.φ S.solves
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := V)).ne'
  have hκ₁ : S.κ₁ = -S.κ₂ / (Fintype.card V : ℝ) := by
    field_simp
    linarith
  have hsol : laplacianOp ratioSeatW S.φ
      = S.κ₁ • ratioSeatRho1 + S.κ₂ • ratioSeatRho2 S.s :=
    S.solves
  rw [hsol, hκ₁]
  funext i
  simp [Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]
  ring

/-- **The fixed ratio at the seat** (declaration 4):
`κ₂ ≠ 0 → κ₁/κ₂ = −1/|V|`, the cited mover form
(`ratioSeat_mover_form_holds`) at the seat's data.
NOT a value of `G` (K-FLOW-VALUE). -/
theorem RelaxationFlowSeat.ratio_eq
    (S : RelaxationFlowSeat V) (hκ₂ : S.κ₂ ≠ 0) :
    S.κ₁ / S.κ₂ = -1 / (Fintype.card V : ℝ) :=
  (ratioSeat_mover_form_holds S.s).2 S.κ₁ S.κ₂ S.φ
    S.solves hκ₂

/-- **Relaxation sign** (declaration 5): production of
the seat's process is the relative-entropy drop toward
the potential's Gibbs weight and `σ ≥ 0`. Cited:
SL-R2 `bathDerivedProcess_entropyProduction` (S3 DPI
underneath), invariance hypothesis from the seat. -/
theorem RelaxationFlowSeat.sigma_nonneg
    (S : RelaxationFlowSeat V) :
    entropyProduction S.process
      = relEntropyW S.initial
          (ModularVariance.gibbsProb S.φ S.β)
        - relEntropyW (channelApply S.T S.initial)
            (ModularVariance.gibbsProb S.φ S.β)
    ∧ 0 ≤ entropyProduction S.process :=
  bathDerivedProcess_entropyProduction S.T S.channel S.φ
    S.β S.initial_prob S.gibbs_inv

/-- **Flow forced by the potential** (declaration 6):
`entropyFlow = β·(⟨φ⟩_final − ⟨φ⟩_initial)`. By
construction of `bathDerivedProcess` at `E := φ`
(SL-R2: no flow datum to choose). -/
theorem RelaxationFlowSeat.flow_eq
    (S : RelaxationFlowSeat V) :
    S.process.entropyFlow
      = S.β * (weightMeanEnergy
            (channelApply S.T S.initial) S.φ
          - weightMeanEnergy S.initial S.φ) :=
  rfl

/-- **Seat inhabited** (declaration 7): `κ₂ = 1`,
`κ₁ = −1/|V|`, potential from cited existence, identity
channel (fixes every weight, cited `channelApply_id`),
initial = Gibbs weight. Non-vacuity only: relaxation at
the identity channel is trivial; existence of a
nontrivial relaxing channel at this seat is NOT proved
(K-FLOW-CHOSEN fence). -/
theorem relaxationFlowSeat_nonempty :
    Nonempty (RelaxationFlowSeat V) := by
  obtain ⟨s⟩ := ‹Nonempty V›
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := V)).ne'
  obtain ⟨φ, hφ⟩ := ratioSeat_solvable_at_ratio s
    (-1 / (Fintype.card V : ℝ)) 1 (by field_simp; ring)
  exact ⟨{
    s := s
    κ₁ := -1 / (Fintype.card V : ℝ)
    κ₂ := 1
    φ := φ
    T := channelId
    β := 1
    initial := ModularVariance.gibbsProb φ 1
    solves := hφ
    channel := channelId_isStochastic
    initial_prob := ⟨fun i =>
      le_of_lt (ModularVariance.gibbsProb_pos φ 1 i),
      ModularVariance.sum_gibbsProb φ 1⟩
    gibbs_inv := channelApply_id _ }⟩

/-- **Ceiling card** (declaration 8, definition, no
theorem): T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4,
move 0. Finite seat only: separated-charge source at
compensation rate `−1/|V|`, relaxation `σ ≥ 0` toward
the potential's Gibbs weight, flow forced `β·Δ⟨φ⟩`.
Not `G`, not a response law, not spacetime/gravity;
`β/T/initial`/invariance are retained data; nontrivial
channel existence unproved. -/
def RelaxationFlowCeiling : Prop := True

#print axioms RelaxationFlowSeat.source_separation
#print axioms RelaxationFlowSeat.ratio_eq
#print axioms RelaxationFlowSeat.sigma_nonneg
#print axioms relaxationFlowSeat_nonempty

end ThetLogos
