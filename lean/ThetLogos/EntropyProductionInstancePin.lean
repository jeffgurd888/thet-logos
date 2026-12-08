import Mathlib.Tactic
import ThetLogos.EntropyProductionPin
import ThetLogos.ModularVariance

/-!
# ThetLogos.EntropyProductionInstancePin — an equilibrium instance computed, and the bare-interface countermodel (Brick ACME-2, lane grade)

Commissioned by Zero, 2026-12-07 (next-focus program item 2,
the ACME bridge; fired 2026-12-07 21:13 EST, "build and fire
all lanes"). Priced by the ACME bridge scope
(`~/workspace/your_files/acme-bridge-scope-2026-12-07.md`, §3
and §4, Brick ACME-2). Lane-grade bank only; the census of
record is not moved by this pin.

**NO CLAIM · dials move 0 under every outcome (dials 1/4).**

## What this brick is

ACME = **Active Cartan Modular Entropy** (Zero's ruling,
2026-12-07 20:43 EST); ACMD = Active **Cartesian** Modular
Dynamics. Cartan ≠ Cartesian — different words, different
referents, both stand.

SL-1 (`EntropyProductionPin`, ledger 230) pinned the
second law as the Gibbs/KMS layer's adopted primitive —
**statement only**: `secondLawLayerPrimitive` is adopted,
not proved, and its one proved theorem is the bookkeeping
identity `entropyProduction_of_isolated`. This brick adds
the two honest companions that statement needs:

1. **A computed instance (declarations 1–2).** The
   equilibrium Gibbs process — initial and final state both
   the Gibbs weights `gibbsProb E β`, zero entropy flow —
   has entropy production **exactly 0, computed in-tree**:
   the first point at which the layer's σ is evaluated on a
   named process rather than manipulated symbolically.
2. **The bare-interface countermodel (declaration 3).**
   Over SL-1's bare `GibbsProcess` interface there EXISTS a
   process with σ < 0: the uniform process on two states
   with entropy flow 1 has σ = −1, because over the bare
   interface `entropyFlow` is **free data** — nothing in the
   interface ties the flow to the endpoints.

## The framing of declaration 3, verbatim in substance (scope §3.3)

The countermodel **kills a discharge route, NOT the
Second-Law Layer Ruling**. The ruling adopted σ ≥ 0 as the
layer's primitive; the countermodel shows the pin cannot
be *discharged* — proved from the interface — because the
interface as stated does not carry the physics that would
make it true: a realizability condition tying
`entropyFlow` to the process's endpoints and dynamics.
That missing term is registered as **MT-ACME-2** (the same
hole as `StationaryMovingPin`'s MT-1). The ruling stands
exactly where SL-1 left it: adopted, layer-scoped, unproved
— and now known to be unprovable *from the bare interface
alone*, which is a fact about the interface, not about the
ruling.

## The ceiling card (declaration 4, no theorem)

Declaration 2 is **one process**, not a sign theorem: it
computes σ at equilibrium and says nothing about any
non-equilibrium process. Declaration 3 is a fact about the
bare interface, not about any realized dynamics. Nothing
in this brick proves, discharges, weakens, or strengthens
`secondLawLayerPrimitive`; σ ≥ 0 remains an adopted
primitive of the layer, exactly as ruled 2026-12-06.

## The pre-registered kills, on the face

- **K-ACME-TRIVIAL** — fires if declaration 2 is cited as
  evidence FOR the second law: an equilibrium σ = 0 is a
  computation at the fixed point, not a sign theorem, and
  carries no weight toward σ ≥ 0 in general.
- **K-ACME-OVERREAD** — fires if declaration 3 is cited as
  a refutation of the Second-Law Layer Ruling, of SL-1, or
  of the layer's physics: it refutes one discharge route
  (proof from the bare interface), and its correct citation
  is as the registration of MT-ACME-2.
- Standing and governing: **K-SL-PROOF-LAUNDER** (no
  adopted statement in this line is a proved theorem),
  **K-ACME-TT**.

**Grade if landed:** lane-grade T1 (one computation, one
countermodel over census-grade definitions). **Dials move
0; the census of record is untouched until a parent
integration.**
-/

namespace ThetLogos

section EquilibriumInstance

variable {N : ℕ} [NeZero N]

/-- **The equilibrium Gibbs process** (declaration 1 of
Brick ACME-2): the `GibbsProcess` over `Fin N` whose
initial and final states are both the Gibbs weights
`gibbsProb E β` and whose entropy flow is zero — the
layer's equilibrium, as a named process of SL-1's
interface. The probability obligations are
`ModularVariance.gibbsProb_pos` and
`ModularVariance.sum_gibbsProb`. -/
noncomputable def equilibriumGibbsProcess (E : Fin N → ℝ) (β : ℝ) :
    GibbsProcess (Fin N) where
  initial := ModularVariance.gibbsProb E β
  final := ModularVariance.gibbsProb E β
  entropyFlow := 0
  initial_prob := ⟨fun i => (ModularVariance.gibbsProb_pos E β i).le,
    ModularVariance.sum_gibbsProb E β⟩
  final_prob := ⟨fun i => (ModularVariance.gibbsProb_pos E β i).le,
    ModularVariance.sum_gibbsProb E β⟩

/-- **The entropy production of the equilibrium Gibbs
process is zero** (declaration 2 of Brick ACME-2, Tier
T1 — proved): σ evaluated at the equilibrium process is
exactly 0, computed in-tree via SL-1's
`entropyProduction_of_isolated` and the coincidence of the
endpoints. **One process, not a sign theorem** — citing
this computation as evidence for σ ≥ 0 in general fires
**K-ACME-TRIVIAL**. -/
theorem entropyProduction_equilibriumGibbsProcess (E : Fin N → ℝ) (β : ℝ) :
    entropyProduction (equilibriumGibbsProcess E β) = 0 := by
  have hiso : IsIsolatedProcess (equilibriumGibbsProcess E β) := rfl
  have h := entropyProduction_of_isolated (equilibriumGibbsProcess E β) hiso
  rw [h]
  exact sub_self _

end EquilibriumInstance

/-- **The bare-interface countermodel** (declaration 3 of
Brick ACME-2, Tier T1 — proved): over SL-1's bare
`GibbsProcess` interface there exists a process with
negative entropy production — the uniform process on two
states with entropy flow 1, whose σ is −1, because over
the bare interface `entropyFlow` is free data, untied to
the endpoints. **This kills a discharge route, NOT the
Second-Law Layer Ruling** (scope §3.3): σ ≥ 0 cannot be
proved from the bare interface; the missing realizability
term is **MT-ACME-2**. Citing this countermodel as a
refutation of the ruling fires **K-ACME-OVERREAD**. -/
theorem entropyProduction_bare_interface_countermodel :
    ∃ P : GibbsProcess (Fin 2), entropyProduction P < 0 := by
  refine ⟨{ initial := fun _ => (1 / 2 : ℝ),
            final := fun _ => (1 / 2 : ℝ),
            entropyFlow := 1,
            initial_prob := ⟨fun _ => (show (0 : ℝ) ≤ (1 / 2 : ℝ) by norm_num),
              by simp⟩,
            final_prob := ⟨fun _ => (show (0 : ℝ) ≤ (1 / 2 : ℝ) by norm_num),
              by simp⟩ }, ?_⟩
  show entropyW (fun _ => (1 / 2 : ℝ)) - entropyW (fun _ => (1 / 2 : ℝ)) - 1 < 0
  rw [sub_self]
  norm_num

/-- **Ceiling card for Brick ACME-2** (declaration 4,
definition, no theorem): declaration 2 computes σ at one
equilibrium process and is not a sign theorem
(**K-ACME-TRIVIAL** governs its citation); declaration 3
is a fact about the bare `GibbsProcess` interface — it
kills the route of proving σ ≥ 0 from the interface
alone, registers the missing realizability term
**MT-ACME-2**, and does not touch the Second-Law Layer
Ruling, under which σ ≥ 0 remains the layer's adopted,
unproved primitive (**K-ACME-OVERREAD** governs its
citation). -/
def EntropyProductionInstanceCeiling : Prop := True

end ThetLogos
