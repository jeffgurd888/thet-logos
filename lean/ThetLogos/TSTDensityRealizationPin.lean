import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import ThetLogos.ThermalStringB0

/-!
# ThetLogos.TSTDensityRealizationPin — Bridge 1, Brick B1.1: the density-realization pin

**Classification: T5 — foundational research specification.
NO CLAIM.** This module is a statement pin: it fixes the exact
definitions and law statements that Bridge 1 of the three-bridges
scope tests, and nothing more. It contains definitions only —
no theorems, no instances, no proofs, no physical conclusions.
Grade: lane-grade bank only; **0 strict by design**.
Dial effect: NONE. Dials 0/4.

## Where this pin sits

The Q2′ exam (`ThetLogos.TSTCollapseNoTime`, census grade,
ledger #214) fired **K-Q2-NO-DYNAMICS**: no function of the B0
collapse data derives a collapse time t\* = π/W, because the B0
seats carry no density operator, no generator, no spectrum, and
no flow. The exam named the three bridges a future seat must
EARN before Q2′ can be re-asked. This pin is **Bridge 1**
(scope: `~/workspace/your_files/q2-three-bridges-scope-DRAFT-2026-12-01.md`,
§BRIDGE 1): a density-operator realization of a B0
charge-separated state.

## What is pinned here

For a B0 `ChargeSeparatedState` `S` whose carrier is finite,
the Hilbert seat is ℂ^carrier — the space of functions
`S.carrier → ℂ`, built from the carrier itself. The realization
is the **pure-state route**, the scope's lead route:

* `basisVec S x` — the standard basis vector at `x`;
* `psiVec S` — the normalized equal-weight sum of the basis
  vectors at the state's two designated points, `S.pointA` and
  `S.pointB`, with scalar `(√2)⁻¹`;
* `densityOp S` — the outer product `|ψ⟩⟨ψ|`, entry
  `(i, j) = psiVec S i * star (psiVec S j)`;
* `RealizationLaws S` — the three laws the realization must
  satisfy, pinned as one `Prop` (positivity, trace `= 1`, and
  the A–B coherence entry `densityOp S S.pointA S.pointB = 1/2`).
  **Stated only. Nothing is proved in this module** — the
  proofs are Brick B1.2.

## The derivation test (governing, on the face)

The realization map `S ↦ densityOp S` is a **single rule, a
function of the seat's fields alone**: carrier, `pointA`,
`pointB`. No per-state choices, no weights, no free parameters.
Every ingredient is a field of the seat; the A–B coherence value
`1/2` is forced by the equal-weight definition, not tuned.

The **mixed/weighted route is rejected at the door**: a mixed
state built from sector weights needs weights that no seat
supplies — choosing them is assignment, not derivation. Such a
construction may be studied later as a clearly labeled
enrichment; it cannot close this bridge.

## Kills armed on the face

* **K-BRIDGE1-FIAT** — fires if closing this bridge is shown to
  need a choice made per state (a weight, a phase, a basis
  selection) not determined by the seat's fields. The bridge
  then fails at this seat.
* **K-Q2-BUILT-IN** — stays armed (Zero's Q1′ safeguard): a
  quantity that appears only because it was inserted into the
  definitions is a FAILED derivation, even if a theorem
  compiles. Any future "realization" routed through an inserted
  parameter is dead on arrival, whatever B1.2 proves.
* **K-TST-MATTER** — stays armed (charter §6); nothing here
  touches matter formation.

**Exit condition for this pin:** the realization map and its
three laws are pinned with unambiguous types; no law is proved,
no instance is constructed, and no realization is asserted to
exist anywhere in this module.
-/

namespace ThetLogos.TSTDensityRealization

open ThetLogos.ThermalStringB0

open scoped Matrix

section

variable {ι : Type} (S : ChargeSeparatedState ι)
  [Fintype S.carrier] [DecidableEq S.carrier]

/-- **The standard basis vector at `x`** in the Hilbert seat
ℂ^carrier: `1` at `x`, `0` elsewhere (`Pi.single`). A seat
ingredient only — the carrier and the point are fields of `S`. -/
noncomputable def basisVec (x : S.carrier) : S.carrier → ℂ :=
  Pi.single x 1

/-- **The realized pure state vector.** The normalized
equal-weight sum of the basis vectors at the two designated
points `S.pointA` and `S.pointB`, with scalar `(√2)⁻¹` cast to
ℂ. Equal weight is the definition — there is no weight field
anywhere in this module, by design (see the derivation test). -/
noncomputable def psiVec : S.carrier → ℂ :=
  fun i => ((Real.sqrt 2)⁻¹ : ℂ) *
    (basisVec S S.pointA i + basisVec S S.pointB i)

/-- **The density operator of the realization:** the outer
product `|ψ⟩⟨ψ|` of `psiVec S` with itself, as a matrix on the
carrier. Entry `(i, j) = psiVec S i * star (psiVec S j)`.
This is the pinned realization map `S ↦ densityOp S` — one
rule, a function of the seat's fields alone. -/
noncomputable def densityOp : Matrix S.carrier S.carrier ℂ :=
  fun i j => psiVec S i * star (psiVec S j)

/-- **The three laws of the realization, pinned as one `Prop`.**
(a) `densityOp S` is positive in quadratic form: for every
vector `v` of the Hilbert seat, `0 ≤ (star v ⬝ᵥ densityOp S *ᵥ v).re`
(the positivity law is stated in this elementary form — the
`Matrix.PosSemidef` name is not available in this pin's import
set, and the quadratic form is the form B1.2 will prove);
(b) its trace is `1`; (c) the A–B coherence entry — row
`S.pointA`, column `S.pointB` — is `(1/2 : ℂ)`, the value the
equal-weight definition forces.

Stated as a `Prop` only. No proof is given in this module —
proving these three statements, and computing the exam seat
explicitly, is Brick B1.2. -/
def RealizationLaws : Prop :=
  (∀ v : S.carrier → ℂ, 0 ≤ (star v ⬝ᵥ (densityOp S) *ᵥ v).re) ∧
  (densityOp S).trace = 1 ∧
  densityOp S S.pointA S.pointB = (1 / 2 : ℂ)

end

end ThetLogos.TSTDensityRealization
