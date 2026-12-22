/-
# GaugeDualPairPin — the paired object and the thermal bridge (Seat G-4)

**Lane grade only — built in an isolated worktree, not integrated, not in
the census. NO CLAIM. Dials 1/4, moved 0.**

**Scope: ~/workspace/proactivity/gauge-data-seat-scope-DUALITY-2026-12-21.md
§3 (the thermal bridge) and §4, brick G-4 (B-47 as amended 2026-12-21:
gauge theory kept, built in duality, "the seat and the face with a
thermal bridge"; fired by Zero 2026-12-21 17:47 EST, "Fire the gauge
line — G-1 through G-5"). Depends on G-2 `GaugeWilsonFacePin` (ledger
469) and G-3 `GaugeElectricFacePin` (ledger 470), and through them on
G-1 `GaugeChainSeatPin` (ledger 468).**

THE BRICK: a **packaging brick, H-D1's shape exactly**. It fixes the
paired object — the Wilson face and the electric face on ONE seat
(F1's chain: sites `Fin (n+1)`, links `Fin n`, configurations
`U : Fin n → G`) — and the thermal bridge's finite data: the pairing
between the faces, **STATED, explicitly NOT a duality theorem**. The
paired object earns nothing by existing, and this face says so: the
duality, if there is one, is G-5's proved correspondence, earned
THROUGH this bridge. Nothing in this module may be cited as a
duality result.

THE BRIDGE'S FINITE DATA (the chairs' defaults — Zero fired the line
without ruling G-C3…G-C5 individually; the scope's defaults govern
and are named here):
- **G-C3 default (a) — the ensemble:** link configurations
  `Fin n → G`, the Wilson face's own configuration space (the F2
  pattern: the cloud stands on the seat below it). At the general
  level the Gibbs sums over this ensemble need the ensemble to be a
  finite type: that finiteness is carried EXPLICITLY as a
  `[Fintype G]` hypothesis on every statement that sums over the
  ensemble (`partitionSum`, `bridgePairing`, and their laws). No
  finiteness is assumed anywhere it is not written.
- **G-C4 default (a) — β:** `β : ℝ`, an INPUT parameter of the
  bridge. No value, no units (the F2 discipline, inherited in full).
- **G-C5 default (a) — the energy datum:** `E` is G-2's named
  Wilson-face readout, exactly as landed: `wilsonReadout χ U =
  χ (pathProd U)` with `χ : G → ℝ` (G-2,
  `ThetLogos.GaugeWilsonFacePin.wilsonReadout`). It is ALREADY
  real-valued as landed, so the bridge energy is formed from it
  directly — `bridgeEnergy χ U := wilsonReadout χ U` — with no
  real-part extraction, no substitute datum, and nothing imported.
  The Gibbs weight is `exp (−β · E)` in F2's Gibbs idiom.

THE PAIRING FORM: `bridgePairing β χ F` is the Gibbs average of the
electric face's pairing `fluxPairing F U` (G-3) over the ensemble,
weighted by the Wilson face's Gibbs weight built from
`bridgeEnergy`. A Wilson-face readout (through the weight) and an
electric-face insertion (through `fluxPairing`, whose insertion law
is `bridgePairing_insert` below) paired under the Gibbs average —
the bridge pairing of scope §3, stated as data.

WHAT THIS BRICK PROVES (packaging-grade laws of the bridge's own
definitions, nothing more):
  1. the energy datum's gauge law, inherited from G-2
     (`bridgeEnergy_gauge`): the energy of a gauge-transformed
     configuration is `χ` of the endpoint form;
  2. the Gibbs weight is positive (`gibbsWeight_pos`);
  3. the partition sum is positive (`partitionSum_pos`) and the
     weights normalize in partition-sum form
     (`gibbsWeight_normalized`);
  4. the partition sum at `β = 0` is the ensemble's cardinality
     (`partitionSum_zero`);
  5. **the pairing at `β = 0` reduces to the unweighted average**
     (`bridgePairing_zero`) — stated as a theorem, NOT hidden,
     because it is exactly the input the costume test below feeds
     on;
  6. flux insertion under the bridge multiplies the averaged
     integrand by the inserted character at the inserted link
     (`bridgePairing_insert`, from G-3's `fluxPairing_insert`).

PRE-REGISTERED KILL — **K-GAUGE-BRIDGE-COSTUME** (registered here,
where the bridge is defined; its full test is G-5's): the bridge is
a costume if **(i)** its removal changes no readout — every
bridge-paired quantity equals its unweighted/β-free counterpart —
or **(ii)** every transported readout is provably constant in `β`,
so "thermal" names a label, not a mechanism. Either condition,
proved, fires the kill at full volume. **WHAT THIS BRICK DOES AND
DOES NOT ESTABLISH ABOUT THE GUARD:** this brick notes, as the
theorem `bridgePairing_zero`, that at the single point `β = 0` the
pairing IS the unweighted average — a fact about one point of the
Gibbs family, which neither proves (i) at general `β` nor proves
(ii) for any transported readout. **The guard is NOT discharged
here, in either direction.** No β-independence is proved here and
none is claimed absent; G-5 tests the kill in full.

FENCES ON THE FACE:
- **B-6:** this pair is built TO the root adjoint pair's grammar
  only (generation ⇄ identity). It is NOT a seat of the root
  adjoint pair, and nothing here identifies it as one.
- **B-7:** NO face assignment (identity/generation) is made or
  assumed anywhere in this brick; the faces are named neutrally.
- **B-45, in full:** electric flux at this line is link-dual data,
  NOT a momentum; the Wilson face is not a position; the bridge
  pairing is a **Gibbs average, NOT a Fourier transform**; no
  conjugate pair, no conjugacy relation, and no uncertainty
  statement is stated, implied, or smuggled anywhere in this
  brick. B-45's `x ↔ p` term is registered, unbuilt, untouched.
- **B-15 / B-46 stand:** no closed carrier is built or assumed;
  the chain stays open, and the pairing here is not a closed-loop
  construction.
- The only second-law language at the bridge is **Gibbs/KMS**;
  entropy is a bookkeeper here, never an author; no arrow of time
  and no irreversibility is stated.
- β carries no value and no units. "Yang–Mills", continuum, and
  physical language appear nowhere in this brick.
- **K-TST-STRING stays ARMED**, inherited, not discharged.
  K-TST0-COSTUME and K-Q2-BUILT-IN stand (no relabelling; no answer
  inserted into a definition — the energy is G-2's landed readout,
  the weight is the Gibbs form, no chosen value enters).

DEFINITION COUNT, NAMED NOT SMOOTHED: scope §4 priced G-4 at
4–8 theorems + 3–4 defs; this brick lands 8 theorems + 5 defs —
the paired-object structure plus the four bridge data
(`bridgeEnergy`, `gibbsWeight`, `partitionSum`, `bridgePairing`).
The theorem count lands inside the priced range; the def overage
is the partition sum carried as its own named datum (the
normalization law is stated in its form), named here on the face.
-/

import Mathlib.Tactic
import ThetLogos.GaugeChainSeatPin
import ThetLogos.GaugeWilsonFacePin
import ThetLogos.GaugeElectricFacePin

namespace ThetLogos.GaugeDualPairPin

open ThetLogos.GaugeChainSeatPin
open ThetLogos.GaugeWilsonFacePin
open ThetLogos.GaugeElectricFacePin

variable {G : Type*} [Group G] {n : ℕ}

/-- **The paired object (PACKAGING ONLY).** One seat carrying both
faces of the gauge pair together: the Wilson face's readout datum
(a real-valued class function `χ : G → ℝ`, G-2's readout argument,
with its class-function law carried as a proof field) and the
electric face's flux datum (a linkwise character-valued flux
assignment, G-3's `fluxPairing` argument, with each link's character
law carried as a proof field). The fields assert exactly that the
two faces' data satisfy the laws their own bricks pinned — and
nothing else. The pair earns nothing by existing (see the module
face); the duality is G-5's to earn, through the bridge below. -/
structure GaugeDualPair (G : Type*) [Group G] (n : ℕ) where
  /-- Wilson face: the readout character of G-2's `wilsonReadout`. -/
  wilsonChi : G → ℝ
  /-- Wilson face, discharged: the readout is a class function. -/
  wilsonChi_class : IsClassFunction wilsonChi
  /-- Electric face: the flux assignment of G-3's `fluxPairing`. -/
  flux : Fin n → G → ℂ
  /-- Electric face, discharged: every link's readout is a
  character of `G` (G-3's `IsCharacter`). -/
  flux_char : ∀ i, IsCharacter (flux i)

/-- **The bridge's energy datum** (chair G-C5 default (a)): G-2's
named Wilson-face readout, exactly as landed —
`bridgeEnergy χ U = wilsonReadout χ U = χ (pathProd U)`, already
real-valued. No substitute datum, nothing imported. -/
def bridgeEnergy (χ : G → ℝ) (U : Fin n → G) : ℝ :=
  wilsonReadout χ U

/-- **The Gibbs weight** of a configuration (F2's Gibbs idiom):
`exp (−β · E)` with `E = bridgeEnergy χ U` and `β : ℝ` an INPUT
parameter — no value, no units (chair G-C4 default (a)). -/
noncomputable def gibbsWeight (β : ℝ) (χ : G → ℝ) (U : Fin n → G) : ℝ :=
  Real.exp (-(β * bridgeEnergy χ U))

/-- The energy datum's gauge law, inherited from G-2's
`wilsonReadout_gauge`: the energy of a gauge-transformed
configuration is `χ` of the endpoint form — the interior gauge
values cancel in the reversed path product (repair (ii), G-2). -/
theorem bridgeEnergy_gauge (χ : G → ℝ) (g : Fin (n + 1) → G)
    (U : Fin n → G) :
    bridgeEnergy χ (gaugeAct g U)
      = χ (g (Fin.last n) * pathProd U * (g 0)⁻¹) :=
  wilsonReadout_gauge χ g U

/-- The Gibbs weight is positive, at every `β` and every
configuration: it is a real exponential. -/
theorem gibbsWeight_pos (β : ℝ) (χ : G → ℝ) (U : Fin n → G) :
    0 < gibbsWeight β χ U :=
  Real.exp_pos _

section Ensemble

variable [Fintype G]

/-- **The partition sum** over the bridge's ensemble (chair G-C3
default (a): link configurations `Fin n → G`, a finite type under
the explicitly carried `[Fintype G]`): the sum of the Gibbs weights
over all configurations. -/
noncomputable def partitionSum (n : ℕ) (β : ℝ) (χ : G → ℝ) : ℝ :=
  ∑ U : Fin n → G, gibbsWeight β χ U

/-- **The bridge pairing form:** the Gibbs average of the electric
face's pairing `fluxPairing F U` over the ensemble, weighted by the
Wilson face's Gibbs weight — a Wilson-face readout and an
electric-face pairing paired under the Gibbs average (scope §3).
A Gibbs average, NOT a Fourier transform (B-45). Stated as data;
it is not a duality theorem. -/
noncomputable def bridgePairing (n : ℕ) (β : ℝ) (χ : G → ℝ) (F : Fin n → G → ℂ) : ℂ :=
  (∑ U : Fin n → G, (gibbsWeight β χ U : ℂ) * fluxPairing F U)
    / (partitionSum n β χ : ℂ)

/-- The partition sum is positive: a sum of positive weights over a
nonempty ensemble (the constant-`1` configuration always exists). -/
theorem partitionSum_pos (β : ℝ) (χ : G → ℝ) :
    0 < partitionSum n β χ :=
  Finset.sum_pos (fun U _ => gibbsWeight_pos β χ U)
    ⟨fun _ => 1, Finset.mem_univ _⟩

/-- The partition sum at `β = 0` is the ensemble's cardinality:
every weight is `exp 0 = 1`. -/
theorem partitionSum_zero (χ : G → ℝ) :
    partitionSum n 0 χ = (Fintype.card (Fin n → G) : ℝ) := by
  simp [partitionSum, gibbsWeight]

/-- The weights normalize, in partition-sum form: the sum over the
ensemble of `weight / partitionSum` is `1`. -/
theorem gibbsWeight_normalized (β : ℝ) (χ : G → ℝ) :
    (∑ U : Fin n → G, gibbsWeight β χ U / partitionSum n β χ) = 1 := by
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (partitionSum_pos β χ))

/-- **The pairing at `β = 0` is the unweighted average** — a FACT,
stated as a theorem and not hidden: at the single point `β = 0`
every Gibbs weight is `1`, the partition sum is the ensemble's
cardinality, and the bridge pairing is the plain average of the
electric pairing over all configurations. This is the input the
K-GAUGE-BRIDGE-COSTUME test (G-5) feeds on; it is a fact about one
point of the Gibbs family and discharges nothing about the guard
in either direction (see the module face). -/
theorem bridgePairing_zero (χ : G → ℝ) (F : Fin n → G → ℂ) :
    bridgePairing n 0 χ F
      = (∑ U : Fin n → G, fluxPairing F U)
        / (Fintype.card (Fin n → G) : ℂ) := by
  unfold bridgePairing
  rw [partitionSum_zero]
  simp only [gibbsWeight, bridgeEnergy, wilsonReadout, zero_mul, neg_zero,
    Real.exp_zero, Complex.ofReal_one, one_mul]
  push_cast
  ring_nf

/-- Flux insertion under the bridge: pairing the inserted flux
(G-3's `fluxInsert`) under the Gibbs average multiplies the
averaged integrand, configuration by configuration, by the
inserted character at the inserted link — from G-3's
`fluxPairing_insert`. The electric face acts on the bridge pairing
through its own landed insertion law; nothing is re-proved. -/
theorem bridgePairing_insert (β : ℝ) (χ : G → ℝ) (F : Fin n → G → ℂ)
    (j : Fin n) (ψ : G → ℂ) :
    bridgePairing n β χ (fluxInsert F j ψ)
      = (∑ U : Fin n → G, (gibbsWeight β χ U : ℂ)
          * (fluxPairing F U * ψ (U j))) / (partitionSum n β χ : ℂ) := by
  unfold bridgePairing
  congr 1
  apply Finset.sum_congr rfl
  intro U _
  rw [fluxPairing_insert]

/-- **The paired object and its bridge, packaged:** at every `β`
the Gibbs weights of the pair's Wilson readout are positive, the
partition sum over the ensemble is positive, and the weights
normalize in partition-sum form; and at `β = 0` the bridge pairing
of the pair's two faces is the unweighted average of the electric
pairing over the ensemble — the costume test's named input, stated
here, with K-GAUGE-BRIDGE-COSTUME registered on the module face
and NOT discharged at this brick. Packaging only: no duality is
claimed. -/
theorem gaugeDualPair (β : ℝ) (P : GaugeDualPair G n) :
    (∀ U : Fin n → G, 0 < gibbsWeight β P.wilsonChi U) ∧
    0 < partitionSum n β P.wilsonChi ∧
    (∑ U : Fin n → G, gibbsWeight β P.wilsonChi U
      / partitionSum n β P.wilsonChi) = 1 ∧
    bridgePairing n 0 P.wilsonChi P.flux
      = (∑ U : Fin n → G, fluxPairing P.flux U)
        / (Fintype.card (Fin n → G) : ℂ) :=
  ⟨fun U => gibbsWeight_pos β P.wilsonChi U,
   partitionSum_pos β P.wilsonChi,
   gibbsWeight_normalized β P.wilsonChi,
   bridgePairing_zero P.wilsonChi P.flux⟩

end Ensemble

end ThetLogos.GaugeDualPairPin
