import Mathlib
import ThetLogos.GibbsSpan
import ThetLogos.KMSBridge
import ThetLogos.ResonanceSpectrum
import ThetLogos.ModularFlux
import ThetLogos.TernaryThermalDynamics

/-!
# ThetLogos.StationaryMovingPin — the stationary/moving distinction pin (Brick SM-0, lane grade)

Commissioned by Zero, 2026-12-04 01:36–01:37 EST: the fragment
"it's the distinction of stationary and moving movement loses
mass into magnetic heat and light", completed under his order
("complete it and Formalization of the claims") and scoped in
`~/workspace/your_files/stationary-moving-formalization-scope-2026-12-04.md`
(§5.1 prices this brick). Lane-grade bank only; the census of
record is not moved by this pin.

## The charter

The completion, as Zero ordered it, in its bounded reading:
the stationary state is the equilibrium — the Gibbs/KMS state,
stationary under its own flow, which does not change and does
not radiate and keeps what it has; the moving state is every
state off that seat, carrying energy above the ground state,
which it does not keep — relaxation pays the excess out
through the channels magnetic, heat, and light until only the
stationary share remains. "Mass" in the fragment carries the
scope's bounded reading (ii) (§4.4): at the diagonal seat, the
off-ground-line weight — the share of a diagonal state sitting
on modes with `lam i > 0`, whose decay under the ternary step
is exactly the trace formula of item 5 — with "does not keep"
meaning *trace*, paid to no channel. Reading (i) (the
`MassGibbsPin` energy-scale scalar, seen only through `β·m`,
K-MASSGIBBS-SPLIT armed) stands beside it; the strong reading
(relativistic mass / `E = mc²`, the scope's MT-5) is FRONTIER,
unclaimed, and is NOT a missing term this pin proposes to
fill.

**Assembly-grade, disclosed on the face:** every theorem in
this pin is a citation/folding of landed T1 content. The
pin's content is the folding — one citable card where the
distinction and the one proved loss stand together, in pinned
vocabulary — not new mathematics. The piecewise content
already stands at census grade.

## What the audit found, carried on the face

"Stationary" is THREE distinct notions in-tree, never unified
under one definition (K-SM-MERGE forbids merging them):
(A) KMS at its own β (imaginary-time identity);
(B) fixed by the real-time flow at all times;
(C) modular flux vanishes.
This pin's `stateStationary` pins meaning **B** for states, in
the Schrödinger picture. Meanings A and C are different
notions, named here so they are not imported unmarked.

The moving side exists in-tree as **rotation**: a coherence
across a nonzero gap rotates at the gap frequency and loses
nothing — every real-time dynamics in the corpus is unitary
conjugation, lossless by construction. The relaxation /
channel / balance claims of the completion are **ZERO** —
unstatable today, not merely unproved — because their subject
has no referent. The named remainders (this pin's R-list,
scope §4.3):

- **MT-1 (the channel):** a Kraus/Lindblad (or any CPTP)
  relaxation map at the operator seat, satisfying detailed
  balance w.r.t. `gibbsState K β`, with a proved convergence
  statement. Named unbuilt by `ThermalPreCompensation` R3.
- **MT-2 (the excess functional):** an energy-above-ground
  functional for general states at the operator seat, with a
  theorem tying it to motion or loss.
- **MT-3 (the recipients):** for each named channel (magnetic,
  heat, light), a proved coupling of a state's decrease to
  the channel's increase. For light, an emission referent at
  all — ZERO in-tree today.
- **MT-4 (the balance law):** any statement of the form
  (state's loss) = (sum over channels). Nothing in-tree has
  this shape, for any quantities.

The one proved loss is item 5: the ternary step's trace
contraction at the diagonal seat, exactly quantified, paid to
NO recipient — its own family's header fences it as the
gap-indexed Schur shadow of thermal damping.

## The pre-registered kills, on the face (scope §6, verbatim)

- **K-SM-CAP** (grade-cap): no statement or prose of this
  formalization as physical mass loss, `E = mc²` content,
  real-time radiation or emission, a continuum statement, a
  TST result, or a dial movement. Fires on the wording, in any
  venue, including summaries of this scope.
- **K-SM-CHANNEL**: any statement or prose routing a state's
  decrease "into" or "through" a named channel (magnetic,
  heat, light) without a proved coupling statement for that
  channel (MT-3). Fires in particular on any reading of the
  ternary step's trace loss as paid into a channel.
- **K-SM-LAUNDER**: the SM-0 card cited as proving relaxation,
  thermalization, or convergence to equilibrium. The card
  folds stationarity and rotation only; the trace-loss item
  is a formula at the diagonal shadow seat. A frozen name for
  absent content is the Composition Rule violation this kill
  guards.
- **K-SM-MERGE**: merging the three meanings of "stationary"
  (KMS / flow-fixed / flux-zero) into one unmarked word, or
  importing one seat's stationarity theorem into another
  seat's claim without its hypotheses.
- **K-SM-MASS**: reading any in-tree quantity (the ternary
  trace loss, the `MassGibbsPin` scalar, a mode energy) as
  physical mass, or separating `m` from `β·m` in prose that
  K-MASSGIBBS-SPLIT forbids in theorems. K-MASSGIBBS-SPLIT and
  K-MASSGIBBS-COSTUME remain armed on their own face and are
  inherited, not replaced.

**Grade if landed:** lane-grade T1 assembly (definitions +
theorems whose proofs are citations of census content) + the
T5 charter above. **Dials move 0 under every outcome.
NO CLAIM.**
-/

namespace ThetLogos

/-- **Stationary, meaning B** (declaration 1 of Brick SM-0):
a state `ρ` is stationary under the Hamiltonian `H` when the
built real-time density flow fixes it at all times,
`ρ ↦ U(t) ρ U(t)ᴴ` with `U(t) = exp(−itH)` (Schrödinger
picture). This pins meaning B of the header; meanings A (KMS
at own β) and C (flux vanishes) are different notions and are
NOT this def (K-SM-MERGE). Stands on `GibbsSpan.densityFlow`
(census). -/
def stateStationary {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (ρ : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ t : ℝ, GibbsSpan.densityFlow H t ρ = ρ

/-- **The Gibbs state is stationary** (declaration 2 of Brick
SM-0): for Hermitian `H`, the Gibbs state of `H` is fixed by
the density flow generated by `H` itself, at all times —
equilibrium does not evolve. One-line assembly of the census
theorem `GibbsSpan.gibbsState_densityFlow_stationary`. -/
theorem gibbsState_stateStationary {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian) (β : ℝ) :
    stateStationary H (gibbsState H β) := by
  intro t
  exact GibbsSpan.gibbsState_densityFlow_stationary hH β t

/-- **The distinction card** (declaration 3 of Brick SM-0):
the three landed conjuncts at the Gibbs/diagonal seats,
folded — (i) the Gibbs state is `stateStationary` (meaning B,
declaration 2); (ii) a matrix under a Gibbs clock's diagonal
flow is fixed at all times iff its entries vanish across
distinct `β·lam²` levels (`ResonanceSpectrum`'s
`gibbs_stationary_iff`, census); (iii) the thermal modular
flux vanishes (`ModularFlux.thermal_flux_vanishes`, census —
meaning C, carried as its own conjunct, not merged into
meaning B). Claims nothing beyond its conjuncts: no
relaxation, no convergence, no channel (K-SM-LAUNDER,
K-SM-CHANNEL). -/
theorem stationary_moving_distinction_card {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian) (β : ℝ)
    (lam : Fin N → ℝ) (logZ : ℝ) (a D : Matrix (Fin N) (Fin N) ℂ) :
    stateStationary H (gibbsState H β)
      ∧ ((∀ s : ℝ, diagFlow (gibbsDiagWeights β lam logZ) s a = a)
          ↔ ∀ i j, β * lam i ^ 2 ≠ β * lam j ^ 2 → a i j = 0)
      ∧ modularFlux ((β : ℂ) • D ^ 2) D = 0 :=
  ⟨gibbsState_stateStationary H hH β, gibbs_stationary_iff β lam logZ a,
    thermal_flux_vanishes D β⟩

/-- **Moving is rotation** (declaration 4 of Brick SM-0): a
coherence `A i j` across a nonzero gap (`lam i ≠ lam j`,
`A i j ≠ 0`) under the diagonal phase flow is multiplied by
exactly the gap-frequency phase `exp(−it·(lam i − lam j))`,
and `A` is not flow-fixed. This is the moving side's exact
in-tree content: rotation, not loss — the flow is unitary and
the entry's modulus never changes. Assembly of
`phaseFlow_apply` + `phaseFlow_apply_eq_iff` (census). -/
theorem moving_coherence_rotates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (A : Matrix ι ι ℂ) {i j : ι}
    (hgap : lam i ≠ lam j) (hA : A i j ≠ 0) (t : ℝ) :
    phaseFlow lam t A i j
        = Complex.exp (-(Complex.I * (t : ℂ) * ((lam i : ℂ) - (lam j : ℂ))))
          * A i j
      ∧ ¬ (∀ s : ℝ, phaseFlow lam s A = A) := by
  refine ⟨phaseFlow_apply lam t A i j, ?_⟩
  intro hfix
  have hentry : ∀ s : ℝ, phaseFlow lam s A i j = A i j :=
    fun s => by rw [hfix s]
  rw [phaseFlow_apply_eq_iff] at hentry
  rcases hentry with h | h
  · exact hgap h
  · exact hA h

/-- **The one proved loss, exactly** (declaration 5 of Brick
SM-0): for nonnegative rates `lam`, a state `w` (nonnegative,
`∑ i, w i = 1`) and `t ≥ 0`, the ternary step's trace is
`(trace (ternaryStep lam t (diagState w))).re
= 1 − ∑ i, (1 − exp(−2·t·lam i))·w i` — the loss is exactly
the off-ground-line share, damping-weighted. Stands on
`ternaryStep_trace_re` (census) plus the split
`1 = ∑ i, w i`. **Graded on its face: the loss is TRACE at
the diagonal Schur-shadow seat — not mass, not energy, paid
to no channel** (K-SM-CAP, K-SM-CHANNEL, K-SM-MASS). -/
theorem ternaryStep_trace_loss {N : ℕ} (lam : Fin N → ℝ) (w : Fin N → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (Matrix.trace (ternaryStep lam t (diagState w))).re
      = 1 - ∑ i, (1 - Real.exp (-2 * t * lam i)) * w i := by
  rw [ternaryStep_trace_re]
  have hsplit : ∑ i, (1 - Real.exp (-2 * t * lam i)) * w i
      = ∑ i, w i - ∑ i, Real.exp (-2 * t * lam i) * w i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [sub_mul, one_mul]
  rw [hsplit, hsum]
  ring

end ThetLogos
