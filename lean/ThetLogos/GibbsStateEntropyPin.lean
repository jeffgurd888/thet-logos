import Mathlib.Tactic
import ThetLogos.FiniteEntropy
import ThetLogos.GibbsSpan
import ThetLogos.IdensityCoincidence
import ThetLogos.KMSBridge
import ThetLogos.ModularVariance

/-!
# ThetLogos.GibbsStateEntropyPin — the entropy of the operator Gibbs state at a diagonal seat (Brick ACME-1, lane grade)

Commissioned by Zero, 2026-12-07 (next-focus program item 2,
the ACME bridge; fired 2026-12-07 21:13 EST, "build and fire
all lanes"). Priced by the ACME bridge scope
(`~/workspace/your_files/acme-bridge-scope-2026-12-07.md`, §4,
Brick ACME-1). Lane-grade bank only; the census of record is
not moved by this pin.

**NO CLAIM · dials move 0 under every outcome (dials 1/4) ·
FINITE-SEAT CORRESPONDENCE ONLY.**

## What this brick is

ACME = **Active Cartan Modular Entropy** (Zero's ruling,
2026-12-07 20:43 EST); ACMD = Active **Cartesian** Modular
Dynamics. Cartan ≠ Cartesian — different words, different
referents, both stand.

The bridge's two ends were each proved and never joined: the
state weld (`GibbsSpan.gibbsState_diagonal` — the operator
Gibbs state at a diagonal Hamiltonian is the diagonal Gibbs
state of the weights) and the entropy identity
(`IdensityCoincidence.entropyW_gibbsProb_eq_beta_form` —
`S = β⟨E⟩ + log Z`, of the **weights**). No in-tree theorem
stated the entropy **of `gibbsState (diagonal E) β`** — of
the G3 object itself — in any form. This brick composes
them: the first in-tree theorem of the form "the entropy of
ACMD's Gibbs **state** is …" — ACME's quantity predicated of
ACMD's object, the minimal honest shape of the two programs
meeting.

## The fence disclosure (scope §1), on the face

This brick rests on `KMSBridge.gibbsState`, whose theorems
are **not registered in `lean/scripts/axiom-fence.txt`** (the
ledger 220 disclosure, by design): the KMS theorems are
kernel-checked at build like everything in the census; they
are not individually axiom-measured. The bridge's ends are
not symmetric in their paperwork, and this module does not
present them as if they were.

## The ceiling card (declaration 4, no theorem)

Diagonal seats only. The entropy is weight-form
(`FiniteEntropy.entropyW`) read on the state's diagonal —
**no density-form entropy `−Tr (ρ log ρ)` is defined or
implied** (none exists in the tree; it is registered as
MT-ACME-1 in the scope). Nothing is stated about any
non-diagonal Hamiltonian. This is a weld at the diagonal
seat, in the shadow where both ends already lived; it is
not a von Neumann entropy, not a general-state result, and
not the GTSB span (GTSB-1/GTSB-2 stay priced-not-fired under
their own scope).

## The pre-registered kills, on the face

- **K-ACME-DENSITY** — fires on any text citing this brick
  as a density-form / von Neumann entropy, or as entropy
  content at a non-diagonal seat.
- **K-ACME-COSTUME** — fires if the brick's surviving
  content collapses to restating `IdensityCoincidence`
  under a new name: the brick earns its name only because
  its statement is about `gibbsState`, the G3 object, which
  no in-tree theorem previously predicated an entropy of.
- Standing and governing: **K-ACME-TT** (no general
  Tomita–Takesaki content is claimed; the finite package of
  `AqftFiniteTT` is the finite special case only),
  **K-SL-PROOF-LAUNDER**, **K-MASSGIBBS-SPLIT** (no Gibbs
  observable separates `β` from the energy scale; no
  temperature is derived here).

**Grade if landed:** lane-grade T1 transport theorem over
census-grade parts. **Dials move 0; the census of record is
untouched until a parent integration.**
-/

namespace ThetLogos

section DiagonalGibbsSeat

variable {N : ℕ} [NeZero N]

/-- **The entropy of the operator Gibbs state at a diagonal
seat** (declaration 1 of Brick ACME-1): for energies
`E : Fin N → ℝ` and inverse temperature `β`, the tree's
weight-form entropy (`FiniteEntropy.entropyW`) of the
diagonal weights of the operator Gibbs state
`gibbsState (Matrix.diagonal E) β` — the entropy of the G3
state, read on its diagonal (the reading
`GibbsSpan.gibbsState_diagonal` licenses: those weights are
`gibbsProb E β`, declaration 2). Weight form only: no
density-form entropy is defined or implied. -/
noncomputable def gibbsStateEntropy (E : Fin N → ℝ) (β : ℝ) : ℝ :=
  entropyW (fun i => (gibbsState (Matrix.diagonal (fun j => (E j : ℂ))) β i i).re)

/-- **The diagonal weights of the operator Gibbs state are
the G1 Gibbs weights** (declaration 2 of Brick ACME-1,
Tier T1 — proved): at a diagonal seat, the `i`-th diagonal
entry of `gibbsState (diagonal E) β` is real and equals
`gibbsProb E β i` — the transport across
`GibbsSpan.gibbsState_diagonal` on which declaration 3
rides. -/
theorem gibbsState_diag_weights (E : Fin N → ℝ) (β : ℝ) (i : Fin N) :
    (gibbsState (Matrix.diagonal (fun j => (E j : ℂ))) β i i).re
      = ModularVariance.gibbsProb E β i := by
  have hZ : (0 : ℝ) < ∑ j, Real.exp (-(β * E j)) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hfac : Real.exp (-Real.log (∑ j, Real.exp (-(β * E j))))
      = (∑ j, Real.exp (-(β * E j)))⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hZ]
  rw [GibbsSpan.gibbsState_diagonal]
  simp only [diagState, Matrix.diagonal_apply_eq, Complex.ofReal_re]
  show Real.exp (-(β * E i + Real.log (∑ j, Real.exp (-(β * E j)))))
    = ModularVariance.gibbsProb E β i
  rw [ModularVariance.gibbsProb, ModularVariance.partSum,
    show -(β * E i + Real.log (∑ j, Real.exp (-(β * E j))))
        = -(β * E i) + -Real.log (∑ j, Real.exp (-(β * E j))) by ring,
    Real.exp_add, Real.exp_neg, hfac, div_eq_mul_inv]

/-- **The entropy of the operator Gibbs state, in β-form**
(declaration 3 of Brick ACME-1, Tier T1 — proved): the
entropy of ACMD's Gibbs **state** at a diagonal seat is
`β * meanEnergy E β + log (partSum E β)` — ACME's quantity
predicated of ACMD's object, by transport across
declaration 2 from
`IdensityCoincidence.entropyW_gibbsProb_eq_beta_form`. -/
theorem gibbsStateEntropy_eq (E : Fin N → ℝ) (β : ℝ) :
    gibbsStateEntropy E β
      = β * ModularVariance.meanEnergy E β
        + Real.log (ModularVariance.partSum E β) := by
  have hfun : (fun i => (gibbsState (Matrix.diagonal (fun j => (E j : ℂ))) β i i).re)
      = ModularVariance.gibbsProb E β :=
    funext (gibbsState_diag_weights E β)
  rw [gibbsStateEntropy, hfun]
  exact entropyW_gibbsProb_eq_beta_form E β

/-- **Ceiling card for Brick ACME-1** (declaration 4,
definition, no theorem): diagonal seats only; the entropy
is weight-form read on the state's diagonal; **no
density-form entropy is defined or implied** (registered
as MT-ACME-1); nothing is stated about any non-diagonal
Hamiltonian; the brick rests on `KMSBridge.gibbsState`,
whose theorems are unregistered in `axiom-fence.txt` by
the ledger 220 design. Citing this brick as a density-form
/ von Neumann entropy, or as entropy content at a
non-diagonal seat, fires **K-ACME-DENSITY**; a collapse to
a restatement of `IdensityCoincidence` fires
**K-ACME-COSTUME**. -/
def GibbsStateEntropyCeiling : Prop := True

end DiagonalGibbsSeat

end ThetLogos
