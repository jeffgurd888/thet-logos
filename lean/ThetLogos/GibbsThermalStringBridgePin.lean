import Mathlib
import ThetLogos.StringSeatPin
import ThetLogos.KMSBridge

/-!
# ThetLogos.GibbsThermalStringBridgePin — the Gibbs-based thermal string bridge pin (Brick GTSB-0, lane grade)

Commissioned by Zero, 2026-12-04 00:39 EST ("let's stand where
we are strong scope where we are weak and build the gibbs based
thermal string bridge"); priced in the scope of 2026-12-04
(`~/workspace/your_files/gibbs-thermal-string-bridge-scope-2026-12-04.md`,
§5). Lane-grade bank only; the census of record is not moved by
this pin.

**FINITE CORRESPONDENCE ONLY · `β` AN INPUT · DIAL-INELIGIBLE ·
NO CLAIM · WORKING LABEL — the name is Zero's · NOT TST CONTENT.**

## What this pin is

An interface pin, not a span (house subdivision pattern:
definitions + statement pins only, frozen names). The bridge it
freezes is the exact finite correspondence G1 ↔ G3 at the string
seat: the string seat's Gibbs distribution (`ModularVariance`,
G1 — the dialect every string seat already runs on) *is* the
diagonal of its bend-energy Gibbs state (`KMSBridge`, G3), with
the KMS-at-own-β consequence transported to the seat. Every
term of the frozen statement exists in the tree today; the span
itself (conjuncts (i)–(iii) at general `β`) is NOT discharged by
this pin — it is the priced content of follow-on bricks GTSB-1
and GTSB-2, neither fired nor guaranteed. The one theorem this
pin carries is the `β = 0` anchor: the one point where agreement
of the two ends is checkable by the seats' own landed values
before any span is attempted.

`β` is carried as an explicit hypothesis at every `β`, never
as a conclusion: in every Gibbs definition in the tree `β` is a
bare input, and no landed Gibbs observable separates `β` from
the energy scale it multiplies (K-MASSGIBBS-SPLIT, standing).
No temperature is derived or forced by anything in this pin.

Fences carried on the face (scope §3(c)/(d)): no ladder
language — this pin asserts no refinement, no successor, no
limit over the string family (Gate 2 is shut); no direction
content — no Gibbs object in the tree knows up, and this pin
explains no direction and no fall.

## The pre-registered kills, on the face (scope §4, verbatim)

- **K-GTSB-CHOSEN** — fires on any form of the bridge whose
  correspondence is assembled by hand-picked identifications:
  a chosen embedding or identification between the string
  configuration space and the lattice configuration space; a
  chosen identification of the finite chain with a continuum
  or TST string; or a `β′(β)`-style matching presented without
  a state-equality theorem (the `BlockingProjection` standing
  kill, imported by name). The §2 shape is immune by
  construction: both ends are functions of the seat's own
  `bendEnergy`.
- **K-GTSB-COSTUME** — fires if the landed module's content
  is definitional unfolding with no transported consequence:
  if (iii) of §2 fails to land as a KMS/flux-stationarity
  statement *about the string seat's own Gibbs distribution*
  that the seat did not already have, the bridge is a
  relabeling — notation changed, structure unchanged
  (Composition Rule, L15) — and retires by grade.
- **K-GTSB-CAP** (the grade-cap) — fires on any text — post,
  ledger, dossier, charter — that states the bridge beyond
  its landing grade: as continuum content, as a TST result,
  as carrying a derived or forced temperature, as explaining
  direction/the fall, or as moving any dial. The landing is
  capped, permanently, at: **exact finite correspondence,
  finite seats, `β` an input hypothesis, dial-ineligible,
  NO CLAIM.**
- **K-GTSB-LADDER** — fires on any restatement of the bridge
  over the string *family* toward a limit (per-length limits
  as `n → ∞` presented as the bridge's content, refinement
  language, successor language): that content belongs to
  Gate 2, which is shut, and borrowing its language for this
  bridge is the K-DIAL3-LAUNDER pattern at this seat.

Standing adjacent kills, unchanged and armed: K-TST-STRING
(the TST string object does not exist; this bridge does not
discharge it), K-MASSGIBBS-SPLIT, K-DIAL3-CHOSEN /
K-DIAL3-LAUNDER.

**Grade if landed:** lane-grade T1 definitions + one
elementary T1 theorem + a T5 frozen statement; the bridge
statement frozen and anchored at `β = 0`, its span expressly
not yet discharged. **Dials move 0 under every outcome.**
-/

namespace ThetLogos

variable {n k : ℕ}

/-- **The bend Hamiltonian** (declaration 1 of Brick GTSB-0):
the string seat's energy as an operator — the diagonal matrix
on the configuration type `Fin n → Fin (k + 1)` with entries
`(bendEnergy c : ℂ)`. Stands on `StringSeatPin.bendEnergy`
(census) + `Matrix.diagonal`. -/
noncomputable def bendHamiltonian :
    Matrix (Fin n → Fin (k + 1)) (Fin n → Fin (k + 1)) ℂ :=
  Matrix.diagonal (fun c => (StringSeatPin.bendEnergy c : ℂ))

/-- **The string Gibbs state** (declaration 2 of Brick
GTSB-0): the bridge's far-end object as one referent —
`KMSBridge.gibbsState bendHamiltonian β`, named at the string
seat. Stands on G3's `gibbsState` (census, T1/T2). -/
noncomputable def stringGibbsState (β : ℝ) :
    Matrix (Fin n → Fin (k + 1)) (Fin n → Fin (k + 1)) ℂ :=
  gibbsState bendHamiltonian β

/-- **The Gibbs-based thermal string bridge, frozen**
(declaration 3 of Brick GTSB-0): the scope §2 bridge
statement, in the Koide / D3-0 frozen-Prop shape. At every
`β` — with `β` a hypothesis, never a conclusion:

(i) the operator partition function agrees with the seat's
own: `gibbsZ bendHamiltonian β = partSum bendEnergy β`
(the real partition sum read in `ℂ`);
(ii) the operator Gibbs state is the seat's Gibbs
distribution, read as a diagonal state;
(iii) the transported consequence: the string seat's Gibbs
state, so read, satisfies the KMS identity at its own `β`
with respect to `bendHamiltonian` (`KMSCondition`, G3).

STATEMENT ONLY — not asserted, not proved, not enrolled.
Later discharge (GTSB-1, GTSB-2) is measured against this
text, not a paraphrase.

RE-PRICED 2026-12-04 (Zero's approval, after the first
firing's obstruction): the `bendHamiltonian` / `bendEnergy`
occurrences carry type ascriptions pinning the seat
parameters `{n k}` to the configuration type — the text as
first priced left them unsynthesizable, since the Prop's
body reached the seat only through those constants' own
implicits. The mathematical content is exactly the §5
statement; only the elaboration pin was added. -/
def gibbsThermalStringBridge : Prop :=
  ∀ β : ℝ,
    (gibbsZ
        (bendHamiltonian :
          Matrix (Fin n → Fin (k + 1)) (Fin n → Fin (k + 1)) ℂ) β
        = (ModularVariance.partSum
            (StringSeatPin.bendEnergy :
              (Fin n → Fin (k + 1)) → ℝ) β : ℂ)) ∧
    (gibbsState
        (bendHamiltonian :
          Matrix (Fin n → Fin (k + 1)) (Fin n → Fin (k + 1)) ℂ) β
        = Matrix.diagonal
            (fun c => (ModularVariance.gibbsProb
              (StringSeatPin.bendEnergy :
                (Fin n → Fin (k + 1)) → ℝ) β c : ℂ))) ∧
    KMSCondition (stringGibbsState β)
      (bendHamiltonian :
        Matrix (Fin n → Fin (k + 1)) (Fin n → Fin (k + 1)) ℂ) β

/-- **The `β = 0` anchor** (declaration 4 of Brick GTSB-0):
at the free point the two ends agree by the seats' own landed
values — `gibbsProb bendEnergy 0` is the uniform weight
(`StringSeatPin.gibbsProb_zero`, cited) and the operator side
is the maximally mixed state on the configuration space,
`gibbsState bendHamiltonian 0 = (card)⁻¹ • 1`. The one point
where agreement is checkable before any span is attempted
(the `BlockingProjection` anchor pattern). -/
theorem stringGibbs_anchor_zero :
    gibbsState bendHamiltonian 0
      = (Fintype.card (Fin n → Fin (k + 1)) : ℂ)⁻¹
          • (1 : Matrix (Fin n → Fin (k + 1)) (Fin n → Fin (k + 1)) ℂ) := by
  have hW : gibbsWeight
        (bendHamiltonian :
          Matrix (Fin n → Fin (k + 1)) (Fin n → Fin (k + 1)) ℂ) 0
      = (1 : Matrix (Fin n → Fin (k + 1)) (Fin n → Fin (k + 1)) ℂ) := by
    unfold gibbsWeight
    rw [show (-((0 : ℝ) : ℂ)) = 0 by simp, zero_smul, NormedSpace.exp_zero]
  have hZ : gibbsZ
        (bendHamiltonian :
          Matrix (Fin n → Fin (k + 1)) (Fin n → Fin (k + 1)) ℂ) 0
      = (Fintype.card (Fin n → Fin (k + 1)) : ℂ) := by
    unfold gibbsZ
    rw [hW, Matrix.trace_one]
  unfold gibbsState
  rw [hW, hZ]

end ThetLogos
