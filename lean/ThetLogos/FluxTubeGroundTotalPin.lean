import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import ThetLogos.AethericPairingSeatPin
import ThetLogos.FluxTubeLinearSeatPin

/-!
# FluxTubeGroundTotalPin — the sum past the anchor, computed (Seat F3)

**Lane grade only — built in an isolated worktree, not integrated, not
pushed, not in any census. NO CLAIM. Dials 1/4, moved 0.**

Scope of record: `seeing-scope-flux-tube-thermal-strings-2026-12-19.md`
§4, Seat F3. Prep audit: `flux-queue-prep/F3-audit.md` (stands-on,
exact lemma names, the boundary-flow derivation, collision check).
Stands on, cited at lane grade: the F1 module
`ThetLogos.FluxTubeLinearSeatPin` (banked at lane grade; copied
byte-identical into this worktree — see the build-state note for the
sha256), and ledger 449 (`AethericPairingSeatPin`) in master.

## Chair defaults carried on this face (Zero unruled; board Part 2)

* **B-1 — the anchor is GIVEN DATA at the seat, anchor unnamed.**
  Every statement is stated for a given anchor `a : Fin n`. The
  anchor is NOT identified as an endpoint of the tube, a zero-sector
  site of a state, or a shared ground datum carried beside the seat;
  none of those readings is decided here. "Past the anchor" is the
  ordered tail of the chain — the links with index `> a` — as priced.
* **B-8 — the neutral name is kept.** The computed total is named
  `pastAnchorTotal`. It is NOT named mass, and the total is not
  identified with mass anywhere in this module. **K-TST-MATTER
  stays armed and untouched on this face.**

## The seat

Carrier: F1's ordered links `Fin n` (the anchor priced here is a
*link* position, `a : Fin n` — the scope's priced F3 form; a
site-anchor variant would be a different cut and is not this seat).
Field: `E : Fin n → ℚ` on the links. Dynamics: ledger 449's
`acmdStep` at `ι := Fin n` — the instances `Fintype (Fin n)` and
`DecidableEq (Fin n)` make 449's general finite-type flow apply on
the nose (audit §1).

The total past the anchor is a **displayed sum**, in the tree's own
sum grammar — computed, never declared:

  `pastAnchorTotal E a = ∑ i ∈ {i | a < i}, E i`

## What this brick proves (signatures below)

1. **Decomposition.** The whole total splits at the anchor:
   `∑ i, E i = (∑ i ≤ a, E i) + pastAnchorTotal E a`.
   (One `Finset.filter_congr` step — `not_lt` — from
   `Finset.sum_filter_add_sum_filter_not` at `p := (a < ·)`; audit §3.)
2. **Boundary-flow price.** Under one ACMD step `E' = acmdStep E F`,
   the past-anchor total changes by exactly the net flow across the
   anchor cut: inflow (at-or-before → past) minus outflow (past →
   at-or-before), both sums written out in the signature. The
   internal block (both indices past the anchor) cancels by
   `Finset.sum_comm`; audit §4 derives the exact RHS.
   NOTE, on the face: 449's flow is signed `ℚ`; "inflow"/"outflow"
   name the *directions* across the cut, not signs — each cross sum
   may be negative, and the identity is exact either way.
3. **No-crossing conservation.** If both cross sums are zero, the
   past-anchor total is invariant under the step. (Audit §5.1: the
   sum form is the exact hypothesis conjunct 2 consumes; the
   stronger pointwise form — every cross flow entry zero — implies
   it, and is not substituted for it here.)

No `n ≥ 1` hypothesis appears anywhere: at `a` = the last link the
past-anchor sum is `0`, and for `n = 0` every statement is vacuous
in `a`. Adding such a hypothesis would narrow the priced statement
(audit §5.4).

## Must NOT decide

* That `pastAnchorTotal` **is** mass. The ground-anchor seeing
  (2026-11-29) proposes that meaning for B0's mass slot; this seat
  computes a ground-relative total and prices its motion, nothing
  more. **K-TST-MATTER stays armed and untouched.**
* One shared ground vs per-tube anchor (single-tube seat only).
* The anchor's identity (chair default B-1, above).
* Any physical tension, value, unit, or QCD reading. Finite seat only.

## Pre-registered kills — verdicts on this build

* **K-FT-ANCHOR-DECLARED** — DOES NOT FIRE: the past-anchor total is
  a bare `def` whose body is the displayed filtered sum; there is
  no structure in this module and the total is introduced as no
  value of anything else.
* **K-FT-ANCHOR-DRIFT** — DOES NOT FIRE: conjunct 2's boundary term
  is carried in full in the signature, and conservation of the
  past-anchor total is claimed only under conjunct 3's no-crossing
  hypotheses, never in general.
* **K-TST-MATTER** — armed, untouched (see Must NOT decide).
* **K-AE2 (renaming)** — DOES NOT FIRE: conjunct 2's boundary-flow
  identity is new content beyond ledger 449's whole-total
  conservation (`aeTotal_acmdStep`); this module does not restate
  the whole-total fact as its content.

## Stands on

Ledger 449 (`AethericPairingSeatPin`: `aeTotal`, `aeTotal_eq_sum`,
`acmdStep`, `acmdStep_apply`, `aeTotal_acmdStep`) at `ι := Fin n`;
F1's ordered carrier (links `Fin n`), cited at lane grade; Mathlib's
big-operator API as named in the audit
(`Finset.sum_filter_add_sum_filter_not`, `Finset.filter_congr`,
`Finset.sum_comm`, `Finset.sum_sub_distrib`,
`Finset.sum_add_distrib`). The ground-anchor seeing is T5 source,
cited here, never used as a hypothesis.
-/

namespace ThetLogos

open Finset

/-- **The sum past the anchor, computed.** The sum of the field `E`
over the links strictly past the given anchor `a`, as a displayed
filtered sum in the tree's own sum grammar — a bare definition,
carrying no structure and no interpretation. Neutral name kept by
chair default B-8; the anchor is given data by chair default B-1
(its identity is not decided here). -/
def pastAnchorTotal {n : ℕ} (E : Fin n → ℚ) (a : Fin n) : ℚ :=
  ∑ i ∈ Finset.filter (a < ·) Finset.univ, E i

/-- **Conjunct 1 — Decomposition (computed, never declared).**
The whole total splits at the anchor into the at-and-before sum
(written as a displayed filtered sum; it gets no name of its own)
plus the past-anchor total. -/
theorem sum_eq_sum_le_add_pastAnchorTotal {n : ℕ} (E : Fin n → ℚ) (a : Fin n) :
    (∑ i, E i)
      = (∑ i ∈ Finset.filter (· ≤ a) Finset.univ, E i) + pastAnchorTotal E a := by
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => a < i) E
  have hfilter : Finset.filter (fun i => ¬ a < i) Finset.univ
      = Finset.filter (· ≤ a) Finset.univ := by
    apply Finset.filter_congr
    intro x _
    simp only [not_lt]
  rw [hfilter] at h
  unfold pastAnchorTotal
  rw [← h, add_comm]

/-- **Conjunct 2 — Boundary-flow price.** One ACMD step (ledger
449's flow form, at `ι := Fin n`) changes the past-anchor total by
exactly the net flow across the anchor cut: the inflow — flow from
at-or-before the anchor into past it — minus the outflow — flow
from past the anchor back to at-or-before it. Both cross sums are
written out in full. Signed-flow note: the two terms name
directions across the cut, not signs. -/
theorem pastAnchorTotal_acmdStep_sub {n : ℕ} (E : Fin n → ℚ)
    (F : Fin n → Fin n → ℚ) (a : Fin n) :
    pastAnchorTotal (acmdStep E F) a - pastAnchorTotal E a
      = (∑ i ∈ Finset.filter (· ≤ a) Finset.univ,
          ∑ j ∈ Finset.filter (a < ·) Finset.univ, F i j)
        - (∑ j ∈ Finset.filter (a < ·) Finset.univ,
            ∑ i ∈ Finset.filter (· ≤ a) Finset.univ, F j i) := by
  -- Split of any sum over the links at the anchor cut.
  have hsplit : ∀ G : Fin n → ℚ, (∑ i, G i)
      = (∑ i ∈ Finset.filter (· ≤ a) Finset.univ, G i)
        + (∑ i ∈ Finset.filter (a < ·) Finset.univ, G i) := by
    intro G
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => a < i) G
    have hfilter : Finset.filter (fun i => ¬ a < i) Finset.univ
        = Finset.filter (· ≤ a) Finset.univ := by
      apply Finset.filter_congr
      intro x _
      simp only [not_lt]
    rw [hfilter] at h
    rw [← h, add_comm]
  -- The past-anchor difference is the sum of the pointwise step differences.
  have key : pastAnchorTotal (acmdStep E F) a - pastAnchorTotal E a
      = ∑ j ∈ Finset.filter (a < ·) Finset.univ,
          (- ∑ i, F j i + ∑ i, F i j) := by
    unfold pastAnchorTotal
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [acmdStep_apply]
    ring
  rw [key]
  -- Split each inner sum at the cut, pointwise.
  have hexpand : (∑ j ∈ Finset.filter (a < ·) Finset.univ,
        (- ∑ i, F j i + ∑ i, F i j))
      = ∑ j ∈ Finset.filter (a < ·) Finset.univ,
          ((- ∑ i ∈ Finset.filter (· ≤ a) Finset.univ, F j i
            - ∑ i ∈ Finset.filter (a < ·) Finset.univ, F j i)
          + ((∑ i ∈ Finset.filter (· ≤ a) Finset.univ, F i j)
            + (∑ i ∈ Finset.filter (a < ·) Finset.univ, F i j))) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hsplit (F j), hsplit (fun i => F i j)]
    ring
  rw [hexpand]
  -- Distribute the outer sum over the pointwise sum.
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
  -- The inflow block, summed in the other order.
  have hin : (∑ j ∈ Finset.filter (a < ·) Finset.univ,
        ∑ i ∈ Finset.filter (· ≤ a) Finset.univ, F i j)
      = (∑ i ∈ Finset.filter (· ≤ a) Finset.univ,
          ∑ j ∈ Finset.filter (a < ·) Finset.univ, F i j) :=
    Finset.sum_comm
  -- The internal block (both indices past the anchor) cancels:
  -- its two orientations agree by swapping the summation order.
  have hint : (∑ j ∈ Finset.filter (a < ·) Finset.univ,
        ∑ i ∈ Finset.filter (a < ·) Finset.univ, F i j)
      = (∑ j ∈ Finset.filter (a < ·) Finset.univ,
          ∑ i ∈ Finset.filter (a < ·) Finset.univ, F j i) :=
    Finset.sum_comm
  rw [hin, hint]
  ring

/-- **Conjunct 3 — No-crossing conservation.** If the flow across
the anchor cut vanishes in both directions — both cross sums of
conjunct 2 are zero — the past-anchor total is invariant under the
step. This is the ONLY conservation this seat claims for the
past-anchor total (K-FT-ANCHOR-DRIFT): in general the total moves,
by exactly conjunct 2's boundary term. -/
theorem pastAnchorTotal_acmdStep_of_cross_sums_eq_zero {n : ℕ} (E : Fin n → ℚ)
    (F : Fin n → Fin n → ℚ) (a : Fin n)
    (hIn : (∑ i ∈ Finset.filter (· ≤ a) Finset.univ,
        ∑ j ∈ Finset.filter (a < ·) Finset.univ, F i j) = 0)
    (hOut : (∑ j ∈ Finset.filter (a < ·) Finset.univ,
        ∑ i ∈ Finset.filter (· ≤ a) Finset.univ, F j i) = 0) :
    pastAnchorTotal (acmdStep E F) a = pastAnchorTotal E a := by
  have h := pastAnchorTotal_acmdStep_sub E F a
  rw [hIn, hOut] at h
  linarith

/-- **The seat, assembled.** The decomposition of the whole total
at the anchor; the exact boundary-flow price of the past-anchor
total under one ACMD step; and its conservation exactly under the
no-crossing hypotheses. Nothing more is claimed: no mass
identification (K-TST-MATTER armed), no shared-ground decision, no
anchor identity. -/
theorem fluxTubeGroundTotal_verdict {n : ℕ} (E : Fin n → ℚ)
    (F : Fin n → Fin n → ℚ) (a : Fin n) :
    (∑ i, E i)
        = (∑ i ∈ Finset.filter (· ≤ a) Finset.univ, E i) + pastAnchorTotal E a
      ∧ pastAnchorTotal (acmdStep E F) a - pastAnchorTotal E a
          = (∑ i ∈ Finset.filter (· ≤ a) Finset.univ,
              ∑ j ∈ Finset.filter (a < ·) Finset.univ, F i j)
            - (∑ j ∈ Finset.filter (a < ·) Finset.univ,
                ∑ i ∈ Finset.filter (· ≤ a) Finset.univ, F j i)
      ∧ ((∑ i ∈ Finset.filter (· ≤ a) Finset.univ,
              ∑ j ∈ Finset.filter (a < ·) Finset.univ, F i j) = 0
          → (∑ j ∈ Finset.filter (a < ·) Finset.univ,
              ∑ i ∈ Finset.filter (· ≤ a) Finset.univ, F j i) = 0
          → pastAnchorTotal (acmdStep E F) a = pastAnchorTotal E a) := by
  exact ⟨sum_eq_sum_le_add_pastAnchorTotal E a,
    pastAnchorTotal_acmdStep_sub E F a,
    fun hIn hOut => pastAnchorTotal_acmdStep_of_cross_sums_eq_zero E F a hIn hOut⟩

end ThetLogos
