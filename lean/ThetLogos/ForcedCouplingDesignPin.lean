import Mathlib.Tactic
import ThetLogos.ThermalChargePoisson
import ThetLogos.DialTwoRatioSeatPin
import ThetLogos.DialTwoAncestryPin
import ThetLogos.DialThreeForcingTargetPin

/-!
# ThetLogos.ForcedCouplingDesignPin — the forced-coupling design constraint (lane grade)

Commissioned by Zero, 2026-12-04 22:55 EST: "scope build and
run the gauntlet" — the one brick priced by the
application-direction scope
(`~/workspace/your_files/tst-application-design-scope-2026-12-04.md`,
§3). Lane-grade bank only; the census of record is not moved
by this brick. **NO CLAIM · dial-ineligible · dials 1/4.**
Working module name only — final naming is Zero's hand.

## Charter

DESIGN CONSTRAINT AT A FINITE SEAT · ASSEMBLY-GRADE — THE
PROOFS ARE CITATIONS OF CENSUS THEOREMS · DIAL-INELIGIBLE ·
**NOT A MATERIALS RESULT, NOT A PRINTING RESULT, NOT A SPACE
RESULT, NOT A MOLECULE RESULT.**

**Grade ceiling, verbatim on the face:** a finite-seat design
constraint — the Dial 2 gate-1 forcing, frozen in design
vocabulary, with weight-independence and the general-size
display isolated. The pin does not extend the forcing (the
forcing is census already), does not touch Dial 2's audit
register (D2-0..D2-6 stand exactly as they stood), moves no
dial, and selects no board track.

## What is here

The corpus's one proved "compute-before-you-build" result is
the forcing at the Dial 2 ratio seat: the two-source Poisson
seat `L_w φ = κ₁ • 𝟙 + κ₂ • δₛ` is solvable iff
`κ₁ * |V| + κ₂ = 0`, at every admissible weight field `w`
(`ratioSeat_solvable_iff_ratio_general_w`, census, cited
here — never re-proved, K-GHUNT-DUP). Read as a design law:
design a finite network (a vertex set `V`, conductance
weights `w`) carrying the two canonical channels (`𝟙`, `δₛ`)
with couplings `(κ₁, κ₂)`; the design admits a potential iff
its invariant `κ₁·|V| + κ₂` vanishes — and the answer is
independent of the weights chosen, so the seat's size and
the coupling pair are the constrained decisions and the
internal weights are free. This pin freezes that constraint
in a designer's variables (declaration 2), discharges it by
citation (3), isolates the weight-independence as a
standalone citable fact (4) and the general-size `Fin n`
display (5), and welds the design invariant to D3-0's frozen
`forcedScalingCoupling` by a proved identity (6), folded
into one card (7). Firing buys one citable card in pinned
design vocabulary, not new mathematics — assembly-grade,
disclosed.

## The inherited rider

The `δₛ` ancestry rider — the §2.2 atom ruling (the atoms of
the index set's subset lattice are seat structure), with its
reversion term (if Zero overrules it, `δₛ`'s `basisForced`
grade reverts to open and the seat's `forcedDerived` grade
falls with it) — is inherited from `DialTwoRegistryCard`
exactly as it stands. The pin cites the forcing, riders and
all, and introduces no ancestry claim of its own.

## The pre-registered kills, on the face

- **K-APP-WELD.** Fires on any text that cites a finite-seat
  theorem as a device, materials, manufacturing, propulsion,
  or spaceflight result. A theorem about a finite seat
  describes the seat.
- **K-APP-CAP.** Fires on any statement of this pin beyond
  its grade ceiling: as a materials result, a printing
  result, a space result, or a molecule result; as moving
  or feeding any dial; or with the design constraint quoted
  detached from its seat (finite vertex set, the two
  canonical channels `𝟙`/`δₛ`, the Poisson operator,
  admissible weights).
- **K-APP-COSTUME.** Fires if the landed pin's content is
  the census iff wearing design vocabulary: if declarations
  4–6 (weight-independence isolated, the general-`n`
  display, the `forcedScaling` identity) are struck, or land
  as pure restatements with the isolations doing no work,
  the pin is a relabeling and retires by grade.
- **K-APP-TRACK.** Fires on any presentation of this pin as
  selecting, building, or advancing either track of the
  2026-12-03 breakthrough board (the spectral-diag pilot;
  the forced-dynamics design tool). The board is unselected
  by Zero; this brick is the design tool's mathematical
  precondition, not the tool, and not a step of the pilot.
-/

namespace ThetLogos

/-- **Declaration 1 — the design invariant.** The κ-product
in constraint form: `designInvariant n κ₁ κ₂ = n * κ₁ + κ₂`.
A design (seat of size `n`, couplings `(κ₁, κ₂)`) is
admissible iff its invariant vanishes. -/
def designInvariant (n : ℕ) (κ₁ κ₂ : ℝ) : ℝ :=
  (n : ℝ) * κ₁ + κ₂

/-- **Declaration 2 — the frozen design constraint.** For
every finite seat `V`, every admissible weight field `w`
(symmetric, nonnegative, strictly positive off the
diagonal), every site `s`, and every coupling pair
`(κ₁, κ₂)`: the seat's field equation has a potential iff
the design invariant vanishes. The design variables are the
quantified front of the statement; that is the pin's whole
design content, worn openly. -/
def forcedCouplingDesignConstraint : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (w : V → V → ℝ),
    (∀ i j, w i j = w j i) → (∀ i j, 0 ≤ w i j) →
    (∀ i j, i ≠ j → 0 < w i j) →
    ∀ (s : V) (κ₁ κ₂ : ℝ),
      (∃ φ, laplacianOp w φ = κ₁ • ratioSeatRho1 + κ₂ • ratioSeatRho2 s)
        ↔ designInvariant (Fintype.card V) κ₁ κ₂ = 0

/-- **Declaration 3 — the anchor.** The frozen constraint
holds: the census weight-independence iff
(`ratioSeat_solvable_iff_ratio_general_w`,
`DialTwoAncestryPin`) at each `(V, w, s)`, cited, never
re-proved (K-GHUNT-DUP), with declaration 1 unfolded. -/
theorem forcedCouplingDesignConstraint_holds :
    forcedCouplingDesignConstraint := by
  intro V _ _ w hw hw0 hpos s κ₁ κ₂
  have hdi : designInvariant (Fintype.card V) κ₁ κ₂
      = κ₁ * (Fintype.card V : ℝ) + κ₂ := by
    unfold designInvariant
    ring
  rw [hdi]
  exact ratioSeat_solvable_iff_ratio_general_w s κ₁ κ₂ w hw hw0 hpos

/-- **Declaration 4 — weight-independence, isolated.** For
two admissible weight fields `w₁ w₂` on the same seat,
admissibility of `(κ₁, κ₂)` at `w₁` holds iff at `w₂`:
**the constraint does not see the design's weights.**
Corollary of the anchor at both weights — the
compute-before-you-build content, isolated as a standalone
citable fact. -/
theorem designConstraint_weight_independent (V : Type*) [Fintype V]
    [DecidableEq V] (w₁ w₂ : V → V → ℝ)
    (hw₁ : ∀ i j, w₁ i j = w₁ j i) (hw0₁ : ∀ i j, 0 ≤ w₁ i j)
    (hpos₁ : ∀ i j, i ≠ j → 0 < w₁ i j)
    (hw₂ : ∀ i j, w₂ i j = w₂ j i) (hw0₂ : ∀ i j, 0 ≤ w₂ i j)
    (hpos₂ : ∀ i j, i ≠ j → 0 < w₂ i j)
    (s : V) (κ₁ κ₂ : ℝ) :
    (∃ φ, laplacianOp w₁ φ = κ₁ • ratioSeatRho1 + κ₂ • ratioSeatRho2 s)
      ↔ (∃ φ, laplacianOp w₂ φ = κ₁ • ratioSeatRho1 + κ₂ • ratioSeatRho2 s) := by
  have h1 := forcedCouplingDesignConstraint_holds V w₁ hw₁ hw0₁ hpos₁ s κ₁ κ₂
  have h2 := forcedCouplingDesignConstraint_holds V w₂ hw₂ hw0₂ hpos₂ s κ₁ κ₂
  exact h1.trans h2.symm

/-- **Declaration 5 — the `Fin n` display.** At the seat
`Fin n` with unit weights (`ratioSeatW`), admissibility iff
`κ₁ * (n : ℝ) + κ₂ = 0`, with `n` a plain natural: the
designer's display form, generalizing A-2b's `Fin 3` display
(`ratioSeat_mover_form_fin3`) to every size. Proof: the
anchor at `Fin n` + `Fintype.card (Fin n) = n`; the unit
weights' admissibility side conditions are discharged in
A-1's inline pattern, cited from
`DialTwoRatioSeatPin`'s proofs. -/
theorem designConstraint_fin_display (n : ℕ) (κ₁ κ₂ : ℝ) (s : Fin n) :
    (∃ φ, laplacianOp ratioSeatW φ = κ₁ • ratioSeatRho1 + κ₂ • ratioSeatRho2 s)
      ↔ κ₁ * (n : ℝ) + κ₂ = 0 := by
  have hw : ∀ i j : Fin n, ratioSeatW i j = ratioSeatW j i := by
    intro i j
    by_cases h : i = j
    · rw [h]
    · have h' : ¬ j = i := fun hj => h hj.symm
      simp [ratioSeatW, h, h']
  have hw0 : ∀ i j : Fin n, 0 ≤ ratioSeatW i j := by
    intro i j
    by_cases h : i = j <;> simp [ratioSeatW, h]
  have hpos : ∀ i j : Fin n, i ≠ j → 0 < ratioSeatW i j := by
    intro i j hij
    simp [ratioSeatW, hij]
  have h := forcedCouplingDesignConstraint_holds (Fin n) ratioSeatW hw hw0
    hpos s κ₁ κ₂
  have hdi : designInvariant (Fintype.card (Fin n)) κ₁ κ₂
      = κ₁ * (n : ℝ) + κ₂ := by
    unfold designInvariant
    rw [Fintype.card_fin]
    ring
  rwa [hdi] at h

/-- **Declaration 6 — the vocabulary weld.** The design
invariant **is** D3-0's frozen rescaled coupling plus `κ₂`,
proved as an identity: the design vocabulary and the
forcing-target vocabulary speak the same product by theorem,
not by assumption. (Definitional after unfolding both
definitions; stated so the identity is a citable fact, and
so no future text can drift the two apart.) -/
theorem designInvariant_eq_forcedScaling (n : ℕ) (κ₁ κ₂ : ℝ) :
    designInvariant n κ₁ κ₂ = forcedScalingCoupling n κ₁ + κ₂ := by
  unfold designInvariant forcedScalingCoupling
  ring

/-- **Declaration 7 — the folded card.** The constraint
holds ∧ it is weight-independent ∧ its `Fin n` display
holds, as one citable conjunction, in the house card
pattern. -/
theorem forced_coupling_design_card :
    forcedCouplingDesignConstraint
    ∧ (∀ (V : Type*) [Fintype V] [DecidableEq V] (w₁ w₂ : V → V → ℝ),
        (∀ i j, w₁ i j = w₁ j i) → (∀ i j, 0 ≤ w₁ i j) →
        (∀ i j, i ≠ j → 0 < w₁ i j) →
        (∀ i j, w₂ i j = w₂ j i) → (∀ i j, 0 ≤ w₂ i j) →
        (∀ i j, i ≠ j → 0 < w₂ i j) →
        ∀ (s : V) (κ₁ κ₂ : ℝ),
          (∃ φ, laplacianOp w₁ φ = κ₁ • ratioSeatRho1 + κ₂ • ratioSeatRho2 s)
            ↔ (∃ φ, laplacianOp w₂ φ
              = κ₁ • ratioSeatRho1 + κ₂ • ratioSeatRho2 s))
    ∧ (∀ (n : ℕ) (κ₁ κ₂ : ℝ) (s : Fin n),
        (∃ φ, laplacianOp ratioSeatW φ
          = κ₁ • ratioSeatRho1 + κ₂ • ratioSeatRho2 s)
          ↔ κ₁ * (n : ℝ) + κ₂ = 0) :=
  ⟨forcedCouplingDesignConstraint_holds,
   designConstraint_weight_independent,
   designConstraint_fin_display⟩

end ThetLogos
