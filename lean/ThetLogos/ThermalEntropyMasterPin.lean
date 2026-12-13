import Mathlib.Tactic
import ThetLogos.FiniteEntropy
import ThetLogos.EntropyProductionPin
import ThetLogos.ModularVariance

/-!
# ThetLogos.ThermalEntropyMasterPin — TST thermal-entropy master pin (lane-grade)

Scope: `scope-thermal-entropy-master-law-2026-12-13.md` (§9, one
small brick, ≤10 declarations), fired on Zero's word 2026-12-13
("back to formalizing Thermal String Theory"), with his ruling
same day on the face: **the adjoint pair is the author; entropy
is the bookkeeper of separation, not its author.**

**Grade: finite identities/countermodels T1 at the weight-form
seat; master-law statement pin T5 doctrine, STATEMENT ONLY.
NO CLAIM · dials 1/4, move 0.** Integrated at census
grade 2026-12-13, ledger 267.

## Standing law (not negotiable inside this brick)

- Root fence (2026-11-26): the adjoint pair
  (generation ⇄ identity) is the corpus's single primitive and
  the author of separation. Entropy does not displace it
  (K-TEM-ROOT). "Entropy as primitive" means at most primitive
  of the thermodynamic layer, operative statement σ ≥ 0, per
  the Second-Law Layer Ruling (2026-12-06).
- Naive law DEAD (decl 3): σ > 0 with separation destroyed by
  mixing. Unconstrained entropy maximization homogenizes.
- H, β, Q, μ and every constraint are named DATA in every
  statement, never derived here (Doors 1–5; K-TEM-SMUGGLE).
  K_ρ's diagonal shadow IS βH + log Z (decl 4; K-TEM-LAUNDER).
  β and the energy scale are not separately determined by the
  state (decl 5, gauge; K-MASSGIBBS-SPLIT stands).
- Weight-form entropy only; density-form −Tr(ρ log ρ) is
  MT-ACME-1, gated. Inertia/gravity T5/frontier, unpriced;
  fall primitive unspent; Dial 2 untouched (K-TEM-DIAL).
- Missing terms registered, not assumed: MT-TEM-1
  (constraint-generating dynamics from base data — the adjoint
  pair producing a μ ≠ 0 seat, output not input), MT-TEM-2
  (β-gauge breaking), MT-ACME-2 (realizable process class;
  σ ≥ 0 is false over the bare `GibbsProcess` interface, SL-1).

## Duplicate check (tree, 2026-12-13, per scope §9)

`chargeContrast`, `ThermalEntropyMaster`, `neg_log_gibbsProb`,
`gibbsProb_gauge`, `mixing_naive`: zero hits before this file.
`entropyW_le_log_card`, `entropyW_comp_perm`,
`entropyW_eq_zero_of_isBasisWeight`, `entropyProduction`
reused, not rebuilt.
-/

namespace ThetLogos

/-- **Charge contrast** (decl 1, definition): the chosen axis,
named as data (Door 4). Entropy is a scalar with no sign; a
signed separation needs this axis supplied, never derived
from entropy. -/
def chargeContrast (p : Fin 2 → ℝ) : ℝ := p 0 - p 1

/-- **Homogeneous maximum** (decl 2): Fin 2 weight entropy is
at most `log 2`, the uniform (contrast-zero) value. The
unconstrained maximum does not separate. Tier T1. -/
theorem entropyW_fin2_le_log_two {p : Fin 2 → ℝ}
    (hp : IsProbWeight p) : entropyW p ≤ Real.log 2 := by
  have h := entropyW_le_log_card hp
  simpa using h

/-- **F1 mixing countermodel — the naive law refuted in-tree**
(decl 3): an isolated process with strictly positive entropy
production whose charge contrast falls from `1` to `0`.
"Entropy increases ⇒ separation" is false (K-TEM-NAIVE).
Pure weight `(1, 0)` mixes to uniform `(1/2, 1/2)`. Tier T1. -/
theorem mixing_naive_law_countermodel :
    ∃ P : GibbsProcess (Fin 2), IsIsolatedProcess P
      ∧ 0 < entropyProduction P
      ∧ chargeContrast P.initial ≠ 0
      ∧ chargeContrast P.final = 0 := by
  let p0 : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
  let p1 : Fin 2 → ℝ := fun _ => 1 / 2
  have hbasis : IsBasisWeight p0 0 := fun i => rfl
  have hp0 : IsProbWeight p0 := hbasis.isProbWeight
  have hp1 : IsProbWeight p1 := by
    constructor
    · intro i; norm_num [p1]
    · simp [p1]
  refine ⟨⟨p0, p1, 0, hp0, hp1⟩, rfl, ?_, ?_, ?_⟩
  · have hS0 : entropyW p0 = 0 :=
      entropyW_eq_zero_of_isBasisWeight hbasis
    have hS1 : entropyW p1 = Real.log 2 := by
      have h := (entropyW_eq_log_card_iff hp1).mpr (fun i => by
        simp [p1])
      simpa using h
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [entropyProduction, hS0, hS1]
    linarith
  · simp [chargeContrast, p0]
  · simp [chargeContrast, p1]

/-- **K_ρ diagonal shadow** (decl 4): at a Gibbs seat,
`−log pᵢ = β·E i + log Z` pointwise. K_ρ there IS
`βH + (log Z)·I`; Φ and C_{ρ,D} inherit β (C inherits β²).
Readout, not derivation (Door 3; K-TEM-LAUNDER). Tier T1. -/
theorem neg_log_gibbsProb {ι : Type*} [Fintype ι] [Nonempty ι]
    (E : ι → ℝ) (β : ℝ) (i : ι) :
    -Real.log (ModularVariance.gibbsProb E β i)
      = β * E i + Real.log (ModularVariance.partSum E β) := by
  unfold ModularVariance.gibbsProb
  rw [Real.log_div (Real.exp_ne_zero _)
    (ModularVariance.partSum_ne_zero E β), Real.log_exp]
  ring

/-- **F2 gauge identity** (decl 5): `(β, E)` and `(2β, E/2)`
give identical Gibbs weights. Entropy/state data determine
`βH`, never β or H separately (Door 2; K-MASSGIBBS-SPLIT).
Tier T1. -/
theorem gibbsProb_gauge {ι : Type*} [Fintype ι] [Nonempty ι]
    (E : ι → ℝ) (β : ℝ) (i : ι) :
    ModularVariance.gibbsProb (fun j => E j / 2) (2 * β) i
      = ModularVariance.gibbsProb E β i := by
  unfold ModularVariance.gibbsProb ModularVariance.partSum
  congr 1
  · congr 1; ring
  · apply Finset.sum_congr rfl
    intro j _
    congr 1; ring

/-- **F3 charge-conjugation symmetry** (decl 6): entropy is
invariant and contrast negated under swapping the ± seats.
Entropy alone cannot prefer `+` over `−` (Door 4). Tier T1. -/
theorem entropy_contrast_swap (p : Fin 2 → ℝ) :
    entropyW (fun i => p (Equiv.swap 0 1 i)) = entropyW p
      ∧ chargeContrast (fun i => p (Equiv.swap 0 1 i))
        = -chargeContrast p := by
  refine ⟨entropyW_comp_perm p (Equiv.swap 0 1), ?_⟩
  simp [chargeContrast]

/-- **Constraint removed, separation removed** (decl 7): at
`β = 0` the Gibbs seat is homogeneous, contrast `0`. The
μ ≠ 0 regime is paid for by the constraint; entropy does
not supply it. Tier T1. -/
theorem chargeContrast_gibbsProb_zero (E : Fin 2 → ℝ) :
    chargeContrast (ModularVariance.gibbsProb E 0) = 0 := by
  simp [chargeContrast, ModularVariance.gibbsProb,
    ModularVariance.partSum, Fin.sum_univ_two]

/-- **Variational seat, finite form** (decl 8): for named
data `H, Q, β, μ` there is a probability weight with
`−log pᵢ = β·H i + μ·Q i + log Z` — the generalized Gibbs
form, multipliers determined BY the named constraints, not
by entropy. Conditional identity only; generating the
constraint from base data is MT-TEM-1, open. Tier T1. -/
theorem generalized_gibbs_seat {ι : Type*} [Fintype ι]
    [Nonempty ι] (H Q : ι → ℝ) (β μ : ℝ) :
    ∃ p : ι → ℝ, IsProbWeight p ∧ ∀ i,
      -Real.log (p i) = β * H i + μ * Q i
        + Real.log (ModularVariance.partSum
            (fun j => β * H j + μ * Q j) 1) := by
  refine ⟨ModularVariance.gibbsProb (fun j => β * H j + μ * Q j) 1,
    ⟨fun i => (ModularVariance.gibbsProb_pos _ _ i).le,
      ModularVariance.sum_gibbsProb _ _⟩, fun i => ?_⟩
  have h := neg_log_gibbsProb (fun j => β * H j + μ * Q j) 1 i
  simpa using h

/-- **Master-law statement pin** (decl 9, frozen Prop):
conditional form §4.2 with every hypothesis named — H, Q,
β, μ as data, realizable process class as data with σ ≥ 0
hypothesized on it (MT-ACME-2), conclusion the generalized
Gibbs seat. STATEMENT ONLY — not asserted, not enrolled.
The adjoint pair is the author; this pin prices separation,
it does not author it. T5 doctrine seat. -/
def ThermalEntropyMasterLawStatement : Prop :=
  ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (H Q : ι → ℝ)
    (β μ : ℝ) (Realizable : GibbsProcess ι → Prop),
    (∀ P, Realizable P → 0 ≤ entropyProduction P) →
    ∃ p : ι → ℝ, IsProbWeight p ∧ ∀ i,
      -Real.log (p i) = β * H i + μ * Q i
        + Real.log (ModularVariance.partSum
            (fun j => β * H j + μ * Q j) 1)

/-- **Ceiling card** (decl 10, definition, no theorem):
finite weight-form seats only (MT-ACME-1 gates density
form); naive law refuted by mixing; β-gauge, K_ρ identity,
conjugation symmetry in-tree; H, β, Q, μ, constraints data,
never derived; adjoint pair author, entropy bookkeeper;
MT-TEM-1/2, MT-ACME-2 open; inertia/gravity T5/frontier
unpriced, fall primitive unspent. Kills K-TEM-NAIVE /
SMUGGLE / LAUNDER / COSTUME / ROOT / DIAL on face.
NO CLAIM; dials 1/4, move 0. -/
def ThermalEntropyMasterCeiling : Prop := True

end ThetLogos
