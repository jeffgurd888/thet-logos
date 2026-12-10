import Mathlib.Tactic
import ThetLogos.FiniteEntropy
import ThetLogos.EntropyProductionPin
import ThetLogos.EntropyProductionInstancePin

/-!
# ThetLogos.GibbsRealizabilityPin — a realizability predicate for the Gibbs layer, weak form (Brick ACME-3, lane grade)

Commissioned as Lane 2 of the overnight bench program,
2026-12-09 (the ACME bridge continuation). Priced by the
MT-ACME-2 realizability scope
(`~/workspace/your_files/mt-acme2-realizability-scope-2026-12-09.md`,
§2 candidate C5, §4). Lane-grade bank only; the census of
record is not moved by this pin.

**NO CLAIM · dials move 0 under every outcome (dials 1/4).**

## What this brick is

ACME = **Active Cartan Modular Entropy** (Zero's ruling,
2026-12-07 20:43 EST); ACMD = Active **Cartesian** Modular
Dynamics. Cartan ≠ Cartesian — different words, different
referents, both stand.

SL-1 (`EntropyProductionPin`) pinned the second law as the
Gibbs/KMS layer's adopted primitive — **statement only** —
over the abstract `GibbsProcess` interface. ACME-2
(`EntropyProductionInstancePin`, ledger 235) proved the pin
is **false over the bare interface**: `entropyFlow` is free
data, and the countermodel (equal endpoints, flow 1) has
σ = −1. The missing term that finding registered is
**MT-ACME-2**: a realizability predicate on `GibbsProcess`
under which `secondLawLayerPrimitive` is the statement the
ruling adopted, with reopening condition: *the predicate
exists and at least one non-constant process is exhibited
inside it.*

This brick supplies the predicate at the weak end the tree
honestly supports, and discharges the restricted primitive
over it:

- **The predicate** (declaration 1): a process is
  *isolated-permutation* if its entropy flow vanishes and
  its endpoints are related by a relabeling
  (`Equiv.Perm`). Both clauses are structural — values and
  relations of the interface's own data. No clause mentions
  σ, the endpoint entropy difference, or any sign.
- **The discharge over the class** (declarations 2–3):
  σ = 0 on the class, hence σ ≥ 0 — *derived*, via SL-1's
  proved flow step (`entropyProduction_of_isolated`) and
  `FiniteEntropy`'s proved permutation invariance of
  `entropyW` (`entropyW_comp_perm`, whose proof runs through
  the Gibbs-inequality machinery), not read off the
  membership clauses.
- **The reopening condition, in-tree** (declarations 4–7):
  the swap process on `Fin 2` — endpoints `(1/3, 2/3)` and
  `(2/3, 1/3)`, flow 0 — is a member and is non-constant
  (initial ≠ final); ACME-2's equilibrium Gibbs process is
  also a member (identity permutation), so the class
  strictly extends the one previously computed process.
- **The exclusion** (declaration 8): the ACME-2
  countermodel — cited, never re-proved — fails the
  predicate, as does every negative-production process.

## What this brick is not (the ceiling, on the face)

The endpoint-equation predicates were traced and rejected
in the scope (§2, C1–C3): `entropyFlow ≤ ΔS` IS σ ≥ 0
rearranged; `entropyFlow = ΔS` IS σ = 0 rearranged; sign
clauses on σ's components assume the conclusion in pieces.
All three are the conclusion in costume (K-ACME-COSTUME /
K-ACME2-CIRCULAR) and none appears here. The predicate of
declaration 1 is dynamical, and that is the whole of its
claim to honesty.

Every member of this class has σ = 0: the class contains
**no irreversible process and no positive-production
member**, because every dynamics the tree owns at the
weight seat preserves `entropyW` (the scope's §1
inventory). `secondLawLayerPrimitive` itself — quantifying
over **every** `GibbsProcess` — remains exactly where
SL-1 and ACME-2 left it: adopted, unproved, and false
over the bare interface. **The Second-Law Layer Ruling is
untouched.** MT-ACME-2's strong form — a channel theory
for the layer (StationaryMovingPin's MT-1) under which a
class with σ > 0 members could exist — stays FRONTIER.

## The pre-registered kills, on the face

- **K-ACME2-CLASS** — fires on any text citing this
  brick, its predicate, or its σ = 0 theorem as evidence
  for, progress toward discharging, or a special case
  "of" the second law or `secondLawLayerPrimitive` over
  the layer's processes generally: the theorem covers
  the isolated-relabeling class only.
- **K-ACME2-CONTACT** — fires on any text citing this
  brick as a proof of the second law or a discharge of
  the Second-Law Layer Ruling.
- **K-ACME-COSTUME / K-ACME2-CIRCULAR** — govern the
  rejected endpoint-equation predicates of the scope
  §2 (C1–C3); they are not realizability classes.
- Standing and governing: **K-SL-PROOF-LAUNDER**,
  **K-ACME-OVERREAD**, **K-ACME-TRIVIAL**, **K-ACME-TT**.

**Grade if landed:** lane-grade T1 (one predicate
definition, six theorems over census-grade definitions,
one ceiling definition). **Dials move 0; the census of
record is untouched until a parent integration.**
-/

namespace ThetLogos

/-- **The realizability predicate, weak form**
(declaration 1 of Brick ACME-3): a process of the Gibbs
layer is *isolated-permutation* if its cumulative entropy
flow vanishes and its final state is its initial state
relabeled by a permutation of the index type — the one
dynamics the layer owns at the weight seat
(`FiniteEntropy.entropyW_comp_perm`, the finite owned form
of modular-flow invariance in weight form). Membership is
checkable from the endpoint functions and the flow value
alone: no clause mentions entropy production, the endpoint
entropy difference, or any sign. A definition (T2): it
asserts nothing. -/
def IsolatedPermutationProcess {ι : Type*} [Fintype ι]
    (P : GibbsProcess ι) : Prop :=
  P.entropyFlow = 0 ∧ ∃ e : Equiv.Perm ι, P.final = fun j => P.initial (e j)

/-- **Entropy production vanishes on the realizable class**
(declaration 2 of Brick ACME-3, Tier T1 — proved): every
isolated-permutation process has σ = 0. The sign is
*derived*: SL-1's flow step reduces σ to the endpoint
entropy change at flow 0, and `entropyW_comp_perm` — a
proved theorem of `FiniteEntropy`, not a clause of the
predicate — evaluates that change to 0. -/
theorem entropyProduction_eq_zero_of_isolatedPermutation
    {ι : Type*} [Fintype ι] (P : GibbsProcess ι)
    (h : IsolatedPermutationProcess P) :
    entropyProduction P = 0 := by
  obtain ⟨hflow, e, he⟩ := h
  have hS : entropyW P.final = entropyW P.initial := by
    rw [he]
    exact entropyW_comp_perm P.initial e
  have hiso : IsIsolatedProcess P := hflow
  rw [entropyProduction_of_isolated P hiso, hS, sub_self]

/-- **The restricted primitive, discharged over the class**
(declaration 3 of Brick ACME-3, Tier T1 — proved):
`secondLawLayerPrimitive`'s conclusion, restricted to the
isolated-permutation class, is a theorem. This is progress
on the DISCHARGE question for exactly this class and no
other: the primitive over all processes stands adopted and
unproved, and citing this theorem beyond the class fires
**K-ACME2-CLASS**. -/
theorem secondLaw_on_isolatedPermutation {ι : Type*} [Fintype ι]
    (P : GibbsProcess ι) (h : IsolatedPermutationProcess P) :
    0 ≤ entropyProduction P :=
  (entropyProduction_eq_zero_of_isolatedPermutation P h).ge

/-- **The swap process** (declaration 4 of Brick ACME-3):
the explicit process on `Fin 2` whose initial state is
`(1/3, 2/3)`, whose final state is `(2/3, 1/3)`, and whose
entropy flow is zero — the two endpoints exchanged, as a
named process of SL-1's interface. -/
noncomputable def swapGibbsProcess : GibbsProcess (Fin 2) where
  initial := fun i => if i = 0 then (1 / 3 : ℝ) else 2 / 3
  final := fun i => if i = 0 then (2 / 3 : ℝ) else 1 / 3
  entropyFlow := 0
  initial_prob := by
    refine ⟨fun i => by fin_cases i <;> simp <;> norm_num, ?_⟩
    rw [Fin.sum_univ_two]
    simp
    norm_num
  final_prob := by
    refine ⟨fun i => by fin_cases i <;> simp <;> norm_num, ?_⟩
    rw [Fin.sum_univ_two]
    simp
    norm_num

/-- **The swap process is realizable** (declaration 5 of
Brick ACME-3, Tier T1 — proved): the swap process is an
isolated-permutation process, witnessed by
`Equiv.swap 0 1`. -/
theorem swapGibbsProcess_isolatedPermutation :
    IsolatedPermutationProcess swapGibbsProcess := by
  refine ⟨rfl, Equiv.swap 0 1, ?_⟩
  funext j
  fin_cases j <;> simp [swapGibbsProcess]

/-- **The swap process is non-constant** (declaration 6 of
Brick ACME-3, Tier T1 — proved): the swap process's
initial and final states differ (at index `0`: `1/3` vs
`2/3`). Together with declaration 5 this exhibits, in-tree,
a non-constant process inside the predicate — the second
clause of MT-ACME-2's reopening condition. -/
theorem swapGibbsProcess_nonconstant :
    swapGibbsProcess.initial ≠ swapGibbsProcess.final := by
  intro h
  have h0 := congrFun h 0
  simp only [swapGibbsProcess] at h0
  norm_num at h0

section EquilibriumMember

variable {N : ℕ} [NeZero N]

/-- **The equilibrium process is realizable** (declaration 7
of Brick ACME-3, Tier T1 — proved): ACME-2's equilibrium
Gibbs process is an isolated-permutation process, witnessed
by the identity permutation — the class of declaration 1
strictly extends the one process ACME-2 computed, by
declaration 5's non-constant member. -/
theorem equilibriumGibbsProcess_isolatedPermutation
    (E : Fin N → ℝ) (β : ℝ) :
    IsolatedPermutationProcess (equilibriumGibbsProcess E β) := by
  refine ⟨rfl, Equiv.refl _, ?_⟩
  funext j
  rfl

end EquilibriumMember

/-- **The predicate excludes the countermodel**
(declaration 8 of Brick ACME-3, Tier T1 — proved): there
exists a process on `Fin 2` with negative entropy
production that is NOT an isolated-permutation process —
ACME-2's bare-interface countermodel, cited here, never
re-proved: by declaration 2 every member of the class has
σ = 0, so every negative-production process fails the
predicate. The predicate has teeth against exactly the
process that killed the bare-interface discharge route. -/
theorem countermodel_not_isolatedPermutation :
    ∃ P : GibbsProcess (Fin 2), entropyProduction P < 0 ∧
      ¬ IsolatedPermutationProcess P := by
  obtain ⟨P, hP⟩ := entropyProduction_bare_interface_countermodel
  refine ⟨P, hP, fun h => ?_⟩
  have h0 := entropyProduction_eq_zero_of_isolatedPermutation P h
  linarith

/-- **Ceiling card for Brick ACME-3** (declaration 9,
definition, no theorem): the predicate is the
isolated-relabeling class; σ = 0 there is a theorem about
relabeling, not evidence for the second law
(**K-ACME2-CLASS** governs its citation); the class
contains no irreversible and no positive-production
process; `secondLawLayerPrimitive` over all processes
remains the layer's adopted, unproved primitive, and the
Second-Law Layer Ruling is untouched
(**K-ACME2-CONTACT**); MT-ACME-2's strong form — a channel
theory for the layer, StationaryMovingPin's MT-1 — stays
FRONTIER. -/
def GibbsRealizabilityCeiling : Prop := True

end ThetLogos
