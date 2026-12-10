import Mathlib.Tactic
import ThetLogos.FiniteEntropy

/-!
# ThetLogos.GibbsChannelPin — the channel object of the ACME strong-form sequence, step S1 (lane grade)

Commissioned as a build lane of the bench program, 2026-12-09.
Priced by the MT-ACME-2 realizability scope
(`~/workspace/your_files/mt-acme2-realizability-scope-2026-12-09.md`,
§5 step S1, §8 kill registry). Lane-grade bank only; the
census of record is not moved by this pin.

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, dials
move 0.**

## What this brick is

ACME = **Active Cartan Modular Entropy** (Zero's ruling,
2026-12-07 20:43 EST); ACMD = Active **Cartesian** Modular
Dynamics. Cartan ≠ Cartesian — different words, different
referents, both stand.

MT-ACME-2's strong form is a channel theory for the Gibbs
layer (StationaryMovingPin's MT-1). The scope's §5 prices
that strong form as a sequence S1–S4; this brick builds
**S1 only**: a channel object at the finite seat, in weight
form — a stochastic matrix `T : ι → ι → ℝ` acting on
weights by `w ↦ fun j => ∑ i, T j i * w i` (the scope §5
formula, verbatim). A bare definition is not a brick (the
B7 discipline), so the brick carries the object's first
theorems: a channel carries probability weights to
probability weights; the identity is a channel acting
trivially; and every relabeling (permutation) is a channel
whose action is the relabeling of weights — the weak
form's relabeling dynamics (`GibbsRealizabilityPin`,
ledger 243) recovered as channels.

## The convention, pinned on the face

The scope §5 instructs that the row/column convention be
pinned on the face when written. It is pinned here:

**`T j i` is the weight of the transition `i → j`.**
Stochasticity is: every entry nonnegative, and for each
input `i`, the **column** sums to 1 (`∑ j, T j i = 1`).
This is the form under which the action
`w ↦ fun j => ∑ i, T j i * w i` preserves total
probability mass — declaration 3 proves exactly that.

## The S1-only fence

This brick defines **NO entropy flow** (step S2 is not
built), states **NO σ / entropyProduction content**,
introduces **NO detailed-balance vocabulary**, and forms
**NO class of processes** and **NO binding to
`GibbsProcess`** (step S4 is not built). MT-ACME-2's
strong form stays OPEN / FRONTIER.

## Kill registry (scope §8, as they apply to a channel definition)

- **K-ACME2-CHOSEN** — the channel object is built only
  from base-set data (finite sums, `IsProbWeight`); no
  clause is chosen, assumed, or fitted.
- **K-ACME2-CIRCULAR** — no clause anywhere in this
  module is a sign condition on σ or on a component of
  σ; σ does not appear in this module at all.
- **K-ACME-COSTUME** — nothing here is an endpoint
  equation presented as a realizability class or a
  discharge; this is a dynamics object, not a predicate
  on processes.
- **K-ACME2-CONTACT** — nothing here is a proof of the
  second law, a discharge of the Second-Law Layer
  Ruling, or modular / Tomita–Takesaki content; the
  ruling stands adopted and unproved, MT-ACME-1 stays
  FRONTIER.
- **K-ACME-DUP** — landed facts are cited, never
  re-proved: `IsProbWeight` is `FiniteEntropy`'s
  definition, used as-is.
-/

namespace ThetLogos

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A stochastic channel at the finite seat, in weight
form** (declaration 1, Tier T1 — definition): a matrix
`T : ι → ι → ℝ` with every entry nonnegative and, for
each input `i`, the column sum `∑ j, T j i = 1`.

**Convention, pinned on the face:** `T j i` is the weight
of the transition `i → j`; stochasticity is column-wise,
the form under which `channelApply` preserves total
probability mass. The definition asserts nothing beyond
the two clauses. -/
def IsStochasticChannel (T : ι → ι → ℝ) : Prop :=
  (∀ j i, 0 ≤ T j i) ∧ ∀ i, ∑ j, T j i = 1

/-- **The action of a channel on weights** (declaration 2,
Tier T1 — definition): `channelApply T w` is the weight
`fun j => ∑ i, T j i * w i` — the scope §5 formula,
verbatim. A definition; it asserts nothing. -/
def channelApply (T : ι → ι → ℝ) (w : ι → ℝ) : ι → ℝ :=
  fun j => ∑ i, T j i * w i

/-- **A channel carries probability weights to
probability weights** (declaration 3, Tier T1 — proved):
if `T` is a stochastic channel and `w` is a probability
weight, so is `channelApply T w`. Nonnegativity is
termwise (products of nonnegative entries and weights,
summed); total mass is preserved by swapping the sums,
pulling each `w i` out of its column sum, applying the
column-sum clause, and closing with `w`'s own mass.
This is the theorem the pinned convention is the
convention *for*. -/
theorem channelApply_isProbWeight {T : ι → ι → ℝ} {w : ι → ℝ}
    (hT : IsStochasticChannel T) (hw : IsProbWeight w) :
    IsProbWeight (channelApply T w) := by
  constructor
  · intro j
    show 0 ≤ ∑ i, T j i * w i
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (hT.1 j i) (hw.1 i)
  · show (∑ j, ∑ i, T j i * w i) = 1
    rw [Finset.sum_comm]
    calc (∑ i, ∑ j, T j i * w i)
        = ∑ i, w i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_mul, hT.2 i, one_mul]
      _ = 1 := hw.2

/-- **The identity channel** (declaration 4, Tier T1 —
definition): `channelId j i = 1` if `j = i`, else `0` —
the channel of the trivial transition `i → i`. -/
def channelId : ι → ι → ℝ :=
  fun j i => if j = i then 1 else 0

/-- **The identity is a stochastic channel**
(declaration 5, Tier T1 — proved): entries are `0` or
`1`, and each column has exactly one `1`, at `j = i`. -/
theorem channelId_isStochastic :
    IsStochasticChannel (channelId : ι → ι → ℝ) := by
  constructor
  · intro j i
    show 0 ≤ (if j = i then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  · intro i
    show (∑ j, (if j = i then (1 : ℝ) else 0)) = 1
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl]
    · intro j _ hji
      rw [if_neg hji]
    · intro h
      exact absurd (Finset.mem_univ i) h

/-- **The identity channel acts trivially**
(declaration 6, Tier T1 — proved): `channelApply
channelId w = w` — in the sum for output `j`, the unique
surviving term is `i = j`. -/
theorem channelApply_id (w : ι → ℝ) :
    channelApply channelId w = w := by
  funext j
  show (∑ i, channelId j i * w i) = w j
  rw [Finset.sum_eq_single j]
  · show (if j = j then (1 : ℝ) else 0) * w j = w j
    rw [if_pos rfl, one_mul]
  · intro i _ hji
    show (if j = i then (1 : ℝ) else 0) * w i = 0
    rw [if_neg (fun h => hji h.symm), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- **The permutation (relabeling) channel**
(declaration 7, Tier T1 — definition): for
`e : Equiv.Perm ι`, `permChannel e j i = 1` if
`j = e i`, else `0` — the channel of the deterministic
transition `i → e i`. -/
def permChannel (e : Equiv.Perm ι) : ι → ι → ℝ :=
  fun j i => if j = e i then 1 else 0

/-- **Every relabeling is a stochastic channel**
(declaration 8, Tier T1 — proved): entries are `0` or
`1`, and each column has exactly one `1`, at
`j = e i`. -/
theorem permChannel_isStochastic (e : Equiv.Perm ι) :
    IsStochasticChannel (permChannel e) := by
  constructor
  · intro j i
    show 0 ≤ (if j = e i then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  · intro i
    show (∑ j, (if j = e i then (1 : ℝ) else 0)) = 1
    rw [Finset.sum_eq_single (e i)]
    · rw [if_pos rfl]
    · intro j _ hji
      rw [if_neg hji]
    · intro h
      exact absurd (Finset.mem_univ (e i)) h

/-- **A permutation channel acts by relabeling the
weights** (declaration 9, Tier T1 — proved):
`channelApply (permChannel e) w = fun j => w (e.symm j)`
— in the sum for output `j`, the unique surviving term
is `i = e.symm j`, the unique input with `e i = j`. This
is the weak form's relabeling dynamics
(`FiniteEntropy.entropyW_comp_perm`,
`GibbsRealizabilityPin`) recovered as a channel action:
relabelings are channels, and their action on weights is
relabeling. -/
theorem channelApply_permChannel (e : Equiv.Perm ι) (w : ι → ℝ) :
    channelApply (permChannel e) w = fun j => w (e.symm j) := by
  funext j
  show (∑ i, permChannel e j i * w i) = w (e.symm j)
  rw [Finset.sum_eq_single (e.symm j)]
  · show (if j = e (e.symm j) then (1 : ℝ) else 0) * w (e.symm j)
      = w (e.symm j)
    rw [Equiv.apply_symm_apply, if_pos rfl, one_mul]
  · intro i _ hi
    show (if j = e i then (1 : ℝ) else 0) * w i = 0
    have hne : j ≠ e i := by
      intro h
      apply hi
      have h2 := congrArg e.symm h
      rw [Equiv.symm_apply_apply] at h2
      exact h2.symm
    rw [if_neg hne, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ (e.symm j)) h

/-- **Ceiling card for the S1 channel pin** (declaration
10, definition, no theorem): T5 · NO CLAIM ·
DIAL-INELIGIBLE · dials 1/4, dials move 0. This pin
defines the channel object of the ACME strong-form
sequence (step S1) in weight form, with the transition
convention pinned on its face, and proves that a channel
carries probability weights to probability weights, that
the identity is a channel acting trivially, and that
every relabeling is a channel whose action is the
relabeling of weights. It defines NO entropy flow (step
S2 is not built), states NO σ or entropy-production
content, introduces NO detailed-balance vocabulary, and
forms NO class of processes (step S4 is not built).
MT-ACME-2's strong form (a channel theory,
StationaryMovingPin's MT-1) stays OPEN / FRONTIER. The
permutation instances recover the weak form's relabeling
dynamics as channels; nothing here re-grades
GibbsRealizabilityPin (ledger 243), whose σ = 0 theorem
is about relabeling and is not evidence for the second
law (K-ACME2-CLASS). -/
def GibbsChannelCeiling : Prop := True

end ThetLogos
