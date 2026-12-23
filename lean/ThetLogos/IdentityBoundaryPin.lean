/-
# IdentityBoundaryPin — identity is the boundary

**Lane grade only — built in an isolated worktree, not integrated, not
in the census. NO CLAIM. Dials 1/4, moved 0.**

**Origin: Zero's seeing of 2026-12-23 00:56 EST, verbatim: "identity
is the boundary" — quoted here as this line's mandate (T5), NOT as
evidence. The governing scope is `container-chain-scope-2026-12-23.md`
(§3 the seat, §5 brick C-2, §7 the kills, §11 the fences), fired by
Zero 2026-12-23 01:01 EST: "build it", under the scope's chair
defaults. This brick is C-2 of the Container Chain line: it proves
the boundary link as theorems about C-1's seat
(`ThetLogos.IdentityContainerSeatPin`, ledger 483).**

WHAT THIS BRICK PROVES, about C-1's finite container seat:

* **THE FIBER CHARACTERIZATION** (`fiber_eq`): the fiber of an
  identity datum `ι` is exactly the set of configurations agreeing
  with `ι` on the boundary. The proof runs through C-1's
  `mem_fiber_iff` / `containedBy_iff` and funext on the trace
  (trace extensionality) — the characterization is stated in terms
  of pointwise agreement on `∂`, a different predicate from the
  trace equation, and is proved, not unfolded.
* Fibers partition the configurations: a content has exactly one
  containing identity (`eq_of_mem_fiber`), distinct identities have
  disjoint fibers (`fiber_eq_or_disjoint`), and every configuration
  lies in some fiber (`mem_fiber_trace`, `fiber_cover`).
* **INTERIOR INVARIANCE** (`trace_eq_of_eq_on_bdry`): configurations
  differing only off the boundary have the same identity.
* **BOUNDARY SENSITIVITY** (`trace_ne_of_ne_at_bdry`): a difference
  at any boundary site is a difference of identity.
* **THE NON-DETERMINATION THEOREM** (`exists_ne_of_mem_fiber`),
  carried at the SAME SIZE as the determination theorems: at any
  interior site, with two distinct alphabet values available, every
  fiber containing `γ` contains a second, distinct configuration —
  the boundary determines the fiber and does NOT determine the
  element. Both halves are theorems of this brick, so no report can
  spend the first without the second.
* The update laws (`trace_update_interior`, `trace_update_bdry`)
  and **RESTRICTION IDEMPOTENCE** (`trace_extend`,
  `containedBy_extend`): extending a boundary configuration into
  the sites and re-restricting returns it exactly — the wall of
  the wall is the wall.
* The spike re-test at C-1's seat: the fiber characterization
  instantiated at the spike identity (`spike_fiber_characterization`)
  and non-determination at the spike (`spike_nondetermination`).

**K-CONTAINER-COSTUME does not fire: the fiber characterization is
proved through C-1's trace laws, not discharged by unfolding the
definition it tests, and the non-determination half is carried at
the same size as the determination half. K-CHAIN-TET does not fire:
this brick works at C-1's seat only. `TetSeatNonUniquenessPin` is a
NEIGHBOUR, noted here and NOT imported — it lands a non-uniqueness
result at a Tet seat; this brick's non-determination is a different
seat's statement, proved from this seat's definitions. (If the two
were ever found to be instances of one another, that would be a
finding reported at full volume — not a plan and not a rename.)
K-CHAIN-BY-WORD does not fire: nothing here asserts the chain; the
chain is C-5's exam to earn. K-TST-STRING / K-TST-MATTER stay ARMED.
NO CLAIM. Dials 1/4, moved 0.**

SHADOW LANGUAGE (B-22): "container", "boundary" and "identity" name
this seat's finite objects only — a finite set, a decidable subset,
a function on a subtype — never a physical container, a physical
boundary, or identity in any other sense. FENCES (§11): finite grade
only; no values (no parameter here is a physical constant or a
measured anything, K-FT-VALUE stands); landed law is not amended.
-/

import Mathlib.Tactic
import ThetLogos.IdentityContainerSeatPin

namespace ThetLogos.IdentityBoundaryPin

open ThetLogos.IdentityContainerSeatPin

variable {S : ContainerSeat} {γ γ₁ γ₂ γ₀ : Config S}
  {ι ι₁ ι₂ : IdentityDatum S}

/-! ## §0 — extension of a boundary configuration -/

/-- The extension of a boundary configuration into the sites, filled
off-boundary by a filler configuration `γ₀`: at boundary sites it
returns `ι`'s value, off-boundary `γ₀`'s. (Needed to state
restriction idempotence: the trace after extension.) -/
def extend (S : ContainerSeat) (ι : IdentityDatum S) (γ₀ : Config S) :
    Config S :=
  fun j => if h : S.bnd j = true then ι ⟨j, h⟩ else γ₀ j

/-! ## §1 — the fiber characterization and the partition -/

/-- **THE FIBER CHARACTERIZATION**: the fiber of `ι` is exactly the
set of configurations agreeing with `ι` on the boundary. Proved
through C-1's `mem_fiber_iff` / `containedBy_iff` plus funext on the
trace — pointwise agreement on `∂` is a different predicate from the
trace equation, and the bridge between them is the trace's
extensionality, not an unfolding. -/
theorem fiber_eq : fiber S ι = {γ | ∀ i : BdryIdx S, γ i.1 = ι i} := by
  ext γ
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h i
    have htr : trace S γ = ι := containedBy_iff.mp h
    calc γ i.1 = (trace S γ) i := (trace_apply).symm
    _ = ι i := by rw [htr]
  · intro h
    apply mem_fiber_iff.mpr
    funext i
    exact h i

/-- A content has exactly one containing identity: a configuration
in the fibers of `ι₁` and `ι₂` forces `ι₁ = ι₂`. -/
theorem eq_of_mem_fiber (h₁ : γ ∈ fiber S ι₁) (h₂ : γ ∈ fiber S ι₂) :
    ι₁ = ι₂ := by
  have e₁ : trace S γ = ι₁ := mem_fiber_iff.mp h₁
  have e₂ : trace S γ = ι₂ := mem_fiber_iff.mp h₂
  rw [← e₁, ← e₂]

/-- The fibers partition the configurations: any two identity data
are equal, or their fibers are disjoint. -/
theorem fiber_eq_or_disjoint :
    ι₁ = ι₂ ∨ Disjoint (fiber S ι₁) (fiber S ι₂) := by
  by_cases h : ι₁ = ι₂
  · exact Or.inl h
  · refine Or.inr (Set.disjoint_left.mpr ?_)
    intro γ h₁ h₂
    exact h (eq_of_mem_fiber h₁ h₂)

/-- Every configuration lies in the fiber of its own trace. -/
theorem mem_fiber_trace : γ ∈ fiber S (trace S γ) :=
  containedBy_self_trace

/-- The fibers cover all configurations: every filling is contained
by the identity it presents. -/
theorem fiber_cover : ⋃ ι, fiber S ι = Set.univ := by
  ext γ
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨trace S γ, mem_fiber_trace⟩

/-! ## §2 — determination at the boundary, both directions -/

/-- **INTERIOR INVARIANCE**: configurations agreeing on the boundary
have the same trace — differing only off the boundary cannot change
the identity a configuration presents. -/
theorem trace_eq_of_eq_on_bdry
    (h : ∀ j, S.bnd j = true → γ₁ j = γ₂ j) :
    trace S γ₁ = trace S γ₂ := by
  funext i
  rw [trace_apply, trace_apply]
  exact h i.1 i.2

/-- **BOUNDARY SENSITIVITY**: a difference at any boundary site is a
difference of identity — the traces already differ at that site. -/
theorem trace_ne_of_ne_at_bdry {j : Fin S.n} (hj : S.bnd j = true)
    (h : γ₁ j ≠ γ₂ j) : trace S γ₁ ≠ trace S γ₂ := by
  intro heq
  apply h
  have hcon := congrFun heq ⟨j, hj⟩
  rwa [trace_apply, trace_apply] at hcon

/-- Updating a configuration at an interior site does not change its
trace: the interior is invisible to the identity. -/
theorem trace_update_interior {j : Fin S.n} (hj : S.bnd j = false)
    {a : S.A} : trace S (Function.update γ j a) = trace S γ := by
  apply trace_eq_of_eq_on_bdry
  intro k hk
  by_cases hkj : k = j
  · subst hkj
    rw [hj] at hk
    simp at hk
  · exact Function.update_of_ne hkj a γ

/-- Updating a configuration at a boundary site is read off exactly
by the trace at that site. -/
theorem trace_update_bdry {j : Fin S.n} (hj : S.bnd j = true)
    {a : S.A} : (trace S (Function.update γ j a)) ⟨j, hj⟩ = a :=
  trace_apply.trans (Function.update_self j a γ)

/-! ## §3 — the non-determination theorem, at the same size -/

/-- **THE NON-DETERMINATION THEOREM**: at any interior site, with two
distinct alphabet values available, every fiber containing `γ`
contains a second configuration distinct from `γ` — built by
flipping `γ`'s value at the interior site to the other value. The
boundary determines the fiber; it does not determine the element. -/
theorem exists_ne_of_mem_fiber {j : Fin S.n} (hj : S.bnd j = false)
    {a₁ a₂ : S.A} (ha : a₁ ≠ a₂) (hγ : γ ∈ fiber S ι) :
    ∃ γ' ∈ fiber S ι, γ' ≠ γ := by
  by_cases hcase : γ j = a₁
  · refine ⟨Function.update γ j a₂, ?_, ?_⟩
    · apply mem_fiber_iff.mpr
      rw [trace_update_interior hj]
      exact mem_fiber_iff.mp hγ
    · intro heq
      exact ha (hcase.symm.trans
        ((congrFun heq j).symm.trans (Function.update_self j a₂ γ)))
  · refine ⟨Function.update γ j a₁, ?_, ?_⟩
    · apply mem_fiber_iff.mpr
      rw [trace_update_interior hj]
      exact mem_fiber_iff.mp hγ
    · intro heq
      exact hcase
        ((congrFun heq j).symm.trans (Function.update_self j a₁ γ))

/-! ## §4 — restriction idempotence: the wall of the wall -/

/-- **RESTRICTION IDEMPOTENCE**: extending a boundary configuration
and re-restricting returns it exactly — the trace of the extension
is the boundary configuration itself. -/
theorem trace_extend : trace S (extend S ι γ₀) = ι := by
  funext i
  show (extend S ι γ₀) i.1 = ι i
  dsimp only [extend]
  rw [dite_eq_left i.2]

/-- The extension is contained by the boundary configuration it
extends (corollary of `trace_extend` via C-1's `containedBy_iff`). -/
theorem containedBy_extend : ContainedBy S (extend S ι γ₀) ι :=
  containedBy_iff.mpr trace_extend

/-! ## §5 — the spike re-test at C-1's seat -/

/-- The fiber characterization at the spike seat, for the spike
identity: `fiber_eq` instantiated at `spikeSeat` and the trace of
`spikeγ₁` (the right-hand side's pointwise form is `fiber_eq`'s,
with the trace at a boundary index read by `trace_apply`). -/
theorem spike_fiber_characterization :
    fiber spikeSeat (trace spikeSeat spikeγ₁) =
      {γ | ∀ i : BdryIdx spikeSeat, γ i.1 = spikeγ₁ i.1} := by
  rw [fiber_eq]
  ext γ
  simp only [Set.mem_ofPred_eq, trace_apply]

/-- Non-determination at the spike seat: the fiber of the spike
identity contains a configuration distinct from `spikeγ₁` — via the
general `exists_ne_of_mem_fiber` at the interior site `2`, with the
two `Bool` values as the distinct alphabet values. -/
theorem spike_nondetermination :
    ∃ γ' ∈ fiber spikeSeat (trace spikeSeat spikeγ₁), γ' ≠ spikeγ₁ :=
  exists_ne_of_mem_fiber (S := spikeSeat) (γ := spikeγ₁)
    (j := ⟨2, by decide⟩) (a₁ := false) (a₂ := true)
    (by decide)
    (by intro h; exact Bool.noConfusion (show (false : Bool) = true from h))
    mem_fiber_trace

end ThetLogos.IdentityBoundaryPin
