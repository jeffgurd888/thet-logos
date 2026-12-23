/-
# IdentityContainerSeatPin — the finite container seat

**Lane grade only — built in an isolated worktree, not integrated, not
in the census. NO CLAIM. Dials 1/4, moved 0.**

**Origin: Zero's seeings of 2026-12-23 00:55–00:57 EST, verbatim:
"it shows that identity is the container"; "identity is the boundary";
"the boundary is defined by information" — quoted here as this line's
mandate (T5), NOT as evidence. The governing scope is
`container-chain-scope-2026-12-23.md` (§3 the seat, §5 brick C-1, §7
the kills, §11 the fences), fired by Zero 2026-12-23 01:01 EST:
"build it", under the scope's chair defaults — in particular CH-3(a):
a general finite alphabet `A` carried as seat data. This brick is C-1
of the Container Chain line: the container seat. It depends on NOTHING
in the TST core — elementary finite data only.**

THE SEAT: a finite set of sites `Fin n`; a boundary carried as seat
data by its characteristic function `bnd : Fin n → Bool`, with the
boundary index set `BdryIdx` the subtype of sites where `bnd` holds;
an alphabet `A` carried as seat data. The seat's three data (scope §3):

* the **identity datum** `ι : IdentityDatum S` — a boundary
  configuration, a function from the boundary index set to `A`. This
  is the seat's formal reading of the chain's links 2–4 in one
  object: the identity *is* a boundary, and the boundary *is* an
  information configuration — **by seat definition, stated as a
  definition and nowhere as a discovery**;
* the **contained datum** `γ : Config S` — a configuration on all
  sites (what fills);
* the **containment relation**: `γ` is contained by `ι` iff the
  **trace** of `γ` — `γ` restricted to the boundary index set —
  equals `ι`. The **fiber** of `ι` is the set of contained data it
  contains.

Nothing physical is claimed by any of this: it is a finite set, a
decidable subset, and a restriction map.

WHAT THIS BRICK PROVES: the trace law (`trace_apply`); that every
filling is contained by exactly the identity it presents
(`containedBy_self_trace`); the readout law (`containedBy_iff`:
containment is decided by the trace alone), with containment decidable
when the alphabet has decidable equality (`containedBy_decidable`);
fiber membership by the trace alone (`mem_fiber_iff`); and the
nondegeneracy exhibits at the spike seat (`spikeSeat`: `n = 3`,
`A = Bool`, boundary sites {0, 1}, interior site {2}) — two
configurations differing only at the interior site share one trace
(`spike_same_trace`), so the fiber of that identity has more than one
element (`spike_fiber_pair`), while a configuration differing at a
boundary site carries a different trace (`spike_diff_trace`).

**K-CONTAINER-COSTUME does not fire: the exhibits above show the
fiber of the spike identity has ≥ 2 elements — the seat is not born
trivial; the boundary is not all sites and the container is not the
content. K-CHAIN-TET does not fire: the identity datum is a finite
function on a finite boundary set; it is NOT Tet, not the root pair's
identity face, and nothing here names it so — no Tet seat module is
imported. K-CHAIN-ROOT-SMUGGLE does not fire: no statement in this
brick concerns the root pair or any Adjoint universe; the root stands
as a ruling outside this line's bricks. NO CLAIM. Dials 1/4, moved 0.**

SHADOW LANGUAGE (B-22): "container", "boundary" and "identity" name
this seat's finite objects only — a finite set, a decidable subset,
a function on a subtype — never a physical container, a physical
boundary, or identity in any other sense. FENCES (§11): finite grade
only; no values (no parameter here is a physical constant or a
measured anything, K-FT-VALUE stands); landed law is not amended and
none of it is imported across seats.
-/

import Mathlib.Tactic

namespace ThetLogos.IdentityContainerSeatPin

/-! ## §0 — the seat -/

/-- The finite container seat: sites `Fin n`, an alphabet `A` carried
as data (chair CH-3(a)), and the boundary carried as data by its
characteristic function `bnd` — the decidable subset of sites where
`bnd i = true`. -/
structure ContainerSeat where
  n : ℕ
  A : Type
  bnd : Fin n → Bool

/-- The boundary index set: the subtype of sites lying on the
boundary. (An `abbrev`, per the C-1 brief's item 2, so that typeclass
synthesis sees through it to the subtype.) -/
abbrev BdryIdx (S : ContainerSeat) : Type :=
  {i : Fin S.n // S.bnd i = true}

/-- The identity datum: a boundary configuration — a function from
the boundary index set to the alphabet. The seat definition of the
chain's links 2–4 in one object, stated as a definition, never as a
discovery. -/
def IdentityDatum (S : ContainerSeat) : Type :=
  BdryIdx S → S.A

/-- The contained datum type: a configuration on all sites. -/
def Config (S : ContainerSeat) : Type :=
  Fin S.n → S.A

/-- The trace of a configuration: its restriction to the boundary
index set. -/
def trace (S : ContainerSeat) (γ : Config S) : IdentityDatum S :=
  fun i => γ i.1

/-- Containment: `γ` is contained by `ι` iff the trace of `γ` equals
`ι`. -/
def ContainedBy (S : ContainerSeat) (γ : Config S) (ι : IdentityDatum S) :
    Prop :=
  trace S γ = ι

/-- The fiber of an identity datum: the set of contained data it
contains. -/
def fiber (S : ContainerSeat) (ι : IdentityDatum S) : Set (Config S) :=
  {γ | ContainedBy S γ ι}

variable {S : ContainerSeat} {γ : Config S} {ι : IdentityDatum S}
  {i : BdryIdx S}

/-! ## §1 — the trace and containment laws -/

/-- The trace law: the trace at a boundary index is the
configuration's value at that site. -/
theorem trace_apply : (trace S γ) i = γ i.1 :=
  rfl

/-- Every filling is contained by exactly the identity it presents:
a configuration is contained by its own trace. -/
theorem containedBy_self_trace : ContainedBy S γ (trace S γ) :=
  rfl

/-- **The readout law**: containment is decided by the trace alone —
`γ` is contained by `ι` iff `trace γ = ι`. -/
theorem containedBy_iff : ContainedBy S γ ι ↔ trace S γ = ι :=
  Iff.rfl

/-- Containment is decidable when the alphabet has decidable
equality: it is the equality of two boundary configurations over a
finite boundary index set. (Landed as a plain `def`, per the C-1
brief's item 11.) -/
def containedBy_decidable [DecidableEq S.A] :
    Decidable (ContainedBy S γ ι) :=
  @decidable_of_iff (ContainedBy S γ ι)
    (∀ i : BdryIdx S, (trace S γ) i = ι i)
    (by exact funext_iff.symm)
    (@Fintype.decidableForallFintype (BdryIdx S)
      (fun i => (trace S γ) i = ι i) (fun i => inferInstance) inferInstance)

/-- Fiber membership is the trace law: `γ` lies in the fiber of `ι`
iff `trace γ = ι`. -/
theorem mem_fiber_iff : γ ∈ fiber S ι ↔ trace S γ = ι :=
  Iff.rfl

/-! ## §2 — the spike exhibits: the seat is not born trivial -/

/-- The spike seat: `n = 3`, alphabet `Bool`, boundary sites {0, 1}
(`bnd i` holds iff `i.1 < 2`), interior site {2}. The smallest seat
exhibiting the nondegeneracy the chain needs: a boundary of at least
two sites and at least one interior site. -/
def spikeSeat : ContainerSeat :=
  ⟨3, Bool, fun i => decide (i.1 < 2)⟩

/-- Spike configuration 1: identically `false`. -/
def spikeγ₁ : Config spikeSeat :=
  fun _ => false

/-- Spike configuration 2: `true` exactly at the interior site 2,
`false` elsewhere — it differs from `spikeγ₁` ONLY at the interior
site, and agrees with it on the boundary. -/
def spikeγ₂ : Config spikeSeat :=
  fun i => decide (i.1 = 2)

/-- Spike configuration 3: `true` exactly at the boundary site 0 —
it differs from `spikeγ₁` at a boundary site. -/
def spikeγ₃ : Config spikeSeat :=
  fun i => decide (i.1 = 0)

/-- The two spike configurations are different configurations: they
differ at the interior site 2. -/
theorem spikeγ₁_ne_spikeγ₂ : spikeγ₁ ≠ spikeγ₂ := by
  intro h
  have h2 : spikeγ₁ ⟨2, by decide⟩ = spikeγ₂ ⟨2, by decide⟩ := by
    rw [h]
  simp [spikeγ₁, spikeγ₂] at h2

/-- The two spike configurations have the SAME trace: an
interior-only change cannot change the identity a configuration
presents. Hence the fiber of that identity has more than one
element — the seat is not born trivial. -/
theorem spike_same_trace :
    trace spikeSeat spikeγ₁ = trace spikeSeat spikeγ₂ := by
  funext ⟨i, hi⟩
  have hi2 : i.1 < 2 := of_decide_eq_true hi
  have hdec : decide (i.1 = 2) = false :=
    decide_eq_false_iff_not.mpr (by omega)
  exact hdec.symm

/-- Both spike configurations lie in one fiber: there is an identity
datum containing both. -/
theorem spike_fiber_pair :
    ∃ ι, spikeγ₁ ∈ fiber spikeSeat ι ∧ spikeγ₂ ∈ fiber spikeSeat ι := by
  refine ⟨trace spikeSeat spikeγ₁, containedBy_self_trace, ?_⟩
  show ContainedBy spikeSeat spikeγ₂ (trace spikeSeat spikeγ₁)
  unfold ContainedBy
  exact spike_same_trace.symm

/-- A boundary change DOES change the trace: `spikeγ₃`, differing
from `spikeγ₁` at the boundary site 0, presents a different
identity. -/
theorem spike_diff_trace :
    trace spikeSeat spikeγ₁ ≠ trace spikeSeat spikeγ₃ := by
  intro h
  have h0 : (trace spikeSeat spikeγ₁) ⟨⟨0, by decide⟩, rfl⟩
      = (trace spikeSeat spikeγ₃) ⟨⟨0, by decide⟩, rfl⟩ := by
    rw [h]
  simp [trace, spikeγ₁, spikeγ₃] at h0

end ThetLogos.IdentityContainerSeatPin
