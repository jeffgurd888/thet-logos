import Mathlib.Tactic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# PlanckScaleSeatPin — P-1 of the Planck-scale seat line: the seat

**Lane grade only — built in an isolated worktree, not integrated, not in
the census. NO CLAIM. Dials 1/4, moved 0. Dial-ineligible.**

**Origin:** Zero's seeings, 2026-12-23, verbatim: *"if we look at the
edges as reflection fractals and the field μf(planck) frequency off of
fractals can be computed to a high degree of precision"* (10:13 EST) and
*"this take me back to the 3D defined by the 2D holonomy edges and back
to the motley miricale cloud view"* (10:10 EST, spelling his) — quoted
here as the line's MOTIVATION (T5), NOT as evidence. No brick in this
line cites the seeings as content. **Zero's notation μf(planck) is
carried exactly as he wrote it: it is the name of this seat's carried
datum. The desk does not expand it, rename it, or assign it a referent
beyond what this seat seats.** Opening ruling: Zero, 2026-12-23 10:18
EST, verbatim: *"open it and fence it the right way please"*. Firing:
Zero, 2026-12-24 01:12 EST, verbatim: *"scope fire and build any and
all"*.

**Governing scope:** `~/workspace/proactivity/planck-scale-seat-
scope-2026-12-23.md` §2 (the seat), §3 (what "open" means — the fence),
§4 (brick P-1), §6 (pre-registered kills), §7 chairs P-C1(a)
(independent host), P-C2(a) (the seam-reflection doubling generator),
P-C3(a) (the datum's carrier), §9 (not claimed).

## The fence, carried in — read before the seat

Zero's ruling opens the seat; it does not repeal the standing record:

* The seat carries the Planck scale **as datum only** — present in the
  signature, named, valueless, nothing derived. The datum is the
  seat's the way ζ is the junction's seat datum and ν, A are the
  halide line's: load-bearing in the statements that carry it,
  assigned no value by any definition in this line, computed,
  bounded, and approximated by no theorem in this line.
* `CpecPillarPlanckAbsent` is **not amended, not inhabited, not cited
  as filled**. This brick seats a *new* object — a finite seat that
  carries a Planck-named datum — beside the registered absence of a
  Planck-scale *object*; the absence registration speaks of the
  corpus's objects and measured-scale theorems, and this line
  produces neither.
* **The factor is not the scale.** The Planck *factor* — the 1900
  law, derived in-tree at finite grade in the completed
  kernel–heat–Planck bridge (`meanOccupation_eq_planck`) — is cited
  here as fence precedent only: never imported, never extended, never
  blurred into (K-PLANCK-FACTOR-BLUR).
* The outward sentences **"the Planck scale is derived"** and **"the
  Planck frequency is computed"** — without the seat qualifier — are
  forbidden in advance, in any commit message, post, report, or
  summary from this line (scope §9). The licensed outward sentence is
  the narrow one of scope §9, with the exam's verdict named.

## The seat

A `ReflectionFractalSeat` carries its generator **as data**: a finite
seed edge set `Fin seedCount`; a reflection on the seed edges and a
reflection on the child positions, each an involution carried as data
(475's discipline: reflection is the seat's own datum, proved
involutive at the seat, never imported as a continuum mirror); a
subdivision pattern of `patternSize` children per edge; the pattern's
scaling ratio, a positive real carried as data — **no specific ratio
is asserted anywhere in this line as nature's**; and the carried
datum μf(planck) (field `muFPlanck`), an opaque positive real whose
positivity is a stated hypothesis of the seat (chair P-C3(a); the
halide line's treatment of its datum A is the pattern).

The level-`k` edge set is the closed form `Fin seedCount × (Fin k →
Fin patternSize)`: a seed edge together with the path of child
choices that descends to it. Its cardinality is a *theorem* of the
generator (`card_edgeAt`), and self-similarity is a *theorem*, not a
definition's costume: `subdivisionEquiv` exhibits the level-`(k+1)`
structure as the level-`k` structure with each edge replaced by its
pattern of children — the parent map's fibers each have exactly
`patternSize` elements (`card_fiber_parent`). The doubling generator
of chair P-C2(a) — one seed edge, each edge reflecting into two
half-edges, ratio `1/2` — is carried as one named instance
(`doublingSeat`), its datum left as a parameter so that no definition
in this line assigns the datum a value.

## Finite grade only

**This seat is finite data only** — finite edge sets, an involution,
a recursion, a carried positive real, a carried datum. Nothing in
this module is a statement about nature's constants, about gravity,
or about the actual Planck scale; every measured number remains a T2
input, as `CpecPillarPlanckAbsent` registers.

## Kills at this brick

* K-PLANCK-RENAME DOES NOT FIRE: no cutoff, no chosen ratio, no
  level, and no computed readout is presented anywhere in this
  module under the Planck name. The only Planck-named object is the
  carried datum field itself, carried — not computed — exactly as
  the standing kill `K-CPEC-PLANCK-RENAME` (`CpecBridgePost.lean`)
  licenses and scope §6 restates.
* K-FRACTAL-COSTUME DOES NOT FIRE: the seat's fractal is a genuine
  iterated self-similar structure — a subdivision rule applied at
  every level, with self-similarity *proved* (`subdivisionEquiv`,
  `card_fiber_parent`, `card_edgeAt`), not a single reflection or a
  pattern applied once wearing the word.
* K-PLANCK-VALUE DOES NOT FIRE: no number in this module is asserted
  to be nature's Planck frequency, scale, length, or time. The
  exhibits' counts (1, 2, 4) are finite model data of the doubling
  generator, stated as such; the datum is carried valueless —
  `doublingSeat` takes it as a parameter precisely so no definition
  here assigns it one.
* K-PLANCK-SMUGGLE is not tested at this brick (it is the exam's,
  P-3); nothing in this module derives, bounds, approximates, or
  constrains the datum from finite seat data. The fence theorems
  `withMuF_card_edgeAt` and `withMuF_reflectAt` prove the generator's
  counting law and reflection do not see the datum at all: replacing
  the datum leaves both unchanged.
* K-PLANCK-FACTOR-BLUR DOES NOT FIRE: the factor bridge is named
  above as fence precedent only; nothing of it is imported (this
  module imports Mathlib only).
* K-TST-STRING / K-TST-MATTER STAY ARMED.
-/

namespace ThetLogos.PlanckScaleSeatPin

/-- The finite reflection-fractal seat: a generator carried as data,
together with the carried Planck datum.

The generator: `seedCount` seed edges; `patternSize` children per
edge under subdivision; `reflectSeed` and `reflectChild`, involutions
carried as data (the seat's reflections, under 475's discipline);
`ratio`, the pattern's scaling ratio, a positive real carried as
data — no specific ratio is asserted as nature's.

The datum: `muFPlanck` — Zero's notation μf(planck), carried exactly
as he wrote it — is an opaque positive real in the signature (chair
P-C3(a)). Its positivity is a stated hypothesis of the seat
(`muFPlanck_pos`). No definition in this line assigns it a value; no
theorem in this line computes, bounds, approximates, or relates it
to anything, except at the exam (P-3), whose whole charge is to
verdict what relation, if any, is provable. -/
structure ReflectionFractalSeat where
  /-- The number of seed edges (the level-0 edge set is `Fin seedCount`). -/
  seedCount : ℕ
  /-- The seed edge set is nonempty. -/
  seedCount_pos : 0 < seedCount
  /-- The number of children each edge is replaced by, level to level. -/
  patternSize : ℕ
  /-- The subdivision pattern is nonempty. -/
  patternSize_pos : 0 < patternSize
  /-- The seat's reflection on the seed edges, carried as data. -/
  reflectSeed : Fin seedCount → Fin seedCount
  /-- The seed reflection is involutive, proved at the seat. -/
  reflectSeed_involutive : Function.Involutive reflectSeed
  /-- The seat's reflection on the child positions, carried as data. -/
  reflectChild : Fin patternSize → Fin patternSize
  /-- The child reflection is involutive, proved at the seat. -/
  reflectChild_involutive : Function.Involutive reflectChild
  /-- The pattern's scaling ratio, carried as data (a positive real). -/
  ratio : ℝ
  /-- The carried ratio is positive — a stated hypothesis of the seat. -/
  ratio_pos : 0 < ratio
  /-- The carried Planck datum μf(planck): an opaque positive real in
  the seat's signature. Carried, never derived; see the module header. -/
  muFPlanck : ℝ
  /-- The datum's positivity — a stated hypothesis of the seat (P-C3(a)). -/
  muFPlanck_pos : 0 < muFPlanck

/-- The level-`k` edge set of the seat: a seed edge together with the
path of `k` child choices descending to it. Level 0 is the seed edge
set itself (the empty path is unique). -/
abbrev EdgeAt (S : ReflectionFractalSeat) (k : ℕ) : Type :=
  Fin S.seedCount × (Fin k → Fin S.patternSize)

/-- The seat's reflection at level `k`: the seed reflection on the
seed edge, the child reflection at every depth of the path. Built
from the seat's carried involutions alone. -/
def reflectAt (S : ReflectionFractalSeat) (k : ℕ) (x : EdgeAt S k) :
    EdgeAt S k :=
  ⟨S.reflectSeed x.1, fun i => S.reflectChild (x.2 i)⟩

/-- The parent of a level-`(k+1)` edge: the level-`k` edge it is a
child of — the same seed edge, the path with its last choice dropped.
This is the subdivision rule read backwards: every level-`(k+1)` edge
has exactly one parent, and `card_fiber_parent` counts its children. -/
def parent (S : ReflectionFractalSeat) (k : ℕ) (x : EdgeAt S (k + 1)) :
    EdgeAt S k :=
  ⟨x.1, fun i => x.2 (Fin.castSucc i)⟩

/-- Extending a level-`k` path by one last child choice: the path of
the child of a level-`k` edge at position `i`. -/
def extendPath (S : ReflectionFractalSeat) {k : ℕ}
    (p : Fin k → Fin S.patternSize) (i : Fin S.patternSize) :
    Fin (k + 1) → Fin S.patternSize :=
  fun j => if h : j.val < k then p ⟨j.val, h⟩ else i

/-- Extending a path does not disturb its earlier choices: at a cast
successor position, the extension reads the original path. -/
theorem extendPath_castSucc (S : ReflectionFractalSeat) {k : ℕ}
    (p : Fin k → Fin S.patternSize) (i : Fin S.patternSize) (j : Fin k) :
    extendPath S p i (Fin.castSucc j) = p j := by
  show (if h : (Fin.castSucc j).val < k then p ⟨(Fin.castSucc j).val, h⟩
    else i) = p j
  rw [Fin.val_castSucc, dif_pos j.isLt]

/-- The extension's last choice is the choice it was extended by. -/
theorem extendPath_last (S : ReflectionFractalSeat) {k : ℕ}
    (p : Fin k → Fin S.patternSize) (i : Fin S.patternSize) :
    extendPath S p i (Fin.last k) = i := by
  show (if h : (Fin.last k).val < k then p ⟨(Fin.last k).val, h⟩
    else i) = i
  rw [Fin.val_last]
  exact dif_neg (lt_irrefl k)

/-- **Self-similarity, as a theorem.** The level-`(k+1)` edge set is
the level-`k` edge set with each edge replaced by its pattern of
children: a level-`(k+1)` edge is exactly a level-`k` edge (its
parent) together with one child position (its last choice). -/
def subdivisionEquiv (S : ReflectionFractalSeat) (k : ℕ) :
    EdgeAt S (k + 1) ≃ EdgeAt S k × Fin S.patternSize where
  toFun x := (parent S k x, x.2 (Fin.last k))
  invFun y := ⟨y.1.1, extendPath S y.1.2 y.2⟩
  left_inv x := by
    refine Prod.ext rfl ?_
    funext j
    by_cases h : j.val < k
    · show extendPath S (parent S k x).2 (x.2 (Fin.last k)) j = x.2 j
      rw [show extendPath S (parent S k x).2 (x.2 (Fin.last k)) j
          = (parent S k x).2 ⟨j.val, h⟩ from by
        show (if h' : j.val < k then (parent S k x).2 ⟨j.val, h'⟩
          else x.2 (Fin.last k)) = (parent S k x).2 ⟨j.val, h⟩
        rw [dif_pos h]]
      have hfin : Fin.castSucc ⟨j.val, h⟩ = j := Fin.ext (by rw [Fin.val_castSucc])
      show x.2 (Fin.castSucc ⟨j.val, h⟩) = x.2 j
      rw [hfin]
    · have hj : j = Fin.last k := by
        apply Fin.ext
        rw [Fin.val_last]
        have h1 : j.val < k + 1 := j.isLt
        omega
      rw [hj]
      exact extendPath_last S (parent S k x).2 (x.2 (Fin.last k))
  right_inv y := by
    refine Prod.ext ?_ ?_
    · refine Prod.ext rfl ?_
      funext i
      show (parent S k ⟨y.1.1, extendPath S y.1.2 y.2⟩).2 i = y.1.2 i
      exact extendPath_castSucc S y.1.2 y.2 i
    · show (⟨y.1.1, extendPath S y.1.2 y.2⟩ : EdgeAt S (k + 1)).2
        (Fin.last k) = y.2
      exact extendPath_last S y.1.2 y.2

/-- The subdivision equivalence reads a level-`(k+1)` edge as its
parent together with its last child choice. -/
theorem subdivisionEquiv_apply (S : ReflectionFractalSeat) (k : ℕ)
    (x : EdgeAt S (k + 1)) :
    subdivisionEquiv S k x = (parent S k x, x.2 (Fin.last k)) :=
  rfl

/-- The fiber of the parent map over a level-`k` edge — its children
at level `k+1` — is exactly the pattern: one child per child
position. -/
def fiberParentEquiv (S : ReflectionFractalSeat) (k : ℕ)
    (e : EdgeAt S k) :
    {x : EdgeAt S (k + 1) // parent S k x = e} ≃ Fin S.patternSize where
  toFun x := x.1.2 (Fin.last k)
  invFun i := ⟨⟨e.1, extendPath S e.2 i⟩, by
    refine Prod.ext rfl ?_
    funext j
    exact extendPath_castSucc S e.2 i j⟩
  left_inv x := by
    obtain ⟨x, hx⟩ := x
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · exact (congrArg Prod.fst hx).symm
    · funext j
      by_cases h : j.val < k
      · show extendPath S e.2 (x.2 (Fin.last k)) j = x.2 j
        rw [show extendPath S e.2 (x.2 (Fin.last k)) j
            = e.2 ⟨j.val, h⟩ from by
          show (if h' : j.val < k then e.2 ⟨j.val, h'⟩
            else x.2 (Fin.last k)) = e.2 ⟨j.val, h⟩
          rw [dif_pos h]]
        have h2 := congrFun (congrArg Prod.snd hx) ⟨j.val, h⟩
        rw [← h2]
        have hfin : Fin.castSucc ⟨j.val, h⟩ = j :=
          Fin.ext (by rw [Fin.val_castSucc])
        show x.2 (Fin.castSucc ⟨j.val, h⟩) = x.2 j
        rw [hfin]
      · have hj : j = Fin.last k := by
          apply Fin.ext
          rw [Fin.val_last]
          have h1 : j.val < k + 1 := j.isLt
          omega
        rw [hj]
        exact extendPath_last S e.2 (x.2 (Fin.last k))
  right_inv i := extendPath_last S e.2 i

/-- The seat's reflection is involutive at every level: the mirror,
applied twice, is the identity — proved from the carried involutions
alone, at the seat, under 475's discipline. -/
theorem reflectAt_involutive (S : ReflectionFractalSeat) (k : ℕ) :
    Function.Involutive (reflectAt S k) := by
  intro x
  refine Prod.ext ?_ ?_
  · exact S.reflectSeed_involutive x.1
  · funext i
    exact S.reflectChild_involutive (x.2 i)

/-- The reflection commutes with the parent map: the mirror of a
child is the child of the mirror. -/
theorem parent_reflectAt (S : ReflectionFractalSeat) (k : ℕ)
    (x : EdgeAt S (k + 1)) :
    parent S k (reflectAt S (k + 1) x) = reflectAt S k (parent S k x) :=
  rfl

/-- Every level-`k` edge has a child at level `k+1`: the parent map
is surjective (the pattern is nonempty, by the seat's hypothesis). -/
theorem parent_surjective (S : ReflectionFractalSeat) (k : ℕ) :
    Function.Surjective (parent S k) := by
  intro e
  refine ⟨(subdivisionEquiv S k).symm (e, ⟨0, S.patternSize_pos⟩), ?_⟩
  have h := congrArg Prod.fst
    ((subdivisionEquiv S k).apply_symm_apply (e, ⟨0, S.patternSize_pos⟩))
  rwa [subdivisionEquiv_apply] at h

/-- **The counting law.** The level-`k` edge count in closed form
from the level-0 count and the pattern size — a theorem of the
generator, from the recursion. -/
theorem card_edgeAt (S : ReflectionFractalSeat) (k : ℕ) :
    Fintype.card (EdgeAt S k) = S.seedCount * S.patternSize ^ k := by
  simp [EdgeAt, Fintype.card_prod, Fintype.card_fin]

/-- The counting law in its recursion form: each level multiplies
the count by the pattern size. -/
theorem card_edgeAt_succ (S : ReflectionFractalSeat) (k : ℕ) :
    Fintype.card (EdgeAt S (k + 1))
      = Fintype.card (EdgeAt S k) * S.patternSize := by
  rw [card_edgeAt, card_edgeAt, pow_succ]
  ring

/-- Every level's edge set is nonempty: the count is positive at
every level. -/
theorem card_edgeAt_pos (S : ReflectionFractalSeat) (k : ℕ) :
    0 < Fintype.card (EdgeAt S k) := by
  rw [card_edgeAt]
  exact Nat.mul_pos S.seedCount_pos (Nat.pow_pos S.patternSize_pos)

/-- **Each parent has exactly `patternSize` children.** The fiber of
the subdivision's parent map over any level-`k` edge has the
pattern's cardinality — self-similarity at the level of counting:
the rule applied to one edge produces exactly the pattern. -/
theorem card_fiber_parent (S : ReflectionFractalSeat) (k : ℕ)
    (e : EdgeAt S k) :
    Fintype.card {x : EdgeAt S (k + 1) // parent S k x = e}
      = S.patternSize := by
  rw [Fintype.card_congr (fiberParentEquiv S k e), Fintype.card_fin]

/-- The seat's stated hypothesis on its carried datum: the datum is
positive (chair P-C3(a)). This is the *only* property of the datum
any brick of this line asserts outside the exam: present, named,
positive, valueless. -/
theorem datum_pos (S : ReflectionFractalSeat) : 0 < S.muFPlanck :=
  S.muFPlanck_pos

/-- **The fence, proved at this brick:** replacing the carried datum
leaves the counting law unchanged. The generator does not see the
datum; the level counts are a function of the generator's data
alone. (The seat on the left is `S` with only its datum fields
replaced — the same generator, another carried datum.) -/
theorem withMuF_card_edgeAt (S : ReflectionFractalSeat) (μ : ℝ)
    (hμ : 0 < μ) (k : ℕ) :
    Fintype.card
        (EdgeAt ({ S with muFPlanck := μ, muFPlanck_pos := hμ }
          : ReflectionFractalSeat) k)
      = S.seedCount * S.patternSize ^ k :=
  card_edgeAt _ k

/-- **The fence, proved at this brick:** replacing the carried datum
leaves the seat's reflection unchanged, at every level. -/
theorem withMuF_reflectAt (S : ReflectionFractalSeat) (μ : ℝ)
    (hμ : 0 < μ) (k : ℕ) (x : EdgeAt S k) :
    reflectAt ({ S with muFPlanck := μ, muFPlanck_pos := hμ }
        : ReflectionFractalSeat) k x
      = reflectAt S k x :=
  rfl

/-- **The doubling generator** (chair P-C2(a)): the seam-reflection
doubling generator, carried in the general seat as one named
instance. One seed edge; each edge reflects into two half-edges —
the child reflection swaps the two halves; the seed reflection is
the identity on the single seam edge; the scaling ratio is `1/2`.

The datum is a *parameter* of the instance (`muF`, with its
positivity hypothesis), not a value assigned by this definition:
the instance is the doubling *family*, one seat per carried datum,
so that no definition in this line assigns μf(planck) a value. -/
noncomputable def doublingSeat (muF : ℝ) (hmuF : 0 < muF) :
    ReflectionFractalSeat where
  seedCount := 1
  seedCount_pos := Nat.one_pos
  patternSize := 2
  patternSize_pos := by norm_num
  reflectSeed := id
  reflectSeed_involutive := fun _ => rfl
  reflectChild := Equiv.swap 0 1
  reflectChild_involutive := by
    intro i
    fin_cases i <;> rfl
  ratio := 1 / 2
  ratio_pos := by norm_num
  muFPlanck := muF
  muFPlanck_pos := hmuF

/-- Exhibit: the doubling generator's level-0 edge count is 1 — the
single seam edge. Finite model data, stated as such. -/
theorem doubling_card_zero (μ : ℝ) (hμ : 0 < μ) :
    Fintype.card (EdgeAt (doublingSeat μ hμ) 0) = 1 := by
  rw [card_edgeAt]
  norm_num [doublingSeat]

/-- Exhibit: the doubling generator's level-1 edge count is 2 — the
seam edge reflected into two half-edges. -/
theorem doubling_card_one (μ : ℝ) (hμ : 0 < μ) :
    Fintype.card (EdgeAt (doublingSeat μ hμ) 1) = 2 := by
  rw [card_edgeAt]
  norm_num [doublingSeat]

/-- Exhibit: the doubling generator's level-2 edge count is 4. -/
theorem doubling_card_two (μ : ℝ) (hμ : 0 < μ) :
    Fintype.card (EdgeAt (doublingSeat μ hμ) 2) = 4 := by
  rw [card_edgeAt]
  norm_num [doublingSeat]

end ThetLogos.PlanckScaleSeatPin
