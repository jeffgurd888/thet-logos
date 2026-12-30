import ThetLogos.TetsiteGraphPin
import ThetLogos.TetsiteReadoutPin

/-!
# ThetLogos.FoldThenCoolPin — fold-then-cool as declared state
operations over the configuration seat

**Commission: the fold-then-cool brick, fired by Zero
2026-12-29 as the second half of "both" (T-RESTR-3 +
fold-then-cool), scoped by the wound-string scope §8
(`hidden_files/wound-string-scope-2026-12-25.md`), the header
of `ThetLogos.WoundStringPin`, and the DP-C1/C2/C3 rulings in
`ThetLogos.TetsiteGraphPin`'s header (RULED 2026-12-28).
DP-C3's second clarification governs the construction: the
fold-then-cool process may *use* the DP-C3 operation
`flipSeq` but may not redefine it — `flipSeq` is used below
exactly as `TetsiteGraphPin` states it, unmodified. NO CLAIM.
Dial-ineligible.**

## What this brick is

Zero's pre-registered order — **fold (by spin torsion), then
cool, the cooling locking the folded pattern in** — stated at
the only layer this tree currently seats for it: **declared
state operations and their ordering / reachability content**.
A process state is a `TetsiteConfiguration` together with a
declared lock flag (`FTCState`). Two operations are declared:

- `fold l` — apply the certified flip sequence `l` (DP-C3's
  `flipSeq`) to the configuration's adjacency, *unless the
  state is locked*, in which case the fold is the identity;
- `cool` — set the lock flag, leaving the configuration
  untouched.

The theorems then prove the ordering content, in full:

- **cool first absorbs the fold** (`coolThenFold_eq`): cool,
  then fold, is just cool — the fold can no longer move
  anything.
- **fold first reaches the folded pattern, locked**
  (`foldThenCool_cfg_unlocked`): fold, then cool, ends at
  the flipped configuration with the lock set.
- **the orders genuinely differ** whenever the fold actually
  moves the configuration (`foldThenCool_ne_coolThenFold`),
  and this is not vacuous: at the exhibited two-site
  configuration the fold provably moves
  (`exhibit_fold_moves`), so the two orders provably end at
  different locked states there.
- **locking is permanent inside this operation algebra**
  (`locked_cfg_invariant`): from any locked state, every
  reachable state has the *same* configuration — the pattern
  present at cooling time is the pattern of every
  continuation. Read with the previous items, this is the
  exact content of "cooling locks the pattern in" at this
  layer: fold-first locks the *folded* pattern (every
  continuation keeps it, `foldThenCool_persists`), while
  cool-first locks the *unfolded* pattern and makes the
  folded pattern **unreachable**
  (`coolFirst_folded_unreachable`).

## Fences, carried on the face

- **K-DP-DYNAMICS-SMUGGLE — fenced, not fired.** These are
  operations *on states* and theorems about their
  composition and reachability. There is no transition law,
  no time, no update rule, and no claim — anywhere in this
  file — that any configuration ever *becomes* another in
  any physical or temporal sense. `Reach` is reachability in
  the declared operation graph, a finite combinatorial
  statement, not dynamics.
- **"Fold by spin torsion" — the reading, disclosed.** At
  this layer the fold is a *declared* certified flip
  sequence: adjacency flips of the DP-C3 kind. No torsion
  carrier is constructed here and none is claimed:
  `WoundStringPin`'s chair W-C1 stands as ruled (winding
  only; torsion stays at its Dirac seats), and
  **K-WIND-JOIN** remains armed — nothing in this file joins
  torsion to the string or to this seat. The theorems are
  proved for *every* certified flip sequence, so the
  ordering content does not depend on which flips a future
  torsion construction would supply.
- **The W-8 tension, carried as §8.2 requires.** At the one
  seat where winding meets Gibbs weights, cooling
  *suppresses* winding at equilibrium
  (`StringWindingPin` W-8, "cold unwinds"). The `cool`
  operation here is **not** a Gibbs statement, not an
  equilibrium statement, and not a thermal statement of any
  kind: it is a declared lock on a state, and "locking" in
  every theorem above means exactly "a fixed point of the
  declared fold operation". This module states **no Gibbs
  clause at any seat, no equilibrium claim, and nothing that
  contradicts W-8**. Zero's ordering survives here precisely
  in the form §8 said it could: as a statement about an
  operation order, not about equilibrium cooling.
- **K-WIND-TRIVIAL — armed, tripwire discharged at the
  exhibit.** The separation theorem is conditional on the
  fold moving the configuration; the exhibit
  (`exhibit_fold_moves`, two sites, empty adjacency, one
  certified flip) discharges that hypothesis concretely, so
  the ordering content does not collapse to triviality at
  the exhibited seat. Where a fold does not move a
  configuration, the two orders agree — the module says so
  by the shape of its hypotheses rather than hiding it.
- **K-STRING-KNOT / K-STRING-PHYS / K-TST-MATTER — armed,
  untouched.** No knot type, no physical string, no matter:
  a configuration of declared adjacencies is none of those,
  and no text here calls it so.
- **K-DP-AXIOM** — no new axioms; every theorem checks
  against `[propext, Classical.choice, Quot.sound]` only.

**Grade: finite operation algebra over a landed seat —
definitions and bookkeeping/order theorems. NO CLAIM.
DIAL-INELIGIBLE. Dials 1/4, moved 0.**
-/

open Classical

namespace ThetLogos

/-! ## The process state and the two declared operations -/

/-- **A process state**: a configuration together with a
declared lock flag. The flag is data of this process layer
only — it carries no thermal, Gibbs, or equilibrium meaning
(see the module header, the W-8 fence). -/
structure FTCState (Ω : Type u) [ThetDomain Ω] [Fintype Ω] where
  /-- The configuration carried by the state. -/
  cfg : TetsiteConfiguration Ω
  /-- The lock flag: `true` once the state has been cooled. -/
  locked : Bool

/-- **The fold operation** (declared): apply the certified
flip sequence `l` to the configuration by DP-C3's `flipSeq`
— used, not redefined — unless the state is locked, in
which case the fold is the identity on states. The lock is
absorbing *by declaration*: that absorption is the entire
content of "locking" at this layer. -/
def FTCState.fold {Ω : Type u} [ThetDomain Ω] [Fintype Ω]
    (s : FTCState Ω) (l : List (FlipStep s.cfg)) : FTCState Ω :=
  if s.locked then s else ⟨s.cfg.flipSeq l, false⟩

/-- **The cool operation** (declared): set the lock flag,
leaving the configuration untouched. A state operation, not
a thermal process (module header, W-8 fence). -/
def FTCState.cool {Ω : Type u} [ThetDomain Ω] [Fintype Ω]
    (s : FTCState Ω) : FTCState Ω :=
  ⟨s.cfg, true⟩

/-- **Fold, then cool** — Zero's pre-registered order, as a
composite of the two declared operations. -/
def foldThenCool {Ω : Type u} [ThetDomain Ω] [Fintype Ω]
    (s : FTCState Ω) (l : List (FlipStep s.cfg)) : FTCState Ω :=
  (s.fold l).cool

/-- **Cool, then fold** — the reverse order, for comparison. -/
def coolThenFold {Ω : Type u} [ThetDomain Ω] [Fintype Ω]
    (s : FTCState Ω) (l : List (FlipStep s.cfg)) : FTCState Ω :=
  s.cool.fold l

/-! ## The operations' basic algebra -/

/-- Cooling does not touch the configuration. -/
theorem FTCState.cool_cfg {Ω : Type u} [ThetDomain Ω]
    [Fintype Ω] (s : FTCState Ω) : s.cool.cfg = s.cfg :=
  rfl

/-- Cooling sets the lock. -/
theorem FTCState.cool_locked {Ω : Type u} [ThetDomain Ω]
    [Fintype Ω] (s : FTCState Ω) : s.cool.locked = true :=
  rfl

/-- Cooling is idempotent: cooling a cooled state changes
nothing. -/
theorem FTCState.cool_idempotent {Ω : Type u} [ThetDomain Ω]
    [Fintype Ω] (s : FTCState Ω) : s.cool.cool = s.cool :=
  rfl

/-- **The lock absorbs the fold**: on a locked state, the
fold operation is the identity. This is the declared
meaning of "locked" — a fixed point of the fold. -/
theorem FTCState.fold_of_locked {Ω : Type u} [ThetDomain Ω]
    [Fintype Ω] (s : FTCState Ω) (hs : s.locked = true)
    (l : List (FlipStep s.cfg)) : s.fold l = s := by
  simp [FTCState.fold, hs]

/-- On an unlocked state, the fold's configuration is the
flipped configuration, and the state stays unlocked. -/
theorem FTCState.fold_cfg_of_unlocked {Ω : Type u}
    [ThetDomain Ω] [Fintype Ω] (s : FTCState Ω)
    (hs : s.locked = false) (l : List (FlipStep s.cfg)) :
    (s.fold l).cfg = s.cfg.flipSeq l ∧ (s.fold l).locked = false := by
  simp [FTCState.fold, hs]

/-- The fold never changes the site index type: folding
acts on the declared adjacency only (it is `flipSeq`, which
rebuilds the configuration over the same index type — the
content that lets one flip list typecheck along a whole
operation sequence). -/
theorem FTCState.fold_iota {Ω : Type u} [ThetDomain Ω]
    [Fintype Ω] (s : FTCState Ω) (l : List (FlipStep s.cfg)) :
    (s.fold l).cfg.ι = s.cfg.ι := by
  by_cases hs : s.locked
  · rw [FTCState.fold_of_locked s hs l]
  · have hs' : s.locked = false := by
      cases h : s.locked with
      | false => rfl
      | true => exact absurd h hs
    have h1 := (FTCState.fold_cfg_of_unlocked s hs' l).1
    have hι : (s.fold l).cfg.ι = (s.cfg.flipSeq l).ι :=
      congrArg (fun C : TetsiteConfiguration Ω => C.ι) h1
    exact hι

/-! ## The two orders -/

/-- **Cool, then fold, is just cool**: the fold after
cooling is absorbed by the lock, whatever the flip sequence.
The reverse order locks the *unfolded* pattern. -/
theorem coolThenFold_eq {Ω : Type u} [ThetDomain Ω]
    [Fintype Ω] (s : FTCState Ω) (l : List (FlipStep s.cfg)) :
    coolThenFold s l = s.cool :=
  FTCState.fold_of_locked s.cool rfl l

/-- **Fold, then cool, on an unlocked state**: the composite
ends at the flipped configuration, locked. The folded
pattern is what the lock takes hold of. -/
theorem foldThenCool_of_unlocked {Ω : Type u} [ThetDomain Ω]
    [Fintype Ω] (s : FTCState Ω) (hs : s.locked = false)
    (l : List (FlipStep s.cfg)) :
    foldThenCool s l = ⟨s.cfg.flipSeq l, true⟩ := by
  have h := (FTCState.fold_cfg_of_unlocked s hs l).1
  show (s.fold l).cool = _
  rw [show (s.fold l).cool = ⟨(s.fold l).cfg, true⟩ from rfl, h]

/-- **The orders differ whenever the fold moves the
configuration.** Fold-first locks the folded pattern;
cool-first locks the unfolded one; if those configurations
differ, so do the two composite states. (The hypothesis is
the non-triviality of the chosen fold — discharged
concretely at the exhibit below.) -/
theorem foldThenCool_ne_coolThenFold {Ω : Type u}
    [ThetDomain Ω] [Fintype Ω] (s : FTCState Ω)
    (hs : s.locked = false) (l : List (FlipStep s.cfg))
    (hmove : s.cfg.flipSeq l ≠ s.cfg) :
    foldThenCool s l ≠ coolThenFold s l := by
  rw [foldThenCool_of_unlocked s hs l, coolThenFold_eq]
  intro h
  apply hmove
  have hcfg := congrArg FTCState.cfg h
  exact hcfg

/-! ## Reachability in the declared operation graph -/

/-- **Reachability by the declared operations**: `t` is
reachable from `s` by a finite sequence of folds and cools.
A combinatorial statement about the operation graph — not a
transition law, not time, not dynamics
(K-DP-DYNAMICS-SMUGGLE, module header). -/
inductive FTCReach {Ω : Type u} [ThetDomain Ω] [Fintype Ω] :
    FTCState Ω → FTCState Ω → Prop
  | refl (s : FTCState Ω) : FTCReach s s
  | fold {s t : FTCState Ω} (h : FTCReach s t)
      (l : List (FlipStep t.cfg)) : FTCReach s (t.fold l)
  | cool {s t : FTCState Ω} (h : FTCReach s t) :
      FTCReach s t.cool

/-- Reachability is transitive (concatenation of operation
sequences). -/
theorem FTCReach.trans {Ω : Type u} [ThetDomain Ω] [Fintype Ω]
    {s t u : FTCState Ω} (h₁ : FTCReach s t) (h₂ : FTCReach t u) :
    FTCReach s u := by
  induction h₂ with
  | refl => exact h₁
  | fold h l ih => exact FTCReach.fold ih l
  | cool h ih => exact FTCReach.cool ih

/-- **Locking is permanent.** From a locked state, every
reachable state carries the *same* configuration (and stays
locked): no sequence of the declared operations moves a
cooled pattern. This is the reachability form of "cooling
locks the pattern in" — inside this operation algebra, and
nowhere else (module header). -/
theorem locked_cfg_invariant {Ω : Type u} [ThetDomain Ω]
    [Fintype Ω] {s t : FTCState Ω} (hs : s.locked = true)
    (h : FTCReach s t) : t.cfg = s.cfg ∧ t.locked = true := by
  induction h with
  | refl => exact ⟨rfl, hs⟩
  | fold h l ih =>
      obtain ⟨hcfg, hlock⟩ := ih
      rw [FTCState.fold_of_locked _ hlock]
      exact ⟨hcfg, hlock⟩
  | cool h ih =>
      obtain ⟨hcfg, hlock⟩ := ih
      exact ⟨hcfg.trans rfl, rfl⟩

/-- **What fold-first preserves.** After fold-then-cool,
*every* continuation keeps the folded configuration: the
folded pattern is locked in, permanently, inside the
operation algebra. -/
theorem foldThenCool_persists {Ω : Type u} [ThetDomain Ω]
    [Fintype Ω] (s : FTCState Ω) (hs : s.locked = false)
    (l : List (FlipStep s.cfg)) {t : FTCState Ω}
    (h : FTCReach (foldThenCool s l) t) :
    t.cfg = s.cfg.flipSeq l := by
  have hlock : (foldThenCool s l).locked = true := rfl
  have hcfg : (foldThenCool s l).cfg = s.cfg.flipSeq l := by
    rw [foldThenCool_of_unlocked s hs l]
  exact (locked_cfg_invariant hlock h).1.trans hcfg

/-- **What cool-first loses.** After cool-then-fold (which
is just cool), the folded configuration is *unreachable* by
any sequence of the declared operations, whenever the fold
would have moved the configuration: the lock took the
unfolded pattern, and the folded one is no longer in the
operation graph's future. -/
theorem coolFirst_folded_unreachable {Ω : Type u}
    [ThetDomain Ω] [Fintype Ω] (s : FTCState Ω)
    (l : List (FlipStep s.cfg))
    (hmove : s.cfg.flipSeq l ≠ s.cfg) {t : FTCState Ω}
    (ht : t.cfg = s.cfg.flipSeq l) :
    ¬ FTCReach (coolThenFold s l) t := by
  intro h
  rw [coolThenFold_eq] at h
  have hinv := (locked_cfg_invariant rfl h).1
  exact hmove (ht.symm.trans hinv)

/-! ## The exhibit: the fold genuinely moves a configuration -/

/-- **The exhibited configuration**: two sites over the Bool
domain, every site the flat-charge Tetsite, empty declared
adjacency. -/
noncomputable def exhibitCfg : TetsiteConfiguration Bool where
  ι := Fin 2
  finite := inferInstance
  site := fun _ => tetsiteBoolFlatCharge
  adj := ⊥

/-- The first exhibited site, as an element of the
exhibited configuration's index type. -/
def exhibitSite0 : exhibitCfg.ι := (0 : Fin 2)

/-- The second exhibited site. -/
def exhibitSite1 : exhibitCfg.ι := (1 : Fin 2)

/-- **The exhibited flip step**: the pair of the two
exhibited sites, with its distinctness certificate. -/
def exhibitStep : FlipStep exhibitCfg :=
  ⟨(exhibitSite0, exhibitSite1), by
    show (0 : Fin 2) ≠ 1
    decide⟩

/-- **The exhibited fold moves the configuration**
(K-WIND-TRIVIAL's tripwire at this seat): after the flip,
the two exhibited sites are adjacent; before it, they are
not. So the separation theorem's hypothesis is discharged
concretely, and the ordering content of this brick does not
collapse at the exhibited seat. -/
theorem exhibit_fold_moves :
    exhibitCfg.flipSeq [exhibitStep] ≠ exhibitCfg := by
  have hflip : (exhibitCfg.flipSeq [exhibitStep]).adj.Adj
      exhibitStep.1.1 exhibitStep.1.2 := by
    have hab := toggleGraph_adj_ab exhibitCfg.adj exhibitStep.2
    exact hab.mpr (by
      intro hcon
      exact hcon)
  have hne : (exhibitCfg.flipSeq [exhibitStep]).adj ≠ ⊥ := by
    intro hg
    rw [hg] at hflip
    exact hflip
  have hbot : exhibitCfg.adj = ⊥ := rfl
  intro h
  have hprop := congrArg
    (fun C : TetsiteConfiguration Bool =>
      C.adj = (⊥ : SimpleGraph C.ι)) h
  exact hne (hprop.symm ▸ hbot)

/-- **The exhibited separation**: at the exhibited
configuration, unlocked, fold-then-cool and cool-then-fold
end at different states — the ordering content, exhibited,
not just conditional. -/
theorem exhibit_orders_differ :
    foldThenCool ⟨exhibitCfg, false⟩ [exhibitStep]
      ≠ coolThenFold ⟨exhibitCfg, false⟩ [exhibitStep] :=
  foldThenCool_ne_coolThenFold ⟨exhibitCfg, false⟩ rfl
    [exhibitStep] exhibit_fold_moves

end ThetLogos
