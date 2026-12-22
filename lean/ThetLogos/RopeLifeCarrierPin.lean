/-
# RopeLifeCarrierPin — the finite carrier of the rope-life seat (Seat R-1)

**Lane grade only — built in an isolated worktree, not integrated, not in
the census. NO CLAIM. Dials 1/4, moved 0.**

**Scope: ~/workspace/proactivity/rope-life-seat-scope-2026-12-21.md
§4, brick R-1 (the finite carrier: link states, window, band, threshold);
§2 (the finite carrier), §5 (kill guards), §6 (chairs R-C1/R-C2/R-C3,
defaults govern — Zero fired on the defaults).**

**Adopted-definition citation:
~/workspace/proactivity/rope-life-copying-operation-DRAFT-2026-12-21.md
§1 (the adopted B-20 definition; fixed meaning, never reinterpreted —
the definition at that draft was ADOPTED as the fixed meaning by Zero's
B-20 ruling of 2026-12-21, with Q1–Q8 settled and K-L1…K-L5 standing).**

THE SEAT: a finite open line of links indexed by `Fin n`, each link
carrying exactly the pair `(η, τ)` — a defect value `η` and an integer
twist `τ` — and nothing else. A configuration is a function
`Fin n → LinkState`. There is no site object, no line object beyond the
configuration, and no closure: the line is open at both ends, and no
wrapped, joined, or cyclic variant of the carrier is defined here.

CHAIRS / DEFAULTS NAMED ON THE FACE (Zero fired on the defaults of
scope §6):
- R-C1 default (a): the defect datum is a seat-built minimal finite
  defect type, `DefectVal k = Option (Fin k)` — `k` non-neutral values
  plus the neutral value `none` (`neutralVal`), the size `k` a named
  parameter of the seat. This is named as an INSTANTIATION of the
  definition's defect datum, not as a discovery about it: nothing in
  this brick depends on any defect arithmetic or structure beyond
  "finite set with a distinguished neutral value".
- R-C2 default (a): the bench chain idiom — configurations are
  `Fin n → LinkState`, in the idiom of F1 and the gauge line.
- R-C3 default (a): `τ : ℤ`, the integer lift, with the window carried
  as a hypothesis — here `InWindow W c`, the predicate
  `∀ i, |(c i).twist| ≤ W` for a named parameter `W`. No mod-turn
  reduction anywhere (B-12).

NAMED PARAMETERS OF THE CARRIER (all given, none derived): `W` the
twist window; `β` the backlash band width — a link is in-band when
`|τ| ≤ β` (`InBand`), out-of-band when `β < |τ|` (`OutBand`), and
`β = 0` is allowed; `θ` the knot threshold, named in the K-L1 guard
below. The knot itself, the gate, and the copying step are later
bricks (R-2, R-3); this brick is the carrier only.

WHAT THIS BRICK PROVES:
  1. out-of-band is exactly not-in-band (`outBand_iff_not_inBand`),
     and the band is monotone in its width (`inBand_mono`);
  2. the threshold face of K-L1 in lemma form (`outBand_of_threshold`):
     at or above a threshold `θ` strictly above the band width `β`, a
     link is out-of-band;
  3. the derived readouts are functions of the distribution alone
     (`totalTwist_congr`, `torsionDiff_congr`): two configurations
     agreeing linkwise on twist have equal total twist and equal
     torsion differences — the B-13 discipline in theorem form;
  4. the interior reading of a torsion difference
     (`torsionDiff_interior`): away from the ends, the difference at
     `i` is the difference of the two neighbouring link twists;
  5. the defect type has exactly `k + 1` values (`defectVal_card`),
     and at any positive size it has a non-neutral value
     (`exists_non_neutral`);
  6. the window bounds the total twist (`totalTwist_abs_le_of_inWindow`):
     a configuration in window `W ≥ 0` has `|totalTwist c| ≤ n * W`.

PRE-REGISTERED KILLS — REGISTRATION AND ARMING ON THIS BRICK'S FACE:
- **K-L1 REGISTERED here** (scope §5; definition §4): the threshold
  collapses into the band. The seat's regime is `β < θ`, carried as an
  explicit hypothesis wherever needed (see `outBand_of_threshold`,
  whose hypothesis is exactly `β < θ`); an instantiation with
  `θ ≤ β` fires K-L1 on its face — slack would count as knot,
  templates would be everywhere, and copying would name unconstrained
  rewriting of neutral loci. No instantiation with `θ ≤ β` is made
  in this brick.
- **K-ROPE-STATE-SMUGGLE ARMED here** (scope §5): length, slack, or
  total twist appearing anywhere in the line as stored configuration
  data — a field, a component of the link state, a parameter of a
  step — rather than as a quantity computed from the distribution,
  fires it. In this brick the discipline holds on its face: the link
  state is exactly the pair `(η, τ)`, and total twist and torsion
  differences are computed functions of the distribution, never stored
  data; the congruence theorems (3) above are that discipline in
  theorem form.

FENCES ON THE FACE:
- B-13: the distribution is the state — the whole configuration
  `Fin n → LinkState` is all the state there is; readouts are computed
  from it, never stored beside it.
- B-38: the link state is the pair `(η, τ)` — defect value and twist,
  exactly the two fields of `LinkState`, no third field.
- B-18: no gravity datum anywhere in the brick — gravity is neither
  read nor written here; it appears in no carrier datum, no predicate,
  and no readout of this brick.
- No physical claim: this seat is a finite combinatorial carrier of
  integers and defect values. It claims nothing about any physical
  system — rope, string, molecule, organism — performing, resembling,
  or being alive by any operation on it.
- NO CLAIM, dials 1/4 moved 0. **K-TST-STRING stays armed and
  untouched** — nothing here is a TST string, and this brick neither
  discharges nor engages that kill.
-/

import Mathlib.Tactic

namespace ThetLogos.RopeLifeCarrierPin

variable {k n : ℕ}

/-- The seat's defect datum under R-C1 default (a): `k` non-neutral
values plus the neutral value. An instantiation, named as such. -/
abbrev DefectVal (k : ℕ) : Type := Option (Fin k)

/-- The distinguished neutral defect value `η₀`. -/
def neutralVal (k : ℕ) : DefectVal k := none

/-- The link state (B-38): the pair `(η, τ)` of a defect value and an
integer twist, and nothing else. -/
structure LinkState (k : ℕ) where
  defect : DefectVal k
  twist : ℤ
  deriving DecidableEq

/-- In-band (B-14): a link is in-band at band width `β` when
`|τ| ≤ β`. -/
def InBand (β : ℤ) (s : LinkState k) : Prop := |s.twist| ≤ β

/-- Out-of-band (B-14): a link is out-of-band at band width `β` when
`β < |τ|`. -/
def OutBand (β : ℤ) (s : LinkState k) : Prop := β < |s.twist|

/-- In-window (R-C3 default (a)): a configuration is in window `W`
when every link's twist satisfies `|τ| ≤ W`. The window is a
hypothesis on configurations, not a type-level quotient. -/
def InWindow (W : ℤ) (c : Fin n → LinkState k) : Prop :=
  ∀ i, |(c i).twist| ≤ W

/-- Total twist: a derived readout, computed as a function of the
configuration's distribution, never stored data. -/
def totalTwist (c : Fin n → LinkState k) : ℤ := ∑ i, (c i).twist

/-- The twist at a natural-number index, read as `0` off the end of
the line: the extension of the twist distribution by `0` used to
state torsion differences at the boundary. A computed function of
the configuration. -/
def twistExt (c : Fin n → LinkState k) (i : ℕ) : ℤ :=
  if h : i < n then (c ⟨i, h⟩).twist else 0

/-- The local torsion reading at `i`: the finite difference
`τ_{i+1} − τᵢ` of the twist distribution, computed from the
configuration and from nothing else. -/
def torsionDiff (c : Fin n → LinkState k) (i : ℕ) : ℤ :=
  twistExt c (i + 1) - twistExt c i

/-- Out-of-band is exactly not-in-band. -/
theorem outBand_iff_not_inBand (β : ℤ) (s : LinkState k) :
    OutBand β s ↔ ¬ InBand β s := by
  unfold OutBand InBand
  exact not_le.symm

/-- The band is monotone in its width: in-band at `β` implies
in-band at any `β' ≥ β`. -/
theorem inBand_mono {β β' : ℤ} (h : β ≤ β') (s : LinkState k) :
    InBand β s → InBand β' s := by
  intro hs
  unfold InBand at hs ⊢
  exact le_trans hs h

/-- The K-L1 face in lemma form: under the seat's regime hypothesis
`β < θ`, a link at or above the threshold `θ` is out-of-band. An
instantiation with `θ ≤ β` cannot use this lemma and fires K-L1 on
its face. -/
theorem outBand_of_threshold {β θ : ℤ} (h : β < θ) (s : LinkState k) :
    θ ≤ |s.twist| → OutBand β s := by
  intro hs
  unfold OutBand
  exact lt_of_lt_of_le h hs

/-- Total twist is a function of the distribution: configurations
agreeing linkwise on twist have equal total twist (B-13). -/
theorem totalTwist_congr {c c' : Fin n → LinkState k}
    (h : ∀ i, (c i).twist = (c' i).twist) :
    totalTwist c = totalTwist c' := by
  unfold totalTwist
  exact Finset.sum_congr rfl (fun i _ => h i)

/-- Torsion differences are functions of the distribution:
configurations agreeing linkwise on twist have equal torsion
differences at every index (B-13). -/
theorem torsionDiff_congr {c c' : Fin n → LinkState k}
    (h : ∀ i, (c i).twist = (c' i).twist) (i : ℕ) :
    torsionDiff c i = torsionDiff c' i := by
  have hext : ∀ j : ℕ, twistExt c j = twistExt c' j := by
    intro j
    unfold twistExt
    split
    · exact h _
    · rfl
  unfold torsionDiff
  rw [hext (i + 1), hext i]

/-- The interior reading of a torsion difference: when `i + 1` is
still a link of the line, the difference at `i` is the difference of
the two neighbouring link twists. -/
theorem torsionDiff_interior {c : Fin n → LinkState k} {i : ℕ}
    (h : i + 1 < n) :
    torsionDiff c i =
      (c ⟨i + 1, h⟩).twist - (c ⟨i, Nat.lt_of_succ_lt h⟩).twist := by
  have hi : i < n := Nat.lt_of_succ_lt h
  unfold torsionDiff twistExt
  rw [dif_pos h, dif_pos hi]

/-- The defect type has exactly `k + 1` values: `k` non-neutral
values plus the neutral. -/
theorem defectVal_card (k : ℕ) : Fintype.card (DefectVal k) = k + 1 := by
  show Fintype.card (Option (Fin k)) = k + 1
  rw [Fintype.card_option, Fintype.card_fin]

/-- At any positive size, the defect type has a non-neutral value. -/
theorem exists_non_neutral {k : ℕ} (hk : 0 < k) :
    ∃ η : DefectVal k, η ≠ neutralVal k := by
  refine ⟨some ⟨0, hk⟩, ?_⟩
  simp [neutralVal]

/-- The window bounds the total twist: a configuration in window
`W ≥ 0` has `|totalTwist c| ≤ n * W`. -/
theorem totalTwist_abs_le_of_inWindow {W : ℤ} {c : Fin n → LinkState k}
    (hW : 0 ≤ W) (hc : InWindow W c) :
    |totalTwist c| ≤ n * W := by
  calc |totalTwist c|
      ≤ ∑ i, |(c i).twist| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, W := Finset.sum_le_sum (fun i _ => hc i)
    _ = n * W := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp

end ThetLogos.RopeLifeCarrierPin
