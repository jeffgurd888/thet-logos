/-
# TorsionLayerPin — torsion as a declared primitive of the TST / wound-string layer

**Scope: ~/workspace/goals/thet-logos-continued-development-and-release/
hidden_files/chairs-sitting-scope-2026-12-28.md, item B1 (fired by Zero
2026-12-28 04:38 EST, "build it"). NO CLAIM. Dial-ineligible (the string
line is dial-ineligible throughout).**

WORKING LABEL: the module name `TorsionLayerPin` is a working label
only — final naming is Zero's hand, per the string pins' standing fence.

THE RULING THIS BRICK EXECUTES (amended W-C1, Zero 2026-12-28): torsion
enters as a DECLARED primitive of the TST / wound-string layer. The
record, exactly: Zero ruled "torsion is Root" at 04:30 EST, doubted it
at 04:32, and amended it at 04:33 EST, verbatim: "amend and promote if
needed." Under the amendment, torsion is seated at THIS layer as
declared data — not at the root (the adjoint pair stays the single
root primitive, 2026-11-26 shape intact), and not derived from
anything below. Promotion to Root is a standing later ruling if the
landed work at this layer warrants it. The precedent is adjacency in
the digital-physics build (Ruling 1, 2026-12-25): a primitive
relation, declared as part of the configuration, derived from nothing,
carrying theorems. This brick is that discipline applied to torsion.

WHAT THE DATUM IS: a `TwistedPattern` is a wound configuration — the
closed pattern `steps : Fin n → Fin 3` of `WoundStringPin` — carrying
a DECLARED twist function `twist : Fin n → ℤ`, one integer per link.
The twist is data, not a function of the steps: it is stapled to
nothing and computed from nothing. The TOTAL TORSION is the sum of
the twist over the ring (§1(a) of the scope); the untwisted
configuration (zero twist datum) has total torsion 0 (§1(b)).

THE (c) VERDICT — STATED BEFORE THE PROOFS, AT FULL RANK: **the
relationship between torsion and the ring-quotient winding is PROVED,
and K-TORSION-RENAMING DOES NOT FIRE.** The relationship is an
ADDITIVE DECOMPOSITION, not an identity (`twistedWinding_eq_add`):
when a pattern's displacement and its total torsion are both
divisible by the tick count `M`, the winding of the twisted step
pattern (steps + twist) is exactly the ring winding plus the torsion
measured in turns, `totalTorsion / M`. And the two numbers are
INDEPENDENT as data, proved by counterexhibit, not asserted:
- torsion is NOT determined by winding — two twisted patterns with
  the same steps (hence the same ring winding at every `M`) carry
  different total torsions (`torsion_not_determined_by_winding`);
- torsion exists with NO winding — the flat pattern with constant
  twist 1 has ring winding 0 and total torsion `n`
  (`torsion_without_winding`);
- winding exists with NO torsion — the untwisted up-ramp has ring
  winding 1 and total torsion 0 (`winding_without_torsion`).
So torsion is not winding relabeled: it is a second, independent
integer datum on the same ring, and the decomposition theorem is the
exact statement of how the two couple when the pattern is twisted.
Honest limit, on the face: the coupling is real — twist contributes
turns to the twisted pattern's winding at exactly `totalTorsion / M`
per the decomposition. Independence is independence of DATA, not
absence of interaction.

FIDELITY FENCES / PRE-NAMED KILLS:
- K-TORSION-RENAMING: judged above — does not fire, on the proved
  counterexhibits. If a future edit weakens
  `torsion_not_determined_by_winding` or either one-sided exhibit,
  the verdict reopens and the brick's claim to a new datum retires
  with it.
- K-TORSION-GEOMETRY: there is no metric, no angle, no frame, no
  coordinate, no connection, and no continuum anywhere in this file.
  "Twist" names declared integer data on a finite ring, nothing more.
  This datum is NOT Einstein–Cartan torsion, NOT the torsion of any
  continuum geometry, and NOT spin torsion (spin torsion stays at its
  Dirac seats, untouched by this brick). Whether this finite datum
  corresponds to any physical torsion is correspondence territory
  (Barriers 01/05) — FRONTIER, untouched, unclaimed.
- K-TORSION-AXIOM: no new axioms. Every theorem below depends only
  on the standard three (propext, Classical.choice, Quot.sound),
  verified at lane grade by `#print axioms`.
- K-WIND-COOL (inherited): this brick seats STATES and compares
  them. It contains no process, no dynamics, no cooling, no fold
  event. A state is not a process.
- K-TST-STRING (standing, armed since 2026-11-28): NOT discharged
  by this brick. The derived-tension road's step 1 is what this
  brick is; step 2 (twisted charge-separated energy) is unscoped
  until this lands, and no text here pre-states it.

STATUS: built at lane grade 2026-12-28. Integration (root import,
census, commit, push) is the parent desk's job, by the standing
one-tree-one-integration rule; this file claims none of it.
-/

import Mathlib.Tactic
import ThetLogos.WoundStringPin

namespace ThetLogos.TorsionLayerPin

open ThetLogos.WoundStringPin

variable {n : ℕ}

/-! ## §1 — the datum: a wound pattern carrying declared twist -/

/-- **A twisted pattern**: a wound configuration — the closed
pattern of `WoundStringPin` — carrying a DECLARED twist function,
one integer per link. The twist is primitive data at this layer
(amended W-C1): it is not computed from the steps, not derived from
the winding, and not constrained by either. -/
structure TwistedPattern (n : ℕ) where
  /-- The closed pattern, exactly `WoundStringPin`'s seat. -/
  steps : Fin n → Fin 3
  /-- The declared torsion datum: twist per link, in ℤ. -/
  twist : Fin n → ℤ

/-- **Total torsion** (scope §B1(a)): the sum of the twist datum
over the whole ring. -/
def totalTorsion (c : TwistedPattern n) : ℤ :=
  ∑ i, c.twist i

/-- **The untwisted configuration**: a closed pattern carrying the
zero twist datum — the wound layer's own states, embedded in this
layer unchanged. -/
def untwisted (s : Fin n → Fin 3) : TwistedPattern n :=
  ⟨s, 0⟩

/-- **The twisted step pattern**: the pattern's integer steps with
the twist datum added link by link. This is the pattern whose
winding the decomposition theorem (§2) computes. -/
def twistedStep (c : TwistedPattern n) : Fin n → ℤ :=
  fun i => ringStep c.steps i + c.twist i

/-- **Twisted winding**: the `WindingRing` quotient of the twisted
step pattern — the winding the ring would report if its steps were
the twisted ones. -/
def twistedWinding (c : TwistedPattern n) (M : ℕ) : ℤ :=
  ThetLogos.winding (twistedStep c) M

/-- **(b) The untwisted configuration has total torsion 0**: the
zero datum sums to zero, at every pattern. -/
theorem totalTorsion_untwisted (s : Fin n → Fin 3) :
    totalTorsion (untwisted s) = 0 := by
  simp [totalTorsion, untwisted]

/-! ## §2 — the (c) relationship: additive decomposition, proved -/

/-- **Sum decomposition**: the twisted step pattern's total is the
open displacement plus the total torsion — the arithmetic heart of
(c), before any quotient is taken. -/
theorem sum_twistedStep (c : TwistedPattern n) :
    ∑ i, twistedStep c i
      = ThetLogos.StringWindingPin.winding c.steps + totalTorsion c := by
  show (∑ i, (ringStep c.steps i + c.twist i))
      = ThetLogos.StringWindingPin.winding c.steps + totalTorsion c
  rw [Finset.sum_add_distrib, sum_ringStep]
  rfl

/-- **THE (c) THEOREM — additive decomposition.** On a twisted
pattern whose displacement is `M * q` and whose total torsion is
`M * r` (the divisibility that makes both quotients exact, carried
as hypotheses exactly as `WindingRing` carries it), the twisted
winding is the ring winding plus the torsion in turns:

  `twistedWinding c M = ringWinding steps M + totalTorsion c / M`.

Torsion and winding are not the same number (§3); this is the exact
statement of how they couple — the twist adds its turns to the
twisted pattern's winding, and nothing else changes. -/
theorem twistedWinding_eq_add (c : TwistedPattern n) (M : ℕ) (q r : ℤ)
    (hM : ((M : ℤ)) ≠ 0)
    (hdisp : ThetLogos.StringWindingPin.winding c.steps = (M : ℤ) * q)
    (htors : totalTorsion c = (M : ℤ) * r) :
    twistedWinding c M
      = ringWinding c.steps M + totalTorsion c / (M : ℤ) := by
  have hsum : ∑ i, twistedStep c i = (M : ℤ) * (q + r) := by
    rw [sum_twistedStep, hdisp, htors]; ring
  have htw : twistedWinding c M = q + r :=
    ThetLogos.winding_eq_of_sum_eq_mul hM hsum
  have hw : ringWinding c.steps M = q :=
    (ringWinding_eq_iff_of_dvd c.steps M q hM ⟨q, hdisp⟩).mpr hdisp
  have ht : totalTorsion c / (M : ℤ) = r := by
    rw [htors]; exact Int.mul_ediv_cancel_left r hM
  rw [htw, hw, ht]

/-- **Consistency with the wound layer**: the twisted winding of
an untwisted configuration IS the ring winding — seating torsion at
this layer changes none of `WoundStringPin`'s numbers when the
datum is zero. -/
theorem twistedWinding_untwisted (s : Fin n → Fin 3) (M : ℕ) :
    twistedWinding (untwisted s) M = ringWinding s M := by
  have hstep : twistedStep (untwisted s) = ringStep s := by
    funext i
    simp [twistedStep, untwisted]
  show ThetLogos.winding (twistedStep (untwisted s)) M = ringWinding s M
  rw [hstep]
  rfl

/-! ## §3 — independence: torsion is not winding relabeled -/

/-- **Constant twist**: a pattern whose every link carries twist
`k` has total torsion `n * k` — the datum scales as a sum should. -/
theorem totalTorsion_const (s : Fin n → Fin 3) (k : ℤ) :
    totalTorsion ⟨s, fun _ => k⟩ = (n : ℤ) * k := by
  simp [totalTorsion, Finset.sum_const]

/-- **K-TORSION-RENAMING counterexhibit, the determination form**:
torsion is not a function of the winding. Two twisted patterns with
the SAME steps — hence the same ring winding at every tick count —
carry different total torsions (0 against `n`). No function of the
pattern, and in particular no function of its winding, computes the
torsion datum. -/
theorem torsion_not_determined_by_winding (hn : 0 < n) (M : ℕ) :
    ∃ c₁ c₂ : TwistedPattern n,
      ringWinding c₁.steps M = ringWinding c₂.steps M
        ∧ totalTorsion c₁ ≠ totalTorsion c₂ := by
  have h1 : totalTorsion ⟨flatPattern (n := n), (0 : Fin n → ℤ)⟩ = 0 := by
    simp [totalTorsion]
  have h2 : totalTorsion ⟨flatPattern (n := n), fun _ => (1 : ℤ)⟩
      = (n : ℤ) := by
    have h := totalTorsion_const (s := flatPattern (n := n)) (k := 1)
    simpa using h
  have hn0 : ((n : ℤ)) ≠ 0 := by exact_mod_cast hn.ne'
  exact ⟨⟨flatPattern (n := n), (0 : Fin n → ℤ)⟩,
    ⟨flatPattern (n := n), fun _ => (1 : ℤ)⟩, rfl, by
    rw [h1, h2]; exact hn0.symm⟩

/-- **Torsion without winding**: the flat pattern (ring winding 0
at every tick count) carrying constant twist 1 has total torsion
`n ≠ 0`. The torsion datum lives where the winding is silent. -/
theorem torsion_without_winding (_hn : 0 < n) (M : ℕ) :
    ∃ c : TwistedPattern n,
      ringWinding c.steps M = 0 ∧ totalTorsion c = (n : ℤ) :=
  ⟨⟨flatPattern (n := n), fun _ => (1 : ℤ)⟩, ringWinding_flat M, by
    have h := totalTorsion_const (s := flatPattern (n := n)) (k := 1)
    simpa using h⟩

/-- **Winding without torsion**: the untwisted up-ramp has ring
winding 1 at the seat's own turn and total torsion 0. The winding
lives where the torsion datum is silent. The two exhibits together
are the independence of the data, in both directions. -/
theorem winding_without_torsion (hn : 0 < n) :
    ∃ c : TwistedPattern n,
      ringWinding c.steps n = 1 ∧ totalTorsion c = 0 :=
  ⟨untwisted (upPattern (n := n)), ringWinding_up hn,
    totalTorsion_untwisted _⟩

/-! ## §4 — the datum's own arithmetic -/

/-- **Negation**: negating the twist datum link by link negates
the total torsion — the datum's sign is the total's sign. -/
theorem totalTorsion_neg (c : TwistedPattern n) :
    totalTorsion ⟨c.steps, -c.twist⟩ = -totalTorsion c := by
  simp [totalTorsion, Finset.sum_neg_distrib]

/-- **Reindexing invariance**: the total torsion does not depend
on how the ring's links are labeled — relabeling the twist by any
equivalence of the link set leaves the total unchanged. The total
is a property of the ring, not of the labeling (the same discipline
as `ringWinding_comp_equiv` one layer down). -/
theorem totalTorsion_comp_equiv (c : TwistedPattern n)
    (e : Fin n ≃ Fin n) :
    totalTorsion ⟨c.steps, c.twist ∘ e⟩ = totalTorsion c :=
  Equiv.sum_comp e c.twist

/-- **Concrete decomposition check**: the up-ramp carrying
constant twist 1, at the seat's own turn `M = n`, has twisted
winding exactly 2 — one turn of winding plus one turn of torsion,
as `twistedWinding_eq_add` says it must. The decomposition theorem
with numbers in it. -/
theorem twistedWinding_up_one (hn : 0 < n) :
    twistedWinding ⟨upPattern (n := n), fun _ => (1 : ℤ)⟩ n = 2 := by
  have hM0 : ((n : ℤ)) ≠ 0 := by exact_mod_cast hn.ne'
  have hdisp : ThetLogos.StringWindingPin.winding (upPattern (n := n))
      = (n : ℤ) := by
    have h := sum_ringStep (upPattern (n := n))
    rw [← h]
    calc ∑ i, ringStep (upPattern (n := n)) i
        = ∑ _i : Fin n, (1 : ℤ) :=
          Finset.sum_congr rfl (fun i _ => rfl)
      _ = (n : ℤ) := by simp
  have hsum : ∑ i, twistedStep ⟨upPattern (n := n), fun _ => (1 : ℤ)⟩ i
      = ((n : ℤ)) * 2 := by
    rw [sum_twistedStep]
    show ThetLogos.StringWindingPin.winding (upPattern (n := n))
        + totalTorsion ⟨upPattern (n := n), fun _ => (1 : ℤ)⟩
        = ((n : ℤ)) * 2
    rw [hdisp, totalTorsion_const]
    ring
  exact ThetLogos.winding_eq_of_sum_eq_mul hM0 hsum

end ThetLogos.TorsionLayerPin
