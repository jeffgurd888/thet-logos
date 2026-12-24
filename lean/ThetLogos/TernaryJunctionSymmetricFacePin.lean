/-
# TernaryJunctionSymmetricFacePin — the symmetric face of the Ternary
Winding Junction line (brick J-3)

**Lane grade only — built in an isolated worktree, not integrated, not in
the census. NO CLAIM. Dials 1/4, moved 0.**

**Scope: ~/workspace/proactivity/ternary-winding-junction-scope-2026-12-22.md
§2 (the symmetric face), §3 brick J-3, §5 (guards), §6 (chairs J-C1…J-C8,
defaults govern — Zero fired the line on the defaults 2026-12-22).**

THE SYMMETRIC FACE: all three tubes equal participants, each winding
affecting the other two, no mediator designated. This face's operation
has **no in-tree ancestor** — `TRO.ternary` is directed-shaped (middle
slot conjugated, outer slots not), and nothing in the tree symmetrizes
it. The symmetric law is therefore a **new definition introduced by
this brick**, stated as such: the mediator-symmetrized sum of the
directed law over the three choices of mediating slot (chair J-C5
default (a)),

  `J_sym(A,B,C) = J_dir(A,B,C) + J_dir(B,C,A) + J_dir(C,A,B)`

where the second and third terms are the directed readouts of the two
cyclic re-placements of the junction (`cycJ`). By J-2's closed form the
three terms are `ζ^(w_A − w_B + w_C)`, `ζ^(w_B − w_C + w_A)`,
`ζ^(w_C − w_A + w_B)` — proved here as `symValue_closed`, the
construction made theorem: the forward (directed → symmetric)
correspondence, proved as far as construction reaches. The recovery
direction is the exam's (J-5), not this brick's.

This brick proves: the closed form (`symValue_closed`); **full
slot-permutation invariance** — invariance under the cyclic
re-placement (`symValue_cycJ`) and under the three slot transpositions
(`symValue_swapAB / swapBC / swapAC`), i.e. all of `S₃`, the face's
defining property; the symmetric spectator exhibits (each winding
genuinely enters — `symValue_spikeA_ne / _B_ne / _C_ne`, in J-1's
spike style); and the three-term structure is real, not a relabelling:
at the exhibit `withWinds J 2 0 1` the three mediator terms are the
three pairwise-distinct roots `1, ζ, ζ²`
(`exhibit_terms_pairwise_distinct`) and the symmetric readout there is
`1 + ζ + ζ² = 0` (`symValue_withWinds_two_zero_one`) — a value no
single directed readout at that exhibit takes.

CHAIRS / DEFAULTS NAMED ON THE FACE (scope §6):
- J-C5 default (a): the symmetric law is the mediator-symmetrized sum
  of the directed law. The alternative (b) — an independent symmetric
  operation, searched for first and related by theorem — is NOT
  priced and NOT built; if this default had triggered
  K-JUNCTION-FACE-COSTUME pressure, that search would be the re-price
  (scope §7). It did not: see the kill table.
- J-C1 default (a): the scalar phase map of J-1's seat, order 3.
- J-C8: the face assignment is UNMADE on this brick's face — nothing
  here identifies the symmetric face as identity or as generation;
  the assignment stays unmade unless J-5's recovery conjuncts force
  it (scope §6, J-C8 default).

FENCES ON THE FACE:
- Finite grade only: a finite ring, integer registers, a root of
  unity, proved finite identities. No continuum limit, no field, no
  manifold is built, implied, or promised.
- No physical claim: this face is not a statement about real
  electricity, real tunneling, or any physical system.
- B-45 fence: no `x ↔ p` term is built, implied, or smuggled — a
  winding is not a momentum, and the middle slot's conjugation in the
  directed terms is orientation reversal, not a conjugate variable.
- B-6 grammar only: the pair is built *to* the root adjoint pair's
  grammar (generation ⇄ identity) and to the Tet's mediating office;
  it is not a seat of the root pair or of the Tet, and nothing here
  identifies it as one.
- **K-TST-STRING stays ARMED** — nothing in this brick is a TST
  string, and this brick neither discharges nor engages that kill.

THIS BRICK'S KILL TABLE (scope §5, registration on the face):
- **K-JUNCTION-SPECTATOR — re-tested HERE on the symmetric readout.**
  Fires if the symmetric face's law is independent of any one slot's
  winding. The tests are the spike exhibits of scope §3 (brick J-3):
  for each slot, two triples differing only in that slot's winding
  with different `J_sym` values — the zero triple `withWinds J 0 0 0`
  (readout `3`) against the slot spikes `withWinds J 1 0 0`,
  `withWinds J 0 1 0`, `withWinds J 0 0 1` (readout `2ζ + ζ² ≠ 3`
  each). The verdict is recorded in this lane's build state after the
  build.
- **K-JUNCTION-FACE-COSTUME — tested HERE.** Fires if the symmetric
  face's law, as defined, is the directed law under a slot
  relabelling with no independent content — every symmetric readout
  already a directed readout of a permuted triple AND the
  permutation-invariance theorems holding definitionally with no
  three-term structure. The evidence against, on this face: the
  invariance theorems are NOT definitional (each transposition proof
  passes through the closed form and a genuine rearrangement of three
  distinct exponent terms), and at the exhibit `withWinds J 2 0 1`
  the three mediator terms are pairwise distinct roots while the
  symmetric readout is `0`, a value none of the three terms takes
  (`exhibit_terms_pairwise_distinct`,
  `symValue_withWinds_two_zero_one`). The verdict is recorded in this
  lane's build state after the build.
- **K-JUNCTION-PAIRWISE — stays ARMED, decided only at the J-5
  exam.** Nothing here decides it: the symmetric face's three-term
  structure is the exam's named counter-pressure (scope §5), and it
  is exhibited, not argued.
- **K-JUNCTION-CONJ — noted, stays armed for the exam.** J-2 tested
  it at the seat level (`star ζ ≠ ζ`, `φ(−k) = conj (φ k)`); nothing
  in this brick re-opens it.
- **K-JUNCTION-COSTUME and K-JUNCTION-EXAM-SWAP — J-5**, not engaged
  here. **K-TST0-COSTUME and K-Q2-BUILT-IN — standing**, as on every
  seat: no relabelling, no answer inserted into a definition. The one
  new definition (`symValue`) is a sum of directed readouts — it
  carries no invariant, characterization, or recovery as data.

WHAT THIS BRICK PROVES:
  1. the closed form of the symmetric readout, the scope §2 formula
     (`symValue_closed`) — the forward relation: `J_sym` IS the
     symmetrization of `J_dir`, construction made theorem;
  2. full slot-permutation invariance of `J_sym`: the cyclic
     re-placement and all three transpositions — all of `S₃`
     (`symValue_cycJ`, `symValue_swapAB`, `symValue_swapBC`,
     `symValue_swapAC`);
  3. each winding genuinely enters the symmetric readout: the three
     spike exhibits against the zero triple
     (`symValue_spikeA_ne`, `symValue_spikeB_ne`,
     `symValue_spikeC_ne`, on the value computations
     `symValue_withWinds_zero`, `symValue_withWinds_spikeA/B/C`);
  4. the three-term structure is real: at `withWinds J 2 0 1` the
     mediator terms are pairwise distinct and the symmetric readout
     is `0` (`exhibit_terms_pairwise_distinct`,
     `symValue_withWinds_two_zero_one`).
  Discharges scope obligations O4 (symmetric face) and O5 (symmetric
  half) for brick J-3.
-/

import ThetLogos.TernaryJunctionSeatPin
import ThetLogos.TernaryJunctionDirectedFacePin

namespace ThetLogos.TernaryJunctionSymmetricFacePin

open ThetLogos.TernaryJunctionSeatPin
open ThetLogos.TernaryJunctionDirectedFacePin

variable {n : ℕ}

/-- The cyclic re-placement of the junction's tubes: slot A takes the
old tube B, slot B the old tube C, slot C the old tube A; the seat's
phase and its primitivity are carried unchanged. Under the directed
law this is the second mediator choice (tube C mediates). -/
def cycJ (J : TernaryJunction n) : TernaryJunction n :=
  ⟨J.tubeB, J.tubeC, J.tubeA, J.zeta, J.zeta_prim⟩

/-- The same seat with all three winding registers replaced by the
given values, every other register and the phase carried unchanged:
J-1's spike construction (`tubeWithWind`) applied at all three slots.
The exhibits of this brick are built with it, from the seat — never
hand-built as standalone junction data. -/
def withWinds (J : TernaryJunction n) (a b c : ℤ) : TernaryJunction n :=
  ⟨tubeWithWind J.tubeA a, tubeWithWind J.tubeB b, tubeWithWind J.tubeC c,
    J.zeta, J.zeta_prim⟩

/-- The symmetric readout: the mediator-symmetrized sum of the
directed law over the three choices of mediating slot (chair J-C5
default (a)) — a **new definition**, no in-tree ancestor, stated as
such. The three terms are the directed readouts of the junction, of
its cyclic re-placement (tube C mediating), and of the twice-cycled
junction (tube A mediating). Noncomputable because `dirValue` is
(J-2's disclosure: integer power on `ℂ`); the marker changes no
statement. -/
noncomputable def symValue (J : TernaryJunction n) : ℂ :=
  dirValue J + dirValue (cycJ J) + dirValue (cycJ (cycJ J))

/-- The cyclic re-placement is order 3: cycling three times is the
identity on junction data. -/
theorem cycJ_cycJ_cycJ (J : TernaryJunction n) : cycJ (cycJ (cycJ J)) = J :=
  rfl

/-- The seat's phase satisfies `ζ² + ζ + 1 = 0`: from `ζ³ = 1` and
`ζ ≠ 1`, through the factorization `ζ³ − 1 = (ζ − 1)(ζ² + ζ + 1)`. -/
theorem zeta_sq_add_zeta_add_one (J : TernaryJunction n) :
    J.zeta ^ 2 + J.zeta + 1 = 0 := by
  have h3 : J.zeta ^ 3 = 1 := J.zeta_prim.pow_eq_one
  have hne : J.zeta - 1 ≠ 0 :=
    sub_ne_zero.mpr (J.zeta_prim.ne_one (by norm_num))
  have hfact : (J.zeta - 1) * (J.zeta ^ 2 + J.zeta + 1) = 0 := by
    have h : (J.zeta - 1) * (J.zeta ^ 2 + J.zeta + 1) = J.zeta ^ 3 - 1 := by
      ring
    rw [h, h3, sub_self]
  rcases mul_eq_zero.mp hfact with h | h
  · exact absurd h hne
  · exact h

/-- The seat's squared phase is not `1`: `ζ² = 1` with `ζ³ = 1` would
force `ζ = 1`, against primitivity. -/
theorem zeta_sq_ne_one (J : TernaryJunction n) : J.zeta ^ 2 ≠ 1 := by
  intro h
  have h3 : J.zeta ^ 2 * J.zeta = 1 := by
    have h' : J.zeta ^ 3 = 1 := J.zeta_prim.pow_eq_one
    have e : J.zeta ^ 3 = J.zeta ^ 2 * J.zeta := by ring
    rwa [e] at h'
  rw [h, one_mul] at h3
  exact J.zeta_prim.ne_one (by norm_num) h3

/-- The winding value at `-1` is `ζ²`: `φ(−1) = conj (φ 1) = conj ζ
= ζ²`, by J-2's `windValue_conj` and `zeta_star`. -/
theorem windValue_neg_one (J : TernaryJunction n) :
    windValue J (-1) = J.zeta ^ 2 := by
  have h := windValue_conj J 1
  rw [windValue_one] at h
  rw [h]
  exact zeta_star J

/-- The winding value at `3` is `1`, by the period-3 law of J-1. -/
theorem windValue_three (J : TernaryJunction n) : windValue J 3 = 1 := by
  have h := windValue_period J 0
  rwa [windValue_zero] at h

/-- The closed form of the symmetric readout — the scope §2 formula,
and the forward relation made theorem: `J_sym` is the
symmetrization of `J_dir`, each mediator term in its closed form
(J-2's `dirValue_closed` at the three placements). -/
theorem symValue_closed (J : TernaryJunction n) :
    symValue J = windValue J (J.tubeA.wind - J.tubeB.wind + J.tubeC.wind)
      + windValue J (J.tubeB.wind - J.tubeC.wind + J.tubeA.wind)
      + windValue J (J.tubeC.wind - J.tubeA.wind + J.tubeB.wind) := by
  have h1 : dirValue J
      = windValue J (J.tubeA.wind - J.tubeB.wind + J.tubeC.wind) :=
    dirValue_closed J
  have h2 : dirValue (cycJ J)
      = windValue J (J.tubeB.wind - J.tubeC.wind + J.tubeA.wind) :=
    dirValue_closed (cycJ J)
  have h3 : dirValue (cycJ (cycJ J))
      = windValue J (J.tubeC.wind - J.tubeA.wind + J.tubeB.wind) :=
    dirValue_closed (cycJ (cycJ J))
  unfold symValue
  rw [h1, h2, h3]

/-- Permutation invariance, cyclic generator: the symmetric readout
is unchanged by the cyclic re-placement — its three mediator terms
rotate among themselves (`cycJ_cycJ_cycJ` closes the cycle). -/
theorem symValue_cycJ (J : TernaryJunction n) :
    symValue (cycJ J) = symValue J := by
  unfold symValue
  rw [cycJ_cycJ_cycJ]
  ring

/-- Permutation invariance, transposition A↔B: swapping the first two
slots permutes the three mediator exponents — the B-mediator term and
the A-mediator term exchange, the C-mediator term is fixed — proved
through the closed form, not definitionally. -/
theorem symValue_swapAB (J : TernaryJunction n) :
    symValue (⟨J.tubeB, J.tubeA, J.tubeC, J.zeta, J.zeta_prim⟩ :
      TernaryJunction n) = symValue J := by
  rw [symValue_closed, symValue_closed]
  show windValue J (J.tubeB.wind - J.tubeA.wind + J.tubeC.wind)
      + windValue J (J.tubeA.wind - J.tubeC.wind + J.tubeB.wind)
      + windValue J (J.tubeC.wind - J.tubeB.wind + J.tubeA.wind)
    = windValue J (J.tubeA.wind - J.tubeB.wind + J.tubeC.wind)
      + windValue J (J.tubeB.wind - J.tubeC.wind + J.tubeA.wind)
      + windValue J (J.tubeC.wind - J.tubeA.wind + J.tubeB.wind)
  rw [show J.tubeB.wind - J.tubeA.wind + J.tubeC.wind
        = J.tubeC.wind - J.tubeA.wind + J.tubeB.wind by ring,
      show J.tubeA.wind - J.tubeC.wind + J.tubeB.wind
        = J.tubeB.wind - J.tubeC.wind + J.tubeA.wind by ring,
      show J.tubeC.wind - J.tubeB.wind + J.tubeA.wind
        = J.tubeA.wind - J.tubeB.wind + J.tubeC.wind by ring]
  ring

/-- Permutation invariance, transposition B↔C: derived, not
re-proved — the B↔C swap is the A↔B swap conjugated by the cycle
(the swapped junction is the A↔B swap of the twice-cycled junction,
by the definitions), and the readout is cycle-invariant. -/
theorem symValue_swapBC (J : TernaryJunction n) :
    symValue (⟨J.tubeA, J.tubeC, J.tubeB, J.zeta, J.zeta_prim⟩ :
      TernaryJunction n) = symValue J := by
  have h := symValue_swapAB (cycJ (cycJ J))
  rw [symValue_cycJ, symValue_cycJ] at h
  exact h

/-- Permutation invariance, transposition A↔C: derived the same way —
the A↔C swap is the A↔B swap of the once-cycled junction. With the
identity, the two 3-cycles (`symValue_cycJ` and its square), and the
three transpositions, this is all of `S₃`: the symmetric readout is
invariant under every permutation of the three slots, the face's
defining property. -/
theorem symValue_swapAC (J : TernaryJunction n) :
    symValue (⟨J.tubeC, J.tubeB, J.tubeA, J.zeta, J.zeta_prim⟩ :
      TernaryJunction n) = symValue J := by
  have h := symValue_swapAB (cycJ J)
  rw [symValue_cycJ] at h
  exact h

/-- The symmetric readout at the zero triple is `3`: all three
mediator terms are `φ(0) = 1`. -/
theorem symValue_withWinds_zero (J : TernaryJunction n) :
    symValue (withWinds J 0 0 0) = 3 := by
  rw [symValue_closed]
  show windValue J 0 + windValue J 0 + windValue J 0 = 3
  rw [windValue_zero]
  norm_num

/-- Spike value, slot A: at `withWinds J 1 0 0` the mediator
exponents are `(1, 1, −1)`, so the symmetric readout is
`ζ + ζ + ζ² = 2ζ + ζ²`. -/
theorem symValue_withWinds_spikeA (J : TernaryJunction n) :
    symValue (withWinds J 1 0 0) = 2 * J.zeta + J.zeta ^ 2 := by
  rw [symValue_closed]
  show windValue J 1 + windValue J 1 + windValue J (-1)
    = 2 * J.zeta + J.zeta ^ 2
  rw [windValue_one, windValue_neg_one]
  ring

/-- Spike value, slot B: at `withWinds J 0 1 0` the mediator
exponents are `(−1, 1, 1)`, so the symmetric readout is again
`2ζ + ζ²`. -/
theorem symValue_withWinds_spikeB (J : TernaryJunction n) :
    symValue (withWinds J 0 1 0) = 2 * J.zeta + J.zeta ^ 2 := by
  rw [symValue_closed]
  show windValue J (-1) + windValue J 1 + windValue J 1
    = 2 * J.zeta + J.zeta ^ 2
  rw [windValue_one, windValue_neg_one]
  ring

/-- Spike value, slot C: at `withWinds J 0 0 1` the mediator
exponents are `(1, −1, 1)`, so the symmetric readout is again
`2ζ + ζ²`. -/
theorem symValue_withWinds_spikeC (J : TernaryJunction n) :
    symValue (withWinds J 0 0 1) = 2 * J.zeta + J.zeta ^ 2 := by
  rw [symValue_closed]
  show windValue J 1 + windValue J (-1) + windValue J 1
    = 2 * J.zeta + J.zeta ^ 2
  rw [windValue_one, windValue_neg_one]
  ring

/-- The spike value is not the zero value: `2ζ + ζ² ≠ 3` — from
`ζ² + ζ + 1 = 0` the equality would force `ζ = 4`, against
`ζ³ = 1`. -/
theorem two_zeta_add_sq_ne_three (J : TernaryJunction n) :
    2 * J.zeta + J.zeta ^ 2 ≠ 3 := by
  intro h
  have hsum := zeta_sq_add_zeta_add_one J
  have hζ : J.zeta = 4 := by linear_combination h - hsum
  have h3 : J.zeta ^ 3 = 1 := J.zeta_prim.pow_eq_one
  rw [hζ] at h3
  norm_num at h3

/-- Spectator exhibit, slot A (K-JUNCTION-SPECTATOR, symmetric
face): the zero triple and the slot-A spike differ only in tube A's
winding, and their symmetric readouts differ — slot A participates. -/
theorem symValue_spikeA_ne (J : TernaryJunction n) :
    symValue (withWinds J 1 0 0) ≠ symValue (withWinds J 0 0 0) := by
  rw [symValue_withWinds_spikeA, symValue_withWinds_zero]
  exact two_zeta_add_sq_ne_three J

/-- Spectator exhibit, slot B (K-JUNCTION-SPECTATOR, symmetric
face): slot B participates in the symmetric readout. -/
theorem symValue_spikeB_ne (J : TernaryJunction n) :
    symValue (withWinds J 0 1 0) ≠ symValue (withWinds J 0 0 0) := by
  rw [symValue_withWinds_spikeB, symValue_withWinds_zero]
  exact two_zeta_add_sq_ne_three J

/-- Spectator exhibit, slot C (K-JUNCTION-SPECTATOR, symmetric
face): slot C participates in the symmetric readout. -/
theorem symValue_spikeC_ne (J : TernaryJunction n) :
    symValue (withWinds J 0 0 1) ≠ symValue (withWinds J 0 0 0) := by
  rw [symValue_withWinds_spikeC, symValue_withWinds_zero]
  exact two_zeta_add_sq_ne_three J

/-- The FACE-COSTUME exhibit value: at `withWinds J 2 0 1` the
mediator exponents are `(3, 1, −1)`, so the symmetric readout is
`φ(3) + φ(1) + φ(−1) = 1 + ζ + ζ² = 0`. -/
theorem symValue_withWinds_two_zero_one (J : TernaryJunction n) :
    symValue (withWinds J 2 0 1) = 0 := by
  rw [symValue_closed]
  show windValue J 3 + windValue J 1 + windValue J (-1) = 0
  rw [windValue_three, windValue_one, windValue_neg_one]
  have h := zeta_sq_add_zeta_add_one J
  linear_combination h

/-- The three-term structure is real (K-JUNCTION-FACE-COSTUME
evidence): at the exhibit `withWinds J 2 0 1` the three mediator
terms — the directed readouts of the three placements — are the
pairwise-distinct roots `1`, `ζ`, `ζ²`. No one of them is another;
the symmetric readout at the same exhibit is `0`
(`symValue_withWinds_two_zero_one`), a value none of them takes, so
the symmetric face is not any directed readout renamed. -/
theorem exhibit_terms_pairwise_distinct (J : TernaryJunction n) :
    dirValue (withWinds J 2 0 1) ≠ dirValue (cycJ (withWinds J 2 0 1)) ∧
    dirValue (withWinds J 2 0 1)
      ≠ dirValue (cycJ (cycJ (withWinds J 2 0 1))) ∧
    dirValue (cycJ (withWinds J 2 0 1))
      ≠ dirValue (cycJ (cycJ (withWinds J 2 0 1))) := by
  have v1 : dirValue (withWinds J 2 0 1) = 1 := by
    rw [dirValue_closed]
    show windValue J 3 = 1
    exact windValue_three J
  have v2 : dirValue (cycJ (withWinds J 2 0 1)) = J.zeta := by
    rw [dirValue_closed]
    show windValue J 1 = J.zeta
    exact windValue_one J
  have v3 : dirValue (cycJ (cycJ (withWinds J 2 0 1))) = J.zeta ^ 2 := by
    rw [dirValue_closed]
    show windValue J (-1) = J.zeta ^ 2
    exact windValue_neg_one J
  refine ⟨?_, ?_, ?_⟩
  · rw [v1, v2]
    exact (J.zeta_prim.ne_one (by norm_num)).symm
  · rw [v1, v3]
    exact (zeta_sq_ne_one J).symm
  · rw [v2, v3]
    have h := zeta_star_ne J
    rw [zeta_star] at h
    exact h.symm

end ThetLogos.TernaryJunctionSymmetricFacePin
