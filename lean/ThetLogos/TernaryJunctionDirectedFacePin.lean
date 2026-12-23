/-
# TernaryJunctionDirectedFacePin — the directed face of the Ternary
Winding Junction line (brick J-2)

**Lane grade only — built in an isolated worktree, not integrated, not in
the census. NO CLAIM. Dials 1/4, moved 0.**

**Scope: ~/workspace/proactivity/ternary-winding-junction-scope-2026-12-22.md
§2 (the directed face), §3 brick J-2, §5 (guards), §6 (chairs J-C1…J-C8,
defaults govern — Zero fired the line on the defaults 2026-12-22).**

THE DIRECTED FACE: the junction law on winding values is the corpus's own
ternary operation, already in-tree in `ThetLogos/TRO.lean` (chair J-C3 —
the directed law is TRO's `ternary`, cited, not re-invented):
`J_dir(A,B,C) = ternary (φ w_A) (φ w_B) (φ w_C)` where `φ = windValue`
is J-1's scalar phase map `φ(k) = ζ^k`. First tube incoming, **middle
tube the conjugate / orientation-reversing channel** (`star` on values),
third tube incoming. This brick proves: conjugation of a winding value
is orientation reversal of the winding (`windValue_conj`, resting on
`zeta_star`: `star ζ = ζ^2`); the closed form
`J_dir = ζ^(w_A − w_B + w_C)` (`dirValue_closed`), so the face's
invariant is the alternating winding sum `altSum`; the slot transfer
laws (multiplicative in slots A and C, conjugate-multiplicative in
slot B — the star stays in the statement, B-6 grammar: no reading is
smuggled by notation); the directed readout never vanishes; the
forward invariance `dirValue` factors through `(ζ, altSum)`
(`dirValue_eq_of_altSum_eq`); and the TRO associativity laws
instantiated at junction values (`ternary_nest_one / _two`, cited from
`TRO.lean`'s proved `ternary_assoc_scalar / ternary_assoc_scalar'`,
instantiated, not re-proved).

THE DIRECTED FACE IS NOT THE MEDIATOR-SYMMETRIZED FACE. The symmetric
face is J-3's brick; no symmetrization is smuggled here, and nothing in
this module is a symmetric readout.

REQUIRED HONESTY ON THE FACE (scope §3, J-2): at scalar values the
directed law DOES factor as a product of pairwise factors —
`dirValue_factor_pairwise` proves
`J_dir = φ(w_A − w_B) · φ(w_C)` on this module's face, because
`ℂ`-multiplication commutes. This theorem is the named pressure toward
K-JUNCTION-PAIRWISE, not its firing: the kill is decided only at the
J-5 exam (both faces + the characterization pair). **K-JUNCTION-PAIRWISE
stays ARMED.**

CHAIRS / DEFAULTS NAMED ON THE FACE (scope §6):
- J-C1 default (a): the scalar phase map `φ(k) = ζ^k`, seat order 3
  (J-1's seat). The matrix route J-C1(b) is the named re-price path if
  K-JUNCTION-PAIRWISE fires at the exam; it is not built here.
- J-C3 default (a): windings only — the junction reads the `wind`
  register; the directed law is TRO's `ternary` on winding values.
- J-C8: the face assignment is UNMADE on this brick's face — the
  directed face wears the Tet's mediating office (the middle slot is
  the conjugate channel), but office is not the root's identity face,
  and nothing here identifies this face as identity or as generation.

FENCES ON THE FACE:
- Finite grade only: a finite ring, integer registers, a root of
  unity, proved finite identities. No continuum limit, no field, no
  manifold is built, implied, or promised.
- No physical claim: this face is not a statement about real
  electricity, real tunneling, or any physical system.
- B-45 fence: this pairing is NOT a Fourier transform; no `x ↔ p`
  term is built, implied, or smuggled — a winding is not a momentum,
  and the middle tube's conjugation is orientation reversal, not a
  conjugate variable.
- B-6 grammar only: the pair is built *to* the root adjoint pair's
  grammar (generation ⇄ identity) and to the Tet's mediating office;
  it is not a seat of the root pair or of the Tet, and nothing here
  identifies it as one.
- **K-TST-STRING stays ARMED** — nothing in this brick is a TST
  string, and this brick neither discharges nor engages that kill.

THIS BRICK'S KILL TABLE (scope §5, registration on the face):
- **K-JUNCTION-CONJ — tested HERE at the seat level.** Fires if under
  the seat's value map every winding value is self-conjugate — the
  middle slot's conjugation then reverses nothing and is a label, not
  a mechanism. The tests are `zeta_star_ne` (`star ζ ≠ ζ`: the seat's
  phase is genuinely moved by conjugation) and `windValue_conj`
  (`φ(−k) = conj (φ k)`: conjugation is exactly orientation reversal
  of the winding, at the value level). The verdict is recorded in
  this lane's build state after the build.
- **K-JUNCTION-SPECTATOR — re-tested HERE on the directed readout.**
  Fires if the directed face's law is independent of any one slot's
  winding. The tests are the three shift-by-one corollaries
  `dirValue_shiftA_one_ne / dirValue_shiftB_one_ne /
  dirValue_shiftC_one_ne`: shifting any single slot's winding by `+1`
  (other slots fixed) changes the directed readout. The verdict is
  recorded in this lane's build state after the build. (The kill
  stays armed for its J-3 re-test on the symmetric face.)
- **K-JUNCTION-PAIRWISE — pressure named on the face, NOT decided
  here.** `dirValue_factor_pairwise` states the pairwise
  factorization plainly. The kill is decided only at the J-5 exam;
  it stays ARMED.
- **K-JUNCTION-FACE-COSTUME — not tested here** (arms at J-3).
  **K-JUNCTION-COSTUME and K-JUNCTION-EXAM-SWAP — J-5.**
  **K-TST0-COSTUME and K-Q2-BUILT-IN — standing**, as on every seat:
  no relabelling, no answer inserted into a definition. This brick's
  definitions carry no readout, law, or invariant as data beyond the
  directed law itself, which is TRO's operation applied to J-1's
  values.

WHAT THIS BRICK PROVES:
  1. the seat's phase is genuinely conjugated: `star ζ = ζ^2`
     (`zeta_star`) and `star ζ ≠ ζ` (`zeta_star_ne`);
  2. conjugation of a winding value is orientation reversal of the
     winding: `φ(−k) = conj (φ k)` (`windValue_conj`);
  3. the closed form `J_dir = ζ^(w_A − w_B + w_C)`
     (`dirValue_closed`), with `altSum` the face's invariant, and
     the pairwise factorization stated honestly beside it
     (`dirValue_factor_pairwise`);
  4. the slot transfer laws (`dirValue_shiftA / dirValue_shiftB /
     dirValue_shiftC`) and their shift-by-one spectator corollaries;
  5. the directed readout never vanishes (`dirValue_ne_zero`) and
     factors through `(ζ, altSum)` (`dirValue_eq_of_altSum_eq`);
  6. the nesting laws at junction values (`ternary_nest_one /
     ternary_nest_two`), cited from TRO. Discharges scope
     obligations O4 (directed face), O5 (directed half), O6 for
     brick J-2.
-/

import ThetLogos.TernaryJunctionSeatPin
import ThetLogos.TRO

namespace ThetLogos.TernaryJunctionDirectedFacePin

open ThetLogos.TernaryJunctionSeatPin

variable {n : ℕ}

/-- The alternating winding sum `w_A − w_B + w_C`: the directed face's
invariant (proved to be one by `dirValue_closed` and
`dirValue_eq_of_altSum_eq` below). -/
def altSum (J : TernaryJunction n) : ℤ :=
  J.tubeA.wind - J.tubeB.wind + J.tubeC.wind

/-- The directed readout: TRO's ternary operation at the three winding
values, `ternary (φ w_A) (φ w_B) (φ w_C) = φ w_A * conj (φ w_B) * φ w_C`.
The middle tube is the conjugate / orientation-reversing channel.
Noncomputable because `windValue` is (J-1's disclosure: integer power
on `ℂ` depends on the noncomputable `Complex.instDivInvMonoid`); the
marker changes no statement. -/
noncomputable def dirValue (J : TernaryJunction n) : ℂ :=
  ternary (windValue J J.tubeA.wind) (windValue J J.tubeB.wind)
    (windValue J J.tubeC.wind)

/-- The conjugate of the seat's phase is its square: `star ζ = ζ^2`.
Norm route: a primitive root has `‖ζ‖ = 1`, at norm `1` conjugation is
inversion (`ζ * star ζ = 1`), and `ζ⁻¹ = ζ^2` from `ζ^3 = 1`. -/
theorem zeta_star (J : TernaryJunction n) : star J.zeta = J.zeta ^ 2 := by
  have hnorm : ‖J.zeta‖ = 1 := J.zeta_prim.norm'_eq_one (by norm_num)
  have hmul : J.zeta * star J.zeta = 1 := by
    have h := RCLike.mul_conj (K := ℂ) J.zeta
    rw [hnorm] at h
    simpa using h
  have hstar : star J.zeta = J.zeta⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hmul)
  have hinv : J.zeta⁻¹ = J.zeta ^ 2 := by
    apply inv_eq_of_mul_eq_one_left
    show J.zeta ^ 2 * J.zeta = 1
    rw [show J.zeta ^ 2 * J.zeta = J.zeta ^ 3 by ring]
    exact J.zeta_prim.pow_eq_one
  rw [hstar, hinv]

/-- The seat-level K-JUNCTION-CONJ test: the seat's phase is genuinely
moved by conjugation, `star ζ ≠ ζ` — the middle channel's conjugation
is a mechanism, not a label. (Via `zeta_star`: `ζ^2 = ζ` would give
`ζ = 1`, contradicting primitivity.) -/
theorem zeta_star_ne (J : TernaryJunction n) : star J.zeta ≠ J.zeta := by
  intro h
  rw [zeta_star] at h
  have hne : J.zeta ≠ 0 := by
    intro h0
    have h3 : J.zeta ^ 3 = 1 := J.zeta_prim.pow_eq_one
    rw [h0] at h3
    simp at h3
  have hprod : J.zeta * (J.zeta - 1) = 0 := by
    calc J.zeta * (J.zeta - 1) = J.zeta ^ 2 - J.zeta := by ring
      _ = 0 := sub_eq_zero.mpr h
  rcases mul_eq_zero.mp hprod with h0 | h1
  · exact hne h0
  · exact J.zeta_prim.ne_one (by norm_num) (sub_eq_zero.mp h1)

/-- Conjugation of a winding value is orientation reversal of the
winding, at the value level: `φ(−k) = conj (φ k)`. -/
theorem windValue_conj (J : TernaryJunction n) (k : ℤ) :
    windValue J (-k) = star (windValue J k) := by
  have hne : J.zeta ≠ 0 := by
    intro h0
    have h3 : J.zeta ^ 3 = 1 := J.zeta_prim.pow_eq_one
    rw [h0] at h3
    simp at h3
  have h3 : J.zeta ^ (3 : ℤ) = 1 := by
    have h' : J.zeta ^ ((3 : ℕ) : ℤ) = 1 := by
      rw [zpow_natCast]
      exact J.zeta_prim.pow_eq_one
    have hcast : ((3 : ℕ) : ℤ) = 3 := by norm_num
    rwa [hcast] at h'
  show J.zeta ^ (-k) = star (J.zeta ^ k)
  rw [star_zpow₀, zeta_star, ← zpow_natCast J.zeta 2, ← zpow_mul]
  have hcast : -k = ((2 : ℕ) : ℤ) * k + 3 * (-k) := by push_cast; ring
  rw [hcast, zpow_add₀ hne, show J.zeta ^ (3 * (-k)) = 1 by
    rw [zpow_mul, h3, one_zpow], mul_one]

/-- The closed form of the directed readout:
`J_dir = ζ^(w_A − w_B + w_C) = φ(altSum J)`. The alternating winding
sum is the directed face's invariant. -/
theorem dirValue_closed (J : TernaryJunction n) :
    dirValue J = windValue J (altSum J) := by
  have h : dirValue J
      = windValue J J.tubeA.wind * star (windValue J J.tubeB.wind)
        * windValue J J.tubeC.wind := rfl
  rw [h, ← windValue_conj, ← windValue_add, ← windValue_add]
  unfold altSum
  rw [sub_eq_add_neg]

/-- REQUIRED HONESTY on the face: at scalar values the directed law
factors as a product of pairwise factors,
`J_dir = φ(w_A − w_B) · φ(w_C)`, because `ℂ`-multiplication commutes.
This is the named pressure toward K-JUNCTION-PAIRWISE; the kill is
decided only at the J-5 exam and stays ARMED — this theorem does not
fire it. -/
theorem dirValue_factor_pairwise (J : TernaryJunction n) :
    dirValue J
      = windValue J (J.tubeA.wind - J.tubeB.wind) * windValue J J.tubeC.wind := by
  have h : altSum J = (J.tubeA.wind - J.tubeB.wind) + J.tubeC.wind := rfl
  rw [dirValue_closed, h, windValue_add]

/-- Transfer law, slot A: shifting tube A's winding by `t` (the shifted
junction built with `tubeWithWind`, zeta and zeta_prim carried from
`J`, in J-1's spike pattern) multiplies the directed readout by
`φ t`. -/
theorem dirValue_shiftA (J : TernaryJunction n) (t : ℤ) :
    dirValue (⟨tubeWithWind J.tubeA (J.tubeA.wind + t), J.tubeB, J.tubeC,
      J.zeta, J.zeta_prim⟩ : TernaryJunction n)
      = windValue J t * dirValue J := by
  rw [dirValue_closed, dirValue_closed]
  have hsum : altSum (⟨tubeWithWind J.tubeA (J.tubeA.wind + t), J.tubeB,
      J.tubeC, J.zeta, J.zeta_prim⟩ : TernaryJunction n) = altSum J + t := by
    unfold altSum
    show (J.tubeA.wind + t) - J.tubeB.wind + J.tubeC.wind
      = J.tubeA.wind - J.tubeB.wind + J.tubeC.wind + t
    ring
  rw [hsum]
  show windValue J (altSum J + t) = windValue J t * windValue J (altSum J)
  rw [windValue_add]
  exact mul_comm _ _

/-- Transfer law, slot B: shifting tube B's winding by `t` multiplies
the directed readout by `conj (φ t)` — conjugate-multiplicative in the
middle slot; the star stays in the statement (B-6 grammar). -/
theorem dirValue_shiftB (J : TernaryJunction n) (t : ℤ) :
    dirValue (⟨J.tubeA, tubeWithWind J.tubeB (J.tubeB.wind + t), J.tubeC,
      J.zeta, J.zeta_prim⟩ : TernaryJunction n)
      = star (windValue J t) * dirValue J := by
  rw [dirValue_closed, dirValue_closed]
  have hsum : altSum (⟨J.tubeA, tubeWithWind J.tubeB (J.tubeB.wind + t),
      J.tubeC, J.zeta, J.zeta_prim⟩ : TernaryJunction n) = altSum J + -t := by
    unfold altSum
    show J.tubeA.wind - (J.tubeB.wind + t) + J.tubeC.wind
      = J.tubeA.wind - J.tubeB.wind + J.tubeC.wind + -t
    ring
  rw [hsum]
  show windValue J (altSum J + -t) = star (windValue J t) * windValue J (altSum J)
  rw [windValue_add, windValue_conj]
  exact mul_comm _ _

/-- Transfer law, slot C: shifting tube C's winding by `t` multiplies
the directed readout by `φ t`. -/
theorem dirValue_shiftC (J : TernaryJunction n) (t : ℤ) :
    dirValue (⟨J.tubeA, J.tubeB, tubeWithWind J.tubeC (J.tubeC.wind + t),
      J.zeta, J.zeta_prim⟩ : TernaryJunction n)
      = windValue J t * dirValue J := by
  rw [dirValue_closed, dirValue_closed]
  have hsum : altSum (⟨J.tubeA, J.tubeB, tubeWithWind J.tubeC
      (J.tubeC.wind + t), J.zeta, J.zeta_prim⟩ : TernaryJunction n)
      = altSum J + t := by
    unfold altSum
    show J.tubeA.wind - J.tubeB.wind + (J.tubeC.wind + t)
      = J.tubeA.wind - J.tubeB.wind + J.tubeC.wind + t
    ring
  rw [hsum]
  show windValue J (altSum J + t) = windValue J t * windValue J (altSum J)
  rw [windValue_add]
  exact mul_comm _ _

/-- The directed readout never vanishes: it is a power of the seat's
phase `ζ ≠ 0`. -/
theorem dirValue_ne_zero (J : TernaryJunction n) : dirValue J ≠ 0 := by
  have hne : J.zeta ≠ 0 := by
    intro h0
    have h3 : J.zeta ^ 3 = 1 := J.zeta_prim.pow_eq_one
    rw [h0] at h3
    simp at h3
  rw [dirValue_closed]
  show J.zeta ^ (altSum J) ≠ 0
  exact zpow_ne_zero _ hne

/-- Spectator re-test on the directed readout, slot A
(K-JUNCTION-SPECTATOR, directed face): shifting tube A's winding by
`+1` with the other slots fixed changes the directed readout — slot A
participates. -/
theorem dirValue_shiftA_one_ne (J : TernaryJunction n) :
    dirValue (⟨tubeWithWind J.tubeA (J.tubeA.wind + 1), J.tubeB, J.tubeC,
      J.zeta, J.zeta_prim⟩ : TernaryJunction n) ≠ dirValue J := by
  intro h
  have h1 := dirValue_shiftA J 1
  rw [h, windValue_one] at h1
  have h2 : J.zeta * dirValue J = 1 * dirValue J := by
    rw [one_mul]
    exact h1.symm
  have h3 : J.zeta = 1 := mul_right_cancel₀ (dirValue_ne_zero J) h2
  exact J.zeta_prim.ne_one (by norm_num) h3

/-- Spectator re-test on the directed readout, slot B
(K-JUNCTION-SPECTATOR, directed face): shifting tube B's winding by
`+1` with the other slots fixed changes the directed readout — slot B
participates. -/
theorem dirValue_shiftB_one_ne (J : TernaryJunction n) :
    dirValue (⟨J.tubeA, tubeWithWind J.tubeB (J.tubeB.wind + 1), J.tubeC,
      J.zeta, J.zeta_prim⟩ : TernaryJunction n) ≠ dirValue J := by
  intro h
  have h1 := dirValue_shiftB J 1
  rw [h, windValue_one] at h1
  have h2 : star J.zeta * dirValue J = 1 * dirValue J := by
    rw [one_mul]
    exact h1.symm
  have h3 : star J.zeta = 1 := mul_right_cancel₀ (dirValue_ne_zero J) h2
  have h4 : J.zeta = 1 := by
    have h5 := congrArg star h3
    rwa [star_star, star_one] at h5
  exact J.zeta_prim.ne_one (by norm_num) h4

/-- Spectator re-test on the directed readout, slot C
(K-JUNCTION-SPECTATOR, directed face): shifting tube C's winding by
`+1` with the other slots fixed changes the directed readout — slot C
participates. -/
theorem dirValue_shiftC_one_ne (J : TernaryJunction n) :
    dirValue (⟨J.tubeA, J.tubeB, tubeWithWind J.tubeC (J.tubeC.wind + 1),
      J.zeta, J.zeta_prim⟩ : TernaryJunction n) ≠ dirValue J := by
  intro h
  have h1 := dirValue_shiftC J 1
  rw [h, windValue_one] at h1
  have h2 : J.zeta * dirValue J = 1 * dirValue J := by
    rw [one_mul]
    exact h1.symm
  have h3 : J.zeta = 1 := mul_right_cancel₀ (dirValue_ne_zero J) h2
  exact J.zeta_prim.ne_one (by norm_num) h3

/-- Forward invariance: the directed readout factors through
`(ζ, altSum)` — two junctions with the same phase and the same
alternating winding sum have the same directed readout. (The converse
direction, at the exam's seat, is J-5's.) -/
theorem dirValue_eq_of_altSum_eq (J J' : TernaryJunction n)
    (hζ : J'.zeta = J.zeta) (h : altSum J' = altSum J) :
    dirValue J' = dirValue J := by
  rw [dirValue_closed, dirValue_closed, h]
  show J'.zeta ^ (altSum J) = J.zeta ^ (altSum J)
  rw [hζ]

/-- Nesting, first form, instantiated at junction values: TRO's
`ternary_assoc_scalar` cited from `TRO.lean`, not re-proved. -/
theorem ternary_nest_one (J : TernaryJunction n) (a b c d e : ℤ) :
    ternary (ternary (windValue J a) (windValue J b) (windValue J c))
        (windValue J d) (windValue J e)
      = ternary (windValue J a)
          (ternary (windValue J d) (windValue J c) (windValue J b))
          (windValue J e) :=
  ThetLogos.ternary_assoc_scalar _ _ _ _ _

/-- Nesting, second form, instantiated at junction values: TRO's
`ternary_assoc_scalar'` cited from `TRO.lean`, not re-proved. -/
theorem ternary_nest_two (J : TernaryJunction n) (a b c d e : ℤ) :
    ternary (ternary (windValue J a) (windValue J b) (windValue J c))
        (windValue J d) (windValue J e)
      = ternary (windValue J a) (windValue J b)
          (ternary (windValue J c) (windValue J d) (windValue J e)) :=
  ThetLogos.ternary_assoc_scalar' _ _ _ _ _

end ThetLogos.TernaryJunctionDirectedFacePin
