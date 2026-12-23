/-
# TernaryJunctionSeatPin — the junction seat of the Ternary Winding
Junction line (brick J-1)

**Lane grade only — built in an isolated worktree, not integrated, not in
the census. NO CLAIM. Dials 1/4, moved 0.**

**Scope: ~/workspace/proactivity/ternary-winding-junction-scope-2026-12-22.md
§2 (the paired object as finite data), §3 brick J-1 (the junction seat),
§5 (guards), §6 (chairs J-C1…J-C8, defaults govern — Zero fired the line
on the defaults 2026-12-22).**

THE SEAT: three wound tubes `T_A, T_B, T_C : WoundTube n` on one common
ring `Fin n` (ledger 451's `WoundTube`), together with the common winding
value map `φ(k) = ζ^k`, carried as seat data: the scalar phase `ζ : ℂ`
and the proof that it is a primitive root of unity of the seat's order.
The junction datum is exactly this finite data — the triple plus the
value map. Orientation of a winding is the sign of its `wind` register;
orientation reversal is negation of that register (`revTube`), and its
readout law is proved through `qcvTorsion` (451).

CHAIRS / DEFAULTS NAMED ON THE FACE (Zero fired on the defaults of
scope §6):
- J-C1 default (a): the scalar phase map `φ(k) = ζ^k`, with `ζ` carried
  as seat data. WITH the coordinator's named reading (coordinator state,
  design decision 1): **the seat order is fixed at 3** — `zeta_prim :
  IsPrimitiveRoot zeta 3`. This reads J-C1(a) together with J-C7(a)'s
  smallest nondegenerate seat: K-JUNCTION-CONJ excludes order ≤ 2 by
  construction (at order ≤ 2 every winding value is self-conjugate),
  and the gauge line's precedent for a nondegenerate finite exam seat
  is ZMod 3. No chair prices varying the order.
- J-C2 default (a): the common ring — all three tubes are
  `WoundTube n` for one `n`.
- J-C3 default (a): windings only — the junction reads the `wind`
  register and its readouts; `elec / mag / therm` are the tubes' other
  registers and do not enter this brick's junction data beyond being
  carried unchanged by the seat's constructions.
- J-C6 default (a): `WoundTube` only — the wave registers `wu / wv` of
  ledger 464 are out of scope: the wave is not the winding (Zero's
  2026-12-20 ruling).
- J-C8: the face assignment is UNMADE on this brick's face — no face
  of the junction is identified here as identity or as generation;
  the assignment stays unmade unless J-5's recovery conjuncts force
  it (scope §6, J-C8 default).

FENCES ON THE FACE:
- Finite grade only: a finite ring, integer registers, a root of
  unity, proved finite identities. No continuum limit, no field, no
  manifold is built, implied, or promised.
- **No geometric tunnel object exists or is built** — no manifold, no
  embedded Y-junction, no tunnel geometry as a type. The junction is
  algebraic finite data, stated as such (scope §2).
- No physical claim: this seat is not a statement about real
  electricity, real tunneling, or any physical system.
- B-45 fence: no `x ↔ p` term is built, implied, or smuggled — a
  winding is not a momentum, and the middle slot's conjugation in
  later bricks is orientation reversal, not a conjugate variable.
- B-6 grammar only: the pair is built *to* the root adjoint pair's
  grammar (generation ⇄ identity) and to the Tet's mediating office;
  it is not a seat of the root pair or of the Tet, and nothing here
  identifies it as one.
- **K-TST-STRING stays ARMED** — nothing in this brick is a TST
  string, and this brick neither discharges nor engages that kill.

THIS BRICK'S KILL TABLE (scope §5, registration on the face):
- **K-JUNCTION-SPECTATOR — tested HERE at the datum level.** Fires if
  a slot's winding does not participate in the junction data: varying
  one tube's winding with the other two fixed must give distinct
  junction data, for each of the three slots. The spike theorems
  `spikeA / spikeB / spikeC` below are exactly that test at the datum
  level; the verdict is recorded in this lane's build state after the
  build. (The kill is tested again per face at J-2 / J-3, on each
  face's readout.)
- **K-JUNCTION-CONJ — noted, armed for the exam.** The seat excludes
  the ℚ-cast value map on its face per J-C1(c) (cast values are real,
  `star` acts trivially, the kill would fire by construction); the
  conjugation mechanism itself — `φ(−k) = conj (φ k)` — is J-2's
  theorem, and the kill stays armed for the exam.
- **K-JUNCTION-EXAM-SWAP — not applicable at this brick.** No exam
  statement exists here; the kill arms at J-5, where every exam
  statement must be about the seat's derived exam data.
- **K-TST0-COSTUME and K-Q2-BUILT-IN — standing**, as on every seat:
  no relabelling, no answer inserted into a definition. This brick's
  definitions carry no readout, law, or invariant as data.

WHAT THIS BRICK PROVES:
  1. the winding value map is a genuine phase law: `φ(0) = 1`,
     `φ(1) = ζ`, `φ(a + b) = φ(a) · φ(b)`, and period 3 in the
     winding, `φ(k + 3) = φ(k)` (`windValue_zero / _one / _add /
     _period`);
  2. the winding register is replaceable and recoverable as data:
     `tubeWithWind` sets exactly the `wind` register
     (`tubeWithWind_wind`) and setting it to the tube's own winding
     is the identity (`tubeWithWind_self`);
  3. orientation reversal negates the winding (`revTube_wind`),
     negates its torsion readout (`revTube_torsion`), and is an
     involution (`revTube_involutive`);
  4. the three inputs are identifiable at the datum level: the spike
     exhibits `spikeA / spikeB / spikeC` (K-JUNCTION-SPECTATOR's
     datum-level test). Discharges scope obligations O1, O2 (as
     finite data, §2), O3 for brick J-1.
-/

import ThetLogos.QuantumCartesianVortexSeatPin

namespace ThetLogos.TernaryJunctionSeatPin

variable {n : ℕ}

/-- The junction seat (J-C1(a) with the coordinator's named reading —
seat order fixed at 3; J-C2(a) common ring; J-C3(a) windings only):
three wound tubes on one common ring, plus the common winding value
map's phase `ζ` carried as seat data with its primitivity proof. The
junction datum is exactly this finite data; no geometric tunnel
object exists or is built. -/
structure TernaryJunction (n : ℕ) where
  /-- The first tube of the junction, on the common ring `Fin n`. -/
  tubeA : WoundTube n
  /-- The second tube of the junction, on the common ring `Fin n`. -/
  tubeB : WoundTube n
  /-- The third tube of the junction, on the common ring `Fin n`. -/
  tubeC : WoundTube n
  /-- The common phase: the winding value map is `φ(k) = ζ^k`. -/
  zeta : ℂ
  /-- `ζ` is a primitive 3rd root of unity — the seat order is fixed
  at 3 (J-C7(a)'s smallest nondegenerate seat; K-JUNCTION-CONJ
  excludes order ≤ 2 by construction; gauge precedent ZMod 3). -/
  zeta_prim : IsPrimitiveRoot zeta 3

/-- The winding value map `φ(k) = ζ^k`: the common value space in
which the three windings compose (J-C1 default (a), scalar phase
map). -/
noncomputable def windValue (J : TernaryJunction n) (k : ℤ) : ℂ := J.zeta ^ k

/-- Orientation reversal of a tube: negation of the winding register,
every other register carried unchanged. Orientation of a winding is
its sign; reversal is negation (scope §2). -/
def revTube (T : WoundTube n) : WoundTube n := ⟨T.elec, T.mag, T.therm, -T.wind⟩

/-- The same tube with its winding register replaced by `k`, every
other register carried unchanged: the spike construction of the
spectator test. -/
def tubeWithWind (T : WoundTube n) (k : ℤ) : WoundTube n := ⟨T.elec, T.mag, T.therm, k⟩

/-- The winding value at winding `0` is `1`. -/
theorem windValue_zero (J : TernaryJunction n) : windValue J 0 = 1 :=
  zpow_zero _

/-- The winding value at winding `1` is the seat's phase `ζ`. -/
theorem windValue_one (J : TernaryJunction n) : windValue J 1 = J.zeta :=
  zpow_one _

/-- The winding value map is multiplicative in the winding:
`φ(a + b) = φ(a) · φ(b)`. -/
theorem windValue_add (J : TernaryJunction n) (a b : ℤ) :
    windValue J (a + b) = windValue J a * windValue J b := by
  have h3 : J.zeta ^ (3 : ℕ) = 1 := J.zeta_prim.pow_eq_one
  have hne : J.zeta ≠ 0 := by
    intro h0
    rw [h0] at h3
    simp at h3
  exact zpow_add₀ hne a b

/-- The winding value map has period 3 in the winding:
`φ(k + 3) = φ(k)`, since `ζ^3 = 1`. -/
theorem windValue_period (J : TernaryJunction n) (k : ℤ) :
    windValue J (k + 3) = windValue J k := by
  have h3n : J.zeta ^ (3 : ℕ) = 1 := J.zeta_prim.pow_eq_one
  have hne : J.zeta ≠ 0 := by
    intro h0
    rw [h0] at h3n
    simp at h3n
  have h3 : J.zeta ^ (3 : ℤ) = 1 := by
    have h' : J.zeta ^ ((3 : ℕ) : ℤ) = 1 := by
      rw [zpow_natCast]
      exact h3n
    have hcast : ((3 : ℕ) : ℤ) = 3 := by norm_num
    rwa [hcast] at h'
  show J.zeta ^ (k + 3) = J.zeta ^ k
  rw [zpow_add₀ hne k 3, h3, mul_one]

/-- `tubeWithWind` sets exactly the winding register. -/
theorem tubeWithWind_wind (T : WoundTube n) (k : ℤ) :
    (tubeWithWind T k).wind = k :=
  rfl

/-- Replacing a tube's winding by its own winding is the identity. -/
theorem tubeWithWind_self (T : WoundTube n) : tubeWithWind T T.wind = T := by
  obtain ⟨e, m, t, w⟩ := T
  rfl

/-- Orientation reversal negates the winding register. -/
theorem revTube_wind (T : WoundTube n) : (revTube T).wind = -T.wind :=
  rfl

/-- Orientation reversal negates the tube's torsion readout
`qcvTorsion` (451: the winding register read in `ℚ`). -/
theorem revTube_torsion (T : WoundTube n) :
    qcvTorsion (revTube T) = -qcvTorsion T := by
  rw [qcvTorsion_eq, qcvTorsion_eq, revTube_wind, Int.cast_neg]

/-- Orientation reversal is an involution: reversing twice is the
identity. -/
theorem revTube_involutive (T : WoundTube n) : revTube (revTube T) = T := by
  obtain ⟨e, m, t, w⟩ := T
  show (⟨e, m, t, - -w⟩ : WoundTube n) = ⟨e, m, t, w⟩
  rw [neg_neg]

/-- Spike exhibit, slot A (K-JUNCTION-SPECTATOR, datum level):
varying tube A's winding with tubes B and C fixed gives distinct
junction data — slot A participates. -/
theorem spikeA (J : TernaryJunction n) {k : ℤ} (hk : k ≠ J.tubeA.wind) :
    (⟨tubeWithWind J.tubeA k, J.tubeB, J.tubeC, J.zeta, J.zeta_prim⟩ :
      TernaryJunction n) ≠ J := by
  intro h
  have h2 : (tubeWithWind J.tubeA k).wind = J.tubeA.wind :=
    congrArg (fun X : TernaryJunction n => X.tubeA.wind) h
  rw [tubeWithWind_wind] at h2
  exact hk h2

/-- Spike exhibit, slot B (K-JUNCTION-SPECTATOR, datum level):
varying tube B's winding with tubes A and C fixed gives distinct
junction data — slot B participates. -/
theorem spikeB (J : TernaryJunction n) {k : ℤ} (hk : k ≠ J.tubeB.wind) :
    (⟨J.tubeA, tubeWithWind J.tubeB k, J.tubeC, J.zeta, J.zeta_prim⟩ :
      TernaryJunction n) ≠ J := by
  intro h
  have h2 : (tubeWithWind J.tubeB k).wind = J.tubeB.wind :=
    congrArg (fun X : TernaryJunction n => X.tubeB.wind) h
  rw [tubeWithWind_wind] at h2
  exact hk h2

/-- Spike exhibit, slot C (K-JUNCTION-SPECTATOR, datum level):
varying tube C's winding with tubes A and B fixed gives distinct
junction data — slot C participates. -/
theorem spikeC (J : TernaryJunction n) {k : ℤ} (hk : k ≠ J.tubeC.wind) :
    (⟨J.tubeA, J.tubeB, tubeWithWind J.tubeC k, J.zeta, J.zeta_prim⟩ :
      TernaryJunction n) ≠ J := by
  intro h
  have h2 : (tubeWithWind J.tubeC k).wind = J.tubeC.wind :=
    congrArg (fun X : TernaryJunction n => X.tubeC.wind) h
  rw [tubeWithWind_wind] at h2
  exact hk h2

end ThetLogos.TernaryJunctionSeatPin
