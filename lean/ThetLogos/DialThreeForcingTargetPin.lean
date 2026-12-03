import Mathlib
import ThetLogos.DialTwoRatioSeatPin

/-!
# ThetLogos.DialThreeForcingTargetPin — Dial 3 forcing-target pin (Brick D3-0, lane grade)

Commissioned by Zero, 2026-12-02 22:14 EST: "Fire Brick D3-0" —
the one priced first step of the forced-continuum scope
(`~/workspace/your_files/forced-continuum-scope-2026-12-02.md`,
§6). Lane-grade bank only; the census of record is not moved by
this pin.

**TARGET STATEMENT ONLY · NOT ENROLLED · NO CLAIM · Dial 3 = 0 ·
FRONTIER · dials 1/4.**

## What this pin is

Zero's criterion (2026-12-02): the continuum must be FORCED, not
chosen — a continuum reached through a chosen embedding or a
chosen rescaling is not ours. The forced-continuum scope graded
every candidate mechanism in the corpus against the three forcing
tests (self-generated refinement; unique proved scaling;
characterized limit) and returned the scope's central negative
finding at full rank: **no candidate passes Test 1 — there is no
self-generated refinement at theorem grade anywhere in the tree.**
Its first-brick verdict: NO continuum brick honestly exists. The
one priceable step is this statement pin, in the exact shape of
`DialOneKoideTargetPin`: the elementary finite theorems that are
true today (declarations 1–3 below), the frozen forcing target
(declaration 4), the frozen Gate 1 statement (declaration 5), and
the fences on the face.

The finite content lives at the Dial 2 ratio seat
(`DialTwoRatioSeatPin`, census, ledger 216). The seat's
solvability condition is `κ₁ * |V| + κ₂ = 0`; the ratio
`κ₁ / κ₂ = −1 / |V|` dies like `1 / |V|`, but the **product**
`κ₁ · |V|` is the invariant the seat itself selects — in rescaled
variables `κ̃₁ := |V| · κ₁` the condition reads `κ̃₁ + κ₂ = 0`,
independent of seat size. Declarations 2–3 prove the two halves of
that sentence: solvability at the seat is exactly the rescaled
condition (declaration 2, a corollary of the census iff — cited,
never re-proved), and among integer power rescalings of the
family's ratio exactly one exponent keeps a finite nonzero limit
(declaration 3, this brick's real theorem work; the real-exponent
form is explicitly NOT in this brick).

## The Gate-1 qualification, on the face

Even at census grade (a parent integration's grading, not this
lane's), declarations 2–3 are Gate 1's **scaling half at most**.
Gate 1 requires a *family* for the scaling to be about, and the
κ-"family" is a family of **independent seats, not a refinement
family**: seats at different `|V|` are unrelated objects, and
nothing in this pin generates one seat from another. **Nothing in
this pin constructs, assumes, or implies a limit object, and
nothing toward Gate 2 is claimed or implied.** Dial 3 = 0 under
every outcome of this pin. No name for a continuum theory is
adopted (QTFT remains a filed candidate name, not worn).

## The pre-registered kills, on the face (scope §5, verbatim)

- **K-DIAL3-CHOSEN** — fires on any continuum candidate whose
  refinement, trajectory, embedding, or scaling is exhibited /
  chosen rather than derived: if the construction contains a free
  choice that a different choice would alter the limit, the
  candidate is graded a placement and the route retires by grade.
  Standing examples of what this kill fires on, if ever presented
  as forced: the `trajFloorU1` instance's trajectory; any
  hand-embedded seat family; the disclosed factor-2 blocking
  choice.
- **K-DIAL3-LAUNDER** (cf. K-GR-LAUNDER) — fires on any text,
  post, or record that states a finite theorem in continuum
  language (limit, field, flow, manifold) beyond what its proof
  contains; in particular on citing the M-Q3 degenerate-endpoint
  instance or the Tolman toy correspondence as "the continuum
  limit" of the corpus, in any register.
- **K-DIAL3-DEGEN** — fires on a limit whose only proved instance
  sits at a degenerate endpoint of its parameter (coupling → 0,
  β → 0, the free system): a limit of the trivial theory is not a
  forced continuum of the interacting seats, whatever its other
  grades. (The seat-level generalization of K-CONT-DEGEN.)
- **K-DIAL3-SCALE** — fires on a proved theorem exhibiting two
  distinct scalings under which the same seat family carries
  nondegenerate limits with different content: scaling uniqueness
  (clause (ii), Gate 1) is then refuted at that seat, at proof
  rank, and the forcing target must be re-stated or the seat
  retired.
-/

namespace ThetLogos

/-- **The rescaled coupling.** At seat size `n`, the surviving
coupling of the Dial 2 ratio seat: `κ̃₁ = n • κ₁ = (n : ℝ) * κ₁` —
the seat's own product. The seat's solvability condition
`κ₁ * |V| + κ₂ = 0` (census: `ratioSeat_solvable_imp_ratio`,
`ratioSeat_solvable_at_ratio`) is a condition on this product, not
on `κ₁` alone: the ratio `κ₁ / κ₂ = −1 / |V|` dies like `1 / |V|`
while the product is exactly what the condition pins. The
rescaling is the seat's, read off its proved solvability iff —
not a normalisation chosen here. -/
def forcedScalingCoupling (n : ℕ) (κ₁ : ℝ) : ℝ :=
  (n : ℝ) * κ₁

/-- **Size-independence of solvability, in rescaled variables.**
At any site `s` of any finite seat `V`, the Dial 2 ratio seat is
solvable at `(κ₁, κ₂)` iff the rescaled condition
`κ̃₁ + κ₂ = 0` holds, with `κ̃₁ = forcedScalingCoupling |V| κ₁`:
with `n = |V|` this is the arithmetic reading
`κ₁ * n + κ₂ = 0 ↔ κ̃₁ + κ₂ = 0`. The rescaled condition mentions
the seat only through its own selected product — solvability, read
in the seat's surviving variable, does not depend on the seat's
size. A corollary of the census iff: both directions are the
census theorems `ratioSeat_solvable_imp_ratio` /
`ratioSeat_solvable_at_ratio`, cited here, never re-proved. This
is a finite uniformity statement. It constructs no limit and
claims none. -/
theorem forcedScaling_solvable_iff {V : Type*} [Fintype V]
    [DecidableEq V] (s : V) (κ₁ κ₂ : ℝ) :
    (∃ φ, ratioSeatSolves s κ₁ κ₂ φ) ↔
      forcedScalingCoupling (Fintype.card V) κ₁ + κ₂ = 0 := by
  have hform : forcedScalingCoupling (Fintype.card V) κ₁
      = κ₁ * (Fintype.card V : ℝ) := by
    unfold forcedScalingCoupling
    ring
  rw [hform]
  constructor
  · rintro ⟨φ, hφ⟩
    exact ratioSeat_solvable_imp_ratio s κ₁ κ₂ φ hφ
  · intro h
    exact ratioSeat_solvable_at_ratio s κ₁ κ₂ h

/-- **Integer-exponent scaling uniqueness.** Along the solvable
locus, the Dial 2 family's forced ratio at seat size `n` is
`−1 / n`; rescaling the first coupling by `n ^ a` (`a : ℤ`)
rescales the ratio to `n ^ a • (−1 / n) = −n ^ (a − 1)`. This
theorem settles that sequence completely:

- it has the finite nonzero limit `−1` **iff `a = 1`** — the
  seat's own product scaling (`κ̃₁ = n • κ₁`, declaration 1);
- for `a < 1` it tends to `0` (the rescaled content degenerates
  to nothing);
- for `a > 1` it has **no finite limit** (the rescaled content
  diverges).

Exactly one integer scaling keeps the family's proved content
alive, and it is the scaling the seat itself selects. The
real-exponent form is the same content at higher proof cost and
is explicitly NOT in this brick. This is a theorem about a
sequence of finite seat data; it constructs no limit object and
is not a continuum statement (K-DIAL3-LAUNDER fences any such
reading). -/
theorem forcedScaling_exponent_unique (a : ℤ) :
    (Filter.Tendsto (fun n : ℕ => -((n : ℝ) ^ (a - 1)))
        Filter.atTop (nhds (-1)) ↔ a = 1) ∧
    (a < 1 → Filter.Tendsto (fun n : ℕ => -((n : ℝ) ^ (a - 1)))
        Filter.atTop (nhds 0)) ∧
    (1 < a → ∀ L : ℝ, ¬ Filter.Tendsto
        (fun n : ℕ => -((n : ℝ) ^ (a - 1))) Filter.atTop
        (nhds L)) := by
  have hneg : ∀ {b : ℤ}, Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ b)
        Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n : ℕ => -((n : ℝ) ^ b)) Filter.atTop
        (nhds 0) := by
    intro b hb
    simpa using hb.neg
  have hlt : a < 1 → Filter.Tendsto
        (fun n : ℕ => -((n : ℝ) ^ (a - 1))) Filter.atTop
        (nhds 0) := by
    intro ha
    apply hneg
    exact (tendsto_zpow_atTop_zero (show a - 1 < 0 by omega)).comp
      tendsto_natCast_atTop_atTop
  have hgt : 1 < a → ∀ L : ℝ, ¬ Filter.Tendsto
        (fun n : ℕ => -((n : ℝ) ^ (a - 1))) Filter.atTop
        (nhds L) := by
    intro ha L hfL
    obtain ⟨k, hkpos, hkz⟩ : ∃ k : ℕ, 0 < k ∧ a - 1 = (k : ℤ) :=
      ⟨(a - 1).toNat, Int.pos_iff_toNat_pos.mp (by omega),
        (Int.toNat_of_nonneg (by omega)).symm⟩
    have htop : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (a - 1))
        Filter.atTop Filter.atTop := by
      have hfun : (fun n : ℕ => (n : ℝ) ^ (a - 1))
          = (fun n : ℕ => (n : ℝ) ^ k) := by
        funext n
        rw [hkz]
        exact zpow_natCast _ _
      rw [hfun]
      exact (Filter.tendsto_pow_atTop (show k ≠ 0 by omega)).comp
        tendsto_natCast_atTop_atTop
    have hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (a - 1))
        Filter.atTop (nhds (-L)) := by
      have h := hfL.neg
      simpa using h
    exact not_tendsto_nhds_of_tendsto_atTop htop (-L) hlim
  refine ⟨⟨?_, ?_⟩, hlt, hgt⟩
  · intro hlim
    rcases lt_trichotomy a 1 with h | h | h
    · have h0 := hlt h
      have huniq := tendsto_nhds_unique hlim h0
      norm_num at huniq
    · exact h
    · exact absurd hlim (hgt h (-1))
  · intro ha
    have hseq : (fun n : ℕ => -((n : ℝ) ^ (a - 1)))
        = fun _ : ℕ => (-1 : ℝ) := by
      funext n
      rw [ha, show (1 : ℤ) - 1 = 0 by norm_num, zpow_zero]
    rw [hseq]
    exact tendsto_const_nhds

/-- **The frozen forcing target (STATEMENT ONLY).** There exists
a family of finite seats of the corpus — vertex types `V n` with
the seat operators and the seat's proved coupling content (here
carried by its forced ratio `ratio n`) defined at each `n` — such
that:

- **(i) (refinement forced)** each step `V n → V (n + 1)` is given
  by a construction defined from `V n`'s own seat data alone
  (operator, kernel, canonical fields), with no embedding,
  identification, or correspondence chosen from outside the seat,
  and the seat's finite theorems transport along the step by
  proof, not by restatement — in this frozen statement the steps
  stand as the exhibited data `step`, and the "from the seat's own
  data alone" clause is part of the statement's *reading*: any
  future proof offered for this `Prop` must exhibit its steps and
  face K-DIAL3-CHOSEN on their provenance before it counts as an
  attempt at this target;
- **(ii) (scaling forced)** for the family's coupling content
  there is exactly one scaling — one exponent `a`, with the
  normalizing sequence derived from the seat data (here the
  seats' own cardinalities) — under which the rescaled content
  `|V n| ^ a • ratio n` has a finite, nondegenerate limit `L ≠ 0`,
  and every other exponent degenerates: its rescaled content
  tends to `0`, or has no finite limit at all;
- **(iii) (limit characterized)** the limiting object is
  determined by the finite data up to proved correspondence: the
  objects arising from the family (here carried by the predicate
  `arises` on an abstract type `W`) have a unique member — any
  two arising objects are equal, or identified by a proved
  isomorphism / correspondence theorem, whose "proved" clause is
  likewise part of the statement's reading.

A continuum limit of the corpus counts as **forced** only when a
single seat family discharges (i), (ii), and (iii) together, at
census grade. **Not asserted, not proved, not enrolled.** This
definition freezes the statement's shape in advance, so any
future attempt faces this statement and not a paraphrase chosen
after the attempt. Dial 3 = 0 before, during, and after this
pin. -/
def dial3ForcingTarget : Prop :=
  ∃ (V : ℕ → Type) (_ : ∀ n, Fintype (V n))
    (_ : ∀ n, Nonempty (V n))
    (step : ∀ n, V n → V (n + 1))
    (ratio : ∀ n, ℝ) (a : ℤ) (L : ℝ)
    (W : Type) (arises : W → Prop) (limObj : W),
    arises limObj ∧
    (∀ w : W, arises w → w = limObj) ∧
    L ≠ 0 ∧
    Filter.Tendsto
      (fun n : ℕ => ((Fintype.card (V n) : ℝ) ^ a) * ratio n)
      Filter.atTop (nhds L) ∧
    (∀ a' : ℤ, a' ≠ a →
      Filter.Tendsto
        (fun n : ℕ => ((Fintype.card (V n) : ℝ) ^ a') * ratio n)
        Filter.atTop (nhds 0) ∨
      (∀ M : ℝ, ¬ Filter.Tendsto
        (fun n : ℕ => ((Fintype.card (V n) : ℝ) ^ a') * ratio n)
        Filter.atTop (nhds M)))

/-- **Gate 1 of Dial 3, frozen (STATEMENT ONLY).** *Forced finite
uniformity:* for one seat family `V n`, with `ratio n` the
family's proved coupling ratio at seat `n`, the seat data itself
selects exactly one scaling — one exponent `a`, the normalizing
sequence being the seats' own cardinalities — under which the
rescaled content `|V n| ^ a • ratio n` survives nondegenerately
(a finite limit `L ≠ 0`), with every rival exponent proved
degenerate (rescaled content tending to `0`, or carrying no
finite limit). No limit object is claimed at this gate.

**Not asserted, not proved, not enrolled.** The gate's later
discharge is measured against this text. The reading clauses are
part of the frozen statement: `ratio` is the family's *proved*
coupling content (not a free sequence), and the scaling base is
the seat's own cardinality (not a chosen normalisation). This
pin's declarations 2–3 concern the Dial 2 κ-family — a family of
independent seats, not a refinement family — and are at most this
gate's scaling half; they do not discharge this statement. -/
def dial3GateOne : Prop :=
  ∃ (V : ℕ → Type) (_ : ∀ n, Fintype (V n))
    (_ : ∀ n, Nonempty (V n))
    (ratio : ∀ n, ℝ) (a : ℤ) (L : ℝ),
    L ≠ 0 ∧
    Filter.Tendsto
      (fun n : ℕ => ((Fintype.card (V n) : ℝ) ^ a) * ratio n)
      Filter.atTop (nhds L) ∧
    (∀ a' : ℤ, a' ≠ a →
      Filter.Tendsto
        (fun n : ℕ => ((Fintype.card (V n) : ℝ) ^ a') * ratio n)
        Filter.atTop (nhds 0) ∨
      (∀ M : ℝ, ¬ Filter.Tendsto
        (fun n : ℕ => ((Fintype.card (V n) : ℝ) ^ a') * ratio n)
        Filter.atTop (nhds M)))

end ThetLogos
