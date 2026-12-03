import Mathlib.Tactic
import ThetLogos.BoundarySeat
import ThetLogos.NewtonSeatPin

/-!
# ThetLogos.NewtonFallShadowPin — Newton–Einstein bridge, Route 1, Brick NE-1 (lane grade)

Commissioned by Zero, 2026-12-02 10:51 EST: "Fire NE-1" — the only
priced brick of the Newton–Einstein bridge scope
(`~/workspace/your_files/newton-einstein-bridge-scope-2026-12-02.md`,
§4, Route 1). Lane-grade bank only; the census of record is not
moved by this brick. **NO CLAIM · Dials 1/4 (Dial 2 moved
2026-12-02 on Zero's ruling over the gate-1 mover; gates 2–4 of
the name Gravity stand open).** Working module name only — final
naming is Zero's hand.

## The seat

Route 1 of the scope: the fall, derived from the seat. The corpus's
Poisson seat (`ThermalChargePoisson`) has a grounded variant
(`BoundarySeat`): at a ground site `b`, a source `g` has a UNIQUE
potential pinned at the ground — `groundedPotential`, with
`groundedPotential_unique`, `groundedPotential_at_ground`, and
`laplacianOp_groundedPotential` landed there and cited here, never
re-proved. This brick reads that grounded Green potential as a
pair energy and faces it against the Newton seat's proved form
(`NewtonSeatPin.sepU`, over ℚ — the ℚ/ℝ seam of the scope's §2 is
stated on the one theorem that crosses it, never blurred):

- `fallSeatW`: unit weights at a general `Fin n` (the
  `gravShadowWeight` pattern of `GravityShadowPin`, cited);
- `fallPotential s b`: the grounded Green potential of the unit
  source `δₛ` at ground `b`;
- `fallPairEnergy i j`: the pair read over ℝ — the potential of
  the unit source at `i`, grounded at the partner `j`, read back
  at the source `i`, negated. The ground of the read is the
  partner site itself: the seat's own symmetry moves any ground,
  and no third site is chosen (K-NE-EMBED's fence, on the face).

## The content

The pair read carries Newton's *form* at the two decidable seats:
at the ground it vanishes (the grounded seat's own normalization);
at `Fin 2` it is strictly negative (attraction's sign,
`pairU_neg`'s shape) and EQUAL to `sepU` with the seat's own
constant in the constant slot; it is symmetric in the two sites at
every seat; and at `Fin 3` the distance question is DECIDED as a
theorem — the read factors through the seat's graph distance
alone (on this seat the distance is `0` on the diagonal, `1` off
it), the positive arm being the one that is true. The spatial law
at a general seat is NOT stated and NOT claimed: the scope's §2.5
names the missing vocabulary (a seat-derived separation), and this
brick does not supply it.

## Fences and pre-registered kills (scope §3, Route 1)

- **K-NE-COINCIDE** (the K-DIAL1-COINCIDE shape): had the `Fin 3`
  decision landed in its negative arm while `Fin 2` matched, the
  `Fin 2` match would stand exposed as resemblance, not
  correspondence, and every "Newton derived" reading of this brick
  would die at full rank. The decision is stated as the
  disjunction, so whichever arm is true is the theorem.
- **K-NE-G** (K-GR-LAUNDER instance): the constant standing in
  `sepU`'s constant slot in `fallPairEnergy_fin2_eq_sepU` is the
  SEAT'S OWN unit weight, named as the seat's. It is not G, not a
  value of G, and not "G derived at the seat"; printing it as any
  of those — in a brick, a dossier, or a post — is a kill on
  sight.
- **K-NE-EMBED**: no site embedding is chosen anywhere in this
  brick; the ground of every read is the pair's own partner site;
  the ℚ/ℝ seam is crossed only by the explicit cast in the `Fin 2`
  equality. A brick found to need any of those choices retires by
  grade.

**Gates and register.** This brick speaks to gate 2 of the name
Gravity in its FORM half only (attraction's sign, the fall's
shape). The universality half of gate 2 in the D2 sense is not
touched: a field's potential is not a test body's response.
**D2-0..D2-6: untouched, all seven, D2-4 explicitly** — no test
body, no background split, no composition variable, no response
law is stated or implied. Gates 1, 3, 4 untouched. NO CLAIM.
-/

namespace ThetLogos

/-- **The fall seat's weights (brick NE-1, declaration 1).** Unit
weights at a general finite seat `Fin n`: the `gravShadowWeight`
pattern of `GravityShadowPin` (the pattern is cited; the shadow's
own seat is not touched), at general `n` as in
`DialTwoRatioSeatPin.ratioSeatW`. -/
def fallSeatW {n : ℕ} : Fin n → Fin n → ℝ :=
  fun i j => if i = j then 0 else 1

/-- **The grounded Green potential of a unit source (declaration
2).** `fallPotential s b` is the grounded potential of `δₛ` at
ground `b` on the fall seat: `groundedPotential` of `BoundarySeat`,
cited, never re-proved — the unique potential of the source pinned
to `0` at the ground, solving the seat's Poisson equation at every
ungrounded site. The three weight hypotheses are discharged here,
once, from `fallSeatW`'s definition. -/
noncomputable def fallPotential {n : ℕ} (s b : Fin n) : Fin n → ℝ :=
  groundedPotential fallSeatW
    (fun i j => by
      by_cases h : i = j
      · rw [h]
      · have h' : ¬ j = i := fun hj => h hj.symm
        simp [fallSeatW, h, h'])
    (fun i j => by by_cases h : i = j <;> simp [fallSeatW, h])
    (fun i j hij => by
      show (0 : ℝ) < (if i = j then (0 : ℝ) else 1)
      rw [if_neg hij]
      exact one_pos)
    b (Pi.single s 1)

/-- **The pair read over ℝ (declaration 3).** `fallPairEnergy i j`
is the grounded Green potential of the unit source at `i`,
grounded at the partner site `j`, read back at the source `i`,
negated — the seat's own potential read as a pair energy against
the partner mass. The read lives over ℝ, the Poisson seat's field;
the Newton end is ℚ, and the two meet only in
`fallPairEnergy_fin2_eq_sepU`, through an explicit cast (the
scope's §2 seam, named, not blurred). The ground of the read is
the partner itself — no third site, no embedding is chosen
(K-NE-EMBED's fence). -/
noncomputable def fallPairEnergy {n : ℕ} (i j : Fin n) : ℝ :=
  - fallPotential i j i

/-- **Ground zero (declaration 4).** A pair read whose source and
partner coincide is grounded at its own source, and the grounded
potential vanishes at its ground (`groundedPotential_at_ground`,
cited): the energy read at the ground site is `0` — the grounded
seat's own normalization, not a convention added here. -/
theorem fallPairEnergy_ground_zero {n : ℕ} (i : Fin n) :
    fallPairEnergy i i = 0 := by
  have h : fallPotential i i i = 0 :=
    groundedPotential_at_ground _ _ _ _ _ _
  unfold fallPairEnergy
  rw [h, neg_zero]

/-- **Attraction's sign at `Fin 2` (declaration 5).** At distinct
sites of `Fin 2` the pair read is strictly negative — the shape of
`NewtonSeatPin.pairU_neg` (bound pairs have negative energy),
carried here by the seat's own potential: at `Fin 2` the grounded
potential of the unit source is the source's own delta (the seat's
two sites leave a single ungrounded site, where the grounded
equation pins the potential to the source's value — proved here by
`groundedPotential_unique`, cited, against the delta itself),
read back as `1`, and the read negates it. -/
theorem fallPairEnergy_neg (i j : Fin 2) (hij : i ≠ j) :
    fallPairEnergy i j < 0 := by
  have hw : ∀ a b : Fin 2, fallSeatW a b = fallSeatW b a := by
    intro a b
    by_cases h : a = b
    · rw [h]
    · have h' : ¬ b = a := fun hb => h hb.symm
      simp [fallSeatW, h, h']
  have hw0 : ∀ a b : Fin 2, 0 ≤ fallSeatW a b := by
    intro a b
    by_cases h : a = b <;> simp [fallSeatW, h]
  have hpos : ∀ a b : Fin 2, a ≠ b → 0 < fallSeatW a b := by
    intro a b hab
    show (0 : ℝ) < (if a = b then (0 : ℝ) else 1)
    rw [if_neg hab]
    exact one_pos
  have hpot : fallPotential i j = (Pi.single i (1 : ℝ) : Fin 2 → ℝ) := by
    apply groundedPotential_unique fallSeatW hw hw0 hpos j
      ((Pi.single i (1 : ℝ) : Fin 2 → ℝ)) (fallPotential i j) ((Pi.single i (1 : ℝ) : Fin 2 → ℝ))
    · exact groundedPotential_at_ground _ _ _ _ _ _
    · show Function.update (0 : Fin 2 → ℝ) i (1 : ℝ) j = 0
      rw [Function.update_of_ne (Ne.symm hij)]
      exact Pi.zero_apply j
    · intro x hx
      exact laplacianOp_groundedPotential _ _ _ _ _ _ hx
    · intro x hx
      fin_cases x <;> fin_cases i <;> fin_cases j <;>
        simp_all [laplacianOp_apply, Fin.sum_univ_two, fallSeatW,
          Pi.single_eq_same, Pi.single_eq_of_ne]
  unfold fallPairEnergy
  rw [hpot, Pi.single_eq_same]
  norm_num

/-- **The `Fin 2` equality with the Newton seat's form
(declaration 6).** At distinct sites of `Fin 2` the pair read
EQUALS `NewtonSeatPin.sepU` fed the seat's own data: the constant
slot takes **the seat's own unit weight `1`, named as the seat's**
— it is not G, not a value of G, and not G derived (K-NE-G's
fence, on this theorem's face); the mass slots take the unit
source's `1, 1`; the separation slot takes `1`, the `Fin 2` line's
unit separation (the two sites at line positions `0` and `1`, as
in `pairU`'s `|x 1 - x 0|`). The Newton end is ℚ-valued and this
read is ℝ-valued: the equality crosses the scope's §2 seam by the
explicit cast written in the statement, nowhere else. -/
theorem fallPairEnergy_fin2_eq_sepU (i j : Fin 2) (hij : i ≠ j) :
    fallPairEnergy i j =
      ((NewtonSeatPin.sepU 1 1 1 1 : ℚ) : ℝ) := by
  have hw : ∀ a b : Fin 2, fallSeatW a b = fallSeatW b a := by
    intro a b
    by_cases h : a = b
    · rw [h]
    · have h' : ¬ b = a := fun hb => h hb.symm
      simp [fallSeatW, h, h']
  have hw0 : ∀ a b : Fin 2, 0 ≤ fallSeatW a b := by
    intro a b
    by_cases h : a = b <;> simp [fallSeatW, h]
  have hpos : ∀ a b : Fin 2, a ≠ b → 0 < fallSeatW a b := by
    intro a b hab
    show (0 : ℝ) < (if a = b then (0 : ℝ) else 1)
    rw [if_neg hab]
    exact one_pos
  have hpot : fallPotential i j = (Pi.single i (1 : ℝ) : Fin 2 → ℝ) := by
    apply groundedPotential_unique fallSeatW hw hw0 hpos j
      ((Pi.single i (1 : ℝ) : Fin 2 → ℝ)) (fallPotential i j) ((Pi.single i (1 : ℝ) : Fin 2 → ℝ))
    · exact groundedPotential_at_ground _ _ _ _ _ _
    · show Function.update (0 : Fin 2 → ℝ) i (1 : ℝ) j = 0
      rw [Function.update_of_ne (Ne.symm hij)]
      exact Pi.zero_apply j
    · intro x hx
      exact laplacianOp_groundedPotential _ _ _ _ _ _ hx
    · intro x hx
      fin_cases x <;> fin_cases i <;> fin_cases j <;>
        simp_all [laplacianOp_apply, Fin.sum_univ_two, fallSeatW,
          Pi.single_eq_same, Pi.single_eq_of_ne]
  unfold fallPairEnergy
  rw [hpot, Pi.single_eq_same]
  norm_num [NewtonSeatPin.sepU]

/-- **Symmetry of the pair read (declaration 7).** At every seat
the pair read is symmetric in the two sites. For the unit-weight
seat this is a computation, not an appeal: the grounded potential
of `δₐ` at ground `b`, read back at `a`, is `2/|V|` — the explicit
candidate (`0` at the ground, `2/|V|` at the source, `1/|V|`
elsewhere) solves the grounded equation at every ungrounded site,
and `groundedPotential_unique` (cited) makes it THE potential.
Both directions of the read therefore print the same number. -/
theorem fallPairEnergy_symm {n : ℕ} (i j : Fin n) :
    fallPairEnergy i j = fallPairEnergy j i := by
  have hw : ∀ a b : Fin n, fallSeatW a b = fallSeatW b a := by
    intro a b
    by_cases h : a = b
    · rw [h]
    · have h' : ¬ b = a := fun hb => h hb.symm
      simp [fallSeatW, h, h']
  have hw0 : ∀ a b : Fin n, 0 ≤ fallSeatW a b := by
    intro a b
    by_cases h : a = b <;> simp [fallSeatW, h]
  have hpos : ∀ a b : Fin n, a ≠ b → 0 < fallSeatW a b := by
    intro a b hab
    show (0 : ℝ) < (if a = b then (0 : ℝ) else 1)
    rw [if_neg hab]
    exact one_pos
  -- The seat Laplacian at unit weights, read as a sum over the
  -- erased diagonal: the `k = x` term vanishes by the weight.
  have hL : ∀ (ψ : Fin n → ℝ) (x : Fin n),
      laplacianOp fallSeatW ψ x =
        ∑ k ∈ Finset.univ.erase x, (ψ x - ψ k) := by
    intro ψ x
    rw [laplacianOp_apply,
      ← Finset.add_sum_erase Finset.univ
        (fun k => fallSeatW x k * (ψ x - ψ k)) (Finset.mem_univ x)]
    have hx : fallSeatW x x * (ψ x - ψ x) = 0 := by simp [fallSeatW]
    rw [hx, zero_add]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hkx : k ≠ x := (Finset.mem_erase.mp hk).1
    have hwx : fallSeatW x k = 1 := by
      show (if x = k then (0 : ℝ) else 1) = 1
      rw [if_neg (fun h => hkx h.symm)]
    rw [hwx, one_mul]
  -- The key computation: the grounded potential of `δₐ` at ground
  -- `b`, read back at `a`, is `2 / |V|`.
  have key : ∀ a b : Fin n, a ≠ b →
      fallPotential a b a = 2 / (n : ℝ) := by
    intro a b hab
    have hn2 : 2 ≤ n := by
      have hcard : ({a, b} : Finset (Fin n)).card ≤
          (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      rw [Finset.card_pair hab, Finset.card_univ, Fintype.card_fin] at hcard
      exact hcard
    have hn0 : (n : ℝ) ≠ 0 := by
      have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      exact ne_of_gt (lt_of_lt_of_le (by norm_num) h2)
    -- the explicit candidate potential
    set ψ : Fin n → ℝ := fun k =>
      if k = b then 0 else if k = a then 2 / (n : ℝ) else 1 / (n : ℝ) with hψdef
    have hψb : ψ b = 0 := by
      show (if b = b then (0 : ℝ) else
        if b = a then 2 / (n : ℝ) else 1 / (n : ℝ)) = 0
      rw [if_pos rfl]
    have hψa : ψ a = 2 / (n : ℝ) := by
      show (if a = b then (0 : ℝ) else
        if a = a then 2 / (n : ℝ) else 1 / (n : ℝ)) = 2 / (n : ℝ)
      rw [if_neg hab, if_pos rfl]
    have hψo : ∀ k : Fin n, k ≠ b → k ≠ a → ψ k = 1 / (n : ℝ) := by
      intro k hkb hka
      show (if k = b then (0 : ℝ) else
        if k = a then 2 / (n : ℝ) else 1 / (n : ℝ)) = 1 / (n : ℝ)
      rw [if_neg hkb, if_neg hka]
    have hψeq : ∀ x : Fin n, x ≠ b →
        laplacianOp fallSeatW ψ x = (Pi.single a (1 : ℝ) : Fin n → ℝ) x := by
      intro x hxb
      rw [hL]
      by_cases hxa : x = a
      · -- the source site: the sum prints the total charge 1
        rw [hxa]
        rw [← Finset.add_sum_erase (Finset.univ.erase a)
          (fun k => ψ a - ψ k)
          (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩)]
        have hterm : ψ a - ψ b = 2 / (n : ℝ) := by rw [hψa, hψb, sub_zero]
        have hrest : ∑ k ∈ (Finset.univ.erase a).erase b, (ψ a - ψ k) =
            ((n : ℝ) - 2) * (1 / (n : ℝ)) := by
          have hcongr : ∀ k ∈ (Finset.univ.erase a).erase b,
              (ψ a - ψ k) = (1 / (n : ℝ)) := by
            intro k hk
            have hk2 : k ≠ b := (Finset.mem_erase.mp hk).1
            have hk1 : k ≠ a :=
              (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            rw [hψa, hψo k hk2 hk1]
            ring
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
          have hc1 : ((Finset.univ.erase a).erase b).card = n - 2 := by
            rw [Finset.card_erase_of_mem
                (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩),
              Finset.card_erase_of_mem (Finset.mem_univ a),
              Finset.card_univ, Fintype.card_fin]
            omega
          rw [hc1, Nat.cast_sub hn2, Nat.cast_ofNat]
        have htot : 2 / (n : ℝ) + ((n : ℝ) - 2) * (1 / (n : ℝ)) = 1 := by
          have e1 : ((n : ℝ) - 2) * (1 / (n : ℝ)) = 1 - 2 / (n : ℝ) := by
            have h1 : ((n : ℝ) - 2) * (1 / (n : ℝ)) = ((n : ℝ) - 2) / n := by
              rw [mul_one_div]
            rw [h1, sub_div, div_self hn0]
          rw [e1]
          ring
        rw [hterm, hrest, htot]
        simp only [Pi.single_eq_same]
      · -- an ungrounded bystander site: the sum prints 0
        have hxb' : x ≠ a := hxa
        rw [← Finset.add_sum_erase (Finset.univ.erase x)
          (fun k => ψ x - ψ k)
          (Finset.mem_erase.mpr ⟨Ne.symm hxb, Finset.mem_univ b⟩)]
        rw [← Finset.add_sum_erase ((Finset.univ.erase x).erase b)
          (fun k => ψ x - ψ k) (Finset.mem_erase.mpr
            ⟨hab, Finset.mem_erase.mpr
              ⟨fun h => hxb' h.symm, Finset.mem_univ a⟩⟩)]
        have ht1 : ψ x - ψ b = 1 / (n : ℝ) := by
          rw [hψo x hxb hxb', hψb, sub_zero]
        have ht2 : ψ x - ψ a = 1 / (n : ℝ) - 2 / (n : ℝ) := by
          rw [hψo x hxb hxb', hψa]
        have hrest : ∑ k ∈ ((Finset.univ.erase x).erase b).erase a,
            (ψ x - ψ k) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hk1 : k ≠ a := (Finset.mem_erase.mp hk).1
          have hk2 : k ≠ b :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          have hk3 : k ≠ x :=
            (Finset.mem_erase.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).1
          rw [hψo x hxb hxb', hψo k hk2 hk1, sub_self]
        have htot : (1 : ℝ) / n + (1 / n - 2 / n + 0) = 0 := by
          have e1 : (1 : ℝ) / n - 2 / n = -((1 : ℝ) / n) := by
            rw [← sub_div, show (1 : ℝ) - 2 = -1 by norm_num, neg_div]
          rw [add_zero, e1, add_neg_cancel]
        have hsingle : (Pi.single a (1 : ℝ) : Fin n → ℝ) x = 0 := by
          show Function.update (0 : Fin n → ℝ) a (1 : ℝ) x = 0
          rw [Function.update_of_ne hxb']
          exact Pi.zero_apply x
        rw [hsingle, ht1, ht2, hrest]
        exact htot
    have hpot : fallPotential a b = ψ := by
      apply groundedPotential_unique fallSeatW hw hw0 hpos b
        ((Pi.single a (1 : ℝ) : Fin n → ℝ)) (fallPotential a b) ψ
      · exact groundedPotential_at_ground _ _ _ _ _ _
      · exact hψb
      · intro x hx
        exact laplacianOp_groundedPotential _ _ _ _ _ _ hx
      · exact hψeq
    rw [hpot]
    exact hψa
  by_cases hij : i = j
  · rw [hij]
  · unfold fallPairEnergy
    rw [key i j hij, key j i (Ne.symm hij)]

/-- **The `Fin 3` distance decision (declaration 8).** The spatial
half of gate 2, decided at the first seat where it can fail: at
`Fin 3`, does the pair read factor through the seat's graph
distance alone — on the unit-weight seat the distance is `0` on
the diagonal and `1` off it, so factoring means a single value at
every distinct pair — or do two configurations share a separation
and print different energies? The statement is the disjunction,
posed in advance: **whichever arm is true is the theorem**
(K-NE-COINCIDE's fence). The arm that lands is the POSITIVE one:
every distinct pair at `Fin 3` prints `-2/3` (the `2/|V|` of
`fallPairEnergy_symm`'s computation, negated), and the diagonal
prints `0` — so the read IS a function of separation alone at
this seat, and the `Fin 2` match is not exposed as resemblance.
What this does NOT decide: the spatial law at a general seat,
which stays unstatable for want of a seat-derived separation
(scope §2.5). -/
theorem fallPairEnergy_fin3_distance_decision :
    (∃ f : ℕ → ℝ, ∀ i j : Fin 3,
      fallPairEnergy i j = f (if i = j then 0 else 1)) ∨
    (∃ i j i' j' : Fin 3, i ≠ j ∧ i' ≠ j' ∧
      fallPairEnergy i j ≠ fallPairEnergy i' j') := by
  have hw : ∀ a b : Fin 3, fallSeatW a b = fallSeatW b a := by
    intro a b
    by_cases h : a = b
    · rw [h]
    · have h' : ¬ b = a := fun hb => h hb.symm
      simp [fallSeatW, h, h']
  have hw0 : ∀ a b : Fin 3, 0 ≤ fallSeatW a b := by
    intro a b
    by_cases h : a = b <;> simp [fallSeatW, h]
  have hpos : ∀ a b : Fin 3, a ≠ b → 0 < fallSeatW a b := by
    intro a b hab
    show (0 : ℝ) < (if a = b then (0 : ℝ) else 1)
    rw [if_neg hab]
    exact one_pos
  -- Every distinct pair at `Fin 3` prints `-2/3`.
  have hval : ∀ i j : Fin 3, i ≠ j → fallPairEnergy i j = -(2 / 3 : ℝ) := by
    intro i j hij
    have hpot : fallPotential i j =
        (fun k => if k = j then (0 : ℝ) else if k = i then 2 / 3 else 1 / 3) := by
      apply groundedPotential_unique fallSeatW hw hw0 hpos j
        (Pi.single i 1) (fallPotential i j)
        (fun k => if k = j then (0 : ℝ) else if k = i then 2 / 3 else 1 / 3)
      · exact groundedPotential_at_ground _ _ _ _ _ _
      · show (if j = j then (0 : ℝ) else
          if j = i then 2 / 3 else 1 / 3) = 0
        rw [if_pos rfl]
      · intro x hx
        exact laplacianOp_groundedPotential _ _ _ _ _ _ hx
      · intro x hx
        fin_cases x <;> fin_cases i <;> fin_cases j <;>
          simp_all [laplacianOp_apply, Fin.sum_univ_three, fallSeatW] <;>
          norm_num [laplacianOp_apply, Fin.sum_univ_three, fallSeatW]
    unfold fallPairEnergy
    rw [hpot]
    show -((if i = j then (0 : ℝ) else
      if i = i then 2 / 3 else 1 / 3)) = -(2 / 3 : ℝ)
    rw [if_neg hij, if_pos rfl]
  refine Or.inl ⟨fun d => if d = 0 then (0 : ℝ) else -(2 / 3 : ℝ), ?_⟩
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [fallPairEnergy_ground_zero]
    simp
  · rw [hval i j hij]
    simp [hij]

/-- **The brick's form (declaration 9).** Brick NE-1's content as
one registered predicate: ground zero at every seat; attraction's
sign and the `sepU` equality at `Fin 2` (the seat constant named
as the seat's — K-NE-G's fence rides on this registration); the
pair read's symmetry at every seat; and the `Fin 3` distance
decision, stated as its disjunction so the landed arm is part of
the form. Form only: no response law, no test body, no value of
G — D2-0..D2-6 untouched, D2-4 explicitly. -/
def fallShadowForm : Prop :=
  (∀ (n : ℕ) (i : Fin n), fallPairEnergy i i = 0) ∧
  (∀ i j : Fin 2, i ≠ j → fallPairEnergy i j < 0) ∧
  (∀ i j : Fin 2, i ≠ j → fallPairEnergy i j =
    ((NewtonSeatPin.sepU 1 1 1 1 : ℚ) : ℝ)) ∧
  (∀ (n : ℕ) (i j : Fin n), fallPairEnergy i j = fallPairEnergy j i) ∧
  ((∃ f : ℕ → ℝ, ∀ i j : Fin 3,
      fallPairEnergy i j = f (if i = j then 0 else 1)) ∨
    (∃ i j i' j' : Fin 3, i ≠ j ∧ i' ≠ j' ∧
      fallPairEnergy i j ≠ fallPairEnergy i' j'))

/-- **The card (declaration 10).** The fall shadow form holds:
declarations 4–8, assembled. The fences ride on the card's face —
K-NE-COINCIDE adjudicated by declaration 8's landed arm (the
positive arm: the read factors through separation at `Fin 3`, so
the `Fin 2` equality is correspondence at the decidable seats,
not resemblance); K-NE-G fenced by declaration 6's naming (the
seat's own unit weight in the constant slot, never G); K-NE-EMBED
fenced by the read's construction (the ground is the pair's own
partner; no embedding chosen; the ℚ/ℝ seam crossed only by the
named cast). Lane grade: this card banks in the lane and moves
no census. -/
theorem fall_shadow_card : fallShadowForm :=
  ⟨@fallPairEnergy_ground_zero, fallPairEnergy_neg,
   fallPairEnergy_fin2_eq_sepU, @fallPairEnergy_symm,
   fallPairEnergy_fin3_distance_decision⟩

end ThetLogos
