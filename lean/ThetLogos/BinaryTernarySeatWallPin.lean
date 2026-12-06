import Mathlib

/-!
# ThetLogos.BinaryTernarySeatWallPin — the binary/ternary seat wall (Brick "SEAT WALL", lane grade)

Priced in the binary–ternary transformation scope of
2026-12-04 (`~/workspace/your_files/binary-ternary-transformation-scope-2026-12-04.md`,
§5, the close): the wall pin — the obstacle, made a theorem.
Working label `BinaryTernarySeatWallPin` (naming is Zero's
hand; the working label stands). Lane-grade bank only; the
census of record is not moved by this pin.

## The charter

The scope's central unexamined obstacle (its O-f(ii)): the
seat-group wall is load-bearing in the sign-collapse
obstacle (O-b) and was nowhere stated. This pin states it.
Between the binary seat group `Multiplicative (ZMod 2)`
(order 2) and the ternary seat group
`Multiplicative (ZMod 3)` (order 3) there is **no nontrivial
monoid homomorphism in either direction** — every hom is the
trivial hom, because the order of any image element divides
both 2 and 3. The wall is a **separation** result: the two
seat groups admit no structure-carrying map between them at
the hom level at all.

What this buys (scope §5): the grading collapse of O-b and
the absence registered as X-19 become a cited theorem
instead of an unstated lemma; every future binary↔ternary
proposal must route around a proved wall or name itself a
non-homomorphism (a bare choice — where K-DIAL1-COINCIDE's
fence is waiting).

The transformation itself — a structure-carrying conversion
between the corpus's binary and ternary seats/objects — is
priced **ZERO** by the scope, not statable as priced work
today, with its missing terms named (MT-BT-1 a carrier map,
unchoosable without a principle the record does not contain;
MT-BT-2 a determination principle; MT-BT-3 the reverse
product construction; MT-BT-4 the N0 reconciliation). This
pin is the wall, not the transformation.

Stands on Mathlib group theory only (`orderOf`, `MonoidHom`
API); no corpus imports.

## The pre-registered kills, on the face (scope §5, verbatim)

- **K-BT-WALL-LEAK** — the wall is a SEPARATION result; any
  citation of it as a bridge, unification, or transformation
  fires the kill on the citing work.
- **K-BT-DIAL** — the brick is dial-ineligible under every
  outcome; NO CLAIM.

**Grade if landed:** lane-grade T1 theorems. **Dials move 0
under every outcome. NO CLAIM.**
-/

namespace ThetLogos

/-- **The wall, binary → ternary** (declaration 1 of Brick
SEAT WALL): every monoid homomorphism
`Multiplicative (ZMod 2) →* Multiplicative (ZMod 3)` is the
trivial hom. Proof: an element of the source squares to 1
(the source seat has exponent 2), so the image's square is 1
by `map_pow`; an element of the target cubes to 1 (exponent
3); hence the image's order divides both 2 and 3, so it is
1, so the image is 1. -/
theorem zmod_two_hom_three_trivial
    (f : Multiplicative (ZMod 2) →* Multiplicative (ZMod 3))
    (g : Multiplicative (ZMod 2)) : f g = 1 := by
  have hsrc : g ^ 2 = 1 := by
    have ha : ∀ a : ZMod 2, a + a = 0 := by decide
    conv_lhs => rw [← ofAdd_toAdd g]
    rw [pow_two, ← ofAdd_add, ha, ofAdd_zero]
  have htgt : (f g) ^ 3 = 1 := by
    have ha : ∀ a : ZMod 3, a + (a + a) = 0 := by decide
    conv_lhs => rw [← ofAdd_toAdd (f g)]
    rw [pow_three, ← ofAdd_add, ← ofAdd_add, ha,
      ofAdd_zero]
  have hfg2 : (f g) ^ 2 = 1 := by rw [← map_pow, hsrc, map_one]
  have hdvd2 : orderOf (f g) ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hfg2
  have hdvd3 : orderOf (f g) ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr htgt
  have hdvd1 : orderOf (f g) ∣ 1 := by
    have h := Nat.dvd_gcd hdvd2 hdvd3
    rwa [show Nat.gcd 2 3 = 1 by decide] at h
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd1)

/-- **The wall, ternary → binary** (declaration 2 of Brick
SEAT WALL): every monoid homomorphism
`Multiplicative (ZMod 3) →* Multiplicative (ZMod 2)` is the
trivial hom. The same wall from the other side: the source
seat has exponent 3, the target exponent 2, and the image's
order divides both. -/
theorem zmod_three_hom_two_trivial
    (f : Multiplicative (ZMod 3) →* Multiplicative (ZMod 2))
    (g : Multiplicative (ZMod 3)) : f g = 1 := by
  have hsrc : g ^ 3 = 1 := by
    have ha : ∀ a : ZMod 3, a + (a + a) = 0 := by decide
    conv_lhs => rw [← ofAdd_toAdd g]
    rw [pow_three, ← ofAdd_add, ← ofAdd_add, ha,
      ofAdd_zero]
  have htgt : (f g) ^ 2 = 1 := by
    have ha : ∀ a : ZMod 2, a + a = 0 := by decide
    conv_lhs => rw [← ofAdd_toAdd (f g)]
    rw [pow_two, ← ofAdd_add, ha, ofAdd_zero]
  have hfg3 : (f g) ^ 3 = 1 := by rw [← map_pow, hsrc, map_one]
  have hdvd3 : orderOf (f g) ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr hfg3
  have hdvd2 : orderOf (f g) ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr htgt
  have hdvd1 : orderOf (f g) ∣ 1 := by
    have h := Nat.dvd_gcd hdvd3 hdvd2
    rwa [show Nat.gcd 3 2 = 1 by decide] at h
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd1)

/-- **The seat wall, as a card** (declaration 3 of Brick SEAT
WALL): the two directions joined — no monoid homomorphism
between the binary and ternary seat groups is anything but
trivial, in either direction. A SEPARATION result: citing
this card as a bridge, unification, or transformation fires
K-BT-WALL-LEAK on the citing work. -/
theorem binary_ternary_seat_wall :
    (∀ f : Multiplicative (ZMod 2) →* Multiplicative (ZMod 3), ∀ g, f g = 1)
      ∧ (∀ f : Multiplicative (ZMod 3) →* Multiplicative (ZMod 2),
          ∀ g, f g = 1) :=
  ⟨fun f g => zmod_two_hom_three_trivial f g,
    fun f g => zmod_three_hom_two_trivial f g⟩

end ThetLogos
