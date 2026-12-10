import ThetLogos.PairPrimitivePin

/-!
# ThetLogos.PairUnityEqualityExchangePin — the pair's unity-face and equality-face, and their exchange (T5/FRONTIER; finite shadow)

Scope of record:
`~/workspace/your_files/scope-thet-unity-equality-supersymmetry-2026-12-09.md`.
Zero ordered the build 2026-12-09 23:37 EST ("build it").
The scope's verdict: Reading A — an involutive exchange on
the pair seat's registered face-structure exchanging the
unity-face and the equality-face, preserving
`pairCoincidence` — is STATABLE-BLOCKED on **MT-UE-1**
(the pair's unity-primitive does not exist in-tree).
This module discharges MT-UE-1 at Brick UE-1 and proves
the preservation on the finite exhibit class at Brick
UE-2. T5 / FRONTIER grade. NO CLAIM.

## NAMING — ruled, and the collision carded

The name `pairUnity` was ruled under Zero's delegation
of 2026-12-09 23:46 EST ("I give you permission to name
logically"). Collision carded per the scope: `pairUnity`
is NOT `Unity` the OG datum of the gravity line
(Register A — `UnityInertiaPin` / `OGPin`'s `OGDatum`),
a different referent on a different line. The
K-T12-NAME discipline is satisfied by the distinct
lowercase pair-family name, seated beside `pairIdentity`
in PairPrimitivePin's own family (`pairGen` /
`pairIdentity` / `pairCoincidence` / `pairStarFlip` /
`pairTurn`). One referent: the unity-face of the pair,
a primitive of the pair. This module does NOT import,
reference, or identify the OG Unity datum in any way —
that substitution is K-UE-COSTUME, armed below.

## MT-UE-1 discharge — the scope's four conditions, one by one

1. **A pinned referent.** `pairUnity v p : Prop := v p.1 = v p.2`
   is defined from the pair seat's own data alone: the
   pair and its reading `v` — the two components read as
   one value. Built from the seat's own data, not chosen
   to make the exchange hold.
2. **A naming ruling from Zero.** GIVEN — see the
   naming card above: `pairUnity`, ruled under Zero's
   delegation of 2026-12-09 23:46 EST, the collision
   carded on the module's face.
3. **Non-triviality.** `pairUnity_ne_pairIdentity` below
   is a PROVED fact, not an assertion: on the named
   non-faithful constant reading over `Fin 2`, the pair
   `(0, 1)` satisfies `pairUnity` and does NOT satisfy
   `pairIdentity`. The faces separate in extension; the
   unity-face is not the equality face restated, and
   K-UE-COSTUME does not fire.
4. **Seat discipline.** The registration is statement-form
   plus a finite exhibit (Brick UE-2), in the
   `PairPrimitivePin` genre: it asserts the face's seat,
   not the doctrine.

## Why the exchange is seated on the face-structure, not on points

On the registered (faithful) class the two loci coincide
as sets (`pairCoincidence_holds`), so a point map
exchanging them is vacuous; off that class the loci
differ in size and no seat-data map exchanges them. The
exchange therefore lives on the presentations — the
registered face-structure — which is Reading A's letter.
K-UE-COSTUME is armed over any presentation of the swap
as more than this.

## Kills armed and inherited

- **K-UE-COSTUME** — if the unity-face is the equality
  face restated, or the exchange is the identity on
  faces, the line dies at registration.
- **K-UE-EXCHANGE** — if on the exhibit seat the exchange
  moves a balanced configuration off the identity locus
  (or vice versa), the exchange reading is DEAD at the
  finite level and banks at proof rank.
- **K-UE-ROOT** — any form seating unity or equality
  ABOVE the pair, or as a replacement root, dies on
  contact with the 2026-11-26 fence. The faces here are
  seated INSIDE the pair, as its own faces; the pair
  remains the single primitive.
- Standing kills inherited: K-TET-VALUE, K-TETE-IDENTITY,
  K-TETE-AXIOM, K-PAIR-BALANCE.

## Ceiling (scope §5, verbatim in substance)

Finite shadow in the PairPrimitivePin genre; NOT
physical or SUSY-QM supersymmetry (both in-tree fenced
referents untouched); NOT doctrine-grade primitivity
(the ruling's register is Zero's; this tests its finite
shadow only); the OG Unity datum is not imported,
touched, or identified with the pair's unity-face; Tet
is the name of the equality, never a value (K-TET-VALUE
stands); dials not implicated, dials move 0; NO CLAIM.
-/

namespace ThetLogos

/-- **The pair's unity-face** (name `pairUnity` ruled
under Zero's delegation of 2026-12-09 23:46 EST — see
the header's naming card).** The two components of the pair read as
one value under the reading `v`: `v p.1 = v p.2`. This
is MT-UE-1's pinned referent, built from the pair seat's
own data (the pair and its reading), standing beside
`pairIdentity` — the equality face — in the pair's own
vocabulary. -/
def pairUnity {α : Type*} (v : α → ℤ) (p : α × α) : Prop :=
  v p.1 = v p.2

/-- **The unity-face IS the balance face, under its unity
reading.** `pairUnity v p ↔ pairBalanced v p`: the two
components read as one exactly when their imbalance
`v p.1 - v p.2` vanishes. Route: `sub_eq_zero` over
`pairCharge`'s definition; no census theorem is
re-proved. -/
theorem pairUnity_iff_balanced {α : Type*} (v : α → ℤ) (p : α × α) :
    pairUnity v p ↔ pairBalanced v p := by
  show v p.1 = v p.2 ↔ v p.1 - v p.2 = 0
  exact sub_eq_zero.symm

/-- **Non-triviality, proved (MT-UE-1 condition 3).** On
the named NON-faithful reading — the constant reading
`v := fun _ => 0` over `Fin 2` — the faces separate in
extension: the pair `(0, 1)` satisfies the unity-face
(both components read `0`) and does NOT satisfy the
identity face (`pairGen (0, 1) = (1, 0) ≠ (0, 1)`).
So `pairUnity` is not `pairIdentity` restated, and
K-UE-COSTUME does not fire. The unity side is `rfl`
(both components read `0`); the identity side reduces
to the concrete `Fin 2` inequality `1 ≠ 0`, discharged
by kernel `decide` over the exhibit — the pin's own
exhibit method (this is not a `Rat` goal). -/
theorem pairUnity_ne_pairIdentity :
    pairUnity (fun _ : Fin 2 => (0 : ℤ)) (0, 1) ∧
      ¬ pairIdentity ((0, 1) : Fin 2 × Fin 2) := by
  refine ⟨rfl, fun h => ?_⟩
  have h2 : ((0, 1) : Fin 2 × Fin 2).1 = ((0, 1) : Fin 2 × Fin 2).2 :=
    (pairGen_eq_iff (0, 1)).mp h
  exact (by decide : ((0, 1) : Fin 2 × Fin 2).1 ≠ ((0, 1) : Fin 2 × Fin 2).2) h2

/-- **The pair's registered face-structure.** The two
onenesses of the pair, as an ordered pair of faces:
first the unity-face (`pairUnity v` — the two components
read as one value), second the equality-face
(`pairIdentity` — the two components are one element of
the seat: the diagonal, the Tet seat). -/
def pairFaces {α : Type*} (v : α → ℤ) :
    (α × α → Prop) × (α × α → Prop) :=
  (pairUnity v, pairIdentity)

/-- **The face exchange.** The involutive swap on the
face-structure: it exchanges the unity-face and the
equality-face, `(F.1, F.2) ↦ (F.2, F.1)`. It acts on the
presentations (the registered faces), not on points of
the seat — see the header for why no point map can carry
this exchange. -/
def pairFaceExchange {α : Type*} (F : (α × α → Prop) × (α × α → Prop)) :
    (α × α → Prop) × (α × α → Prop) :=
  (F.2, F.1)

/-- **The exchange is involutive.** Exchanging the faces
twice returns the face-structure itself:
`pairFaceExchange (pairFaceExchange F) = F`. -/
theorem pairFaceExchange_involutive {α : Type*} (F : (α × α → Prop) × (α × α → Prop)) :
    pairFaceExchange (pairFaceExchange F) = F := by
  cases F with
  | mk a b => rfl

/-- **Coincidence over a face-pair, generalised.** A
face-pair `F` coincides under the reading `v` when, on a
faithful reading, the two faces agree on every pair:
`Function.Injective v → ∀ p, F.1 p ↔ F.2 p`. At
`F = pairFaces v` this is `pairCoincidence` transported
through `pairUnity_iff_balanced`. -/
def pairFacesCoincide {α : Type*} (F : (α × α → Prop) × (α × α → Prop))
    (v : α → ℤ) : Prop :=
  Function.Injective v → ∀ p : α × α, F.1 p ↔ F.2 p

/-- **The preservation statement, pinned (statement only
at Brick UE-1, per the scope's pricing).** The exchange
preserves coincidence: the exchanged face-structure
coincides under `v` if and only if the unexchanged one
does. Brick UE-2's charge is this statement PROVED on
the exhibit class — or K-UE-EXCHANGE. -/
def pairExchangePreservesCoincidence {α : Type*} (v : α → ℤ) : Prop :=
  pairFacesCoincide (pairFaceExchange (pairFaces v)) v ↔
    pairFacesCoincide (pairFaces v) v

/-!
## Brick UE-2 — the finite exhibit (appended at Brick UE-2's banking)

The preservation, PROVED on the exhibit class: the
`Fin n` canonical seats of `pairFin_coincidence` (the
Fin-lifted reading `i ↦ (i.val : ℤ)`, faithful by
`pairFinReading_injective`). The unity-face locus is
listed on the exhibit seat (the pin's own exhibit
method: kernel `decide` over `Fin`/`ℤ`, loci LISTED),
and the exchanged coincidence is closed from
`pairFin_coincidence` (cited, never re-proved)
transported through `pairUnity_iff_balanced` and
↔-symmetry. K-UE-EXCHANGE does not fire: on the exhibit
class the exchange moves no balanced configuration off
the identity locus — the exchanged coincidence is the
same coincidence, read in the other face order.

Ceiling (scope §5, verbatim in substance): finite shadow
in the PairPrimitivePin genre; NOT physical or SUSY-QM
supersymmetry (both in-tree fenced referents untouched);
NOT doctrine-grade primitivity (the ruling's register is
Zero's; this tests its finite shadow only); the OG Unity
datum is not imported, touched, or identified with the
pair's unity-face; Tet is the name of the equality,
never a value (K-TET-VALUE stands); dials not
implicated, dials move 0; NO CLAIM.
-/

/-- **The unity-face locus, as a listed set.** On a
finite seat, the pairs whose two components read as one
value, collected as a `Finset`: the listing form of
`pairUnity`, mirroring `pairBalanceLocus` /
`pairIdentityLocus`, so an exhibit can put the
unity-face on the page. -/
def pairUnityLocus {α : Type*} [Fintype α] [DecidableEq α]
    (v : α → ℤ) : Finset (α × α) :=
  Finset.univ.filter (fun p => v p.1 = v p.2)

/-- **The exhibit's unity-face locus, listed.** On the
`Fin 3` seat under its canonical reading
(`pairExhibitReading`), the unity-face pairs are exactly
the three diagonal pairs — computed by kernel `decide`,
the whole seat enumerated. The unity-face, listed, is
the diagonal: the same listing as both loci of
`PairPrimitivePin`'s Brick 1 exhibit. -/
theorem pairUnityLocus_fin3 :
    pairUnityLocus pairExhibitReading = {(0, 0), (1, 1), (2, 2)} := by
  decide

/-- **The coincidence on the exhibit class, in face
form.** For every `n`, the unexchanged face-structure
coincides at the canonical Fin reading: the unity-face
agrees with the equality-face on every pair. Route:
`pairUnity_iff_balanced` transported into the cited
`pairFin_coincidence`. -/
theorem pairFin_facesCoincide (n : ℕ) :
    pairFacesCoincide (pairFaces (fun i : Fin n => (i.val : ℤ)))
      (fun i : Fin n => (i.val : ℤ)) :=
  fun _hv p =>
    (pairUnity_iff_balanced _ p).trans (pairFin_coincidence n p)

/-- **The exchanged coincidence on the exhibit class.**
For every `n`, the EXCHANGED face-structure also
coincides at the canonical Fin reading: the equality-face
agrees with the unity-face on every pair — the cited
coincidence read in the other face order, through
↔-symmetry and `pairUnity_iff_balanced`. The exchange
moves no balanced configuration off the identity locus:
K-UE-EXCHANGE does not fire. -/
theorem pairFin_facesCoincide_exchanged (n : ℕ) :
    pairFacesCoincide (pairFaceExchange (pairFaces (fun i : Fin n => (i.val : ℤ))))
      (fun i : Fin n => (i.val : ℤ)) :=
  fun _hv p =>
    (pairFin_coincidence n p).symm.trans (pairUnity_iff_balanced _ p).symm

/-- **The preservation, PROVED on the exhibit class.**
For every `n`, `pairExchangePreservesCoincidence` holds
at the canonical Fin reading: the exchanged
face-structure coincides if and only if the unexchanged
one does — both sides are outright proved above, so the
iff is discharged in both directions. This is Brick
UE-1's pinned statement, landed on the exhibit class. -/
theorem pairFin_exchangePreserves (n : ℕ) :
    pairExchangePreservesCoincidence (fun i : Fin n => (i.val : ℤ)) :=
  Iff.intro (fun _ => pairFin_facesCoincide n)
    (fun _ => pairFin_facesCoincide_exchanged n)

/-- **Closing card: the finite shadow, landed.** For
every `n`, on the `Fin n` canonical seat, the pair's two
registered faces — unity and equality — admit the
involutive exchange of Brick UE-1, and the exchange
preserves their coincidence. Ceiling per the Brick UE-2
header: a finite shadow in the PairPrimitivePin genre
only; NOT physical or SUSY-QM supersymmetry; NOT
doctrine-grade primitivity; the OG Unity datum
untouched and unidentified; Tet the name of the
equality, never a value; dials move 0; NO CLAIM. -/
theorem pairUnityEqualityExchange_finite_shadow (n : ℕ) :
    pairExchangePreservesCoincidence (fun i : Fin n => (i.val : ℤ)) ∧
      pairFacesCoincide (pairFaces (fun i : Fin n => (i.val : ℤ)))
        (fun i : Fin n => (i.val : ℤ)) :=
  ⟨pairFin_exchangePreserves n, pairFin_facesCoincide n⟩

end ThetLogos
