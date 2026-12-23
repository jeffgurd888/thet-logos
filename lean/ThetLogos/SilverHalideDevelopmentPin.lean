import ThetLogos.SilverHalideEmulsionSeatPin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Card

/-!
# SilverHalideDevelopmentPin — H-4 of the silver halide emulsion line

Lane grade only — built in an isolated worktree, not integrated, not in
the census. NO CLAIM. Dials 1/4, moved 0.

H-4 of the silver halide emulsion line; governing scope:
`silver-halide-emulsion-scope-2026-12-23.md` §3 (H-4), §4 conjunct 4,
§5 (pre-registered kills), §6 chairs H-C4(a) and H-C5(a), §7 (the
conjunct-4 weakness paragraph), §9 fences.

## Development as readout (chair H-C4(a))

Development is a READOUT — a map on configurations: the developed
readout, the wash map, the amplification bookkeeping. No development
step, no developer, no time. This brick depends on H-1 alone: it does
not import the H-2 or H-3 modules — development reads the latent
configuration, whichever dynamics produced it, and that independence
is part of the brick's content.

## Amplification as bookkeeping (chair H-C5(a))

The amplification datum `A : ℕ` is carried as seat data with NO
value — the physical ~10⁹ is an external figure about real grains and
appears nowhere in this module (K-HALIDE-VALUE). The developed weight
`A × (number of developed sites)` is a defined readout; its identities
are accounting, true for every `A` and every `ν`, and this brick says
so: what development preserves and what it destroys are the theorems;
the accounting identity itself constrains nothing about silver halide
(§7's named weakness, carried here so no later citation can borrow
strength).

## Information loss, plainly

Wash is not injective; its fiber is characterized exactly
(`wash_eq_iff`) and exhibited (`wash_fiber_pair`). What development
destroys is a theorem of this brick, not a remark: all sub-threshold
information, in full.

## Kills at this brick

* K-HALIDE-VALUE DOES NOT FIRE: `A` and `ν` carry no values.
* K-HALIDE-COPY-SMUGGLE DOES NOT FIRE: no rope-life module is
  imported, and no copying object (`Induction`, `CopyOf`, or any
  merged-locus object) is used anywhere in this module.
* K-HALIDE-THRESHOLD-TRIVIAL DOES NOT FIRE: developability is the
  count predicate throughout.
* K-HALIDE-EXAM-SWAP NOT APPLICABLE: there is no exam at this brick;
  the fiber pair is proved here in general form for H-5 to
  instantiate at its derived seat.
* K-TST-STRING STAYS ARMED; K-TST-MATTER STAYS ARMED (the developed
  weight is a bookkeeping count, never a mass).

## Finite grade only

Finite sites, natural-number counts. Nothing physical is claimed.
-/

namespace ThetLogos.SilverHalideDevelopmentPin

open ThetLogos.SilverHalideEmulsionSeatPin

variable {n : ℕ} {S : EmulsionSeat n} {c c₁ c₂ : Fin n → ℕ} {s : Fin n}
  {A : ℕ}

/-- The developed readout: `1` at developed sites, `0` at
sub-threshold sites. Development packaged as a map on configurations
(chair H-C4(a)). -/
def developedReadout (S : EmulsionSeat n) (c : Fin n → ℕ) : Fin n → ℕ :=
  fun s => if S.nu ≤ c s then 1 else 0

/-- The developed weight: the amplification datum `A` (carried, with
no value — chair H-C5(a)) times the number of developed sites. A
bookkeeping readout. -/
def developedWeight (S : EmulsionSeat n) (A : ℕ) (c : Fin n → ℕ) : ℕ :=
  A * (developedSet S c).card

/-- The wash map (the fixer's removal, as a function): agrees with
the configuration at developed sites and is `0` at every
sub-threshold site. -/
def wash (S : EmulsionSeat n) (c : Fin n → ℕ) : Fin n → ℕ :=
  fun s => if S.nu ≤ c s then c s else 0

/-- The developed readout is `1` exactly at developed sites. -/
theorem developedReadout_eq_one_iff :
    developedReadout S c s = 1 ↔ Developed S c s := by
  by_cases h : S.nu ≤ c s <;> simp [developedReadout, Developed, h]

/-- The developed readout is `0` exactly at sub-threshold sites. -/
theorem developedReadout_eq_zero_iff :
    developedReadout S c s = 0 ↔ ¬ Developed S c s := by
  by_cases h : S.nu ≤ c s <;> simp [developedReadout, Developed, h]

/-- The developed readout sums to the number of developed sites. -/
theorem sum_developedReadout :
    ∑ s, developedReadout S c s = (developedSet S c).card := by
  have h : (developedSet S c).card
      = ∑ s : Fin n, if S.nu ≤ c s then 1 else 0 := by
    simp [developedSet, Finset.card_filter]
  rw [h]
  apply Finset.sum_congr rfl
  intro s _
  rfl

/-- Wash agrees with the configuration at developed sites. -/
theorem wash_developed (h : Developed S c s) : wash S c s = c s := by
  unfold wash
  rw [if_pos (show S.nu ≤ c s from h)]

/-- Wash sends sub-threshold sites to `0`. -/
theorem wash_sub (h : ¬ Developed S c s) : wash S c s = 0 := by
  unfold wash
  rw [if_neg (show ¬ S.nu ≤ c s from h)]

/-- Wash never raises a count. -/
theorem wash_le : wash S c s ≤ c s := by
  by_cases h : Developed S c s
  · rw [wash_developed h]
  · rw [wash_sub h]; exact Nat.zero_le _

/-- Development factors through wash: a site is developed in the
washed configuration iff it was developed before washing. -/
theorem developed_wash_iff :
    Developed S (wash S c) s ↔ Developed S c s := by
  constructor
  · intro h
    by_contra hnc
    rw [developed_iff, wash_sub hnc] at h
    have hpos := S.nu_pos
    omega
  · intro h
    rw [developed_iff, wash_developed h]
    exact h

/-- The developed set of the washed configuration is the developed
set of the configuration: development reads exactly what wash
preserves. -/
theorem developedSet_wash :
    developedSet S (wash S c) = developedSet S c := by
  ext x
  simp only [mem_developedSet]
  exact developed_wash_iff

/-- Wash is idempotent: washing a washed configuration changes
nothing. -/
theorem wash_idempotent : wash S (wash S c) = wash S c := by
  funext x
  by_cases h : Developed S c x
  · rw [wash_developed (developed_wash_iff.mpr h), wash_developed h]
  · have h2 : ¬ Developed S (wash S c) x :=
      fun hd => h (developed_wash_iff.mp hd)
    rw [wash_sub h2, wash_sub h]

/-- The accounting identity: the developed weight after wash equals
the developed weight before wash — amplification counts developed
sites only, and wash changes no developed site. True for every `A`
and every `ν`; accounting, not physics (§7). -/
theorem developedWeight_wash :
    developedWeight S A (wash S c) = developedWeight S A c := by
  unfold developedWeight
  rw [developedSet_wash]

/-- The fiber of wash, characterized exactly: two configurations
wash to the same configuration iff they have the same developed
sites and agree at every developed site. Sub-threshold counts are
exactly what wash destroys. -/
theorem wash_eq_iff :
    wash S c₁ = wash S c₂ ↔
      ∀ s, (Developed S c₁ s ↔ Developed S c₂ s) ∧
        (Developed S c₁ s → c₁ s = c₂ s) := by
  constructor
  · intro h s
    have hw : wash S c₁ s = wash S c₂ s := congrFun h s
    have hiff : Developed S c₁ s ↔ Developed S c₂ s := by
      constructor
      · intro h1
        have hd : Developed S (wash S c₂) s := by
          have h3 : Developed S (wash S c₁) s :=
            developed_wash_iff.mpr h1
          rw [developed_iff] at h3 ⊢
          rwa [hw] at h3
        exact developed_wash_iff.mp hd
      · intro h2
        have hd : Developed S (wash S c₁) s := by
          have h3 : Developed S (wash S c₂) s :=
            developed_wash_iff.mpr h2
          rw [developed_iff] at h3 ⊢
          rwa [← hw] at h3
        exact developed_wash_iff.mp hd
    refine ⟨hiff, fun h1 => ?_⟩
    rw [← wash_developed h1, hw, wash_developed (hiff.mp h1)]
  · intro h
    funext s
    obtain ⟨hiff, heq⟩ := h s
    by_cases h1 : Developed S c₁ s
    · rw [wash_developed h1, wash_developed (hiff.mp h1), heq h1]
    · have h2 : ¬ Developed S c₂ s := fun hd => h1 (hiff.mpr hd)
      rw [wash_sub h1, wash_sub h2]

/-- The fiber of wash is inhabited by distinct configurations: at
any seat with `2 ≤ ν`, the zero configuration and the seed
configuration with the chosen site at count `ν - 1` are distinct,
yet wash to the same configuration and have the same developed set.
All sub-threshold information is destroyed, exhibited. Proved in
general form for H-5 to instantiate at its derived seat. -/
theorem wash_fiber_pair (hν : 2 ≤ S.nu) (s : Fin n) :
    ∃ c₁ c₂ : Fin n → ℕ, c₁ ≠ c₂ ∧ wash S c₁ = wash S c₂ ∧
      developedSet S c₁ = developedSet S c₂ := by
  have hnb : ∀ t, ¬ Developed S (seedBelow S s) t := by
    intro t
    by_cases ht : t = s
    · subst ht
      exact not_developed_seedBelow
    · intro hd
      rw [developed_iff, seedBelow_other ht] at hd
      have hpos := S.nu_pos
      omega
  have hwash : wash S seedZero = wash S (seedBelow S s) := by
    funext t
    rw [wash_sub not_developed_seedZero, wash_sub (hnb t)]
  refine ⟨seedZero, seedBelow S s, ?_, hwash, ?_⟩
  · intro h
    have hcon := congrFun h s
    simp only [seedZero] at hcon
    rw [seedBelow_self] at hcon
    omega
  · calc developedSet S seedZero
        = developedSet S (wash S seedZero) := developedSet_wash.symm
      _ = developedSet S (wash S (seedBelow S s)) := by rw [hwash]
      _ = developedSet S (seedBelow S s) := developedSet_wash

end ThetLogos.SilverHalideDevelopmentPin
