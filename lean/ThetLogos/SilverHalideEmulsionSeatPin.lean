import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Fin

/-!
# SilverHalideEmulsionSeatPin — H-1 of the silver halide emulsion line

Lane grade only — built in an isolated worktree, not integrated, not in
the census. NO CLAIM. Dials 1/4, moved 0.

H-1 of the silver halide emulsion line; governing scope:
`silver-halide-emulsion-scope-2026-12-23.md` §2 (the seat), §3 (H-1),
§5 (pre-registered kills), §6 chairs H-C1(a) and H-C8(a), §9 fences.

## The seat

Sites are `Fin n`. The threshold `ν` is carried as seat data, with the
standing hypothesis `1 ≤ ν` on the seat's face (chair H-C1(a): `ν` is
seat data, `1 ≤ ν`, and the theorems are general in `ν`). Counts are in
`ℕ`, uncapped (chair H-C8(a)). The latent configuration
`c : Fin n → ℕ` is data; the developed set is a derived readout of it,
never independent state.

## The ν-collision

This seat's `ν` — a developability threshold on a count — is a
different parameter in a different seat from B-20's `ν` — the variation
allowance of the copying operation. The seats are named wherever the
two could meet. No rope-life module is imported here, and no copying
object is used anywhere in this module.

## Kills at this brick

* K-HALIDE-THRESHOLD-TRIVIAL DOES NOT FIRE: `ν = 0` is excluded by the
  seat hypothesis `1 ≤ ν`, not by silence; the seed exhibits place
  sites at counts `0`, `ν - 1`, and `ν` — the threshold does visible
  work.
* K-HALIDE-COPY-SMUGGLE DOES NOT FIRE: no rope module is imported and
  no copying object (`Induction`, `CopyOf`, or any merged-locus
  object) is used anywhere in this module.
* K-HALIDE-VALUE DOES NOT FIRE: no value is assigned to `ν` anywhere;
  `ν` is data.
* K-HALIDE-EXAM-SWAP NOT APPLICABLE: there is no exam at this brick;
  the seed exhibits stated here are the exam's future derived data
  source.
* K-TST-STRING STAYS ARMED; K-TST-MATTER STAYS ARMED.

## Finite grade only

Counts and nothing else — no lattice, no electron, no chemistry is
data here. Nothing physical is claimed.
-/

namespace ThetLogos.SilverHalideEmulsionSeatPin

/-- The emulsion seat: a threshold `ν` carried as data, with the
standing hypothesis `1 ≤ ν` on the seat's face (chair H-C1(a)). -/
structure EmulsionSeat (n : ℕ) where
  /-- The developability threshold, carried as seat data. -/
  nu : ℕ
  /-- The threshold is at least `1`: the `ν = 0` regime is excluded by
  hypothesis, not by silence. -/
  nu_pos : 1 ≤ nu

/-- A site `s` is developed in configuration `c` when its count reaches
the seat's threshold `ν`. A derived readout, never independent state. -/
def Developed (S : EmulsionSeat n) (c : Fin n → ℕ) (s : Fin n) : Prop :=
  S.nu ≤ c s

/-- The developed set: the sites whose counts reach the threshold.
A derived readout of the latent configuration `c`. -/
def developedSet (S : EmulsionSeat n) (c : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun s => S.nu ≤ c s)

/-- The seed configuration with a single site `s` at count `ν - 1`
(just below threshold) and every other site at `0`. -/
def seedBelow (S : EmulsionSeat n) (s : Fin n) : Fin n → ℕ :=
  fun t => if t = s then S.nu - 1 else 0

/-- The seed configuration with a single site `s` at count `ν`
(exactly at threshold) and every other site at `0`. -/
def seedAt (S : EmulsionSeat n) (s : Fin n) : Fin n → ℕ :=
  fun t => if t = s then S.nu else 0

/-- The zero configuration: every site at count `0`. -/
def seedZero {n : ℕ} : Fin n → ℕ :=
  fun _ => 0

variable {n : ℕ} {S : EmulsionSeat n} {c c₁ c₂ : Fin n → ℕ} {s t : Fin n}

/-- Readout law: a site is developed iff its count is at least `ν`. -/
theorem developed_iff : Developed S c s ↔ S.nu ≤ c s :=
  Iff.rfl

/-- Membership in the developed set is the threshold condition. -/
theorem mem_developedSet : s ∈ developedSet S c ↔ S.nu ≤ c s := by
  simp [developedSet]

/-- The developed set is determined by the configuration: two
configurations with equal counts have equal developed sets. -/
theorem developedSet_congr :
    (∀ s, c₁ s = c₂ s) → developedSet S c₁ = developedSet S c₂ := by
  intro h
  ext x
  simp only [mem_developedSet, h x]

/-- The developed set is monotone in the configuration: raising counts
can only grow the developed set. -/
theorem developedSet_mono :
    (∀ s, c₁ s ≤ c₂ s) → developedSet S c₁ ⊆ developedSet S c₂ := by
  intro h x hx
  rw [mem_developedSet] at hx ⊢
  exact le_trans hx (h x)

/-- The `seedBelow` configuration has count `ν - 1` at its seed site. -/
theorem seedBelow_self : seedBelow S s s = S.nu - 1 := by
  simp [seedBelow]

/-- The `seedBelow` configuration is `0` away from its seed site. -/
theorem seedBelow_other (h : t ≠ s) : seedBelow S s t = 0 := by
  simp [seedBelow, h]

/-- The seed site of `seedBelow` is not developed: at count `ν - 1`
it sits strictly below the threshold, which is at least `1`. -/
theorem not_developed_seedBelow : ¬ Developed S (seedBelow S s) s := by
  intro h
  rw [developed_iff, seedBelow_self] at h
  have hpos := S.nu_pos
  omega

/-- The `seedAt` configuration has count `ν` at its seed site. -/
theorem seedAt_self : seedAt S s s = S.nu := by
  simp [seedAt]

/-- The `seedAt` configuration is `0` away from its seed site. -/
theorem seedAt_other (h : t ≠ s) : seedAt S s t = 0 := by
  simp [seedAt, h]

/-- The seed site of `seedAt` is developed: at count `ν` it meets the
threshold exactly. -/
theorem developed_seedAt : Developed S (seedAt S s) s := by
  rw [developed_iff, seedAt_self]

/-- No site of the zero configuration is developed: every count is `0`
and the threshold is at least `1`. -/
theorem not_developed_seedZero : ¬ Developed S seedZero s := by
  intro h
  rw [developed_iff] at h
  have hpos := S.nu_pos
  change S.nu ≤ 0 at h
  omega

/-- The developed set of the zero configuration is empty. -/
theorem developedSet_seedZero : developedSet S seedZero = ∅ := by
  ext x
  simp only [mem_developedSet, Finset.notMem_empty, iff_false]
  have hpos := S.nu_pos
  simp only [seedZero]
  omega

end ThetLogos.SilverHalideEmulsionSeatPin
