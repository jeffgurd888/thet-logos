/-
# SpinHalfThermalStringPin — the spin-1/2 thermal string brick (NO FLAVOR)

**Scope: ~/workspace/goals/thet-logos-continued-development-and-release/
hidden_files/spin-half-thermal-string-scope-2026-12-25.md (the
spin-1/2 thermal string scope, fired by Zero 2026-12-25 21:28 EST;
chairs ruled by Zero 2026-12-25 21:39 EST, all as recommended).
NO CLAIM. Dial-ineligible.**

WORKING LABEL: the module name `SpinHalfThermalStringPin` is a
working label only — final naming is Zero's hand, per the string
pins' standing fence (scope desk decision D-3).

CHAIRS AS RULED (Zero, 2026-12-25 21:39 EST):
- SP-C1 branch (a): a STANDALONE finite mode seat in the string
  line. The sectors and the state are this brick's own, attached
  to no existing string object (the scope's GAP-2: no string
  object in the tree carries a mode spectrum); any weld to B0,
  the derived boundary string, or a wound state is a later join,
  unbuilt and unclaimed.
- SP-C2 branch (a): the mode variable is an INTEGER in a finite
  symmetric window, sectors as parity classes — the only form in
  which the fingerprint is statable (`ZMod` cannot carry parity;
  real frequencies would fire K-SPIN-CONTINUUM).
- SP-C3 branch (a): the minimal GIBBS LAYER is in — sector
  partition sums, the window decomposition (§4), and the
  ground-state contrast (§5) — in `ModularVariance.gibbsProb` /
  `FiniteEntropy` idiom, following `StringWindingPin`'s sector
  grammar (cited as precedent, not imported as content).
- SP-C4 branch (a): the name "spin-1/2" is carried openly, with
  the fence of the next paragraph printed on the module's face.

WHAT "SPIN-1/2" MEANS AT THIS SEAT (the §0 fence, printed as
SP-C4 requires): "spin-1/2" enters this brick in exactly one
lawful sense — **the fermionic boundary condition**: the
antiperiodic sector of §1, the finite checkable fingerprint by
which spin-1/2 content announces itself at finite temperature.
Nothing here defines or proves anything about spin as a rotation
quantum number, a spinor representation, or a Dirac operator on
the string. Origin T5 (Zero's seeing-flow question, 2026-12-25
21:25 EST: "spin 1/2 thermal strings?"); the question's tier does
not rise because a brick is built under it.

NOT TORSION: this brick is spin CONTENT — a fermionic sector
carried by a thermal string state — not a torsion of anything.
It does NOT discharge, price, or seat the wound-string scope's
deferred chair W-C1 (spin torsion); W-C1 stands deferred exactly
as that scope left it. Any text presenting this brick as seating
spin torsion fires K-SPIN-TORSION.

NOT FLAVOR (Zero, 2026-12-25 21:27 EST: "no flavor"): the
fermionic sector is ONE sector. No generation index, no family
of sectors, no mixing map, no second copy with different data.
The state (§2) is shaped so a flavor index is not merely absent
but inexpressible without changing the definition. The scope's
§4 verdict — the flavour-mixing brick is NOT NEEDED, Zero's
conditional does not trigger — stands, and building toward it
unasked fires K-SPIN-FLAVOR.

THE BRICK: at finite temperature (Euclidean time a circle), a
bosonic mode returns to itself around the circle — its allowed
frequencies, in units of π/β, are the EVEN integers, and zero is
among them at every window: the bosonic sector always carries
its zero mode (`zero_mem_bosonicModes`). A fermionic mode
returns to MINUS itself — its allowed frequencies are the ODD
integers, and odd integers never include zero: **the fermionic
sector has no zero mode, at any window, unconditionally**
(`zero_not_mem_fermionicModes`, the brick's heart — its proof is
one line deep because antiperiodicity excludes zero
arithmetically, before any energy or β is mentioned). Around
that root: the fermionic sector arrives only when the window
reaches the first odd mode (`fermionicModes_nonempty_iff`); the
sector counts are the parity-split forms of §3; and in Gibbs
form (§5) the bosonic sector is floored at energy 0, attained at
the zero mode, whose Gibbs weight dominates the sector at every
β ≥ 0 — while every fermionic mode carries energy ≥ 1, so the
fermionic sector is BORN GAPPED: its partition sum at β ≥ 0 is
at most `card · e^{−β}` (`sectorPartSum_fermionic_le`).

THE COUNT CORRECTION, CARRIED ON THE FACE: the scope's §3(d),
as printed, states `card (fermionicModes N) = 2N` and
`card (bosonicModes N) = 2N + 1`. Those closed forms are FALSE
at the scope's own definitions and exhibits — at `N = 1` the
bosonic sector is `{0}` (card 1, not 3) and the fermionic sector
is `{-1, 1}` (card 2); at `N = 2` the fermionic sector still has
card 2, not 4. The brick does NOT state the printed forms. What
is true, and proved in §3 (`card_modes`), is the parity-split
form: the counts always sum to `2N + 1` and differ by exactly
one — at even `N` the bosonic sector leads `N + 1` to `N` (the
zero mode's side), at odd `N` the fermionic sector leads
`N + 1` to `N`, because the window's two edge modes `±N` share
the parity of `N` and enter the window together. The scope's
qualitative sentence — the sectors differ by exactly one —
survives; its closed forms do not, and the correction is
recorded here rather than smoothed over.

FIDELITY FENCES / PRE-NAMED KILLS (scope §7):
- K-SPIN-FLAVOR: fires if any flavor structure enters through
  any door — a generation index, a family of fermionic sectors,
  a mixing map, a second copy with its own data, or "for later
  use" generality. The state's shape (§2) is the compiled form
  of Zero's "no flavor" ruling; this kill is its watch.
- K-SPIN-ZEROMODE: fires if any definition or statement gives
  the fermionic sector a zero mode. The statement is FALSE —
  antiperiodicity excludes zero arithmetically — so a build that
  needs it has misdefined the sector, and the brick dies rather
  than the arithmetic bending. `zero_not_mem_fermionicModes`
  (§1) is the standing tripwire.
- K-SPIN-COSTUME: fires if existing material is relabelled as
  this brick's spin — the Fock/CAR seats (`OneModeFermion`,
  `FermionicFock`, `SMFermions`, `BosonicFock`) are audited and
  NOT imported (scope D-1: operator seats, wrong referent), and
  §1's parity classes are never presented as a physical
  spectrum.
- K-SPIN-TORSION: fires if any text claims this brick
  discharges, prices, or seats W-C1. It does not (above).
- K-SPIN-CONTINUUM: fires if the mode variable becomes real,
  the window a continuum circle, or any statement reaches for
  Hagedorn behaviour, asymptotic density of states, GSO
  projection, or a continuum spectrum. The brick is finite
  ℤ-window bookkeeping.
- K-SPIN-SUSY: fires if the two sectors' coexistence is
  presented as supersymmetry — a pairing map, a cancellation, a
  "superpartner." None is defined; the record's two fields are
  bookkeeping.
- K-TST-STRING (standing, armed since 2026-11-28): NOT
  discharged by this brick — a mode seat is not the string
  object, and no text here suggests otherwise. K-STRING-KNOT /
  K-STRING-PHYS / K-TST-MATTER armed, inherited, untouched: a
  fermionic sector is not matter, and this brick states no
  spin-statistics theorem (it DEFINES the sectors by their
  boundary conditions; it does not derive a boundary condition
  from a spin — that direction is physics, not finite
  bookkeeping).

β is never manufactured: as everywhere in the landscape,
`gibbsProb` takes β as an input; the brick chooses none, fits
none, derives none. The fingerprint theorems of §1 and §3 do
not mention β at all — the asymmetry is BELOW temperature, in
the mode bookkeeping temperature reads.

STATUS: built at lane grade 2026-12-25; integration queues
LAST in the standing order (Step 1 Tetsite integration →
wound string → readout → sandbox → this brick), one tree, one
integration at a time, at a parent integration on Zero's word.
Nothing here is committed, counted, or claimed beyond this
file.
-/

import Mathlib.Tactic
import ThetLogos.ModularVariance
import ThetLogos.FiniteEntropy

namespace ThetLogos.SpinHalfThermalStringPin

/-! ## §1 — the mode seat: window, sectors, the fingerprint -/

/-- **The mode window**: the finite symmetric window of integer
modes `W N = [−N, N] ∩ ℤ` (SP-C2(a)). Integers, not reals, not a
circle type: parity is the brick's content, and parity lives on
ℤ. -/
def modeWindow (N : ℕ) : Finset ℤ :=
  Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- Membership in the window is the two bounds. -/
theorem mem_modeWindow {N : ℕ} {m : ℤ} :
    m ∈ modeWindow N ↔ -(N : ℤ) ≤ m ∧ m ≤ (N : ℤ) :=
  Finset.mem_Icc

/-- **The bosonic (periodic) sector**: the even modes of the
window — the waves that return to themselves around the
thermal circle, frequencies `2k` in the brick's units
(π/β). -/
def bosonicModes (N : ℕ) : Finset ℤ :=
  (modeWindow N).filter (fun m => Even m)

/-- **The fermionic (antiperiodic) sector**: the odd modes of
the window — the waves that return to minus themselves,
frequencies `2k + 1`. This sector, and nothing else in the
brick, is what "spin-1/2" names at this seat (SP-C4 fence,
header). -/
def fermionicModes (N : ℕ) : Finset ℤ :=
  (modeWindow N).filter (fun m => Odd m)

/-- Membership in the bosonic sector: in the window, and even. -/
theorem mem_bosonicModes {N : ℕ} {m : ℤ} :
    m ∈ bosonicModes N ↔ m ∈ modeWindow N ∧ Even m :=
  Finset.mem_filter

/-- Membership in the fermionic sector: in the window, and odd. -/
theorem mem_fermionicModes {N : ℕ} {m : ℤ} :
    m ∈ fermionicModes N ↔ m ∈ modeWindow N ∧ Odd m :=
  Finset.mem_filter

/-- The zero mode is in the window at every cutoff. -/
theorem zero_mem_modeWindow (N : ℕ) : (0 : ℤ) ∈ modeWindow N := by
  rw [mem_modeWindow]
  exact ⟨neg_nonpos.mpr (Int.natCast_nonneg N), Int.natCast_nonneg N⟩

/-- **The fingerprint — bosonic side**: `0 ∈ bosonicModes N`
for every `N`. The periodic sector always carries its zero
mode — at every window, including the degenerate `N = 0`
window, where the zero mode is the only bosonic mode. The
existence is not deep; it is *unconditional*, and the proof
stays that size on purpose. -/
theorem zero_mem_bosonicModes (N : ℕ) : (0 : ℤ) ∈ bosonicModes N :=
  mem_bosonicModes.mpr ⟨zero_mem_modeWindow N, ⟨0, by norm_num⟩⟩

/-- **THE FINGERPRINT — fermionic side (the brick's heart, and
the K-SPIN-ZEROMODE tripwire)**: `0 ∉ fermionicModes N` for
every `N`. Membership would require `Odd 0`, which is false:
antiperiodicity excludes the zero mode *arithmetically*,
before any dynamics, any energy, any β is mentioned. If a
future edit makes this theorem fail, the sector has been
misdefined and the brick retires. -/
theorem zero_not_mem_fermionicModes (N : ℕ) :
    (0 : ℤ) ∉ fermionicModes N := by
  intro h
  obtain ⟨k, hk⟩ := (mem_fermionicModes.mp h).2
  omega

/-- The bosonic sector is inhabited at every window (by the
zero mode). -/
theorem bosonicModes_nonempty (N : ℕ) : (bosonicModes N).Nonempty :=
  ⟨0, zero_mem_bosonicModes N⟩

/-- The first odd mode is in the fermionic sector as soon as
the window reaches it. -/
theorem one_mem_fermionicModes {N : ℕ} (hN : 1 ≤ N) :
    (1 : ℤ) ∈ fermionicModes N := by
  refine mem_fermionicModes.mpr ⟨?_, odd_one⟩
  rw [mem_modeWindow]
  have hN' : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  constructor <;> omega

/-- **Inhabitation contrast**: the fermionic sector is
nonempty ↔ the window reaches the first odd mode (`1 ≤ N`).
The bosonic sector exists at the smallest window (the theorem
above); the fermionic sector *arrives* only when the window
does. A second, independent form of the same asymmetry. -/
theorem fermionicModes_nonempty_iff (N : ℕ) :
    (fermionicModes N).Nonempty ↔ 1 ≤ N := by
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨hmem, ⟨k, hk⟩⟩ := mem_fermionicModes.mp hm
    rw [mem_modeWindow] at hmem
    have hm0 : m ≠ 0 := by omega
    have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
    have h2 : |m| ≤ (N : ℤ) := abs_le.mpr hmem
    have h3 : (1 : ℤ) ≤ (N : ℤ) := le_trans h1 h2
    exact_mod_cast h3
  · intro hN
    exact ⟨1, one_mem_fermionicModes hN⟩

/-- **Exhibit, `N = 1`, bosonic side**: the bosonic sector of
the smallest real window is exactly the zero mode. -/
theorem bosonicModes_one : bosonicModes 1 = {0} := by
  ext m
  simp only [mem_bosonicModes, mem_modeWindow, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨k, hk⟩⟩
    norm_num at h1 h2
    omega
  · intro h
    rw [h]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨0, by norm_num⟩⟩

/-- **Exhibit, `N = 1`, fermionic side**: the fermionic sector
of the smallest real window is exactly the two first odd
modes, `{-1, 1}` — the sector arrives already gapped, its
lowest modes one full step above the bosonic floor. -/
theorem fermionicModes_one : fermionicModes 1 = {-1, 1} := by
  ext m
  simp only [mem_fermionicModes, mem_modeWindow, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨k, hk⟩⟩
    norm_num at h1 h2
    omega
  · rintro (rfl | rfl)
    · exact ⟨⟨by norm_num, by norm_num⟩, ⟨-1, by norm_num⟩⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, odd_one⟩

/-! ## §2 — the state: two sectors, no other index -/

/-- **A thermal string state carrying spin-1/2 content**: a
record with exactly two sector fields — bosonic sector data
and fermionic sector data, each a real-valued function on its
sector — and **no other index**. The fermionic field is a
single sector, not a family over an index type: there is no
slot in this definition where a flavor, a generation, or a
second copy could be written without changing the definition
itself. That is Zero's "no flavor" ruling (2026-12-25 21:27
EST) enforced by shape, not by comment (K-SPIN-FLAVOR). The
two fields' coexistence asserts no map between the sectors,
no pairing, no cancellation — bookkeeping, not supersymmetry
(K-SPIN-SUSY). -/
structure ThermalSpinState (N : ℕ) where
  /-- Data on the bosonic (periodic) sector. -/
  bosonicData : (bosonicModes N) → ℝ
  /-- Data on the fermionic (antiperiodic) sector — ONE
  sector, never a family. -/
  fermionicData : (fermionicModes N) → ℝ

/-- **The mode energy**: `|m|`, cast to ℝ (scope desk decision
D-2, fixed and stated). The simplest symmetric energy that is
parity-blind: the energy does not know the sector; the *sector*
is the boundary condition. -/
def modeEnergy (m : ℤ) : ℝ :=
  ((|m| : ℤ) : ℝ)

/-- **The energy exhibit**: the thermal spin state whose sector
data is the mode energy itself — the state at every window,
exhibited, carrying the two sectors and nothing else. -/
def energySpinState (N : ℕ) : ThermalSpinState N :=
  ⟨fun m => modeEnergy (m : ℤ), fun m => modeEnergy (m : ℤ)⟩

/-- The zero mode's energy is `0` — the bosonic floor. -/
theorem modeEnergy_zero : modeEnergy 0 = 0 := by
  simp [modeEnergy]

/-- Every mode energy is nonnegative. -/
theorem modeEnergy_nonneg (m : ℤ) : 0 ≤ modeEnergy m := by
  rw [modeEnergy]
  exact_mod_cast abs_nonneg m

/-- The first odd mode's energy is `1` — the fermionic floor. -/
theorem modeEnergy_one : modeEnergy 1 = 1 := by
  norm_num [modeEnergy]

/-! ## §3 — the count contrast (the corrected §3(d) of the scope) -/

/-- The window grows by its two edge modes: `W (N+1)` is
`W N` with `±(N+1)` inserted. The two new modes share the
parity of `N + 1` — this is the whole mechanism behind the
alternating count contrast. -/
theorem modeWindow_succ (N : ℕ) :
    modeWindow (N + 1)
      = insert (-((N : ℤ) + 1)) (insert ((N : ℤ) + 1) (modeWindow N)) := by
  ext m
  simp only [modeWindow, Finset.mem_Icc, Finset.mem_insert, Nat.cast_add,
    Nat.cast_one]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hm : m = -((N : ℤ) + 1)
    · exact Or.inl hm
    · by_cases hm2 : m = (N : ℤ) + 1
      · exact Or.inr (Or.inl hm2)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · rintro (rfl | rfl | ⟨h1, h2⟩) <;> constructor <;> omega

/-- **Filter-pair counting**: adjoining two new elements of the
SAME parity (`p a ↔ p b`) to a finset raises the `p`-filtered
card by exactly `2` if the new elements satisfy `p`, and by `0`
otherwise. The counting engine of this section, stated once,
used for both sectors. -/
theorem card_filter_pair {s : Finset ℤ} {a b : ℤ} (p : ℤ → Prop)
    [DecidablePred p] (ha : a ∉ insert b s) (hb : b ∉ s)
    (hpar : p a ↔ p b) :
    ((insert a (insert b s)).filter p).card
      = (s.filter p).card + (if p b then 2 else 0) := by
  rw [Finset.filter_insert, Finset.filter_insert]
  by_cases hb' : p b
  · have ha' : p a := hpar.mpr hb'
    have h1 : b ∉ s.filter p := fun h => hb (Finset.mem_filter.mp h).1
    have h2 : a ∉ insert b (s.filter p) := by
      intro h
      rcases Finset.mem_insert.mp h with h1' | h1'
      · exact ha (by rw [h1']; exact Finset.mem_insert_self b s)
      · exact ha (Finset.mem_insert_of_mem (Finset.mem_filter.mp h1').1)
    rw [if_pos ha', if_pos hb', if_pos hb']
    have e1 := Finset.card_insert_of_notMem h2
    have e2 := Finset.card_insert_of_notMem h1
    omega
  · have ha' : ¬ p a := fun h => hb' (hpar.mp h)
    rw [if_neg ha', if_neg hb', if_neg hb']
    exact (Nat.add_zero _).symm

/-- The window's top edge mode is outside the window. -/
theorem top_not_mem_modeWindow (N : ℕ) :
    ((N : ℤ) + 1) ∉ modeWindow N := by
  rw [mem_modeWindow]
  rintro ⟨-, hle⟩
  omega

/-- The window's bottom edge mode is outside the enlarged
window. -/
theorem bot_not_mem_insert (N : ℕ) :
    (-((N : ℤ) + 1)) ∉ insert ((N : ℤ) + 1) (modeWindow N) := by
  rw [Finset.mem_insert, mem_modeWindow]
  rintro (h | ⟨h, -⟩) <;> omega

/-- **Bosonic count recurrence**: adjoining the edge modes
raises the bosonic count by `2` exactly when the new modes are
even. -/
theorem card_bosonicModes_succ (N : ℕ) :
    (bosonicModes (N + 1)).card
      = (bosonicModes N).card + (if Even ((N : ℤ) + 1) then 2 else 0) := by
  rw [bosonicModes, bosonicModes, modeWindow_succ]
  exact card_filter_pair (fun m => Even m) (bot_not_mem_insert N)
    (top_not_mem_modeWindow N) (by
      constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨-k, by omega⟩)

/-- **Fermionic count recurrence**: adjoining the edge modes
raises the fermionic count by `2` exactly when the new modes
are odd. -/
theorem card_fermionicModes_succ (N : ℕ) :
    (fermionicModes (N + 1)).card
      = (fermionicModes N).card + (if Odd ((N : ℤ) + 1) then 2 else 0) := by
  have hpar : Odd (-((N : ℤ) + 1)) ↔ Odd ((N : ℤ) + 1) := by
    constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨-k - 1, by omega⟩
  rw [fermionicModes, fermionicModes, modeWindow_succ]
  exact card_filter_pair (fun m => Odd m) (bot_not_mem_insert N)
    (top_not_mem_modeWindow N) hpar

/-- At window `0`: the bosonic sector is exactly the zero mode. -/
theorem bosonicModes_zero : bosonicModes 0 = {0} := by
  ext m
  simp only [mem_bosonicModes, mem_modeWindow, Finset.mem_singleton,
    Nat.cast_zero, neg_zero]
  constructor
  · rintro ⟨⟨h1, h2⟩, -⟩
    omega
  · intro h
    rw [h]
    exact ⟨⟨le_refl 0, le_refl 0⟩, ⟨0, by norm_num⟩⟩

/-- At window `0`: the fermionic sector is empty — the zero
mode is not odd, and nothing else is in the window. -/
theorem fermionicModes_zero : fermionicModes 0 = ∅ := by
  ext m
  simp only [mem_fermionicModes, mem_modeWindow, Finset.notMem_empty,
    Nat.cast_zero, neg_zero]
  refine iff_of_false ?_ not_false
  rintro ⟨⟨h1, h2⟩, ⟨k, hk⟩⟩
  omega

/-- **THE COUNT CONTRAST (corrected scope §3(d) — see the
header)**: at every window the two sector counts are the
parity-split forms. At even `N`: bosonic `N + 1`, fermionic
`N` — the bosonic sector leads by exactly the zero mode's
side. At odd `N`: bosonic `N`, fermionic `N + 1` — the
fermionic sector leads, because the window's edge modes `±N`
are odd and entered together. The scope's printed closed
forms (`2N + 1` / `2N`) are false at the scope's own exhibits
and are NOT stated here; this parity-split form is the
strongest true version, and it is what the brick proves. -/
theorem card_modes (N : ℕ) :
    (Even (N : ℤ) → (bosonicModes N).card = N + 1
      ∧ (fermionicModes N).card = N)
    ∧ (Odd (N : ℤ) → (bosonicModes N).card = N
      ∧ (fermionicModes N).card = N + 1) := by
  induction N with
  | zero =>
    rw [bosonicModes_zero, fermionicModes_zero, Finset.card_singleton,
      Finset.card_empty]
    constructor
    · intro _
      exact ⟨rfl, rfl⟩
    · intro h
      obtain ⟨k, hk⟩ := h
      omega
  | succ N ih =>
    obtain ⟨ihE, ihO⟩ := ih
    have hcast : (((N + 1 : ℕ)) : ℤ) = (N : ℤ) + 1 := by push_cast; ring
    have hEvenSucc : Even (((N + 1 : ℕ)) : ℤ) ↔ ¬ Even (N : ℤ) := by
      rw [hcast, Int.even_add_one]
    constructor
    · -- `N + 1` even, so `N` is odd: bosonic +0, fermionic +2.
      intro hE
      have hOdd : Odd (N : ℤ) :=
        (Int.even_or_odd (N : ℤ)).resolve_left (hEvenSucc.mp hE)
      obtain ⟨hb, hf⟩ := ihO hOdd
      have hE' : Even ((N : ℤ) + 1) := by rw [← hcast]; exact hE
      have hO' : ¬ Odd ((N : ℤ) + 1) := by
        rintro ⟨k, hk⟩
        obtain ⟨r, hr⟩ := hE'
        omega
      rw [card_bosonicModes_succ, card_fermionicModes_succ, if_pos hE',
        if_neg hO', hb, hf]
      exact ⟨rfl, rfl⟩
    · -- `N + 1` odd, so `N` is even: bosonic +2, fermionic +0.
      intro hO
      have hEven : Even (N : ℤ) := by
        by_contra hcon
        obtain ⟨r, hr⟩ := hEvenSucc.mpr hcon
        obtain ⟨k, hk⟩ := hO
        omega
      obtain ⟨hb, hf⟩ := ihE hEven
      have hE' : ¬ Even ((N : ℤ) + 1) :=
        fun he => Int.even_add_one.mp he hEven
      have hO' : Odd ((N : ℤ) + 1) := by
        rw [← hcast]
        exact hO
      rw [card_bosonicModes_succ, card_fermionicModes_succ, if_neg hE',
        if_pos hO', hb, hf]
      exact ⟨rfl, rfl⟩

/-- The two sector counts always sum to the window's size,
`2N + 1` — the true residue of the scope's printed forms. -/
theorem card_bosonic_add_card_fermionic (N : ℕ) :
    (bosonicModes N).card + (fermionicModes N).card = 2 * N + 1 := by
  rcases Int.even_or_odd (N : ℤ) with h | h
  · obtain ⟨hb, hf⟩ := (card_modes N).1 h
    omega
  · obtain ⟨hb, hf⟩ := (card_modes N).2 h
    omega

/-- **The difference is exactly one, signed by the window's
parity**: `(card bosonic : ℤ) − (card fermionic : ℤ)` is `+1`
at even `N` and `−1` at odd `N`. The sectors never tie and
never separate by more — the asymmetry is exactly one mode
wide at every window, which is the count form of the
fingerprint. -/
theorem card_diff (N : ℕ) :
    ((bosonicModes N).card : ℤ) - ((fermionicModes N).card : ℤ)
      = if Even (N : ℤ) then 1 else -1 := by
  by_cases h : Even (N : ℤ)
  · obtain ⟨hb, hf⟩ := (card_modes N).1 h
    rw [if_pos h, hb, hf]
    push_cast
    ring
  · have ho : Odd (N : ℤ) := (Int.even_or_odd (N : ℤ)).resolve_left h
    obtain ⟨hb, hf⟩ := (card_modes N).2 ho
    rw [if_neg h, hb, hf]
    push_cast
    ring

/-! ## §4 — the Gibbs layer: sector partition sums (SP-C3(a)) -/

/-- **A sector's partition sum**: the Boltzmann sum of
`modeEnergy` over a finite mode set `S`, in `StringWindingPin`'s
`sectorPartSum` grammar — the same construction, at this
seat's sectors. -/
noncomputable def sectorPartSum (S : Finset ℤ) (β : ℝ) : ℝ :=
  ∑ m ∈ S, Real.exp (-(β * modeEnergy m))

/-- The two sectors are disjoint: no integer is both even and
odd. -/
theorem disjoint_bosonic_fermionic (N : ℕ) :
    Disjoint (bosonicModes N) (fermionicModes N) := by
  rw [Finset.disjoint_left]
  intro m hm1 hm2
  rw [mem_bosonicModes] at hm1
  rw [mem_fermionicModes] at hm2
  obtain ⟨k, hk⟩ := hm2.2
  obtain ⟨r, hr⟩ := hm1.2
  omega

/-- The window IS the two sectors: every integer is even or
odd, never both, so the window is the disjoint union of its
sectors. -/
theorem bosonic_union_fermionic (N : ℕ) :
    bosonicModes N ∪ fermionicModes N = modeWindow N := by
  ext m
  simp only [Finset.mem_union, mem_bosonicModes, mem_fermionicModes]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  · intro h
    rcases Int.even_or_odd m with he | ho
    · exact Or.inl ⟨h, he⟩
    · exact Or.inr ⟨h, ho⟩

/-- **Sector decomposition of the window's partition sum**
(the W-5 shape at this seat, proved here, not cited): the
window's total Boltzmann sum at `modeEnergy` splits as the
bosonic sector's sum plus the fermionic sector's sum. -/
theorem sectorPartSum_window (N : ℕ) (β : ℝ) :
    sectorPartSum (modeWindow N) β
      = sectorPartSum (bosonicModes N) β
        + sectorPartSum (fermionicModes N) β := by
  have h := Finset.sum_union (s₁ := bosonicModes N)
    (s₂ := fermionicModes N)
    (f := fun m => Real.exp (-(β * modeEnergy m)))
    (disjoint_bosonic_fermionic N)
  rw [bosonic_union_fermionic] at h
  exact h

/-- **The sector Gibbs distribution**: `ModularVariance`'s
`gibbsProb` on the sector's subtype, at the sector's own mode
energies — the tree's canonical Gibbs construction, restricted
to a sector. (The sector must be inhabited: `gibbsProb`'s seat
asks a `Nonempty` index, which the bosonic sector always is
and the fermionic sector is exactly when `1 ≤ N`.) -/
noncomputable def sectorGibbsProb (S : Finset ℤ) [Nonempty S]
    (β : ℝ) (m : S) : ℝ :=
  ModularVariance.gibbsProb (fun m : S => modeEnergy (m : ℤ)) β m

/-- The sector Gibbs distribution is the sector's Boltzmann
weight over its own partition sum — `ModularVariance.partSum`
on the subtype IS `sectorPartSum`, by `Finset.sum_coe_sort`. -/
theorem sectorGibbsProb_eq (S : Finset ℤ) [Nonempty S] (β : ℝ)
    (m : S) :
    sectorGibbsProb S β m
      = Real.exp (-(β * modeEnergy (m : ℤ))) / sectorPartSum S β := by
  show (Real.exp (-(β * modeEnergy (m : ℤ)))
      / ModularVariance.partSum (fun m : S => modeEnergy (m : ℤ)) β)
    = Real.exp (-(β * modeEnergy (m : ℤ))) / sectorPartSum S β
  congr 1
  show (∑ i : S, Real.exp (-(β * modeEnergy (i : ℤ))))
    = ∑ x ∈ S, Real.exp (-(β * modeEnergy x))
  exact Finset.sum_coe_sort (s := S)
    (f := fun z : ℤ => Real.exp (-(β * modeEnergy z)))

/-- The sector Gibbs weights are strictly positive at every
β (inherited from `ModularVariance.gibbsProb_pos`). -/
theorem sectorGibbsProb_pos (S : Finset ℤ) [Nonempty S] (β : ℝ)
    (m : S) :
    0 < sectorGibbsProb S β m :=
  ModularVariance.gibbsProb_pos _ β m

/-- The sector Gibbs distribution is a probability weight in
`FiniteEntropy`'s sense: nonnegative weights summing to one
(inherited from `ModularVariance`). -/
theorem sectorGibbsProb_isProbWeight (S : Finset ℤ) [Nonempty S]
    (β : ℝ) :
    ThetLogos.IsProbWeight (sectorGibbsProb S β) :=
  ⟨fun m => (ModularVariance.gibbsProb_pos _ β m).le,
    ModularVariance.sum_gibbsProb _ β⟩

/-! ## §5 — the ground-state contrast: the fermionic sector is born gapped -/

/-- **Bosonic ground state**: the bosonic sector's minimum
energy is `0`, attained — at the zero mode, which is in the
sector at every window (§1). -/
theorem bosonic_minEnergy (N : ℕ) :
    (0 : ℤ) ∈ bosonicModes N ∧ modeEnergy 0 = 0
      ∧ ∀ m ∈ bosonicModes N, 0 ≤ modeEnergy m :=
  ⟨zero_mem_bosonicModes N, modeEnergy_zero,
    fun m _ => modeEnergy_nonneg m⟩

/-- **Every fermionic mode has energy ≥ 1**: an odd integer is
nonzero, and a nonzero integer has absolute value ≥ 1. The
fermionic sector's floor is one full step above the bosonic
floor — not as a correction, from the ground up. -/
theorem fermionic_modeEnergy_ge_one {N : ℕ} {m : ℤ}
    (hm : m ∈ fermionicModes N) :
    1 ≤ modeEnergy m := by
  obtain ⟨k, hk⟩ := (mem_fermionicModes.mp hm).2
  have hm0 : m ≠ 0 := by omega
  have h := Int.one_le_abs hm0
  rw [modeEnergy]
  exact_mod_cast h

/-- **Fermionic ground state**: for `1 ≤ N`, the fermionic
sector's minimum energy is `1`, attained — at `m = 1` (and
equally at `m = -1`), which is in the sector. Together with
`bosonic_minEnergy`: one sector floored at zero, the other
gapped by one unit. That asymmetry is the brick. -/
theorem fermionic_minEnergy {N : ℕ} (hN : 1 ≤ N) :
    (1 : ℤ) ∈ fermionicModes N ∧ modeEnergy 1 = 1
      ∧ ∀ m ∈ fermionicModes N, 1 ≤ modeEnergy m :=
  ⟨one_mem_fermionicModes hN, modeEnergy_one,
    fun m hm => fermionic_modeEnergy_ge_one hm⟩

/-- **The zero mode dominates its sector's Gibbs weights**:
at every `β ≥ 0`, the bosonic zero mode's sector Gibbs weight
is at least the weight of every other bosonic mode — its
Boltzmann factor is `e^0 = 1`, every other mode's is
`e^{−β·E} ≤ 1`, over one shared positive normalizer. The
ground-state contrast in Gibbs form, bosonic side. -/
theorem bosonic_zeroMode_gibbs_max (N : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (m : (bosonicModes N)) :
    @sectorGibbsProb (bosonicModes N) ⟨⟨0, zero_mem_bosonicModes N⟩⟩ β m
      ≤ @sectorGibbsProb (bosonicModes N) ⟨⟨0, zero_mem_bosonicModes N⟩⟩ β
        ⟨0, zero_mem_bosonicModes N⟩ := by
  rw [sectorGibbsProb_eq, sectorGibbsProb_eq]
  have hZ : 0 < sectorPartSum (bosonicModes N) β := by
    show 0 < ∑ m ∈ bosonicModes N, Real.exp (-(β * modeEnergy m))
    exact Finset.sum_pos (fun i _ => Real.exp_pos _) (bosonicModes_nonempty N)
  have hnum : Real.exp (-(β * modeEnergy (m : ℤ)))
      ≤ Real.exp (-(β * modeEnergy 0)) := by
    apply Real.exp_le_exp.mpr
    rw [modeEnergy_zero, mul_zero, neg_zero]
    have hE : 0 ≤ β * modeEnergy (m : ℤ) :=
      mul_nonneg hβ (modeEnergy_nonneg _)
    linarith
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hZ.le)

/-- **Born gapped, in Gibbs form**: at every `β ≥ 0`, the
fermionic sector's total Boltzmann mass is at most
`card · e^{−β}` — every one of its modes pays at least the
full first step of energy, so the whole sector's partition
sum is exponentially suppressed relative to a sector with a
zero mode, whose sum is at least `1` (the zero mode's own
term). The fermionic sector carries no unsuppressed mass at
any temperature. -/
theorem sectorPartSum_fermionic_le (N : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    sectorPartSum (fermionicModes N) β
      ≤ (fermionicModes N).card * Real.exp (-β) := by
  show (∑ m ∈ fermionicModes N, Real.exp (-(β * modeEnergy m)))
    ≤ (fermionicModes N).card * Real.exp (-β)
  refine (Finset.sum_le_card_nsmul (fermionicModes N)
    (fun m => Real.exp (-(β * modeEnergy m))) (Real.exp (-β))
    (fun m hm => ?_)).trans_eq ?_
  · apply Real.exp_le_exp.mpr
    have hE := fermionic_modeEnergy_ge_one hm
    have hmul : β * 1 ≤ β * modeEnergy m :=
      mul_le_mul_of_nonneg_left hE hβ
    rw [mul_one] at hmul
    linarith
  · rw [nsmul_eq_mul]

end ThetLogos.SpinHalfThermalStringPin
