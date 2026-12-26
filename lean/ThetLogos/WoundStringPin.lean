/-
# WoundStringPin — the wound-string brick: the chain seat closed into a ring

**Scope: ~/workspace/goals/thet-logos-continued-development-and-release/
hidden_files/wound-string-scope-2026-12-25.md (the wound-string scope,
fired by Zero 2026-12-25 01:10 EST; chairs ruled by Zero 2026-12-25
01:28 EST, winding-only branch). NO CLAIM. Dial-ineligible (the string
line is dial-ineligible throughout).**

WORKING LABEL: the module name `WoundStringPin` is a
working label only — final naming is Zero's hand, per the
string pins' standing fence.

WHICH STRING THIS BRICK MEANS (Precision of Vocabulary —
K-WIND-RENAMING guards every unqualified use of "the
string"): this brick seats on the CHAIN SEAT — the finite
chain of `StringWindingPin` / `StringSeatPin` genre — closed
into a ring. It is the MT-TST-3 reopening in the form that
register itself names ("an ordered seat (the chain seat)").
It makes NO statement about the derived boundary string of
`TstChargeSeparatedStringPin` (that seat is an unordered
edge set; MT-TST-3: no concatenation, no winding, no modes
there), and NO statement about B0's stipulated signature
`ThermalStringB0.TSTString` (whose Σ carries no cyclic
structure). Chair W-C2, branch (a), as ruled.

THE BRICK: a chain pattern `s : Fin n → Fin 3` read on the
ring — the same step tuple, with the wrap bond closing it.
The winding is the RING QUOTIENT of `WindingRing`:
`ringWinding s M = (∑ i, stepValue (s i)) / M`, ticks per
turn `M` carried as data exactly as `WindingRing` carries
it, divisibility carried as hypothesis exactly as
`WindingRing` carries it. Chair W-C3, branch (a), as ruled:
the brick's winding is DEFINED as the ring quotient, and
its agreement with `StringWindingPin`'s open-path
displacement is PROVED, not asserted — on patterns whose
displacement is divisible by `M`, displacement is exactly
`M` times the ring winding (`ringWinding_eq_iff_of_dvd`);
at the seat's own turn `M = n` (one tick per link) the
maximal displacement is exactly one turn
(`ringWinding_eq_one_iff`, via W-1). A WOUND STATE is a
pattern together with its winding value carried as a proof
field (`WoundState`, the `PhaseWinding` discipline: the
number is determined by the data, never a free integer
stapled to a pattern). The artificial winding Zero asked
for is a construction: `w = +1` and `w = -1` states are
EXHIBITED at the seat (`woundState_one`,
`woundState_neg_one` — the constant up-ramp and down-ramp
read on the ring), and every sector at every tick count is
exhibited from W-3 (`exists_ringWinding`).

CHAIRS AS RULED (Zero, 2026-12-25 01:28 EST):
- W-C1 branch (b): WINDING ONLY. No torsion content of any
  kind is in this brick. Spin torsion stays at its Dirac
  seats; no involution or deformation is seated on the
  string here. K-WIND-JOIN armed: any text joining torsion
  to this seat without the W-C1 construction (a later,
  separately priced chair) is void.
- W-C2 branch (a): the chain seat closed into a ring
  (above).
- W-C3 branch (a): the ring quotient, with the closure
  agreement proved (above).
- W-C4: STANDALONE on the older string pins. No `Tetsite`
  dependency, no weld to the digital-physics build; the
  bridge, if wanted, is a later weld.

FIDELITY FENCES / PRE-NAMED KILLS:
- K-WIND-GEOMETRY: the winding here is finite integer
  bookkeeping — a quotient of a sum of integers. No
  coordinates, no background metric, no continuum circle,
  no real angles, no embedding anywhere in this file.
- K-WIND-TRIVIAL: the standing tripwire is
  `upPattern_not_equiv_flat` — the exhibited `w = 1` state
  is NOT carried to the `w = 0` (flat) state by any
  reindexing of the ring, nor by the linkwise flip after
  any reindexing: `ringWinding` is invariant under
  reindexing (`ringWinding_comp_equiv`, rotation of the
  ring included as the special case) and negated under
  the flip (`ringWinding_flip`), and `1 ≠ 0`. If a future
  edit weakens that theorem, the effect is empty and the
  brick retires.
- K-WIND-RENAMING: `ringWinding` is a new name for a new
  seat (the closed ring), and the agreement with the
  open-path displacement is proved in this file, not
  borrowed from `StringWindingPin`'s name. The displacement
  is never presented as the wound effect.
- K-WIND-COOL: this brick seats a wound STATE. It contains
  no process, no dynamics, no cooling, no fold event, and
  no ordering claim, in any statement or comment. A state
  is not a process.
- K-TST-STRING (standing, armed since 2026-11-28): this
  brick does NOT discharge it. The brick is at most a
  theorem-bearing step toward the discharge territory
  (development-order items 4–6); whether it counts toward
  discharge is a grading judgment for a parent integration,
  and no text here claims it.
- K-STRING-KNOT / K-STRING-PHYS armed, inherited from the
  chain seats: the ring winding here is one integer, not a
  knot invariant (a ring has no crossings); the seat is a
  finite configuration model, not a physical or continuum
  string. K-TST-MATTER armed, untouched: a wound state is
  not matter, and no text may call it so.

THE COOLING TENSION, CARRIED ON THE FACE (scope §8.2,
stated before the build): at the one seat where winding
meets Gibbs weights today — `StringWindingPin` W-8, "cold
unwinds" — cooling SUPPRESSES winding at equilibrium:
every nonzero-winding configuration pays energy ≥ 1, so
its Gibbs weight is at most `(card(all) − 1) · e^{−β}`.
This brick states NO Gibbs clause at the ring seat and no
equilibrium claim of any kind. Zero's fold-then-cool
ordering, if it survives, survives as a PROCESS statement
for a future dynamics brick (Step 2 / MT-TST-4 territory),
not as an equilibrium one; this brick neither proves it,
assumes it, nor builds a hook that presupposes it. What
this brick owes that future brick is exactly a wound state
genuine enough — invariant, non-trivial, exhibited — for
an ordering to be stated over. That debt is what the
theorems below pay.

STATUS: built at lane grade 2026-12-25; integration queues
behind the Step 1 build (one tree, one integration at a
time) by Zero's sequencing ruling 2026-12-25 01:28 EST.
-/

import Mathlib.Tactic
import ThetLogos.StringWindingPin
import ThetLogos.WindingRing

namespace ThetLogos.WoundStringPin

variable {n : ℕ}

/-! ## §1 — the seat: the chain read on the ring -/

/-- **The closed pattern's integer step pattern**: the chain
seat's step tuple read as integer steps on the ring — link
`i` contributes `stepValue (s i) ∈ {-1, 0, 1}`. This is the
pattern `WindingRing`'s quotient is taken of. -/
def ringStep (s : Fin n → Fin 3) : Fin n → ℤ :=
  fun i => ThetLogos.StringWindingPin.stepValue (s i)

/-- **Ring winding of a closed pattern**: the `WindingRing`
quotient of the closed pattern's total step sum over the
ticks per turn `M` — `(∑ i, stepValue (s i)) / M` in `ℤ`,
with the divisibility that makes the quotient exact carried
as hypothesis in the theorems, exactly as `WindingRing`
carries it. A NEW name for the closed seat's number
(K-WIND-RENAMING): it is not `StringWindingPin.winding`,
and the agreement between the two is proved in §3. -/
def ringWinding (s : Fin n → Fin 3) (M : ℕ) : ℤ :=
  ThetLogos.winding (ringStep s) M

/-- The closed pattern's total step sum IS the open chain's
displacement — the same sum, read two ways. This identity is
the hinge of the closure agreement (§3). -/
theorem sum_ringStep (s : Fin n → Fin 3) :
    ∑ i, ringStep s i = ThetLogos.StringWindingPin.winding s :=
  rfl

/-- **The closure agreement, definitional form**: the ring
winding is the open-path displacement read in turns —
displacement divided by ticks per turn. -/
theorem ringWinding_eq_div (s : Fin n → Fin 3) (M : ℕ) :
    ringWinding s M
      = ThetLogos.StringWindingPin.winding s / ((M : ℕ) : ℤ) :=
  rfl

/-- **A wound state**: a closed pattern together with its
winding value, the value carried as a PROOF FIELD
(`ringWinding pattern M = w`) — the `PhaseWinding`
discipline (desk decision W-D2): the number is determined
by the pattern, never a free integer stapled to it. The
brick seats states only (K-WIND-COOL): no process, no
dynamics, no cooling is stated anywhere in this file. -/
structure WoundState (M : ℕ) (w : ℤ) where
  /-- The closed pattern. -/
  pattern : Fin n → Fin 3
  /-- The pattern's ring winding is the state's winding. -/
  winding_eq : ringWinding pattern M = w

/-- **The constant up-ramp read on the ring**: every link
up. Its displacement is `+n` — exactly one full turn at the
seat's own tick count `M = n`. -/
def upPattern : Fin n → Fin 3 :=
  fun _ => 2

/-- **The constant down-ramp read on the ring**: every link
down. Its displacement is `-n` — exactly one full turn the
other way at `M = n`. -/
def downPattern : Fin n → Fin 3 :=
  fun _ => 0

/-- **The flat pattern read on the ring**: every link flat.
The unwound exhibit — displacement `0`, winding `0` at
every tick count. -/
def flatPattern : Fin n → Fin 3 :=
  fun _ => 1

/-! ## §2 — exhibitions: the artificial winding, constructed -/

/-- **Exhibition, `w = +1` at the seat's own turn**: the
constant up-ramp winds exactly once around the ring of
`n` links (`M = n`: one tick per link makes a turn). -/
theorem ringWinding_up (hn : 0 < n) :
    ringWinding (upPattern (n := n)) n = 1 := by
  show ThetLogos.winding (ringStep (upPattern (n := n))) n = 1
  exact ThetLogos.winding_eq_of_sum_eq_mul (q := 1)
    (show ((n : ℤ)) ≠ 0 by exact_mod_cast hn.ne')
    (show ∑ i, ringStep (upPattern (n := n)) i = ((n : ℕ) : ℤ) * 1 from
      calc ∑ i, ringStep (upPattern (n := n)) i
          = ∑ _i : Fin n, (1 : ℤ) :=
            Finset.sum_congr rfl (fun i _ => rfl)
        _ = (n : ℤ) := by simp
        _ = ((n : ℕ) : ℤ) * 1 := (mul_one _).symm)

/-- **Exhibition, `w = -1` at the seat's own turn**: the
constant down-ramp winds exactly once the other way. -/
theorem ringWinding_down (hn : 0 < n) :
    ringWinding (downPattern (n := n)) n = -1 := by
  show ThetLogos.winding (ringStep (downPattern (n := n))) n = -1
  exact ThetLogos.winding_eq_of_sum_eq_mul (q := -1)
    (show ((n : ℤ)) ≠ 0 by exact_mod_cast hn.ne')
    (show ∑ i, ringStep (downPattern (n := n)) i = ((n : ℕ) : ℤ) * -1 from
      calc ∑ i, ringStep (downPattern (n := n)) i
          = ∑ _i : Fin n, (-1 : ℤ) :=
            Finset.sum_congr rfl (fun i _ => rfl)
        _ = ((n : ℕ) : ℤ) * -1 := by simp)

/-- **The unwound exhibit**: the flat pattern has ring
winding `0` at every tick count. -/
theorem ringWinding_flat (M : ℕ) :
    ringWinding (flatPattern (n := n)) M = 0 := by
  rw [ringWinding_eq_div]
  have hflat : ThetLogos.StringWindingPin.winding (flatPattern (n := n))
      = 0 := by
    show (∑ i, ThetLogos.StringWindingPin.stepValue
      ((flatPattern (n := n)) i)) = 0
    exact Finset.sum_eq_zero (fun i _ => rfl)
  rw [hflat]
  simp

/-- **The exhibited `w = +1` wound state** at the seat's own
turn: the constant up-ramp, with its winding carried as the
proof field. The artificial winding, constructed — not a
process (K-WIND-COOL), a state. -/
def woundState_one (hn : 0 < n) : WoundState (n := n) n 1 :=
  ⟨upPattern (n := n), ringWinding_up hn⟩

/-- **The exhibited `w = -1` wound state** at the seat's own
turn: the constant down-ramp, with its winding carried as
the proof field. -/
def woundState_neg_one (hn : 0 < n) : WoundState (n := n) n (-1) :=
  ⟨downPattern (n := n), ringWinding_down hn⟩

/-- **General exhibition** (W-3 carried to the ring): at any
tick count `M ≠ 0`, every sector `q` whose full-turn
displacement `M * q` fits the chain (`|M * q| ≤ n`) is the
ring winding of some closed pattern — `StringWindingPin`'s
monotone ramp read on the ring. No sector in range is
empty. -/
theorem exists_ringWinding (M : ℕ) (q : ℤ)
    (hM : ((M : ℕ) : ℤ) ≠ 0) (hq : |((M : ℕ) : ℤ) * q| ≤ (n : ℤ)) :
    ∃ s : Fin n → Fin 3, ringWinding s M = q := by
  obtain ⟨s, hs, -⟩ :=
    ThetLogos.StringWindingPin.exists_winding (((M : ℕ) : ℤ) * q) hq
  refine ⟨s, ?_⟩
  rw [ringWinding_eq_div, hs]
  exact Int.mul_ediv_cancel_left q hM

/-! ## §3 — the closure agreement (W-C3(a): proved, not asserted) -/

/-- **Closure agreement**: on a pattern whose displacement
is divisible by the tick count, the ring winding and the
open-path displacement determine each other exactly —
`ringWinding s M = q ↔ displacement s = M * q`. The two
numbers are not the same notion (K-WIND-RENAMING): the
displacement counts ticks, the ring winding counts turns,
and on closing patterns they agree by this theorem. -/
theorem ringWinding_eq_iff_of_dvd (s : Fin n → Fin 3) (M : ℕ) (q : ℤ)
    (hM : ((M : ℕ) : ℤ) ≠ 0)
    (hdiv : ((M : ℕ) : ℤ) ∣ ThetLogos.StringWindingPin.winding s) :
    ringWinding s M = q
      ↔ ThetLogos.StringWindingPin.winding s = ((M : ℕ) : ℤ) * q := by
  constructor
  · intro h
    have h2 : ThetLogos.StringWindingPin.winding s
        = ((M : ℕ) : ℤ) * ringWinding s M := by
      rw [ringWinding_eq_div]
      calc ThetLogos.StringWindingPin.winding s
          = ThetLogos.StringWindingPin.winding s / ((M : ℕ) : ℤ)
              * ((M : ℕ) : ℤ) :=
            (Int.ediv_mul_cancel hdiv).symm
        _ = ((M : ℕ) : ℤ)
              * (ThetLogos.StringWindingPin.winding s
                  / ((M : ℕ) : ℤ)) := by ring
    rw [h] at h2
    exact h2
  · intro h
    rw [ringWinding_eq_div, h]
    exact Int.mul_ediv_cancel_left q hM

/-- **Sharp form at the seat's own turn**: the ring winding
at `M = n` is exactly `1` iff the open displacement is
exactly `n` — one full turn is the maximal displacement
(W-1: `|displacement| ≤ n`), with nothing left over. -/
theorem ringWinding_eq_one_iff (hn : 0 < n) (s : Fin n → Fin 3) :
    ringWinding s n = 1
      ↔ ThetLogos.StringWindingPin.winding s = (n : ℤ) := by
  constructor
  · intro h
    rw [ringWinding_eq_div] at h
    have hle := ThetLogos.StringWindingPin.winding_abs_le s
    have heq := Int.mul_ediv_add_emod (ThetLogos.StringWindingPin.winding s)
      ((n : ℕ) : ℤ)
    have hr0 : 0 ≤ ThetLogos.StringWindingPin.winding s % ((n : ℕ) : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast hn.ne')
    have hr1 : ThetLogos.StringWindingPin.winding s % ((n : ℕ) : ℤ)
        < ((n : ℕ) : ℤ) :=
      Int.emod_lt_of_pos _ (by exact_mod_cast hn)
    have hle2 : ThetLogos.StringWindingPin.winding s ≤ (n : ℤ) :=
      le_trans (le_abs_self _) hle
    rw [h] at heq
    omega
  · intro h
    rw [ringWinding_eq_div, h]
    exact Int.ediv_self (show ((n : ℤ)) ≠ 0 by exact_mod_cast hn.ne')

/-- **Sector bound at the seat's own turn**: the ring
winding at `M = n` lies in `{-1, 0, 1}` — sectors beyond
one turn either way are empty at this seat (W-1's shape
carried to the ring). -/
theorem abs_ringWinding_le_one (hn : 0 < n) (s : Fin n → Fin 3) :
    |ringWinding s n| ≤ 1 := by
  rw [ringWinding_eq_div]
  have hle := ThetLogos.StringWindingPin.winding_abs_le s
  have heq := Int.mul_ediv_add_emod (ThetLogos.StringWindingPin.winding s)
    ((n : ℕ) : ℤ)
  have hr0 : 0 ≤ ThetLogos.StringWindingPin.winding s % ((n : ℕ) : ℤ) :=
    Int.emod_nonneg _ (by exact_mod_cast hn.ne')
  have hr1 : ThetLogos.StringWindingPin.winding s % ((n : ℕ) : ℤ)
      < ((n : ℕ) : ℤ) :=
    Int.emod_lt_of_pos _ (by exact_mod_cast hn)
  have hn0 : (0 : ℤ) ≤ ((n : ℕ) : ℤ) := by exact_mod_cast Nat.zero_le n
  rw [abs_le] at hle ⊢
  constructor
  · by_contra hlt
    push_neg at hlt
    have hq2 : ThetLogos.StringWindingPin.winding s / ((n : ℕ) : ℤ)
        ≤ -2 := by omega
    have hmul : ((n : ℕ) : ℤ)
        * (ThetLogos.StringWindingPin.winding s / ((n : ℕ) : ℤ))
        ≤ ((n : ℕ) : ℤ) * -2 :=
      mul_le_mul_of_nonneg_left hq2 hn0
    omega
  · by_contra hlt
    push_neg at hlt
    have hq2 : 2 ≤ ThetLogos.StringWindingPin.winding s / ((n : ℕ) : ℤ) := by
      omega
    have hmul : ((n : ℕ) : ℤ) * 2
        ≤ ((n : ℕ) : ℤ)
          * (ThetLogos.StringWindingPin.winding s / ((n : ℕ) : ℤ)) :=
      mul_le_mul_of_nonneg_left hq2 hn0
    omega

/-! ## §4 — invariance: the winding is a property of the sector -/

/-- **Reindexing invariance**: the ring winding does not
depend on how the ring's links are labeled — for every
equivalence `e` of the link set, winding the relabeled
pattern gives the same number. Rotation of the ring is the
special case where `e` is the cyclic shift; the winding is
a property of the sector, not of the labeling. -/
theorem ringWinding_comp_equiv (s : Fin n → Fin 3) (e : Fin n ≃ Fin n)
    (M : ℕ) :
    ringWinding (s ∘ e) M = ringWinding s M := by
  rw [ringWinding_eq_div, ringWinding_eq_div]
  congr 1
  exact Equiv.sum_comp e
    (fun i => ThetLogos.StringWindingPin.stepValue (s i))

/-- **Reflection**: the linkwise flip (up ↔ down, flat
fixed) negates the ring winding — the reflected ring winds
as many turns the other way (W-4 carried to the ring, on
patterns whose displacement is divisible by the tick
count, where the quotient is exact). -/
theorem ringWinding_flip (s : Fin n → Fin 3) {M : ℕ} (hM : 0 < M)
    (hdiv : ((M : ℕ) : ℤ) ∣ ThetLogos.StringWindingPin.winding s) :
    ringWinding (fun i => ThetLogos.StringWindingPin.stepFlip (s i)) M
      = -ringWinding s M := by
  have hflip : ∀ a : Fin 3,
      ThetLogos.StringWindingPin.stepValue
          (ThetLogos.StringWindingPin.stepFlip a)
        = -ThetLogos.StringWindingPin.stepValue a := by
    intro a
    have h1 : a.val ≤ 2 := by have h := a.isLt; omega
    show ((2 - a.val : ℕ) : ℤ) - 1 = -((a.val : ℤ) - 1)
    rw [Nat.cast_sub h1]
    ring
  have hstep : ringStep (fun i => ThetLogos.StringWindingPin.stepFlip (s i))
      = -ringStep s := by
    funext i
    show ThetLogos.StringWindingPin.stepValue
          (ThetLogos.StringWindingPin.stepFlip (s i))
        = -ThetLogos.StringWindingPin.stepValue (s i)
    exact hflip (s i)
  show ThetLogos.winding
        (ringStep (fun i => ThetLogos.StringWindingPin.stepFlip (s i))) M
      = -ThetLogos.winding (ringStep s) M
  rw [hstep]
  exact ThetLogos.winding_neg hM (by rw [sum_ringStep]; exact hdiv)

/-- **The slip, at this seat's step patterns**: one slip —
a single edge of the closed pattern's integer step pattern
gaining exactly one full turn of ticks — raises the ring
winding by exactly one (`WindingRing`'s slip event, read on
the closed pattern). A statement about the number, not a
process on the string (K-WIND-COOL): the brick exhibits
states and compares them; it winds nothing. -/
theorem ringWinding_slip_pattern (s : Fin n → Fin 3) {M : ℕ} (hM : 0 < M)
    (hdiv : ((M : ℕ) : ℤ) ∣ ThetLogos.StringWindingPin.winding s)
    (i : Fin n) :
    ThetLogos.winding (ThetLogos.slip (ringStep s) i M) M
      = ringWinding s M + 1 :=
  ThetLogos.winding_slip hM (by rw [sum_ringStep]; exact hdiv) i

/-- **Slip invisibility, at this seat's step patterns**:
after a slip, the closed pattern's integer step pattern
agrees with the original modulo `M` at EVERY edge — every
visible phase is unchanged; only the winding sector moved
(`WindingRing`'s headline, read on the closed pattern).
Same local picture, different global sector. -/
theorem slip_pattern_modEq (s : Fin n → Fin 3) (i j : Fin n) (M : ℕ) :
    ThetLogos.slip (ringStep s) i M j
      ≡ ringStep s j [ZMOD ((M : ℕ) : ℤ)] :=
  ThetLogos.slip_modEq _ _ _ _

/-! ## §5 — non-triviality: the K-WIND-TRIVIAL tripwire -/

/-- **NON-TRIVIALITY (the K-WIND-TRIVIAL fence, proved not
asserted)**: at the seat's own turn, the exhibited `w = 1`
pattern is NOT carried to the flat (`w = 0`) pattern by any
reindexing of the ring, and NOT by the linkwise flip after
any reindexing either. The wound state is genuinely distinct
from the unwound state under every equivalence this seat
recognizes: reindexing preserves the winding (§4), the flip
negates it (§4), and `1 ≠ 0` — so no such equivalence can
identify them. (The flip of the constant up-ramp, under any
relabeling, is the constant down-ramp, whose winding is
`-1 ≠ 0`.) If this theorem ever fails, the wound effect is
empty and the brick retires. -/
theorem upPattern_not_equiv_flat (hn : 0 < n) (e : Fin n ≃ Fin n) :
    upPattern ∘ e ≠ flatPattern ∧
    (fun i => ThetLogos.StringWindingPin.stepFlip (upPattern (e i)))
      ≠ flatPattern := by
  have hflip_eq :
      (fun i => ThetLogos.StringWindingPin.stepFlip (upPattern (e i)))
        = downPattern := by
    funext i
    show ThetLogos.StringWindingPin.stepFlip (2 : Fin 3) = (0 : Fin 3)
    rfl
  constructor
  · intro h
    have h1 : ringWinding (upPattern ∘ e) n
        = ringWinding (flatPattern (n := n)) n := by rw [h]
    rw [ringWinding_comp_equiv, ringWinding_up hn, ringWinding_flat] at h1
    omega
  · intro h
    rw [hflip_eq] at h
    have h2 : ringWinding (downPattern (n := n)) n
        = ringWinding (flatPattern (n := n)) n := by rw [h]
    rw [ringWinding_down hn, ringWinding_flat] at h2
    omega

end ThetLogos.WoundStringPin
