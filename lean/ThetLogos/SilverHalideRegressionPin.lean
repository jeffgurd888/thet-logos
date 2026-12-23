import ThetLogos.SilverHalideEmulsionSeatPin
import ThetLogos.SilverHalideAccretionPin
import Mathlib.Data.Finset.Basic

/-!
# SilverHalideRegressionPin — H-3 of the silver halide emulsion line

Lane grade only — built in an isolated worktree, not integrated, not in
the census. NO CLAIM. Dials 1/4, moved 0.

H-3 of the silver halide emulsion line; governing scope:
`silver-halide-emulsion-scope-2026-12-23.md` §3 (H-3), §5
(pre-registered kills), §6 chair H-C3(a), §7 (the cliff paragraph),
§9 fences.

## The map (chair H-C3(a))

The deterministic thermal step: every sub-threshold site's count
decreases by 1 (floored at 0); every developed site's count is
unchanged. Chair H-C3(a) is the deterministic decay map only; the
Gibbs route (H-C3(b)) is not priced and is not built — no Gibbs
machinery appears in this module.

## THE CLIFF, stated plainly (§7)

Real latent-image regression is size-dependent and continuous in
tendency, with no size at which a speck becomes thermally immortal;
this map has a cliff exactly at `ν`, chosen so the direction theorems
are computable. This brick's theorems therefore bind the model's
regression to the physical mechanism's DIRECTION only — decay toward
equilibrium, never growth — and developed sites are fixed points BY
DEFINITION of this map, a stability of the model, not a thermal law.

## Kills at this brick

* K-HALIDE-REGRESSION-REVERSAL DOES NOT FIRE: the thermal step never
  increases any count (`thermalStep_le`), and never carries any site
  across the threshold into developability (`developed_thermalStep`);
  regression creates no developability, ever.
* K-HALIDE-COPY-SMUGGLE DOES NOT FIRE: no rope-life module is
  imported, and no copying object (`Induction`, `CopyOf`, or any
  merged-locus object) is used anywhere in this module.
* K-HALIDE-VALUE DOES NOT FIRE: no value is assigned to `ν`; `ν` is
  seat data, carried from H-1.
* K-HALIDE-EXAM-SWAP NOT APPLICABLE: there is no exam at this brick.
* K-TST-STRING STAYS ARMED; K-TST-MATTER STAYS ARMED.

## Non-commutation, as arithmetic

Exposing first can cross and lock (`expose_thermal_crossing`);
regressing first at the crossing count loses the quantum. "The record
fades unless it is developed or refreshed," as equations, not prose.

## Finite grade only

Finite sites, natural-number counts, finite thermal sequences.
Nothing physical is claimed.
-/

namespace ThetLogos.SilverHalideRegressionPin

open ThetLogos.SilverHalideEmulsionSeatPin
open ThetLogos.SilverHalideAccretionPin

variable {n : ℕ}

/-- The deterministic thermal step (chair H-C3(a)): every
sub-threshold site's count decreases by 1, floored at 0; every
developed site's count is unchanged. -/
def thermalStep (S : EmulsionSeat n) (c : Fin n → ℕ) : Fin n → ℕ :=
  fun s => if S.nu ≤ c s then c s else c s - 1

/-- A finite thermal sequence: `k` iterations of the thermal step. -/
def thermalSeq (S : EmulsionSeat n) (c : Fin n → ℕ) (k : ℕ) : Fin n → ℕ :=
  (thermalStep S)^[k] c

variable {S : EmulsionSeat n} {c : Fin n → ℕ} {s : Fin n} {k : ℕ}

/-- The thermal step never increases any count. -/
theorem thermalStep_le : thermalStep S c s ≤ c s := by
  unfold thermalStep
  by_cases h : S.nu ≤ c s
  · rw [if_pos h]
  · rw [if_neg h]
    exact Nat.sub_le _ _

/-- A developed site's count is unchanged by the thermal step — a
fixed point by definition of this map (see the cliff paragraph in
the header). -/
theorem thermalStep_developed (h : Developed S c s) :
    thermalStep S c s = c s := by
  have hle : S.nu ≤ c s := h
  unfold thermalStep
  rw [if_pos hle]

/-- A sub-threshold site's count decreases by exactly 1 under the
thermal step (floored at 0 by natural subtraction). -/
theorem thermalStep_sub (h : ¬ Developed S c s) :
    thermalStep S c s = c s - 1 := by
  have hle : ¬ S.nu ≤ c s := h
  unfold thermalStep
  rw [if_neg hle]

/-- Regression creates no developability, ever: a site developed
after a thermal step was already developed before it. -/
theorem developed_thermalStep :
    Developed S (thermalStep S c) s → Developed S c s := by
  intro h
  have hle : S.nu ≤ thermalStep S c s := h
  exact le_trans hle thermalStep_le

/-- The developed set never grows under a thermal step. -/
theorem developedSet_thermalStep_subset :
    developedSet S (thermalStep S c) ⊆ developedSet S c := by
  intro x hx
  rw [mem_developedSet] at hx ⊢
  exact developed_thermalStep hx

/-- The empty thermal sequence changes nothing. -/
theorem thermalSeq_zero : thermalSeq S c 0 = c := by
  simp [thermalSeq]

/-- A thermal sequence steps once more after its first `k` steps. -/
theorem thermalSeq_succ :
    thermalSeq S c (k + 1) = thermalStep S (thermalSeq S c k) := by
  simp [thermalSeq, Function.iterate_succ_apply']

/-- No count ever increases under a thermal sequence. -/
theorem thermalSeq_le : thermalSeq S c k s ≤ c s := by
  induction k with
  | zero => rw [thermalSeq_zero]
  | succ k ih =>
    rw [thermalSeq_succ]
    exact le_trans thermalStep_le ih

/-- A developed site is a fixed point of every thermal sequence —
by definition of this map (see the cliff paragraph in the header). -/
theorem thermalSeq_developed_fixed (h : Developed S c s) :
    thermalSeq S c k s = c s := by
  induction k with
  | zero => rw [thermalSeq_zero]
  | succ k ih =>
    rw [thermalSeq_succ]
    have hdev : Developed S (thermalSeq S c k) s := by
      have hle : S.nu ≤ c s := h
      rw [developed_iff, ih]
      exact hle
    rw [thermalStep_developed hdev, ih]

/-- The developed set never grows under a thermal sequence. -/
theorem developedSet_thermalSeq_subset :
    developedSet S (thermalSeq S c k) ⊆ developedSet S c := by
  intro x hx
  rw [mem_developedSet] at hx ⊢
  exact le_trans hx thermalSeq_le

/-- Sub-threshold decay, exactly: a site below threshold loses
exactly one count per thermal step, as long as steps do not exceed
its count. -/
theorem thermalSeq_eq_sub (h : c s < S.nu) (hk : k ≤ c s) :
    thermalSeq S c k s = c s - k := by
  have aux : ∀ j : ℕ, j ≤ c s → thermalSeq S c j s = c s - j := by
    intro j
    induction j with
    | zero => intro _; rw [thermalSeq_zero]; simp
    | succ j ih =>
      intro hj
      have hj' : j ≤ c s := by omega
      have ih' := ih hj'
      have hnot : ¬ Developed S (thermalSeq S c j) s := by
        rw [developed_iff, ih']
        omega
      rw [thermalSeq_succ, thermalStep_sub hnot, ih']
      omega
  exact aux k hk

/-- A sub-threshold site reaches count 0 in exactly its own count
of thermal steps — the record's finite lifetime, as a theorem. -/
theorem thermalSeq_self_eq_zero (h : c s < S.nu) :
    thermalSeq S c (c s) s = 0 := by
  rw [thermalSeq_eq_sub h le_rfl]
  simp

/-- Once a sub-threshold site has decayed to 0, further thermal
steps keep it at 0. -/
theorem thermalSeq_eq_zero_of_le (h : c s < S.nu) (hk : c s ≤ k) :
    thermalSeq S c k s = 0 := by
  have aux : ∀ m : ℕ, thermalSeq S c (c s + m) s = 0 := by
    intro m
    induction m with
    | zero =>
      rw [add_zero]
      exact thermalSeq_self_eq_zero h
    | succ m ih =>
      have hstep : thermalSeq S c (c s + (m + 1)) s =
          thermalStep S (thermalSeq S c (c s + m)) s := by
        have heq : c s + (m + 1) = (c s + m) + 1 := by omega
        rw [heq, thermalSeq_succ]
      rw [hstep]
      have hnot : ¬ Developed S (thermalSeq S c (c s + m)) s := by
        rw [developed_iff, ih]
        have hpos := S.nu_pos
        omega
      rw [thermalStep_sub hnot, ih]
  have heq : k = c s + (k - c s) := by omega
  rw [heq]
  exact aux (k - c s)

/-- Expose-then-regress at the exposed site: if the exposure crossed
the threshold, the count is locked at `c s + 1`; otherwise the
thermal step removes exactly the quantum the exposure added. -/
theorem thermalStep_expose_self :
    thermalStep S (expose S c s) s =
      if S.nu ≤ c s + 1 then c s + 1 else c s := by
  have hexp : expose S c s s = c s + 1 := expose_self
  unfold thermalStep
  rw [hexp]
  by_cases h : S.nu ≤ c s + 1
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    omega

/-- Regress-then-expose at the same site: if the site was developed,
the exposure adds one to the unchanged count; otherwise it adds one
to the decayed count. -/
theorem expose_thermalStep_self :
    expose S (thermalStep S c) s s =
      if S.nu ≤ c s then c s + 1 else (c s - 1) + 1 := by
  rw [expose_self]
  unfold thermalStep
  by_cases h : S.nu ≤ c s
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

/-- The crossing count, exactly: at count `ν - 1` (with `2 ≤ ν`),
regressing first loses the quantum — regress-then-expose lands
strictly below expose-then-regress, where the exposure crosses and
locks. Exposure and regression do not commute. -/
theorem expose_thermal_crossing (hν : 2 ≤ S.nu) (h : c s = S.nu - 1) :
    expose S (thermalStep S c) s s < thermalStep S (expose S c s) s := by
  rw [expose_thermalStep_self, thermalStep_expose_self]
  have h1 : ¬ S.nu ≤ c s := by omega
  have h2 : S.nu ≤ c s + 1 := by omega
  rw [if_neg h1, if_pos h2]
  omega

end ThetLogos.SilverHalideRegressionPin
