import ThetLogos.RadialArrangementSeatPin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# ThetLogos.RadialTorsionSeatPin

**Seat R3 of the radial engine chain — torsion, built to
decide.** Branches from R2 (`RadialBalanceSeatPin`): same
arrangement grammar (members around a shared cyclic law), but
the quantity under test is the engine's *twist*.

Zero's ruling (2026-12-18 19:26 EST), adopting the desk's
decision-oriented construction: build both quantities
independently —

1. **the local defect** `D_local = ηT + Tη + T²`, and
2. **the radial loop-twist** `T_radial`, derived from the
   cyclic arrangement and its phase evolution —

then establish whether they are equivalent, related but
distinct, or independent. The strongest distinguishing
exhibit: `D_local = 0` while `T_radial ≠ 0`. If that exhibit
cannot be constructed, the renaming kill (K-R2) remains
available.

**On the local defect's provenance.** `D_local` is the
bench's landed quantity: `EdgeSignature.torsion_defect` /
`torsion_flat_iff` (`lean/ThetLogos/EdgeSignature.lean` §3)
prove `(η + T)² = 1 + (ηT + Tη + T²)` given `η² = 1`, and
that `η + T` is a fundamental symmetry iff the defect
vanishes. That material is **cited, not rebuilt as new**: this
seat restates the same expression as `radLocalDefect` in the
seat's own ring (`Matrix (Fin 2) (Fin 2) ℤ`, where the landed
theorem's `Algebra ℂ` hypothesis does not apply) and
re-proves the same two-line flatness identity internally
(`radLocalDefect_eq_zero_iff`) so the comparison is internal
to the seat. No novelty is claimed for the local defect; the
seat's question is what the *loop* quantity is.

**The loop twist.** Each member `k` carries a deformation
`T k` of the shared fundamental symmetry `η`; the member's
deformed symmetry is `η + T k`. The loop product carries the
deformed symmetries once around the full cycle, in crank
order `0, 1, …, n - 1`; the **loop twist** is the accumulated
departure from the undeformed circuit,
`T_radial = (∏ k, (η + T k)) - η ^ n`. It is a property of
the whole loop, not of any member.

**The verdict of this seat: related but distinct —
independent in both directions.** Proved by exhibits, all
computed in `Matrix (Fin 2) (Fin 2) ℤ` with
`η = !![1, 0; 0, -1]`:

* **The distinguishing exhibit exists** (config B, `n = 4`):
  members alternate undeformed / swap-deformed
  (`η, S, η, S` with `S = !![0, 1; 1, 0]`, `S² = 1`). Every
  local defect vanishes — each deformed member is itself a
  fundamental symmetry — yet the loop product is `-1`, so
  `T_radial = -1 - 1 ≠ 0` (`radTwistExhibit_loopProd`,
  `radTwistExhibit_twist_ne`). The loop remembers what no
  member does.
* **Hence the renaming kill K-R2 does NOT fire, and this is
  proved, not asserted** (`radTwist_not_function_of_defects`):
  the undeformed configuration and config B have the *same*
  local-defect profile (identically `0`) but different loop
  twists (`0` vs `-2`), so the loop twist is not a function
  of the local defects, stated or otherwise.
* **Independent in the other direction** (config C,
  `n = 2`): shear-deformed members `U = !![1, 1; 0, 1]` and
  `U⁻¹` — both local defects are nonzero and computed
  (`U² - 1 = !![0, 2; 0, 0]`, `(U⁻¹)² - 1 = !![0, -2; 0, 0]`),
  yet the loop product is `U * U⁻¹ = 1 = η²`, so
  `T_radial = 0` (`radShearExhibit_twist`). Nonzero local
  defect does not force a loop twist either.
* **Flatness correspondence** (`radFlat_undeformed`): on the
  undeformed configuration both quantities vanish together —
  the two quantities share the flat point and nothing else is
  identified between them.

So radial torsion is a genuinely new object beside the
bench's local defect: neither equivalent to it, nor a
function of it, nor implied by it — related (same `η`, same
deformations, same flat point) but distinct.

**Fence.** Finite mathematics only: products of `2 × 2`
integer matrices around a finite cycle. Not evidence about
real torsion physics, real shafts, Einstein–Cartan, or any
physical system. The engine gets to prove what it is; it
does not get to decide what it means physically (Zero,
2026-12-18). NO CLAIM; dials 1/4.
-/

namespace ThetLogos

/-- The local defect `D_local = ηT + Tη + T²` — the bench's
landed `EdgeSignature` quantity (`torsion_defect`,
`torsion_flat_iff`), restated in this seat's ring for the
internal comparison. Cited, not claimed as new. -/
def radLocalDefect (η T : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix (Fin 2) (Fin 2) ℤ :=
  η * T + T * η + T * T

/-- The flatness identity for the local defect (the same
identity as the landed `torsion_flat_iff`, in this seat's
ring): given `η² = 1`, the deformed member `η + T` is a
fundamental symmetry iff its local defect vanishes. -/
theorem radLocalDefect_eq_zero_iff (η T : Matrix (Fin 2) (Fin 2) ℤ)
    (h : η * η = 1) :
    (η + T) * (η + T) = 1 ↔ radLocalDefect η T = 0 := by
  have expand : (η + T) * (η + T)
      = 1 + (η * T + T * η + T * T) := by
    have e : (η + T) * (η + T)
        = η * η + (η * T + T * η) + T * T := by
      rw [add_mul, mul_add, mul_add]; abel
    rw [e, h]; abel
  rw [expand]
  constructor
  · intro hh
    have h2 : (1 : Matrix (Fin 2) (Fin 2) ℤ)
        + (η * T + T * η + T * T) = 1 + 0 := by
      rw [hh]; simp
    have h3 := add_left_cancel_iff.mp h2
    exact h3
  · intro hh
    have h3 : η * T + T * η + T * T = 0 := hh
    rw [h3, add_zero]

/-- The loop product: the members' deformed symmetries
carried once around the full cycle, in crank order
`0, 1, …, n - 1`. -/
def radLoopProd {n : ℕ} (η : Matrix (Fin 2) (Fin 2) ℤ)
    (T : ZMod n → Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix (Fin 2) (Fin 2) ℤ :=
  ((List.range n).map (fun k => η + T (k : ZMod n))).prod

/-- The radial loop-twist `T_radial`: the loop product's
departure from the undeformed circuit `η ^ n`. A property of
the whole loop, not of any member. -/
def radLoopTwist {n : ℕ} (η : Matrix (Fin 2) (Fin 2) ℤ)
    (T : ZMod n → Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix (Fin 2) (Fin 2) ℤ :=
  radLoopProd η T - η ^ n

/-! ## The shared exhibits' data -/

/-- The shared fundamental symmetry `η = diag(1, -1)`. -/
def radEta : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]

/-- The swap symmetry `S`: the deformed member of the
distinguishing exhibit. -/
def radS : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

/-- The shear `U` of the other-direction exhibit. -/
def radU : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]

/-- The inverse shear `U⁻¹`. -/
def radUinv : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 0, 1]

theorem radEta_sq : radEta * radEta = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [radEta, Matrix.mul_apply, Fin.sum_univ_two]

theorem radS_sq : radS * radS = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [radS, Matrix.mul_apply, Fin.sum_univ_two]

theorem radEta_pow_four : radEta ^ 4 = 1 := by
  have h2 : radEta ^ 2 = 1 := by rw [pow_two]; exact radEta_sq
  have h4 : radEta ^ 4 = (radEta ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
  rw [h4, h2, one_pow]

theorem radU_mul_radUinv : radU * radUinv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [radU, radUinv, Matrix.mul_apply, Fin.sum_univ_two]

theorem radU_sq : radU * radU = !![1, 2; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [radU, Matrix.mul_apply, Fin.sum_univ_two]

theorem radUinv_sq : radUinv * radUinv = !![1, -2; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [radUinv, Matrix.mul_apply, Fin.sum_univ_two]

/-! ## The undeformed configuration: both quantities vanish -/

theorem radLoopProd_zero_aux {n : ℕ} (η : Matrix (Fin 2) (Fin 2) ℤ)
    (l : List (ZMod n)) :
    (l.map (fun k => η + (fun _ => (0 : Matrix (Fin 2) (Fin 2) ℤ)) k)).prod
      = η ^ l.length := by
  induction l with
  | nil => simp
  | cons k l ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, ih]
      show (η + 0) * η ^ l.length = η ^ (l.length + 1)
      rw [add_zero, pow_succ']

theorem radLoopProd_zero {n : ℕ} (η : Matrix (Fin 2) (Fin 2) ℤ) :
    radLoopProd (n := n) η (fun _ => 0) = η ^ n := by
  unfold radLoopProd
  rw [radLoopProd_zero_aux]
  simp

theorem radLoopTwist_zeroCfg {n : ℕ} (η : Matrix (Fin 2) (Fin 2) ℤ) :
    radLoopTwist (n := n) η (fun _ => 0) = 0 := by
  unfold radLoopTwist
  rw [radLoopProd_zero]
  exact sub_self _

/-- Flatness correspondence at the undeformed point: every
local defect vanishes and the loop twist vanishes, together. -/
theorem radFlat_undeformed {n : ℕ} (η : Matrix (Fin 2) (Fin 2) ℤ) :
    (∀ k : ZMod n, radLocalDefect η ((fun _ => 0) k) = 0)
      ∧ radLoopTwist (n := n) η (fun _ => 0) = 0 :=
  ⟨fun _ => by simp [radLocalDefect], radLoopTwist_zeroCfg η⟩

theorem radZeroCfg_defectProfile {n : ℕ}
    (η : Matrix (Fin 2) (Fin 2) ℤ) :
    (fun k : ZMod n => radLocalDefect η ((fun _ => 0) k))
      = fun _ => 0 := by
  funext k
  simp [radLocalDefect]

/-! ## Config B (n = 4): local defects all zero, loop twist nonzero -/

/-- Config B's deformations: members `1` and `3` are deformed
by `S - η` (so their deformed symmetries are `S`); members
`0` and `2` are undeformed. The deformed symmetries around
the loop read `η, S, η, S`. -/
def radTwistExhibitT : ZMod 4 → Matrix (Fin 2) (Fin 2) ℤ :=
  fun i => if i = 1 ∨ i = 3 then radS - radEta else 0

/-- Every local defect of config B vanishes: each deformed
member is itself a fundamental symmetry (`η` or `S`, both
squaring to `1`). -/
theorem radTwistExhibit_defects (k : ZMod 4) :
    radLocalDefect radEta (radTwistExhibitT k) = 0 := by
  by_cases h : k = 1 ∨ k = 3
  · have e : radTwistExhibitT k = radS - radEta := by
      simp [radTwistExhibitT, h]
    rw [e, ← radLocalDefect_eq_zero_iff radEta (radS - radEta) radEta_sq]
    have e2 : radEta + (radS - radEta) = radS := add_sub_cancel radEta radS
    rw [e2]
    exact radS_sq
  · have e : radTwistExhibitT k = 0 := by
      simp [radTwistExhibitT, h]
    rw [e]
    simp [radLocalDefect]

theorem radTwistExhibit_defectProfile :
    (fun k : ZMod 4 => radLocalDefect radEta (radTwistExhibitT k))
      = fun _ => 0 := by
  funext k
  exact radTwistExhibit_defects k

/-- Config B's loop factors, in crank order: `η, S, η, S`. -/
theorem radTwistExhibit_factors :
    (List.range 4).map (fun k => radEta + radTwistExhibitT (k : ZMod 4))
      = [radEta, radS, radEta, radS] := by decide

/-- Config B's loop product is `-1`: the accumulated twist
of two quarter-turn-like factors, `(ηS)² = -1`. -/
theorem radTwistExhibit_loopProd :
    radLoopProd radEta radTwistExhibitT = -1 := by
  unfold radLoopProd
  rw [radTwistExhibit_factors]
  simp only [List.prod_cons, List.prod_nil, mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [radEta, radS, Matrix.mul_apply, Fin.sum_univ_two]

/-- Config B's loop twist is `-1 - 1`: the undeformed
circuit is `η ^ 4 = 1`, the actual circuit is `-1`. -/
theorem radTwistExhibit_twist :
    radLoopTwist radEta radTwistExhibitT = -1 - 1 := by
  unfold radLoopTwist
  rw [radTwistExhibit_loopProd, radEta_pow_four]

/-- Config B's loop twist is **nonzero** — the strongest
distinguishing exhibit of Zero's R3 brief:
`D_local = 0` at every member while `T_radial ≠ 0`. -/
theorem radTwistExhibit_twist_ne :
    radLoopTwist radEta radTwistExhibitT ≠ 0 := by
  rw [radTwistExhibit_twist]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.sub_apply] at h00

/-- **The renaming kill K-R2 does not fire — proved.** The
loop twist is not a function of the local defects: the
undeformed configuration and config B have identical
local-defect profiles (both identically `0`) and different
loop twists (`0` versus `-1 - 1`). No stated function of the
local defects computes the loop twist. -/
theorem radTwist_not_function_of_defects :
    ¬ ∃ f : (ZMod 4 → Matrix (Fin 2) (Fin 2) ℤ)
        → Matrix (Fin 2) (Fin 2) ℤ,
      ∀ T : ZMod 4 → Matrix (Fin 2) (Fin 2) ℤ,
        radLoopTwist radEta T
          = f (fun k => radLocalDefect radEta (T k)) := by
  rintro ⟨f, hf⟩
  have hA := hf (fun _ => 0)
  have hB := hf radTwistExhibitT
  rw [radZeroCfg_defectProfile] at hA
  rw [radTwistExhibit_defectProfile] at hB
  rw [radLoopTwist_zeroCfg] at hA
  rw [radTwistExhibit_twist] at hB
  rw [← hA] at hB
  have h00 := congrFun (congrFun hB 0) 0
  simp [Matrix.sub_apply] at h00

/-! ## Config C (n = 2): local defects nonzero, loop twist zero -/

/-- Config C's deformations: member `0` deformed by
`U - η` (deformed symmetry `U`), member `1` by `U⁻¹ - η`
(deformed symmetry `U⁻¹`). -/
def radShearExhibitT : ZMod 2 → Matrix (Fin 2) (Fin 2) ℤ :=
  fun i => if i = 0 then radU - radEta else radUinv - radEta

/-- Config C, member `0`: the local defect is nonzero —
it is `U² - 1 = !![0, 2; 0, 0]`. -/
theorem radShearExhibit_defect_zero_ne :
    radLocalDefect radEta (radShearExhibitT 0) ≠ 0 := by
  have e : radShearExhibitT (0 : ZMod 2) = radU - radEta := by
    simp [radShearExhibitT]
  rw [e]
  intro hdef
  have hsq : (radEta + (radU - radEta)) * (radEta + (radU - radEta)) = 1 :=
    (radLocalDefect_eq_zero_iff radEta (radU - radEta) radEta_sq).mpr hdef
  have e2 : radEta + (radU - radEta) = radU := add_sub_cancel radEta radU
  rw [e2, radU_sq] at hsq
  have h01 := congrFun (congrFun hsq 0) 1
  simp [Matrix.one_apply] at h01

/-- Config C, member `1`: the local defect is nonzero —
it is `(U⁻¹)² - 1 = !![0, -2; 0, 0]`. -/
theorem radShearExhibit_defect_one_ne :
    radLocalDefect radEta (radShearExhibitT 1) ≠ 0 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have e : radShearExhibitT (1 : ZMod 2) = radUinv - radEta := by
    simp [radShearExhibitT, h10]
  rw [e]
  intro hdef
  have hsq : (radEta + (radUinv - radEta)) * (radEta + (radUinv - radEta))
      = 1 :=
    (radLocalDefect_eq_zero_iff radEta (radUinv - radEta) radEta_sq).mpr hdef
  have e2 : radEta + (radUinv - radEta) = radUinv :=
    add_sub_cancel radEta radUinv
  rw [e2, radUinv_sq] at hsq
  have h01 := congrFun (congrFun hsq 0) 1
  simp [Matrix.one_apply] at h01

/-- Config C's loop factors, in crank order: `U, U⁻¹`. -/
theorem radShearExhibit_factors :
    (List.range 2).map (fun k => radEta + radShearExhibitT (k : ZMod 2))
      = [radU, radUinv] := by decide

/-- Config C's loop product is `U * U⁻¹ = 1 = η²`: the two
shears undo each other around the loop. -/
theorem radShearExhibit_loopProd :
    radLoopProd radEta radShearExhibitT = 1 := by
  unfold radLoopProd
  rw [radShearExhibit_factors]
  simp only [List.prod_cons, List.prod_nil, mul_one]
  exact radU_mul_radUinv

/-- Config C's loop twist is `0` — with both local defects
nonzero. The other direction of independence: nonzero local
defect does not force a loop twist. -/
theorem radShearExhibit_twist :
    radLoopTwist radEta radShearExhibitT = 0 := by
  unfold radLoopTwist
  rw [radShearExhibit_loopProd]
  have h : radEta ^ 2 = 1 := by
    rw [pow_two]
    exact radEta_sq
  rw [h]
  exact sub_self _

/-- **R3's verdict, assembled.** The radial loop-twist and
the bench's local defect are related but distinct —
independent in both directions:
local defects all zero with a nonzero loop twist (config B);
nonzero local defects with a zero loop twist (config C);
and the loop twist provably not a function of the local
defects (the renaming kill K-R2 does not fire). They share
the undeformed flat point (`radFlat_undeformed`) and nothing
further is identified between them. -/
theorem radTorsion_verdict :
    (∀ k : ZMod 4, radLocalDefect radEta (radTwistExhibitT k) = 0)
      ∧ radLoopTwist radEta radTwistExhibitT ≠ 0
      ∧ radLocalDefect radEta (radShearExhibitT 0) ≠ 0
      ∧ radLocalDefect radEta (radShearExhibitT 1) ≠ 0
      ∧ radLoopTwist radEta radShearExhibitT = 0
      ∧ ¬ ∃ f : (ZMod 4 → Matrix (Fin 2) (Fin 2) ℤ)
          → Matrix (Fin 2) (Fin 2) ℤ,
        ∀ T : ZMod 4 → Matrix (Fin 2) (Fin 2) ℤ,
          radLoopTwist radEta T
            = f (fun k => radLocalDefect radEta (T k)) :=
  ⟨radTwistExhibit_defects, radTwistExhibit_twist_ne,
   radShearExhibit_defect_zero_ne, radShearExhibit_defect_one_ne,
   radShearExhibit_twist, radTwist_not_function_of_defects⟩

end ThetLogos
