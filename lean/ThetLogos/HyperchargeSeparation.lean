import Mathlib.Tactic
import ThetLogos.SMFermions

namespace ThetLogos.HyperchargeSeparation

/-!
# ThetLogos.HyperchargeSeparation — the 4D hypercharge separation logic

STATUS: LANDED 2027-01-01 (Ledger 524) — scratch build green, in-tree
root build green, `#print axioms` exactly the standard triple on all
21 theorems, zero sorry. Census delta at integration: +21 strict.

Commissioned by Zero, 2027-01-01 23:08 EST ("scope it price it rope it
build it run it intergrate it and post the update") on his thought of
23:07 EST: "I think we are going to find a 4d hypercharge separation
logic." Scope/price/rope: `hypercharge-sep/SCOPE-PRICE-ROPE.md`.

## What this is

In this corpus the hypercharge table (`ThetLogos.hypercharge`, in
`SMFermions`) is a T2 INPUT, and the forcing question was already
attacked once: **D1-A is LANDED KILLED** (`HyperchargeForcing`) — the
landed spectral-triple condition set does not force the weights to be
proportional to the table (counterexample `piFlip`). That module's own
fence says a strengthened condition set is a NEW entry, argued from
scratch. This module is that new entry, and it takes the mechanism the
corpus itself names as absent (`BRSTFinite`: anomaly cancellation is
not Lie-algebra cohomology vanishing): **the anomaly-cancellation
system of the four-dimensional gauge theory**.

For one generation, with sector hypercharge weights
`(y_Q, y_U, y_D, y_L, y_E)` (the common doublet weight, the two
right-handed quark weights, the lepton doublet weight, the
right-handed electron weight), the four triangle-anomaly conditions
of a gauge theory in 4 spacetime dimensions are the polynomial system
`Anom5` below. The coefficients are the fermion content (color and
SU(2) multiplicities of the sectors) — representation data, not
hypercharge values. **No hypercharge value occurs in any hypothesis
of any theorem in this module** (kill condition K1 of the rope); the
table occurs only in the interface section, as the object checked,
and in conclusions as a ray's spanning vector — the same discipline
as D1-A's fence.

## What is proved

* The linear conditions reduce every solution to
  `(y_Q, y_U, 2y_Q − y_U, −3y_Q, −6y_Q)`, and the cubic condition then
  factors EXACTLY as `y_Q · (4y_Q − y_U) · (2y_Q + y_U) = 0`
  (`anom5_cubic_factor`). Hence the classification
  (`anom5_classification`): every rational solution lies on one of
  three rays — the **SM ray** `(c/6, 2c/3, −c/3, −c/2, −c)`, the
  **mirror ray** (u↔d exchanged), or the **degenerate ray**
  `(0, c, −c, 0, 0)`. Each ray does satisfy the system (membership
  theorems): the logic separates the admissible assignments into
  three rays, and the SM assignment is one of them — it is no longer
  one point in a continuum of unexplained choices.
* With the ν_R seat adjoined (`Anom6`), every solution obeys the
  master factorisation `y_Q · (8y_Q² + 2y_Q·y_U − y_U² − y_E·y_N) = 0`
  (`anom6_master_factor`). The SM ray, the mirror ray, and the B−L
  ray all satisfy the 6-weight system: with a free ν_R seat, anomaly
  cancellation alone leaves extra freedom (the known Y/B−L plane) —
  stated, not hidden. Adjoining the two data `y_N = 0` and
  `y_U − y_D = 6y_Q` selects the SM ray (`anom6_selection`); the
  second datum is disclosed on the face of that theorem as the one
  remaining ratio-shaped input.
* Interface: the corpus's T2 table, read at sector level
  (y_Q := Y(uL) — the doublet agreements Y(dL) = Y(uL) and
  Y(nuL) = Y(eL) are `rfl`), satisfies `Anom6` and lies on the SM ray
  with `c = 2` (the table is in the doubled convention, values twice
  the textbook Y; the system is homogeneous, so this is the same
  ray).

## Fences

* The anomaly conditions are IMPORTED physics input — the standard
  conditions for SU(3)×SU(2)×U(1) with this fermion content. Nothing
  here derives them from thet primitives, from the finite triple, or
  from BRST cohomology; that derivation is a separate, unbuilt brick.
* This discharges a derivation debt on the hypercharge RATIOS at the
  level of weight assignments. It is NOT the Track 1 finish line
  (one representation carrying faithfulness + hypercharge ratios +
  grading + order-zero + first-order together), it does not resurrect
  D1-A (a different, dead condition set), and it moves no dial.
* Zero's candidate mechanism of 2027-01-01 23:00–23:02 EST ("two
  adjoint pairs to make a ternary" / "twins sharing a 3rd" /
  "opposite twins") was tested against these proofs (rope K4): **no
  adjoint-pair or seam object enters any proof step; the mechanism
  is NOT carried.** The carrier is anomaly cancellation. The only
  rhyme is post-hoc: the cubic's three factors, two of them mirror
  images under the u↔d exchange, sharing the y_Q factor. A rhyme is
  not a derivation, and it is not used above.

NO CLAIM. Tier: standalone algebra over ℚ; the interface theorems are
proved algebra over the T2 table — the table stays T2.
-/

/-- The four anomaly-cancellation conditions for one generation
(5 sector weights): [SU(3)]²U(1), [SU(2)]²U(1), [grav]²U(1), [U(1)]³.
Coefficients are sector multiplicities, not hypercharge values. -/
def Anom5 (yQ yU yD yL yE : ℚ) : Prop :=
  (2 * yQ - yU - yD = 0) ∧
  (3 * yQ + yL = 0) ∧
  (6 * yQ - 3 * yU - 3 * yD + 2 * yL - yE = 0) ∧
  (6 * yQ ^ 3 - 3 * yU ^ 3 - 3 * yD ^ 3 + 2 * yL ^ 3 - yE ^ 3 = 0)

/-- The four anomaly-cancellation conditions with the ν_R seat
adjoined (6 sector weights). -/
def Anom6 (yQ yU yD yL yE yN : ℚ) : Prop :=
  (2 * yQ - yU - yD = 0) ∧
  (3 * yQ + yL = 0) ∧
  (6 * yQ - 3 * yU - 3 * yD + 2 * yL - yE - yN = 0) ∧
  (6 * yQ ^ 3 - 3 * yU ^ 3 - 3 * yD ^ 3 + 2 * yL ^ 3 - yE ^ 3 - yN ^ 3 = 0)

/-! ## Linear reductions (5-weight system) -/

theorem anom5_yL {yQ yU yD yL yE : ℚ} (h : Anom5 yQ yU yD yL yE) :
    yL = -3 * yQ := by
  obtain ⟨-, h2, -, -⟩ := h
  linarith

theorem anom5_yD {yQ yU yD yL yE : ℚ} (h : Anom5 yQ yU yD yL yE) :
    yD = 2 * yQ - yU := by
  obtain ⟨h3, -, -, -⟩ := h
  linarith

theorem anom5_yE {yQ yU yD yL yE : ℚ} (h : Anom5 yQ yU yD yL yE) :
    yE = -6 * yQ := by
  obtain ⟨h3, h2, h1, -⟩ := h
  linarith

/-! ## The cubic factorisation and the classification -/

/-- The cubic anomaly condition, reduced by the three linear ones, is
exactly the product of three linear factors. This factorisation IS
the separation: each factor's vanishing is one ray of the solution
set. -/
theorem anom5_cubic_factor {yQ yU yD yL yE : ℚ} (h : Anom5 yQ yU yD yL yE) :
    yQ * (4 * yQ - yU) * (2 * yQ + yU) = 0 := by
  have hyL : yL = -3 * yQ := anom5_yL h
  have hyD : yD = 2 * yQ - yU := anom5_yD h
  have hyE : yE = -6 * yQ := anom5_yE h
  obtain ⟨-, -, -, h0⟩ := h
  rw [hyD, hyL, hyE] at h0
  linear_combination h0 / 18

/-- **The separation theorem (5 weights).** Every rational assignment
satisfying the four anomaly conditions lies on the SM ray, the
mirror ray (u↔d exchanged), or the degenerate ray. The hypercharge
table occurs only as the SM ray's spanning vector in the conclusion. -/
theorem anom5_classification {yQ yU yD yL yE : ℚ} (h : Anom5 yQ yU yD yL yE) :
    (∃ c : ℚ, yQ = c / 6 ∧ yU = 2 * c / 3 ∧ yD = -c / 3 ∧ yL = -c / 2 ∧ yE = -c) ∨
    (∃ c : ℚ, yQ = c / 6 ∧ yU = -c / 3 ∧ yD = 2 * c / 3 ∧ yL = -c / 2 ∧ yE = -c) ∨
    (∃ c : ℚ, yQ = 0 ∧ yU = c ∧ yD = -c ∧ yL = 0 ∧ yE = 0) := by
  have hyL : yL = -3 * yQ := anom5_yL h
  have hyD : yD = 2 * yQ - yU := anom5_yD h
  have hyE : yE = -6 * yQ := anom5_yE h
  have hf := anom5_cubic_factor h
  rcases mul_eq_zero.mp hf with hf1 | hf2
  · rcases mul_eq_zero.mp hf1 with hyQ | hfac
    · right; right
      exact ⟨yU, hyQ, rfl, by linarith, by linarith, by linarith⟩
    · left
      exact ⟨6 * yQ, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · right; left
    exact ⟨6 * yQ, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ## Membership: the three rays satisfy the system -/

theorem anom5_sm_ray (c : ℚ) :
    Anom5 (c / 6) (2 * c / 3) (-c / 3) (-c / 2) (-c) := by
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem anom5_mirror_ray (c : ℚ) :
    Anom5 (c / 6) (-c / 3) (2 * c / 3) (-c / 2) (-c) := by
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem anom5_degenerate_ray (c : ℚ) :
    Anom5 0 c (-c) 0 0 := by
  refine ⟨by ring, by ring, by ring, by ring⟩

/-! ## The 6-weight system (ν_R seat adjoined) -/

theorem anom6_yL {yQ yU yD yL yE yN : ℚ} (h : Anom6 yQ yU yD yL yE yN) :
    yL = -3 * yQ := by
  obtain ⟨-, h2, -, -⟩ := h
  linarith

theorem anom6_yD {yQ yU yD yL yE yN : ℚ} (h : Anom6 yQ yU yD yL yE yN) :
    yD = 2 * yQ - yU := by
  obtain ⟨h3, -, -, -⟩ := h
  linarith

theorem anom6_yE_add_yN {yQ yU yD yL yE yN : ℚ} (h : Anom6 yQ yU yD yL yE yN) :
    yE + yN = -6 * yQ := by
  obtain ⟨h3, h2, h1, -⟩ := h
  linarith

/-- **Master factorisation (6 weights).** Every solution of the
6-weight system satisfies `yQ · (8yQ² + 2yQ·yU − yU² − yE·yN) = 0`.
Unlike the 5-weight case this does NOT cut the solutions to finitely
many rays — the ν_R seat carries genuine extra freedom (see the B−L
membership below). -/
theorem anom6_master_factor {yQ yU yD yL yE yN : ℚ} (h : Anom6 yQ yU yD yL yE yN) :
    yQ * (8 * yQ ^ 2 + 2 * yQ * yU - yU ^ 2 - yE * yN) = 0 := by
  have hyL : yL = -3 * yQ := anom6_yL h
  have hyD : yD = 2 * yQ - yU := anom6_yD h
  have hs : yE + yN = -6 * yQ := anom6_yE_add_yN h
  obtain ⟨-, -, -, h0⟩ := h
  rw [hyD, hyL] at h0
  have key : (18 : ℚ) * (yQ * (8 * yQ ^ 2 + 2 * yQ * yU - yU ^ 2 - yE * yN))
      = (6 * yQ ^ 3 - 3 * yU ^ 3 - 3 * (2 * yQ - yU) ^ 3 + 2 * (-3 * yQ) ^ 3
          - yE ^ 3 - yN ^ 3)
        - (yE + yN + 6 * yQ) * (3 * yE * yN
          - ((yE + yN) ^ 2 - 6 * yQ * (yE + yN) + 36 * yQ ^ 2)) := by
    ring
  have hS : yE + yN + 6 * yQ = 0 := by linarith
  have h18 : (18 : ℚ) * (yQ * (8 * yQ ^ 2 + 2 * yQ * yU - yU ^ 2 - yE * yN)) = 0 := by
    rw [key, h0, hS]
    ring
  linarith

theorem anom6_sm_ray (c : ℚ) :
    Anom6 (c / 6) (2 * c / 3) (-c / 3) (-c / 2) (-c) 0 := by
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem anom6_mirror_ray (c : ℚ) :
    Anom6 (c / 6) (-c / 3) (2 * c / 3) (-c / 2) (-c) 0 := by
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- The B−L direction also satisfies the 6-weight system: with a free
ν_R seat, anomaly cancellation leaves at least the plane spanned by
the SM ray and this ray. Disclosed freedom, not a defect of the
statement — it is the classical extra freedom of the ν_R seat. -/
theorem anom6_bl_ray (c : ℚ) :
    Anom6 (c / 3) (c / 3) (c / 3) (-c) (-c) (-c) := by
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- A silent ν_R seat collapses the 6-weight system to the 5-weight
one, so the three-ray classification applies. -/
theorem anom5_of_anom6_zero {yQ yU yD yL yE : ℚ} (h : Anom6 yQ yU yD yL yE 0) :
    Anom5 yQ yU yD yL yE := by
  obtain ⟨h3, h2, h1, h0⟩ := h
  refine ⟨h3, h2, by linarith, by linarith⟩

/-- **Selection.** With the ν_R seat silent and ONE further
ratio-shaped datum — the split `y_U − y_D = 6y_Q` between the two
right-handed quark weights — the SM ray is selected. The datum is a
hypothesis of this theorem, disclosed: the anomaly logic reduces a
continuum of assignments to three rays; this last choice is not
pretended to be free. -/
theorem anom6_selection {yQ yU yD yL yE yN : ℚ} (h : Anom6 yQ yU yD yL yE yN)
    (hN : yN = 0) (hdata : yU - yD = 6 * yQ) :
    ∃ c : ℚ, yQ = c / 6 ∧ yU = 2 * c / 3 ∧ yD = -c / 3 ∧ yL = -c / 2 ∧
      yE = -c ∧ yN = 0 := by
  have hyL : yL = -3 * yQ := anom6_yL h
  have hyD : yD = 2 * yQ - yU := anom6_yD h
  have hs : yE + yN = -6 * yQ := anom6_yE_add_yN h
  exact ⟨6 * yQ, by linarith, by linarith, by linarith, by linarith, by linarith, hN⟩

/-! ## Interface: the corpus's T2 table against the logic

The table enters ONLY here, as the object checked. The table is in
the doubled convention (values twice the textbook Y); the anomaly
system is homogeneous, so the ray is the same. -/

open ThetLogos in
/-- The quark doublet carries one weight in the table. -/
theorem table_quark_doublet : hypercharge SMFermion.dL = hypercharge SMFermion.uL := rfl

open ThetLogos in
/-- The lepton doublet carries one weight in the table. -/
theorem table_lepton_doublet : hypercharge SMFermion.nuL = hypercharge SMFermion.eL := rfl

open ThetLogos in
/-- The corpus's hypercharge table satisfies the 6-weight anomaly
system, read at sector level: y_Q := Y(uL), y_U := Y(uR), y_D := Y(dR),
y_L := Y(eL), y_E := Y(eR), y_N := Y(nuR). -/
theorem table_anom6 :
    Anom6 (hypercharge SMFermion.uL) (hypercharge SMFermion.uR) (hypercharge SMFermion.dR)
      (hypercharge SMFermion.eL) (hypercharge SMFermion.eR) (hypercharge SMFermion.nuR) := by
  have hQU : hypercharge SMFermion.uL = 1 / 3 := rfl
  have hU : hypercharge SMFermion.uR = 4 / 3 := rfl
  have hD : hypercharge SMFermion.dR = -2 / 3 := rfl
  have hL : hypercharge SMFermion.eL = -1 := rfl
  have hE : hypercharge SMFermion.eR = -2 := rfl
  have hN : hypercharge SMFermion.nuR = 0 := rfl
  rw [hQU, hU, hD, hL, hE, hN]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

open ThetLogos in
/-- The corpus's table lies on the SM ray of the classification,
with `c = 2` (doubled convention). -/
theorem table_on_sm_ray :
    ∃ c : ℚ, hypercharge SMFermion.uL = c / 6 ∧ hypercharge SMFermion.uR = 2 * c / 3 ∧
      hypercharge SMFermion.dR = -c / 3 ∧ hypercharge SMFermion.eL = -c / 2 ∧
      hypercharge SMFermion.eR = -c ∧ hypercharge SMFermion.nuR = 0 :=
  ⟨2, by norm_num [hypercharge], by norm_num [hypercharge], by norm_num [hypercharge],
    by norm_num [hypercharge], by norm_num [hypercharge], by norm_num [hypercharge]⟩

end ThetLogos.HyperchargeSeparation
