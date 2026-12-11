import Mathlib.Tactic
import ThetLogos.FermionicFock

/-!
# ThetLogos.FiniteFieldPin — Rung 1, full finite-mode field

Zero order 2026-12-11 "fire it", per scope
`scope-interacting-field-construction-2026-12-11.md` Rung 1.
Finite modes `d`: `ψ(v) = Σᵢ vᵢ·adag i + Σᵢ conj(vᵢ)·ann i`
(fermionic), assembled from `FermionicFock` Rung-8 operators
(adjoints + CAR cited, never re-proved — DUP).

**Face, exactly:** this discharges the finite-mode content of the
`FieldOperators` full-field window at the Rung-8 seat. It is NOT a
Dirac field, NOT an operator-valued distribution, NOT QFT contact
(CONTACT fence): no test-function space, no continuum, marker
window remains open at the continuum seat. Smearing vector `v` is
data, no chosen constants (CHOSEN clear). No office names.

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0.**
-/

namespace ThetLogos

open scoped InnerProductSpace

variable {d : ℕ}

/-- **Finite-mode field** (declaration 1, definition):
`ψ(v) = a†(v) + a(v)`, creator part linear in `v`, annihilator
part conjugate-linear, so `ψ(v)` is self-adjoint in form
(declaration 4). Finite modes only. -/
noncomputable def finiteField (v : Fin d → ℂ) :
    Module.End ℂ (FermionicFock d) :=
  (∑ i, v i • adag d i) + ∑ i, (starRingEnd ℂ) (v i) • ann d i

/-- **Additivity** (declaration 2): `ψ(v + w) = ψ(v) + ψ(w)`. -/
theorem finiteField_add (v w : Fin d → ℂ) :
    finiteField (v + w) = finiteField v + finiteField w := by
  unfold finiteField
  simp only [Pi.add_apply, map_add, add_smul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  abel

/-- **Real homogeneity** (declaration 3): for real `c`,
`ψ(c • v) = c • ψ(v)` (complex homogeneity fails by design:
annihilator part is conjugate-linear). -/
theorem finiteField_real_smul (c : ℝ) (v : Fin d → ℂ) :
    finiteField ((c : ℂ) • v) = (c : ℂ) • finiteField v := by
  unfold finiteField
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
  rw [smul_add, Finset.smul_sum, Finset.smul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> rw [smul_smul]

/-- **Self-adjoint form** (declaration 4):
`⟪ψ(v) x, y⟫ = ⟪x, ψ(v) y⟫`, from Rung-8 adjoints cited. -/
theorem finiteField_adjoint_inner (v : Fin d → ℂ)
    (x y : FermionicFock d) :
    ⟪finiteField v x, y⟫_ℂ = ⟪x, finiteField v y⟫_ℂ := by
  unfold finiteField
  simp only [LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply]
  rw [inner_add_left, inner_add_right, sum_inner, inner_sum, sum_inner, inner_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_left, inner_smul_left, inner_smul_right,
    inner_smul_right, adag_adjoint, ann_adjoint]
  rw [starRingEnd_apply, starRingEnd_apply, star_star]
  rw [add_comm]

/-- **Vacuum action** (declaration 5): `ψ(v) vac = Σᵢ vᵢ • adag i vac`
(annihilator part kills vacuum, `ann_vac` cited). -/
theorem finiteField_vac (v : Fin d → ℂ) :
    finiteField v (fockVac d) = ∑ i, v i • adag d i (fockVac d) := by
  unfold finiteField
  simp [ann_vac]

/-- **Vacuum one-point zero** (declaration 6):
`⟪vac, ψ(v) vac⟫ = 0`. -/
theorem finiteField_vac_onePoint (v : Fin d → ℂ) :
    ⟪fockVac d, finiteField v (fockVac d)⟫_ℂ = 0 := by
  rw [finiteField_vac, inner_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [inner_smul_right]
  have h : ⟪fockVac d, adag d i (fockVac d)⟫_ℂ = 0 := by
    rw [← ann_adjoint, ann_vac, inner_zero_left]
  rw [h, mul_zero]

/-- **Vacuum two-point function** (declaration 7):
`⟪vac, ψ(v) (ψ(w) vac)⟫ = Σᵢ conj(vᵢ) · wᵢ` — nontrivial at
finite modes (closes the algebraic seat's triviality here only;
continuum window remains open). Route: self-adjoint form,
vacuum action, Rung-8 Gram formula cited. -/
theorem finiteField_twoPoint (v w : Fin d → ℂ) :
    ⟪fockVac d, finiteField v (finiteField w (fockVac d))⟫_ℂ
      = ∑ i, (starRingEnd ℂ) (v i) * w i := by
  rw [← finiteField_adjoint_inner, finiteField_vac, finiteField_vac,
    sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_left, inner_sum]
  rw [Finset.sum_eq_single i]
  · rw [inner_smul_right, gram_one, if_pos rfl, mul_one]
  · intro j _ hji
    rw [inner_smul_right, gram_one, if_neg (Ne.symm hji), mul_zero]
  · simp

/-- **Full-field CAR** (declaration 8):
`{ψ(v), ψ(w)} = (Σᵢ vᵢ·conj(wᵢ) + conj(vᵢ)·wᵢ) • 1`, from
Rung-8 CAR cited pair-by-pair; creator-creator and
annihilator-annihilator parts cancel. -/
theorem finiteField_anticomm (v w : Fin d → ℂ) :
    finiteField v * finiteField w + finiteField w * finiteField v
      = (∑ i, (v i * (starRingEnd ℂ) (w i)
          + (starRingEnd ℂ) (v i) * w i))
        • (1 : Module.End ℂ (FermionicFock d)) := by
  have hmix : ∀ i j : Fin d,
      adag d i * ann d j + ann d j * adag d i
        = (if j = i then (1 : ℂ) else 0)
          • (1 : Module.End ℂ (FermionicFock d)) := by
    intro i j
    have h := car_mixed d j i
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, add_comm]; exact h
  have haa : ∀ i j : Fin d,
      adag d i * adag d j + adag d j * adag d i = 0 := by
    intro i j
    have h := car_adag_adag d i j
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp]; exact h
  have hbb : ∀ i j : Fin d,
      ann d i * ann d j + ann d j * ann d i = 0 := by
    intro i j
    have h := car_ann_ann d i j
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp]; exact h
  have expand : ∀ (a b : Fin d → ℂ)
      (A B : Fin d → Module.End ℂ (FermionicFock d)),
      (∑ i, a i • A i) * (∑ j, b j • B j)
        = ∑ i, ∑ j, (a i * b j) • (A i * B j) := by
    intro a b A B
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  unfold finiteField
  rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add,
    expand, expand, expand, expand, expand, expand, expand, expand]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j => (w i * v j) • (adag d i * adag d j)),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j => (w i * (starRingEnd ℂ) (v j)) • (adag d i * ann d j)),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j => ((starRingEnd ℂ) (w i) * v j) • (ann d i * adag d j)),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j => ((starRingEnd ℂ) (w i) * (starRingEnd ℂ) (v j))
        • (ann d i * ann d j))]
  simp only [← Finset.sum_add_distrib]
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · have h1 := haa i i
    have h2 := hbb i i
    have h3 := hmix i i
    simp only [if_true, one_smul] at h3
    have e1 := congrArg ((v i * w i) • ·) h1
    have e2 := congrArg (((starRingEnd ℂ) (v i)
      * (starRingEnd ℂ) (w i)) • ·) h2
    have e3 := congrArg ((v i * (starRingEnd ℂ) (w i)) • ·) h3
    have e4 := congrArg (((starRingEnd ℂ) (v i) * w i) • ·) h3
    simp only [smul_add, smul_zero, smul_smul] at e1 e2 e3 e4
    calc _ = ((v i * w i) • (adag d i * adag d i)
          + (v i * w i) • (adag d i * adag d i))
        + (((starRingEnd ℂ) (v i) * (starRingEnd ℂ) (w i))
            • (ann d i * ann d i)
          + ((starRingEnd ℂ) (v i) * (starRingEnd ℂ) (w i))
            • (ann d i * ann d i))
        + ((v i * (starRingEnd ℂ) (w i)) • (adag d i * ann d i)
          + (v i * (starRingEnd ℂ) (w i)) • (ann d i * adag d i))
        + (((starRingEnd ℂ) (v i) * w i) • (adag d i * ann d i)
          + ((starRingEnd ℂ) (v i) * w i) • (ann d i * adag d i)) := by
          module
      _ = _ := by rw [e1, e2, e3, e4]; module
  · intro j _ hji
    have h1 := haa i j
    have h2 := hbb i j
    have h3 := hmix i j
    have h4 := hmix j i
    simp only [if_neg (Ne.symm hji), if_neg hji, zero_smul] at h3 h4
    have e1 := congrArg ((v i * w j) • ·) h1
    have e2 := congrArg (((starRingEnd ℂ) (v i)
      * (starRingEnd ℂ) (w j)) • ·) h2
    have e3 := congrArg ((v i * (starRingEnd ℂ) (w j)) • ·) h3
    have e4 := congrArg (((starRingEnd ℂ) (v i) * w j) • ·) h4
    simp only [smul_add, smul_zero, smul_smul] at e1 e2 e3 e4
    calc _ = ((v i * w j) • (adag d i * adag d j)
          + (v i * w j) • (adag d j * adag d i))
        + (((starRingEnd ℂ) (v i) * (starRingEnd ℂ) (w j))
            • (ann d i * ann d j)
          + ((starRingEnd ℂ) (v i) * (starRingEnd ℂ) (w j))
            • (ann d j * ann d i))
        + ((v i * (starRingEnd ℂ) (w j)) • (adag d i * ann d j)
          + (v i * (starRingEnd ℂ) (w j)) • (ann d j * adag d i))
        + (((starRingEnd ℂ) (v i) * w j) • (adag d j * ann d i)
          + ((starRingEnd ℂ) (v i) * w j) • (ann d i * adag d j)) := by
          module
      _ = _ := by rw [e1, e2, e3, e4]; module
  · simp

/-- **Ceiling card for Rung 1** (declaration 9, definition, no
theorem): finite-mode field assembled, additivity, real
homogeneity, self-adjoint form, vacuum one-point zero, two-point
inner-product form. NOT Dirac/QFT/distribution contact; continuum
marker window open; bosonic mirror not built here. NO CLAIM;
dials 1/4, move 0. -/
def FiniteFieldCeiling : Prop := True

end ThetLogos
