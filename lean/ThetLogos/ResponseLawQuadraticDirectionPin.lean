import Mathlib.Tactic
import ThetLogos.ResponseLawDerivedDirectionPin

/-!
# ThetLogos.ResponseLawQuadraticDirectionPin — EV-B2 / MT-EV-5 Brick 6 (Q2)

Banked lane-grade; census unmoved 17,129/891, ledger 265
(Q1 banked lane-grade, not integrated, at assignment).
NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0. −1/|V| is NOT G.

**Scope.** Brick 5 (`ResponseLawDerivedDirectionPin`) narrowed
MT-EV-5 to a NON-affine construction of a direction from base-set
data with proved independence, plus a derived coupling (`c^2`
still chosen). This brick tests the named candidate — quadratic
source `background^2` — and prices what it does and does not earn:

(i) **Ground:** the Poisson field scales in its source
(`poissonField_smul_source`), and field-level scalar dependence
is decided at contrast level
(`meanSub_eq_smul_of_poissonField_eq_smul`): if a source's field
is `a • backgroundField` then its mean-subtracted contrast is
`a • meanSub background`.

(ii) **K-EV5-FIN2-COLLAPSE (strengthens Brick 5):** at a `Fin 2`
seat with `backgroundField ≠ 0`, EVERY source `g` — affine,
quadratic, any function of background or weights — has field a
scalar multiple of `backgroundField` (mean-zero contrasts on
`Fin 2` are 1-dimensional). Brick 4's seat is `Fin 2`: no derived
direction exists there at all, non-affine included. Fence:
`backgroundField = 0` is the degenerate exception (any nonzero
direction is trivially "independent" of `0`; band normalization
already excludes it), excluded on the face by hypothesis.

(iii) **Quadratic independence is real at `Fin 3`:** at the
concrete seat `background = (0, 1, 3)`,
`w i j = if i = j then 0 else 1` (seat conditions proved in the
seat definition), the quadratic direction satisfies Brick 4's
`IndependentDirection` — contrasts `(-10/3, -7/3, 17/3)` vs
`(-4/3, -1/3, 5/3)` are not scalar multiples, decided by (i).
First proved-independent derived-form direction in the EV-B2
line. Edge values at `(1, 2)` via exhibited potentials
(K₃ laplacian, potential = contrast/3 up to constant, uniqueness
`dropVec_eq_of_laplacianOp_eq`): `bgEdge = 2/3`,
`quadEdge = 8/3`, ratio `4`, normalized band at `c = (2, 1)`
exactly `13`.

(iv) **K-EV5-NONLIN-CHOSEN (headline kill):** the scaled family
`t • background^2` prints ANY prescribed band `≠ c₁ − c₂` at any
edge with `quadEdge ≠ 0`, `c₁^2 ≠ c₂^2`, with `t ≠ 0` and
independence preserved, by choice of `t`. The exponent `2` and
the scale are a chosen function wearing derived clothing until
the base set forces them; the band number (`13` included)
carries no derived content today.

**Honest fences / narrowed missing term:** MT-EV-5 is narrowed,
NOT closed. The remaining missing term is a **forcing
principle**: a derivation from base-set data (adjoint pair,
Gibbs/entropy structure, weights) that selects the nonlinearity
and the coupling, rather than the program selecting them.
Candidate routes exist in-tree as ground only (Gibbs-tilt
second-order response, entropy Hessian seats) — none currently
forces `background^2` or `c^2`, and this brick does not pretend
otherwise. Coupling `c^2` untouched: still chosen vocabulary.
DN-1 grade (c) `noMeasurableCounterpart`; no MT-EV-1 instance;
no prediction. Duplicate check 2026-12-13: no in-tree
`quadraticDerivedDirection`, non-affine derived direction, Fin 2
universal-collapse, or field-injectivity-on-contrast lemma;
Bricks 1–5 cited, not re-proved.
Grade: T1 characterization/kill over T5 vocabulary.
-/

namespace ThetLogos

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Quadratic-derived direction** (decl 1, vocabulary): the
Poisson field of the quadratic source `background^2` at a Brick 1
seat — the named non-affine candidate for a direction derived
from base-set data. The exponent `2` is disclosed as candidate,
not derived; see K-EV5-NONLIN-CHOSEN below. -/
noncomputable def quadraticDerivedDirection
    (S : ResponseLawPoissonSeat V) : V → V → ℝ :=
  poissonField S.w S.hw S.hw0 S.hpos (fun i => S.background i ^ 2)

/-- **Field scaling in source** (decl 2, T1, reusable ground):
scaling the source by `t` scales its Poisson field by `t`,
edgewise — mean-subtraction and the potential both scale. -/
theorem poissonField_smul_source (w : V → V → ℝ)
    (hw : ∀ i j, w i j = w j i) (hw0 : ∀ i j, 0 ≤ w i j)
    (hpos : ∀ i j, i ≠ j → 0 < w i j) (g : V → ℝ) (t : ℝ) :
    poissonField w hw hw0 hpos (fun i => t * g i)
      = t • poissonField w hw hw0 hpos g := by
  have hmean : meanSub (fun i => t * g i) = t • meanSub g := by
    funext i
    simp only [meanSub, meanVal, Pi.smul_apply, smul_eq_mul,
      ← Finset.mul_sum]
    ring
  have hlap : laplacianOp w (t • poissonPotential w hw hw0 hpos g)
      = laplacianOp w
          (poissonPotential w hw hw0 hpos (fun i => t * g i)) := by
    simp [laplacianOp_smul, laplacianOp_poissonPotential, hmean]
  have hdrop := dropVec_eq_of_laplacianOp_eq w hw hw0 hpos
    (t • poissonPotential w hw hw0 hpos g)
    (poissonPotential w hw hw0 hpos (fun i => t * g i)) hlap
  unfold poissonField
  rw [hdrop]
  funext i j
  simp only [dropVec_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Contrast injectivity leg** (decl 3, T1, reusable ground):
if a source's field is `a • backgroundField`, then its contrast
is `a • meanSub background` — the laplacian of the potential is
determined by the drop, so independence of fields is decided at
contrast level. -/
theorem meanSub_eq_smul_of_poissonField_eq_smul (w : V → V → ℝ)
    (hw : ∀ i j, w i j = w j i) (hw0 : ∀ i j, 0 ≤ w i j)
    (hpos : ∀ i j, i ≠ j → 0 < w i j) (g background : V → ℝ)
    (a : ℝ)
    (h : poissonField w hw hw0 hpos g
      = a • poissonField w hw hw0 hpos background) :
    meanSub g = a • meanSub background := by
  funext i
  have hlap_g := congrFun
    (laplacianOp_poissonPotential w hw hw0 hpos g) i
  have hlap_bg := congrFun
    (laplacianOp_poissonPotential w hw hw0 hpos background) i
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← hlap_g, ← hlap_bg]
  unfold laplacianOp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hpoint := congrFun (congrFun h j) i
  simp only [poissonField, dropVec_apply, Pi.smul_apply,
    smul_eq_mul] at hpoint
  rw [hpoint]
  ring

/-- **K-EV5-FIN2-COLLAPSE** (decl 4, T1): at a `Fin 2` seat with
nonzero background field, EVERY source's field is a scalar
multiple of `backgroundField` — mean-zero contrasts on `Fin 2`
are 1-dimensional. No derived direction exists at Brick 4's
seat at all, non-affine included. The degenerate exception
`backgroundField = 0` is excluded on the face. -/
theorem exists_smul_poissonField_fin2
    (S : ResponseLawPoissonSeat (Fin 2))
    (hbg : poissonField S.w S.hw S.hw0 S.hpos S.background ≠ 0)
    (g : Fin 2 → ℝ) :
    ∃ a : ℝ, poissonField S.w S.hw S.hw0 S.hpos g
      = a • poissonField S.w S.hw S.hw0 S.hpos S.background := by
  have hsum_g := sum_meanSub_eq_zero g
  rw [Fin.sum_univ_two] at hsum_g
  have hsum_bg := sum_meanSub_eq_zero S.background
  rw [Fin.sum_univ_two] at hsum_bg
  have hbg0 : meanSub S.background 0 ≠ 0 := by
    intro h0
    apply hbg
    have hmean0 : meanSub S.background = 0 := by
      funext i
      fin_cases i
      · simpa using h0
      · have h1 : meanSub S.background 1 = 0 := by linarith
        simpa using h1
    calc poissonField S.w S.hw S.hw0 S.hpos S.background
        = poissonField S.w S.hw S.hw0 S.hpos (fun _ => 0) :=
          poissonField_eq_of_meanSub_eq S.w S.hw S.hw0 S.hpos _ _
            (by rw [hmean0, meanSub_const])
      _ = 0 := poissonField_const S.w S.hw S.hw0 S.hpos 0
  refine ⟨meanSub g 0 / meanSub S.background 0, ?_⟩
  have hcontrast : meanSub g
      = meanSub (fun i => (meanSub g 0 / meanSub S.background 0)
          * S.background i) := by
    have hscale := meanSub_eq_smul_of_poissonField_eq_smul
      S.w S.hw S.hw0 S.hpos
      (fun i => (meanSub g 0 / meanSub S.background 0)
        * S.background i)
      S.background (meanSub g 0 / meanSub S.background 0)
      (poissonField_smul_source S.w S.hw S.hw0 S.hpos
        S.background (meanSub g 0 / meanSub S.background 0))
    rw [hscale]
    funext i
    fin_cases i
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact (div_mul_cancel₀ _ hbg0).symm
    · simp only [Pi.smul_apply, smul_eq_mul]
      have hg1 : meanSub g 1 = -meanSub g 0 := by linarith
      have hb1 : meanSub S.background 1
          = -meanSub S.background 0 := by linarith
      show meanSub g 1
        = (meanSub g 0 / meanSub S.background 0)
          * meanSub S.background 1
      rw [hg1, hb1, mul_neg, div_mul_cancel₀ _ hbg0]
  calc poissonField S.w S.hw S.hw0 S.hpos g
      = poissonField S.w S.hw S.hw0 S.hpos
          (fun i => (meanSub g 0 / meanSub S.background 0)
            * S.background i) :=
        poissonField_eq_of_meanSub_eq S.w S.hw S.hw0 S.hpos _ _
          hcontrast
    _ = (meanSub g 0 / meanSub S.background 0)
          • poissonField S.w S.hw S.hw0 S.hpos S.background :=
        poissonField_smul_source S.w S.hw S.hw0 S.hpos
          S.background (meanSub g 0 / meanSub S.background 0)

/-- **Concrete `Fin 3` quadratic seat** (decl 5, vocabulary):
background values `(0, 1, 3)`, complete-graph weights
`w i j = if i = j then 0 else 1`, seat conditions proved here.
Chosen seat data, disclosed; the content is that independence
is attainable at all, priced by the kill below. -/
noncomputable def quadraticSeatFin3 : ResponseLawPoissonSeat (Fin 3) where
  w := fun i j => if i = j then 0 else 1
  hw := by
    intro i j
    by_cases h : i = j
    · subst h; simp
    · show (if i = j then (0 : ℝ) else 1)
          = (if j = i then (0 : ℝ) else 1)
      rw [ite_eq_right h, ite_eq_right (fun hj : j = i => h hj.symm)]
  hw0 := by
    intro i j
    by_cases h : i = j <;> simp [h]
  hpos := by
    intro i j hij
    simp [hij]
  background := fun i => if i = 0 then 0 else if i = 1 then 1 else 3
  readout := fun F => F 1 2

/-- **Quadratic independence is real at `Fin 3`, band `13`**
(decl 6, T1): the quadratic direction at `quadraticSeatFin3`
satisfies Brick 4's `IndependentDirection` (contrast level,
decl 3), with edge values `bgEdge = 2/3`, `quadEdge = 8/3` at
`(1, 2)` via exhibited potentials (contrast/3), hence
normalized band at `c = (2, 1)` exactly `13`. First
proved-independent derived-form direction in the EV-B2 line;
the `13` itself is priced by K-EV5-NONLIN-CHOSEN. -/
theorem quadraticSeatFin3_independent_band_thirteen :
    (⟨poissonField quadraticSeatFin3.w quadraticSeatFin3.hw
        quadraticSeatFin3.hw0 quadraticSeatFin3.hpos
        quadraticSeatFin3.background,
      quadraticDerivedDirection quadraticSeatFin3⟩ :
      ResponseLawNonPoissonSeat (Fin 3)).IndependentDirection
      ∧ poissonField quadraticSeatFin3.w quadraticSeatFin3.hw
          quadraticSeatFin3.hw0 quadraticSeatFin3.hpos
          quadraticSeatFin3.background 1 2 = 2 / 3
      ∧ quadraticDerivedDirection quadraticSeatFin3 1 2 = 8 / 3
      ∧ (⟨poissonField quadraticSeatFin3.w quadraticSeatFin3.hw
            quadraticSeatFin3.hw0 quadraticSeatFin3.hpos
            quadraticSeatFin3.background,
          quadraticDerivedDirection quadraticSeatFin3⟩ :
          ResponseLawNonPoissonSeat (Fin 3)).normalizedBand 1 2 2 1
        = 13 := by
  have hedge : ∀ (src P : Fin 3 → ℝ),
      laplacianOp quadraticSeatFin3.w P = meanSub src →
      poissonField quadraticSeatFin3.w quadraticSeatFin3.hw
          quadraticSeatFin3.hw0 quadraticSeatFin3.hpos src 1 2
        = P 2 - P 1 := by
    intro src P hP
    unfold poissonField
    have hdrop := dropVec_eq_of_laplacianOp_eq
      quadraticSeatFin3.w quadraticSeatFin3.hw
      quadraticSeatFin3.hw0 quadraticSeatFin3.hpos P
      (poissonPotential quadraticSeatFin3.w quadraticSeatFin3.hw
        quadraticSeatFin3.hw0 quadraticSeatFin3.hpos src)
      (by rw [laplacianOp_poissonPotential]; exact hP)
    rw [hdrop]
    rfl
  have hbgEdge : poissonField quadraticSeatFin3.w
        quadraticSeatFin3.hw quadraticSeatFin3.hw0
        quadraticSeatFin3.hpos quadraticSeatFin3.background 1 2
      = 2 / 3 := by
    rw [hedge quadraticSeatFin3.background
      (fun i => if i = 0 then -4 / 9
        else if i = 1 then -1 / 9 else 5 / 9) (by
      funext i
      fin_cases i <;>
        simp [quadraticSeatFin3, laplacianOp, Fin.sum_univ_three,
          meanSub, meanVal] <;> norm_num)]
    norm_num
  have hquadEdge : quadraticDerivedDirection quadraticSeatFin3 1 2
      = 8 / 3 := by
    unfold quadraticDerivedDirection
    rw [hedge (fun i => quadraticSeatFin3.background i ^ 2)
      (fun i => if i = 0 then -10 / 9
        else if i = 1 then -7 / 9 else 17 / 9) (by
      funext i
      fin_cases i <;>
        simp [quadraticSeatFin3, laplacianOp, Fin.sum_univ_three,
          meanSub, meanVal] <;> norm_num)]
    norm_num
  refine ⟨?_, hbgEdge, hquadEdge, ?_⟩
  · intro a h
    have hcontrast := meanSub_eq_smul_of_poissonField_eq_smul
      quadraticSeatFin3.w quadraticSeatFin3.hw
      quadraticSeatFin3.hw0 quadraticSeatFin3.hpos
      (fun i => quadraticSeatFin3.background i ^ 2)
      quadraticSeatFin3.background a h
    have h0 := congrFun hcontrast 0
    have h1 := congrFun hcontrast 1
    simp [quadraticSeatFin3, meanSub, meanVal,
      Fin.sum_univ_three] at h0 h1
    linarith
  · rw [ResponseLawNonPoissonSeat.normalizedBand_eq _ 1 2
      (by
        show poissonField quadraticSeatFin3.w quadraticSeatFin3.hw
            quadraticSeatFin3.hw0 quadraticSeatFin3.hpos
            quadraticSeatFin3.background 1 2 ≠ 0
        rw [hbgEdge]; norm_num) 2 1]
    show (2 - 1) + (2 ^ 2 - 1 ^ 2)
        * (quadraticDerivedDirection quadraticSeatFin3 1 2
          / poissonField quadraticSeatFin3.w quadraticSeatFin3.hw
              quadraticSeatFin3.hw0 quadraticSeatFin3.hpos
              quadraticSeatFin3.background 1 2) = 13
    rw [hbgEdge, hquadEdge]
    norm_num

/-- **K-EV5-NONLIN-CHOSEN, landed** (decl 7, T1): the scaled
quadratic family `t • background^2` prints ANY prescribed band
`target ≠ c₁ − c₂` at any edge with `bgEdge ≠ 0`,
`quadEdge ≠ 0`, `c₁^2 ≠ c₂^2`, with `t ≠ 0` and independence
preserved from the unscaled quadratic direction. The exponent
and scale are chosen until the base set forces them; no band
number from this family, `13` included, is derived today. -/
theorem exists_scaledQuadratic_band_eq
    (S : ResponseLawPoissonSeat V) (i j : V)
    (hbg : poissonField S.w S.hw S.hw0 S.hpos S.background i j ≠ 0)
    (hquad : quadraticDerivedDirection S i j ≠ 0)
    (hInd : (⟨poissonField S.w S.hw S.hw0 S.hpos S.background,
        quadraticDerivedDirection S⟩ :
        ResponseLawNonPoissonSeat V).IndependentDirection)
    {c₁ c₂ target : ℝ} (hc : c₁ ^ 2 ≠ c₂ ^ 2)
    (htarget : target ≠ c₁ - c₂) :
    ∃ t : ℝ, t ≠ 0
      ∧ (⟨poissonField S.w S.hw S.hw0 S.hpos S.background,
          poissonField S.w S.hw S.hw0 S.hpos
            (fun k => t * S.background k ^ 2)⟩ :
          ResponseLawNonPoissonSeat V).IndependentDirection
      ∧ (⟨poissonField S.w S.hw S.hw0 S.hpos S.background,
          poissonField S.w S.hw S.hw0 S.hpos
            (fun k => t * S.background k ^ 2)⟩ :
          ResponseLawNonPoissonSeat V).normalizedBand i j c₁ c₂
        = target := by
  set t : ℝ := (target - (c₁ - c₂))
    * poissonField S.w S.hw S.hw0 S.hpos S.background i j
    / ((c₁ ^ 2 - c₂ ^ 2) * quadraticDerivedDirection S i j)
    with ht_def
  have ht0 : t ≠ 0 :=
    div_ne_zero
      (mul_ne_zero (sub_ne_zero.mpr htarget) hbg)
      (mul_ne_zero (sub_ne_zero.mpr hc) hquad)
  have hscaled : poissonField S.w S.hw S.hw0 S.hpos
        (fun k => t * S.background k ^ 2)
      = t • quadraticDerivedDirection S :=
    poissonField_smul_source S.w S.hw S.hw0 S.hpos
      (fun k => S.background k ^ 2) t
  refine ⟨t, ht0, ?_, ?_⟩
  · intro a h
    apply hInd (a / t)
    rw [hscaled] at h
    funext x y
    simp only [Pi.smul_apply, smul_eq_mul]
    have hp := congrFun (congrFun h x) y
    simp only [Pi.smul_apply, smul_eq_mul] at hp
    rw [div_mul_eq_mul_div, eq_div_iff ht0,
      mul_comm (quadraticDerivedDirection S x y) t]
    exact hp
  · rw [ResponseLawNonPoissonSeat.normalizedBand_eq _ i j hbg c₁ c₂]
    have hedge : poissonField S.w S.hw S.hw0 S.hpos
          (fun k => t * S.background k ^ 2) i j
        = t * quadraticDerivedDirection S i j := by
      rw [hscaled]
      rfl
    show (c₁ - c₂) + (c₁ ^ 2 - c₂ ^ 2)
        * (poissonField S.w S.hw S.hw0 S.hpos
            (fun k => t * S.background k ^ 2) i j
          / poissonField S.w S.hw S.hw0 S.hpos S.background i j)
      = target
    rw [hedge, ht_def]
    field_simp
    ring

/-- **Ceiling card** (decl 8, definition, no theorem): field
scaling + contrast injectivity are permanent ground; Fin 2
collapses universally (K-EV5-FIN2-COLLAPSE); quadratic
independence is real at Fin 3 with band 13; the scaled family
prints any prescribed band (K-EV5-NONLIN-CHOSEN). MT-EV-5
narrowed, NOT closed: the missing term is now a forcing
principle selecting the nonlinearity and the coupling `c^2`
(still chosen). DN-1 grade (c); no MT-EV-1 instance; no
prediction. NO CLAIM; dials 1/4, move 0. -/
def ResponseLawQuadraticDirectionCeiling : Prop := True

end ThetLogos
