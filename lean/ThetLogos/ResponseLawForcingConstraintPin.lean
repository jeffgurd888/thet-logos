import Mathlib.Tactic
import ThetLogos.ResponseLawQuadraticDirectionPin

/-!
# ThetLogos.ResponseLawForcingConstraintPin — EV-B2 / MT-EV-5 Brick 7

One-lane grind 2026-12-13. Census of record 17,163 strict /
896 modules, ledger 267; NOT imported until parent integration.
NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0. −1/|V| is NOT G.

Brick 6 priced the quadratic candidate: independence real at
`Fin 3`, but the scaled family prints any prescribed band
(K-EV5-NONLIN-CHOSEN), leaving a **forcing principle** as the
missing term. This brick tests what a forcing principle must
look like:

(i) **K-EV5-ANY-FUNCTION:** the kill was never about `x^2`.
For ANY source `g` with independent field and nonzero edge,
the scaled family `t • g` prints any prescribed band with
independence preserved (decl 1); in particular every
function-of-background source `f ∘ background` (decl 2).
Choosing a cleverer nonlinearity cannot force anything;
scale freedom alone defeats every function choice.

(ii) **A homogeneous constraint DOES force scale** (decl 3):
if `L` is homogeneous (`L (t • g) = t • L g`), `L g ≠ 0`,
and the scaled source is required to satisfy `L (t • g) = L g`,
then `t = 1` and the band is the unscaled band. A forcing
principle of constraint type is sufficient — at the level of
scale.

(iii) **K-EV5-CONSTRAINT-CHOSEN:** but which constraint is
itself chosen today. At the Brick 6 seat, the plain-sum
constraint forces `t = 1`, band `13`; a weighted-sum
constraint with a different prescribed value forces `t = 2`,
band `25` (decl 4). Two admissible-looking constraints,
two bands. The missing term narrows again: not a function,
not merely a constraint, but a **derivation of the constraint
from base-set data** (adjoint pair, Gibbs/entropy structure,
weights) — why this `L`, why this prescribed value.

**Fences:** MT-EV-5 narrowed, NOT closed. Coupling `c^2` still
chosen. DN-1 grade (c); no MT-EV-1 instance; no prediction.
Duplicate check 2026-12-13: no general scaled-source band
theorem, forcing-constraint, or constraint-disagreement lemma
in tree; Brick 6 cited, not re-proved.
Grade: T1 characterization/kill over T5 vocabulary.
-/

namespace ThetLogos

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **K-EV5-ANY-FUNCTION, general form** (decl 1, T1): for ANY
source `g` whose field is independent of `backgroundField`
with nonzero edge value, the scaled family `t • g` prints ANY
prescribed band `target ≠ c₁ − c₂`, with `t ≠ 0` and
independence preserved. Generalizes Brick 6's quadratic kill:
scale freedom defeats every source choice, not just `x^2`. -/
theorem exists_scaledSource_band_eq
    (S : ResponseLawPoissonSeat V) (g : V → ℝ) (i j : V)
    (hbg : poissonField S.w S.hw S.hw0 S.hpos S.background i j ≠ 0)
    (hg : poissonField S.w S.hw S.hw0 S.hpos g i j ≠ 0)
    (hInd : (⟨poissonField S.w S.hw S.hw0 S.hpos S.background,
        poissonField S.w S.hw S.hw0 S.hpos g⟩ :
        ResponseLawNonPoissonSeat V).IndependentDirection)
    {c₁ c₂ target : ℝ} (hc : c₁ ^ 2 ≠ c₂ ^ 2)
    (htarget : target ≠ c₁ - c₂) :
    ∃ t : ℝ, t ≠ 0
      ∧ (⟨poissonField S.w S.hw S.hw0 S.hpos S.background,
          poissonField S.w S.hw S.hw0 S.hpos
            (fun k => t * g k)⟩ :
          ResponseLawNonPoissonSeat V).IndependentDirection
      ∧ (⟨poissonField S.w S.hw S.hw0 S.hpos S.background,
          poissonField S.w S.hw S.hw0 S.hpos
            (fun k => t * g k)⟩ :
          ResponseLawNonPoissonSeat V).normalizedBand i j c₁ c₂
        = target := by
  set t : ℝ := (target - (c₁ - c₂))
    * poissonField S.w S.hw S.hw0 S.hpos S.background i j
    / ((c₁ ^ 2 - c₂ ^ 2)
      * poissonField S.w S.hw S.hw0 S.hpos g i j)
    with ht_def
  have ht0 : t ≠ 0 :=
    div_ne_zero
      (mul_ne_zero (sub_ne_zero.mpr htarget) hbg)
      (mul_ne_zero (sub_ne_zero.mpr hc) hg)
  have hscaled : poissonField S.w S.hw S.hw0 S.hpos
        (fun k => t * g k)
      = t • poissonField S.w S.hw S.hw0 S.hpos g :=
    poissonField_smul_source S.w S.hw S.hw0 S.hpos g t
  refine ⟨t, ht0, ?_, ?_⟩
  · intro a h
    apply hInd (a / t)
    rw [hscaled] at h
    funext x y
    simp only [Pi.smul_apply, smul_eq_mul]
    have hp := congrFun (congrFun h x) y
    simp only [Pi.smul_apply, smul_eq_mul] at hp
    rw [div_mul_eq_mul_div, eq_div_iff ht0,
      mul_comm (poissonField S.w S.hw S.hw0 S.hpos g x y) t]
    exact hp
  · rw [ResponseLawNonPoissonSeat.normalizedBand_eq _ i j hbg c₁ c₂]
    have hedge : poissonField S.w S.hw S.hw0 S.hpos
          (fun k => t * g k) i j
        = t * poissonField S.w S.hw S.hw0 S.hpos g i j := by
      rw [hscaled]
      rfl
    show (c₁ - c₂) + (c₁ ^ 2 - c₂ ^ 2)
        * (poissonField S.w S.hw S.hw0 S.hpos
            (fun k => t * g k) i j
          / poissonField S.w S.hw S.hw0 S.hpos S.background i j)
      = target
    rw [hedge, ht_def]
    field_simp
    ring

/-- **Every function-of-background source is defeated**
(decl 2, T1): decl 1 at `g = f ∘ background` for arbitrary
`f : ℝ → ℝ` — no nonlinearity, however clever, forces a band
while scale is free. The forcing principle cannot be a
function choice. -/
theorem exists_scaledFunctionSource_band_eq
    (S : ResponseLawPoissonSeat V) (f : ℝ → ℝ) (i j : V)
    (hbg : poissonField S.w S.hw S.hw0 S.hpos S.background i j ≠ 0)
    (hf : poissonField S.w S.hw S.hw0 S.hpos
        (fun k => f (S.background k)) i j ≠ 0)
    (hInd : (⟨poissonField S.w S.hw S.hw0 S.hpos S.background,
        poissonField S.w S.hw S.hw0 S.hpos
          (fun k => f (S.background k))⟩ :
        ResponseLawNonPoissonSeat V).IndependentDirection)
    {c₁ c₂ target : ℝ} (hc : c₁ ^ 2 ≠ c₂ ^ 2)
    (htarget : target ≠ c₁ - c₂) :
    ∃ t : ℝ, t ≠ 0
      ∧ (⟨poissonField S.w S.hw S.hw0 S.hpos S.background,
          poissonField S.w S.hw S.hw0 S.hpos
            (fun k => t * f (S.background k))⟩ :
          ResponseLawNonPoissonSeat V).IndependentDirection
      ∧ (⟨poissonField S.w S.hw S.hw0 S.hpos S.background,
          poissonField S.w S.hw S.hw0 S.hpos
            (fun k => t * f (S.background k))⟩ :
          ResponseLawNonPoissonSeat V).normalizedBand i j c₁ c₂
        = target :=
  exists_scaledSource_band_eq S (fun k => f (S.background k))
    i j hbg hf hInd hc htarget

/-- **A homogeneous constraint forces scale** (decl 3, T1):
if `L` is homogeneous on the ray through `g`, `L g ≠ 0`, and
the scaled source must preserve the constraint value
(`L (t • g) = L g`), then `t = 1`. Constraint-type forcing
is sufficient at scale level — the open part is deriving
the constraint (decl 4). -/
theorem scale_eq_one_of_homogeneous_constraint
    (L : (V → ℝ) → ℝ) (g : V → ℝ) {t : ℝ}
    (hhom : L (fun k => t * g k) = t * L g)
    (hg : L g ≠ 0)
    (hconstraint : L (fun k => t * g k) = L g) :
    t = 1 := by
  rw [hhom] at hconstraint
  have : t * L g = 1 * L g := by rw [hconstraint, one_mul]
  exact mul_right_cancel₀ hg this

/-- **K-EV5-CONSTRAINT-CHOSEN** (decl 4, T1): at the Brick 6
seat, two homogeneous constraints force different scales and
bands — plain sum `= 10` forces the exhibited `t₁ = 1` with
band `13`; weighted sum `= 58` forces `t₂ = 2` with band
`25`. A constraint forces scale (decl 3), but the constraint
and its prescribed value are chosen today; MT-EV-5's missing
term is now a derivation of the constraint from base-set
data. -/
theorem quadraticSeatFin3_constraint_disagreement :
    ∃ t₁ t₂ : ℝ, t₁ ≠ t₂
      ∧ (∑ i, t₁ * quadraticSeatFin3.background i ^ 2) = 10
      ∧ (∑ i, (i.val + 1 : ℝ)
          * (t₂ * quadraticSeatFin3.background i ^ 2)) = 58
      ∧ (⟨poissonField quadraticSeatFin3.w quadraticSeatFin3.hw
            quadraticSeatFin3.hw0 quadraticSeatFin3.hpos
            quadraticSeatFin3.background,
          poissonField quadraticSeatFin3.w quadraticSeatFin3.hw
            quadraticSeatFin3.hw0 quadraticSeatFin3.hpos
            (fun k => t₁ * quadraticSeatFin3.background k ^ 2)⟩ :
          ResponseLawNonPoissonSeat (Fin 3)).normalizedBand 1 2 2 1
        = 13
      ∧ (⟨poissonField quadraticSeatFin3.w quadraticSeatFin3.hw
            quadraticSeatFin3.hw0 quadraticSeatFin3.hpos
            quadraticSeatFin3.background,
          poissonField quadraticSeatFin3.w quadraticSeatFin3.hw
            quadraticSeatFin3.hw0 quadraticSeatFin3.hpos
            (fun k => t₂ * quadraticSeatFin3.background k ^ 2)⟩ :
          ResponseLawNonPoissonSeat (Fin 3)).normalizedBand 1 2 2 1
        = 25 := by
  have hband : ∀ t : ℝ,
      (⟨poissonField quadraticSeatFin3.w quadraticSeatFin3.hw
            quadraticSeatFin3.hw0 quadraticSeatFin3.hpos
            quadraticSeatFin3.background,
          poissonField quadraticSeatFin3.w quadraticSeatFin3.hw
            quadraticSeatFin3.hw0 quadraticSeatFin3.hpos
            (fun k => t * quadraticSeatFin3.background k ^ 2)⟩ :
          ResponseLawNonPoissonSeat (Fin 3)).normalizedBand 1 2 2 1
        = 1 + 12 * t := by
    intro t
    obtain ⟨-, hbgEdge, hquadEdge, -⟩ :=
      quadraticSeatFin3_independent_band_thirteen
    rw [ResponseLawNonPoissonSeat.normalizedBand_eq _ 1 2
      (by
        show poissonField quadraticSeatFin3.w quadraticSeatFin3.hw
            quadraticSeatFin3.hw0 quadraticSeatFin3.hpos
            quadraticSeatFin3.background 1 2 ≠ 0
        rw [hbgEdge]; norm_num) 2 1]
    have hedge : poissonField quadraticSeatFin3.w
          quadraticSeatFin3.hw quadraticSeatFin3.hw0
          quadraticSeatFin3.hpos
          (fun k => t * quadraticSeatFin3.background k ^ 2) 1 2
        = t * (8 / 3) := by
      have hscaled := poissonField_smul_source
        quadraticSeatFin3.w quadraticSeatFin3.hw
        quadraticSeatFin3.hw0 quadraticSeatFin3.hpos
        (fun k => quadraticSeatFin3.background k ^ 2) t
      have hp := congrFun (congrFun hscaled 1) 2
      simp only [Pi.smul_apply, smul_eq_mul] at hp
      rw [hp, show poissonField quadraticSeatFin3.w
            quadraticSeatFin3.hw quadraticSeatFin3.hw0
            quadraticSeatFin3.hpos
            (fun k => quadraticSeatFin3.background k ^ 2) 1 2
          = 8 / 3 from hquadEdge]
    show (2 - 1) + (2 ^ 2 - 1 ^ 2)
        * (poissonField quadraticSeatFin3.w quadraticSeatFin3.hw
              quadraticSeatFin3.hw0 quadraticSeatFin3.hpos
              (fun k => t * quadraticSeatFin3.background k ^ 2) 1 2
            / poissonField quadraticSeatFin3.w quadraticSeatFin3.hw
                quadraticSeatFin3.hw0 quadraticSeatFin3.hpos
                quadraticSeatFin3.background 1 2)
      = 1 + 12 * t
    rw [hedge, hbgEdge]
    norm_num
    ring
  refine ⟨1, 2, by norm_num, ?_, ?_, ?_, ?_⟩
  · simp [quadraticSeatFin3, Fin.sum_univ_three]
    norm_num
  · simp [quadraticSeatFin3, Fin.sum_univ_three]
    norm_num
  · rw [hband 1]; norm_num
  · rw [hband 2]; norm_num

/-- **Ceiling card** (decl 5, definition, no theorem): any
source/function scaled prints any band (K-EV5-ANY-FUNCTION);
a homogeneous constraint forces scale `t = 1`; two constraints
at the Brick 6 seat force bands `13` vs `25`
(K-EV5-CONSTRAINT-CHOSEN). MT-EV-5 narrowed, NOT closed:
missing term is now derivation of the constraint (and `c^2`)
from base-set data. DN-1 grade (c); no MT-EV-1; no
prediction. NO CLAIM; dials 1/4, move 0. -/
def ResponseLawForcingConstraintCeiling : Prop := True

end ThetLogos
