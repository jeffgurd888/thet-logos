import Mathlib.Tactic
import ThetLogos.ResponseLawForcingConstraintPin

/-!
# ThetLogos.ResponseLawConstraintDerivationPin — EV-B2 / MT-EV-5 Brick 8

One-lane grind 2026-12-14. Census of record 17,240 strict /
907 modules, ledger 277; NOT imported until parent integration.
NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0. −1/|V| is NOT G.

Brick 7 narrowed MT-EV-5's missing term to a **derivation of the
constraint from base-set data**: why this `L`, why this prescribed
value. This brick runs that derivation attempt through the filters
the base set itself imposes, and prices exactly where it stops:

(i) **The invariance filter (decls 2–4).** The Poisson field is
blind to constant shifts of the source (`poissonField_add_const`),
so any constraint derived from field/base data must be invariant
under `g ↦ g + c`. Such an `L` factors through the contrast:
`L g = L (meanSub g)` (decl 2). The plain-sum constraint of
Brick 7 **fails** this filter — it moves under a shift the field
cannot see (decl 3, K-EV5-SUM-NOT-DERIVED). Edge contrasts
`g j − g i` pass it and are homogeneous (decl 4).

(ii) **Passing the filter does not derive the constraint
(decl 5, K-EV5-EDGE-CHOSEN).** Two edge-contrast constraints —
both const-invariant, homogeneous, linear, built from seat data —
force `t = 1`, band `13` and `t = 2`, band `25` at the Brick 6
seat. Which edge is still chosen.

(iii) **The most-derived candidate still splits (decls 6, 8).**
The background-contrast inner product
`L g = ∑ i, g i * meanSub background i` is built only from base
data, const-invariant (the contrast sums to zero), and
homogeneous. Prescribing the background's own value `L background`
forces `t = 7/22`, band `53/11` (decl 6) — a third band, neither
13 nor 25. And the prescribed value remains a free dial: every
value `v` is realized by some scale, with band `1 + 9v/11`
(decl 8, K-EV5-PRESCRIBED-VALUE-CHOSEN). Deriving the *form* of
`L` does not derive its *value*; value choice is band choice.

(iv) **Quadratic (energy-type) constraints leave sign free
(decl 7, K-EV5-SIGN-FREE).** The sum-of-squares constraint
`∑ (t • background²)² = ∑ (background²)²` admits both `t = 1`
(band `13`) and `t = −1` (band `−11`). An entropy/energy
normalization of this shape cannot select a band without an
additional sign principle, itself underived today.

**Fences:** MT-EV-5 narrowed, NOT closed. The missing term is now
sharper: a derivation of (a) which const-invariant homogeneous
form, (b) its prescribed value, and (c) a sign principle if the
form is quadratic — or a proof that base-set data (adjoint pair,
Gibbs/entropy structure) selects all three. Coupling `c^2` still
chosen. DN-1 grade (c); no MT-EV-1 instance; no prediction.
Duplicate check 2026-12-14: no const-invariance factorization,
edge-contrast constraint, background-contrast inner-product
constraint, or sign-ambiguity lemma in tree; Bricks 6–7 cited,
not re-proved.
Grade: T1 characterization/kill over T5 vocabulary.
-/

namespace ThetLogos

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Scaled quadratic band formula at the Brick 6 seat**
(decl 1, T1, reusable ground): the normalized band of the scaled
quadratic source `t • background^2` at edge `(1, 2)`, couplings
`(2, 1)`, is exactly `1 + 12 * t`. Extracted from Brick 7's
internal computation so constraint values can be priced against
bands directly. -/
theorem scaledQuadraticSeatFin3_band_eq (t : ℝ) :
    (⟨poissonField quadraticSeatFin3.w quadraticSeatFin3.hw
          quadraticSeatFin3.hw0 quadraticSeatFin3.hpos
          quadraticSeatFin3.background,
        poissonField quadraticSeatFin3.w quadraticSeatFin3.hw
          quadraticSeatFin3.hw0 quadraticSeatFin3.hpos
          (fun k => t * quadraticSeatFin3.background k ^ 2)⟩ :
        ResponseLawNonPoissonSeat (Fin 3)).normalizedBand 1 2 2 1
      = 1 + 12 * t := by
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

/-- **Const-invariant constraints factor through the contrast**
(decl 2, T1): if `L` is invariant under constant shifts of the
source — the invariance any field-derived constraint must have,
since the Poisson field is shift-blind — then `L g = L (meanSub g)`
for every source. The constraint can only ever see contrast
data. -/
theorem constraint_eq_meanSub_of_constInvariant
    (L : (V → ℝ) → ℝ)
    (hL : ∀ (g : V → ℝ) (c : ℝ), L (fun i => g i + c) = L g)
    (g : V → ℝ) :
    L g = L (meanSub g) := by
  have hdecomp : g = fun i => meanSub g i + meanVal g := by
    funext i
    simp only [meanSub]
    ring
  calc L g = L (fun i => meanSub g i + meanVal g) :=
        congrArg L hdecomp
    _ = L (meanSub g) := hL _ _

/-- **K-EV5-SUM-NOT-DERIVED** (decl 3, T1): the plain-sum
constraint of Brick 7 is not const-invariant at the Brick 6
seat: shifting the background by `1` leaves its Poisson field
unchanged but moves the sum from `4` to `7`. A constraint the
field cannot see the input of cannot be derived from field/base
data; Brick 7's `t = 1` from plain sum was chosen, not derived. -/
theorem sumConstraint_not_constInvariant_fin3 :
    poissonField quadraticSeatFin3.w quadraticSeatFin3.hw
        quadraticSeatFin3.hw0 quadraticSeatFin3.hpos
        (fun i => quadraticSeatFin3.background i + 1)
      = poissonField quadraticSeatFin3.w quadraticSeatFin3.hw
          quadraticSeatFin3.hw0 quadraticSeatFin3.hpos
          quadraticSeatFin3.background
    ∧ (∑ i, (quadraticSeatFin3.background i + 1)) = 7
    ∧ (∑ i, quadraticSeatFin3.background i) = 4 := by
  refine ⟨poissonField_add_const _ _ _ _ _ _, ?_, ?_⟩ <;>
    simp [quadraticSeatFin3, Fin.sum_univ_three] <;> norm_num

/-- **Edge contrasts pass the invariance filter** (decl 4, T1):
for any edge `(i, j)`, the contrast functional `g ↦ g j − g i`
is const-invariant and homogeneous — it is an admissible
constraint *form* by the base set's own filter. Decl 5 prices
what admissibility does not buy. -/
theorem edgeContrast_constInvariant_homogeneous
    (i j : V) (g : V → ℝ) (c t : ℝ) :
    ((g j + c) - (g i + c)) = g j - g i
    ∧ ((t * g j) - (t * g i)) = t * (g j - g i) := by
  constructor <;> ring

/-- **K-EV5-EDGE-CHOSEN** (decl 5, T1): at the Brick 6 seat, two
edge-contrast constraints — both const-invariant, homogeneous,
linear, seat-built — force different scales and bands: contrast
`(2, 1)` prescribed `8` forces the exhibited `t₁ = 1`, band `13`;
contrast `(1, 0)` prescribed `2` forces `t₂ = 2`, band `25`.
Passing the invariance filter does not derive which edge, or
which prescribed value. -/
theorem quadraticSeatFin3_edgeConstraint_disagreement :
    ∃ t₁ t₂ : ℝ, t₁ ≠ t₂
      ∧ (t₁ * quadraticSeatFin3.background 2 ^ 2
          - t₁ * quadraticSeatFin3.background 1 ^ 2) = 8
      ∧ (t₂ * quadraticSeatFin3.background 1 ^ 2
          - t₂ * quadraticSeatFin3.background 0 ^ 2) = 2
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
  refine ⟨1, 2, by norm_num, ?_, ?_, ?_, ?_⟩
  · simp [quadraticSeatFin3]; norm_num
  · simp [quadraticSeatFin3]
  · rw [scaledQuadraticSeatFin3_band_eq]; norm_num
  · rw [scaledQuadraticSeatFin3_band_eq]; norm_num

/-- **Background-contrast inner product forces a third band**
(decl 6, T1): the constraint `L g = ∑ i, g i * meanSub background i`
— built only from base data, const-invariant since the contrast
sums to zero, homogeneous — with prescribed value `L background`
forces `t = 7 / 22` and band `53 / 11` at the Brick 6 seat. The
most-derived candidate form, at its most natural prescribed
value, prints a band different from both Brick 7 bands: form
derivation and value derivation are separate debts. -/
theorem backgroundContrastInner_forces_band
    (t : ℝ)
    (h : (∑ i, (t * quadraticSeatFin3.background i ^ 2)
          * meanSub quadraticSeatFin3.background i)
        = ∑ i, quadraticSeatFin3.background i
            * meanSub quadraticSeatFin3.background i) :
    t = 7 / 22
    ∧ (⟨poissonField quadraticSeatFin3.w quadraticSeatFin3.hw
          quadraticSeatFin3.hw0 quadraticSeatFin3.hpos
          quadraticSeatFin3.background,
        poissonField quadraticSeatFin3.w quadraticSeatFin3.hw
          quadraticSeatFin3.hw0 quadraticSeatFin3.hpos
          (fun k => t * quadraticSeatFin3.background k ^ 2)⟩ :
        ResponseLawNonPoissonSeat (Fin 3)).normalizedBand 1 2 2 1
      = 53 / 11 := by
  have hsum : (∑ i, (t * quadraticSeatFin3.background i ^ 2)
        * meanSub quadraticSeatFin3.background i)
      = t * (44 / 3)
      ∧ (∑ i, quadraticSeatFin3.background i
            * meanSub quadraticSeatFin3.background i)
        = 14 / 3 := by
    constructor <;>
      simp [quadraticSeatFin3, Fin.sum_univ_three, meanSub,
        meanVal] <;> ring
  rw [hsum.1, hsum.2] at h
  have ht : t = 7 / 22 := by linarith
  refine ⟨ht, ?_⟩
  rw [scaledQuadraticSeatFin3_band_eq, ht]
  norm_num

/-- **K-EV5-SIGN-FREE** (decl 7, T1): the quadratic energy-type
constraint `∑ (t • background²)² = ∑ (background²)²` at the
Brick 6 seat admits both `t = 1` (band `13`) and `t = −1`
(band `−11`). A sum-of-squares / energy normalization cannot
select a band without an additional sign principle, which is
itself underived today. -/
theorem quadraticSeatFin3_energyConstraint_sign_free :
    ∃ t₁ t₂ : ℝ, t₁ ≠ t₂
      ∧ (∑ i, (t₁ * quadraticSeatFin3.background i ^ 2) ^ 2)
          = ∑ i, (quadraticSeatFin3.background i ^ 2) ^ 2
      ∧ (∑ i, (t₂ * quadraticSeatFin3.background i ^ 2) ^ 2)
          = ∑ i, (quadraticSeatFin3.background i ^ 2) ^ 2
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
        = -11 := by
  refine ⟨1, -1, by norm_num, ?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_three]
  · simp [quadraticSeatFin3, Fin.sum_univ_three]
  · rw [scaledQuadraticSeatFin3_band_eq]; norm_num
  · rw [scaledQuadraticSeatFin3_band_eq]; norm_num

/-- **K-EV5-PRESCRIBED-VALUE-CHOSEN** (decl 8, T1): even with
the derived form fixed — the background-contrast inner product
of decl 6 — every prescribed value `v` is realized by some
scale, and the band is `1 + 9 * v / 11`: choosing the prescribed
value *is* choosing the band, linearly. MT-EV-5's missing term
therefore includes a derivation of the prescribed value itself,
not only of the constraint form. -/
theorem backgroundContrastInner_any_value_band (v : ℝ) :
    ∃ t : ℝ,
      (∑ i, (t * quadraticSeatFin3.background i ^ 2)
          * meanSub quadraticSeatFin3.background i) = v
      ∧ (⟨poissonField quadraticSeatFin3.w quadraticSeatFin3.hw
            quadraticSeatFin3.hw0 quadraticSeatFin3.hpos
            quadraticSeatFin3.background,
          poissonField quadraticSeatFin3.w quadraticSeatFin3.hw
            quadraticSeatFin3.hw0 quadraticSeatFin3.hpos
            (fun k => t * quadraticSeatFin3.background k ^ 2)⟩ :
          ResponseLawNonPoissonSeat (Fin 3)).normalizedBand 1 2 2 1
        = 1 + 9 * v / 11 := by
  refine ⟨3 * v / 44, ?_, ?_⟩
  · simp [quadraticSeatFin3, Fin.sum_univ_three, meanSub, meanVal]
    ring
  · rw [scaledQuadraticSeatFin3_band_eq]
    ring

/-- **Ceiling card** (decl 9, definition, no theorem): a
field-derived constraint must be const-invariant and then sees
only contrast (decl 2); plain sum fails the filter
(K-EV5-SUM-NOT-DERIVED); edge contrasts pass it yet disagree
13 vs 25 (K-EV5-EDGE-CHOSEN); the background-contrast inner
product at its natural value forces a third band 53/11, and its
prescribed value is a free dial linearly equivalent to the band
(K-EV5-PRESCRIBED-VALUE-CHOSEN); quadratic energy constraints
leave sign free, 13 vs −11 (K-EV5-SIGN-FREE). MT-EV-5 narrowed,
NOT closed: missing term is now derivation of form + prescribed
value (+ sign principle if quadratic), and `c^2`, from base-set
data. DN-1 grade (c); no MT-EV-1; no prediction. NO CLAIM;
dials 1/4, move 0. -/
def ResponseLawConstraintDerivationCeiling : Prop := True

end ThetLogos
