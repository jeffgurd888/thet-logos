import ThetLogos.RightTranslationThetaLieAlgebraSeatPin

/-!
# Ledger 311 — Wedge / curvature seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

Ledger 310 seated θ_R as a Lie-algebra-valued one-form: at each
base point a continuous linear map from the base tangent space
into `E`, the tangent space at the identity. Here the wedge of
two such forms is seated, and with it the curvature seat
`F = dA + A∧A`. The bracket on `E` is not yet in-tree as a Lie
algebra structure (ledger 310 FRONTIER), so it enters as explicit
seat data `br : E → E → E`, and every law used — skew-symmetry,
additivity, homogeneity, vanishing on zero — is a named
hypothesis on its face, never manufactured. The exterior
derivative likewise enters as supplied data `dA`; smoothness of
forms and of `F` is not constructed. Proved: the wedge is
antisymmetric in its tangent arguments, vanishes on the diagonal,
for a single form is twice the bracket of its values, is additive
and homogeneous in each form and linear in the first tangent
argument, and vanishes when either form is zero. The curvature
seat is antisymmetric when `dA` is, and zero for zero data.
Kills: wedge against the zero form is zero for a nonzero form —
vanishing wedge does not imply a vanishing form; and flat
curvature does not imply a zero connection — `dA` cancelling
`A∧A` gives `F = 0` with `A ≠ 0`. FRONTIER: bracket on
`TangentSpace I 1` as in-tree Lie algebra structure, exterior
derivative construction, smoothness of forms/curvature, Bianchi
identity, gauge covariance of `F`, interacting inhabitant,
continuum limit. NOT continuum QFT/Yang–Mills/Clay.
-/
open scoped Manifold ContDiff
namespace ThetLogos

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {H : Type*} [TopologicalSpace H] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] {I' : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- Wedge of two Lie-algebra-valued one-forms, with the bracket
supplied as explicit seat data `br`: at each point an
antisymmetrised bracket of values, a two-form seat. -/
def wedgeBracketForm (br : E → E → E)
    (A B : LieAlgebraValuedOneFormSeat I' I M) :
    ∀ x : M, TangentSpace I' x → TangentSpace I' x → E :=
  fun x v w => br (A x v) (B x w) - br (A x w) (B x v)

theorem wedgeBracketForm_apply (br : E → E → E)
    (A B : LieAlgebraValuedOneFormSeat I' I M) (x : M)
    (v w : TangentSpace I' x) :
    wedgeBracketForm br A B x v w
      = br (A x v) (B x w) - br (A x w) (B x v) :=
  rfl

/-- The wedge is antisymmetric in its tangent arguments, given
skew-symmetry of the bracket seat. -/
theorem wedgeBracketForm_antisymm (br : E → E → E)
    (hskew : ∀ a b : E, br a b = -br b a)
    (A B : LieAlgebraValuedOneFormSeat I' I M) (x : M)
    (v w : TangentSpace I' x) :
    wedgeBracketForm br A B x w v
      = -wedgeBracketForm br A B x v w := by
  show br (A x w) (B x v) - br (A x v) (B x w)
      = -(br (A x v) (B x w) - br (A x w) (B x v))
  rw [hskew (A x w) (B x v), hskew (A x v) (B x w)]
  abel

/-- The wedge vanishes on the diagonal, with no bracket law
needed: the two terms are identical. -/
theorem wedgeBracketForm_diag (br : E → E → E)
    (A B : LieAlgebraValuedOneFormSeat I' I M) (x : M)
    (v : TangentSpace I' x) :
    wedgeBracketForm br A B x v v = 0 :=
  sub_self _

/-- Wedge of a form with itself is twice the bracket of its
values, given skew-symmetry: `A∧A` does not vanish for
Lie-algebra-valued forms. -/
theorem wedgeBracketForm_self (br : E → E → E)
    (hskew : ∀ a b : E, br a b = -br b a)
    (A : LieAlgebraValuedOneFormSeat I' I M) (x : M)
    (v w : TangentSpace I' x) :
    wedgeBracketForm br A A x v w
      = br (A x v) (A x w) + br (A x v) (A x w) := by
  show br (A x v) (A x w) - br (A x w) (A x v)
      = br (A x v) (A x w) + br (A x v) (A x w)
  rw [hskew (A x w) (A x v)]
  abel

theorem wedgeBracketForm_add_left (br : E → E → E)
    (haddL : ∀ a b c : E, br (a + b) c = br a c + br b c)
    (A B C : LieAlgebraValuedOneFormSeat I' I M) (x : M)
    (v w : TangentSpace I' x) :
    wedgeBracketForm br (A + B) C x v w
      = wedgeBracketForm br A C x v w
        + wedgeBracketForm br B C x v w := by
  show br ((A + B) x v) (C x w) - br ((A + B) x w) (C x v)
      = (br (A x v) (C x w) - br (A x w) (C x v))
        + (br (B x v) (C x w) - br (B x w) (C x v))
  simp only [Pi.add_apply, add_apply, haddL]
  abel

theorem wedgeBracketForm_add_right (br : E → E → E)
    (haddR : ∀ a b c : E, br a (b + c) = br a b + br a c)
    (A B C : LieAlgebraValuedOneFormSeat I' I M) (x : M)
    (v w : TangentSpace I' x) :
    wedgeBracketForm br A (B + C) x v w
      = wedgeBracketForm br A B x v w
        + wedgeBracketForm br A C x v w := by
  show br (A x v) ((B + C) x w) - br (A x w) ((B + C) x v)
      = (br (A x v) (B x w) - br (A x w) (B x v))
        + (br (A x v) (C x w) - br (A x w) (C x v))
  simp only [Pi.add_apply, add_apply, haddR]
  abel

theorem wedgeBracketForm_smul_left (br : E → E → E)
    (hsmulL : ∀ (c : 𝕜) (a b : E), br (c • a) b = c • br a b)
    (c : 𝕜) (A B : LieAlgebraValuedOneFormSeat I' I M) (x : M)
    (v w : TangentSpace I' x) :
    wedgeBracketForm br (c • A) B x v w
      = c • wedgeBracketForm br A B x v w := by
  show br ((c • A) x v) (B x w) - br ((c • A) x w) (B x v)
      = c • (br (A x v) (B x w) - br (A x w) (B x v))
  simp only [Pi.smul_apply, smul_apply, hsmulL, smul_sub]

theorem wedgeBracketForm_zero_left (br : E → E → E)
    (hzeroL : ∀ b : E, br 0 b = 0)
    (B : LieAlgebraValuedOneFormSeat I' I M) (x : M)
    (v w : TangentSpace I' x) :
    wedgeBracketForm br 0 B x v w = 0 := by
  show br ((0 : LieAlgebraValuedOneFormSeat I' I M) x v) (B x w)
      - br ((0 : LieAlgebraValuedOneFormSeat I' I M) x w) (B x v) = 0
  simp [hzeroL]

theorem wedgeBracketForm_zero_right (br : E → E → E)
    (hzeroR : ∀ a : E, br a 0 = 0)
    (A : LieAlgebraValuedOneFormSeat I' I M) (x : M)
    (v w : TangentSpace I' x) :
    wedgeBracketForm br A 0 x v w = 0 := by
  show br (A x v) ((0 : LieAlgebraValuedOneFormSeat I' I M) x w)
      - br (A x w) ((0 : LieAlgebraValuedOneFormSeat I' I M) x v) = 0
  simp [hzeroR]

/-- The wedge is additive in its first tangent argument, given
additivity of the bracket seat in each slot. -/
theorem wedgeBracketForm_add_fst (br : E → E → E)
    (haddL : ∀ a b c : E, br (a + b) c = br a c + br b c)
    (haddR : ∀ a b c : E, br a (b + c) = br a b + br a c)
    (A B : LieAlgebraValuedOneFormSeat I' I M) (x : M)
    (v w u : TangentSpace I' x) :
    wedgeBracketForm br A B x (v + w) u
      = wedgeBracketForm br A B x v u
        + wedgeBracketForm br A B x w u := by
  show br (A x (v + w)) (B x u) - br (A x u) (B x (v + w))
      = (br (A x v) (B x u) - br (A x u) (B x v))
        + (br (A x w) (B x u) - br (A x u) (B x w))
  simp only [map_add, haddL, haddR]
  abel

theorem wedgeBracketForm_smul_fst (br : E → E → E)
    (hsmulL : ∀ (c : 𝕜) (a b : E), br (c • a) b = c • br a b)
    (hsmulR : ∀ (c : 𝕜) (a b : E), br a (c • b) = c • br a b)
    (c : 𝕜) (A B : LieAlgebraValuedOneFormSeat I' I M) (x : M)
    (v w : TangentSpace I' x) :
    wedgeBracketForm br A B x (c • v) w
      = c • wedgeBracketForm br A B x v w := by
  show br (A x (c • v)) (B x w) - br (A x w) (B x (c • v))
      = c • (br (A x v) (B x w) - br (A x w) (B x v))
  simp only [map_smul, hsmulL, hsmulR, smul_sub]

/-- Curvature seat `F = dA + A∧A`: the exterior derivative enters
as supplied two-form data `dA`, the wedge term is constructed. -/
def curvatureSeat (br : E → E → E)
    (dA : ∀ x : M, TangentSpace I' x → TangentSpace I' x → E)
    (A : LieAlgebraValuedOneFormSeat I' I M) :
    ∀ x : M, TangentSpace I' x → TangentSpace I' x → E :=
  fun x v w => dA x v w + wedgeBracketForm br A A x v w

theorem curvatureSeat_apply (br : E → E → E)
    (dA : ∀ x : M, TangentSpace I' x → TangentSpace I' x → E)
    (A : LieAlgebraValuedOneFormSeat I' I M) (x : M)
    (v w : TangentSpace I' x) :
    curvatureSeat br dA A x v w
      = dA x v w + wedgeBracketForm br A A x v w :=
  rfl

/-- Curvature is antisymmetric in its tangent arguments when the
supplied exterior derivative is and the bracket seat is skew. -/
theorem curvatureSeat_antisymm (br : E → E → E)
    (hskew : ∀ a b : E, br a b = -br b a)
    (dA : ∀ x : M, TangentSpace I' x → TangentSpace I' x → E)
    (hdA : ∀ (x : M) (v w : TangentSpace I' x),
      dA x w v = -dA x v w)
    (A : LieAlgebraValuedOneFormSeat I' I M) (x : M)
    (v w : TangentSpace I' x) :
    curvatureSeat br dA A x w v = -curvatureSeat br dA A x v w := by
  show dA x w v + wedgeBracketForm br A A x w v
      = -(dA x v w + wedgeBracketForm br A A x v w)
  rw [hdA, wedgeBracketForm_antisymm br hskew]
  abel

theorem curvatureSeat_zero (br : E → E → E)
    (hzeroL : ∀ b : E, br 0 b = 0) (x : M)
    (v w : TangentSpace I' x) :
    curvatureSeat br
        ((fun _ _ _ => (0 : E)) :
          ∀ x : M, TangentSpace I' x → TangentSpace I' x → E)
        (0 : LieAlgebraValuedOneFormSeat I' I M) x v w = 0 := by
  show (0 : E) + wedgeBracketForm br 0 0 x v w = 0
  rw [wedgeBracketForm_zero_left br hzeroL, add_zero]

/-- Kill: vanishing wedge does not imply a vanishing form —
wedging a nonzero form against the zero form is zero. -/
theorem wedgeBracketForm_not_determine_form (br : E → E → E)
    (hzeroR : ∀ a : E, br a 0 = 0)
    {A : LieAlgebraValuedOneFormSeat I' I M} (hA : A ≠ 0) :
    (∀ (x : M) (v w : TangentSpace I' x),
      wedgeBracketForm br A 0 x v w = 0) ∧ A ≠ 0 :=
  ⟨fun x v w => wedgeBracketForm_zero_right br hzeroR A x v w, hA⟩

/-- Kill: flat curvature does not imply a zero connection — with
`dA` cancelling `A∧A` the curvature seat is zero while the
connection form is not. -/
theorem curvatureSeat_flat_not_zero_connection (br : E → E → E)
    {A : LieAlgebraValuedOneFormSeat I' I M} (hA : A ≠ 0) :
    (∀ (x : M) (v w : TangentSpace I' x),
      curvatureSeat br
        (fun x v w => -wedgeBracketForm br A A x v w) A x v w = 0)
      ∧ A ≠ 0 := by
  refine ⟨fun x v w => ?_, hA⟩
  show -wedgeBracketForm br A A x v w
      + wedgeBracketForm br A A x v w = 0
  exact neg_add_cancel _

end ThetLogos
