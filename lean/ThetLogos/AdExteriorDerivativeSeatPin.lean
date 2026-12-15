import ThetLogos.BianchiGaugeCovarianceSeatPin

/-!
# Ledger 313 — Ad construction / exterior derivative seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

Ledger 312 seated gauge covariance and Bianchi conditional on two
unconstructed ingredients named on its face: the adjoint action
`Ad` (supplied as a continuous linear map) and the exterior
derivative `d` (supplied as form data). This brick constructs the
first and seats the second honestly. Conjugation
`conjMap a x = a * x * a⁻¹` on the Lie group is a smooth bijection
with inverse `conjMap a⁻¹`, conjugations compose as
`conjMap a ∘ conjMap b = conjMap (a * b)`, and
`AdSeat a := mfderiv I I (conjMap a) 1` is therefore a constructed
continuous linear map on the Lie algebra seat `E`, not supplied
data: `AdSeat 1` is the identity, `AdSeat (a * b)` is the composite
`AdSeat a ∘ AdSeat b`, and `AdSeat a⁻¹` inverts `AdSeat a`. Ledger
312's gauge transform at `AdSeat 1` with zero `θ` fixes every
connection. The exterior derivative is seated as a structure
`ExteriorDerivativeSeat` whose fields are exactly the laws used
downstream — additivity of `d` on one- and two-form data and
`d ∘ d = 0` — with a constructed zero seat inhabiting it; from
those fields alone, `d` of curvature `F = dA + A∧A` reduces to
`d (A∧A)`, the `d²A` term dying by the seat law. Kills: the seat
laws do not determine `d` — a seat with nonzero `dOne` differs from
the constructed zero seat while both satisfy additivity and
`d ∘ d = 0`; conjugation by a noncentral element is not the
identity. FRONTIER: bracket-equivariance of the constructed
`AdSeat` (needs the in-tree Lie bracket), a constructed exterior
derivative on smooth forms (hence unconditional Maurer–Cartan /
Bianchi), smoothness of forms, interacting inhabitant, continuum
limit. NOT continuum QFT/Yang–Mills/Clay.
-/
open scoped Manifold ContDiff
namespace ThetLogos

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {H : Type*} [TopologicalSpace H] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] {I' : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G]
  {n : ℕ∞ω} [LieGroup I n G]

/-- Conjugation on the Lie group: `conjMap a x = a * x * a⁻¹`. -/
def conjMap (a : G) : G → G :=
  fun x => a * x * a⁻¹

theorem conjMap_apply (a x : G) :
    conjMap a x = a * x * a⁻¹ :=
  rfl

theorem conjMap_one_eq_id :
    conjMap (1 : G) = id := by
  funext x
  simp [conjMap]

theorem conjMap_comp (a b : G) :
    conjMap a ∘ conjMap b = conjMap (a * b) := by
  funext x
  simp only [Function.comp_apply, conjMap, mul_inv_rev]
  group

theorem conjMap_inv_apply (a x : G) :
    conjMap a⁻¹ (conjMap a x) = x := by
  have h := congrFun (conjMap_comp a⁻¹ a) x
  simpa [conjMap_one_eq_id] using h

theorem conjMap_bijective (a : G) :
    Function.Bijective (conjMap a) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨conjMap a⁻¹, conjMap_inv_apply a,
      fun x => by
        have h := congrFun (conjMap_comp a a⁻¹) x
        simpa [conjMap_one_eq_id] using h⟩

/-- Conjugation is smooth: left multiplication composed with right
multiplication, both smooth on a Lie group. -/
theorem conjMap_contMDiff (a : G) :
    ContMDiff I I n (conjMap a) := by
  have h : conjMap a = (a * ·) ∘ (· * a⁻¹) := by
    funext x
    simp [conjMap, mul_assoc]
  rw [h]
  exact contMDiff_mul_left.comp contMDiff_mul_right

/-- The adjoint action, constructed: derivative of conjugation at
the identity, a continuous linear map on the Lie algebra seat.
Ledger 312 supplied this as data; here it is built. -/
noncomputable def AdSeat (I : ModelWithCorners 𝕜 E H) (a : G) : E →L[𝕜] E :=
  mfderiv I I (conjMap a) 1

theorem AdSeat_one_apply (v : E) :
    AdSeat I (1 : G) v = v := by
  show mfderiv I I (conjMap (1 : G)) 1 v = v
  rw [conjMap_one_eq_id, mfderiv_id]
  rfl

/-- The constructed adjoint action is a homomorphism: `AdSeat` of a
product is the composite, by the chain rule and `conjMap_comp`. -/
theorem AdSeat_mul_apply (hn : n ≠ 0) (a b : G) (v : E) :
    AdSeat I (a * b) v = AdSeat I a (AdSeat I b v) := by
  have hg : MDifferentiableAt I I (conjMap a) (conjMap b 1) :=
    (conjMap_contMDiff a).mdifferentiableAt hn
  have hf : MDifferentiableAt I I (conjMap b) 1 :=
    (conjMap_contMDiff b).mdifferentiableAt hn
  have h := mfderiv_comp (1 : G) hg hf
  rw [conjMap_comp] at h
  have hb1 : conjMap b (1 : G) = 1 := by simp [conjMap]
  rw [hb1] at h
  exact DFunLike.congr_fun h v

/-- The constructed adjoint action is invertible, with inverse
`AdSeat a⁻¹`. -/
theorem AdSeat_inv_apply (hn : n ≠ 0) (a : G) (v : E) :
    AdSeat I a⁻¹ (AdSeat I a v) = v := by
  rw [← AdSeat_mul_apply hn, inv_mul_cancel, AdSeat_one_apply]

/-- Ledger 312's gauge transform instantiated at the constructed
adjoint action: at the identity gauge map with zero `θ` it fixes
every connection — no supplied `Ad` data remains in this case. -/
theorem gaugeTransformFormSeat_AdSeat_one
    (A : LieAlgebraValuedOneFormSeat I' I M) :
    gaugeTransformFormSeat (AdSeat I (1 : G)) 0 A = A := by
  funext x
  ext v
  simp [gaugeTransformFormSeat, AdSeat_one_apply]

/-- Kill: conjugation by a noncentral element is not the identity —
the constructed `AdSeat` genuinely comes from a moving map. -/
theorem conjMap_ne_id {a x : G} (h : a * x ≠ x * a) :
    conjMap a ≠ id := by
  intro hid
  apply h
  have hx := congrFun hid x
  simp only [conjMap, id] at hx
  have := congrArg (· * a) hx
  simpa [mul_assoc] using this

/-- Two-form seat data, as in ledgers 311–312. -/
abbrev TwoFormSeat (I' : ModelWithCorners 𝕜 E' H')
    (I : ModelWithCorners 𝕜 E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H' M] :=
  ∀ x : M, TangentSpace I' x → TangentSpace I' x → E

/-- Three-form seat data, as in ledger 312. -/
abbrev ThreeFormSeat (I' : ModelWithCorners 𝕜 E' H')
    (I : ModelWithCorners 𝕜 E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H' M] :=
  ∀ x : M, TangentSpace I' x → TangentSpace I' x
    → TangentSpace I' x → E

/-- Exterior derivative seat: `d` on one- and two-form data with
exactly the laws used downstream on its face — additivity and
`d ∘ d = 0`. A constructed `d` on smooth forms is FRONTIER; this
structure names what any such construction must supply. -/
structure ExteriorDerivativeSeat where
  dOne : LieAlgebraValuedOneFormSeat I' I M → TwoFormSeat I' I M
  dTwo : TwoFormSeat I' I M → ThreeFormSeat I' I M
  dOne_add : ∀ A B, dOne (A + B) = dOne A + dOne B
  dTwo_add : ∀ F G, dTwo (F + G) = dTwo F + dTwo G
  d_d : ∀ A, dTwo (dOne A) = 0

/-- The zero exterior derivative seat, constructed: the structure
is inhabited, so its laws are consistent. -/
def zeroExteriorDerivativeSeat :
    ExteriorDerivativeSeat (I' := I') (I := I) (M := M) where
  dOne := fun _ => 0
  dTwo := fun _ => 0
  dOne_add := fun _ _ => by simp
  dTwo_add := fun _ _ => by simp
  d_d := fun _ => rfl

theorem ExteriorDerivativeSeat.dOne_zero
    (d : ExteriorDerivativeSeat (I' := I') (I := I) (M := M)) :
    d.dOne 0 = 0 := by
  have h := d.dOne_add 0 0
  simp only [add_zero] at h
  exact add_left_cancel (a := d.dOne 0) (by simpa using h.symm)

theorem ExteriorDerivativeSeat.dTwo_zero
    (d : ExteriorDerivativeSeat (I' := I') (I := I) (M := M)) :
    d.dTwo 0 = 0 := by
  have h := d.dTwo_add 0 0
  simp only [add_zero] at h
  exact add_left_cancel (a := d.dTwo 0) (by simpa using h.symm)

/-- From the seat laws alone, `d` of curvature `F = dA + A∧A`
reduces to `d (A∧A)`: the `d²A` term dies by `d ∘ d = 0`. This is
the algebraic step Bianchi rests on, at seat grade. -/
theorem ExteriorDerivativeSeat.dTwo_curvatureSeat
    (d : ExteriorDerivativeSeat (I' := I') (I := I) (M := M))
    (br : E → E → E) (A : LieAlgebraValuedOneFormSeat I' I M) :
    d.dTwo (curvatureSeat br (d.dOne A) A)
      = d.dTwo (wedgeBracketForm br A A) := by
  have hdecomp : curvatureSeat br (d.dOne A) A
      = d.dOne A + wedgeBracketForm br A A := by
    funext x v w
    simp [curvatureSeat, Pi.add_apply]
  rw [hdecomp, d.dTwo_add, d.d_d, zero_add]

/-- Kill: the seat laws do not determine `d` — any seat with
nonzero `dOne` differs from the constructed zero seat, though both
satisfy additivity and `d ∘ d = 0`. Constructing the real `d`
needs smooth forms, not just its laws. -/
theorem ExteriorDerivativeSeat.not_determine
    (d : ExteriorDerivativeSeat (I' := I') (I := I) (M := M))
    {A : LieAlgebraValuedOneFormSeat I' I M} (hA : d.dOne A ≠ 0) :
    d ≠ zeroExteriorDerivativeSeat := by
  intro h
  apply hA
  rw [h]
  rfl

end ThetLogos
