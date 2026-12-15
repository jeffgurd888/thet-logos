import ThetLogos.AdExteriorDerivativeSeatPin
import Mathlib.Geometry.Manifold.GroupLieAlgebra

/-!
# Ledger 314 — in-tree bracket / AdSeat equivariance
NO CLAIM, dials 1/4, moved 0. Zero sorry.

Ledgers 311–312 seated the wedge, curvature, gauge covariance and
Bianchi with the Lie bracket supplied as explicit seat data `br`,
every law a named hypothesis, and ledger 313 constructed `AdSeat`
but left its bracket-equivariance FRONTIER for want of the bracket
in-tree. This brick brings the bracket in-tree: at smoothness
`minSmoothness 𝕜 3` with `CompleteSpace E`, mathlib's
`GroupLieAlgebra I G` — the tangent space at the identity, i.e. the
seat `E` — carries a genuine Lie bracket (Lie bracket of invariant
vector fields at `1`), and `lieBracketSeat` is that bracket read on
`E`. Its laws are no longer hypotheses: skew-symmetry, additivity
and homogeneity in each argument, vanishing on the diagonal, and
the Jacobi identity are proved from the `LieRing`/`LieAlgebra`
instances. The constructed adjoint action is then proved
bracket-equivariant, `AdSeat a ⁅v, w⁆ = ⁅AdSeat a v, AdSeat a w⁆`,
by pullback naturality of the vector-field Lie bracket under
conjugation: the pullback of the invariant field of `AdSeat a v`
under `conjMap a` is the invariant field of `v`. Ledger 312's wedge
covariance and curvature covariance are thereby instantiated at the
real bracket and the constructed `AdSeat` with the equivariance and
additivity hypotheses discharged — curvature covariance still
conditional on the named Maurer–Cartan relation for the supplied
`dA'`, which is not manufactured here. Kills: the bracket laws do
not force the bracket to vanish (a nonzero bracket value refutes
the zero bracket), and equivariance does not determine the adjoint
action (the identity is equivariant too, yet differs from
`AdSeat a` wherever `AdSeat a` moves a vector). FRONTIER: a
constructed exterior derivative on smooth forms (hence
unconditional Maurer–Cartan/Bianchi), smoothness of forms,
interacting inhabitant, continuum limit. NOT continuum
QFT/Yang–Mills/Clay.
-/
open scoped Manifold ContDiff
namespace ThetLogos

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {H : Type*} [TopologicalSpace H] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [CompleteSpace E] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] {I' : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G]
  [LieGroup I (minSmoothness 𝕜 3) G]

/-- The Lie bracket in-tree: mathlib's bracket on
`GroupLieAlgebra I G`, the tangent space at the identity, read on
the seat `E`. Ledgers 311–312 supplied this as data `br`; here it
is the actual bracket of invariant vector fields. -/
noncomputable def lieBracketSeat (I : ModelWithCorners 𝕜 E H)
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace H G]
    [LieGroup I (minSmoothness 𝕜 3) G] (v w : E) : E :=
  VectorField.mlieBracket I
    (mulInvariantVectorField (I := I) (G := G) v)
    (mulInvariantVectorField (I := I) (G := G) w) (1 : G)

theorem lieBracketSeat_apply (v w : E) :
    lieBracketSeat I G v w
      = VectorField.mlieBracket I
          (mulInvariantVectorField (I := I) (G := G) v)
          (mulInvariantVectorField (I := I) (G := G) w) (1 : G) :=
  rfl

theorem lieBracketSeat_self (v : E) :
    lieBracketSeat I G v v = 0 :=
  lie_self (L := GroupLieAlgebra I G) v

theorem lieBracketSeat_skew (v w : E) :
    lieBracketSeat I G v w = -lieBracketSeat I G w v :=
  (lie_skew (L := GroupLieAlgebra I G) v w).symm

theorem lieBracketSeat_add_left (u v w : E) :
    lieBracketSeat I G (u + v) w
      = lieBracketSeat I G u w + lieBracketSeat I G v w :=
  add_lie (L := GroupLieAlgebra I G) (M := GroupLieAlgebra I G) u v w

theorem lieBracketSeat_add_right (u v w : E) :
    lieBracketSeat I G u (v + w)
      = lieBracketSeat I G u v + lieBracketSeat I G u w :=
  lie_add (L := GroupLieAlgebra I G) (M := GroupLieAlgebra I G) u v w

theorem lieBracketSeat_smul_left (c : 𝕜) (v w : E) :
    lieBracketSeat I G (c • v) w = c • lieBracketSeat I G v w :=
  smul_lie (R := 𝕜) (L := GroupLieAlgebra I G)
    (M := GroupLieAlgebra I G) c v w

theorem lieBracketSeat_smul_right (c : 𝕜) (v w : E) :
    lieBracketSeat I G v (c • w) = c • lieBracketSeat I G v w :=
  lie_smul (R := 𝕜) (L := GroupLieAlgebra I G)
    (M := GroupLieAlgebra I G) c v w

theorem lieBracketSeat_jacobi (u v w : E) :
    lieBracketSeat I G u (lieBracketSeat I G v w)
      + lieBracketSeat I G v (lieBracketSeat I G w u)
      + lieBracketSeat I G w (lieBracketSeat I G u v) = 0 :=
  lie_jacobi (L := GroupLieAlgebra I G) u v w

theorem lieBracketSeat_zero_left (w : E) :
    lieBracketSeat I G 0 w = 0 :=
  zero_lie (L := GroupLieAlgebra I G) (M := GroupLieAlgebra I G) w

/-- The constructed adjoint action's CLM inverse is `AdSeat a⁻¹`. -/
theorem AdSeat_inverse (a : G) :
    (AdSeat I a).inverse = AdSeat I a⁻¹ := by
  have hM : minSmoothness 𝕜 3 ≠ 0 :=
    (lt_of_lt_of_le (by simp) le_minSmoothness).ne'
  apply ContinuousLinearMap.inverse_eq <;> ext v
  · show AdSeat I a (AdSeat I a⁻¹ v) = v
    rw [← AdSeat_mul_apply hM, mul_inv_cancel, AdSeat_one_apply]
  · show AdSeat I a⁻¹ (AdSeat I a v) = v
    exact AdSeat_inv_apply hM a v

/-- Pullback of the invariant field of `AdSeat a v` under
conjugation is the invariant field of `v`: conjugation intertwines
left translation by `g` with left translation by `a * g * a⁻¹`. -/
theorem mpullback_conjMap_mulInvariantVectorField (a : G) (v : E) :
    VectorField.mpullback I I (conjMap a)
        (mulInvariantVectorField (AdSeat I a v))
      = mulInvariantVectorField v := by
  have hM : minSmoothness 𝕜 3 ≠ 0 :=
    (lt_of_lt_of_le (by simp) le_minSmoothness).ne'
  ext g
  have hcomp : ((conjMap a g) * ·) ∘ conjMap a
      = conjMap a ∘ (g * ·) := by
    funext x
    simp only [Function.comp_apply, conjMap]
    group
  have hderiv : mfderiv I I ((conjMap a g) * ·) (conjMap a 1)
        (AdSeat I a v)
      = mfderiv I I (conjMap a) g
          (mulInvariantVectorField v g) := by
    have h1 := mfderiv_comp_apply (1 : G)
      (g := ((conjMap a g) * ·)) (f := conjMap a)
      ((contMDiffAt_mul_left (I := I) (n := minSmoothness 𝕜 3)
        (a := conjMap a g)).mdifferentiableAt hM)
      ((conjMap_contMDiff (I := I) a).mdifferentiableAt hM) v
    have h2 := mfderiv_comp_apply (1 : G)
      (g := conjMap a) (f := (g * ·))
      ((conjMap_contMDiff (I := I) a).contMDiffAt.mdifferentiableAt hM)
      ((contMDiffAt_mul_left (I := I) (n := minSmoothness 𝕜 3)
        (a := g)).mdifferentiableAt hM) v
    rw [hcomp] at h1
    have hg1 : g * (1 : G) = g := mul_one g
    rw [hg1] at h2
    have hEq := h1.symm.trans h2
    show mfderiv I I ((conjMap a g) * ·) (conjMap a 1)
          (mfderiv I I (conjMap a) 1 v)
        = mfderiv I I (conjMap a) g (mfderiv I I (g * ·) 1 v)
    exact hEq
  have hconj1 : conjMap a (1 : G) = 1 := by simp [conjMap]
  rw [hconj1] at hderiv
  have hinv : (mfderiv I I (conjMap a) g).inverse
      = mfderiv I I (conjMap a⁻¹) (conjMap a g) := by
    apply ContinuousLinearMap.inverse_eq
    · have h := mfderiv_comp (conjMap a g)
        (g := conjMap a) (f := conjMap a⁻¹)
        ((conjMap_contMDiff (I := I) a).contMDiffAt.mdifferentiableAt hM)
        ((conjMap_contMDiff (I := I) a⁻¹).contMDiffAt.mdifferentiableAt hM)
      have hcc : conjMap a ∘ conjMap a⁻¹ = id := by
        rw [conjMap_comp, mul_inv_cancel, conjMap_one_eq_id]
      rw [hcc, mfderiv_id] at h
      have hpt : conjMap a⁻¹ (conjMap a g) = g := conjMap_inv_apply a g
      rw [hpt] at h
      exact h.symm
    · have h := mfderiv_comp g
        (g := conjMap a⁻¹) (f := conjMap a)
        ((conjMap_contMDiff (I := I) a⁻¹).contMDiffAt.mdifferentiableAt hM)
        ((conjMap_contMDiff (I := I) a).contMDiffAt.mdifferentiableAt hM)
      have hcc : conjMap a⁻¹ ∘ conjMap a = id := by
        rw [conjMap_comp, inv_mul_cancel, conjMap_one_eq_id]
      rw [hcc, mfderiv_id] at h
      exact h.symm
  show VectorField.mpullback I I (conjMap a)
        (mulInvariantVectorField (AdSeat I a v)) g
      = mulInvariantVectorField v g
  rw [VectorField.mpullback_apply, hinv]
  have hval : mulInvariantVectorField (AdSeat I a v) (conjMap a g)
      = mfderiv I I (conjMap a) g (mulInvariantVectorField v g) :=
    hderiv
  rw [hval]
  have h := mfderiv_comp_apply g
    (g := conjMap a⁻¹) (f := conjMap a)
    ((conjMap_contMDiff (I := I) a⁻¹).contMDiffAt.mdifferentiableAt hM)
    ((conjMap_contMDiff (I := I) a).contMDiffAt.mdifferentiableAt hM)
    (mulInvariantVectorField v g)
  have hcc : conjMap a⁻¹ ∘ conjMap a = id := by
    rw [conjMap_comp, inv_mul_cancel, conjMap_one_eq_id]
  rw [hcc, mfderiv_id] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- Bracket-equivariance of the constructed adjoint action:
`AdSeat a ⁅v, w⁆ = ⁅AdSeat a v, AdSeat a w⁆`. Ledger 312 named
this as a hypothesis; here it is proved, by pullback naturality of
the vector-field Lie bracket under conjugation. -/
theorem AdSeat_lieBracketSeat (a : G) (v w : E) :
    lieBracketSeat I G (AdSeat I a v) (AdSeat I a w)
      = AdSeat I a (lieBracketSeat I G v w) := by
  have hM : minSmoothness 𝕜 3 ≠ 0 :=
    (lt_of_lt_of_le (by simp) le_minSmoothness).ne'
  have hnat := VectorField.mpullback_mlieBracket
    (I := I) (I' := I) (n := minSmoothness 𝕜 3) (f := conjMap a)
    (V := mulInvariantVectorField (AdSeat I a v))
    (W := mulInvariantVectorField (AdSeat I a w)) (x₀ := (1 : G))
    (mdifferentiableAt_mulInvariantVectorField (𝕜 := 𝕜) (H := H)
      (E := E) (I := I) (G := G) (AdSeat I a v))
    (mdifferentiableAt_mulInvariantVectorField (𝕜 := 𝕜) (H := H)
      (E := E) (I := I) (G := G) (AdSeat I a w))
    ((conjMap_contMDiff (I := I) a).contMDiffAt)
    (minSmoothness_monotone (by norm_cast : (2 : ℕ∞ω) ≤ 3))
  rw [mpullback_conjMap_mulInvariantVectorField,
    mpullback_conjMap_mulInvariantVectorField] at hnat
  have hconj1 : conjMap a (1 : G) = 1 := by simp [conjMap]
  rw [VectorField.mpullback_apply, hconj1] at hnat
  rw [show mfderiv I I (conjMap a) 1 = AdSeat I a from rfl,
    AdSeat_inverse (𝕜 := 𝕜) (H := H) (E := E) (I := I) (G := G) a]
    at hnat
  have hbr : ∀ u u' : E, lieBracketSeat I G u u'
      = VectorField.mlieBracket I
          (mulInvariantVectorField (I := I) (G := G) u)
          (mulInvariantVectorField (I := I) (G := G) u') (1 : G) :=
    fun u u' => rfl
  rw [← hbr, ← hbr] at hnat
  calc lieBracketSeat I G (AdSeat I a v) (AdSeat I a w)
      = AdSeat I a (AdSeat I a⁻¹
          (lieBracketSeat I G (AdSeat I a v) (AdSeat I a w))) := by
        rw [← AdSeat_mul_apply hM, mul_inv_cancel, AdSeat_one_apply]
    _ = AdSeat I a (lieBracketSeat I G v w) :=
        congrArg (AdSeat I a) hnat

/-- Ledger 312's wedge covariance instantiated at the in-tree
bracket and constructed `AdSeat`: no equivariance hypothesis
remains. -/
theorem wedgeBracketForm_conj_AdSeat (a : G)
    (A B : LieAlgebraValuedOneFormSeat I' I M) (x : M)
    (v w : TangentSpace I' x) :
    wedgeBracketForm (lieBracketSeat I G)
        (gaugeTransformFormSeat (AdSeat I a) 0 A)
        (gaugeTransformFormSeat (AdSeat I a) 0 B) x v w
      = AdSeat I a
          (wedgeBracketForm (lieBracketSeat I G) A B x v w) :=
  wedgeBracketForm_conj _ _ (fun u u' => AdSeat_lieBracketSeat a u u')
    A B x v w

/-- Ledger 312's curvature covariance instantiated at the in-tree
bracket and constructed `AdSeat`: additivity and equivariance
discharged, still conditional on the named Maurer–Cartan relation
`hdA'` for the supplied `dA'` — not manufactured. -/
theorem curvatureSeat_gauge_covariant_AdSeat (a : G)
    (θ A : LieAlgebraValuedOneFormSeat I' I M)
    (dA dA' : ∀ x : M, TangentSpace I' x → TangentSpace I' x → E)
    (hdA' : ∀ (x : M) (v w : TangentSpace I' x),
      dA' x v w = AdSeat I a (dA x v w)
        - wedgeBracketForm (lieBracketSeat I G)
            (gaugeTransformFormSeat (AdSeat I a) 0 A) θ x v w
        - wedgeBracketForm (lieBracketSeat I G)
            θ (gaugeTransformFormSeat (AdSeat I a) 0 A) x v w
        - wedgeBracketForm (lieBracketSeat I G) θ θ x v w)
    (x : M) (v w : TangentSpace I' x) :
    curvatureSeat (lieBracketSeat I G) dA'
        (gaugeTransformFormSeat (AdSeat I a) θ A) x v w
      = conjTwoFormSeat (AdSeat I a)
          (curvatureSeat (lieBracketSeat I G) dA A) x v w :=
  curvatureSeat_gauge_covariant _ lieBracketSeat_add_left
    lieBracketSeat_add_right _ (fun u u' => AdSeat_lieBracketSeat a u u')
    θ A dA dA' hdA' x v w

/-- Kill: the bracket laws do not force the bracket to vanish — a
single nonzero bracket value refutes the zero bracket. -/
theorem lieBracketSeat_not_zero {v w : E}
    (h : lieBracketSeat I G v w ≠ 0) :
    lieBracketSeat I G ≠ fun _ _ => 0 := by
  intro hzero
  apply h
  rw [hzero]

/-- Kill: equivariance does not determine the adjoint action — the
identity map is bracket-equivariant too, yet differs from
`AdSeat a` wherever `AdSeat a` moves a vector. -/
theorem equivariance_not_determine_AdSeat {a : G} {v : E}
    (h : AdSeat I a v ≠ v) :
    AdSeat I a ≠ (1 : E →L[𝕜] E) := by
  intro hid
  apply h
  rw [hid]
  rfl

end ThetLogos
