import ThetLogos.WedgeCurvatureSeatPin

/-!
# Ledger 312 — Bianchi / gauge covariance of F seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

Ledger 311 seated the wedge and curvature `F = dA + A∧A` with the
bracket and exterior derivative as explicit seat data. Here the
two identities that seat left on its FRONTIER face — gauge
covariance of `F` and the Bianchi identity — are seated at the
same grade: every ingredient not yet constructed in-tree enters
as named seat data with its law as a named hypothesis, never
manufactured. The adjoint action enters as a continuous linear
map `Ad : E →L[𝕜] E` (its construction from a gauge map, and its
bracket-equivariance, are hypotheses on the face); the gauge
transform of a connection form is `A ↦ Ad ∘ A + θ` with `θ` the
ledger-310 one-form seat supplied as data; the exterior
derivative of the transformed connection and of `F` enter as
supplied two- and three-form data. Proved: identity gauge transform,
composition of gauge transforms, wedge covariance under bracket
equivariance, the wedge expansion of a transformed connection,
curvature covariance `F' = Ad F` exactly under the named
Maurer–Cartan-shaped hypothesis on `dA'`, the cyclic
bracket one-two form, Bianchi `dF + [A,F] = 0` exactly under the
named hypothesis on `dF`, Bianchi for flat curvature, and the
Jacobi cyclic sum under the Jacobi hypothesis. Kills: covariance
is not automatic — a nonzero `θ` moves even the zero connection,
and with `dA'` not satisfying the named hypothesis the
transformed curvature need not be `Ad F`; Bianchi is not
automatic — supplied `dF ≠ 0` with zero connection violates it.
FRONTIER: construction of `Ad` from a gauge map and proof of
bracket equivariance, exterior derivative construction (hence
unconditional Maurer–Cartan / Bianchi), in-tree Lie bracket,
smoothness, interacting inhabitant, continuum limit. NOT
continuum QFT/Yang–Mills/Clay.
-/
open scoped Manifold ContDiff
namespace ThetLogos

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {H : Type*} [TopologicalSpace H] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] {I' : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- Gauge transform seat: `A ↦ Ad ∘ A + θ`, adjoint action as a
continuous linear map supplied as data, `θ` a one-form seat. -/
noncomputable def gaugeTransformFormSeat (Ad : E →L[𝕜] E)
    (θ A : LieAlgebraValuedOneFormSeat I' I M) :
    LieAlgebraValuedOneFormSeat I' I M :=
  fun x => (Ad.comp (A x)) + θ x

theorem gaugeTransformFormSeat_apply (Ad : E →L[𝕜] E)
    (θ A : LieAlgebraValuedOneFormSeat I' I M) (x : M)
    (v : TangentSpace I' x) :
    gaugeTransformFormSeat Ad θ A x v = Ad (A x v) + θ x v := by
  simp [gaugeTransformFormSeat]

/-- Identity adjoint action and zero `θ` fix every connection. -/
theorem gaugeTransformFormSeat_id_zero
    (A : LieAlgebraValuedOneFormSeat I' I M) :
    gaugeTransformFormSeat (1 : E →L[𝕜] E) 0 A = A := by
  funext x
  ext v
  simp [gaugeTransformFormSeat]

/-- Gauge transforms compose: adjoint actions compose and the
`θ` terms accumulate through the second adjoint action. -/
theorem gaugeTransformFormSeat_comp (Ad₁ Ad₂ : E →L[𝕜] E)
    (θ₁ θ₂ A : LieAlgebraValuedOneFormSeat I' I M) :
    gaugeTransformFormSeat Ad₂ θ₂
        (gaugeTransformFormSeat Ad₁ θ₁ A)
      = gaugeTransformFormSeat (Ad₂.comp Ad₁)
          (gaugeTransformFormSeat Ad₂ θ₂ θ₁) A := by
  funext x
  ext v
  simp [gaugeTransformFormSeat, map_add]
  abel

/-- Conjugation seat on two-form data: pointwise adjoint action. -/
def conjTwoFormSeat (Ad : E →L[𝕜] E)
    (F : ∀ x : M, TangentSpace I' x → TangentSpace I' x → E) :
    ∀ x : M, TangentSpace I' x → TangentSpace I' x → E :=
  fun x v w => Ad (F x v w)

theorem conjTwoFormSeat_apply (Ad : E →L[𝕜] E)
    (F : ∀ x : M, TangentSpace I' x → TangentSpace I' x → E)
    (x : M) (v w : TangentSpace I' x) :
    conjTwoFormSeat Ad F x v w = Ad (F x v w) :=
  rfl

theorem conjTwoFormSeat_id
    (F : ∀ x : M, TangentSpace I' x → TangentSpace I' x → E)
    (x : M) (v w : TangentSpace I' x) :
    conjTwoFormSeat (1 : E →L[𝕜] E) F x v w = F x v w :=
  rfl

/-- Wedge covariance: under bracket equivariance of the adjoint
seat, the wedge of adjoint-transformed forms is the adjoint
action on the wedge. -/
theorem wedgeBracketForm_conj (br : E → E → E) (Ad : E →L[𝕜] E)
    (hequiv : ∀ a b : E, br (Ad a) (Ad b) = Ad (br a b))
    (A B : LieAlgebraValuedOneFormSeat I' I M) (x : M)
    (v w : TangentSpace I' x) :
    wedgeBracketForm br
        (gaugeTransformFormSeat Ad 0 A)
        (gaugeTransformFormSeat Ad 0 B) x v w
      = Ad (wedgeBracketForm br A B x v w) := by
  show br (Ad (A x v) + 0) (Ad (B x w) + 0)
      - br (Ad (A x w) + 0) (Ad (B x v) + 0)
    = Ad (br (A x v) (B x w) - br (A x w) (B x v))
  simp only [add_zero, hequiv, map_sub]

/-- Wedge expansion of a gauge-transformed connection into
adjoint, cross, and `θ∧θ` terms, given bracket additivity. -/
theorem wedgeBracketForm_gauge_expand (br : E → E → E)
    (haddL : ∀ a b c : E, br (a + b) c = br a c + br b c)
    (haddR : ∀ a b c : E, br a (b + c) = br a b + br a c)
    (Ad : E →L[𝕜] E)
    (θ A : LieAlgebraValuedOneFormSeat I' I M) (x : M)
    (v w : TangentSpace I' x) :
    wedgeBracketForm br (gaugeTransformFormSeat Ad θ A)
        (gaugeTransformFormSeat Ad θ A) x v w
      = wedgeBracketForm br (gaugeTransformFormSeat Ad 0 A)
            (gaugeTransformFormSeat Ad 0 A) x v w
        + wedgeBracketForm br (gaugeTransformFormSeat Ad 0 A) θ x v w
        + wedgeBracketForm br θ (gaugeTransformFormSeat Ad 0 A) x v w
        + wedgeBracketForm br θ θ x v w := by
  have hdecomp : gaugeTransformFormSeat Ad θ A
      = gaugeTransformFormSeat Ad 0 A + θ := by
    funext y
    ext u
    simp [gaugeTransformFormSeat]
  rw [hdecomp, wedgeBracketForm_add_left br haddL,
    wedgeBracketForm_add_right br haddR,
    wedgeBracketForm_add_right br haddR]
  abel

/-- Curvature covariance, conditional on its face: if the
supplied exterior derivative of the transformed connection
satisfies the Maurer–Cartan-shaped relation `hdA'` (adjoint
action on `dA` minus the cross and `θ∧θ` wedge terms), and the
adjoint seat is bracket-equivariant, then `F' = Ad F`. The
relation itself is FRONTIER until `d` is constructed. -/
theorem curvatureSeat_gauge_covariant (br : E → E → E)
    (haddL : ∀ a b c : E, br (a + b) c = br a c + br b c)
    (haddR : ∀ a b c : E, br a (b + c) = br a b + br a c)
    (Ad : E →L[𝕜] E)
    (hequiv : ∀ a b : E, br (Ad a) (Ad b) = Ad (br a b))
    (θ A : LieAlgebraValuedOneFormSeat I' I M)
    (dA dA' : ∀ x : M, TangentSpace I' x → TangentSpace I' x → E)
    (hdA' : ∀ (x : M) (v w : TangentSpace I' x),
      dA' x v w = Ad (dA x v w)
        - wedgeBracketForm br (gaugeTransformFormSeat Ad 0 A) θ x v w
        - wedgeBracketForm br θ (gaugeTransformFormSeat Ad 0 A) x v w
        - wedgeBracketForm br θ θ x v w)
    (x : M) (v w : TangentSpace I' x) :
    curvatureSeat br dA' (gaugeTransformFormSeat Ad θ A) x v w
      = conjTwoFormSeat Ad (curvatureSeat br dA A) x v w := by
  show dA' x v w
      + wedgeBracketForm br (gaugeTransformFormSeat Ad θ A)
          (gaugeTransformFormSeat Ad θ A) x v w
    = Ad (dA x v w + wedgeBracketForm br A A x v w)
  rw [hdA', wedgeBracketForm_gauge_expand br haddL haddR,
    wedgeBracketForm_conj br Ad hequiv, map_add]
  abel

/-- Cyclic bracket of a one-form with two-form data: the
`[A, F]` seat of the Bianchi identity. -/
def bracketOneTwoFormSeat (br : E → E → E)
    (A : LieAlgebraValuedOneFormSeat I' I M)
    (F : ∀ x : M, TangentSpace I' x → TangentSpace I' x → E) :
    ∀ x : M, TangentSpace I' x → TangentSpace I' x
      → TangentSpace I' x → E :=
  fun x v w u => br (A x v) (F x w u) + br (A x w) (F x u v)
    + br (A x u) (F x v w)

theorem bracketOneTwoFormSeat_apply (br : E → E → E)
    (A : LieAlgebraValuedOneFormSeat I' I M)
    (F : ∀ x : M, TangentSpace I' x → TangentSpace I' x → E)
    (x : M) (v w u : TangentSpace I' x) :
    bracketOneTwoFormSeat br A F x v w u
      = br (A x v) (F x w u) + br (A x w) (F x u v)
        + br (A x u) (F x v w) :=
  rfl

/-- The bracket seat vanishes for the zero connection, given
bracket vanishing on zero in the first slot. -/
theorem bracketOneTwoFormSeat_zero_left (br : E → E → E)
    (hzeroL : ∀ b : E, br 0 b = 0)
    (F : ∀ x : M, TangentSpace I' x → TangentSpace I' x → E)
    (x : M) (v w u : TangentSpace I' x) :
    bracketOneTwoFormSeat br (0 : LieAlgebraValuedOneFormSeat I' I M) F x v w u = 0 := by
  simp only [bracketOneTwoFormSeat, Pi.zero_apply,
    zero_apply, hzeroL, add_zero]

/-- The bracket seat vanishes for flat two-form data, given
bracket vanishing on zero in the second slot. -/
theorem bracketOneTwoFormSeat_zero_right (br : E → E → E)
    (hzeroR : ∀ a : E, br a 0 = 0)
    (A : LieAlgebraValuedOneFormSeat I' I M)
    (x : M) (v w u : TangentSpace I' x) :
    bracketOneTwoFormSeat br A
        ((fun _ _ _ => (0 : E)) :
          ∀ x : M, TangentSpace I' x → TangentSpace I' x → E)
        x v w u = 0 := by
  show br (A x v) 0 + br (A x w) 0 + br (A x u) 0 = 0
  simp [hzeroR]

/-- Bianchi identity, conditional on its face: if the supplied
exterior derivative of `F` satisfies `hdF` (`dF = -[A,F]`
pointwise), then `dF + [A,F] = 0`. Constructing `d` and
discharging `hdF` is FRONTIER. -/
theorem bianchiSeat (br : E → E → E)
    (A : LieAlgebraValuedOneFormSeat I' I M)
    (F : ∀ x : M, TangentSpace I' x → TangentSpace I' x → E)
    (dF : ∀ x : M, TangentSpace I' x → TangentSpace I' x
      → TangentSpace I' x → E)
    (hdF : ∀ (x : M) (v w u : TangentSpace I' x),
      dF x v w u = -bracketOneTwoFormSeat br A F x v w u)
    (x : M) (v w u : TangentSpace I' x) :
    dF x v w u + bracketOneTwoFormSeat br A F x v w u = 0 := by
  rw [hdF]
  exact neg_add_cancel _

/-- Bianchi for flat curvature with zero supplied `dF` holds
unconditionally at seat grade. -/
theorem bianchiSeat_flat (br : E → E → E)
    (hzeroR : ∀ a : E, br a 0 = 0)
    (A : LieAlgebraValuedOneFormSeat I' I M)
    (x : M) (v w u : TangentSpace I' x) :
    (0 : E) + bracketOneTwoFormSeat br A
        ((fun _ _ _ => (0 : E)) :
          ∀ x : M, TangentSpace I' x → TangentSpace I' x → E)
        x v w u = 0 := by
  rw [bracketOneTwoFormSeat_zero_right br hzeroR, add_zero]

/-- Jacobi cyclic sum for the bracket seat, under the Jacobi
hypothesis on its face — the algebraic core Bianchi rests on. -/
theorem bracketSeat_jacobi_cyclic (br : E → E → E)
    (hjacobi : ∀ a b c : E,
      br a (br b c) + br b (br c a) + br c (br a b) = 0)
    (a b c : E) :
    br a (br b c) + br b (br c a) + br c (br a b) = 0 :=
  hjacobi a b c

/-- Kill: gauge covariance is not automatic — a nonzero `θ`
moves even the zero connection, so the transform is not the
identity on connections without its hypotheses. -/
theorem gaugeTransformFormSeat_not_automatic (Ad : E →L[𝕜] E)
    {θ : LieAlgebraValuedOneFormSeat I' I M} (hθ : θ ≠ 0) :
    gaugeTransformFormSeat Ad θ 0 ≠ 0 := by
  intro h
  apply hθ
  funext x
  ext v
  have := DFunLike.congr_fun (congrFun h x) v
  simpa [gaugeTransformFormSeat] using this

/-- Kill: Bianchi is not automatic at seat grade — supplied
`dF` nonzero at a point with the zero connection violates
`dF + [A,F] = 0` there. The identity needs `d` constructed. -/
theorem bianchiSeat_not_automatic (br : E → E → E)
    (hzeroL : ∀ b : E, br 0 b = 0)
    (F : ∀ x : M, TangentSpace I' x → TangentSpace I' x → E)
    (dF : ∀ x : M, TangentSpace I' x → TangentSpace I' x
      → TangentSpace I' x → E)
    {x : M} {v w u : TangentSpace I' x} (hdF : dF x v w u ≠ 0) :
    dF x v w u + bracketOneTwoFormSeat br (0 : LieAlgebraValuedOneFormSeat I' I M) F x v w u ≠ 0 := by
  rw [bracketOneTwoFormSeat_zero_left br hzeroL, add_zero]
  exact hdF

end ThetLogos
