import Mathlib.Tactic
import Mathlib.Analysis.Complex.Circle
import ThetLogos.InteractingBundleInhabitantPin

/-!
# ContinuumGaugeGroupPin — the pointwise gauge seat

Ledger 290 census (ruler) 17,371/920. NO CLAIM, dials 1/4,
moved 0. Plain logical name for the final concept: the
*continuum gauge group* of a group `G` over four-dimensional
spacetime is the pointwise group of gauge transformations
`(Fin 4 → ℝ) → G`. This pin prices that seat exactly:
pointwise identity, multiplication, inverse and associativity;
evaluation at a spacetime point and constant (global)
transformations are homomorphisms; constants embed injectively
but, when `G` is nontrivial, do not exhaust the local group.
For `G = Circle` the group acts on a charged field by pointwise
phase multiplication, preserving pointwise norm, with inverse
recovering the field. Kills at same volume: the Circle seat is
abelian, so it is not a nonabelian Yang–Mills gauge group; no
connection, curvature, covariant derivative, smoothness,
continuum limit, interacting bundle or mass gap is constructed.
NOT continuum QFT, NOT Yang–Mills, NOT Clay.
-/
namespace ThetLogos

/-- Continuum gauge transformations of `G` over 4D spacetime,
with the pointwise group structure. -/
abbrev ContinuumGaugeGroup (G : Type*) [Group G] : Type _ :=
  (Fin 4 → ℝ) → G

/-- A constant, or global, gauge transformation. -/
def constantGaugeTransformation {G : Type*} [Group G]
    (g : G) : ContinuumGaugeGroup G :=
  fun _ => g

/-- Pointwise phase action of a Circle gauge transformation on
a charged field. -/
def gaugeTransformChargedField
    (u : ContinuumGaugeGroup Circle)
    (φ : (Fin 4 → ℝ) → ℂ) : (Fin 4 → ℝ) → ℂ :=
  fun x => (u x : ℂ) * φ x

theorem continuumGaugeGroup_one_apply
    {G : Type*} [Group G] (x : Fin 4 → ℝ) :
    (1 : ContinuumGaugeGroup G) x = 1 :=
  rfl

theorem continuumGaugeGroup_mul_apply
    {G : Type*} [Group G] (u v : ContinuumGaugeGroup G)
    (x : Fin 4 → ℝ) :
    (u * v) x = u x * v x :=
  rfl

theorem continuumGaugeGroup_inv_apply
    {G : Type*} [Group G] (u : ContinuumGaugeGroup G)
    (x : Fin 4 → ℝ) :
    u⁻¹ x = (u x)⁻¹ :=
  rfl

theorem continuumGaugeGroup_mul_assoc
    {G : Type*} [Group G]
    (u v w : ContinuumGaugeGroup G) :
    (u * v) * w = u * (v * w) :=
  mul_assoc u v w

theorem continuumGaugeGroup_inv_mul_cancel
    {G : Type*} [Group G] (u : ContinuumGaugeGroup G) :
    u⁻¹ * u = 1 :=
  inv_mul_cancel u

/-- Evaluation at one spacetime point is a homomorphism:
local gauge data restricts to ordinary group data. -/
theorem continuumGaugeGroup_eval_mul
    {G : Type*} [Group G] (u v : ContinuumGaugeGroup G)
    (x : Fin 4 → ℝ) :
    (u * v) x = u x * v x :=
  rfl

theorem constantGaugeTransformation_apply
    {G : Type*} [Group G] (g : G) (x : Fin 4 → ℝ) :
    constantGaugeTransformation g x = g :=
  rfl

/-- Global transformations multiply as the underlying group. -/
theorem constantGaugeTransformation_mul
    {G : Type*} [Group G] (g h : G) :
    constantGaugeTransformation (g * h)
      = constantGaugeTransformation g
        * constantGaugeTransformation h :=
  rfl

/-- Distinct global transformations stay distinct locally. -/
theorem constantGaugeTransformation_injective
    {G : Type*} [Group G] :
    Function.Injective
      (constantGaugeTransformation :
        G → ContinuumGaugeGroup G) := by
  intro g h hgh
  exact congrFun hgh 0

/-- Kill: global does not exhaust local. If `a ≠ 1`, the
transformation equal to `a` at the origin and `1` elsewhere is
not constant. -/
theorem continuumGaugeGroup_exists_nonconstant
    {G : Type*} [Group G] {a : G} (ha : a ≠ 1) :
    ∃ u : ContinuumGaugeGroup G,
      ∀ g : G, u ≠ constantGaugeTransformation g := by
  refine ⟨fun x => if x = 0 then a else 1, fun g hg => ?_⟩
  have h0 := congrFun hg 0
  have h1 := congrFun hg (fun _ => 1)
  simp only [constantGaugeTransformation] at h0 h1
  have hne : (fun _ : Fin 4 => (1 : ℝ)) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp at this
  rw [ite_eq_right hne] at h1
  simp at h0
  exact ha (h0.trans h1.symm)

theorem gaugeTransformChargedField_one
    (φ : (Fin 4 → ℝ) → ℂ) :
    gaugeTransformChargedField 1 φ = φ := by
  funext x
  simp [gaugeTransformChargedField]

/-- Successive gauge transformations compose by pointwise
multiplication, in the same order. -/
theorem gaugeTransformChargedField_mul
    (u v : ContinuumGaugeGroup Circle)
    (φ : (Fin 4 → ℝ) → ℂ) :
    gaugeTransformChargedField u
        (gaugeTransformChargedField v φ)
      = gaugeTransformChargedField (u * v) φ := by
  funext x
  simp [gaugeTransformChargedField, mul_assoc]

/-- The inverse transformation recovers the original field. -/
theorem gaugeTransformChargedField_inv_cancel
    (u : ContinuumGaugeGroup Circle)
    (φ : (Fin 4 → ℝ) → ℂ) :
    gaugeTransformChargedField u⁻¹
        (gaugeTransformChargedField u φ) = φ := by
  rw [gaugeTransformChargedField_mul, inv_mul_cancel,
    gaugeTransformChargedField_one]

/-- Gauge transformation preserves the charged field's
pointwise norm. -/
theorem norm_gaugeTransformChargedField
    (u : ContinuumGaugeGroup Circle)
    (φ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) :
    ‖gaugeTransformChargedField u φ x‖ = ‖φ x‖ := by
  simp [gaugeTransformChargedField, Circle.norm_coe]

/-- Kill: the Circle continuum gauge group is abelian. This
seat alone is therefore not nonabelian Yang–Mills data. -/
theorem continuumCircleGaugeGroup_comm
    (u v : ContinuumGaugeGroup Circle) :
    u * v = v * u := by
  funext x
  exact mul_comm (u x) (v x)

def ContinuumGaugeGroupCeiling : Prop := True
end ThetLogos
