import Mathlib.Tactic
import Mathlib.Data.Matrix.Basic

/-!
# Rigour Lane A/B — Principal bundle + connection forms seat
Separate file, NOT integrated, census unmoved. NO CLAIM, dials 1/4.
Mathlib audit: IsManifold/ContMDiff/LieGroup/vector bundles exist;
no PrincipalBundle interface found. This seat builds the neutral
interface data (projection, free transitive fiber action, transition
cocycle) and connection-form gauge algebra that a smooth construction
must satisfy. Smoothness is an explicit predicate field, never assumed
to prove itself. FRONTIER: smooth local trivializations as manifold
maps, θ=-(dg)g⁻¹ via MFDeriv, Lie-algebra-valued forms, F=dA+A∧A.
-/
namespace RigourAB

structure PrincipalBundleData (M G P : Type*) [Group G] where
  proj : P → M
  act : P → G → P
  act_one : ∀ p, act p 1 = p
  act_mul : ∀ p g h, act p (g * h) = act (act p g) h
  proj_act : ∀ p g, proj (act p g) = proj p
  free : ∀ p g, act p g = p → g = 1
  transitive : ∀ p q, proj p = proj q → ∃ g, act p g = q

variable {M G P : Type*} [Group G] (B : PrincipalBundleData M G P)

theorem PrincipalBundleData.act_injective (p : P) : Function.Injective (B.act p) := by
  intro g h hgh
  have h1 : B.act p (g * (g⁻¹ * h)) = B.act p g := by
    rw [← mul_assoc, mul_inv_cancel, one_mul, hgh]
  rw [B.act_mul] at h1
  have h2 := B.free _ _ h1
  exact eq_of_inv_mul_eq_one h2

theorem PrincipalBundleData.fiber_unique (p q : P) (h : B.proj p = B.proj q) :
    ∃! g, B.act p g = q := by
  obtain ⟨g, hg⟩ := B.transitive p q h
  exact ⟨g, hg, fun h hh => B.act_injective p (by rw [hh, hg])⟩

theorem PrincipalBundleData.orbit_eq_fiber (p : P) :
    {q | ∃ g, B.act p g = q} = {q | B.proj q = B.proj p} := by
  ext q; constructor
  · rintro ⟨g, rfl⟩; exact B.proj_act p g
  · intro h; exact B.transitive p q h.symm

/-- Transition cocycle data on charts `ι` over base `M`. -/
structure TransitionCocycle (ι M G : Type*) [Group G] where
  trans : ι → ι → M → G
  self : ∀ i x, trans i i x = 1
  cocycle : ∀ i j k x, trans i k x = trans j k x * trans i j x

theorem TransitionCocycle.trans_inv {ι : Type*} (T : TransitionCocycle ι M G) (i j : ι) (x : M) :
    T.trans j i x = (T.trans i j x)⁻¹ := by
  have h := T.cocycle i j i x
  rw [T.self] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem TransitionCocycle.trans_mul_inv {ι : Type*} (T : TransitionCocycle ι M G) (i j : ι) (x : M) :
    T.trans i j x * T.trans j i x = 1 := by
  rw [TransitionCocycle.trans_inv T i j x]; exact mul_inv_cancel _

/-- Smoothness-carrying bundle: smoothness predicates are data fields
(to be instantiated by ContMDiff in the smooth construction), and
no theorem below uses them to manufacture smoothness. -/
structure SmoothPrincipalBundleData (M G P : Type*) [Group G]
    (SmoothMap : (P → M) → Prop) (SmoothAct : (P → G → P) → Prop) where
  toData : PrincipalBundleData M G P
  proj_smooth : SmoothMap toData.proj
  act_smooth : SmoothAct toData.act

/-- Gauge transform of a matrix connection form:
`A^g = g A g⁻¹ + θ`, θ standing for `-(dg)g⁻¹`. -/
def gaugeTransform {n : ℕ} (A g ginv θ : M → Matrix (Fin n) (Fin n) ℝ)
    (x : M) : Matrix (Fin n) (Fin n) ℝ :=
  g x * A x * ginv x + θ x

theorem gaugeTransform_id {n : ℕ} (A : M → Matrix (Fin n) (Fin n) ℝ) (x : M) :
    gaugeTransform A (fun _ => 1) (fun _ => 1) (fun _ => 0) x = A x := by
  simp [gaugeTransform]

theorem gaugeTransform_comp {n : ℕ}
    (A g₁ g₁inv θ₁ g₂ g₂inv θ₂ : M → Matrix (Fin n) (Fin n) ℝ) (x : M) :
    gaugeTransform (gaugeTransform A g₁ g₁inv θ₁) g₂ g₂inv θ₂ x
      = gaugeTransform A (fun y => g₂ y * g₁ y) (fun y => g₁inv y * g₂inv y)
          (fun y => g₂ y * θ₁ y * g₂inv y + θ₂ y) x := by
  simp [gaugeTransform, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

/-- Curvature covariance seat: conjugation of curvature data composes
and identity gauge leaves it fixed (algebraic heart of F_{A^g}=gF_Ag⁻¹). -/
theorem curvature_conjugate_comp {n : ℕ}
    (F g₁ g₁inv g₂ g₂inv : Matrix (Fin n) (Fin n) ℝ) :
    g₂ * (g₁ * F * g₁inv) * g₂inv = (g₂ * g₁) * F * (g₁inv * g₂inv) := by
  simp [Matrix.mul_assoc]

theorem curvature_conjugate_id {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) :
    (1 : Matrix (Fin n) (Fin n) ℝ) * F * 1 = F := by simp

/-- Kill: gauge transform with nonzero θ is not mere conjugation;
the correction term is load-bearing. Witness n=1, A=0. -/
theorem gaugeTransform_not_conjugation :
    ∃ θ : Unit → Matrix (Fin 1) (Fin 1) ℝ,
      gaugeTransform (fun _ => 0) (fun _ => 1) (fun _ => 1) θ ()
        ≠ (1 : Matrix (Fin 1) (Fin 1) ℝ) * 0 * 1 := by
  exact ⟨fun _ => 1, by simp [gaugeTransform]⟩

/-- Kill: free+transitive does not give a section; bundle data alone
does not trivialize. (Statement priced: no section field exists in
PrincipalBundleData; a global section is extra data/obstruction.) -/
theorem section_is_extra_data :
    ∀ (s : M → P), (∀ x, B.proj (s x) = x) →
      ∀ x g, B.act (s x) g = s x → g = 1 :=
  fun s _ x g h => B.free _ _ h

end RigourAB
