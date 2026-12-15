import Mathlib.Geometry.Manifold.Algebra.LieGroup
import ThetLogos.SmoothTrivializationSeatPin

/-!
# Ledger 308 — ContMDiff instantiation seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

Instantiates ledger 307's abstract `SmoothnessClass` with mathlib's
actual `ContMDiff` for maps from a manifold `M` into a Lie group `G`:
constants, pointwise multiplication and inversion are `ContMDiff`,
so smooth transition data, inverse/reverse transitions and cocycle
composites are genuinely `ContMDiff`, and constant transitions are
in the kernel of the smoothness obligation. Kills: ContMDiff at
order 0 is only continuity, and smoothness of a product does not
determine smoothness of a factor. FRONTIER: local trivializations as
manifold equivalences, θ = -(dg)g⁻¹ via MFDeriv, Lie-algebra-valued
forms, smooth curvature/Bianchi. NOT continuum QFT/Yang–Mills/Clay.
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
  {n : ℕ∞ω} [LieGroup I n G] {ι : Type*}

/-- Ledger 307's smoothness class, instantiated by mathlib `ContMDiff`. -/
def contMDiffSmoothnessClass : SmoothnessClass M G where
  Smooth f := ContMDiff I' I n f
  smooth_const c := contMDiff_const
  smooth_mul hf hg := hf.mul hg
  smooth_inv hf := hf.inv

theorem contMDiffSeat_smooth_iff {f : M → G} :
    (contMDiffSmoothnessClass (M := M) (G := G) (I := I) (I' := I') (n := n)).Smooth f
      ↔ ContMDiff I' I n f := Iff.rfl

theorem contMDiffSeat_const (c : G) :
    ContMDiff I' I n (fun _ : M => c) := contMDiff_const

theorem contMDiffSeat_mul {f g : M → G}
    (hf : ContMDiff I' I n f) (hg : ContMDiff I' I n g) :
    ContMDiff I' I n (fun x => f x * g x) := hf.mul hg

theorem contMDiffSeat_inv {f : M → G} (hf : ContMDiff I' I n f) :
    ContMDiff I' I n (fun x => (f x)⁻¹) := hf.inv

theorem contMDiffSeat_div {f g : M → G}
    (hf : ContMDiff I' I n f) (hg : ContMDiff I' I n g) :
    ContMDiff I' I n (fun x => f x / g x) := hf.div hg

theorem contMDiffSeat_trans
    (T : SmoothTransitionData
      (contMDiffSmoothnessClass (M := M) (G := G) (I := I) (I' := I') (n := n)) ι)
    (i j : ι) : ContMDiff I' I n (T.toCocycle.trans i j) :=
  T.smooth_trans i j

theorem contMDiffSeat_trans_inv
    (T : SmoothTransitionData
      (contMDiffSmoothnessClass (M := M) (G := G) (I := I) (I' := I') (n := n)) ι)
    (i j : ι) :
    ContMDiff I' I n (fun x => (T.toCocycle.trans i j x)⁻¹) :=
  (T.smooth_trans i j).inv

theorem contMDiffSeat_cocycle_composite
    (T : SmoothTransitionData
      (contMDiffSmoothnessClass (M := M) (G := G) (I := I) (I' := I') (n := n)) ι)
    (i j k : ι) :
    ContMDiff I' I n
      (fun x => T.toCocycle.trans j k x * T.toCocycle.trans i j x) :=
  (T.smooth_trans j k).mul (T.smooth_trans i j)

/-- Constant-kernel obligation: constant transition candidates are
automatically smooth, no hypothesis needed. -/
theorem contMDiffSeat_constant_kernel (c : G) :
    (contMDiffSmoothnessClass (M := M) (G := G) (I := I) (I' := I') (n := n)).Smooth
      (fun _ : M => c) := contMDiff_const

theorem contMDiffSeat_gauge_conjugate {A g : M → G}
    (hA : ContMDiff I' I n A) (hg : ContMDiff I' I n g) :
    ContMDiff I' I n (fun x => g x * A x * (g x)⁻¹) :=
  (hg.mul hA).mul hg.inv

theorem contMDiffSeat_of_le {m : ℕ∞ω} (hmn : m ≤ n) {f : M → G}
    (hf : ContMDiff I' I n f) : ContMDiff I' I m f := hf.of_le hmn

theorem contMDiffSeat_continuous {f : M → G}
    (hf : ContMDiff I' I n f) : Continuous f := hf.continuous

/-- Kill: order-zero ContMDiff is only continuity — the smoothness
obligation at n = 0 carries no differentiability content. -/
theorem contMDiffSeat_zero_is_continuity {f : M → G} :
    ContMDiff I' I 0 f ↔ Continuous f := contMDiff_zero_iff

/-- Kill: a smooth product does not determine a smooth factor; take
the second factor to cancel the first. Stated at the seat level:
for every f, f * f⁻¹ is the constant 1 map, hence smooth,
whatever f is. -/
theorem contMDiffSeat_product_not_determine_factor (f : M → G) :
    ContMDiff I' I n (fun x => f x * (f x)⁻¹) := by
  simp only [mul_inv_cancel]
  exact contMDiff_const

end ThetLogos
