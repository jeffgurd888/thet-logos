import Mathlib.Tactic
import ThetLogos.MixtureFamilyPin

/-!
# ConvexMixturePin — convex dial and clustering next-no

Ledger 284 census (ruler) 17,297/914. NO CLAIM, dials 1/4,
move 0. Replaces "the mixture's endpoints, convex dial, and
clustering are unpriced": mixture `1,0` is exactly the delta
family and `0,1` is exactly the trivial bundle inhabitant;
the convex dial `t•delta + (1-t)•trivial` keeps vacuum
normalization for every `t`, positivity on `[0,1]`, and
conditional NonGaussianity for `t ≠ 0`, `3t ≠ 1`. Clustering
in positive degrees is computed exactly and priced: it
would force the shifted second factor to converge to
`a • g 0`, not `g 0`. Kill at same volume: clustering plus
ordinary shifted convergence to `g 0`, on nonzero witnesses,
forces `a = 1` — and for `t ≠ 0` translation covariance
still fails, so no interior point of the dial is a bundle.
`InteractingOSMeasureStatement` /
`InteractingWightmanStatement` remain unproved. NOT a
continuum interacting QFT, NOT Yang–Mills, NOT Clay.
-/
namespace ThetLogos

/-- Endpoint: weight `1,0` is exactly the delta family. -/
theorem mixtureFamily_one_zero :
    mixtureFamily 1 0 = deltaFamily := by
  funext n
  ext F
  cases n with
  | zero =>
    rw [mixtureFamily_zero_apply, deltaFamily_apply]
    norm_num
  | succ n =>
    rw [mixtureFamily_succ_apply, deltaFamily_apply]
    norm_num

/-- Endpoint: weight `0,1` is exactly the trivial family. -/
theorem mixtureFamily_zero_one :
    mixtureFamily 0 1 = trivialFamily := by
  funext n
  ext F
  cases n with
  | zero =>
    rw [mixtureFamily_zero_apply, trivialFamily_zero_apply]
    norm_num
  | succ n =>
    rw [mixtureFamily_succ_apply, trivialFamily_succ_apply]
    norm_num

/-- The convex dial between trivial inhabitant and delta. -/
noncomputable def convexMixtureFamily (t : ℝ) :
    (n : ℕ) → SchwingerDist n :=
  mixtureFamily t (1 - t)

/-- Vacuum normalization at every point of the dial. -/
theorem convexMixtureFamily_vacuum (t : ℝ) (f : EucTest 0) :
    convexMixtureFamily t 0 f = f 0 :=
  mixtureFamily_vacuum_of_sum_one t (1 - t) (by ring) f

/-- Positive degrees on the dial see only the delta weight. -/
theorem convexMixtureFamily_succ_apply (t : ℝ) (n : ℕ)
    (F : EucTest (n + 1)) :
    convexMixtureFamily t (n + 1) F = (t : ℂ) * F 0 :=
  mixtureFamily_succ_apply t (1 - t) n F

/-- Positivity on the convex interval `[0,1]`. -/
theorem convexMixtureFamily_positive (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (k : ℕ) (ns : Fin k → ℕ)
    (F : (i : Fin k) → EucTest (ns i))
    (G : (i j : Fin k) → EucTest (ns i + ns j))
    (φ : ∀ i j, (Fin (ns i + ns j) × Fin 4 → ℝ) →
      (Fin (ns i) × Fin 4 → ℝ))
    (ψ : ∀ i j, (Fin (ns i + ns j) × Fin 4 → ℝ) →
      (Fin (ns j) × Fin 4 → ℝ))
    (hφ : ∀ i j, φ i j 0 = 0) (hψ : ∀ i j, ψ i j 0 = 0)
    (hG : ∀ i j (z : Fin (ns i + ns j) × Fin 4 → ℝ),
      G i j z = (starRingEnd ℂ) (F i (φ i j z))
        * F j (ψ i j z)) :
    ∃ s : ℝ, 0 ≤ s ∧
      (∑ i, ∑ j, convexMixtureFamily t (ns i + ns j) (G i j))
        = s :=
  mixtureFamily_positive_of_nonneg t (1 - t) ht0
    (by linarith) k ns F G φ ψ hφ hψ hG

/-- Conditional NonGaussianity on the dial away from
`t = 0` and `3t = 1`. -/
theorem convexMixtureFamily_nonGaussian_of_witness (t : ℝ)
    (ht : t ≠ 0) (ht3 : 3 * t ≠ 1)
    (f : EucTest 1) (F₂ : EucTest 2) (F₄ : EucTest 4)
    (h₂ : ∀ z, F₂ z = f (fun p => z ((0 : Fin 2), p.2))
        * f (fun p => z ((1 : Fin 2), p.2)))
    (h₄ : ∀ z, F₄ z = f (fun p => z ((0 : Fin 4), p.2))
        * f (fun p => z ((1 : Fin 4), p.2))
        * f (fun p => z ((2 : Fin 4), p.2))
        * f (fun p => z ((3 : Fin 4), p.2)))
    (hf : f 0 ≠ 0) :
    NonGaussian (convexMixtureFamily t) :=
  mixtureFamily_nonGaussian_of_witness t (1 - t) ht ht3
    f F₂ F₄ h₂ h₄ hf

/-- Exact clustering integrand for the mixture in positive
degrees: delta weight times first factor at zero times
second factor on the time-shifted zero tuple. -/
theorem mixtureFamily_clustering_apply_succ (a b : ℝ)
    (n m : ℕ) (f : EucTest (n + 1)) (g : EucTest (m + 1))
    (F : ℝ → EucTest ((n + 1) + (m + 1)))
    (hF : ∀ (T : ℝ) (z : Fin ((n + 1) + (m + 1)) × Fin 4 → ℝ),
      F T z = f (firstBlock z)
        * g (fun p => secondBlock z p
            + (if p.2 = 0 then T else 0))) (T : ℝ) :
    mixtureFamily a b ((n + 1) + (m + 1)) (F T)
      = (a : ℂ) * (f 0
          * g (fun p => if p.2 = 0 then T else 0)) := by
  have hpos : ∀ (t : ℕ) (H : EucTest t), t ≠ 0 →
      mixtureFamily a b t H = (a : ℂ) * H 0 := by
    intro t H ht
    cases t with
    | zero => exact absurd rfl ht
    | succ t => exact mixtureFamily_succ_apply a b t H
  rw [hpos _ _ (by omega)]
  congr 1
  have hf1 : firstBlock (0 : Fin ((n + 1) + (m + 1)) × Fin 4 → ℝ)
      = 0 := by
    funext p; simp [firstBlock]
  have hg1 : (fun p => secondBlock
        (0 : Fin ((n + 1) + (m + 1)) × Fin 4 → ℝ) p
        + (if p.2 = 0 then T else 0))
      = (fun p => if p.2 = 0 then T else 0) := by
    funext p; simp [secondBlock]
  rw [hF T 0, hf1, hg1]

/-- Clustering priced: in positive degrees it would force
the shifted second factor to converge to `a • g 0`. -/
theorem mixtureFamily_clustering_forces_succ (a b : ℝ)
    (ha : a ≠ 0) (n m : ℕ)
    (f : EucTest (n + 1)) (g : EucTest (m + 1))
    (F : ℝ → EucTest ((n + 1) + (m + 1)))
    (hF : ∀ (T : ℝ) (z : Fin ((n + 1) + (m + 1)) × Fin 4 → ℝ),
      F T z = f (firstBlock z)
        * g (fun p => secondBlock z p
            + (if p.2 = 0 then T else 0)))
    (hf : f 0 ≠ 0)
    (hcl : Filter.Tendsto
      (fun T : ℝ => mixtureFamily a b ((n + 1) + (m + 1)) (F T))
      Filter.atTop
      (nhds (mixtureFamily a b (n + 1) f
        * mixtureFamily a b (m + 1) g))) :
    Filter.Tendsto
      (fun T : ℝ => g (fun p => if p.2 = 0 then T else 0))
      Filter.atTop (nhds ((a : ℂ) * g 0)) := by
  rw [mixtureFamily_succ_apply, mixtureFamily_succ_apply] at hcl
  have h := hcl.const_mul ((a : ℂ) * f 0)⁻¹
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hne : (a : ℂ) * f 0 ≠ 0 := mul_ne_zero haC hf
  rw [show ((a : ℂ) * f 0)⁻¹ * ((a : ℂ) * f 0 * ((a : ℂ) * g 0))
      = (a : ℂ) * g 0 by field_simp] at h
  refine h.congr (fun T => ?_)
  rw [mixtureFamily_clustering_apply_succ a b n m f g F hF T]
  field_simp

/-- Kill: clustering plus ordinary shifted convergence to
`g 0`, on nonzero witnesses, forces the delta weight
`a = 1` — no interior mixture clusters that way. -/
theorem mixtureFamily_clustering_forces_a_eq_one (a b : ℝ)
    (ha : a ≠ 0) (n m : ℕ)
    (f : EucTest (n + 1)) (g : EucTest (m + 1))
    (F : ℝ → EucTest ((n + 1) + (m + 1)))
    (hF : ∀ (T : ℝ) (z : Fin ((n + 1) + (m + 1)) × Fin 4 → ℝ),
      F T z = f (firstBlock z)
        * g (fun p => secondBlock z p
            + (if p.2 = 0 then T else 0)))
    (hf : f 0 ≠ 0) (hg : g 0 ≠ 0)
    (hcl : Filter.Tendsto
      (fun T : ℝ => mixtureFamily a b ((n + 1) + (m + 1)) (F T))
      Filter.atTop
      (nhds (mixtureFamily a b (n + 1) f
        * mixtureFamily a b (m + 1) g)))
    (hshift : Filter.Tendsto
      (fun T : ℝ => g (fun p => if p.2 = 0 then T else 0))
      Filter.atTop (nhds (g 0))) :
    a = 1 := by
  have hforced :=
    mixtureFamily_clustering_forces_succ a b ha n m f g F hF hf hcl
  have heq : (a : ℂ) * g 0 = g 0 :=
    tendsto_nhds_unique hforced hshift
  have hzero : ((a : ℂ) - 1) * g 0 = 0 := by
    linear_combination heq
  rcases mul_eq_zero.mp hzero with h1 | h1
  · have : (a : ℂ) = 1 := sub_eq_zero.mp h1
    exact_mod_cast this
  · exact absurd h1 hg

/-- Kill: no interior point of the dial (`t ≠ 0`) is
translation covariant on a separating witness. -/
theorem convexMixtureFamily_not_translationCovariant_of_witness
    (t : ℝ) (ht : t ≠ 0) (n : ℕ)
    (s : Fin 4 → ℝ) (F F' : EucTest (n + 1))
    (hF : ∀ x, F' x = F (euclidMotion LinearMap.id s x))
    (hw : F (constTuple s) ≠ F 0) :
    convexMixtureFamily t (n + 1) F'
      ≠ convexMixtureFamily t (n + 1) F :=
  mixtureFamily_not_translationCovariant_of_witness
    t (1 - t) ht n s F F' hF hw

def ConvexMixtureCeiling : Prop := True
end ThetLogos
