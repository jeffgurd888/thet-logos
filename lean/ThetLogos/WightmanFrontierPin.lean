import Mathlib.Tactic
import ThetLogos.WightmanRepin

/-!
# WightmanFrontierPin — Wightman frontier next-no seat

Ledger 278 census 17,248/908. NO CLAIM, dials 1/4, move 0.
Replaces "no Wightman frontier" at seat grade only: the
re-pinned bundle's coordinate machinery is assembled and
checked — Lorentz maps contain identity and close under
composition, the identity Poincaré motion acts trivially,
point reversal is an involution (Hermiticity is consistent),
spacelike separation is symmetric in the two points
(locality's hypothesis is two-sided), every bundle is
translation invariant, and positivity has its diagonal
(one-state norm) form. Kill at same volume: scaling by 2
is NOT Lorentz, so covariance is not covariance under all
linear maps. No bundle inhabitant is constructed or claimed;
`InteractingWightmanStatement` remains unproved, nontriviality
(`NonGaussian`) remains a separate clause, and this is NOT
a continuum interacting QFT, NOT Yang–Mills, NOT the Clay
mass gap.
-/
namespace ThetLogos

/-- Identity is Lorentz: the covariance group is nonempty. -/
theorem isLorentz_id : IsLorentz LinearMap.id := by
  intro x y
  simp

/-- Lorentz maps close under composition: covariance under
two motions is covariance under their composite. -/
theorem isLorentz_comp {Λ₁ Λ₂ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)}
    (h₁ : IsLorentz Λ₁) (h₂ : IsLorentz Λ₂) :
    IsLorentz (Λ₁.comp Λ₂) := by
  intro x y
  simp only [LinearMap.comp_apply]
  rw [h₁, h₂]

/-- The identity Poincaré motion (Λ = id, a = 0) fixes every
point tuple: covariance at the identity is vacuous, as it
must be. -/
theorem minkMotion_id_zero {n : ℕ} (x : Fin n × Fin 4 → ℝ) :
    minkMotion LinearMap.id 0 x = x := by
  funext p
  simp [minkMotion]

/-- Point reversal is an involution: applying Hermiticity's
coordinate reversal twice returns the original tuple. -/
theorem revPoints_revPoints {n : ℕ} (x : Fin n × Fin 4 → ℝ) :
    revPoints (revPoints x) = x := by
  funext p
  simp [revPoints]

/-- Spacelike separation is symmetric: the locality
hypothesis for the pair (i, j) is the hypothesis for (j, i),
since the Minkowski square of the difference is unchanged
under negation. -/
theorem spacelikeSeparatedAt_symm {n : ℕ} {F : MinkTest n}
    {i j : Fin n} (h : SpacelikeSeparatedAt F i j) :
    SpacelikeSeparatedAt F j i := by
  intro x hFx
  have h' := h x hFx
  have heq : minkowskiInner (fun c => x (j, c) - x (i, c))
        (fun c => x (j, c) - x (i, c))
      = minkowskiInner (fun c => x (i, c) - x (j, c))
        (fun c => x (i, c) - x (j, c)) := by
    simp only [minkowskiInner]
    ring
  rw [heq]
  exact h'

/-- Every Wightman bundle is translation invariant: the
Λ = id case of Poincaré covariance, stated on its own —
the Wightman functions see only relative positions. -/
theorem wightmanBundle_translationInvariant (B : WightmanBundle)
    (n : ℕ) (a : Fin 4 → ℝ) (F F' : MinkTest n)
    (hF : ∀ x, F' x = F (minkMotion LinearMap.id a x)) :
    B.W n F' = B.W n F :=
  B.poincareCovariant n LinearMap.id isLorentz_id a F F' hF

/-- Positivity, diagonal form: for one test function, the
paired value `W (n+n) G` (G factoring as reversed-conjugate
times itself) is a nonnegative real — the one-state norm
squared of the reconstruction. -/
theorem wightmanBundle_positivity_diagonal (B : WightmanBundle)
    (n : ℕ) (F : MinkTest n) (G : MinkTest (n + n))
    (hG : ∀ z : Fin (n + n) × Fin 4 → ℝ,
      G z = (starRingEnd ℂ) (F (revPoints (firstBlock z)))
        * F (secondBlock z)) :
    ∃ r : ℝ, 0 ≤ r ∧ B.W (n + n) G = r := by
  obtain ⟨r, hr, hsum⟩ := B.positive 1 (fun _ => n) (fun _ => F)
    (fun _ _ => G) (fun _ _ z => hG z)
  refine ⟨r, hr, ?_⟩
  simpa using hsum

/-- Kill: scaling by 2 is not Lorentz — it multiplies the
Minkowski square of the time axis by 4. Covariance is
covariance under the Lorentz group, not under all linear
maps; no dilation invariance is smuggled in. -/
theorem not_isLorentz_two_smul_id :
    ¬ IsLorentz ((2 : ℝ) • LinearMap.id) := by
  intro h
  have h' := h (fun c => if c = 0 then 1 else 0)
    (fun c => if c = 0 then 1 else 0)
  simp [minkowskiInner] at h'
  norm_num at h'

def WightmanFrontierCeiling : Prop := True
end ThetLogos
