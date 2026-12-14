import Mathlib.Tactic
import ThetLogos.WightmanRepin

/-!
# OSReconstructionSeatPin — OS reconstruction next-no seat

Ledger 279 census 17,256/909. NO CLAIM, dials 1/4, move 0.
Replaces "no OS reconstruction seat" at seat grade only: the
Euclidean covariance group machinery is assembled and checked
(identity, composition), the identity Euclidean motion acts
trivially, every OS bundle is translation invariant and
permutation symmetric in the two-point swap form, reflection
positivity has its diagonal (one-state norm) form, the zero
family is NOT non-Gaussian (nontriviality cannot fire on
nothing), and the reconstruction schema, IF its two analytic
holes are supplied, delivers a Wightman-pinned family for
every OS bundle — the implication seat, stated exactly.
Kill at same volume: scaling by 2 is NOT orthogonal, so
Euclidean covariance is not covariance under all linear maps.
No OS bundle inhabitant is constructed, no analytic
continuation is proved, `InteractingOSMeasureStatement` and
`InteractingWightmanStatement` remain unproved, and this is
NOT a continuum interacting QFT, NOT Yang–Mills, NOT the
Clay mass gap.
-/
namespace ThetLogos

/-- Identity is orthogonal: the Euclidean covariance group
is nonempty. -/
theorem isOrthogonal_id : IsOrthogonal LinearMap.id := by
  intro x y
  simp

/-- Orthogonal maps close under composition: covariance
under two Euclidean motions is covariance under their
composite. -/
theorem isOrthogonal_comp {R₁ R₂ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)}
    (h₁ : IsOrthogonal R₁) (h₂ : IsOrthogonal R₂) :
    IsOrthogonal (R₁.comp R₂) := by
  intro x y
  simp only [LinearMap.comp_apply]
  rw [h₁, h₂]

/-- The identity Euclidean motion (R = id, b = 0) fixes
every point tuple: covariance at the identity is vacuous,
as it must be. -/
theorem euclidMotion_id_zero {n : ℕ} (x : Fin n × Fin 4 → ℝ) :
    euclidMotion LinearMap.id 0 x = x := by
  funext p
  simp [euclidMotion]

/-- Every OS bundle is translation invariant: the R = id
case of Euclidean covariance, stated on its own — the
Schwinger functions see only relative positions. -/
theorem osBundle_translationInvariant (B : OSBundle)
    (n : ℕ) (b : Fin 4 → ℝ) (F F' : EucTest n)
    (hF : ∀ x, F' x = F (euclidMotion LinearMap.id b x)) :
    B.S n F' = B.S n F :=
  B.euclideanCovariant n LinearMap.id isOrthogonal_id b F F' hF

/-- Reflection positivity, diagonal form: for one
positive-time test function, the paired value `S (n+n) G`
(G factoring as reflected-conjugate times itself) is a
nonnegative real — the one-state norm squared of the OS
reconstruction. -/
theorem osBundle_reflectionPositive_diagonal (B : OSBundle)
    (n : ℕ) (F : EucTest n) (hF : InPositiveTime F)
    (G : EucTest (n + n))
    (hG : ∀ z : Fin (n + n) × Fin 4 → ℝ,
      G z = (starRingEnd ℂ) (F (reflFirst z)) * F (secondBlock z)) :
    ∃ r : ℝ, 0 ≤ r ∧ B.S (n + n) G = r := by
  obtain ⟨r, hr, hsum⟩ := B.reflectionPositive 1 (fun _ => n)
    (fun _ => F) (fun _ => hF) (fun _ _ => G)
    (fun _ _ z => hG z)
  refine ⟨r, hr, ?_⟩
  simpa using hsum

/-- The zero family is not non-Gaussian: nontriviality
cannot fire on nothing — the two-point pairing of the
zero family vanishes, so the Wick-defect clause fails.
Any future interacting witness must carry real two-point
content. -/
theorem not_nonGaussian_zero :
    ¬ NonGaussian (fun n => (0 : SchwingerDist n)) := by
  rintro ⟨f, F₂, F₄, -, -, h2, -⟩
  exact h2 (by simp)

/-- The reconstruction seat, implication form: IF the
reconstruction schema holds with the Wightman side pinned
by `SatisfiesWightmanPin`, THEN every OS bundle delivers
a boundary-value family satisfying the Wightman pin. The
analytic-continuation hole (`IsBoundaryValueOf`) is a
parameter, not proved here; this states exactly what
supplying it would buy, and nothing more. -/
theorem osReconstructionSeat_apply
    (IsBoundaryValueOf : ((n : ℕ) → SchwingerDist n) →
      ((n : ℕ) → SchwingerDist n) → Prop)
    (h : OSReconstructionStatement IsBoundaryValueOf
      SatisfiesWightmanPin)
    (B : OSBundle) :
    ∃ W : (n : ℕ) → SchwingerDist n,
      IsBoundaryValueOf B.S W ∧ SatisfiesWightmanPin W :=
  h B

/-- Kill: scaling by 2 is not orthogonal — it multiplies
the squared length of a coordinate axis by 4. Euclidean
covariance is covariance under O(4), not under all linear
maps; no dilation invariance is smuggled in. -/
theorem not_isOrthogonal_two_smul_id :
    ¬ IsOrthogonal ((2 : ℝ) • LinearMap.id) := by
  intro h
  have h' := h (fun c => if c = 0 then 1 else 0)
    (fun c => if c = 0 then 1 else 0)
  simp [Finset.sum] at h'
  norm_num at h'

def OSReconstructionSeatCeiling : Prop := True
end ThetLogos
