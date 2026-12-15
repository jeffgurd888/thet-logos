import Mathlib.Tactic
import ThetLogos.AnalyticContinuationSeatPin

/-!
# InteractingBundleInhabitantPin — the exact two-clause gap

Ledger 289 census (ruler) 17,357/919. NO CLAIM, dials 1/4,
moved 0. Plain logical names for the final concept: an
*interacting bundle inhabitant* is a bundle (every OS or
Wightman axiom) whose family is also `NonGaussian` in the
Wick-defect sense. This pin prices exactly what such an
inhabitant must carry, and proves neither clause alone
suffices: the trivial family inhabits both bundles but is
not NonGaussian (bundle alone buys no interaction), and the
delta family is conditionally NonGaussian but, on any
separating witness, is the family of no OS or Wightman
bundle at all — translation covariance kills it
(NonGaussian alone buys no bundle). An interacting
inhabitant, if one is ever built, must therefore differ
from the trivial family and carry a nonzero two-point
function with a Wick defect. Kills at same volume: no
interacting inhabitant is constructed here;
`InteractingOSMeasureStatement` /
`InteractingWightmanStatement` remain unproved. NOT a
continuum interacting QFT, NOT Yang–Mills, NOT Clay.
-/
namespace ThetLogos

/-- An interacting OS inhabitant: an OS bundle whose
Schwinger family is NonGaussian. -/
def IsInteractingOSInhabitant (B : OSBundle) : Prop :=
  NonGaussian B.S

/-- An interacting Wightman inhabitant: a Wightman bundle
whose Wightman family is NonGaussian. -/
def IsInteractingWightmanInhabitant (B : WightmanBundle) :
    Prop :=
  NonGaussian B.W

/-- The interacting OS statement is exactly the existence
of an interacting OS inhabitant — no more, no less. -/
theorem interactingOSStatement_iff_exists_inhabitant :
    InteractingOSMeasureStatement
      ↔ ∃ B : OSBundle, IsInteractingOSInhabitant B :=
  Iff.rfl

/-- The interacting Wightman statement is exactly the
existence of an interacting Wightman inhabitant. -/
theorem interactingWightmanStatement_iff_exists_inhabitant :
    InteractingWightmanStatement
      ↔ ∃ B : WightmanBundle,
        IsInteractingWightmanInhabitant B :=
  Iff.rfl

/-- Supplying an OS bundle with a NonGaussian family is
sufficient for the interacting OS statement. This is the
whole remaining content, stated as one implication. -/
theorem interactingOSStatement_of_bundle_nonGaussian
    (B : OSBundle) (h : NonGaussian B.S) :
    InteractingOSMeasureStatement :=
  ⟨B, h⟩

/-- Supplying a Wightman bundle with a NonGaussian family
is sufficient for the interacting Wightman statement. -/
theorem interactingWightmanStatement_of_bundle_nonGaussian
    (B : WightmanBundle) (h : NonGaussian B.W) :
    InteractingWightmanStatement :=
  ⟨B, h⟩

/-- Kill: the trivial OS bundle is not an interacting
inhabitant. -/
theorem trivialOSBundle_not_interacting :
    ¬ IsInteractingOSInhabitant trivialOSBundle :=
  not_nonGaussian_trivialFamily

/-- Kill: the trivial Wightman bundle is not an
interacting inhabitant. -/
theorem trivialWightmanBundle_not_interacting :
    ¬ IsInteractingWightmanInhabitant
      trivialWightmanBundle :=
  not_nonGaussian_trivialFamily

/-- Kill: on any witness separating a constant tuple from
zero, the delta family is the family of no OS bundle —
Euclidean covariance under translation forbids it. -/
theorem deltaFamily_not_osBundle_of_witness
    (n : ℕ) (b : Fin 4 → ℝ) (F F' : EucTest n)
    (hF : ∀ x, F' x = F (euclidMotion LinearMap.id b x))
    (hw : F (constTuple b) ≠ F 0) :
    ¬ ∃ B : OSBundle, B.S = deltaFamily := by
  rintro ⟨B, hB⟩
  have hid : IsOrthogonal (LinearMap.id :
      (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) := by
    intro x y; simp
  have hcov := B.euclideanCovariant n LinearMap.id hid b F F' hF
  rw [hB] at hcov
  exact deltaFamily_not_translationCovariant_of_witness
    n b F F' hF hw hcov

/-- Kill: on any separating witness, the delta family is
the family of no Wightman bundle either — Poincaré
covariance under translation forbids it. -/
theorem deltaFamily_not_wightmanBundle_of_witness
    (n : ℕ) (b : Fin 4 → ℝ) (F F' : EucTest n)
    (hF : ∀ x, F' x = F (minkMotion LinearMap.id b x))
    (hw : F (constTuple b) ≠ F 0) :
    ¬ ∃ B : WightmanBundle, B.W = deltaFamily := by
  rintro ⟨B, hB⟩
  have hid : IsLorentz (LinearMap.id :
      (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) := by
    intro x y; simp
  have hcov := B.poincareCovariant n LinearMap.id hid b F F' hF
  rw [hB] at hcov
  have hF' : ∀ x, F' x
      = F (euclidMotion LinearMap.id b x) := by
    intro x
    rw [hF x]
    congr 1
  exact deltaFamily_not_translationCovariant_of_witness
    n b F F' hF' hw hcov

/-- Bundle alone does not buy interaction: both bundles
are inhabited, by a family that is not NonGaussian. -/
theorem bundle_alone_not_interacting :
    (∃ B : OSBundle, B.S = trivialFamily)
      ∧ (∃ B : WightmanBundle, B.W = trivialFamily)
      ∧ ¬ NonGaussian trivialFamily :=
  inhabitation_not_interaction

/-- NonGaussian alone does not buy a bundle: conditional
on its witnesses, the delta family is NonGaussian yet is
the family of no OS bundle. The two clauses are
independent in both directions. -/
theorem nonGaussian_alone_not_osBundle_of_witness
    (f : EucTest 1) (F₂ : EucTest 2) (F₄ : EucTest 4)
    (h₂ : ∀ z, F₂ z = f (fun p => z ((0 : Fin 2), p.2))
        * f (fun p => z ((1 : Fin 2), p.2)))
    (h₄ : ∀ z, F₄ z = f (fun p => z ((0 : Fin 4), p.2))
        * f (fun p => z ((1 : Fin 4), p.2))
        * f (fun p => z ((2 : Fin 4), p.2))
        * f (fun p => z ((3 : Fin 4), p.2)))
    (hf : f 0 ≠ 0)
    (n : ℕ) (b : Fin 4 → ℝ) (F F' : EucTest n)
    (hF : ∀ x, F' x = F (euclidMotion LinearMap.id b x))
    (hw : F (constTuple b) ≠ F 0) :
    NonGaussian deltaFamily
      ∧ ¬ ∃ B : OSBundle, B.S = deltaFamily :=
  ⟨deltaFamily_nonGaussian_of_witness f F₂ F₄ h₂ h₄ hf,
    deltaFamily_not_osBundle_of_witness n b F F' hF hw⟩

/-- What an interacting OS inhabitant must carry: a
nonzero two-point pairing and a Wick defect, on one
witness. -/
theorem interactingOSInhabitant_carries_wickDefect
    (B : OSBundle) (h : IsInteractingOSInhabitant B) :
    ∃ (f : EucTest 1) (F₂ : EucTest 2) (F₄ : EucTest 4),
      B.S 2 F₂ ≠ 0 ∧ B.S 4 F₄ ≠ 3 * (B.S 2 F₂) ^ 2 := by
  obtain ⟨f, F₂, F₄, -, -, h2, h4⟩ := h
  exact ⟨f, F₂, F₄, h2, h4⟩

/-- What an interacting Wightman inhabitant must carry:
the same Wick defect on the Minkowski face. -/
theorem interactingWightmanInhabitant_carries_wickDefect
    (B : WightmanBundle)
    (h : IsInteractingWightmanInhabitant B) :
    ∃ (f : EucTest 1) (F₂ : EucTest 2) (F₄ : EucTest 4),
      B.W 2 F₂ ≠ 0 ∧ B.W 4 F₄ ≠ 3 * (B.W 2 F₂) ^ 2 := by
  obtain ⟨f, F₂, F₄, -, -, h2, h4⟩ := h
  exact ⟨f, F₂, F₄, h2, h4⟩

/-- Kill: an interacting OS inhabitant's family is not
the trivial family. -/
theorem interactingOSInhabitant_family_ne_trivial
    (B : OSBundle) (h : IsInteractingOSInhabitant B) :
    B.S ≠ trivialFamily := by
  intro hS
  have h' : NonGaussian B.S := h
  rw [hS] at h'
  exact not_nonGaussian_trivialFamily h'

/-- Kill: an interacting Wightman inhabitant's family is
not the trivial family. -/
theorem interactingWightmanInhabitant_family_ne_trivial
    (B : WightmanBundle)
    (h : IsInteractingWightmanInhabitant B) :
    B.W ≠ trivialFamily := by
  intro hW
  have h' : NonGaussian B.W := h
  rw [hW] at h'
  exact not_nonGaussian_trivialFamily h'

def InteractingBundleInhabitantCeiling : Prop := True
end ThetLogos
