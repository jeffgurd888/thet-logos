import ThetLogos.InteractingBundleInhabitantPin
import ThetLogos.OSReconstructionSeatPin
import ThetLogos.WightmanFrontierPin

/-!
# Campaign E (QFT-01–05) audit seat — separate file, NOT integrated

Audit of existence / positivity / locality / nontriviality for the
OS and Wightman bundles already in tree. NO CLAIM, dials 1/4.
This file constructs no continuum QFT, no interacting inhabitant,
no reconstruction, no Yang–Mills theory, and no mass gap.

Findings priced as theorems:
- QFT-01 existence: both bundles are inhabited (trivial family).
- QFT-02 positivity: OS reflection positivity and Wightman
  positivity hold diagonally for every bundle (axiom projections).
- QFT-03 locality: Wightman locality is a bundle field; spacelike
  separation is symmetric. No locality is proved for any concrete
  interacting family, because none is constructed.
- QFT-04 nontriviality: interacting = bundle + NonGaussian;
  trivial inhabitant is not interacting; delta family is no bundle
  on a separating witness. Interacting existence remains open.
- QFT-05 reconstruction: OS→Wightman is a schema with two named
  holes (IsBoundaryValueOf, SatisfiesWightman); applying it
  requires supplying the schema, it is not proved here.
-/
namespace ThetLogos

/-- QFT-01: OS bundle existence (trivial inhabitant only). -/
theorem qft01_osBundle_exists : Nonempty OSBundle :=
  ⟨trivialOSBundle⟩

/-- QFT-01: Wightman bundle existence (trivial inhabitant only). -/
theorem qft01_wightmanBundle_exists : Nonempty WightmanBundle :=
  ⟨trivialWightmanBundle⟩

/-- QFT-02: OS reflection positivity, diagonal form, every bundle. -/
theorem qft02_os_positivity_diagonal (B : OSBundle) (n : ℕ)
    (F : EucTest n) (hF : InPositiveTime F) (G : EucTest (n + n))
    (hG : ∀ z : Fin (n + n) × Fin 4 → ℝ,
      G z = (starRingEnd ℂ) (F (reflFirst z)) * F (secondBlock z)) :
    ∃ r : ℝ, 0 ≤ r ∧ B.S (n + n) G = r :=
  osBundle_reflectionPositive_diagonal B n F hF G hG

/-- QFT-02: Wightman positivity, diagonal form, every bundle. -/
theorem qft02_wightman_positivity_diagonal (B : WightmanBundle)
    (n : ℕ) (F : MinkTest n) (G : MinkTest (n + n))
    (hG : ∀ z : Fin (n + n) × Fin 4 → ℝ,
      G z = (starRingEnd ℂ) (F (revPoints (firstBlock z)))
        * F (secondBlock z)) :
    ∃ r : ℝ, 0 ≤ r ∧ B.W (n + n) G = r :=
  wightmanBundle_positivity_diagonal B n F G hG

/-- QFT-03: locality is carried by every Wightman bundle as its
W4 field — a hypothesis of the bundle, not a theorem about a
constructed interacting family. -/
theorem qft03_wightman_locality_field (B : WightmanBundle) :
    ∀ (n : ℕ) (i j : Fin n) (F F' : MinkTest n),
      (∀ x, F' x = F (fun p => x (Equiv.swap i j p.1, p.2))) →
      SpacelikeSeparatedAt F i j →
      B.W n F' = B.W n F :=
  B.locality

/-- QFT-04: nontriviality priced exactly — interacting OS
existence is existence of a NonGaussian OS inhabitant. -/
theorem qft04_interacting_os_iff :
    InteractingOSMeasureStatement
      ↔ ∃ B : OSBundle, IsInteractingOSInhabitant B :=
  interactingOSStatement_iff_exists_inhabitant

/-- QFT-04: same pricing on the Wightman side. -/
theorem qft04_interacting_wightman_iff :
    InteractingWightmanStatement
      ↔ ∃ B : WightmanBundle, IsInteractingWightmanInhabitant B :=
  interactingWightmanStatement_iff_exists_inhabitant

/-- QFT-04 kill: existence alone is not nontriviality — the
trivial OS inhabitant is not interacting. -/
theorem qft04_trivial_os_not_interacting :
    ¬ IsInteractingOSInhabitant trivialOSBundle :=
  trivialOSBundle_not_interacting

/-- QFT-04 kill: same on the Wightman side. -/
theorem qft04_trivial_wightman_not_interacting :
    ¬ IsInteractingWightmanInhabitant trivialWightmanBundle :=
  trivialWightmanBundle_not_interacting

/-- QFT-05: reconstruction remains a schema — supplying it (with
its analytic-continuation hole named) yields a boundary-value
family; this file does not supply or prove the schema. -/
theorem qft05_reconstruction_is_schema
    (IsBoundaryValueOf : ((n : ℕ) → SchwingerDist n) →
      ((n : ℕ) → SchwingerDist n) → Prop)
    (h : OSReconstructionStatement IsBoundaryValueOf
      SatisfiesWightmanPin)
    (B : OSBundle) :
    ∃ W : (n : ℕ) → SchwingerDist n,
      IsBoundaryValueOf B.S W ∧ SatisfiesWightmanPin W :=
  h B

/-- Campaign E ceiling: audit seat only. -/
def QFTCampaignEAuditCeiling : Prop := True

end ThetLogos
