import Mathlib.Tactic
import ThetLogos.InfiniteModeGaugeHamSpectrumPin

/-!
# InfiniteModeNonabelianInteractionPin — next-no seat

Ledger 272 census 17,200/902. NO CLAIM, dials 1/4, move 0.
Replaces two ledger-272 "no"s at seat grade only: (1) no
nonabelian gauge — a color-doublet flip/Z pair that provably
does not commute, both mass-preserving; (2) no interacting
Hamiltonian — a mode-coupling interaction energy added to the
diagonal Hamiltonian. Interaction is invariant under a common
phase, killed under a mode-local phase, and restored by a
covariant link variable transforming with the local phases.
Kill at same volume: interaction can drive total energy
negative, so no positivity/gap is forced. Coupling g, link w,
eigenvalues λ are seat data, not derived; no continuum
nonabelian gauge theory, no interacting QFT Hamiltonian, no
spectrum/gap theorem, NOT the Clay Yang–Mills mass gap.
MT-CONT-1 proper and uniform estimates remain open.
Duplicate check: no colorFlip/interactionEnergy in tree.
-/
namespace ThetLogos

/-- Color-doublet flip generator (Pauli-X seat). -/
def colorFlip (v : ℂ × ℂ) : ℂ × ℂ := (v.2, v.1)

/-- Color-doublet sign generator (Pauli-Z seat). -/
def colorZ (v : ℂ × ℂ) : ℂ × ℂ := (v.1, -v.2)

/-- Doublet mass. -/
noncomputable def colorMass (v : ℂ × ℂ) : ℝ := ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2

/-- Mode-coupling interaction energy between modes 0 and 1. -/
def interactionEnergy (g : ℝ) (a : ℕ → ℂ) : ℝ :=
  g * (star (a 0) * a 1).re

/-- Covariant interaction with link variable `w`. -/
def linkInteraction (g : ℝ) (w : ℂ) (a : ℕ → ℂ) : ℝ :=
  g * (star (a 0) * w * a 1).re

/-- Interacting total: diagonal Hamiltonian plus coupling. -/
noncomputable def interactingEnergy (lam : ℕ → ℝ) (g : ℝ)
    (a : ℕ → ℂ) : ℝ :=
  diagHamEnergy lam a + interactionEnergy g a

/-- Nonabelian seat: flip and Z do not commute. -/
theorem colorFlip_colorZ_noncommute :
    colorFlip (colorZ (1, 0)) ≠ colorZ (colorFlip (1, 0)) := by
  intro h
  have h2 := congrArg Prod.snd h
  norm_num [colorFlip, colorZ] at h2

/-- Both nonabelian generators preserve doublet mass. -/
theorem color_mass_preserved (v : ℂ × ℂ) :
    colorMass (colorFlip v) = colorMass v
      ∧ colorMass (colorZ v) = colorMass v := by
  constructor
  · simp [colorMass, colorFlip, add_comm]
  · simp [colorMass, colorZ]

/-- Interaction vanishes when only one coupled mode is present. -/
theorem interactionEnergy_single_mode_zero (g : ℝ) (a : ℕ → ℂ)
    (h1 : a 1 = 0) : interactionEnergy g a = 0 := by
  simp [interactionEnergy, h1]

/-- Interaction is genuinely on for the two-mode example. -/
theorem interactionEnergy_example (g : ℝ) :
    interactionEnergy g
      ((Pi.single (0 : ℕ) (1 : ℂ) + Pi.single (1 : ℕ) (1 : ℂ)) : ℕ → ℂ) = g := by
  simp [interactionEnergy]

/-- Interaction is invariant under a common (global) phase. -/
theorem interactionEnergy_common_phase (g : ℝ) (u : ℂ) (a : ℕ → ℂ)
    (hu : star u * u = 1) :
    interactionEnergy g (fun k => u * a k) = interactionEnergy g a := by
  unfold interactionEnergy
  congr 2
  rw [star_mul]
  have : star (a 0) * star u * (u * a 1)
      = (star u * u) * (star (a 0) * a 1) := by ring
  rw [this, hu, one_mul]

/-- Kill: a mode-local phase flips the bare interaction sign;
local gauge invariance is NOT automatic — it needs the link. -/
theorem interactionEnergy_local_phase_kill {g : ℝ} (hg : g ≠ 0) :
    interactionEnergy g
        (fun k => (if k = 1 then (-1 : ℂ) else 1)
          * ((Pi.single (0 : ℕ) (1 : ℂ)
            + Pi.single (1 : ℕ) (1 : ℂ)) : ℕ → ℂ) k) = -g
      ∧ -g ≠ g := by
  constructor
  · simp [interactionEnergy]
  · intro h
    apply hg
    linarith

/-- With the link transforming covariantly, the interaction is
invariant under independent local phases at the two modes. -/
theorem linkInteraction_gauge_invariant (g : ℝ) (w u0 u1 : ℂ)
    (a : ℕ → ℂ) (hu0 : star u0 * u0 = 1) (hu1 : star u1 * u1 = 1) :
    linkInteraction g (u0 * w * star u1)
        (fun k => (if k = 0 then u0 else if k = 1 then u1 else 1)
          * a k)
      = linkInteraction g w a := by
  unfold linkInteraction
  congr 2
  simp only [show ¬ ((1 : ℕ) = 0) by decide, if_false, ite_true]
  rw [star_mul]
  have : star (a 0) * star u0 * (u0 * w * star u1) * (u1 * a 1)
      = (star u0 * u0) * (star u1 * u1) * (star (a 0) * w * a 1) := by
    ring
  rw [this, hu0, hu1, one_mul, one_mul]

/-- Kill: interaction can drive total energy negative; assembly
plus coupling forces no positivity and no gap. -/
theorem interactingEnergy_can_be_negative :
    interactingEnergy (fun _ => 0) (-1)
        ((Pi.single (0 : ℕ) (1 : ℂ) + Pi.single (1 : ℕ) (1 : ℂ)) : ℕ → ℂ) = -1
      ∧ ¬ (0 : ℝ) ≤ -1 := by
  constructor
  · simp [interactingEnergy, diagHamEnergy, interactionEnergy]
  · norm_num

def InfiniteModeNonabelianInteractionCeiling : Prop := True
end ThetLogos
