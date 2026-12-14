import Mathlib.Tactic
import ThetLogos.SpinRestMassCorrelationPin

/-!
# ThermalStringSlackFifthFieldPin — slack atom seeing, gauntlet

Ledger 286 census (ruler) 17,320/916. NO CLAIM, dials 1/4,
move 0. Zero's seeing, held at its tier: slack in thermal
strings creating a 5th+ field, the 5th field thermal. This
brick runs that seeing through the gauntlet at a finite
seat with logical names only. Survives: a 4+1 seat
(base four coordinates, one thermal slack coordinate) with
independent projections; slack atoms counted by `n : ℕ`
with fifth-field value `n • unit`, additive and injective
at nonzero unit; atom number unbounded, so no finite cap
is forced by this seat. Kills at same volume: zero slack
collapses exactly to the base (no fifth field present);
the fifth-field value alone does not recover the base
point; continuous slack has no smallest positive atom
(halving always fits); atom count alone does not fix a
field count or a dimension. Nothing here proves a physical
fifth field, a dimension count for TST, or any interacting
statement; `InteractingOSMeasureStatement` /
`InteractingWightmanStatement` remain unproved. NOT a
continuum interacting QFT, NOT Yang–Mills, NOT Clay.
-/
namespace ThetLogos

/-- A thermal-string point at the slack seat: four base
coordinates and one thermal slack coordinate. -/
def ThermalStringSlackPoint : Type :=
  (Fin 4 → ℝ) × ℝ

/-- Base four coordinates of a slack point. -/
def thermalStringBase (p : ThermalStringSlackPoint) :
    Fin 4 → ℝ := p.1

/-- Thermal slack coordinate — the fifth-field seat. -/
def thermalStringSlack (p : ThermalStringSlackPoint) : ℝ :=
  p.2

/-- Fifth thermal field value at the slack seat. -/
def fifthThermalField (p : ThermalStringSlackPoint) : ℝ :=
  thermalStringSlack p

/-- Base embedding: zero slack. -/
def thermalStringBaseEmbed (x : Fin 4 → ℝ) :
    ThermalStringSlackPoint := (x, 0)

/-- A point is determined by base and slack together. -/
theorem thermalStringSlackPoint_ext
    (p q : ThermalStringSlackPoint)
    (hbase : thermalStringBase p = thermalStringBase q)
    (hslack : thermalStringSlack p = thermalStringSlack q) :
    p = q :=
  Prod.ext hbase hslack

/-- Base embedding has zero slack and zero fifth field. -/
theorem thermalStringBaseEmbed_slack_zero (x : Fin 4 → ℝ) :
    thermalStringSlack (thermalStringBaseEmbed x) = 0
      ∧ fifthThermalField (thermalStringBaseEmbed x) = 0 :=
  ⟨rfl, rfl⟩

/-- Base projection recovers the embedded base point. -/
theorem thermalStringBase_baseEmbed (x : Fin 4 → ℝ) :
    thermalStringBase (thermalStringBaseEmbed x) = x := rfl

/-- Nonzero slack is genuinely off the base: no embedded
base point equals it. -/
theorem thermalStringSlack_ne_zero_not_baseEmbed
    (p : ThermalStringSlackPoint)
    (h : thermalStringSlack p ≠ 0) :
    ∀ x : Fin 4 → ℝ, p ≠ thermalStringBaseEmbed x := by
  intro x hp
  apply h
  rw [hp]
  rfl

/-- Slack is independent of base: every base point and
every slack value occur together. -/
theorem thermalStringSlack_surjective_pair
    (x : Fin 4 → ℝ) (σ : ℝ) :
    ∃ p : ThermalStringSlackPoint,
      thermalStringBase p = x ∧ thermalStringSlack p = σ :=
  ⟨(x, σ), rfl, rfl⟩

/-- Slack atoms: `n` atoms of unit `u` give fifth-field
value `n • u`. -/
def thermalSlackAtomValue (u : ℝ) (n : ℕ) : ℝ := n * u

/-- Atom values add over atom counts. -/
theorem thermalSlackAtomValue_add (u : ℝ) (n k : ℕ) :
    thermalSlackAtomValue u (n + k)
      = thermalSlackAtomValue u n
        + thermalSlackAtomValue u k := by
  unfold thermalSlackAtomValue
  push_cast
  ring

/-- At nonzero unit, atom count is recoverable from the
fifth-field value: the atom map is injective. -/
theorem thermalSlackAtomValue_injective {u : ℝ} (hu : u ≠ 0) :
    Function.Injective (thermalSlackAtomValue u) := by
  intro n k h
  unfold thermalSlackAtomValue at h
  have h' : (n : ℝ) = k :=
    mul_right_cancel₀ hu h
  exact_mod_cast h'

/-- Atom number is unbounded at this seat: for every cap
there is a slack configuration above it — no finite field
or atom cap is forced here (the "5th+" stays open). -/
theorem thermalSlackAtomValue_unbounded (u : ℝ) (cap : ℕ) :
    ∃ n : ℕ, cap < n ∧
      thermalSlackAtomValue u n = n * u :=
  ⟨cap + 1, Nat.lt_succ_self cap, rfl⟩

/-- Kill: zero slack collapses to the base — a point with
zero fifth field is exactly an embedded base point. -/
theorem fifthThermalField_eq_zero_iff_baseEmbed
    (p : ThermalStringSlackPoint) :
    fifthThermalField p = 0
      ↔ ∃ x : Fin 4 → ℝ, p = thermalStringBaseEmbed x := by
  constructor
  · intro h
    exact ⟨p.1, Prod.ext rfl h⟩
  · rintro ⟨x, rfl⟩
    rfl

/-- Kill: the fifth-field value alone does not recover the
base point — distinct bases share the same slack. -/
theorem fifthThermalField_not_determine_base
    (x y : Fin 4 → ℝ) (hxy : x ≠ y) (σ : ℝ) :
    fifthThermalField (x, σ) = fifthThermalField (y, σ)
      ∧ thermalStringBase (x, σ)
        ≠ thermalStringBase (y, σ) :=
  ⟨rfl, hxy⟩

/-- Kill: continuous slack has no smallest positive atom —
halving any positive slack stays positive and smaller. -/
theorem thermalStringSlack_no_smallest_positive
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ τ : ℝ, 0 < τ ∧ τ < σ ∧ τ + τ = σ :=
  ⟨σ / 2, by linarith, by linarith, by ring⟩

/-- Kill: atom count alone does not fix the fifth-field
value — same count, different unit, different value. -/
theorem thermalSlackAtomValue_count_not_determine_value
    {u v : ℝ} (huv : u ≠ v) :
    thermalSlackAtomValue u 1 ≠ thermalSlackAtomValue v 1 := by
  unfold thermalSlackAtomValue
  simpa using huv

def ThermalStringSlackFifthFieldCeiling : Prop := True
end ThetLogos
