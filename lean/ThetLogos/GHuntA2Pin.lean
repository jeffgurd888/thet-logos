import Mathlib.Tactic
import ThetLogos.GHuntPin
import ThetLogos.SpectralActionA2
import ThetLogos.GravityPoseDecision

/-!
# GHuntA2Pin — G-2, the a₂ coefficient brick of the Dial 2 hunt (citation grade)

Scope of record: `~/workspace/your_files/dial2-g-hunt-scope-2026-11-23.md`
(G-2). Registration pin: `ThetLogos.GHuntPin` (G-0). This
brick pins the one gravity-shaped forced number in-tree —
the a₂ gravitational coefficient — at its exact grade:
CITATION GRADE. Lane-grade bank only; the census of record
is not moved by this brick. NO CLAIM. Dial 2 = 0 before
this brick and 0 after it. Working module name only —
final naming is Zero's hand.

## The citation discipline (K-GHUNT-DUP, standing)

Owned content is cited, never re-proved or double-counted.
Every proof term in this module IS the owned theorem
itself, named in the citing theorem's docstring. Nothing
here re-derives the separation, the nonvanishing, or the
GR-POSE decision; the brick's work is to pin them, at this
seat, in one place, with their grade stated on the face.

## What is pinned

1. **The separation** — `seely_dewitt_a2_separated`
   (`ThetLogos.SpectralActionA2`, census): against the
   stated Gilkey form `gilkeyA2`, finite trace algebra
   proves `a₂ = (4π)⁻² · [(160/3)·R + 4·Tr₃₂((D_F^(A))²)]`.
   Cited as `ghunt_a2_separated_cited`.
2. **The coefficient made literal** —
   `seely_dewitt_a2_affine` (same module): `a₂ =
   a2GravCoeff · R + (4π)⁻² · (4 · Tr₃₂((D_F^(A))²))`, so
   `a2GravCoeff = 160/3 · (4π)⁻²` is exactly the constant
   standing in front of the curvature input `R`. Cited as
   `ghunt_a2_affine_cited`.
3. **The nonvanishing** — `a2_grav_coeff_ne_zero` (same
   module): the Einstein–Hilbert slot of the corpus's own
   a₂ is occupied with a nonzero coefficient. Cited as
   `ghunt_a2_coeff_ne_zero_cited`.
4. **The GR-POSE decision** — `poseKill_decision`
   (`ThetLogos.GravityPoseDecision`, census): the pin's
   `PoseKill`, discharged in its registered shape — no
   functional of the frozen class carries the a₂ response
   shape; the landed `gilkeyA2` carries the response shape
   exactly because its R-half is not a functional of the
   finite data alone. Cited as
   `ghunt_grpose_decision_cited`.

## The grade (K-GHUNT-IMPORT, standing)

The 160/3 is forced **relative to the stated Gilkey
form** — and the Gilkey universal formula is itself the
import. The coefficient's standing grade, decided by
GR-POSE and frozen at G-0, is IMPORTED, not derived:
`ghuntSeatStatus .a2Coefficient = .forcedImported` and
`ghuntRatioGrade .a2Ratio = .expansionCoefficientImported`,
cited as `ghunt_a2_grade`. Forced-relative-to-an-imported-
formula is stated in exactly those words wherever it
appears. This brick does not soften that grade, and the
coefficient is not a coupling: it multiplies an input
curvature (`scalarR`, an abstract variable nothing in-tree
computes) inside an expansion.

## The matching gap, registered as a documented form

What this address would need to yield a coupling is an
in-tree object stating the matching identity

    f₂ · Λ² · a2GravCoeff = 1 / (2κ²)

registered below as `ghuntA2MatchingForm` — a FORM only.
All three of its non-coefficient objects are ABSENT
in-tree, named here so the absence cannot drift:

- **f₂** — no action datum of the a₂ seat exists in-tree
  to stand in this factor (the spectral action's moment
  weights live in the axiomatized scaffolding of
  `SpectralAction`, T5 placeholders, not as data of this
  seat);
- **Λ** — the only Λ in-tree is the finite action's
  chosen cutoff (`SpectralActionBridge`), an input of a
  DIFFERENT expansion; no Λ-object belongs to the a₂ seat;
- **κ** — no κ object exists anywhere in the tree.

The named-absence wire is `CpecW4PlanckEinsteinAbsent`
(wire W4, `ThetLogos.CpecBridgePost`): no manifold factor
with a Lorentzian metric, no stress-energy operator, no
Einstein equations as a machine-checked relation. The
identity is therefore UNSTATABLE as content in-tree — its
form is registered, its objects are absent, and nothing
in this brick states, values, or approximates G, κ, or
any constant of nature (the hunt's WALL, G-0's face).

## Fences

NO CLAIM. Dials 0/4; Dial 2 = 0 under every outcome. No
continuum statement. K-GHUNT-SCALE stands (nothing here
routes through an input mass or cutoff as a find — the
coefficient is carded as imported, not found). The brick
that could move Dial 2 is not this one; it is named on
G-3's face.
-/

namespace ThetLogos

/-- **The separation, cited (K-GHUNT-DUP).**
`seely_dewitt_a2_separated` (`ThetLogos.SpectralActionA2`),
restated at this seat; the proof term is the owned theorem
itself — cited, never re-proved. -/
theorem ghunt_a2_separated_cited (scalarR : ℂ)
    (DFA_sq : Matrix I32 I32 ℂ) :
    gilkeyA2 scalarR DFA_sq
      = ((4 * (Real.pi : ℂ)) ^ 2)⁻¹
          * ((160 / 3 : ℂ) * scalarR + 4 * Matrix.trace DFA_sq) :=
  seely_dewitt_a2_separated scalarR DFA_sq

/-- **The affine form, cited (K-GHUNT-DUP).**
`seely_dewitt_a2_affine` (`ThetLogos.SpectralActionA2`):
the separated a₂ as an affine function of the curvature
input, with `a2GravCoeff` standing literally as the
coefficient of `R`. The proof term is the owned theorem
itself. -/
theorem ghunt_a2_affine_cited (scalarR : ℂ)
    (DFA_sq : Matrix I32 I32 ℂ) :
    gilkeyA2 scalarR DFA_sq
      = a2GravCoeff * scalarR
          + ((4 * (Real.pi : ℂ)) ^ 2)⁻¹ * (4 * Matrix.trace DFA_sq) :=
  seely_dewitt_a2_affine scalarR DFA_sq

/-- **The nonvanishing, cited (K-GHUNT-DUP).**
`a2_grav_coeff_ne_zero` (`ThetLogos.SpectralActionA2`):
the gravitational coefficient of the separated a₂ is
nonzero. The proof term is the owned theorem itself. -/
theorem ghunt_a2_coeff_ne_zero_cited : a2GravCoeff ≠ 0 :=
  a2_grav_coeff_ne_zero

/-- **The GR-POSE decision, cited (K-GHUNT-DUP).**
`poseKill_decision` (`ThetLogos.GravityPoseDecision`):
the pin's `PoseKill`, discharged in its registered shape.
This is the decision that grades the a₂ coefficient
IMPORTED, not derived. The proof term is the owned theorem
itself. -/
theorem ghunt_grpose_decision_cited : PoseKill :=
  poseKill_decision

/-- **The frozen grade, cited from G-0's record.** The a₂
coefficient seat stands graded `forcedImported` and its
ratio `expansionCoefficientImported` — forced relative to
the stated Gilkey form, the form itself being the import
(K-GHUNT-IMPORT). A citation of the registration pin's
frozen definitions, proved by `rfl` against them. -/
theorem ghunt_a2_grade :
    ghuntSeatStatus GHuntSeat.a2Coefficient
      = GHuntSeatStatus.forcedImported ∧
    ghuntRatioGrade GHuntForcedRatio.a2Ratio
      = GHuntRatioGrade.expansionCoefficientImported :=
  ⟨rfl, rfl⟩

/-- **The matching gap, as a documented form.** The
would-be identity `f₂ · Λ² · a2GravCoeff = 1 / (2κ²)`,
registered as a form over three placeholder values. All
three placeholders name objects ABSENT in-tree (see this
module's face: no a₂-seat f₂ datum; the only Λ is another
expansion's chosen cutoff; no κ anywhere), and the named
absence wire is `CpecW4PlanckEinsteinAbsent`. The form is
registered so the gap is a documented object of the hunt;
it is not stated as content about any in-tree objects,
and no inhabitant is claimed. -/
def ghuntA2MatchingForm (f2 Λ κ : ℂ) : Prop :=
  f2 * Λ ^ 2 * a2GravCoeff = 1 / (2 * κ ^ 2)

end ThetLogos
