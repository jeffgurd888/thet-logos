import Mathlib.Tactic
import ThetLogos.Axioms

/-!
# ThetLogos.PerfectPrimitivePP2Pin — PP-2 axiom discharge brick

Zero governing closure ruling 2026-12-12, per
`scope-perfect-primitives-2026-12-12.md` brick PP-2:
**no theorem may inherit more certainty than its primitives warrant.**
Definitions are not proofs; field names are not relations; chosen
conventions are not derived necessities; conditional theorems retain
their conditions; failed closure attempts remain recorded; no circular
proof of a primitive using a consequence depending on it.

**What this brick does, exactly:**
1. Constructs an explicit real 2×2 tripotent `n0Explicit` and proves
   `n0Explicit * n0Explicit * n0Explicit = n0Explicit`, nontrivially
   (`≠ 0`, `≠ 1`). This discharges the *existence* content of the
   `N0`/`N0_tripotent` axioms by construction. It does NOT prove the
   axiomatized `N0` equals this matrix, and does NOT prove uniqueness:
   K-PP-COSTUME (construction cited as uniqueness) does not fire
   because no uniqueness is claimed. The axioms in `Axioms.lean` are
   untouched at lane grade; retiring them downstream is integration
   work, not this brick.
2. States the actual adjointness relation for `ThetPair`
   (`IsAdjointThetPair`: `conj (theta x) * y = conj x * thetaAdj y`
   for all `x y : ℂ`, the ℂ inner-product adjoint law in coordinates).
3. Records the failed closure at full rank: the bare `ThetPair`
   structure does NOT force the relation — countermodel
   `theta = id`, `thetaAdj = 0`. A field name was never a theorem;
   now that is proved, not just carded.
4. Gives a constructed family satisfying the relation
   (`scalarThetPair a`: multiply by `a` / by `conj a`) and proves the
   adjoint, when it exists for a given `theta`, is unique — so the
   relation, once imposed, determines `thetaAdj` rather than naming it.

**Fences:** existence constructed ≠ canonical; relation stated and
used ≠ relation forced by the bare seat (refuted above); scalar
family is a chosen instance family, not derived necessity. PP-1
(pair-seat instance / forcedness), Tet uniqueness/successor, and
SL-R1 remain open. Census unmoved at bank.

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0.**
-/

namespace ThetLogos

/-- **Explicit tripotent** (declaration 1, definition): the diagonal
real matrix `diag(1, -1)`, constructed, not axiomatized. -/
def n0Explicit : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, -1]

/-- **Tripotent law by proof** (declaration 2): the constructed matrix
satisfies the same equation the `N0_tripotent` axiom postulates. -/
theorem n0Explicit_tripotent :
    n0Explicit * n0Explicit * n0Explicit = n0Explicit := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [n0Explicit, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Nontriviality** (declaration 3): the construction is neither
zero nor identity, so the discharge is not the degenerate witness. -/
theorem n0Explicit_ne_zero_and_ne_one :
    n0Explicit ≠ 0 ∧ n0Explicit ≠ 1 := by
  constructor
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [n0Explicit] at this
  · intro h
    have := congrFun (congrFun h 1) 1
    simp [n0Explicit] at this
    norm_num at this

/-- **Existence discharged** (declaration 4): there exists a nontrivial
real 2×2 tripotent — proved by construction, no axiom consumed.
Existence only; uniqueness is not claimed (K-PP-COSTUME fence). -/
theorem exists_nontrivial_tripotent :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      M * M * M = M ∧ M ≠ 0 ∧ M ≠ 1 :=
  ⟨n0Explicit, n0Explicit_tripotent, n0Explicit_ne_zero_and_ne_one⟩

/-- **The adjointness relation, stated** (declaration 5, definition):
`thetaAdj` is adjoint to `theta` for the ℂ inner product, in
coordinates: `conj (theta x) * y = conj x * thetaAdj y` for all
`x y`. This is a relation to be proved of an instance, not a field
name. -/
def IsAdjointThetPair (P : ThetPair) : Prop :=
  ∀ x y : ℂ, (starRingEnd ℂ) (P.theta x) * y
    = (starRingEnd ℂ) x * P.thetaAdj y

/-- **Failed closure, recorded** (declaration 6): the bare `ThetPair`
structure does not force adjointness. Countermodel `theta = id`,
`thetaAdj = 0` inhabits the structure and violates the relation at
`x = y = 1`. No theorem may inherit adjointness from the seat alone. -/
theorem bare_thetPair_not_adjoint :
    ∃ P : ThetPair, ¬ IsAdjointThetPair P := by
  refine ⟨⟨id, fun _ => 0⟩, ?_⟩
  intro h
  have h11 := h 1 1
  simp at h11

/-- **Constructed adjoint family** (declaration 7, definition):
multiplication by `a`, paired with multiplication by `conj a`.
A chosen instance family — exhibited, not derived as necessary. -/
def scalarThetPair (a : ℂ) : ThetPair where
  theta := fun x => a * x
  thetaAdj := fun y => (starRingEnd ℂ) a * y

/-- **The constructed family satisfies the relation** (declaration 8):
adjointness is proved of the instance, not carried by its name. -/
theorem scalarThetPair_adjoint (a : ℂ) :
    IsAdjointThetPair (scalarThetPair a) := by
  intro x y
  simp [scalarThetPair, map_mul]
  ring

/-- **Existence of an adjoint pair, constructed** (declaration 9):
there is a `ThetPair` satisfying the stated relation — proved by
exhibition, consuming neither `thetPair_exists` nor any consequence
of the primitive (no circularity). -/
theorem exists_adjoint_thetPair :
    ∃ P : ThetPair, IsAdjointThetPair P :=
  ⟨scalarThetPair 1, scalarThetPair_adjoint 1⟩

/-- **Adjoint uniqueness** (declaration 10): for a fixed `theta`, at
most one `thetaAdj` satisfies the relation. Once the relation is
imposed it *determines* the adjoint face; it does not merely name it.
Conditional theorem, condition retained on its face. -/
theorem thetaAdj_unique {f g h : ℂ → ℂ}
    (hg : ∀ x y : ℂ, (starRingEnd ℂ) (f x) * y
      = (starRingEnd ℂ) x * g y)
    (hh : ∀ x y : ℂ, (starRingEnd ℂ) (f x) * y
      = (starRingEnd ℂ) x * h y) :
    g = h := by
  funext y
  have h1 := hg 1 y
  have h2 := hh 1 y
  simp only [map_one, one_mul] at h1 h2
  rw [← h1, h2]

end ThetLogos
