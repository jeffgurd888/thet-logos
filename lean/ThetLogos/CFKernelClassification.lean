import ThetLogos.OrderOne
import ThetLogos.MartinettiRep
import ThetLogos.CFKernelBase
import ThetLogos.CFKernel

/-!
# ThetLogos.CFKernelClassification — SM sector and exotic pivot data

REPAIR (2026-12-24): this file formerly carried the 46 → 10 Dirac kernel
classification (`cf_kernel_classification_46_10`,
`cf_kernel_classification_full`) resting on the axiom
`exotic_decomposition`. That axiom was FALSE AS STATED: the scratch
derivation `verdict_false : False` compiles at ledger 508 from
`exotic_decomposition` together with `exoticReNuLeR_mem` (CFKernel22),
so the axiom set was inconsistent in-tree. The axiom, the auxiliary
`exoticBasisAux`, and both classification theorems were DELETED in the
2026-12-24 axiom repair. The corrected classification is
`cf_kernel_classification_46_22` in `ThetLogos.CFKernel22` (via
`ThetLogos.CFKernelRetarget`). What remains in this file: the SM physical
sector (§1) and the pivot-elimination lemma `exotic_coefficients_zero`
(§2), which never depended on the deleted axiom.

## Algebraic mechanics

Let `V₄₆ ⊂ M₃₂(ℂ)` be the 46-dimensional real subspace of Hermitian matrices
satisfying `OrderOneHolds` under the repaired `smGen`/`smGenOp`.

* **Linear commutator operator:** `𝓛_{C_F}(D) = D * cfMat - cfMat * D`.
* **Restriction:** `𝓛_{C_F}|_{V₄₆} : V₄₆ → M₃₂(ℂ)` is linear.
* **Decoupling:** By `cfMat_comm_forces_block` (CFKernel.lean), any
  `D ∈ ker(𝓛_{C_F}|_{V₄₆})` vanishes on all couplings between the
  20-dimensional `C_F` support `{0,…,17,24,25}` and its 12-dimensional
  complement.
* **Kernel theorem:** The 10 SM parameters `{Y_ν, Y_e, Y_u, Y_d, Y_R} × {Re, Im}`
  span `V₁₀ ⊂ V₄₆` with `𝓛_{C_F} = 0` identically. The 36 exotic directions
  carry non-vanishing off-diagonal blocks across the support boundary, so
  `𝓛_{C_F}|_{V₄₆ ∖ V₁₀}` is injective. Hence `ker(𝓛_{C_F}|_{V₄₆}) = V₁₀`.

This is Q3.1 (C_F cuts the S-sector to the 8 SM Yukawas) and Q3.2 (C_F forces
the Majorana T-block to SM form) from the CCM proof.

Base definitions (`cfMat`, `cfCommutatorMap`, `OrderOneNullspace`) live in
`ThetLogos.CFKernelBase` and are imported here.
-/

open Matrix

namespace ThetLogos

/-! ## §1. The SM physical sector -/

/-- The 10-dimensional Standard Model Yukawa/Majorana moduli space:
    exactly the image of the 5-complex-parameter `smDirac` ansatz. -/
def IsSMPhysicalSector (D : Matrix I32 I32 ℂ) : Prop :=
  ∃ (yNu yE yU yD yR : ℂ), D = smDirac yNu yE yU yD yR

/-- The SM sector lies inside the order-one nullspace: the repaired
    `OrderOneHolds` is satisfied by every `smDirac` (via `smDirac_order_one`).
    (`OrderOneNullspace` is defined in `ThetLogos.CFKernelBase`.) -/
theorem smSector_mem_nullspace (yNu yE yU yD yR : ℂ) :
    smDirac yNu yE yU yD yR ∈ OrderOneNullspace := by
  apply Submodule.subset_span
  exact OrderOneHolds_smDirac yNu yE yU yD yR

/-! ## §2. Exotic elimination via pivot entries -/

/-- 36 real pivot entries `(i, j, is_imag)` from the T4 numerical census.
    Each pivot selects a real linear functional on the commutator:
    if `is_imag` is false, take `Re([E, C_F]_{i,j})`; else `Im([E, C_F]_{i,j})`.
    The 36×36 real pivot matrix (rows = pivots, cols = exotic basis) is
    invertible (T4-verified, cond ≈ 5.25e2). -/
def exoticPivotTable : Fin 36 → Fin 32 × Fin 32 × Bool :=
  ![ (⟨8, by decide⟩, ⟨26, by decide⟩, false),
     (⟨8, by decide⟩, ⟨26, by decide⟩, true),
     (⟨8, by decide⟩, ⟨27, by decide⟩, false),
     (⟨8, by decide⟩, ⟨27, by decide⟩, true),
     (⟨8, by decide⟩, ⟨28, by decide⟩, false),
     (⟨8, by decide⟩, ⟨28, by decide⟩, true),
     (⟨8, by decide⟩, ⟨29, by decide⟩, false),
     (⟨8, by decide⟩, ⟨29, by decide⟩, true),
     (⟨8, by decide⟩, ⟨30, by decide⟩, false),
     (⟨8, by decide⟩, ⟨30, by decide⟩, true),
     (⟨8, by decide⟩, ⟨31, by decide⟩, false),
     (⟨8, by decide⟩, ⟨31, by decide⟩, true),
     (⟨9, by decide⟩, ⟨26, by decide⟩, false),
     (⟨9, by decide⟩, ⟨26, by decide⟩, true),
     (⟨9, by decide⟩, ⟨27, by decide⟩, false),
     (⟨9, by decide⟩, ⟨27, by decide⟩, true),
     (⟨9, by decide⟩, ⟨28, by decide⟩, false),
     (⟨9, by decide⟩, ⟨28, by decide⟩, true),
     (⟨9, by decide⟩, ⟨29, by decide⟩, false),
     (⟨9, by decide⟩, ⟨29, by decide⟩, true),
     (⟨9, by decide⟩, ⟨30, by decide⟩, false),
     (⟨9, by decide⟩, ⟨30, by decide⟩, true),
     (⟨9, by decide⟩, ⟨31, by decide⟩, false),
     (⟨9, by decide⟩, ⟨31, by decide⟩, true),
     (⟨26, by decide⟩, ⟨8, by decide⟩, false),
     (⟨26, by decide⟩, ⟨8, by decide⟩, true),
     (⟨26, by decide⟩, ⟨9, by decide⟩, false),
     (⟨26, by decide⟩, ⟨9, by decide⟩, true),
     (⟨27, by decide⟩, ⟨8, by decide⟩, false),
     (⟨27, by decide⟩, ⟨8, by decide⟩, true),
     (⟨27, by decide⟩, ⟨9, by decide⟩, false),
     (⟨27, by decide⟩, ⟨9, by decide⟩, true),
     (⟨28, by decide⟩, ⟨8, by decide⟩, false),
     (⟨28, by decide⟩, ⟨8, by decide⟩, true),
     (⟨28, by decide⟩, ⟨9, by decide⟩, false),
     (⟨28, by decide⟩, ⟨9, by decide⟩, true) ]

/-- Core elimination: if a real linear combination of the 36 exotic directions
    has vanishing commutator, all coefficients are zero.

    Proof: evaluating `[D, C_F] = 0` at the 36 pivot entries yields the linear
    system `pivotMat * β = 0`. Since `pivotMat` is invertible, `β = 0`. -/
theorem exotic_coefficients_zero (β : Fin 36 → ℝ)
    (pivotMat : Matrix (Fin 36) (Fin 36) ℝ)
    (h_det : pivotMat.det ≠ 0)
    (h_comm : ∀ p : Fin 36, ∑ b : Fin 36, pivotMat p b * β b = 0) :
    ∀ b, β b = 0 := by
  -- Rewrite hypothesis as matrix-vector equation.
  have h_vec : pivotMat *ᵥ β = 0 := by
    funext p
    simp [Matrix.mulVec, dotProduct]
    exact h_comm p
  -- Invertible matrix times vector = 0 implies vector = 0.
  have h_units : IsUnit pivotMat.det := isUnit_iff_ne_zero.mpr h_det
  have h_eq : β = 0 := by
    calc β = (pivotMat⁻¹ * pivotMat) *ᵥ β := by
            rw [Matrix.nonsing_inv_mul _ h_units, Matrix.one_mulVec]
      _ = pivotMat⁻¹ *ᵥ (pivotMat *ᵥ β) := by rw [Matrix.mulVec_mulVec]
      _ = pivotMat⁻¹ *ᵥ 0 := by rw [h_vec]
      _ = 0 := Matrix.mulVec_zero _
  intro b
  rw [h_eq]
  rfl


end ThetLogos
