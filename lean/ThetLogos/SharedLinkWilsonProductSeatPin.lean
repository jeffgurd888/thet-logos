import ThetLogos.HigherDimWilsonExpansionSeatPin

/-!
# SharedLinkWilsonProductSeatPin — finite products of Wilson
plaquettes sharing one link, Gram-crossing products, pooled
coupling, transfer positivity

**NO CLAIM. Dials 1/4, moved 0. Separate lane file: not imported
into the root, not committed, not pushed, no census change.
Zero sorry target.**

This closes, at the finite seat, the frontier named in
`HigherDimWilsonExpansionSeatPin`: "Products over plaquettes
with shared links … remain FRONTIER". The shared-link case is
the one where the product does **not** factor over independent
link variables: every plaquette in the family is evaluated at
the *same* group element `g` (the shared link), resp. at the
same crossing element `x⁻¹ * y`.

## The seat, stated exactly

* `P` is a finite plaquette index type, `ρ` is one
  `UnitaryMatrixRep G α` (the shared link carries one
  representation; plaquettes differ only by coupling), and
  `β : P → ℝ` is the coupling family.
* The shared-link product weight is
  `W g = ∏ p, exp (β p * Re (tr ρ g))`.
* Its transfer kernel is `K x y = W (x⁻¹ * y)`.

## What is proved

* **Pooling, exactly**: the product over the shared link is a
  single exponential Wilson weight at the pooled coupling
  `∑ p, β p`. A shared link pools couplings; it neither
  duplicates the link variable nor drops a plaquette.
* **Gram-crossing products**: features with Gram crossing
  multiply and take powers inside the Gram class (tensor
  features), so product weights built from Gram-crossing
  features keep Gram crossing — the product step the
  higher-dimensional seat used for one trace, stated for
  arbitrary features.
* **Transfer positivity**: the shared-link kernel is PSD at
  every finite point configuration, and in `kernelQuadForm`
  form on a finite group, whenever the **pooled** coupling
  `∑ p, β p ≥ 0`. Individual couplings may be negative.
* Pointwise strict positivity for every coupling family,
  the diagonal value `exp ((∑ β) * card α)`, two-sided
  exponential bounds from `|tr ρ g| ≤ card α`, Hermitian
  symmetry of the kernel, `β = 0` normalization, and
  pooled-sign reciprocity.

## Kills, on the face

* **Undercount kill (shared ≠ single)**: two plaquettes with
  couplings `(1, 1)` sharing a link do **not** collapse to
  the single plaquette `(1, 0)`: at the identity for
  `diag (1, sign)` the weights are `exp 4 ≠ exp 2`. Sharing
  a link does not drop a plaquette.
* **Endpoint double-count kill**: the crossing kernel is
  **not** the product of its endpoint diagonals:
  `K 1 u ≠ K 1 1 * K u u` for the nontrivial `u` (values
  `1 ≠ exp 4 * exp 4`). The shared link enters once, as
  `x⁻¹ * y`, never once per endpoint.
* **Total-sign kill (load-bearing)**: for the pooled
  coupling `-2` (family `(-1, -1)`) on `diag (1, sign)`,
  the weight is still pointwise strictly positive, yet the
  transfer quadratic form on `F = (1, -1)` is exactly
  `2 * exp (-4) - 2 < 0`. The sign that transfer positivity
  consumes is the sign of the **pooled** coupling.
* **Individual-sign kill**: per-plaquette `β p ≥ 0` is
  **not** necessary: the family `(2, -1)` has a negative
  plaquette coupling and pooled coupling `1 ≥ 0`, hence a
  PSD transfer kernel for every observable. On a shared
  link, signs pool.

## Fence / frontier

One representation on one shared link, plaquettes differing
only by coupling; the product is over a finite family at a
single group element. Distinct representations per
plaquette, products over *distinct* (unshared) links with
their own crossing variables, reflection positivity for the
interacting lattice measure assembled from such products,
the continuum limit, Osterwalder–Schrader reconstruction,
and the Yang–Mills mass gap remain FRONTIER, none claimed
or implied.
-/

namespace ThetLogos

open Finset

section SharedLink

variable {G α P : Type} [Group G] [Fintype α] [DecidableEq α]
  [Fintype P]

/-! ## Trace facts used at this seat -/

/-- The trace at the identity is the dimension:
`tr ρ 1 = card α`, from `ρ 1 = I`. -/
theorem unitaryRep_trace_one (ρ : UnitaryMatrixRep G α) :
    ρ.trace 1 = (Fintype.card α : ℂ) := by
  unfold UnitaryMatrixRep.trace
  rw [Finset.sum_congr rfl (g := fun _ : α => (1 : ℂ))
    (fun i _ => by rw [ρ.one_ax i i]; simp)]
  simp

/-- Inversion conjugates the trace: `tr ρ g⁻¹ = conj (tr ρ g)`,
entrywise from `ρ g⁻¹ = (ρ g)†`. -/
theorem unitaryRep_trace_inv_conj (ρ : UnitaryMatrixRep G α)
    (g : G) :
    ρ.trace g⁻¹ = (starRingEnd ℂ) (ρ.trace g) := by
  unfold UnitaryMatrixRep.trace
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => ρ.inv_ax g i i

/-- Hence inversion preserves the real part of the trace,
the only trace data the Wilson weight sees. -/
theorem unitaryRep_trace_re_inv (ρ : UnitaryMatrixRep G α)
    (g : G) :
    (ρ.trace g⁻¹).re = (ρ.trace g).re := by
  rw [unitaryRep_trace_inv_conj, Complex.conj_re]

/-! ## Gram crossing is closed under products and powers -/

/-- **Product of Gram-crossing features has Gram crossing**,
with tensor-product features. This is the product step for
crossing kernels of product weights, stated for arbitrary
features rather than only for trace monomials. -/
theorem gramCrossing_mul {Φ Ψ : G → ℂ}
    (hΦ : HasGramCrossing Φ) (hΨ : HasGramCrossing Ψ) :
    HasGramCrossing (fun g => Φ g * Ψ g) := by
  obtain ⟨S, hS, ψ, hψ⟩ := hΦ
  obtain ⟨T, hT, φ, hφ⟩ := hΨ
  refine ⟨S × T, inferInstance, fun p => ψ p.1 * φ p.2,
    fun x y => ?_⟩
  show Φ (x⁻¹ * y) * Ψ (x⁻¹ * y) = _
  rw [hψ x y, hφ x y]
  exact hdGramKernel_mul ψ φ x y

/-- The constant `1` feature has Gram crossing, with the
one-point Gram family. -/
theorem gramCrossing_one :
    HasGramCrossing (fun _ : G => (1 : ℂ)) := by
  refine ⟨Unit, inferInstance, fun _ _ => 1, fun x y => ?_⟩
  simp [hdGramKernel]

/-- **Powers of a Gram-crossing feature have Gram crossing**,
by induction through the product step. -/
theorem gramCrossing_pow {Φ : G → ℂ} (hΦ : HasGramCrossing Φ)
    (n : ℕ) :
    HasGramCrossing (fun g => (Φ g) ^ n) := by
  induction n with
  | zero => simpa using gramCrossing_one (G := G)
  | succ n ih =>
      simpa only [pow_succ] using gramCrossing_mul ih hΦ

/-! ## The shared-link product weight and pooling -/

/-- The shared-link product weight: a finite product of
exponential Wilson weights, all evaluated at the **same**
link variable `g`. -/
noncomputable def sharedLinkWeight (β : P → ℝ)
    (ρ : UnitaryMatrixRep G α) (g : G) : ℂ :=
  ∏ p, hdWilsonWeight (β p) ρ g

/-- Its transfer kernel `K x y = W (x⁻¹ * y)`: the shared
link enters once, as the single crossing element. -/
noncomputable def sharedLinkKernel (β : P → ℝ)
    (ρ : UnitaryMatrixRep G α) (x y : G) : ℂ :=
  sharedLinkWeight β ρ (x⁻¹ * y)

/-- **Pooling**: the shared-link product is exactly the
single exponential Wilson weight at the pooled coupling
`∑ p, β p`. Proof is `∏ exp = exp ∑` plus
`(∑ β) * Re tr = ∑ (β * Re tr)`. -/
theorem sharedLinkWeight_eq_total (β : P → ℝ)
    (ρ : UnitaryMatrixRep G α) (g : G) :
    sharedLinkWeight β ρ g
      = hdWilsonWeight (∑ p, β p) ρ g := by
  unfold sharedLinkWeight hdWilsonWeight expWilsonWeight
  rw [← Complex.ofReal_prod, ← Real.exp_sum]
  congr 1
  congr 1
  rw [Finset.sum_mul]

/-- The shared-link kernel is the product of the individual
plaquette transfer kernels at the same crossing element. -/
theorem sharedLinkKernel_eq_prod (β : P → ℝ)
    (ρ : UnitaryMatrixRep G α) (x y : G) :
    sharedLinkKernel β ρ x y
      = ∏ p, hdWilsonKernel (β p) ρ x y :=
  Finset.prod_congr rfl fun _p _ => rfl

/-- The shared-link kernel is the higher-dimensional Wilson
kernel at the pooled coupling. -/
theorem sharedLinkKernel_eq_total (β : P → ℝ)
    (ρ : UnitaryMatrixRep G α) (x y : G) :
    sharedLinkKernel β ρ x y
      = hdWilsonKernel (∑ p, β p) ρ x y :=
  sharedLinkWeight_eq_total β ρ (x⁻¹ * y)

/-- Pointwise strict positivity of the product weight for
every coupling family: it is a real exponential. (This does
not give transfer positivity — see the total-sign kill.) -/
theorem sharedLinkWeight_pos (β : P → ℝ)
    (ρ : UnitaryMatrixRep G α) (g : G) :
    0 < (sharedLinkWeight β ρ g).re
      ∧ (sharedLinkWeight β ρ g).im = 0 := by
  rw [sharedLinkWeight_eq_total]
  exact expWilsonWeight_pos _ _ _

/-- A single pooled weight at the identity:
`exp ((pooled β) * card α)`. -/
theorem hdWilsonWeight_one_eq (S : ℝ) (ρ : UnitaryMatrixRep G α) :
    hdWilsonWeight S ρ 1
      = ((Real.exp (S * Fintype.card α) : ℝ) : ℂ) := by
  unfold hdWilsonWeight expWilsonWeight
  rw [unitaryRep_trace_one]
  simp

/-- The product weight at the identity is
`exp ((∑ β) * card α)`: every plaquette contributes its
coupling, the dimension enters once. -/
theorem sharedLinkWeight_one (β : P → ℝ)
    (ρ : UnitaryMatrixRep G α) :
    sharedLinkWeight β ρ 1
      = ((Real.exp ((∑ p, β p) * Fintype.card α) : ℝ) : ℂ) := by
  rw [sharedLinkWeight_eq_total]
  exact hdWilsonWeight_one_eq _ ρ

/-- At the zero coupling family the product weight is `1`. -/
theorem sharedLinkWeight_zero (ρ : UnitaryMatrixRep G α)
    (g : G) :
    sharedLinkWeight (fun _ : P => (0 : ℝ)) ρ g = 1 := by
  have hsum : (∑ p : P, (fun _ : P => (0 : ℝ)) p) = 0 := by simp
  rw [sharedLinkWeight_eq_total, hsum]
  unfold hdWilsonWeight
  exact expWilsonWeight_zero_beta _ _

/-- Negating every coupling reciprocates the product weight:
pooled-sign reciprocity, through `∑ (-β) = -∑ β`. -/
theorem sharedLinkWeight_neg (β : P → ℝ)
    (ρ : UnitaryMatrixRep G α) (g : G) :
    sharedLinkWeight (fun p => -β p) ρ g
      = (sharedLinkWeight β ρ g)⁻¹ := by
  rw [sharedLinkWeight_eq_total, sharedLinkWeight_eq_total,
    Finset.sum_neg_distrib]
  unfold hdWilsonWeight
  exact expWilsonWeight_neg_beta _ _ _

/-- Two-sided bound on the product weight from
`|tr ρ g| ≤ card α`, for nonnegative pooled coupling `S`:
`exp (-S * card α) ≤ W g ≤ exp (S * card α)` (real part). -/
theorem sharedLinkWeight_re_mem {β : P → ℝ} (hS : 0 ≤ ∑ p, β p)
    (ρ : UnitaryMatrixRep G α) (g : G) :
    Real.exp (-(∑ p, β p) * Fintype.card α)
        ≤ (sharedLinkWeight β ρ g).re
      ∧ (sharedLinkWeight β ρ g).re
        ≤ Real.exp ((∑ p, β p) * Fintype.card α) := by
  have hre : |(ρ.trace g).re| ≤ (Fintype.card α : ℝ) :=
    le_trans (Complex.abs_re_le_norm _) (ρ.trace_norm_le g)
  have habs : |(∑ p, β p) * (ρ.trace g).re|
      ≤ (∑ p, β p) * Fintype.card α := by
    rw [abs_mul, abs_of_nonneg hS]
    exact mul_le_mul_of_nonneg_left hre hS
  rw [sharedLinkWeight_eq_total]
  unfold hdWilsonWeight expWilsonWeight
  rw [Complex.ofReal_re]
  exact ⟨Real.exp_le_exp.mpr (by
      have h := (abs_le.mp habs).1
      linarith),
    Real.exp_le_exp.mpr (le_trans (le_abs_self _) habs)⟩

/-- Inversion invariance of the product weight, from
inversion invariance of `Re tr ρ`. -/
theorem sharedLinkWeight_inv (β : P → ℝ)
    (ρ : UnitaryMatrixRep G α) (g : G) :
    sharedLinkWeight β ρ g⁻¹ = sharedLinkWeight β ρ g := by
  rw [sharedLinkWeight_eq_total, sharedLinkWeight_eq_total]
  unfold hdWilsonWeight expWilsonWeight
  rw [unitaryRep_trace_re_inv]

/-- Constant diagonal of the shared-link kernel:
`K x x = exp ((∑ β) * card α)`. -/
theorem sharedLinkKernel_diag (β : P → ℝ)
    (ρ : UnitaryMatrixRep G α) (x : G) :
    sharedLinkKernel β ρ x x
      = ((Real.exp ((∑ p, β p) * Fintype.card α) : ℝ) : ℂ) := by
  rw [sharedLinkKernel_eq_total]
  unfold hdWilsonKernel
  rw [inv_mul_cancel]
  exact hdWilsonWeight_one_eq _ ρ

/-- The shared-link kernel is Hermitian: its values are
real exponentials and the crossing element inverts under
swapping the endpoints, which `Re tr ρ` does not see. -/
theorem sharedLinkKernel_hermitian (β : P → ℝ)
    (ρ : UnitaryMatrixRep G α) (x y : G) :
    (starRingEnd ℂ) (sharedLinkKernel β ρ x y)
      = sharedLinkKernel β ρ y x := by
  have harg : y⁻¹ * x = (x⁻¹ * y)⁻¹ := by group
  have h := sharedLinkWeight_pos β ρ (x⁻¹ * y)
  obtain ⟨z, hz⟩ : ∃ z : ℝ, sharedLinkWeight β ρ (x⁻¹ * y) = (z : ℂ) := by
    refine ⟨(sharedLinkWeight β ρ (x⁻¹ * y)).re, ?_⟩
    rw [← Complex.re_add_im (sharedLinkWeight β ρ (x⁻¹ * y)), h.2]
    simp
  unfold sharedLinkKernel
  rw [harg, sharedLinkWeight_inv, hz, Complex.conj_ofReal]

/-! ## Transfer positivity at the pooled sign -/

/-- **Transfer positivity of the shared-link product
kernel**, at every finite point configuration, whenever the
pooled coupling is nonnegative. No per-plaquette sign is
assumed: signs pool on a shared link. -/
theorem sharedLinkKernel_quadForm_nonneg {β : P → ℝ}
    (hβ : 0 ≤ ∑ p, β p) (ρ : UnitaryMatrixRep G α)
    {κ : Type*} [Fintype κ] (x : κ → G) (a : κ → ℂ) :
    0 ≤ (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * sharedLinkKernel β ρ (x k) (x l) * a l).re
      ∧ (∑ k, ∑ l, (starRingEnd ℂ) (a k)
          * sharedLinkKernel β ρ (x k) (x l) * a l).im = 0 := by
  have h := hdWilsonKernel_quadForm_nonneg hβ ρ x a
  simpa only [sharedLinkKernel_eq_total] using h

/-- Finite-group specialization in `kernelQuadForm` form. -/
theorem sharedLinkKernel_kernelQuadForm_nonneg [Fintype G]
    {β : P → ℝ} (hβ : 0 ≤ ∑ p, β p) (ρ : UnitaryMatrixRep G α)
    (F : G → ℂ) :
    0 ≤ (kernelQuadForm (sharedLinkKernel β ρ) F).re
      ∧ (kernelQuadForm (sharedLinkKernel β ρ) F).im = 0 := by
  have hfun : sharedLinkKernel β ρ
      = hdWilsonKernel (∑ p, β p) ρ :=
    funext fun x => funext fun y => sharedLinkKernel_eq_total β ρ x y
  rw [hfun]
  exact hdWilsonKernel_kernelQuadForm_nonneg hβ ρ F

end SharedLink

/-! ## Kills: concrete counterexamples on `diag (1, sign)` -/

section Kills

/-- **Kill (undercount): sharing a link does not drop a
plaquette.** On `Multiplicative (ZMod 2)` with
`diag (1, sign)`, the shared family `(1, 1)` at the identity
has weight `exp 4`, the family `(1, 0)` has weight `exp 2`,
and they differ. -/
theorem sharedLink_kill_undercount :
    sharedLinkWeight (P := Fin 2) (fun _ => (1 : ℝ)) diagTwoRep 1
      ≠ sharedLinkWeight (P := Fin 2)
          (fun p => if p = 0 then (1 : ℝ) else 0) diagTwoRep 1 := by
  rw [sharedLinkWeight_one, sharedLinkWeight_one]
  have hsum1 : (∑ _p : Fin 2, (1 : ℝ)) = 2 := by simp
  have hsum2 : (∑ p : Fin 2, (if p = 0 then (1 : ℝ) else 0)) = 1 := by
    simp
  rw [hsum1, hsum2]
  simp only [Fintype.card_fin]
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re] at hre
  push_cast at hre
  have hlt : Real.exp (1 * (2 : ℝ)) < Real.exp (2 * (2 : ℝ)) :=
    Real.exp_lt_exp.mpr (by norm_num)
  rw [hre] at hlt
  exact lt_irrefl _ hlt

/-- **Kill (endpoint double count): the shared link enters
once.** For the family `(1, 1)` on `diag (1, sign)`,
`K 1 u = 1` at the nontrivial `u`, while the product of
endpoint diagonals is `exp 4 * exp 4`. The kernel is not
built by counting the link once per endpoint. -/
theorem sharedLink_kill_endpoint_double_count :
    sharedLinkKernel (P := Fin 2) (fun _ => (1 : ℝ)) diagTwoRep
        1 (Multiplicative.ofAdd 1)
      ≠ sharedLinkKernel (P := Fin 2) (fun _ => (1 : ℝ)) diagTwoRep 1 1
        * sharedLinkKernel (P := Fin 2) (fun _ => (1 : ℝ)) diagTwoRep
            (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) := by
  have hsum : (∑ _p : Fin 2, (1 : ℝ)) = 2 := by simp
  have hleft : sharedLinkKernel (P := Fin 2) (fun _ => (1 : ℝ))
        diagTwoRep 1 (Multiplicative.ofAdd 1) = 1 := by
    rw [sharedLinkKernel_eq_total, hsum]
    unfold hdWilsonKernel
    rw [inv_one]
    exact hdWilsonWeight_diagTwo_nontrivial 2
  have hdiag : ∀ x : Multiplicative (ZMod 2),
      sharedLinkKernel (P := Fin 2) (fun _ => (1 : ℝ)) diagTwoRep x x
        = ((Real.exp 4 : ℝ) : ℂ) := by
    intro x
    rw [sharedLinkKernel_diag, hsum]
    show ((Real.exp (2 * (Fintype.card (Fin 2) : ℝ)) : ℝ) : ℂ) = _
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    congr 1
    congr 1
    norm_num
  rw [hleft, hdiag, hdiag]
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at hre
  have hpos : (0 : ℝ) < Real.exp 4 := Real.exp_pos _
  have hone : (1 : ℝ) < Real.exp 4 := by
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ < Real.exp 4 := Real.exp_lt_exp.mpr (by norm_num)
  nlinarith

/-- **Kill (total sign, load-bearing): the pooled sign is
the sign that matters.** For the family `(-1, -1)` on
`diag (1, sign)`: the pooled coupling is `-2`, the product
weight is still pointwise strictly positive, and the
transfer quadratic form on `F = (1, -1)` is exactly
`2 * exp (-4) - 2 < 0`. -/
theorem sharedLink_kill_total_sign_neg :
    (∀ g : Multiplicative (ZMod 2),
        0 < (sharedLinkWeight (P := Fin 2) (fun _ => (-1 : ℝ))
          diagTwoRep g).re)
      ∧ kernelQuadForm
          (sharedLinkKernel (P := Fin 2) (fun _ => (-1 : ℝ)) diagTwoRep)
          (fun x => if x = 1 then (1 : ℂ) else -1)
        = ((2 * Real.exp (-4) - 2 : ℝ) : ℂ)
      ∧ (kernelQuadForm
          (sharedLinkKernel (P := Fin 2) (fun _ => (-1 : ℝ)) diagTwoRep)
          (fun x => if x = 1 then (1 : ℂ) else -1)).re < 0 := by
  have hsum : (∑ _p : Fin 2, (-1 : ℝ)) = -2 := by simp
  have h := hd_kill_beta_neg (β := (-2 : ℝ)) (by norm_num)
  have hfun : sharedLinkKernel (P := Fin 2) (fun _ => (-1 : ℝ)) diagTwoRep
      = hdWilsonKernel (-2) diagTwoRep :=
    funext fun x => funext fun y => by
      rw [sharedLinkKernel_eq_total, hsum]
  have harg : (2 : ℝ) * (-2) = -4 := by norm_num
  refine ⟨fun g => ?_, ?_, ?_⟩
  · rw [sharedLinkWeight_eq_total, hsum]
    exact h.2.1 g
  · rw [hfun]
    have hq := h.2.2.1
    rw [harg] at hq
    exact hq
  · rw [hfun]
    exact h.2.2.2

/-- **Kill (individual sign not necessary): signs pool.**
The family `(2, -1)` on `Fin 2` has a strictly negative
second plaquette coupling, yet its pooled coupling is `1`
and its shared-link transfer kernel is PSD for every
observable on every finite group seat of `diag (1, sign)`
type — here stated for the finite group itself. -/
theorem sharedLink_kill_individual_sign_not_necessary :
    ∃ β : Fin 2 → ℝ, β 1 < 0 ∧ ∀ F : Multiplicative (ZMod 2) → ℂ,
      0 ≤ (kernelQuadForm (sharedLinkKernel β diagTwoRep) F).re
        ∧ (kernelQuadForm (sharedLinkKernel β diagTwoRep) F).im
          = 0 := by
  refine ⟨fun p => if p = 0 then (2 : ℝ) else -1, by simp, fun F => ?_⟩
  apply sharedLinkKernel_kernelQuadForm_nonneg _ diagTwoRep F
  have hsum : (∑ p : Fin 2, (if p = 0 then (2 : ℝ) else -1)) = 1 := by
    norm_num [Fin.sum_univ_two]
  rw [hsum]
  norm_num

end Kills

end ThetLogos
