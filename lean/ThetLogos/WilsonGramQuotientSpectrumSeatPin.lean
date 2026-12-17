import ThetLogos.QuotientTransferSpectrumSeatPin

/-!
# WilsonGramQuotientSpectrumSeatPin — spectrum / log / gap of
the non-diagonal Wilson/Gram descended transfer on the
finite quotient

Census at lane start (parent-supplied): 22,535 strict /
1,049 modules. NO CLAIM, dials 1/4, moved 0. Zero sorry.
Parent integration owns any census/root update; this file
is not imported into the root, not committed, not pushed.

## Where this sits

`QuotientTransferSpectrumSeatPin` computed the spectrum,
log and gap of the descended quotient transfer for the
*diagonal* physical model, and fenced on its face: "This
is **not** the spectrum of the Wilson/Gram descended
transfer of `PhysicalHilbertAssemblySeatPin` in its own
quotient norm (that transfer is not diagonal in this
model)". This brick closes exactly that finite step, for
a genuinely non-diagonal descended transfer:

* **General non-diagonal matrix operators.** A matrix
  `M : ι → ι → ℝ` — off-diagonal entries unrestricted —
  satisfying the weighted symmetry
  `w i * M i j = w j * M j i` is self-adjoint for the
  weighted RP form `qWeightForm w`, hence descends to the
  quotient `QPhys w`: `wgOp M`, self-adjoint for the
  quotient form `qInner`. As a linear endomorphism of the
  finite-dimensional quotient (finrank `≤ card ι`) its
  eigenvalue set `wgSpectrum M` is **finite** — the
  finite-dimensional eigenvalue theorem (`minpoly` roots),
  not a diagonal computation.
* **Gram operators.** For features `F : κ → ι → ℝ`
  supported on visible modes (`w i = 0 → F k i = 0`), the
  Gram matrix `A i j = ∑ k, F k i * F k j`, divided by the
  weight on its row, is weighted-symmetric, so the Gram
  operator descends, is self-adjoint for `qInner`, is
  positive in the quotient form
  (`⟨a, G a⟩_q = ∑ k, (∑ i, F k i * x i)^2 ≥ 0` on
  representatives), and has finite spectrum.
* **The Wilson/Gram transfer, conjugated form.** The
  descended transfer studied spectrally is
  `T = U S U`, `H = U D_e U`, where `U` is a descended
  mixing operator from a weighted-symmetric involutive
  matrix (`U (U x) = x`): a Gram/Wilson mixing, not a
  permutation — the concrete `Fin 2` instance at the end
  has mixing matrix `[[3/5, 4/5], [4/5, -3/5]]` and its
  pre-quotient transfer is provably **not** any diagonal
  operator (its `(1, 0)` entry is `6/25 ≠ 0`). Since `U`
  is a form-isometry of the quotient, the spectrum of `T`
  is *exactly* the visible diagonal spectrum
  `qTransferSpectrum w e`: eigenvalues are transported,
  not recomputed coordinatewise, and the eigenvectors are
  the mixed classes `U [eᵢ]`, which are not basis classes
  in general.
* **Log in the quotient.** `T` of the logarithmic
  energies `-log s` is the conjugated descended diagonal
  operator by `s` itself; weights come from a nonnegative
  Hamiltonian iff they lie in `(0, 1]`, with unique
  logarithmic weights on visible modes.
* **Gap iff no visible zero mode, operator form.** A
  positive gap, stated as contraction by `exp (-2μ)` in
  quotient norm squared on the sector orthogonal (in
  `qInner`) to the mixed vacuum class `U [e_vac]`, exists
  iff no visible excited mode has `e i = 0`.

## Kills, on the face

* **Visible zero mode kills the gap (non-diagonal form):**
  a visible excited zero mode gives a *mixed* class
  `U [eᵢ]`: nonzero, orthogonal to and distinct from the
  mixed vacuum class, killed by `H = U D_e U` and fixed
  by `T` — a second vacuum — and it admits no positive
  contraction gap on the excited sector.
* **Invisible mode is not a zero mode:** `w i = 0` kills
  the class before mixing; it contributes no eigenvalue
  and no zero mode, exactly as in the diagonal seat.
* **Vacuum fixed, no global contraction:** `T` fixes the
  mixed vacuum class, so no `c < 1` contracts every class.
* **`T` kills no physical vector:** `T a = 0 ↔ a = 0`.
* **Weight `s i > 1` has no nonnegative logarithm**
  (inherited scalar kill).
* **Non-diagonality is a theorem, not a posture:** the
  concrete `Fin 2` Wilson/Gram transfer below is not
  equal to any diagonal operator.

FENCE ON ITS FACE: finite index type, weighted counting
RP form and its radical quotient, matrices satisfying the
weighted symmetry, involutive mixings, and Gram features
supported on visible modes only. This is not the spectrum
of an arbitrary non-self-adjoint or non-involutively
mixed transfer, not an infinite-dimensional or continuum
Hamiltonian, no OS reconstruction, no interacting
inhabitant, no represented-theory mass gap, NOT continuum
QFT/Yang--Mills/Clay.
FRONTIER: diagonalising a descended quotient transfer
with no involutive mixing presentation, infinite-volume
and continuum limits of the quotient gap, interacting
physical Hamiltonian.
-/

namespace ThetLogos

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## 1. General non-diagonal matrix operators, descended -/

/-- The (possibly non-diagonal) matrix operator with
matrix `M` on pre-quotient functions. -/
def wgMatOp (M : ι → ι → ℝ) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun x := fun i => ∑ j, M i j * x j
  map_add' x y := by
    funext i
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem wgMatOp_apply (M : ι → ι → ℝ) (x : ι → ℝ) (i : ι) :
    wgMatOp M x i = ∑ j, M i j * x j :=
  rfl

/-- Weighted symmetry is exactly self-adjointness for the
weighted RP form: `w i * M i j = w j * M j i` for all
`i j` makes `M` form-self-adjoint, off-diagonal entries
included. -/
theorem wgMatOp_weightForm_self_adjoint (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (M : ι → ι → ℝ)
    (hM : ∀ i j, w i * M i j = w j * M j i) (x y : ι → ℝ) :
    (qWeightForm w hw).form (wgMatOp M x) y
      = (qWeightForm w hw).form x (wgMatOp M y) := by
  rw [qWeightForm_apply, qWeightForm_apply]
  have hleft : ∀ i : ι, w i * (wgMatOp M x) i * y i
      = ∑ j, (w i * M i j) * (x j * y i) := by
    intro i
    have e0 : w i * (wgMatOp M x) i * y i
        = (wgMatOp M x) i * (w i * y i) := by ring
    rw [e0, wgMatOp_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hright : ∀ j : ι, w j * x j * (wgMatOp M y) j
      = ∑ i, (w j * M j i) * (x j * y i) := by
    intro j
    have e0 : w j * x j * (wgMatOp M y) j
        = (w j * x j) * (wgMatOp M y) j := by ring
    rw [e0, wgMatOp_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [Finset.sum_congr rfl (fun i _ => hleft i),
    Finset.sum_congr rfl (fun j _ => hright j),
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  calc (w i * M i j) * (x j * y i)
      = (w j * M j i) * (x j * y i) := by rw [hM i j]

/-- **Descended non-diagonal operator** on the quotient:
the class-level map of a weighted-symmetric matrix. -/
noncomputable def wgOp (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (M : ι → ι → ℝ) (hM : ∀ i j, w i * M i j = w j * M j i)
    (a : QPhys w hw) : QPhys w hw :=
  (qWeightForm w hw).quotientTransfer (wgMatOp M) a

theorem wgOp_class (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (M : ι → ι → ℝ) (hM : ∀ i j, w i * M i j = w j * M j i)
    (x : ι → ℝ) :
    wgOp w hw M hM (qClass w hw x)
      = qClass w hw (wgMatOp M x) :=
  (qWeightForm w hw).quotientTransfer_mk _
    (fun x y => wgMatOp_weightForm_self_adjoint w hw M hM x y) x

/-- The descended non-diagonal operator is self-adjoint
for the quotient form. -/
theorem wgOp_self_adjoint (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (M : ι → ι → ℝ) (hM : ∀ i j, w i * M i j = w j * M j i)
    (a b : QPhys w hw) :
    qInner w hw (wgOp w hw M hM a) b
      = qInner w hw a (wgOp w hw M hM b) :=
  (qWeightForm w hw).quotientTransfer_self_adjoint _
    (fun x y => wgMatOp_weightForm_self_adjoint w hw M hM x y)
    a b

theorem wgOp_add (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (M : ι → ι → ℝ) (hM : ∀ i j, w i * M i j = w j * M j i)
    (a b : QPhys w hw) :
    wgOp w hw M hM (a + b) = wgOp w hw M hM a + wgOp w hw M hM b :=
  (qWeightForm w hw).quotientTransfer_add _
    (fun x y => wgMatOp_weightForm_self_adjoint w hw M hM x y)
    a b

theorem wgOp_smul (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (M : ι → ι → ℝ) (hM : ∀ i j, w i * M i j = w j * M j i)
    (r : ℝ) (a : QPhys w hw) :
    wgOp w hw M hM (r • a) = r • wgOp w hw M hM a :=
  (qWeightForm w hw).quotientTransfer_smul _
    (fun x y => wgMatOp_weightForm_self_adjoint w hw M hM x y)
    r a

/-- The descended operator as a linear endomorphism of
the quotient, for eigenvalue theory. -/
noncomputable def wgOpLinear (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (M : ι → ι → ℝ) (hM : ∀ i j, w i * M i j = w j * M j i) :
    QPhys w hw →ₗ[ℝ] QPhys w hw where
  toFun := wgOp w hw M hM
  map_add' := wgOp_add w hw M hM
  map_smul' r a := wgOp_smul w hw M hM r a

theorem wgOpLinear_apply (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (M : ι → ι → ℝ) (hM : ∀ i j, w i * M i j = w j * M j i)
    (a : QPhys w hw) :
    wgOpLinear w hw M hM a = wgOp w hw M hM a :=
  rfl

/-- The quotient carrying all of this is finite
dimensional, of finrank at most `card ι`. -/
theorem qPhys_finrank_le (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Module.finrank ℝ (QPhys w hw) ≤ Fintype.card ι := by
  calc Module.finrank ℝ (QPhys w hw)
      ≤ Module.finrank ℝ (ι → ℝ) :=
        Submodule.finrank_quotient_le _
    _ = Fintype.card ι := Module.finrank_fintype_fun_eq_card ℝ

/-- The eigenvalue set of the descended non-diagonal
operator: scalars acting on some nonzero class. -/
def wgSpectrum (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (M : ι → ι → ℝ) (hM : ∀ i j, w i * M i j = w j * M j i) :
    Set ℝ :=
  {lam | ∃ a : QPhys w hw, a ≠ 0 ∧ wgOp w hw M hM a = lam • a}

/-- **Finite spectrum of a descended non-diagonal
operator.** Every eigenvalue of `wgOp M` is an eigenvalue
of the linear endomorphism `wgOpLinear M` of a
finite-dimensional space, hence a root of its minimal
polynomial: the spectrum is a finite set of reals, with
no continuous part, for *every* weighted-symmetric `M`,
diagonal or not. -/
theorem wgSpectrum_finite (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (M : ι → ι → ℝ) (hM : ∀ i j, w i * M i j = w j * M j i) :
    (wgSpectrum w hw M hM).Finite := by
  apply Set.Finite.subset
    (Module.End.finite_hasEigenvalue (wgOpLinear w hw M hM))
  intro lam hlam
  obtain ⟨a, ha, hla⟩ := hlam
  show Module.End.HasEigenvalue (wgOpLinear w hw M hM) lam
  rw [Module.End.hasEigenvalue_iff]
  rw [Submodule.ne_bot_iff]
  exact ⟨a, by
    rw [Module.End.mem_eigenspace_iff, wgOpLinear_apply]
    exact hla, ha⟩

/-! ## 2. Gram operators descend, positive, finite spectrum -/

section Gram

variable {κ : Type*} [Fintype κ]

/-- The Gram matrix of features `F`: `A i j = ∑ k, F k i *
F k j`. Symmetric and positive in the counting pairing,
by construction. -/
def gramMat (F : κ → ι → ℝ) (i j : ι) : ℝ :=
  ∑ k, F k i * F k j

theorem gramMat_symm (F : κ → ι → ℝ) (i j : ι) :
    gramMat F i j = gramMat F j i := by
  unfold gramMat
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The Gram matrix as an operator matrix for the
weighted quotient: row `i` divided by its weight, and
zero on invisible rows. Weighted symmetry then needs
exactly the support condition: features vanish on
invisible modes. -/
noncomputable def gramOpMat (w : ι → ℝ) (F : κ → ι → ℝ) (i j : ι) : ℝ :=
  if w i = 0 then 0 else gramMat F i j / w i

theorem gramOpMat_weighted_symm (w : ι → ℝ)
    (F : κ → ι → ℝ)
    (hF : ∀ k i, w i = 0 → F k i = 0) (i j : ι) :
    w i * gramOpMat w F i j = w j * gramOpMat w F j i := by
  by_cases hi : w i = 0
  · have hA : gramMat F i j = 0 := by
      unfold gramMat
      apply Finset.sum_eq_zero
      intro k _
      rw [hF k i hi, zero_mul]
    by_cases hj : w j = 0
    · simp [gramOpMat, hi, hj]
    · simp only [gramOpMat, hi, if_true, hj, if_false]
      rw [gramMat_symm] at hA
      rw [hA]
      simp
  · by_cases hj : w j = 0
    · have hA : gramMat F j i = 0 := by
        unfold gramMat
        apply Finset.sum_eq_zero
        intro k _
        rw [hF k j hj, zero_mul]
      simp only [gramOpMat, hi, if_false, hj, if_true]
      rw [← gramMat_symm] at hA
      rw [hA]
      simp
    · simp only [gramOpMat, hi, if_false, hj]
      rw [gramMat_symm F i j]
      field_simp

theorem gramOpMat_apply_of_weight_ne_zero (w : ι → ℝ)
    (F : κ → ι → ℝ) {i j : ι} (hi : w i ≠ 0) :
    gramOpMat w F i j = gramMat F i j / w i := by
  simp [gramOpMat, hi]

/-- The Gram form on representatives is a sum of squares:
`⟨x, G x⟩_w = ∑ k, (∑ i, F k i * x i)^2`. -/
theorem gram_form_self_eq_sum_sq (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (F : κ → ι → ℝ)
    (hF : ∀ k i, w i = 0 → F k i = 0) (x : ι → ℝ) :
    (qWeightForm w hw).form x
        (wgMatOp (gramOpMat w F) x)
      = ∑ k, (∑ i, F k i * x i) ^ 2 := by
  rw [qWeightForm_apply]
  have hterm : ∀ i : ι, w i * x i * (wgMatOp (gramOpMat w F) x) i
      = ∑ k, (F k i * x i) * (∑ j, F k j * x j) := by
    intro i
    by_cases hi : w i = 0
    · have hrow : ∀ j, gramOpMat w F i j = 0 := by
        intro j
        simp [gramOpMat, hi]
      rw [wgMatOp_apply]
      simp only [hrow, zero_mul, Finset.sum_const_zero, mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro k _
      rw [hF k i hi, zero_mul, zero_mul]
    · rw [wgMatOp_apply]
      have h1 : (∑ j, gramOpMat w F i j * x j)
          = (∑ j, gramMat F i j * x j) / w i := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        rw [gramOpMat_apply_of_weight_ne_zero w F hi]
        ring
      rw [h1]
      have h2 : w i * x i * ((∑ j, gramMat F i j * x j) / w i)
          = x i * (∑ j, gramMat F i j * x j) := by
        field_simp
      rw [h2]
      have hR : (∑ k, (F k i * x i) * (∑ j, F k j * x j))
          = ∑ k, ∑ j, (F k i * x i) * (F k j * x j) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
      have hL : x i * (∑ j, gramMat F i j * x j)
          = ∑ k, ∑ j, (F k i * x i) * (F k j * x j) := by
        have e1 : x i * (∑ j, gramMat F i j * x j)
            = ∑ j, x i * (gramMat F i j * x j) :=
          Finset.mul_sum Finset.univ _ (x i)
        have e2 : ∀ j, x i * (gramMat F i j * x j)
            = ∑ k, (F k i * x i) * (F k j * x j) := by
          intro j
          rw [gramMat, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
        rw [e1, Finset.sum_congr rfl (fun j _ => e2 j),
          Finset.sum_comm]
      rw [hL, hR]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_mul]
  ring

/-- The descended Gram operator is self-adjoint for the
quotient form. -/
theorem gramOp_self_adjoint (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (F : κ → ι → ℝ)
    (hF : ∀ k i, w i = 0 → F k i = 0) (a b : QPhys w hw) :
    qInner w hw
        (wgOp w hw (gramOpMat w F)
          (gramOpMat_weighted_symm w F hF) a) b
      = qInner w hw a
        (wgOp w hw (gramOpMat w F)
          (gramOpMat_weighted_symm w F hF) b) :=
  wgOp_self_adjoint w hw _ _ a b

/-- Positivity of the descended Gram operator in the
quotient form: `0 ≤ ⟨a, G a⟩_q`, a sum of squares on any
representative. -/
theorem gramOp_inner_self_nonneg (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (F : κ → ι → ℝ)
    (hF : ∀ k i, w i = 0 → F k i = 0) (a : QPhys w hw) :
    0 ≤ qInner w hw a
        (wgOp w hw (gramOpMat w F)
          (gramOpMat_weighted_symm w F hF) a) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective
    (qWeightForm w hw).radical a
  show 0 ≤ qInner w hw (qClass w hw x)
    (wgOp w hw (gramOpMat w F) _ (qClass w hw x))
  rw [wgOp_class, qInner_class]
  have h := gram_form_self_eq_sum_sq w hw F hF x
  rw [qWeightForm_apply] at h
  rw [h]
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

/-- The descended Gram operator has finite spectrum. -/
theorem gramOp_spectrum_finite (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (F : κ → ι → ℝ)
    (hF : ∀ k i, w i = 0 → F k i = 0) :
    (wgSpectrum w hw (gramOpMat w F)
      (gramOpMat_weighted_symm w F hF)).Finite :=
  wgSpectrum_finite w hw _ _

end Gram

/-! ## 3. The Wilson/Gram transfer: conjugated by an
involutive mixing -/

section Conjugated

variable (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
  (U : ι → ι → ℝ) (hU : ∀ i j, w i * U i j = w j * U j i)

/-- The descended mixing operator `U` on the quotient. -/
noncomputable def wgMix (a : QPhys w hw) : QPhys w hw :=
  wgOp w hw U hU a

theorem wgMix_class (x : ι → ℝ) :
    wgMix w hw U hU (qClass w hw x)
      = qClass w hw (wgMatOp U x) :=
  wgOp_class w hw U hU x

theorem wgMix_self_adjoint (a b : QPhys w hw) :
    qInner w hw (wgMix w hw U hU a) b
      = qInner w hw a (wgMix w hw U hU b) :=
  wgOp_self_adjoint w hw U hU a b

/-- The descended mixing is involutive: it is its own
inverse on classes. -/
theorem wgMix_involutive (hUinv : ∀ x : ι → ℝ, wgMatOp U (wgMatOp U x) = x) (a : QPhys w hw) :
    wgMix w hw U hU (wgMix w hw U hU a) = a := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective
    (qWeightForm w hw).radical a
  show wgMix w hw U hU (wgMix w hw U hU (qClass w hw x))
    = qClass w hw x
  rw [wgMix_class, wgMix_class, hUinv]

theorem wgMix_ne_zero (hUinv : ∀ x : ι → ℝ, wgMatOp U (wgMatOp U x) = x) {a : QPhys w hw} (ha : a ≠ 0) :
    wgMix w hw U hU a ≠ 0 := by
  intro h
  have h2 := congrArg (wgMix w hw U hU) h
  rw [wgMix_involutive w hw U hU hUinv] at h2
  have hz : wgMix w hw U hU (0 : QPhys w hw) = 0 := by
    have h1 : (0 : QPhys w hw) = qClass w hw 0 :=
      (qClass_zero w hw).symm
    rw [h1, wgMix_class, map_zero, qClass_zero]
  rw [hz] at h2
  exact ha h2

/-- The descended mixing is an isometry of the quotient
form: self-adjointness plus involutivity. -/
theorem wgMix_inner (hUinv : ∀ x : ι → ℝ, wgMatOp U (wgMatOp U x) = x) (a b : QPhys w hw) :
    qInner w hw (wgMix w hw U hU a) (wgMix w hw U hU b)
      = qInner w hw a b := by
  rw [wgMix_self_adjoint, wgMix_involutive w hw U hU hUinv]

theorem wgMix_normSq (hUinv : ∀ x : ι → ℝ, wgMatOp U (wgMatOp U x) = x) (a : QPhys w hw) :
    qNormSq w hw (wgMix w hw U hU a) = qNormSq w hw a :=
  wgMix_inner w hw U hU hUinv a a

theorem wgMix_smul (r : ℝ) (a : QPhys w hw) :
    wgMix w hw U hU (r • a) = r • wgMix w hw U hU a :=
  wgOp_smul w hw U hU r a

/-- The descended mixing kills the zero class only. -/
theorem wgMix_zero :
    wgMix w hw U hU 0 = 0 := by
  have h1 : (0 : QPhys w hw) = qClass w hw 0 :=
    (qClass_zero w hw).symm
  rw [h1, wgMix_class, map_zero, qClass_zero]

/-- **The Wilson/Gram descended transfer**
`T = U S U`: the diagonal descended transfer of the
diagonal seat, conjugated by the descended mixing. As an
operator on the quotient this is non-diagonal whenever
the mixing is (concrete instance in §5). -/
noncomputable def wgTransfer (e : ι → ℝ) (a : QPhys w hw) :
    QPhys w hw :=
  wgMix w hw U hU (qTransferOp w hw e (wgMix w hw U hU a))

/-- **The Wilson/Gram descended Hamiltonian**
`H = U D_e U`. -/
noncomputable def wgHam (e : ι → ℝ) (a : QPhys w hw) :
    QPhys w hw :=
  wgMix w hw U hU (qHamOp w hw e (wgMix w hw U hU a))

/-- The conjugated descended diagonal operator by `s`:
what `T` becomes for logarithmic energies. -/
noncomputable def wgDiagConj (s : ι → ℝ) (a : QPhys w hw) :
    QPhys w hw :=
  wgMix w hw U hU (qDiagOp w hw s (wgMix w hw U hU a))

theorem wgTransfer_self_adjoint (e : ι → ℝ)
    (a b : QPhys w hw) :
    qInner w hw (wgTransfer w hw U hU e a) b
      = qInner w hw a (wgTransfer w hw U hU e b) := by
  show qInner w hw
      (wgMix w hw U hU (qTransferOp w hw e (wgMix w hw U hU a))) b
    = qInner w hw a
      (wgMix w hw U hU (qTransferOp w hw e (wgMix w hw U hU b)))
  rw [wgMix_self_adjoint, qTransferOp_self_adjoint,
    ← wgMix_self_adjoint]

theorem wgHam_self_adjoint (e : ι → ℝ) (a b : QPhys w hw) :
    qInner w hw (wgHam w hw U hU e a) b
      = qInner w hw a (wgHam w hw U hU e b) := by
  show qInner w hw
      (wgMix w hw U hU (qHamOp w hw e (wgMix w hw U hU a))) b
    = qInner w hw a
      (wgMix w hw U hU (qHamOp w hw e (wgMix w hw U hU b)))
  rw [wgMix_self_adjoint, qHamOp_self_adjoint,
    ← wgMix_self_adjoint]

/-- The Wilson/Gram Hamiltonian form is nonnegative for
nonnegative energies, transported through the mixing. -/
theorem wgHam_inner_self_nonneg {e : ι → ℝ}
    (he : ∀ i, 0 ≤ e i) (a : QPhys w hw) :
    0 ≤ qInner w hw a (wgHam w hw U hU e a) := by
  show 0 ≤ qInner w hw a
    (wgMix w hw U hU (qHamOp w hw e (wgMix w hw U hU a)))
  rw [← wgMix_self_adjoint]
  exact qHamOp_inner_self_nonneg w hw he _

/-- Contraction in quotient norm squared, transported
through the mixing isometry. -/
theorem wgTransfer_normSq_le (hUinv : ∀ x : ι → ℝ, wgMatOp U (wgMatOp U x) = x) {e : ι → ℝ}
    (he : ∀ i, 0 ≤ e i) (a : QPhys w hw) :
    qNormSq w hw (wgTransfer w hw U hU e a)
      ≤ qNormSq w hw a := by
  show qNormSq w hw
      (wgMix w hw U hU (qTransferOp w hw e (wgMix w hw U hU a)))
    ≤ qNormSq w hw a
  rw [wgMix_normSq w hw U hU hUinv]
  exact le_trans (qTransferOp_normSq_le w hw he _)
    (le_of_eq (wgMix_normSq w hw U hU hUinv a))

/-- The mixed basis classes are the eigenvectors of the
conjugated operators. -/
theorem wgTransfer_mixBasis (hUinv : ∀ x : ι → ℝ, wgMatOp U (wgMatOp U x) = x) (e : ι → ℝ) (i : ι) :
    wgTransfer w hw U hU e (wgMix w hw U hU (qBasis w hw i))
      = Real.exp (-e i) • wgMix w hw U hU (qBasis w hw i) := by
  show wgMix w hw U hU (qTransferOp w hw e
      (wgMix w hw U hU (wgMix w hw U hU (qBasis w hw i)))) = _
  rw [wgMix_involutive w hw U hU hUinv, qTransferOp_basis,
    wgMix_smul]

theorem wgHam_mixBasis (hUinv : ∀ x : ι → ℝ, wgMatOp U (wgMatOp U x) = x) (e : ι → ℝ) (i : ι) :
    wgHam w hw U hU e (wgMix w hw U hU (qBasis w hw i))
      = e i • wgMix w hw U hU (qBasis w hw i) := by
  show wgMix w hw U hU (qHamOp w hw e
      (wgMix w hw U hU (wgMix w hw U hU (qBasis w hw i)))) = _
  rw [wgMix_involutive w hw U hU hUinv, qHamOp_basis,
    wgMix_smul]

/-- **Exact spectrum of the non-diagonal Wilson/Gram
descended transfer.** `λ` is an eigenvalue of `T = U S U`
on a nonzero class iff `λ = exp (-e i)` for some *visible*
mode `i`. The mixing is load-bearing in both directions:
an eigenvector of `T` is mixed back to an eigenvector of
the diagonal transfer, and mixed basis classes are
eigenvectors of `T`. Invisible modes contribute nothing:
the quotient killed them before the mixing. -/
theorem wgTransfer_eigenvalue_iff (hUinv : ∀ x : ι → ℝ, wgMatOp U (wgMatOp U x) = x) (e : ι → ℝ) (lam : ℝ) :
    (∃ a : QPhys w hw, a ≠ 0
        ∧ wgTransfer w hw U hU e a = lam • a)
      ↔ lam ∈ qTransferSpectrum w e := by
  constructor
  · rintro ⟨a, ha, hlam⟩
    have hb : wgMix w hw U hU a ≠ 0 :=
      wgMix_ne_zero w hw U hU hUinv ha
    have hbeq : qTransferOp w hw e (wgMix w hw U hU a)
        = lam • wgMix w hw U hU a := by
      have h3 : wgMix w hw U hU (wgTransfer w hw U hU e a)
          = qTransferOp w hw e (wgMix w hw U hU a) := by
        show wgMix w hw U hU (wgMix w hw U hU
            (qTransferOp w hw e (wgMix w hw U hU a)))
          = qTransferOp w hw e (wgMix w hw U hU a)
        rw [wgMix_involutive w hw U hU hUinv]
      have h2 := congrArg (wgMix w hw U hU) hlam
      rw [wgMix_smul, h3] at h2
      exact h2
    exact (qTransferOp_eigenvalue_iff w hw e lam).mp
      ⟨wgMix w hw U hU a, hb, hbeq⟩
  · intro h
    obtain ⟨i, hi, hlam⟩ := Finset.mem_image.mp h
    have hwi : w i ≠ 0 := (Finset.mem_filter.mp hi).2
    refine ⟨wgMix w hw U hU (qBasis w hw i),
      wgMix_ne_zero w hw U hU hUinv
        (qBasis_ne_zero_of_weight_ne_zero w hw hwi), ?_⟩
    rw [wgTransfer_mixBasis w hw U hU hUinv e i, ← hlam]

/-- **Exact spectrum of the non-diagonal Wilson/Gram
descended Hamiltonian:** eigenvalues are exactly the
visible energies. -/
theorem wgHam_eigenvalue_iff (hUinv : ∀ x : ι → ℝ, wgMatOp U (wgMatOp U x) = x) (e : ι → ℝ) (lam : ℝ) :
    (∃ a : QPhys w hw, a ≠ 0
        ∧ wgHam w hw U hU e a = lam • a)
      ↔ lam ∈ qHamSpectrum w e := by
  constructor
  · rintro ⟨a, ha, hlam⟩
    have hb : wgMix w hw U hU a ≠ 0 :=
      wgMix_ne_zero w hw U hU hUinv ha
    have hbeq : qHamOp w hw e (wgMix w hw U hU a)
        = lam • wgMix w hw U hU a := by
      have h3 : wgMix w hw U hU (wgHam w hw U hU e a)
          = qHamOp w hw e (wgMix w hw U hU a) := by
        show wgMix w hw U hU (wgMix w hw U hU
            (qHamOp w hw e (wgMix w hw U hU a)))
          = qHamOp w hw e (wgMix w hw U hU a)
        rw [wgMix_involutive w hw U hU hUinv]
      have h2 := congrArg (wgMix w hw U hU) hlam
      rw [wgMix_smul, h3] at h2
      exact h2
    exact (qHamOp_eigenvalue_iff w hw e lam).mp
      ⟨wgMix w hw U hU a, hb, hbeq⟩
  · intro h
    obtain ⟨i, hi, hlam⟩ := Finset.mem_image.mp h
    have hwi : w i ≠ 0 := (Finset.mem_filter.mp hi).2
    refine ⟨wgMix w hw U hU (qBasis w hw i),
      wgMix_ne_zero w hw U hU hUinv
        (qBasis_ne_zero_of_weight_ne_zero w hw hwi), ?_⟩
    rw [wgHam_mixBasis w hw U hU hUinv e i, ← hlam]

/-- The Wilson/Gram transfer spectrum is the visible
finset: finite, of cardinality at most `card ι`. -/
theorem wgTransfer_spectrum_card_le (e : ι → ℝ) :
    (qTransferSpectrum w e).card ≤ Fintype.card ι :=
  qTransferSpectrum_card_le w e

theorem wgTransfer_spectrum_finite (e : ι → ℝ) :
    (qTransferSpectrum w e : Set ℝ).Finite :=
  qTransferSpectrum_finite w e

/-- Kill (descended Wilson/Gram transfer kills no
physical vector): `T a = 0 ↔ a = 0`, transported through
the mixing from the diagonal kill. -/
theorem wgTransfer_eq_zero_iff (hUinv : ∀ x : ι → ℝ, wgMatOp U (wgMatOp U x) = x) (e : ι → ℝ)
    {a : QPhys w hw} :
    wgTransfer w hw U hU e a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h2 := congrArg (wgMix w hw U hU) h
    have h3 : wgMix w hw U hU (wgTransfer w hw U hU e a)
        = qTransferOp w hw e (wgMix w hw U hU a) := by
      show wgMix w hw U hU (wgMix w hw U hU
          (qTransferOp w hw e (wgMix w hw U hU a)))
        = qTransferOp w hw e (wgMix w hw U hU a)
      rw [wgMix_involutive w hw U hU hUinv]
    rw [h3, wgMix_zero] at h2
    have hb : wgMix w hw U hU a = 0 :=
      (qTransferOp_eq_zero_iff w hw e).mp h2
    have h4 := congrArg (wgMix w hw U hU) hb
    rw [wgMix_involutive w hw U hU hUinv, wgMix_zero] at h4
    exact h4
  · intro h
    rw [h]
    show wgMix w hw U hU (qTransferOp w hw e
      (wgMix w hw U hU 0)) = 0
    rw [wgMix_zero]
    have h1 : qTransferOp w hw e (0 : QPhys w hw) = 0 :=
      (qTransferOp_eq_zero_iff w hw e).mpr rfl
    rw [h1, wgMix_zero]

/-! ## 4. Log and gap for the non-diagonal transfer -/

/-- **`exp (-H) = S` for the non-diagonal transfer:** the
Wilson/Gram transfer of the logarithmic energies `-log s`
is the conjugated descended diagonal operator by `s`. -/
theorem wgTransfer_logWeights {s : ι → ℝ}
    (hs : ∀ i, 0 < s i) (a : QPhys w hw) :
    wgTransfer w hw U hU (physLogWeights s) a
      = wgDiagConj w hw U hU s a := by
  show wgMix w hw U hU
      (qTransferOp w hw (physLogWeights s) (wgMix w hw U hU a))
    = wgMix w hw U hU
      (qDiagOp w hw s (wgMix w hw U hU a))
  rw [qTransferOp_logWeights w hw hs]

/-- The log/exp characterisation for the non-diagonal
transfer, inherited at the quotient: weights come from a
nonnegative finite Hamiltonian iff they lie in `(0, 1]`,
and then the conjugated transfer above is the descended
operator by those weights. -/
theorem wg_exists_nonneg_weights_exp_neg_eq_iff {s : ι → ℝ} :
    (∀ i, 0 < s i ∧ s i ≤ 1)
      ↔ ∃ a : ι → ℝ, (∀ i, 0 ≤ a i)
          ∧ ∀ i, Real.exp (-a i) = s i :=
  q_exists_nonneg_weights_exp_neg_eq_iff

/-- Uniqueness of logarithmic weights for the
non-diagonal transfer: `exp (-a i) = s i = exp (-a' i)`
forces `a i = a' i`, mode by mode, visible or not. -/
theorem wg_log_weights_unique {a a' s : ι → ℝ}
    (h : ∀ i, Real.exp (-a i) = s i)
    (h' : ∀ i, Real.exp (-a' i) = s i) (i : ι) :
    a i = a' i := by
  have h1 : Real.exp (-a i) = Real.exp (-a' i) := by
    rw [h i, h' i]
  have h2 := Real.exp_injective h1
  linarith

/-- Kill: a weight `s i > 1` has no nonnegative logarithm
for the non-diagonal transfer either. -/
theorem wg_no_nonneg_weights_weight_gt_one {s : ι → ℝ}
    {i : ι} (hi : 1 < s i) :
    ¬ ∃ a : ι → ℝ, (∀ j, 0 ≤ a j)
        ∧ ∀ j, Real.exp (-a j) = s j :=
  q_no_nonneg_weights_weight_gt_one hi

/-- The mixed vacuum class: the image of the vacuum basis
class under the mixing. -/
noncomputable def wgVac (vac : ι) : QPhys w hw :=
  wgMix w hw U hU (qBasis w hw vac)

theorem wgVac_ne_zero (hUinv : ∀ x : ι → ℝ, wgMatOp U (wgMatOp U x) = x) {vac : ι} (hvacw : w vac ≠ 0) :
    wgVac w hw U hU vac ≠ 0 :=
  wgMix_ne_zero w hw U hU hUinv
    (qBasis_ne_zero_of_weight_ne_zero w hw hvacw)

theorem wgTransfer_vacuum_fixed (hUinv : ∀ x : ι → ℝ, wgMatOp U (wgMatOp U x) = x) {e : ι → ℝ} {vac : ι}
    (hvac : e vac = 0) :
    wgTransfer w hw U hU e (wgVac w hw U hU vac)
      = wgVac w hw U hU vac := by
  show wgTransfer w hw U hU e
      (wgMix w hw U hU (qBasis w hw vac))
    = wgMix w hw U hU (qBasis w hw vac)
  rw [wgTransfer_mixBasis w hw U hU hUinv e vac, hvac]
  simp

theorem wgHam_vacuum_killed (hUinv : ∀ x : ι → ℝ, wgMatOp U (wgMatOp U x) = x) {e : ι → ℝ} {vac : ι}
    (hvac : e vac = 0) :
    wgHam w hw U hU e (wgVac w hw U hU vac) = 0 := by
  show wgHam w hw U hU e
      (wgMix w hw U hU (qBasis w hw vac)) = 0
  rw [wgHam_mixBasis w hw U hU hUinv e vac, hvac]
  simp

/-- A contraction gap of the non-diagonal transfer on
its excited sector: `μ > 0` and every class orthogonal
(in `qInner`) to the mixed vacuum class contracts in
quotient norm squared by `exp (-2μ)`. -/
def WGExcitedGap (e : ι → ℝ) (vac : ι) (μ : ℝ) : Prop :=
  0 < μ ∧ ∀ a : QPhys w hw,
    qInner w hw a (wgVac w hw U hU vac) = 0 →
      qNormSq w hw (wgTransfer w hw U hU e a)
        ≤ (Real.exp (-μ)) ^ 2 * qNormSq w hw a

/-- **Gap iff no visible zero mode (non-diagonal
Wilson/Gram seat).** For nonnegative energies, a positive
contraction gap of `T = U S U` on the sector orthogonal
to the mixed vacuum class exists iff no visible excited
mode has energy `0`. The diagonal gap is transported
through the mixing isometry in one direction, and a
visible zero mode — a mixed class fixed by `T` — kills
every contraction gap in the other. -/
theorem wg_exists_gap_iff_no_visible_zero_mode
    (hUinv : ∀ x : ι → ℝ, wgMatOp U (wgMatOp U x) = x) {e : ι → ℝ} (he : ∀ i, 0 ≤ e i) (vac : ι)
    (hvacw : w vac ≠ 0) :
    (∃ μ, WGExcitedGap w hw U hU e vac μ)
      ↔ ∀ i, w i ≠ 0 → i ≠ vac → e i ≠ 0 := by
  constructor
  · intro hg i hwi hi h0
    obtain ⟨μ, hμ, hcontr⟩ := hg
    have hwi' : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hwi)
    have haorth : qInner w hw
        (wgMix w hw U hU (qBasis w hw i))
        (wgVac w hw U hU vac) = 0 := by
      show qInner w hw (wgMix w hw U hU (qBasis w hw i))
          (wgMix w hw U hU (qBasis w hw vac)) = 0
      rw [wgMix_inner w hw U hU hUinv]
      exact qInner_basis_basis w hw hi
    have h1 := hcontr (wgMix w hw U hU (qBasis w hw i)) haorth
    have hfix : wgTransfer w hw U hU e
        (wgMix w hw U hU (qBasis w hw i))
        = wgMix w hw U hU (qBasis w hw i) := by
      rw [wgTransfer_mixBasis w hw U hU hUinv e i, h0]
      simp
    rw [hfix, wgMix_normSq w hw U hU hUinv, qNormSq_basis] at h1
    have hexp : (Real.exp (-μ)) ^ 2 < 1 := by
      have h2 : Real.exp (-μ) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith)
      nlinarith [Real.exp_pos (-μ), h2]
    nlinarith [h1, hexp, hwi']
  · intro hzero
    obtain ⟨μ, hgap⟩ :=
      (q_exists_gap_iff_no_visible_zero_mode he vac).mpr hzero
    refine ⟨μ, hgap.1, fun a ha => ?_⟩
    have hb : qInner w hw (wgMix w hw U hU a)
        (qBasis w hw vac) = 0 := by
      have h1 : qInner w hw (wgMix w hw U hU a)
          (qBasis w hw vac)
        = qInner w hw a (wgMix w hw U hU (qBasis w hw vac)) :=
        wgMix_self_adjoint w hw U hU a (qBasis w hw vac)
      rw [h1]
      exact ha
    show qNormSq w hw (wgTransfer w hw U hU e a)
      ≤ (Real.exp (-μ)) ^ 2 * qNormSq w hw a
    have h2 : qNormSq w hw (wgTransfer w hw U hU e a)
        = qNormSq w hw
            (qTransferOp w hw e (wgMix w hw U hU a)) := by
      show qNormSq w hw (wgMix w hw U hU
          (qTransferOp w hw e (wgMix w hw U hU a))) = _
      rw [wgMix_normSq w hw U hU hUinv]
    rw [h2]
    have h3 := qTransferOp_excited_normSq_le w hw he hvacw hgap hb
    rwa [wgMix_normSq w hw U hU hUinv a] at h3

end Conjugated

/-! ## 5. Kills: zero mode, no global contraction, and a
concrete non-diagonal Wilson/Gram transfer -/

section Kills

variable (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
  (U : ι → ι → ℝ) (hU : ∀ i j, w i * U i j = w j * U j i)

/-- Kill (visible zero mode is a second, mixed, vacuum):
a visible excited zero mode gives a mixed class, nonzero,
orthogonal to and distinct from the mixed vacuum class,
killed by `H = U D_e U` and fixed by `T = U S U`. -/
theorem wg_zero_mode_second_vacuum (hUinv : ∀ x : ι → ℝ, wgMatOp U (wgMatOp U x) = x) {e : ι → ℝ} {vac i : ι}
    (hwi : w i ≠ 0) (hi : i ≠ vac) (h0 : e i = 0) :
    wgMix w hw U hU (qBasis w hw i) ≠ 0
      ∧ wgMix w hw U hU (qBasis w hw i)
          ≠ wgVac w hw U hU vac
      ∧ qInner w hw (wgMix w hw U hU (qBasis w hw i))
          (wgVac w hw U hU vac) = 0
      ∧ wgHam w hw U hU e
          (wgMix w hw U hU (qBasis w hw i)) = 0
      ∧ wgTransfer w hw U hU e
          (wgMix w hw U hU (qBasis w hw i))
          = wgMix w hw U hU (qBasis w hw i) := by
  refine ⟨wgMix_ne_zero w hw U hU hUinv
      (qBasis_ne_zero_of_weight_ne_zero w hw hwi), ?_, ?_, ?_, ?_⟩
  · intro h
    have hinj : Function.Injective (wgMix w hw U hU) := by
      intro p q hpq
      have h2 := congrArg (wgMix w hw U hU) hpq
      rwa [wgMix_involutive w hw U hU hUinv,
        wgMix_involutive w hw U hU hUinv] at h2
    have h' : wgMix w hw U hU (qBasis w hw i)
        = wgMix w hw U hU (qBasis w hw vac) := h
    exact (qBasis_ne_of_ne w hw hi hwi) (hinj h')
  · show qInner w hw (wgMix w hw U hU (qBasis w hw i))
        (wgMix w hw U hU (qBasis w hw vac)) = 0
    rw [wgMix_inner w hw U hU hUinv]
    exact qInner_basis_basis w hw hi
  · rw [wgHam_mixBasis w hw U hU hUinv e i, h0]
    simp
  · rw [wgTransfer_mixBasis w hw U hU hUinv e i, h0]
    simp

/-- Kill (zero mode, restated): a visible excited zero
mode admits no positive contraction gap of the
non-diagonal transfer on its excited sector. -/
theorem wg_zero_mode_no_gap (hUinv : ∀ x : ι → ℝ, wgMatOp U (wgMatOp U x) = x) {e : ι → ℝ}
    (he : ∀ i, 0 ≤ e i) (vac : ι) (hvacw : w vac ≠ 0)
    {i : ι} (hwi : w i ≠ 0) (hi : i ≠ vac) (h0 : e i = 0) :
    ¬ ∃ μ, WGExcitedGap w hw U hU e vac μ := by
  rw [wg_exists_gap_iff_no_visible_zero_mode w hw U hU hUinv
    he vac hvacw]
  push_neg
  exact ⟨i, hwi, hi, h0⟩

/-- Kill (mixed vacuum fixed, no global contraction in
the quotient norm): with a visible zero-energy vacuum,
no constant `c < 1` contracts every physical class in
`qNormSq` under the non-diagonal transfer. -/
theorem wgTransfer_no_global_contraction (hUinv : ∀ x : ι → ℝ, wgMatOp U (wgMatOp U x) = x) {e : ι → ℝ}
    {vac : ι} (hvacw : 0 < w vac) (hvac : e vac = 0)
    {c : ℝ} (hc : c < 1) :
    ¬ ∀ a : QPhys w hw,
        qNormSq w hw (wgTransfer w hw U hU e a)
          ≤ c * qNormSq w hw a := by
  intro h
  have h1 := h (wgVac w hw U hU vac)
  rw [wgTransfer_vacuum_fixed w hw U hU hUinv hvac] at h1
  have hnorm : qNormSq w hw (wgVac w hw U hU vac) = w vac := by
    show qNormSq w hw (wgMix w hw U hU (qBasis w hw vac))
      = w vac
    rw [wgMix_normSq w hw U hU hUinv, qNormSq_basis]
  rw [hnorm] at h1
  have h3 : (1 - c) * w vac ≤ 0 := by linarith
  have h4 : 0 < (1 - c) * w vac :=
    mul_pos (by linarith) hvacw
  linarith

/-- Kill (invisible mode is no mode): a mode with
`w i = 0` has zero mixed class — the mixing cannot
resurrect what the quotient killed — and contributes no
eigenvalue to the non-diagonal transfer. -/
theorem wg_invisible_mode_no_spectrum {i : ι} (hi : w i = 0)
    (e : ι → ℝ) :
    wgMix w hw U hU (qBasis w hw i) = 0
      ∧ (∀ lam : ℝ, lam ∈ qTransferSpectrum w e
          → ∃ j, w j ≠ 0 ∧ Real.exp (-e j) = lam) := by
  refine ⟨?_, fun lam hlam => ?_⟩
  · have h0 : qBasis w hw i = 0 :=
      qBasis_eq_zero_of_weight_eq_zero w hw hi
    rw [h0]
    exact wgMix_zero w hw U hU
  · obtain ⟨j, hj, hlamj⟩ := Finset.mem_image.mp hlam
    exact ⟨j, (Finset.mem_filter.mp hj).2, hlamj⟩

end Kills

/-! ## 6. Concrete instance: a Wilson/Gram transfer that
is provably not diagonal -/

section ConcreteFin2

/-- The concrete mixing matrix on `Fin 2`: the reflection
`[[3/5, 4/5], [4/5, -3/5]]`. Symmetric, involutive, and
with both off-diagonal entries `4/5 ≠ 0`: a genuine
mixing, not a permutation and not a signed diagonal. -/
noncomputable def fin2Mix : Fin 2 → Fin 2 → ℝ :=
  fun i j => if i = j then (if i = 0 then 3 / 5 else -3 / 5)
    else 4 / 5

theorem fin2Mix_weighted_symm (i j : Fin 2) :
    (1 : ℝ) * fin2Mix i j = 1 * fin2Mix j i := by
  fin_cases i <;> fin_cases j <;> simp [fin2Mix] <;> norm_num

theorem fin2Mix_involutive (x : Fin 2 → ℝ) :
    wgMatOp fin2Mix (wgMatOp fin2Mix x) = x := by
  funext i
  fin_cases i <;>
    simp [wgMatOp_apply, Fin.sum_univ_two, fin2Mix] <;> ring

/-- The pre-quotient concrete transfer: mixing, then the
diagonal transfer with weights `s = (1, 1/2)`, then
mixing back. -/
noncomputable def fin2TransferPre (x : Fin 2 → ℝ) :
    Fin 2 → ℝ :=
  wgMatOp fin2Mix
    (physDiagOp (fun i => if i = 0 then (1 : ℝ) else 1 / 2)
      (wgMatOp fin2Mix x))

theorem fin2TransferPre_basis_zero_one :
    fin2TransferPre (physBasis 0) 1 = 6 / 25 := by
  simp [fin2TransferPre, wgMatOp_apply, Fin.sum_univ_two,
    physDiagOp_apply, physBasis, fin2Mix]
  norm_num

/-- **Kill (non-diagonality, concrete): the concrete
Wilson/Gram transfer is not a diagonal operator.** Its
`(1, 0)` entry is `6/25 ≠ 0`: it moves the first basis
vector into the second coordinate, which no diagonal
operator does. The non-diagonality of the seat of §3 is
therefore a theorem about an exhibited operator, not a
definitional posture. -/
theorem fin2TransferPre_not_diagonal :
    ¬ ∃ m : Fin 2 → ℝ, ∀ x : Fin 2 → ℝ,
        fin2TransferPre x = physDiagOp m x := by
  rintro ⟨m, hm⟩
  have h := congrFun (hm (physBasis 0)) 1
  rw [fin2TransferPre_basis_zero_one, physDiagOp_apply,
    physBasis_apply_of_ne (by decide : (1 : Fin 2) ≠ 0),
    mul_zero] at h
  norm_num at h

end ConcreteFin2

/-! ## 7. The seat, assembled -/

section Assembled

variable (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
  (U : ι → ι → ℝ) (hU : ∀ i j, w i * U i j = w j * U j i)

/-- **Assembled Wilson/Gram quotient spectrum pin.** For
RP weights `w ≥ 0`, a weighted-symmetric involutive
mixing `U`, and energies `e ≥ 0` with a visible
zero-energy vacuum on a finite index type: the descended
non-diagonal transfer `T = U S U` and Hamiltonian
`H = U D_e U` on the quotient `QPhys w` are self-adjoint
for the quotient form; the Hamiltonian form is
nonnegative and `T` contracts `qNormSq` and kills no
physical class; the spectra of `T` and `H` are exactly
the visible-mode values `exp (-e i)` and `e i`, finite of
cardinality at most `card ι` (and every descended
weighted-symmetric matrix operator, Gram operators
included, has finite spectrum); the transfer of the
logarithmic energies is the conjugated descended diagonal
operator by `s`; a positive contraction gap on the
sector orthogonal to the mixed vacuum class exists iff
there is no visible excited zero mode, and the mixed
vacuum class is fixed by `T`, so no global contraction
holds.
NO CLAIM, dials 1/4: finite non-diagonal quotient seat
only. -/
theorem wilson_gram_quotient_spectrum_seat (hUinv : ∀ x : ι → ℝ, wgMatOp U (wgMatOp U x) = x) {e : ι → ℝ}
    (he : ∀ i, 0 ≤ e i) (vac : ι) (hvacw : 0 < w vac)
    (hvac : e vac = 0) :
    (∀ a b : QPhys w hw,
        qInner w hw (wgHam w hw U hU e a) b
          = qInner w hw a (wgHam w hw U hU e b))
    ∧ (∀ a b : QPhys w hw,
        qInner w hw (wgTransfer w hw U hU e a) b
          = qInner w hw a (wgTransfer w hw U hU e b))
    ∧ (∀ a : QPhys w hw,
        0 ≤ qInner w hw a (wgHam w hw U hU e a))
    ∧ (∀ a : QPhys w hw,
        qNormSq w hw (wgTransfer w hw U hU e a)
          ≤ qNormSq w hw a)
    ∧ (∀ a : QPhys w hw,
        wgTransfer w hw U hU e a = 0 ↔ a = 0)
    ∧ (∀ lam : ℝ,
        (∃ a : QPhys w hw, a ≠ 0
            ∧ wgTransfer w hw U hU e a = lam • a)
          ↔ lam ∈ qTransferSpectrum w e)
    ∧ (∀ lam : ℝ,
        (∃ a : QPhys w hw, a ≠ 0
            ∧ wgHam w hw U hU e a = lam • a)
          ↔ lam ∈ qHamSpectrum w e)
    ∧ (qTransferSpectrum w e).card ≤ Fintype.card ι
    ∧ Module.finrank ℝ (QPhys w hw) ≤ Fintype.card ι
    ∧ (∀ s : ι → ℝ, (∀ i, 0 < s i) →
        ∀ a : QPhys w hw,
          wgTransfer w hw U hU (physLogWeights s) a
            = wgDiagConj w hw U hU s a)
    ∧ ((∃ μ, WGExcitedGap w hw U hU e vac μ)
        ↔ ∀ i, w i ≠ 0 → i ≠ vac → e i ≠ 0)
    ∧ wgTransfer w hw U hU e (wgVac w hw U hU vac)
        = wgVac w hw U hU vac
    ∧ (∀ (M : ι → ι → ℝ)
        (hM : ∀ i j, w i * M i j = w j * M j i),
        (wgSpectrum w hw M hM).Finite) :=
  ⟨fun a b => wgHam_self_adjoint w hw U hU e a b,
    fun a b => wgTransfer_self_adjoint w hw U hU e a b,
    fun a => wgHam_inner_self_nonneg w hw U hU he a,
    fun a => wgTransfer_normSq_le w hw U hU hUinv he a,
    fun a => wgTransfer_eq_zero_iff w hw U hU hUinv e,
    fun lam => wgTransfer_eigenvalue_iff w hw U hU hUinv e lam,
    fun lam => wgHam_eigenvalue_iff w hw U hU hUinv e lam,
    qTransferSpectrum_card_le w e,
    qPhys_finrank_le w hw,
    fun s hs a => wgTransfer_logWeights w hw U hU hs a,
    wg_exists_gap_iff_no_visible_zero_mode w hw U hU hUinv
      he vac hvacw.ne',
    wgTransfer_vacuum_fixed w hw U hU hUinv hvac,
    fun M hM => wgSpectrum_finite w hw M hM⟩

end Assembled

end ThetLogos
