import ThetLogos.TransferHamiltonianPhysicalSeatPin

/-!
# QuotientTransferSpectrumSeatPin — spectrum / log / gap of
the descended physical quotient transfer, in the quotient norm

Census at lane start (parent-supplied): 22,381 strict / 1,045
modules. NO CLAIM, dials 1/4, moved 0. Zero sorry.
Parent integration owns any census/root update; this file is
not imported into the root, not committed, not pushed.

## Where this sits

`TransferHamiltonianPhysicalSeatPin` computed the finite
spectrum, the logarithm and the gap criterion for the
*pre-quotient* diagonal operators on `ι → ℝ`, and named as
FRONTIER "diagonalising the descended quotient transfer
itself". `PhysicalHilbertAssemblySeatPin` descended a Gram
transfer to an RP radical quotient but computed no spectrum
of it and no gap in its quotient norm. This brick closes
exactly that finite step, for the diagonal physical model:

* **Quotient.** Modes carry RP weights `w i ≥ 0`. The form
  `⟨x, y⟩_w = ∑ i, w i * x i * y i` is a finite RP form; its
  radical is exactly the modes the quotient cannot see
  (`w i * x i = 0` for all `i`). The physical space is the
  quotient `QPhys w = (ι → ℝ) ⧸ radical`, with **quotient
  norm squared** `qNormSq a = quotientForm a a`, positive
  definite on classes.
* **Descended operators.** The diagonal Hamiltonian
  `H = physHamOp e` and transfer `S = physTransferOp e`
  (`e i ≥ 0`) are self-adjoint for the weighted form, hence
  descend: `qHamOp`, `qTransferOp` on `QPhys w`, acting on
  classes by acting on representatives, still self-adjoint
  for the quotient form.
* **Finite spectrum in the quotient.** Quotient basis
  classes `qBasis i` vanish iff `w i = 0` (invisible modes
  are killed by the quotient, whatever their energy), and
  for visible modes `S [eᵢ] = exp (-e i) • [eᵢ]`,
  `H [eᵢ] = e i • [eᵢ]`. Eigenvalues of the descended
  transfer are *exactly* the values `exp (-e i)` over
  visible modes: the descended spectrum `qTransferSpectrum`
  is a finset of cardinality at most `card ι` — finite, no
  continuous part, at this seat.
* **Log in the quotient.** For weights `0 < s i ≤ 1` the
  descended transfer of the logarithmic Hamiltonian
  `-log s` is the descended diagonal operator by `s`
  itself, acting on visible basis classes by `s i`.
* **Gap in the quotient norm iff no zero mode.** With a
  visible vacuum (`w vac ≠ 0`, `e vac = 0`): a positive gap
  over the *visible excited* modes exists iff no visible
  excited mode has `e i = 0`. Under a gap `μ`, every class
  orthogonal (in the quotient form) to the vacuum class
  contracts in quotient norm squared by `exp (-2μ)`.

## Kills, on the face

* **Zero mode kills the gap (quotient form):** a visible
  excited zero mode is a *nonzero* class, distinct from the
  vacuum class, fixed by the descended transfer and killed
  by the descended Hamiltonian — a second vacuum in the
  physical space — and it admits no positive gap.
* **Invisible mode is not a zero mode:** a mode with
  `w i = 0` has zero class; it pollutes neither the
  spectrum nor the gap, because the quotient already
  killed it. Only *visible* zero modes kill the gap.
* **Vacuum fixed, no global contraction:** the descended
  transfer fixes the (nonzero) vacuum class, so no
  `c < 1` contracts every class in the quotient norm.
* **Descended transfer kills no physical vector:**
  `S a = 0 ↔ a = 0` on the quotient; a vector-killing
  descended transfer would need an infinite energy or a
  zero RP weight on a visible mode — neither is a datum
  of this seat.
* **Weight `s i > 1` has no nonnegative logarithm**
  (pre-quotient kill, inherited): its only logarithmic
  weight is negative, visible or not.

FENCE ON ITS FACE: finite index type, diagonal operators,
weighted counting RP form and its radical quotient only.
This is **not** the spectrum of the Wilson/Gram descended
transfer of `PhysicalHilbertAssemblySeatPin` in its own
quotient norm (that transfer is not diagonal in this
model), not an infinite-dimensional or continuum
Hamiltonian, no OS reconstruction, no interacting
inhabitant, no represented-theory mass gap, NOT continuum
QFT/Yang--Mills/Clay.
FRONTIER: diagonalising a non-diagonal descended quotient
transfer, infinite-volume and continuum limits of the
quotient gap, interacting physical Hamiltonian.
-/

namespace ThetLogos

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The weighted RP form and its radical quotient -/

/-- The weighted counting RP form on pre-quotient physical
functions: modes weighted by their RP weights `w i ≥ 0`. -/
def qWeightForm (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    OSFiniteRPForm (ι → ℝ) where
  form x y := ∑ i, w i * x i * y i
  symm x y := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  add_left x y z := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [Pi.add_apply]
    ring
  smul_left r x y := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Pi.smul_apply, smul_eq_mul]
    ring
  rp x := by
    apply Finset.sum_nonneg
    intro i _
    have h : w i * x i * x i = w i * (x i * x i) := by ring
    rw [h]
    exact mul_nonneg (hw i) (mul_self_nonneg _)

theorem qWeightForm_apply (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x y : ι → ℝ) :
    (qWeightForm w hw).form x y = ∑ i, w i * x i * y i :=
  rfl

/-- The physical quotient space at this seat: pre-quotient
functions modulo the radical of the weighted RP form. -/
abbrev QPhys (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) : Type _ :=
  (ι → ℝ) ⧸ (qWeightForm w hw).radical

/-- The quotient (physical) inner product of two classes. -/
noncomputable def qInner (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (a b : QPhys w hw) : ℝ :=
  (qWeightForm w hw).quotientForm a b

/-- **Quotient norm squared:** the quotient form of a class
against itself. Positive definite on classes. -/
noncomputable def qNormSq (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (a : QPhys w hw) : ℝ :=
  qInner w hw a a

theorem qNormSq_nonneg (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (a : QPhys w hw) : 0 ≤ qNormSq w hw a :=
  (qWeightForm w hw).quotientForm_self_nonneg a

theorem qNormSq_eq_zero_iff (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (a : QPhys w hw) : qNormSq w hw a = 0 ↔ a = 0 :=
  (qWeightForm w hw).quotientForm_self_eq_zero_iff a

/-- The radical, exactly: a function is invisible to the
quotient iff every weighted component vanishes. -/
theorem q_mem_radical_iff (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {x : ι → ℝ} :
    x ∈ (qWeightForm w hw).radical ↔ ∀ i, w i * x i = 0 := by
  rw [(qWeightForm w hw).mem_radical_iff, qWeightForm_apply]
  constructor
  · intro h i
    have hterm : ∀ j ∈ Finset.univ, 0 ≤ w j * x j * x j :=
      fun j _ => by
        have he : w j * x j * x j = w j * (x j * x j) := by ring
        rw [he]
        exact mul_nonneg (hw j) (mul_self_nonneg _)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp h i
      (Finset.mem_univ i)
    have he : w i * x i * x i = w i * (x i * x i) := by ring
    rw [he] at hi
    rcases mul_eq_zero.mp hi with hwi | hxx
    · rw [hwi, zero_mul]
    · have : x i = 0 := by
        simpa using hxx
      rw [this, mul_zero]
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    simp [h i]

/-- The class of a pre-quotient function. -/
def qClass (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (x : ι → ℝ) :
    QPhys w hw :=
  Submodule.Quotient.mk x

theorem qClass_eq_zero_iff (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {x : ι → ℝ} :
    qClass w hw x = 0 ↔ ∀ i, w i * x i = 0 := by
  rw [qClass, Submodule.Quotient.mk_eq_zero]
  exact q_mem_radical_iff w hw

theorem qInner_class (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x y : ι → ℝ) :
    qInner w hw (qClass w hw x) (qClass w hw y)
      = ∑ i, w i * x i * y i := by
  show (qWeightForm w hw).quotientForm
      (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = _
  rw [(qWeightForm w hw).quotientForm_mk, qWeightForm_apply]

/-! ## Quotient basis classes: visible modes only -/

/-- The quotient basis class of mode `i`. -/
def qBasis (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (i : ι) :
    QPhys w hw :=
  qClass w hw (physBasis i)

/-- **The quotient kills invisible modes:** the basis
class of a mode with `w i = 0` is zero, whatever its
energy — it is not a physical zero mode, it is no mode
at all in the physical space. -/
theorem qBasis_eq_zero_of_weight_eq_zero (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) {i : ι} (hi : w i = 0) :
    qBasis w hw i = 0 := by
  rw [qBasis, qClass_eq_zero_iff]
  intro j
  by_cases h : j = i
  · subst h
    rw [hi, zero_mul]
  · rw [physBasis_apply_of_ne h, mul_zero]

theorem qBasis_ne_zero_of_weight_ne_zero (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) {i : ι} (hi : w i ≠ 0) :
    qBasis w hw i ≠ 0 := by
  intro h
  have h2 := (qClass_eq_zero_iff w hw).mp h i
  rw [physBasis_apply_self, mul_one] at h2
  exact hi h2

theorem qNormSq_basis (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (i : ι) : qNormSq w hw (qBasis w hw i) = w i := by
  rw [qNormSq, qBasis, qInner_class]
  rw [Finset.sum_eq_single i]
  · rw [physBasis_apply_self]
    ring
  · intro j _ hj
    rw [physBasis_apply_of_ne hj]
    simp
  · simp

theorem qInner_basis_basis (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {i j : ι} (hij : i ≠ j) :
    qInner w hw (qBasis w hw i) (qBasis w hw j) = 0 := by
  show (qWeightForm w hw).quotientForm
      (Submodule.Quotient.mk (physBasis i))
      (Submodule.Quotient.mk (physBasis j)) = 0
  rw [(qWeightForm w hw).quotientForm_mk, qWeightForm_apply]
  apply Finset.sum_eq_zero
  intro k _
  show w k * (if k = i then (1 : ℝ) else 0)
      * (if k = j then (1 : ℝ) else 0) = 0
  by_cases hki : k = i
  · subst hki
    rw [if_pos rfl, if_neg hij]
    simp
  · rw [if_neg hki]
    simp

/-- Two visible basis classes at distinct modes are
distinct classes. -/
theorem qBasis_ne_of_ne (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {i j : ι} (hij : i ≠ j) (hi : w i ≠ 0) :
    qBasis w hw i ≠ qBasis w hw j := by
  intro h
  have hsub : physBasis i - physBasis j
      ∈ (qWeightForm w hw).radical :=
    (Submodule.Quotient.eq _).mp h
  have hi2 := (q_mem_radical_iff w hw).mp hsub i
  simp only [Pi.sub_apply, physBasis_apply_self,
    physBasis_apply_of_ne hij, sub_zero, mul_one] at hi2
  exact hi hi2

/-! ## Descent of the diagonal Hamiltonian and transfer -/

/-- Every diagonal operator is self-adjoint for the
weighted form — the descent hypothesis, proved. -/
theorem qWeightForm_diag_self_adjoint (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (m : ι → ℝ) (x y : ι → ℝ) :
    (qWeightForm w hw).form (physDiagOp m x) y
      = (qWeightForm w hw).form x (physDiagOp m y) := by
  rw [qWeightForm_apply, qWeightForm_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [physDiagOp_apply, physDiagOp_apply]
  ring

/-- **Descended physical transfer** on the quotient:
`S = exp (-H)` acting on classes by representatives. -/
noncomputable def qTransferOp (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (e : ι → ℝ) (a : QPhys w hw) : QPhys w hw :=
  (qWeightForm w hw).quotientTransfer (physTransferOp e) a

/-- **Descended physical Hamiltonian** on the quotient. -/
noncomputable def qHamOp (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (e : ι → ℝ) (a : QPhys w hw) : QPhys w hw :=
  (qWeightForm w hw).quotientTransfer (physHamOp e) a

theorem qTransferOp_class (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (e : ι → ℝ) (x : ι → ℝ) :
    qTransferOp w hw e (qClass w hw x)
      = qClass w hw (physTransferOp e x) :=
  (qWeightForm w hw).quotientTransfer_mk _
    (fun x y => qWeightForm_diag_self_adjoint w hw _ x y) x

theorem qHamOp_class (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (e : ι → ℝ) (x : ι → ℝ) :
    qHamOp w hw e (qClass w hw x)
      = qClass w hw (physHamOp e x) :=
  (qWeightForm w hw).quotientTransfer_mk _
    (fun x y => qWeightForm_diag_self_adjoint w hw _ x y) x

theorem qTransferOp_basis (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (e : ι → ℝ) (i : ι) :
    qTransferOp w hw e (qBasis w hw i)
      = Real.exp (-e i) • qBasis w hw i := by
  show qTransferOp w hw e (qClass w hw (physBasis i)) = _
  rw [qTransferOp_class, physTransferOp_basis]
  show Submodule.Quotient.mk
      (Real.exp (-e i) • physBasis i)
    = Real.exp (-e i) • Submodule.Quotient.mk (physBasis i)
  exact Submodule.Quotient.mk_smul _ _ _

theorem qHamOp_basis (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (e : ι → ℝ) (i : ι) :
    qHamOp w hw e (qBasis w hw i) = e i • qBasis w hw i := by
  show qHamOp w hw e (qClass w hw (physBasis i)) = _
  rw [qHamOp_class, physHamOp_basis]
  show Submodule.Quotient.mk (e i • physBasis i)
    = e i • Submodule.Quotient.mk (physBasis i)
  exact Submodule.Quotient.mk_smul _ _ _

/-- The descended transfer is self-adjoint for the
quotient form. -/
theorem qTransferOp_self_adjoint (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (e : ι → ℝ) (a b : QPhys w hw) :
    qInner w hw (qTransferOp w hw e a) b
      = qInner w hw a (qTransferOp w hw e b) :=
  (qWeightForm w hw).quotientTransfer_self_adjoint _
    (fun x y => qWeightForm_diag_self_adjoint w hw _ x y) a b

theorem qHamOp_self_adjoint (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (e : ι → ℝ) (a b : QPhys w hw) :
    qInner w hw (qHamOp w hw e a) b
      = qInner w hw a (qHamOp w hw e b) :=
  (qWeightForm w hw).quotientTransfer_self_adjoint _
    (fun x y => qWeightForm_diag_self_adjoint w hw _ x y) a b

/-- The descended Hamiltonian form is nonnegative in the
quotient norm pairing, for nonnegative energies. -/
theorem qHamOp_inner_self_nonneg (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) {e : ι → ℝ} (he : ∀ i, 0 ≤ e i)
    (a : QPhys w hw) :
    0 ≤ qInner w hw a (qHamOp w hw e a) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective
    (qWeightForm w hw).radical a
  show 0 ≤ qInner w hw (qClass w hw x)
    (qHamOp w hw e (qClass w hw x))
  rw [qHamOp_class, qInner_class]
  apply Finset.sum_nonneg
  intro i _
  rw [physHamOp_apply]
  have heq : w i * x i * (e i * x i)
      = e i * (w i * (x i * x i)) := by ring
  rw [heq]
  exact mul_nonneg (he i)
    (mul_nonneg (hw i) (mul_self_nonneg _))

/-- Contraction in the quotient norm: the descended
transfer never increases `qNormSq`. -/
theorem qTransferOp_normSq_le (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) {e : ι → ℝ} (he : ∀ i, 0 ≤ e i)
    (a : QPhys w hw) :
    qNormSq w hw (qTransferOp w hw e a) ≤ qNormSq w hw a := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective
    (qWeightForm w hw).radical a
  show qNormSq w hw (qTransferOp w hw e (qClass w hw x))
    ≤ qNormSq w hw (qClass w hw x)
  rw [qTransferOp_class]
  rw [qNormSq, qNormSq, qInner_class, qInner_class]
  apply Finset.sum_le_sum
  intro i _
  rw [physTransferOp_apply]
  have hexp : (Real.exp (-e i)) ^ 2 ≤ 1 := by
    have h1 : Real.exp (-e i) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (he i))
    nlinarith [Real.exp_pos (-e i), h1]
  calc w i * (Real.exp (-e i) * x i) * (Real.exp (-e i) * x i)
      = (Real.exp (-e i)) ^ 2 * (w i * x i * x i) := by ring
    _ ≤ 1 * (w i * x i * x i) := by
        apply mul_le_mul_of_nonneg_right hexp
        have heq : w i * x i * x i = w i * (x i * x i) := by
          ring
        rw [heq]
        exact mul_nonneg (hw i) (mul_self_nonneg _)
    _ = w i * x i * x i := one_mul _

/-- Positivity in the quotient: `0 ≤ ⟨a, S a⟩_q`. -/
theorem qTransferOp_inner_self_nonneg (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) {e : ι → ℝ} (he : ∀ i, 0 ≤ e i)
    (a : QPhys w hw) :
    0 ≤ qInner w hw a (qTransferOp w hw e a) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective
    (qWeightForm w hw).radical a
  show 0 ≤ qInner w hw (qClass w hw x)
    (qTransferOp w hw e (qClass w hw x))
  rw [qTransferOp_class, qInner_class]
  apply Finset.sum_nonneg
  intro i _
  rw [physTransferOp_apply]
  have heq : w i * x i * (Real.exp (-e i) * x i)
      = Real.exp (-e i) * (w i * (x i * x i)) := by ring
  rw [heq]
  exact mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (hw i) (mul_self_nonneg _))

/-- Kill (descended transfer kills no physical vector):
`S a = 0 ↔ a = 0` on the quotient, for finite energies. -/
theorem qClass_zero (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    qClass w hw 0 = 0 := by
  rw [qClass_eq_zero_iff]
  intro i
  simp

theorem qTransferOp_eq_zero_iff (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (e : ι → ℝ) {a : QPhys w hw} :
    qTransferOp w hw e a = 0 ↔ a = 0 := by
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective
      (qWeightForm w hw).radical a
    have h' : qTransferOp w hw e (qClass w hw x) = 0 := h
    rw [qTransferOp_class] at h'
    have hT := (qClass_eq_zero_iff w hw).mp h'
    show qClass w hw x = 0
    rw [qClass_eq_zero_iff]
    intro i
    have hi := hT i
    rw [physTransferOp_apply] at hi
    have heq : w i * (Real.exp (-e i) * x i)
        = (w i * x i) * Real.exp (-e i) := by ring
    rw [heq] at hi
    exact (mul_eq_zero.mp hi).resolve_right
      (Real.exp_ne_zero _)
  · intro h
    rw [h, ← qClass_zero w hw, qTransferOp_class]
    have h0 : physTransferOp e (0 : ι → ℝ) = 0 :=
      LinearMap.map_zero _
    rw [h0, qClass_zero]


/-! ## Finite spectrum of the descended transfer -/

/-- The spectrum of the descended transfer, as a finset:
the values `exp (-e i)` over *visible* modes only. -/
noncomputable def qTransferSpectrum (w : ι → ℝ) (e : ι → ℝ) :
    Finset ℝ :=
  (Finset.univ.filter (fun i => w i ≠ 0)).image
    (fun i => Real.exp (-e i))

/-- The spectrum of the descended Hamiltonian, as a
finset: the energy values over visible modes only. -/
noncomputable def qHamSpectrum (w : ι → ℝ) (e : ι → ℝ) :
    Finset ℝ :=
  (Finset.univ.filter (fun i => w i ≠ 0)).image e

theorem qTransferSpectrum_card_le (w : ι → ℝ) (e : ι → ℝ) :
    (qTransferSpectrum w e).card ≤ Fintype.card ι :=
  Finset.card_image_le.trans
    (Finset.card_filter_le _ _ |>.trans_eq Finset.card_univ)

theorem qTransferSpectrum_finite (w : ι → ℝ) (e : ι → ℝ) :
    (qTransferSpectrum w e : Set ℝ).Finite :=
  Finset.finite_toSet _

/-- **Spectrum of the descended transfer, in the quotient:**
`λ` is an eigenvalue of `qTransferOp` (on a nonzero class)
iff `λ = exp (-e i)` for some visible mode `i`. The
quotient is load-bearing in both directions: invisible
modes contribute no eigenvalue, and a quotient eigenvalue
equation only constrains visible components of a
representative — which is exactly enough. -/
theorem qTransferOp_eigenvalue_iff (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (e : ι → ℝ) (lam : ℝ) :
    (∃ a : QPhys w hw, a ≠ 0
        ∧ qTransferOp w hw e a = lam • a)
      ↔ lam ∈ qTransferSpectrum w e := by
  constructor
  · rintro ⟨a, ha, hlam⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective
      (qWeightForm w hw).radical a
    have hx : ¬ ∀ i, w i * x i = 0 := by
      intro hall
      exact ha ((qClass_eq_zero_iff w hw).mpr hall)
    push_neg at hx
    obtain ⟨i, hi⟩ := hx
    have hcoord : ∀ j, w j * (physTransferOp e x) j
        = w j * (lam • x) j := by
      intro j
      have heq : qClass w hw (physTransferOp e x)
          = qClass w hw (lam • x) := by
        have h2 : qTransferOp w hw e (qClass w hw x)
            = lam • qClass w hw x := hlam
        rw [qTransferOp_class] at h2
        rw [h2]
        show lam • Submodule.Quotient.mk x
          = Submodule.Quotient.mk (lam • x)
        exact (Submodule.Quotient.mk_smul _ _ _).symm
      have hsub : physTransferOp e x - lam • x
          ∈ (qWeightForm w hw).radical :=
        (Submodule.Quotient.eq _).mp heq
      have hrad := (q_mem_radical_iff w hw).mp hsub j
      have hdiff : (physTransferOp e x - lam • x) j
          = (physTransferOp e x) j - (lam • x) j := by
        simp [Pi.sub_apply]
      rw [hdiff] at hrad
      have : w j * ((physTransferOp e x) j - (lam • x) j) = 0 :=
        hrad
      have he : w j * (physTransferOp e x) j
          - w j * (lam • x) j = 0 := by
        have h2 : w j * ((physTransferOp e x) j - (lam • x) j)
            = w j * (physTransferOp e x) j
              - w j * (lam • x) j := by ring
        rwa [h2] at this
      exact sub_eq_zero.mp he
    have hi2 := hcoord i
    rw [physTransferOp_apply] at hi2
    have hsmul : (lam • x) i = lam * x i := by
      simp [Pi.smul_apply, smul_eq_mul]
    rw [hsmul] at hi2
    have hfactor : (Real.exp (-e i) - lam) * (w i * x i) = 0 := by
      have h1 : w i * (Real.exp (-e i) * x i)
          = Real.exp (-e i) * (w i * x i) := by ring
      have h2 : w i * (lam * x i) = lam * (w i * x i) := by ring
      rw [h1, h2] at hi2
      have := sub_eq_zero.mpr hi2
      have h3 : Real.exp (-e i) * (w i * x i)
          - lam * (w i * x i) = 0 := this
      have h4 : (Real.exp (-e i) - lam) * (w i * x i)
          = Real.exp (-e i) * (w i * x i)
            - lam * (w i * x i) := by ring
      rwa [h4]
    have hlam_eq : Real.exp (-e i) = lam :=
      sub_eq_zero.mp
        ((mul_eq_zero.mp hfactor).resolve_right hi)
    have hwi : w i ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hi
      exact hi rfl
    exact Finset.mem_image.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hwi⟩,
        hlam_eq⟩
  · intro h
    obtain ⟨i, hi, hlam⟩ := Finset.mem_image.mp h
    have hwi : w i ≠ 0 := (Finset.mem_filter.mp hi).2
    refine ⟨qBasis w hw i,
      qBasis_ne_zero_of_weight_ne_zero w hw hwi, ?_⟩
    rw [qTransferOp_basis, ← hlam]

/-- **Spectrum of the descended Hamiltonian, in the
quotient:** `λ` is an eigenvalue of `qHamOp` on a nonzero
class iff `λ = e i` for some visible mode. -/
theorem qHamOp_eigenvalue_iff (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (e : ι → ℝ) (lam : ℝ) :
    (∃ a : QPhys w hw, a ≠ 0 ∧ qHamOp w hw e a = lam • a)
      ↔ lam ∈ qHamSpectrum w e := by
  constructor
  · rintro ⟨a, ha, hlam⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective
      (qWeightForm w hw).radical a
    have hx : ¬ ∀ i, w i * x i = 0 := by
      intro hall
      exact ha ((qClass_eq_zero_iff w hw).mpr hall)
    push_neg at hx
    obtain ⟨i, hi⟩ := hx
    have heq : qClass w hw (physHamOp e x)
        = qClass w hw (lam • x) := by
      have h2 : qHamOp w hw e (qClass w hw x)
          = lam • qClass w hw x := hlam
      rw [qHamOp_class] at h2
      rw [h2]
      show lam • Submodule.Quotient.mk x
        = Submodule.Quotient.mk (lam • x)
      exact (Submodule.Quotient.mk_smul _ _ _).symm
    have hsub : physHamOp e x - lam • x
        ∈ (qWeightForm w hw).radical :=
      (Submodule.Quotient.eq _).mp heq
    have hrad := (q_mem_radical_iff w hw).mp hsub i
    have hdiff : (physHamOp e x - lam • x) i
        = (physHamOp e x) i - (lam • x) i := by
      simp [Pi.sub_apply]
    rw [hdiff] at hrad
    have hsmul : (lam • x) i = lam * x i := by
      simp [Pi.smul_apply, smul_eq_mul]
    rw [physHamOp_apply, hsmul] at hrad
    have hfactor : (e i - lam) * (w i * x i) = 0 := by
      have h1 : w i * (e i * x i - lam * x i)
          = (e i - lam) * (w i * x i) := by ring
      rwa [h1] at hrad
    have hlam_eq : e i = lam :=
      sub_eq_zero.mp
        ((mul_eq_zero.mp hfactor).resolve_right hi)
    have hwi : w i ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hi
      exact hi rfl
    exact Finset.mem_image.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hwi⟩,
        hlam_eq⟩
  · intro h
    obtain ⟨i, hi, hlam⟩ := Finset.mem_image.mp h
    have hwi : w i ≠ 0 := (Finset.mem_filter.mp hi).2
    refine ⟨qBasis w hw i,
      qBasis_ne_zero_of_weight_ne_zero w hw hwi, ?_⟩
    rw [qHamOp_basis, ← hlam]

/-! ## Log in the quotient -/

/-- The descended diagonal operator by weights `s`, on
the quotient. -/
noncomputable def qDiagOp (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (s : ι → ℝ) (a : QPhys w hw) : QPhys w hw :=
  (qWeightForm w hw).quotientTransfer (physDiagOp s) a

theorem qDiagOp_class (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (s : ι → ℝ) (x : ι → ℝ) :
    qDiagOp w hw s (qClass w hw x)
      = qClass w hw (physDiagOp s x) :=
  (qWeightForm w hw).quotientTransfer_mk _
    (fun x y => qWeightForm_diag_self_adjoint w hw _ x y) x

theorem qDiagOp_basis (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (s : ι → ℝ) (i : ι) :
    qDiagOp w hw s (qBasis w hw i) = s i • qBasis w hw i := by
  show qDiagOp w hw s (qClass w hw (physBasis i)) = _
  rw [qDiagOp_class, physDiagOp_basis]
  show Submodule.Quotient.mk (s i • physBasis i)
    = s i • Submodule.Quotient.mk (physBasis i)
  exact Submodule.Quotient.mk_smul _ _ _

/-- **`exp (-H) = S` descended:** for weights in `(0, 1]`,
the descended transfer of the logarithmic Hamiltonian
`-log s` is the descended diagonal operator by `s`
itself, on every class. -/
theorem qTransferOp_logWeights (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) {s : ι → ℝ} (hs : ∀ i, 0 < s i) :
    ∀ a : QPhys w hw,
      qTransferOp w hw (physLogWeights s) a
        = qDiagOp w hw s a := by
  intro a
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective
    (qWeightForm w hw).radical a
  show qTransferOp w hw (physLogWeights s) (qClass w hw x)
    = qDiagOp w hw s (qClass w hw x)
  rw [qTransferOp_class, qDiagOp_class,
    physTransferOp_logWeights hs]

/-- The log/exp characterisation, inherited at the
quotient: visible transfer weights come from a
nonnegative finite Hamiltonian iff they lie in `(0, 1]`,
with unique logarithmic weights — the same weights serve
the descended operator, by `qTransferOp_logWeights`. -/
theorem q_exists_nonneg_weights_exp_neg_eq_iff {s : ι → ℝ} :
    (∀ i, 0 < s i ∧ s i ≤ 1)
      ↔ ∃ a : ι → ℝ, (∀ i, 0 ≤ a i)
          ∧ ∀ i, Real.exp (-a i) = s i :=
  phys_exists_nonneg_weights_exp_neg_eq_iff

/-- Kill: a weight `s i > 1` has no nonnegative logarithm,
in the quotient as before it. -/
theorem q_no_nonneg_weights_weight_gt_one {s : ι → ℝ}
    {i : ι} (hi : 1 < s i) :
    ¬ ∃ a : ι → ℝ, (∀ j, 0 ≤ a j)
        ∧ ∀ j, Real.exp (-a j) = s j :=
  phys_no_nonneg_weights_weight_gt_one hi

/-! ## The gap in the quotient norm: gap iff no visible
zero mode -/

/-- A spectral gap of the descended Hamiltonian above the
vacuum, over *visible* modes: `μ > 0` and every visible
excited mode has energy at least `μ`. Invisible modes are
not quantified over — the quotient already killed them. -/
def QGap (w e : ι → ℝ) (vac : ι) (μ : ℝ) : Prop :=
  0 < μ ∧ ∀ i, w i ≠ 0 → i ≠ vac → μ ≤ e i

/-- **Gap iff no visible zero mode (quotient seat).** For
nonnegative energies, a positive quotient gap exists iff
no visible excited mode has energy `0`. Finiteness is
load-bearing, as before: the visible excited energies are
a finite set, so their minimum, when all positive, is
positive. -/
theorem q_exists_gap_iff_no_visible_zero_mode {w e : ι → ℝ}
    (he : ∀ i, 0 ≤ e i) (vac : ι) :
    (∃ μ, QGap w e vac μ)
      ↔ ∀ i, w i ≠ 0 → i ≠ vac → e i ≠ 0 := by
  constructor
  · rintro ⟨μ, hμ, hle⟩ i hwi hi h0
    have h2 := hle i hwi hi
    rw [h0] at h2
    linarith
  · intro hzero
    set A := (Finset.univ.filter
      (fun i => w i ≠ 0 ∧ i ≠ vac)).image e with hAdef
    by_cases hempty : A = ∅
    · refine ⟨1, one_pos, fun i hwi hi => ?_⟩
      exfalso
      have hmem : e i ∈ A :=
        Finset.mem_image.mpr ⟨i,
          Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, hwi, hi⟩, rfl⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty _ hmem
    · have hA : A.Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr hempty
      refine ⟨A.min' hA, ?_, fun i hwi hi => ?_⟩
      · obtain ⟨j, hj, hjj⟩ :=
          Finset.mem_image.mp (Finset.min'_mem A hA)
        have hjf := Finset.mem_filter.mp hj
        rw [← hjj]
        exact lt_of_le_of_ne (he j)
          (Ne.symm (hzero j hjf.2.1 hjf.2.2))
      · apply Finset.min'_le
        exact Finset.mem_image.mpr ⟨i,
          Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, hwi, hi⟩, rfl⟩

/-- Under a quotient gap, every class orthogonal (in the
quotient form) to the vacuum class contracts in quotient
norm squared by `exp (-2μ)`: the gap is a contraction
rate on the visible excited sector only. -/
theorem qTransferOp_excited_normSq_le (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) {e : ι → ℝ} (he : ∀ i, 0 ≤ e i)
    {vac : ι} (hvacw : w vac ≠ 0) {μ : ℝ}
    (hgap : QGap w e vac μ) {a : QPhys w hw}
    (ha : qInner w hw a (qBasis w hw vac) = 0) :
    qNormSq w hw (qTransferOp w hw e a)
      ≤ (Real.exp (-μ)) ^ 2 * qNormSq w hw a := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective
    (qWeightForm w hw).radical a
  have ha : qInner w hw (qClass w hw x) (qBasis w hw vac)
      = 0 := ha
  have hxvac : x vac = 0 := by
    have h1 : qInner w hw (qClass w hw x) (qBasis w hw vac)
        = w vac * x vac := by
      rw [qBasis, qInner_class, Finset.sum_eq_single vac]
      · rw [physBasis_apply_self]
        ring
      · intro j _ hj
        rw [physBasis_apply_of_ne hj]
        simp
      · simp
    rw [h1] at ha
    exact (mul_eq_zero.mp ha).resolve_left hvacw
  show qNormSq w hw (qTransferOp w hw e (qClass w hw x))
    ≤ (Real.exp (-μ)) ^ 2 * qNormSq w hw (qClass w hw x)
  rw [qTransferOp_class]
  rw [qNormSq, qNormSq, qInner_class, qInner_class,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [physTransferOp_apply]
  by_cases hwi : w i = 0
  · rw [hwi]
    simp
  · by_cases hi : i = vac
    · subst hi
      rw [hxvac]
      simp
    · have hle : Real.exp (-e i) ≤ Real.exp (-μ) :=
        Real.exp_le_exp.mpr (neg_le_neg (hgap.2 i hwi hi))
      have hsq : (Real.exp (-e i)) ^ 2
          ≤ (Real.exp (-μ)) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hle 2
      calc w i * (Real.exp (-e i) * x i)
            * (Real.exp (-e i) * x i)
          = (Real.exp (-e i)) ^ 2 * (w i * x i * x i) := by
            ring
        _ ≤ (Real.exp (-μ)) ^ 2 * (w i * x i * x i) := by
            apply mul_le_mul_of_nonneg_right hsq
            have heq : w i * x i * x i
                = w i * (x i * x i) := by ring
            rw [heq]
            exact mul_nonneg (hw i) (mul_self_nonneg _)
        _ = (Real.exp (-μ)) ^ 2 * (w i * x i * x i) := rfl

/-! ## Kills -/

/-- Kill (visible zero mode is a second vacuum): a visible
excited zero mode is a nonzero physical class, distinct
from the vacuum class, killed by the descended
Hamiltonian and fixed by the descended transfer. -/
theorem q_zero_mode_second_vacuum (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) {e : ι → ℝ} {vac i : ι}
    (hwi : w i ≠ 0) (hi : i ≠ vac) (h0 : e i = 0) :
    qBasis w hw i ≠ 0
      ∧ qBasis w hw i ≠ qBasis w hw vac
      ∧ qHamOp w hw e (qBasis w hw i) = 0
      ∧ qTransferOp w hw e (qBasis w hw i) = qBasis w hw i := by
  refine ⟨qBasis_ne_zero_of_weight_ne_zero w hw hwi,
    qBasis_ne_of_ne w hw hi hwi, ?_, ?_⟩
  · rw [qHamOp_basis, h0]
    simp
  · rw [qTransferOp_basis, h0]
    simp

/-- Kill (zero mode, restated): a visible excited zero
mode admits no positive quotient gap. -/
theorem q_zero_mode_no_gap {w e : ι → ℝ} (vac : ι)
    {i : ι} (hwi : w i ≠ 0) (hi : i ≠ vac) (h0 : e i = 0) :
    ¬ ∃ μ, QGap w e vac μ := by
  rintro ⟨μ, hμ, hle⟩
  have h2 := hle i hwi hi
  rw [h0] at h2
  linarith

/-- Kill (vacuum fixed, no global contraction in the
quotient norm): with a visible zero-energy vacuum, no
constant `c < 1` contracts every physical class in
`qNormSq`, however large the gap on the excited sector. -/
theorem qTransferOp_no_global_contraction (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) {e : ι → ℝ} {vac : ι}
    (hvacw : 0 < w vac) (hvac : e vac = 0) {c : ℝ}
    (hc : c < 1) :
    ¬ ∀ a : QPhys w hw,
        qNormSq w hw (qTransferOp w hw e a)
          ≤ c * qNormSq w hw a := by
  intro h
  have h1 := h (qBasis w hw vac)
  have hfix : qTransferOp w hw e (qBasis w hw vac)
      = qBasis w hw vac := by
    rw [qTransferOp_basis, hvac]
    simp
  rw [hfix, qNormSq_basis] at h1
  have h2 : w vac ≤ c * w vac := h1
  have h3 : (1 - c) * w vac ≤ 0 := by linarith
  have h4 : 0 < (1 - c) * w vac :=
    mul_pos (by linarith) hvacw
  linarith

/-- Kill (invisible zero-energy mode is harmless): a mode
with `w i = 0` and `e i = 0` contributes no eigenvalue `1`
beyond the vacuum's and no obstruction to a gap — the
quotient killed it. Restated positively: the gap
criterion quantifies only over visible modes. -/
theorem q_invisible_mode_no_spectrum (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) {i : ι} (hi : w i = 0) (e : ι → ℝ) :
    qBasis w hw i = 0
      ∧ (∀ lam : ℝ, lam ∈ qTransferSpectrum w e
          → ∃ j, w j ≠ 0 ∧ Real.exp (-e j) = lam) := by
  refine ⟨qBasis_eq_zero_of_weight_eq_zero w hw hi, ?_⟩
  intro lam hlam
  obtain ⟨j, hj, hlamj⟩ := Finset.mem_image.mp hlam
  exact ⟨j, (Finset.mem_filter.mp hj).2, hlamj⟩

/-! ## The seat, assembled -/

/-- **Assembled descended-quotient transfer pin.** For RP
weights `w ≥ 0` and energies `e ≥ 0` with a visible
zero-energy vacuum on a finite index type: the quotient
norm is positive definite; the descended Hamiltonian and
transfer are self-adjoint for the quotient form, the
Hamiltonian form and the transfer pairing are
nonnegative, and the transfer contracts `qNormSq` and
kills no physical class; the descended spectra are
exactly the visible-mode values, finite of cardinality at
most `card ι`; the descended transfer of `-log s` is the
descended diagonal operator by `s`; a positive quotient
gap exists iff there is no visible excited zero mode, and
under a gap the excited sector contracts by `exp (-2μ)`
in quotient norm squared — while the vacuum class stays
fixed, so no global contraction holds.
NO CLAIM, dials 1/4: finite diagonal quotient seat only. -/
theorem quotient_transfer_spectrum_seat (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) {e : ι → ℝ} (he : ∀ i, 0 ≤ e i)
    (vac : ι) (hvacw : 0 < w vac) (hvac : e vac = 0) :
    (∀ a : QPhys w hw, qNormSq w hw a = 0 ↔ a = 0)
    ∧ (∀ a b : QPhys w hw,
        qInner w hw (qHamOp w hw e a) b
          = qInner w hw a (qHamOp w hw e b))
    ∧ (∀ a b : QPhys w hw,
        qInner w hw (qTransferOp w hw e a) b
          = qInner w hw a (qTransferOp w hw e b))
    ∧ (∀ a : QPhys w hw,
        0 ≤ qInner w hw a (qHamOp w hw e a))
    ∧ (∀ a : QPhys w hw,
        qNormSq w hw (qTransferOp w hw e a) ≤ qNormSq w hw a)
    ∧ (∀ a : QPhys w hw,
        qTransferOp w hw e a = 0 ↔ a = 0)
    ∧ (∀ lam : ℝ,
        (∃ a : QPhys w hw, a ≠ 0
            ∧ qTransferOp w hw e a = lam • a)
          ↔ lam ∈ qTransferSpectrum w e)
    ∧ (∀ lam : ℝ,
        (∃ a : QPhys w hw, a ≠ 0
            ∧ qHamOp w hw e a = lam • a)
          ↔ lam ∈ qHamSpectrum w e)
    ∧ (qTransferSpectrum w e).card ≤ Fintype.card ι
    ∧ (∀ s : ι → ℝ, (∀ i, 0 < s i) →
        ∀ a : QPhys w hw,
          qTransferOp w hw (physLogWeights s) a
            = qDiagOp w hw s a)
    ∧ ((∃ μ, QGap w e vac μ)
        ↔ ∀ i, w i ≠ 0 → i ≠ vac → e i ≠ 0)
    ∧ qTransferOp w hw e (qBasis w hw vac) = qBasis w hw vac
    ∧ (∀ {μ : ℝ}, QGap w e vac μ →
        ∀ {a : QPhys w hw},
          qInner w hw a (qBasis w hw vac) = 0 →
            qNormSq w hw (qTransferOp w hw e a)
              ≤ (Real.exp (-μ)) ^ 2 * qNormSq w hw a) :=
  ⟨fun a => qNormSq_eq_zero_iff w hw a,
    fun a b => qHamOp_self_adjoint w hw e a b,
    fun a b => qTransferOp_self_adjoint w hw e a b,
    fun a => qHamOp_inner_self_nonneg w hw he a,
    fun a => qTransferOp_normSq_le w hw he a,
    fun a => qTransferOp_eq_zero_iff w hw e,
    fun lam => qTransferOp_eigenvalue_iff w hw e lam,
    fun lam => qHamOp_eigenvalue_iff w hw e lam,
    qTransferSpectrum_card_le w e,
    fun s hs a => qTransferOp_logWeights w hw hs a,
    q_exists_gap_iff_no_visible_zero_mode he vac,
    by rw [qTransferOp_basis, hvac]; simp,
    fun {μ} (hgap : QGap w e vac μ) {a} (ha : qInner w hw a
        (qBasis w hw vac) = 0) =>
      qTransferOp_excited_normSq_le w hw he hvacw.ne' hgap ha⟩

end ThetLogos
