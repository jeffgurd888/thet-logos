import ThetLogos.PhysicalHilbertAssemblySeatPin
import ThetLogos.HamiltonianLogTransferSeatPin

/-!
# TransferHamiltonianPhysicalSeatPin — transfer spectrum and
`log H_phys` at the finite physical seat

Census at lane start (parent-supplied): 22,276 strict / 1,041
modules. NO CLAIM, dials 1/4, moved 0. Zero sorry.
Parent integration owns any census/root update; this file is
not imported into the root, not committed, not pushed.

## Where this sits

`PhysicalHilbertAssemblySeatPin` assembled the finite physical
Hilbert space (gauge-invariant boundary functions modulo the
RP radical) and descended the Gram transfer to it,
self-adjointly, but computed no spectrum of that descended
transfer and no Hamiltonian behind it.
`HamiltonianLogTransferSeatPin` built `S = exp (-H)`,
`H = -log S` on the completed diagonal `ℓ²` seat. This brick
is the finite physical shadow of that pair, where everything
is explicit and finite: the physical space is modelled as
`ι → ℝ` for a finite index type `ι` (the same shape as the
complete finite model `Fin k → ℝ` of
`physicalHilbert_complete_model`), a distinguished vacuum
index `vac : ι` carries energy `0`, and the remaining indices
carry energies `e i ≥ 0`.

* **Operators.** `physHamOp e` is the diagonal physical
  Hamiltonian `H_phys` (multiplier `e i`, everywhere defined
  and bounded because the seat is finite), and
  `physTransferOp e` is the diagonal transfer
  `S = exp (-H_phys)` (multiplier `exp (-e i)`). Both are
  self-adjoint for the counting inner product, `H_phys ≥ 0`
  in form, and `S` is a contraction in squared norm.
* **Finite spectrum.** Eigenvalues of `H_phys` are exactly
  the values `e i`; eigenvalues of `S` are exactly the values
  `exp (-e i)`. Both spectra, as finsets, have cardinality at
  most `card ι`: the spectrum is finite, with no accumulation
  point and no continuous part, at this seat.
* **`log H_phys`.** Diagonal weights `s` come from a
  nonnegative finite physical Hamiltonian iff `0 < s i ≤ 1`
  for all `i`; then the Hamiltonian weights are uniquely
  `-log (s i)`, and the transfer of the logarithmic
  Hamiltonian is the diagonal operator by `s` itself.
* **Gap iff no zero mode.** With `PhysGap e vac μ` meaning
  `0 < μ` and every excited index (`i ≠ vac`) has
  `e i ≥ μ`: a positive gap exists **iff** there is no
  excited zero mode (`e i = 0` for some `i ≠ vac`), iff the
  transfer eigenvalues on the excited sector are bounded by
  `exp (-μ) < 1` for some `μ > 0`. Under a gap, every vector
  with no vacuum component contracts in squared norm by
  `exp (-2μ)`.

## Kills, on the face

* **Zero mode kills the gap:** an excited index with
  `e i = 0` admits no positive gap; its basis vector is a
  second fixed vector of `S` and a second zero-energy vector
  of `H_phys`, distinct from the vacuum.
* **Vacuum is fixed, so no global contraction:** `S` fixes
  the vacuum basis vector even under a gap, so no constant
  `c < 1` contracts every vector; a gap is a statement about
  the excited sector only.
* **Transfer kills nothing:** `exp (-e i) > 0` for finite
  `e i`, so `S x = 0 ↔ x = 0`; a vector-killing transfer has
  no finite physical Hamiltonian at this seat.
* **Weight `s i > 1` has no nonnegative logarithm:** its
  only logarithmic weight is negative.

FENCE ON ITS FACE: finite index type, diagonal operators on
the finite model `ι → ℝ` only. This is **not** the spectrum
of the descended transfer of
`PhysicalHilbertAssemblySeatPin` computed in its quotient
norm, not an infinite-dimensional or continuum Hamiltonian,
no OS reconstruction, no interacting inhabitant, no
represented-theory mass gap, NOT continuum
QFT/Yang--Mills/Clay.
FRONTIER: diagonalising the descended quotient transfer
itself, infinite-volume and continuum limits of the gap,
interacting physical Hamiltonian.
-/

namespace ThetLogos

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The finite physical space and its diagonal operators -/

/-- The finite physical Hilbert space at this seat: real
functions on a finite index type, with the counting inner
product. Finite-dimensional, hence already complete. -/
abbrev PhysFiniteSpace (ι : Type*) : Type _ := ι → ℝ

/-- The counting inner product of the finite physical
space. -/
def physInner (x y : PhysFiniteSpace ι) : ℝ :=
  ∑ i, x i * y i

/-- Squared norm in the counting inner product. -/
def physNormSq (x : PhysFiniteSpace ι) : ℝ :=
  ∑ i, (x i) ^ 2

/-- The diagonal operator with weights `m` on the finite
physical space. In finite dimension this is everywhere
defined and bounded — the feature the infinite seat lacks. -/
def physDiagOp (m : ι → ℝ) :
    PhysFiniteSpace ι →ₗ[ℝ] PhysFiniteSpace ι where
  toFun x := fun i => m i * x i
  map_add' x y := by
    funext i
    simp [mul_add]
  map_smul' c x := by
    funext i
    simp [mul_assoc, mul_comm c]

theorem physDiagOp_apply (m : ι → ℝ) (x : PhysFiniteSpace ι)
    (i : ι) :
    physDiagOp m x i = m i * x i :=
  rfl

/-- The physical Hamiltonian `H_phys`: the diagonal operator
with energy weights `e`. -/
def physHamOp (e : ι → ℝ) :
    PhysFiniteSpace ι →ₗ[ℝ] PhysFiniteSpace ι :=
  physDiagOp e

/-- The physical transfer `S = exp (-H_phys)`: the diagonal
operator with weights `exp (-e i)`. -/
noncomputable def physTransferOp (e : ι → ℝ) :
    PhysFiniteSpace ι →ₗ[ℝ] PhysFiniteSpace ι :=
  physDiagOp (fun i => Real.exp (-e i))

theorem physHamOp_apply (e : ι → ℝ) (x : PhysFiniteSpace ι)
    (i : ι) :
    physHamOp e x i = e i * x i :=
  rfl

theorem physTransferOp_apply (e : ι → ℝ)
    (x : PhysFiniteSpace ι) (i : ι) :
    physTransferOp e x i = Real.exp (-e i) * x i :=
  rfl

/-- The basis vector at index `i`. -/
def physBasis (i : ι) : PhysFiniteSpace ι :=
  fun j => if j = i then 1 else 0

theorem physBasis_apply_self (i : ι) :
    physBasis i i = 1 := by
  simp [physBasis]

theorem physBasis_apply_of_ne {i j : ι} (h : j ≠ i) :
    physBasis i j = 0 := by
  simp [physBasis, h]

theorem physBasis_ne_zero (i : ι) : physBasis i ≠ 0 := by
  intro h
  have hi := congrFun h i
  rw [physBasis_apply_self] at hi
  simp at hi

theorem physDiagOp_basis (m : ι → ℝ) (i : ι) :
    physDiagOp m (physBasis i) = m i • physBasis i := by
  funext j
  by_cases h : j = i
  · subst h
    simp [physDiagOp_apply, physBasis_apply_self]
  · simp [physDiagOp_apply, physBasis_apply_of_ne h,
      Pi.smul_apply]

theorem physHamOp_basis (e : ι → ℝ) (i : ι) :
    physHamOp e (physBasis i) = e i • physBasis i :=
  physDiagOp_basis e i

theorem physTransferOp_basis (e : ι → ℝ) (i : ι) :
    physTransferOp e (physBasis i)
      = Real.exp (-e i) • physBasis i :=
  physDiagOp_basis _ i

/-! ## Self-adjointness, positivity, contraction -/

theorem physDiagOp_inner_symm (m : ι → ℝ)
    (x y : PhysFiniteSpace ι) :
    physInner (physDiagOp m x) y = physInner x (physDiagOp m y) := by
  unfold physInner
  apply Finset.sum_congr rfl
  intro i _
  rw [physDiagOp_apply, physDiagOp_apply]
  ring

/-- `H_phys` is self-adjoint for the counting inner
product. -/
theorem physHamOp_self_adjoint (e : ι → ℝ)
    (x y : PhysFiniteSpace ι) :
    physInner (physHamOp e x) y = physInner x (physHamOp e y) :=
  physDiagOp_inner_symm e x y

/-- `S = exp (-H_phys)` is self-adjoint for the counting
inner product. -/
theorem physTransferOp_self_adjoint (e : ι → ℝ)
    (x y : PhysFiniteSpace ι) :
    physInner (physTransferOp e x) y
      = physInner x (physTransferOp e y) :=
  physDiagOp_inner_symm _ x y

/-- The Hamiltonian form is nonnegative for nonnegative
energies: `H_phys ≥ 0` at this seat. -/
theorem physHamOp_inner_self_nonneg {e : ι → ℝ}
    (he : ∀ i, 0 ≤ e i) (x : PhysFiniteSpace ι) :
    0 ≤ physInner x (physHamOp e x) := by
  unfold physInner
  apply Finset.sum_nonneg
  intro i _
  rw [physHamOp_apply]
  have : x i * (e i * x i) = e i * (x i) ^ 2 := by ring
  rw [this]
  exact mul_nonneg (he i) (sq_nonneg _)

theorem physNormSq_nonneg (x : PhysFiniteSpace ι) :
    0 ≤ physNormSq x :=
  Finset.sum_nonneg fun i _ => sq_nonneg _

/-- The transfer is a contraction in squared norm. -/
theorem physTransferOp_normSq_le {e : ι → ℝ}
    (he : ∀ i, 0 ≤ e i) (x : PhysFiniteSpace ι) :
    physNormSq (physTransferOp e x) ≤ physNormSq x := by
  unfold physNormSq
  apply Finset.sum_le_sum
  intro i _
  rw [physTransferOp_apply]
  have hexp : (Real.exp (-e i)) ^ 2 ≤ 1 := by
    have h1 : Real.exp (-e i) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (he i))
    nlinarith [Real.exp_pos (-e i), h1]
  calc (Real.exp (-e i) * x i) ^ 2
      = (Real.exp (-e i)) ^ 2 * (x i) ^ 2 := by ring
    _ ≤ 1 * (x i) ^ 2 :=
        mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
    _ = (x i) ^ 2 := one_mul _

/-- Kill (transfer kills nothing): for finite energies,
`S x = 0 ↔ x = 0`. A vector-killing transfer would need an
infinite energy, which is not a weight of this seat. -/
theorem physTransferOp_eq_zero_iff (e : ι → ℝ)
    {x : PhysFiniteSpace ι} :
    physTransferOp e x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    rw [physTransferOp_apply] at hi
    simp only [Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left (Real.exp_ne_zero _)
  · intro h
    rw [h]
    exact LinearMap.map_zero _

/-! ## Finite spectrum -/

/-- The spectrum of `H_phys`, as a finset: the energy
values. -/
noncomputable def physHamSpectrum (e : ι → ℝ) : Finset ℝ :=
  Finset.univ.image e

/-- The spectrum of the transfer, as a finset: the values
`exp (-e i)`. -/
noncomputable def physTransferSpectrum (e : ι → ℝ) : Finset ℝ :=
  Finset.univ.image (fun i => Real.exp (-e i))

/-- Eigenvalue characterisation for a diagonal operator:
`λ` is an eigenvalue iff it is one of the weights. -/
theorem physDiagOp_eigenvalue_iff (m : ι → ℝ) (lam : ℝ) :
    (∃ x : PhysFiniteSpace ι, x ≠ 0 ∧ physDiagOp m x = lam • x)
      ↔ lam ∈ Finset.univ.image m := by
  constructor
  · rintro ⟨x, hx, hxx⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    simp only [Pi.zero_apply] at hi
    have hcoord := congrFun hxx i
    rw [physDiagOp_apply] at hcoord
    simp only [Pi.smul_apply, smul_eq_mul] at hcoord
    have hlam : m i = lam :=
      mul_left_cancel₀ hi (b := m i) (c := lam) (by
        calc x i * m i = m i * x i := mul_comm _ _
          _ = lam * x i := hcoord
          _ = x i * lam := mul_comm _ _)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hlam⟩
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact ⟨physBasis i, physBasis_ne_zero i, by
      rw [← hi]; exact physDiagOp_basis m i⟩

/-- **Spectrum of `H_phys`:** `λ` is an eigenvalue iff
`λ = e i` for some index `i`. -/
theorem physHamOp_eigenvalue_iff (e : ι → ℝ) (lam : ℝ) :
    (∃ x : PhysFiniteSpace ι, x ≠ 0 ∧ physHamOp e x = lam • x)
      ↔ lam ∈ physHamSpectrum e :=
  physDiagOp_eigenvalue_iff e lam

/-- **Spectrum of the transfer:** `λ` is an eigenvalue iff
`λ = exp (-e i)` for some index `i`. -/
theorem physTransferOp_eigenvalue_iff (e : ι → ℝ) (lam : ℝ) :
    (∃ x : PhysFiniteSpace ι, x ≠ 0
        ∧ physTransferOp e x = lam • x)
      ↔ lam ∈ physTransferSpectrum e :=
  physDiagOp_eigenvalue_iff _ lam

/-- The Hamiltonian spectrum is finite, of cardinality at
most the number of physical indices. -/
theorem physHamSpectrum_card_le (e : ι → ℝ) :
    (physHamSpectrum e).card ≤ Fintype.card ι :=
  Finset.card_image_le.trans_eq (Finset.card_univ)

theorem physTransferSpectrum_card_le (e : ι → ℝ) :
    (physTransferSpectrum e).card ≤ Fintype.card ι :=
  Finset.card_image_le.trans_eq (Finset.card_univ)

/-- The Hamiltonian spectrum is a finite set of reals: no
continuous spectrum and no accumulation point at this
seat. -/
theorem physHamSpectrum_finite (e : ι → ℝ) :
    (physHamSpectrum e : Set ℝ).Finite :=
  Finset.finite_toSet _

/-! ## `log H_phys`: recovering the Hamiltonian from the
transfer -/

/-- Logarithmic weights `-log (s i)`: the candidate
Hamiltonian weights whose transfer has weights `s`. -/
noncomputable def physLogWeights (s : ι → ℝ) : ι → ℝ :=
  fun i => -Real.log (s i)

theorem physLogWeights_nonneg {s : ι → ℝ}
    (hs : ∀ i, 0 < s i ∧ s i ≤ 1) (i : ι) :
    0 ≤ physLogWeights s i :=
  neg_nonneg.mpr (Real.log_nonpos (hs i).1.le (hs i).2)

theorem exp_neg_physLogWeights {s : ι → ℝ}
    (hs : ∀ i, 0 < s i) (i : ι) :
    Real.exp (-physLogWeights s i) = s i := by
  simp [physLogWeights, Real.exp_log (hs i)]

/-- `exp (-H) = S` for `H = -log S`: the transfer of the
logarithmic Hamiltonian is the diagonal operator by `s`. -/
theorem physTransferOp_logWeights {s : ι → ℝ}
    (hs : ∀ i, 0 < s i) :
    physTransferOp (physLogWeights s) = physDiagOp s := by
  apply LinearMap.ext
  intro x
  funext i
  rw [physTransferOp_apply, physDiagOp_apply,
    exp_neg_physLogWeights hs i]

/-- **The finite log/exp characterisation.** Diagonal
weights come from a nonnegative finite physical
Hamiltonian iff every weight lies in `(0, 1]`. -/
theorem phys_exists_nonneg_weights_exp_neg_eq_iff
    {s : ι → ℝ} :
    (∀ i, 0 < s i ∧ s i ≤ 1)
      ↔ ∃ a : ι → ℝ, (∀ i, 0 ≤ a i)
          ∧ ∀ i, Real.exp (-a i) = s i := by
  constructor
  · intro hs
    exact ⟨physLogWeights s, physLogWeights_nonneg hs,
      fun i => exp_neg_physLogWeights (fun j => (hs j).1) i⟩
  · rintro ⟨a, ha, h⟩ i
    constructor
    · rw [← h i]; exact Real.exp_pos _
    · rw [← h i]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ha i))

/-- The logarithmic Hamiltonian weights are unique. -/
theorem phys_weights_eq_log_of_exp_neg_eq {a s : ι → ℝ}
    (h : ∀ i, Real.exp (-a i) = s i) (i : ι) :
    a i = physLogWeights s i := by
  have h1 : Real.log (Real.exp (-a i)) = Real.log (s i) :=
    congrArg Real.log (h i)
  rw [Real.log_exp] at h1
  simp [physLogWeights]
  linarith

/-- Kill: a weight `s i > 1` has no nonnegative finite
physical Hamiltonian; its logarithm is negative. -/
theorem phys_no_nonneg_weights_weight_gt_one {s : ι → ℝ}
    {i : ι} (hi : 1 < s i) :
    ¬ ∃ a : ι → ℝ, (∀ j, 0 ≤ a j)
        ∧ ∀ j, Real.exp (-a j) = s j := by
  rintro ⟨a, ha, h⟩
  rw [← h i] at hi
  have h1 : Real.exp (-a i) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ha i))
  linarith

/-! ## The gap: gap iff no zero mode -/

/-- A spectral gap of `H_phys` above the vacuum: `μ > 0`
and every excited index has energy at least `μ`. -/
def PhysGap (e : ι → ℝ) (vac : ι) (μ : ℝ) : Prop :=
  0 < μ ∧ ∀ i, i ≠ vac → μ ≤ e i

theorem physGap_vacuum_fixed {e : ι → ℝ} {vac : ι}
    (hvac : e vac = 0) :
    physTransferOp e (physBasis vac) = physBasis vac
      ∧ physHamOp e (physBasis vac) = 0 := by
  constructor
  · rw [physTransferOp_basis, hvac]
    simp
  · rw [physHamOp_basis, hvac]
    simp

/-- Kill (vacuum fixed, no global contraction): even the
vacuum basis vector is uncontracted, so no constant
`c < 1` contracts every vector in squared norm. A gap
never promotes to a global contraction at this seat. -/
theorem physTransferOp_no_global_contraction {e : ι → ℝ}
    {vac : ι} (hvac : e vac = 0) {c : ℝ} (hc : c < 1) :
    ¬ ∀ x : PhysFiniteSpace ι,
        physNormSq (physTransferOp e x) ≤ c * physNormSq x := by
  intro h
  have h1 := h (physBasis vac)
  rw [(physGap_vacuum_fixed hvac).1] at h1
  have hnorm : physNormSq (physBasis vac) = 1 := by
    unfold physNormSq
    rw [Finset.sum_eq_single vac]
    · rw [physBasis_apply_self]
      norm_num
    · intro j _ hj
      rw [physBasis_apply_of_ne hj]
      simp
    · simp
  rw [hnorm, mul_one] at h1
  linarith

/-- **Gap iff transfer bound on the excited sector:** a gap
`μ` is exactly a bound `exp (-μ)` on every excited transfer
eigenvalue. -/
theorem physGap_iff_transfer_bound {e : ι → ℝ} (vac : ι)
    {μ : ℝ} (hμ : 0 < μ) :
    PhysGap e vac μ
      ↔ ∀ i, i ≠ vac → Real.exp (-e i) ≤ Real.exp (-μ) := by
  constructor
  · intro h i hi
    exact Real.exp_le_exp.mpr (neg_le_neg (h.2 i hi))
  · intro h
    refine ⟨hμ, fun i hi => ?_⟩
    have h2 := (Real.exp_le_exp).mp (h i hi)
    linarith

/-- **Gap iff no zero mode (finite seat).** For nonnegative
energies with a zero-energy vacuum, a positive gap exists
iff no excited index has energy `0`. Finiteness is
load-bearing: the excited energies form a finite set, so
their minimum, when all are positive, is positive. -/
theorem phys_exists_gap_iff_no_zero_mode {e : ι → ℝ}
    (he : ∀ i, 0 ≤ e i) (vac : ι) :
    (∃ μ, PhysGap e vac μ)
      ↔ ∀ i, i ≠ vac → e i ≠ 0 := by
  constructor
  · rintro ⟨μ, hμ, hle⟩ i hi h0
    have h2 := hle i hi
    rw [h0] at h2
    linarith
  · intro hzero
    by_cases hempty : (Finset.univ.erase vac) = ∅
    · refine ⟨1, one_pos, fun i hi => ?_⟩
      exfalso
      have : i ∈ Finset.univ.erase vac :=
        Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      rw [hempty] at this
      exact Finset.notMem_empty i this
    · obtain ⟨i0, hi0⟩ : (Finset.univ.erase vac).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr hempty
      set A := (Finset.univ.erase vac).image e with hAdef
      have hA : A.Nonempty :=
        ⟨e i0, Finset.mem_image.mpr ⟨i0, hi0, rfl⟩⟩
      refine ⟨A.min' hA, ?_, fun i hi => ?_⟩
      · obtain ⟨j, hj, hjj⟩ :=
          Finset.mem_image.mp (Finset.min'_mem A hA)
        have hjv : j ≠ vac := (Finset.mem_erase.mp hj).1
        rw [← hjj]
        exact lt_of_le_of_ne (he j) (Ne.symm (hzero j hjv))
      · apply Finset.min'_le
        exact Finset.mem_image.mpr
          ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩

/-- Kill (zero mode, restated): an excited zero-energy
index admits no positive gap. -/
theorem phys_zero_mode_no_gap {e : ι → ℝ} (vac : ι)
    {i : ι} (hi : i ≠ vac) (h0 : e i = 0) :
    ¬ ∃ μ, PhysGap e vac μ := by
  rintro ⟨μ, hμ, hle⟩
  have h2 := hle i hi
  rw [h0] at h2
  linarith

/-- Kill (zero mode is spectral): an excited zero mode is a
second zero-energy eigenvector of `H_phys` and a second
fixed vector of the transfer, distinct from the vacuum
basis vector. -/
theorem phys_zero_mode_second_fixed {e : ι → ℝ} {vac i : ι}
    (hi : i ≠ vac) (h0 : e i = 0) :
    physHamOp e (physBasis i) = 0
      ∧ physTransferOp e (physBasis i) = physBasis i
      ∧ physBasis i ≠ physBasis vac := by
  refine ⟨?_, ?_, ?_⟩
  · rw [physHamOp_basis, h0]
    simp
  · rw [physTransferOp_basis, h0]
    simp
  · intro h
    have hcoord := congrFun h i
    rw [physBasis_apply_self, physBasis_apply_of_ne hi] at hcoord
    exact one_ne_zero hcoord

/-- Under a gap, every vector with no vacuum component
contracts in squared norm by `exp (-2μ)`: the gap is a
contraction rate on the excited sector only. -/
theorem physTransferOp_excited_normSq_le {e : ι → ℝ}
    (he : ∀ i, 0 ≤ e i) {vac : ι} {μ : ℝ}
    (hgap : PhysGap e vac μ) {x : PhysFiniteSpace ι}
    (hx : x vac = 0) :
    physNormSq (physTransferOp e x)
      ≤ (Real.exp (-μ)) ^ 2 * physNormSq x := by
  unfold physNormSq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [physTransferOp_apply]
  by_cases hi : i = vac
  · subst hi
    rw [hx]
    simp
  · have hle : Real.exp (-e i) ≤ Real.exp (-μ) :=
      Real.exp_le_exp.mpr (neg_le_neg (hgap.2 i hi))
    have hsq : (Real.exp (-e i)) ^ 2 ≤ (Real.exp (-μ)) ^ 2 := by
      apply pow_le_pow_left₀ (Real.exp_pos _).le hle
    calc (Real.exp (-e i) * x i) ^ 2
        = (Real.exp (-e i)) ^ 2 * (x i) ^ 2 := by ring
      _ ≤ (Real.exp (-μ)) ^ 2 * (x i) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Kill (zero Hamiltonian): if every energy is `0`, the
transfer is the identity and the Hamiltonian is zero; with
an excited index present there is no gap. Positivity of
the form alone prices nothing. -/
theorem phys_zero_energies_no_gap {vac i : ι} (hi : i ≠ vac) :
    physTransferOp (fun _ : ι => (0 : ℝ)) = 1
      ∧ physHamOp (fun _ : ι => (0 : ℝ)) = 0
      ∧ ¬ ∃ μ, PhysGap (fun _ : ι => (0 : ℝ)) vac μ := by
  refine ⟨?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    funext j
    rw [physTransferOp_apply]
    simp
  · apply LinearMap.ext
    intro x
    funext j
    rw [physHamOp_apply]
    simp
  · exact phys_zero_mode_no_gap vac hi rfl

/-! ## The seat, assembled -/

/-- **Assembled finite physical transfer/Hamiltonian pin.**
For nonnegative energies with a zero-energy vacuum on a
finite physical space: `H_phys` is self-adjoint with
nonnegative form, its spectrum is exactly the energy values
and is finite of cardinality at most `card ι`; the transfer
`S = exp (-H_phys)` is self-adjoint, a squared-norm
contraction, kills no vector, its spectrum is exactly the
values `exp (-e i)`, and it is recovered as `exp (-H)` for
the unique logarithmic Hamiltonian of any weights in
`(0, 1]`; a positive gap above the vacuum exists iff there
is no excited zero mode, and under a gap the excited sector
contracts by `exp (-2μ)` in squared norm — while the vacuum
stays fixed, so no global contraction holds.
NO CLAIM, dials 1/4: finite diagonal seat only. -/
theorem transfer_hamiltonian_physical_seat {e : ι → ℝ}
    (he : ∀ i, 0 ≤ e i) (vac : ι) (hvac : e vac = 0) :
    (∀ x y : PhysFiniteSpace ι,
        physInner (physHamOp e x) y
          = physInner x (physHamOp e y))
    ∧ (∀ x : PhysFiniteSpace ι,
        0 ≤ physInner x (physHamOp e x))
    ∧ (∀ lam : ℝ,
        (∃ x : PhysFiniteSpace ι, x ≠ 0
            ∧ physHamOp e x = lam • x)
          ↔ lam ∈ physHamSpectrum e)
    ∧ (physHamSpectrum e).card ≤ Fintype.card ι
    ∧ (∀ x y : PhysFiniteSpace ι,
        physInner (physTransferOp e x) y
          = physInner x (physTransferOp e y))
    ∧ (∀ x : PhysFiniteSpace ι,
        physNormSq (physTransferOp e x) ≤ physNormSq x)
    ∧ (∀ x : PhysFiniteSpace ι,
        physTransferOp e x = 0 ↔ x = 0)
    ∧ (∀ lam : ℝ,
        (∃ x : PhysFiniteSpace ι, x ≠ 0
            ∧ physTransferOp e x = lam • x)
          ↔ lam ∈ physTransferSpectrum e)
    ∧ physTransferOp e (physBasis vac) = physBasis vac
    ∧ ((∃ μ, PhysGap e vac μ)
        ↔ ∀ i, i ≠ vac → e i ≠ 0)
    ∧ (∀ {μ : ℝ}, PhysGap e vac μ →
        ∀ {x : PhysFiniteSpace ι}, x vac = 0 →
          physNormSq (physTransferOp e x)
            ≤ (Real.exp (-μ)) ^ 2 * physNormSq x)
    ∧ (∀ s : ι → ℝ, (∀ i, 0 < s i ∧ s i ≤ 1) →
        physTransferOp (physLogWeights s) = physDiagOp s) :=
  ⟨fun x y => physHamOp_self_adjoint e x y,
    fun x => physHamOp_inner_self_nonneg he x,
    fun lam => physHamOp_eigenvalue_iff e lam,
    physHamSpectrum_card_le e,
    fun x y => physTransferOp_self_adjoint e x y,
    fun x => physTransferOp_normSq_le he x,
    fun x => physTransferOp_eq_zero_iff e,
    fun lam => physTransferOp_eigenvalue_iff e lam,
    (physGap_vacuum_fixed hvac).1,
    phys_exists_gap_iff_no_zero_mode he vac,
    fun {μ} (hgap : PhysGap e vac μ) {x} (hx : x vac = 0) =>
      physTransferOp_excited_normSq_le he hgap hx,
    fun s hs => physTransferOp_logWeights (fun i => (hs i).1)⟩

end ThetLogos
