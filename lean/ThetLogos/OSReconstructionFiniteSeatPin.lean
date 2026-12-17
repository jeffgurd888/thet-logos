import ThetLogos.OSBundleSeatPin

/-!
# OS reconstruction, finite pieces at the Weyl seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.
Census at lane start: 20,273 strict / 999 modules,
ledger 369 (parent integration owns any update).

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

`OSBundleSeatPin` read the Osterwalder--Schrader bundle off
the finite Weyl generating functional
`Z(α) = ⟨Ω, W(α)Ω⟩ = exp(-‖α‖²/2)`: regularity, the
reflection-positivity Gram form, mode-permutation covariance,
vacuum uniqueness up to phase, and disjoint cluster
factorization. `OSReconstructionSeatPin` stated the continuum
reconstruction implication seat (IF the analytic-continuation
hole is supplied, THEN a Wightman-pinned family), with no
inhabitant constructed. This brick takes the next finite step
between them: the reconstruction *mechanism* itself, run at
finite level on the coherent family `α ↦ W(α)Ω`, where every
step that continuum OS reconstruction performs abstractly has
an explicit finite shadow that can be checked outright:

* Reconstructed vectors and Gram kernel: the coherent vector
  `osFiniteReconVector α = W(α)Ω` is a unit vector, equals
  the vacuum iff `α = 0`, and its Gram kernel is
  `exp(i Im⟨α,β⟩) Z(β - α)`, conjugate-symmetric, bounded by
  `1` in norm, with vacuum row/column equal to `Z` itself.
* GNS quotient kernel: for a finite family, the Gram sum is
  exactly the squared norm of the linear combination
  `osFiniteReconCombo`, so the Gram sum vanishes iff the
  combination vanishes — the null space the reconstruction
  quotient divides by, identified exactly, with
  Cauchy--Schwarz for combinations and sesquilinearity in the
  coefficients. The quotient is genuinely needed: a redundant
  family (`α, α` with coefficients `1, -1`) has a nonzero
  coefficient vector in the null space.
* Transfer / translation shadow: displacement acts on
  reconstructed vectors by the Weyl product law
  `W(β) (W(α)Ω) = exp(-i Im⟨β,α⟩) • W(β + α)Ω`, exactly
  (no phase) for disjointly supported tests; it preserves
  norms and all Gram entries; the field unitaries form an
  exact one-parameter-style group law on the vacuum
  (`U(f + g)Ω = U(f) (U(g)Ω)`, `U(-f) (U(f)Ω) = Ω`), and
  `t ↦ W(tα)Ω` is continuous — the finite shadows of the
  reconstructed translation group and its strong continuity.
* Covariance of the reconstructed kernel: mode permutations
  leave every Gram entry unchanged; test-sequence conjugation
  (the finite reflection) conjugates every Gram entry, and
  the reflected diagonal `⟨W(-α)Ω, W(α)Ω⟩ = Z(α + α)` is a
  nonnegative real.
* Cluster: disjointly supported tests have Gram entry
  `Z(α) Z(β)`, the vacuum-expectation product.

Kills at full volume: no two coherent vectors are orthogonal
(the Gram kernel never vanishes), and its norm is `< 1` off
the diagonal, so distinct tests give genuinely distinct,
non-orthogonal reconstructed vectors; `W(α)Ω ≠ W(-α)Ω` for
`α ≠ 0`, so reflection does not fix reconstructed vectors;
the Gram form is degenerate on redundant families, so the
reconstruction quotient cannot be skipped; and everything
here is Gaussian/free-field — the kernel is the exponential
of a quadratic, so nothing here is a non-Gaussian or
interacting witness.

FENCE ON ITS FACE: finite-support test sequences at the
complexified completed occupation seat only. This is NOT
the Osterwalder--Schrader reconstruction theorem and NOT an
inhabitant of the continuum `OSBundle`: no Schwinger
distributions on `ℝ⁴ⁿ`, no positive-time Schwartz algebra,
no quotient/completion of a distribution algebra (the
Hilbert space here is already constructed, and the Gram
kernel is read off it, not used to build it), no Euclidean
motions of spacetime points, no analytic continuation to
Minkowski space, no Wightman functions, no spectral
condition or reconstructed Hamiltonian, no interacting
measure, NOT continuum QFT/Yang--Mills/Clay. Euclidean
covariance (E1) at spacetime level stands.
FRONTIER: continuum Schwinger distributions and each
E0--E4 clause at spacetime level, the OS quotient and
completion from reflection positivity, analytic
continuation (Bargmann--Hall--Wightman / edge-of-the-wedge)
and the Wightman pin, the reconstructed translation group
and Hamiltonian with spectral condition, an
interacting/non-Gaussian inhabitant, `ℓ²` test sequences.
-/
open Filter Topology

namespace ThetLogos

/-! ## Reconstructed vectors and their Gram kernel -/

/-- Finite reconstructed vector: the coherent vector
`W(α)Ω` attached to a finite-support test sequence. In
continuum OS reconstruction the analogous vector is the
class of a positive-time test function in the quotient by
the reflection-positivity null space; here the Hilbert
space is already built and the vector is explicit. -/
noncomputable def osFiniteReconVector (α : ℕ →₀ ℂ) :
    ComplexOccupationHilbert :=
  weylDisplacement α complexOccupationVacuum

/-- Gram kernel of the reconstructed family. -/
noncomputable def osFiniteReconGram (α β : ℕ →₀ ℂ) : ℂ :=
  inner ℂ (osFiniteReconVector α) (osFiniteReconVector β)

/-- Finite linear combination of reconstructed vectors:
the finite analogue of an element of the pre-Hilbert space
before the reconstruction quotient. -/
noncomputable def osFiniteReconCombo {ι : Type*}
    (s : Finset ι) (c : ι → ℂ) (α : ι → ℕ →₀ ℂ) :
    ComplexOccupationHilbert :=
  ∑ i ∈ s, c i • osFiniteReconVector (α i)

theorem osFiniteReconVector_zero :
    osFiniteReconVector 0 = complexOccupationVacuum :=
  weylDisplacement_zero _

theorem norm_osFiniteReconVector (α : ℕ →₀ ℂ) :
    ‖osFiniteReconVector α‖ = 1 := by
  rw [osFiniteReconVector, norm_weylDisplacement,
    complexOccupationVacuum_norm]

theorem osFiniteReconVector_ne_zero (α : ℕ →₀ ℂ) :
    osFiniteReconVector α ≠ 0 := by
  intro h
  have hnorm := norm_osFiniteReconVector α
  rw [h, norm_zero] at hnorm
  exact one_ne_zero hnorm.symm

/-- The reconstructed vacuum is hit only by the zero test:
reconstruction does not collapse a nonzero test onto the
vacuum. -/
theorem osFiniteReconVector_eq_vacuum_iff
    {α : ℕ →₀ ℂ} :
    osFiniteReconVector α = complexOccupationVacuum
      ↔ α = 0 :=
  weylDisplacement_vacuum_eq_vacuum_iff

theorem osFiniteReconGram_self (α : ℕ →₀ ℂ) :
    osFiniteReconGram α α = 1 :=
  inner_coherent_vacuum_self α

/-- Gram kernel in generating form:
`⟨W(α)Ω, W(β)Ω⟩ = exp(i Im⟨α,β⟩) Z(β - α)`. -/
theorem osFiniteReconGram_eq (α β : ℕ →₀ ℂ) :
    osFiniteReconGram α β
      = Complex.exp
            (Complex.I * (weylTestInner α β).im)
          * osGen (β - α) :=
  inner_coherent_vacuum α β

theorem osFiniteReconGram_conj_symm (α β : ℕ →₀ ℂ) :
    osFiniteReconGram β α
      = (starRingEnd ℂ) (osFiniteReconGram α β) := by
  rw [osFiniteReconGram, osFiniteReconGram,
    inner_conj_symm]

theorem norm_osFiniteReconGram_le_one (α β : ℕ →₀ ℂ) :
    ‖osFiniteReconGram α β‖ ≤ 1 := by
  calc ‖osFiniteReconGram α β‖
      ≤ ‖osFiniteReconVector α‖
          * ‖osFiniteReconVector β‖ :=
        norm_inner_le_norm _ _
    _ = 1 := by
        rw [norm_osFiniteReconVector,
          norm_osFiniteReconVector, mul_one]

/-- Vacuum row of the Gram kernel is the generating
functional itself: `⟨Ω, W(α)Ω⟩ = Z(α)`. -/
theorem osFiniteReconGram_zero_left (α : ℕ →₀ ℂ) :
    osFiniteReconGram 0 α = osGen α := by
  rw [osFiniteReconGram, osFiniteReconVector_zero]
  rfl

/-- Vacuum column likewise: `⟨W(α)Ω, Ω⟩ = Z(α)`, using
that `Z` is real and even. -/
theorem osFiniteReconGram_zero_right (α : ℕ →₀ ℂ) :
    osFiniteReconGram α 0 = osGen α := by
  rw [osFiniteReconGram_eq]
  simp [weylTestInner_zero_right, osGen_neg]

/-- Kill: no two reconstructed vectors are orthogonal.
The Gram kernel never vanishes — coherent vectors are
never an orthogonal family, so reconstruction from this
kernel cannot be read as an orthonormal expansion. -/
theorem osFiniteReconGram_ne_zero (α β : ℕ →₀ ℂ) :
    osFiniteReconGram α β ≠ 0 := by
  intro h
  have hnorm : ‖osFiniteReconGram α β‖
      = Real.exp (-(weylNormSq (β - α) / 2)) :=
    norm_inner_coherent_vacuum α β
  rw [h, norm_zero] at hnorm
  exact (Real.exp_pos _).ne' hnorm.symm

/-- Kill, off-diagonal strictness: distinct tests give
Gram norm `< 1`, so distinct reconstructed vectors are
never equal up to phase. -/
theorem norm_osFiniteReconGram_lt_one_of_ne
    {α β : ℕ →₀ ℂ} (h : α ≠ β) :
    ‖osFiniteReconGram α β‖ < 1 := by
  have hnorm : ‖osFiniteReconGram α β‖
      = Real.exp (-(weylNormSq (β - α) / 2)) :=
    norm_inner_coherent_vacuum α β
  rw [hnorm]
  apply Real.exp_lt_one_iff.mpr
  have hpos : 0 < weylNormSq (β - α) :=
    weylNormSq_pos_of_ne_zero (sub_ne_zero.mpr
      (Ne.symm h))
  linarith

/-- Reflected diagonal: `⟨W(-α)Ω, W(α)Ω⟩ = Z(α + α)`,
a nonnegative real — the one-state reflection-positivity
value of the reconstructed family. -/
theorem osFiniteReconGram_neg_self (α : ℕ →₀ ℂ) :
    osFiniteReconGram (-α) α = osGen (α + α) :=
  inner_reflected_coherent_vacuum α

theorem osFiniteReconGram_neg_self_nonneg (α : ℕ →₀ ℂ) :
    0 ≤ (osFiniteReconGram (-α) α).re
      ∧ (osFiniteReconGram (-α) α).im = 0 :=
  inner_reflected_coherent_vacuum_nonneg α

/-- Kill: reflection does not fix a nonzero reconstructed
vector, `W(α)Ω ≠ W(-α)Ω` for `α ≠ 0`. Otherwise the
reflected diagonal would be `1`, but it is `Z(α + α)`
with real part `< 1`. -/
theorem osFiniteReconVector_ne_neg {α : ℕ →₀ ℂ}
    (hα : α ≠ 0) :
    osFiniteReconVector α ≠ osFiniteReconVector (-α) := by
  intro h
  have hgram : osFiniteReconGram (-α) α = 1 := by
    rw [osFiniteReconGram, ← h]
    exact inner_coherent_vacuum_self α
  rw [osFiniteReconGram_neg_self] at hgram
  exact osGen_not_const_one (α := α + α) (by
    intro h0
    apply hα
    ext i
    have hi := congrFun (congrArg DFunLike.coe h0) i
    simp only [Finsupp.add_apply, Finsupp.coe_zero,
      Pi.zero_apply] at hi ⊢
    have h2 : (2 : ℂ) * α i = 0 := by
      linear_combination hi
    simpa using h2) hgram

/-! ## The GNS quotient kernel, finite form -/

/-- Gram sum of a finite combination, expanded: the
sesquilinear form of the reconstruction, before quotient. -/
theorem inner_osFiniteReconCombo_self {ι : Type*}
    (s : Finset ι) (c : ι → ℂ) (α : ι → ℕ →₀ ℂ) :
    inner ℂ (osFiniteReconCombo s c α)
        (osFiniteReconCombo s c α)
      = ∑ i ∈ s, ∑ j ∈ s,
          (starRingEnd ℂ) (c i) * c j
            * osFiniteReconGram (α i) (α j) := by
  rw [osFiniteReconCombo, sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_left, inner_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_smul_right, osFiniteReconGram]
  ring

/-- The Gram sum is exactly a squared norm: finite
reflection positivity with the norm named, not merely an
existential nonnegative real. -/
theorem osFiniteRecon_gram_sum_eq_norm_sq {ι : Type*}
    (s : Finset ι) (c : ι → ℂ) (α : ι → ℕ →₀ ℂ) :
    (∑ i ∈ s, ∑ j ∈ s,
        (starRingEnd ℂ) (c i) * c j
          * osFiniteReconGram (α i) (α j))
      = ((‖osFiniteReconCombo s c α‖ ^ 2 : ℝ) : ℂ) := by
  rw [← inner_osFiniteReconCombo_self,
    inner_self_eq_norm_sq_to_K]
  simp

/-- The null space of the reconstruction form, identified
exactly: the Gram sum vanishes iff the combination itself
vanishes. This is the kernel the OS quotient divides by,
at finite level. -/
theorem osFiniteReconCombo_eq_zero_iff {ι : Type*}
    (s : Finset ι) (c : ι → ℂ) (α : ι → ℕ →₀ ℂ) :
    osFiniteReconCombo s c α = 0
      ↔ (∑ i ∈ s, ∑ j ∈ s,
          (starRingEnd ℂ) (c i) * c j
            * osFiniteReconGram (α i) (α j)) = 0 := by
  rw [osFiniteRecon_gram_sum_eq_norm_sq]
  constructor
  · intro h
    rw [h]
    simp
  · intro h
    have hnorm : ‖osFiniteReconCombo s c α‖ ^ 2 = 0 := by
      exact_mod_cast h
    have : ‖osFiniteReconCombo s c α‖ = 0 := by
      simpa using hnorm
    exact norm_eq_zero.mp this

/-- Kill: the Gram form is degenerate on redundant
families, so the reconstruction quotient cannot be
skipped. The family `(α, α)` with coefficients `(1, -1)`
is a nonzero coefficient vector in the null space. -/
theorem osFiniteReconCombo_redundant_null (α : ℕ →₀ ℂ) :
    osFiniteReconCombo Finset.univ ![1, -1] ![α, α] = 0
      ∧ (![1, -1] : Fin 2 → ℂ) ≠ 0 := by
  constructor
  · rw [osFiniteReconCombo, Fin.sum_univ_two]
    simp
  · intro h
    have h0 := congrFun h 0
    simp at h0

theorem osFiniteReconCombo_empty {ι : Type*}
    (c : ι → ℂ) (α : ι → ℕ →₀ ℂ) :
    osFiniteReconCombo (∅ : Finset ι) c α = 0 := by
  simp [osFiniteReconCombo]

/-- A single reconstructed vector with coefficient `c`
has norm `‖c‖`: the one-dimensional reconstruction is
faithful. -/
theorem norm_osFiniteReconCombo_singleton {ι : Type*}
    (i : ι) (c : ι → ℂ) (α : ι → ℕ →₀ ℂ) :
    ‖osFiniteReconCombo {i} c α‖ = ‖c i‖ := by
  rw [osFiniteReconCombo, Finset.sum_singleton,
    norm_smul, norm_osFiniteReconVector, mul_one]

theorem osFiniteReconCombo_add_coeff {ι : Type*}
    (s : Finset ι) (c d : ι → ℂ) (α : ι → ℕ →₀ ℂ) :
    osFiniteReconCombo s (c + d) α
      = osFiniteReconCombo s c α
        + osFiniteReconCombo s d α := by
  rw [osFiniteReconCombo, osFiniteReconCombo,
    osFiniteReconCombo, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.add_apply, add_smul]

theorem osFiniteReconCombo_smul_coeff {ι : Type*}
    (s : Finset ι) (k : ℂ) (c : ι → ℂ)
    (α : ι → ℕ →₀ ℂ) :
    osFiniteReconCombo s (k • c) α
      = k • osFiniteReconCombo s c α := by
  rw [osFiniteReconCombo, osFiniteReconCombo,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply, smul_eq_mul, smul_smul]

/-- Pairing a combination against one reconstructed
vector expands through the Gram kernel. -/
theorem inner_osFiniteReconCombo_vector {ι : Type*}
    (s : Finset ι) (c : ι → ℂ) (α : ι → ℕ →₀ ℂ)
    (β : ℕ →₀ ℂ) :
    inner ℂ (osFiniteReconCombo s c α)
        (osFiniteReconVector β)
      = ∑ i ∈ s, (starRingEnd ℂ) (c i)
          * osFiniteReconGram (α i) β := by
  rw [osFiniteReconCombo, sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_left, osFiniteReconGram]

theorem inner_vector_osFiniteReconCombo {ι : Type*}
    (s : Finset ι) (c : ι → ℂ) (α : ι → ℕ →₀ ℂ)
    (β : ℕ →₀ ℂ) :
    inner ℂ (osFiniteReconVector β)
        (osFiniteReconCombo s c α)
      = ∑ i ∈ s, c i * osFiniteReconGram β (α i) := by
  rw [osFiniteReconCombo, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_right, osFiniteReconGram]

/-- Cauchy--Schwarz for reconstructed combinations: the
finite form of the estimate that makes the OS quotient
inner product well-defined on null-space cosets. -/
theorem norm_inner_osFiniteReconCombo_le {ι : Type*}
    (s : Finset ι) (c d : ι → ℂ) (α : ι → ℕ →₀ ℂ) :
    ‖inner ℂ (osFiniteReconCombo s c α)
        (osFiniteReconCombo s d α)‖
      ≤ ‖osFiniteReconCombo s c α‖
        * ‖osFiniteReconCombo s d α‖ :=
  norm_inner_le_norm _ _

/-! ## Transfer: displacement action on reconstructed
vectors -/

/-- Transfer action, Weyl product law form:
`W(β) (W(α)Ω) = exp(-i Im⟨β,α⟩) • W(β + α)Ω`. The finite
shadow of Euclidean translation acting on reconstructed
states; the phase is the obstruction to it being a plain
shift of tests. -/
theorem weylDisplacement_osFiniteReconVector
    (α β : ℕ →₀ ℂ) :
    weylDisplacement β (osFiniteReconVector α)
      = Complex.exp
            (-Complex.I * (weylTestInner β α).im)
          • osFiniteReconVector (β + α) :=
  weylDisplacement_mul β α _

/-- For disjointly supported tests the transfer is an
exact shift, no phase: separated modes reconstruct
independently. -/
theorem weylDisplacement_osFiniteReconVector_of_disjoint
    {α β : ℕ →₀ ℂ}
    (h : Disjoint β.support α.support) :
    weylDisplacement β (osFiniteReconVector α)
      = osFiniteReconVector (β + α) :=
  weylDisplacement_mul_vacuum_of_disjoint h

theorem weylDisplacement_neg_osFiniteReconVector
    (α : ℕ →₀ ℂ) :
    weylDisplacement (-α) (osFiniteReconVector α)
      = complexOccupationVacuum :=
  weylDisplacement_inv_apply' α _

/-- Transfer preserves every Gram entry: the reconstructed
kernel is invariant under simultaneous displacement, the
finite shadow of translation invariance of the physical
inner product. -/
theorem inner_weylDisplacement_osFiniteReconVector
    (α β γ : ℕ →₀ ℂ) :
    inner ℂ (weylDisplacement γ (osFiniteReconVector α))
        (weylDisplacement γ (osFiniteReconVector β))
      = osFiniteReconGram α β :=
  weylDisplacement_inner γ _ _

theorem norm_weylDisplacement_osFiniteReconVector
    (α β : ℕ →₀ ℂ) :
    ‖weylDisplacement β (osFiniteReconVector α)‖ = 1 := by
  rw [norm_weylDisplacement, norm_osFiniteReconVector]

/-- Field transfer group law on the vacuum:
`U(f + g)Ω = U(f) (U(g)Ω)`, exact, no phase — the finite
shadow of the reconstructed one-parameter translation
group law. -/
theorem weylFieldUnitary_add_vacuum (f g : ℕ →₀ ℝ) :
    weylFieldUnitary (f + g) complexOccupationVacuum
      = weylFieldUnitary f
          (weylFieldUnitary g complexOccupationVacuum) :=
  weylFieldUnitary_add_apply f g _

theorem weylFieldUnitary_zero_vacuum :
    weylFieldUnitary 0 complexOccupationVacuum
      = complexOccupationVacuum := by
  rw [weylFieldUnitary_apply]
  simp [complexOfRealTest, weylDisplacement_zero]

theorem weylFieldUnitary_neg_vacuum (f : ℕ →₀ ℝ) :
    weylFieldUnitary (-f)
        (weylFieldUnitary f complexOccupationVacuum)
      = complexOccupationVacuum := by
  have h := weylFieldUnitary_add_vacuum (-f) f
  rw [neg_add_cancel, weylFieldUnitary_zero_vacuum] at h
  exact h.symm

/-- Vacuum expectation of the field transfer is the field
generating functional. -/
theorem inner_vacuum_weylFieldUnitary (f : ℕ →₀ ℝ) :
    inner ℂ complexOccupationVacuum
        (weylFieldUnitary f complexOccupationVacuum)
      = osFieldGen f :=
  rfl

/-- Kill: a nonzero field test moves the vacuum,
`U(f)Ω ≠ Ω` for `f ≠ 0` — the transfer action is not
trivial, so the reconstructed theory is not the zero
theory. -/
theorem weylFieldUnitary_vacuum_ne_vacuum {f : ℕ →₀ ℝ}
    (hf : f ≠ 0) :
    weylFieldUnitary f complexOccupationVacuum
      ≠ complexOccupationVacuum := by
  rw [weylFieldUnitary_apply]
  intro h
  have htest : Complex.I • complexOfRealTest f = 0 :=
    weylDisplacement_vacuum_eq_vacuum_iff.mp h
  have hreal : complexOfRealTest f = 0 := by
    rcases smul_eq_zero.mp htest with hI | h0
    · exact absurd hI Complex.I_ne_zero
    · exact h0
  apply hf
  ext i
  have hi := congrFun (congrArg DFunLike.coe hreal) i
  simp only [complexOfRealTest_apply, Finsupp.coe_zero,
    Pi.zero_apply, Complex.ofReal_eq_zero] at hi
  exact hi

/-- Strong continuity shadow: `t ↦ W(tα)Ω` is continuous,
the finite form of the continuity the reconstructed
translation group must have for Stone's theorem to apply. -/
theorem continuous_osFiniteReconVector_smul
    (α : ℕ →₀ ℂ) :
    Continuous fun t : ℝ =>
      osFiniteReconVector (t • α) :=
  continuous_weylDisplacement_real_smul α _

/-! ## Covariance and cluster of the reconstructed
kernel -/

/-- Mode permutations leave every Gram entry unchanged:
finite covariance of the reconstructed kernel. -/
theorem osFiniteReconGram_osPermTest (σ : Equiv.Perm ℕ)
    (α β : ℕ →₀ ℂ) :
    osFiniteReconGram (osPermTest σ α) (osPermTest σ β)
      = osFiniteReconGram α β := by
  rw [osFiniteReconGram_eq, osFiniteReconGram_eq,
    weylTestInner_osPermTest]
  congr 1
  have hsub : osPermTest σ β - osPermTest σ α
      = osPermTest σ (β - α) := by
    ext i
    simp [osPermTest]
  rw [hsub, osGen_osPermTest]

/-- Test-sequence conjugation conjugates the test pairing:
the finite reflection is anti-linear on tests. -/
theorem weylTestInner_osReflectTest (α β : ℕ →₀ ℂ) :
    weylTestInner (osReflectTest α) (osReflectTest β)
      = (starRingEnd ℂ) (weylTestInner α β) := by
  have hsub : (osReflectTest α).support ⊆ α.support := by
    intro i hi
    rw [Finsupp.mem_support_iff, osReflectTest_apply]
      at hi
    rw [Finsupp.mem_support_iff]
    exact fun h0 => hi (by simp [h0])
  rw [weylTestInner_eq_sum_of_subset hsub, weylTestInner,
    map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [osReflectTest_apply, map_mul, mul_comm]

/-- Reflection conjugates every Gram entry: the finite
shadow of reflection positivity's anti-linear involution
on the reconstructed space. -/
theorem osFiniteReconGram_osReflectTest (α β : ℕ →₀ ℂ) :
    osFiniteReconGram (osReflectTest α) (osReflectTest β)
      = (starRingEnd ℂ) (osFiniteReconGram α β) := by
  rw [osFiniteReconGram_eq, osFiniteReconGram_eq,
    weylTestInner_osReflectTest]
  have hsub : osReflectTest β - osReflectTest α
      = osReflectTest (β - α) := by
    ext i
    simp [osReflectTest_apply, map_sub]
  rw [hsub, osGen_osReflectTest, map_mul]
  congr 1
  · rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_im]
  · rw [osGen_eq_ofReal_exp]
    exact (Complex.conj_ofReal _).symm

/-- Cluster: disjointly supported tests have Gram entry
the product of vacuum expectations, `Z(α) Z(β)`. -/
theorem osFiniteReconGram_of_disjoint {α β : ℕ →₀ ℂ}
    (h : Disjoint α.support β.support) :
    osFiniteReconGram α β = osGen α * osGen β :=
  inner_coherent_factor_of_disjoint h

/-! ## Headline pin -/

/-- Headline pin, scoped fence on its face: finite OS
reconstruction pieces from the OS bundle generating
functional — unit reconstructed vectors with explicit Gram
kernel, the GNS null space identified exactly with a
redundant-family degeneracy kill, exact transfer action
and field group law, permutation covariance and reflection
conjugation of the kernel, disjoint cluster factorization,
with no-orthogonality and reflection-nonfixing kills.
NO CLAIM, dials 1/4: this is not the OS reconstruction
theorem, not a continuum `OSBundle` inhabitant, not
analytic continuation or Wightman functions, not continuum
QFT/Yang--Mills/Clay, and no interacting/non-Gaussian
content is claimed. -/
theorem os_reconstruction_finite_seat_pin
    {α β : ℕ →₀ ℂ} (hα : α ≠ 0)
    (hdisj : Disjoint α.support β.support)
    (f : ℕ →₀ ℝ) :
    osFiniteReconVector 0 = complexOccupationVacuum
      ∧ (∀ γ, ‖osFiniteReconVector γ‖ = 1)
      ∧ (∀ γ δ, osFiniteReconGram γ δ
          = Complex.exp
              (Complex.I * (weylTestInner γ δ).im)
            * osGen (δ - γ))
      ∧ (∀ (s : Finset ℕ) (c : ℕ → ℂ)
          (γ : ℕ → ℕ →₀ ℂ),
          osFiniteReconCombo s c γ = 0
            ↔ (∑ i ∈ s, ∑ j ∈ s,
                (starRingEnd ℂ) (c i) * c j
                  * osFiniteReconGram (γ i) (γ j))
              = 0)
      ∧ osFiniteReconCombo Finset.univ ![1, -1] ![α, α]
          = 0
      ∧ (∀ γ δ, weylDisplacement δ
            (osFiniteReconVector γ)
          = Complex.exp
              (-Complex.I * (weylTestInner δ γ).im)
            • osFiniteReconVector (δ + γ))
      ∧ weylFieldUnitary (-f)
            (weylFieldUnitary f complexOccupationVacuum)
          = complexOccupationVacuum
      ∧ Continuous (fun t : ℝ =>
          osFiniteReconVector (t • α))
      ∧ (∀ σ : Equiv.Perm ℕ,
          osFiniteReconGram (osPermTest σ α)
              (osPermTest σ β)
            = osFiniteReconGram α β)
      ∧ osFiniteReconGram (osReflectTest α)
            (osReflectTest β)
          = (starRingEnd ℂ) (osFiniteReconGram α β)
      ∧ osFiniteReconGram α β = osGen α * osGen β
      ∧ osFiniteReconGram α β ≠ 0
      ∧ osFiniteReconVector α
          ≠ osFiniteReconVector (-α) := by
  refine ⟨osFiniteReconVector_zero,
    fun γ => norm_osFiniteReconVector γ,
    fun γ δ => osFiniteReconGram_eq γ δ,
    fun s c γ => osFiniteReconCombo_eq_zero_iff s c γ,
    (osFiniteReconCombo_redundant_null α).1,
    fun γ δ => weylDisplacement_osFiniteReconVector γ δ,
    weylFieldUnitary_neg_vacuum f,
    continuous_osFiniteReconVector_smul α,
    fun σ => osFiniteReconGram_osPermTest σ α β,
    osFiniteReconGram_osReflectTest α β,
    osFiniteReconGram_of_disjoint hdisj,
    osFiniteReconGram_ne_zero α β,
    osFiniteReconVector_ne_neg hα⟩

end ThetLogos
