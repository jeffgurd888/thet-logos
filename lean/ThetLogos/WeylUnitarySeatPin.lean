import ThetLogos.ComplexWeylMomentumSeatPin

/-!
# Weyl unitaries at the complex occupation seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledger 364 (`ComplexWeylMomentumSeatPin`) built the complex
field `φ(f) = a(f) + a†(f)` and momentum
`π(f) = (a(f) - a†(f)) / (2i)` for finite-support real test
sequences, proved `[φ(f), π(g)] = i⟨f,g⟩` on the
finite-support core, and named the frontier exactly: no Weyl
unitary `exp(iφ(f))` / `exp(iπ(f))`, because `φ(f)`, `π(f)`
are unbounded and Mathlib's exponential is for bounded
operators. This brick takes the explicit Fock displacement
route named there, fence on its face.

For a finite-support complex test sequence `α : ℕ →₀ ℂ` the
displacement generator on the finite-support core is
`G(α) = ∑ᵢ αᵢ aᵢ† - conj(αᵢ) aᵢ`, anti-symmetric for the
core inner product, with `[aᵢ, G(α)] = αᵢ`,
`[aᵢ†, G(α)] = conj(αᵢ)` and
`[G(α), G(β)] = conj(⟨α,β⟩) - ⟨α,β⟩ = -2i Im⟨α,β⟩`
(scalar). Finite-support vectors are analytic for `G(α)`:
the series `W(α)x = ∑ₙ G(α)ⁿx / n!` converges in the
completed complex occupation space, preserves inner products
on the core, and extends by density to a linear isometry
`W(α)` of the whole space. Conjugation holds in the
weighted one-mode domains,
`aᵢ W(α) = W(α)(aᵢ + αᵢ)` and
`aᵢ† W(α) = W(α)(aᵢ† + conj(αᵢ))`, first on the core and
then on the full weighted domain by cutoff approximation.
The vacuum image is the coherent eigenvector
`aᵢ W(α)Ω = αᵢ W(α)Ω` with vacuum coordinate
`exp(-‖α‖²/2)`, coherent eigenvectors are unique given the
vacuum coordinate, and induction on occupation gives the
Weyl product law on the whole space

  `W(α) W(β) = exp(-i Im⟨α,β⟩) • W(α + β)`,

hence `W(α)` is surjective with inverse `W(-α)`, its
adjoint is `W(-α)`, and it is a unitary operator. The field
and momentum Weyl unitaries are
`U(f) = W(i f)` and `V(g) = W(-g/2)` for finite-support
real `f, g` (the `1/2` is the ledger-364 normalization
`φ = a + a†`, `π = (a - a†)/(2i)`), satisfying the Weyl
relation `U(f) V(g) = exp(-i⟨f,g⟩) • V(g) U(f)`, the group
laws in `f` and in `g`, strong continuity in the scaling
parameter, and generator identification on the core:
`(d/dt)|₀ U(tf)x = i φ(f)x`,
`(d/dt)|₀ V(tg)x = i π(g)x` for finite-support `x`.

Kills at full volume: `φ(f)` and `π(f)` remain unbounded
for `f ≠ 0` (ledger 364), so these unitaries are NOT formed
by the bounded-operator exponential of `φ(f)` or `π(f)`,
and no bounded everywhere-defined operator equals `φ(f)`
or `π(f)`; for `α ≠ 0` the displacement does not preserve
the finite-support core (`W(α)Ω` has infinitely many nonzero
coordinates), so the series does not terminate and the core
is not invariant; `U(f)` and `V(f)` do not commute in
the exhibited single-mode case `⟨f,f⟩ = 1`, so the Weyl
phase is not decorative.

FENCE ON ITS FACE: finite-support complex test sequences
`α` and finite-support real `f, g` at the complexified
completed occupation seat only. No essential
self-adjointness of the complex `φ(f)` / `π(f)` is claimed
here, and `U(f)`, `V(g)` are not identified with
`exp(i closure φ(f))` / `exp(i closure π(g))` by Stone's
theorem or unbounded functional calculus — that
identification, complex essential self-adjointness, `ℓ²`
(non-finite-support) test sequences, the OS bundle and a
continuum represented field remain frontier. NOT continuum
QFT/Yang--Mills/Clay. Euclidean covariance (E1) stands.
FRONTIER: complex essential self-adjointness and the
Stone/functional-calculus identification of these
unitaries, `ℓ²` test sequences, OS bundle / continuum
represented field.
-/
open Filter Topology
open scoped LinearPMap ENNReal

namespace ThetLogos

/-! ## The finite-support core as a module -/

/-- The finite-support core of the complex occupation seat,
as a type. -/
abbrev ComplexCore := ↥complexFiniteSupportDomain

/-- One-mode annihilation `aᵢ` on the finite-support core. -/
noncomputable def coreAnnihilation (i : ℕ) :
    ComplexCore →ₗ[ℂ] ComplexCore where
  toFun x := ⟨complexAnnihilationOperatorAt i
      ⟨x.1, complexFinite_le_fieldDomainAt i x.2⟩,
    complexAnnihilationOperatorAt_mem_finiteSupportDomain
      i x.2 (complexFinite_le_fieldDomainAt i x.2)⟩
  map_add' x y := by
    apply Subtype.ext
    show complexAnnihilationOperatorAt i
        ⟨(x + y).1, _⟩
      = complexAnnihilationOperatorAt i ⟨x.1, _⟩
        + complexAnnihilationOperatorAt i ⟨y.1, _⟩
    have h := map_add
      (complexAnnihilationOperatorAt i).toFun
      ⟨x.1, complexFinite_le_fieldDomainAt i x.2⟩
      ⟨y.1, complexFinite_le_fieldDomainAt i y.2⟩
    exact h
  map_smul' r x := by
    apply Subtype.ext
    show complexAnnihilationOperatorAt i ⟨(r • x).1, _⟩
      = r • complexAnnihilationOperatorAt i ⟨x.1, _⟩
    have h := map_smul
      (complexAnnihilationOperatorAt i).toFun r
      ⟨x.1, complexFinite_le_fieldDomainAt i x.2⟩
    simpa using h

/-- One-mode creation `aᵢ†` on the finite-support core. -/
noncomputable def coreCreation (i : ℕ) :
    ComplexCore →ₗ[ℂ] ComplexCore where
  toFun x := ⟨complexCreationOperatorAt i
      ⟨x.1, complexFinite_le_fieldDomainAt i x.2⟩,
    complexCreationOperatorAt_mem_finiteSupportDomain
      i x.2 (complexFinite_le_fieldDomainAt i x.2)⟩
  map_add' x y := by
    apply Subtype.ext
    show complexCreationOperatorAt i ⟨(x + y).1, _⟩
      = complexCreationOperatorAt i ⟨x.1, _⟩
        + complexCreationOperatorAt i ⟨y.1, _⟩
    have h := map_add
      (complexCreationOperatorAt i).toFun
      ⟨x.1, complexFinite_le_fieldDomainAt i x.2⟩
      ⟨y.1, complexFinite_le_fieldDomainAt i y.2⟩
    exact h
  map_smul' r x := by
    apply Subtype.ext
    show complexCreationOperatorAt i ⟨(r • x).1, _⟩
      = r • complexCreationOperatorAt i ⟨x.1, _⟩
    have h := map_smul
      (complexCreationOperatorAt i).toFun r
      ⟨x.1, complexFinite_le_fieldDomainAt i x.2⟩
    simpa using h

theorem coreAnnihilation_coe (i : ℕ) (x : ComplexCore) :
    ((coreAnnihilation i x : ComplexCore) :
        ComplexOccupationHilbert)
      = complexAnnihilationOperatorAt i
          ⟨x.1, complexFinite_le_fieldDomainAt i x.2⟩ :=
  rfl

theorem coreCreation_coe (i : ℕ) (x : ComplexCore) :
    ((coreCreation i x : ComplexCore) :
        ComplexOccupationHilbert)
      = complexCreationOperatorAt i
          ⟨x.1, complexFinite_le_fieldDomainAt i x.2⟩ :=
  rfl

theorem coreAnnihilation_apply_apply (i : ℕ)
    (x : ComplexCore) (c : ℕ →₀ ℕ) :
    (coreAnnihilation i x).1 c
      = complexAnnihilationFormulaAt i x.1 c :=
  rfl

theorem coreCreation_apply_apply (i : ℕ)
    (x : ComplexCore) (c : ℕ →₀ ℕ) :
    (coreCreation i x).1 c
      = complexCreationFormulaAt i x.1 c :=
  rfl

theorem coreCreation_annihilation_inner (i : ℕ)
    (x y : ComplexCore) :
    inner ℂ (coreCreation i x).1 y.1
      = inner ℂ x.1 (coreAnnihilation i y).1 :=
  complexCreationAt_annihilationAt_inner i
    ⟨x.1, complexFinite_le_fieldDomainAt i x.2⟩
    ⟨y.1, complexFinite_le_fieldDomainAt i y.2⟩

theorem coreAnnihilation_creation_inner (i : ℕ)
    (x y : ComplexCore) :
    inner ℂ (coreAnnihilation i x).1 y.1
      = inner ℂ x.1 (coreCreation i y).1 :=
  complexAnnihilationAt_creationAt_inner i
    ⟨x.1, complexFinite_le_fieldDomainAt i x.2⟩
    ⟨y.1, complexFinite_le_fieldDomainAt i y.2⟩

/-- One-mode CCR on the core: `[aᵢ, aⱼ†] = δᵢⱼ`. -/
theorem coreAnnihilation_coreCreation_sub (i j : ℕ)
    (x : ComplexCore) :
    coreAnnihilation i (coreCreation j x)
        - coreCreation j (coreAnnihilation i x)
      = if i = j then x else 0 := by
  apply Subtype.ext
  ext c
  have h1 : (coreAnnihilation i (coreCreation j x)).1 c
      = complexAnnCreationCoord i j x.1 c := rfl
  have h2 : (coreCreation j (coreAnnihilation i x)).1 c
      = complexCreationAnnCoord j i x.1 c := rfl
  simp only [Submodule.coe_sub, lp.coeFn_sub, Pi.sub_apply,
    h1, h2, complexAnnCreationCoord_sub_creationAnnCoord]
  by_cases hij : i = j <;> simp [hij]

theorem coreAnnihilation_comm (i j : ℕ) (x : ComplexCore) :
    coreAnnihilation i (coreAnnihilation j x)
      = coreAnnihilation j (coreAnnihilation i x) := by
  apply Subtype.ext
  ext c
  have h1 : (coreAnnihilation i (coreAnnihilation j x)).1 c
      = complexAnnAnnCoord i j x.1 c := rfl
  have h2 : (coreAnnihilation j (coreAnnihilation i x)).1 c
      = complexAnnAnnCoord j i x.1 c := rfl
  rw [h1, h2, complexAnnAnnCoord_comm]

theorem coreCreation_comm (i j : ℕ) (x : ComplexCore) :
    coreCreation i (coreCreation j x)
      = coreCreation j (coreCreation i x) := by
  apply Subtype.ext
  ext c
  have h1 : (coreCreation i (coreCreation j x)).1 c
      = complexCreationCreationCoord i j x.1 c := rfl
  have h2 : (coreCreation j (coreCreation i x)).1 c
      = complexCreationCreationCoord j i x.1 c := rfl
  rw [h1, h2, complexCreationCreationCoord_comm]

theorem coreCreation_coreAnnihilation_coord (i : ℕ)
    (x : ComplexCore) (c : ℕ →₀ ℕ) :
    (coreCreation i (coreAnnihilation i x)).1 c
      = (c i : ℂ) * x.1 c := by
  rw [coreCreation_apply_apply]
  unfold complexCreationFormulaAt
  by_cases hc : c i = 0
  · simp [hc]
  · simp only [hc, ↓reduceIte, coreAnnihilation_apply_apply,
      complexAnnihilationFormulaAt, raiseAt_lowerAt hc]
    have hcast : (((lowerAt i c) i : ℕ) : ℝ) + 1
        = (c i : ℝ) := by
      rw [lowerAt_apply_self,
        Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hc)]
      push_cast
      ring
    rw [hcast, ← mul_assoc, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast
    ring

theorem coreAnnihilation_coreCreation_coord (i : ℕ)
    (x : ComplexCore) (c : ℕ →₀ ℕ) :
    (coreAnnihilation i (coreCreation i x)).1 c
      = ((c i : ℂ) + 1) * x.1 c := by
  have h := coreAnnihilation_coreCreation_sub i i x
  have hcoord := congrArg (fun y : ComplexCore => y.1 c) h
  simp only [ite_true, Submodule.coe_sub, lp.coeFn_sub,
    Pi.sub_apply] at hcoord
  rw [coreCreation_coreAnnihilation_coord] at hcoord
  linear_combination hcoord

/-! ## Total occupation and support bounds -/

/-- Total occupation number of a configuration. -/
noncomputable def totalOcc (c : ℕ →₀ ℕ) : ℕ :=
  ∑ i ∈ c.support, c i

theorem totalOcc_eq_sum (c : ℕ →₀ ℕ) :
    totalOcc c = c.sum (fun _ n => n) :=
  rfl

theorem apply_le_totalOcc (c : ℕ →₀ ℕ) (i : ℕ) :
    c i ≤ totalOcc c := by
  by_cases hi : i ∈ c.support
  · exact Finset.single_le_sum
      (fun j _ => Nat.zero_le (c j)) hi
  · simp [Finsupp.notMem_support_iff.mp hi]

theorem totalOcc_raiseAt (i : ℕ) (c : ℕ →₀ ℕ) :
    totalOcc (raiseAt i c) = totalOcc c + 1 := by
  rw [totalOcc_eq_sum, totalOcc_eq_sum]
  unfold raiseAt
  rw [Finsupp.sum_add_index' (fun j => by simp)
    (fun j a b => by ring), Finsupp.sum_single_index (by simp)]

theorem totalOcc_lowerAt_add_le (i : ℕ) (c : ℕ →₀ ℕ) :
    totalOcc c ≤ totalOcc (lowerAt i c) + 1 := by
  by_cases hc : c i = 0
  · rw [lowerAt_eq_self_of_zero hc]
    omega
  · have h := totalOcc_raiseAt i (lowerAt i c)
    rw [raiseAt_lowerAt hc] at h
    omega

theorem totalOcc_zero : totalOcc (0 : ℕ →₀ ℕ) = 0 := by
  simp [totalOcc]

/-- A vector is supported on configurations of total
occupation at most `M`. -/
def SupportedLE (M : ℕ) (x : ComplexOccupationHilbert) :
    Prop :=
  ∀ c : ℕ →₀ ℕ, M < totalOcc c → x c = 0

theorem exists_supportedLE (x : ComplexCore) :
    ∃ M : ℕ, SupportedLE M x.1 := by
  refine ⟨∑ c ∈ x.2.toFinset, totalOcc c, fun c hc => ?_⟩
  by_contra hne
  have hmem : c ∈ x.2.toFinset := x.2.mem_toFinset.mpr hne
  have hle : totalOcc c
      ≤ ∑ d ∈ x.2.toFinset, totalOcc d :=
    Finset.single_le_sum (fun d _ => Nat.zero_le _) hmem
  omega

theorem supportedLE_coreAnnihilation {M : ℕ} {i : ℕ}
    {x : ComplexCore} (hx : SupportedLE M x.1) :
    SupportedLE M (coreAnnihilation i x).1 := by
  intro c hc
  rw [coreAnnihilation_apply_apply,
    complexAnnihilationFormulaAt,
    hx (raiseAt i c) (by rw [totalOcc_raiseAt]; omega),
    mul_zero]

theorem supportedLE_coreCreation {M : ℕ} {i : ℕ}
    {x : ComplexCore} (hx : SupportedLE M x.1) :
    SupportedLE (M + 1) (coreCreation i x).1 := by
  intro c hc
  rw [coreCreation_apply_apply, complexCreationFormulaAt]
  by_cases hci : c i = 0
  · simp [hci]
  · simp only [hci, ↓reduceIte]
    have hle : M < totalOcc (lowerAt i c) := by
      have h := totalOcc_lowerAt_add_le i c
      omega
    rw [hx (lowerAt i c) hle, mul_zero]

theorem supportedLE_mono {M N : ℕ} (h : M ≤ N)
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) : SupportedLE N x :=
  fun c hc => hx c (by omega)

/-! ## Norm bounds for one-mode operators on the core -/

theorem norm_sq_eq_tsum (y : ComplexOccupationHilbert) :
    ‖y‖ ^ 2 = ∑' c, ‖y c‖ ^ 2 := by
  have hsumm : Summable fun c => ‖y c‖ ^ 2 := by
    have h := (lp.memℓp y).summable (by simp)
    refine h.congr fun c => ?_
    simp
  have h := lp.norm_eq_tsum_rpow (p := (2 : ℝ≥0∞))
    (by norm_num) y
  simp only [ENNReal.toReal_ofNat] at h
  rw [h]
  have hnn : 0 ≤ ∑' c, ‖y c‖ ^ (2 : ℝ) :=
    tsum_nonneg fun c => by positivity
  have hsq : ((∑' c, ‖y c‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ 2
      = ∑' c, ‖y c‖ ^ (2 : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
    norm_num
  rw [hsq]
  apply tsum_congr
  intro c
  rw [Real.rpow_two]

theorem summable_norm_sq_apply
    (y : ComplexOccupationHilbert) :
    Summable fun c => ‖y c‖ ^ 2 := by
  have h := (lp.memℓp y).summable (by simp)
  refine h.congr fun c => ?_
  simp

theorem norm_coreAnnihilation_sq_le {M : ℕ} {i : ℕ}
    {x : ComplexCore} (hx : SupportedLE M x.1) :
    ‖(coreAnnihilation i x).1‖ ^ 2 ≤ M * ‖x.1‖ ^ 2 := by
  have hinner : inner ℂ (coreAnnihilation i x).1
      (coreAnnihilation i x).1
    = ((∑' c, (c i : ℝ) * ‖x.1 c‖ ^ 2 : ℝ) : ℂ) := by
    have hsumm : Summable fun c => (c i : ℝ) * ‖x.1 c‖ ^ 2 :=
    summable_of_ne_finset_zero (s := x.2.toFinset)
      (fun c hc => by
        have hxc : x.1 c = 0 := by
          by_contra hne
          exact hc (x.2.mem_toFinset.mpr hne)
        simp [hxc])
    rw [coreAnnihilation_creation_inner, lp.inner_eq_tsum]
    conv_rhs => rw [← Complex.ofRealCLM_apply,
    Complex.ofRealCLM.map_tsum hsumm]
    apply tsum_congr
    intro c
    rw [coreCreation_coreAnnihilation_coord]
    have hsmul : (c i : ℂ) * x.1 c = (c i : ℂ) • x.1 c := by
      rw [smul_eq_mul]
    rw [hsmul, inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    simp [Complex.ofRealCLM_apply]
  have hnorm : ‖(coreAnnihilation i x).1‖ ^ 2
      = ∑' c, (c i : ℝ) * ‖x.1 c‖ ^ 2 := by
    have h := inner_self_eq_norm_sq_to_K
      (𝕜 := ℂ) (coreAnnihilation i x).1
    rw [hinner] at h
    have hcast : ((‖(coreAnnihilation i x).1‖ ^ 2 : ℝ) : ℂ)
        = ((∑' c, (c i : ℝ) * ‖x.1 c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow]
      exact h.symm
    exact_mod_cast hcast
  rw [hnorm, norm_sq_eq_tsum, ← tsum_mul_left]
  exact Summable.tsum_le_tsum
      (fun c => by
        by_cases hxc : x.1 c = 0
        · simp [hxc]
        · have hci : (c i : ℝ) ≤ M := by
            have h1 : c i ≤ totalOcc c :=
              apply_le_totalOcc c i
            have h2 : totalOcc c ≤ M := by
              by_contra hcon
              exact hxc (hx c (by omega))
            exact_mod_cast h1.trans h2
          exact mul_le_mul_of_nonneg_right hci (by positivity))
      (summable_of_ne_finset_zero (s := x.2.toFinset)
        (fun c hc => by
          have hxc : x.1 c = 0 := by
            by_contra hne
            exact hc (x.2.mem_toFinset.mpr hne)
          simp [hxc]))
      ((summable_norm_sq_apply x.1).mul_left (M : ℝ))

theorem norm_coreCreation_sq_le {M : ℕ} {i : ℕ}
    {x : ComplexCore} (hx : SupportedLE M x.1) :
    ‖(coreCreation i x).1‖ ^ 2 ≤ (M + 1) * ‖x.1‖ ^ 2 := by
  have hinner : inner ℂ (coreCreation i x).1
        (coreCreation i x).1
      = ((∑' c, ((c i : ℝ) + 1) * ‖x.1 c‖ ^ 2 : ℝ) : ℂ) := by
    have hsumm : Summable
        fun c => ((c i : ℝ) + 1) * ‖x.1 c‖ ^ 2 :=
      summable_of_ne_finset_zero (s := x.2.toFinset)
        (fun c hc => by
          have hxc : x.1 c = 0 := by
            by_contra hne
            exact hc (x.2.mem_toFinset.mpr hne)
          simp [hxc])
    rw [coreCreation_annihilation_inner, lp.inner_eq_tsum]
    conv_rhs => rw [← Complex.ofRealCLM_apply,
      Complex.ofRealCLM.map_tsum hsumm]
    apply tsum_congr
    intro c
    rw [coreAnnihilation_coreCreation_coord]
    have hsmul : ((c i : ℂ) + 1) * x.1 c
        = ((c i : ℂ) + 1) • x.1 c := by
      rw [smul_eq_mul]
    rw [hsmul, inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    simp [Complex.ofRealCLM_apply]
  have hnorm : ‖(coreCreation i x).1‖ ^ 2
      = ∑' c, ((c i : ℝ) + 1) * ‖x.1 c‖ ^ 2 := by
    have h := inner_self_eq_norm_sq_to_K
      (𝕜 := ℂ) (coreCreation i x).1
    rw [hinner] at h
    have hcast : ((‖(coreCreation i x).1‖ ^ 2 : ℝ) : ℂ)
        = ((∑' c, ((c i : ℝ) + 1) * ‖x.1 c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow]
      exact h.symm
    exact_mod_cast hcast
  rw [hnorm, norm_sq_eq_tsum]
  have hmul : ((M : ℝ) + 1) * ∑' c, ‖x.1 c‖ ^ 2
      = ∑' c, ((M : ℝ) + 1) * ‖x.1 c‖ ^ 2 :=
    (tsum_mul_left).symm
  rw [hmul]
  exact Summable.tsum_le_tsum
    (fun c => by
      by_cases hxc : x.1 c = 0
      · simp [hxc]
      · have hci : (c i : ℝ) + 1 ≤ (M : ℝ) + 1 := by
          have h1 : c i ≤ totalOcc c :=
            apply_le_totalOcc c i
          have h2 : totalOcc c ≤ M := by
            by_contra hcon
            exact hxc (hx c (by omega))
          have h3 : (c i : ℝ) ≤ M := by
            exact_mod_cast h1.trans h2
          linarith
        exact mul_le_mul_of_nonneg_right hci (by positivity))
    (summable_of_ne_finset_zero (s := x.2.toFinset)
      (fun c hc => by
        have hxc : x.1 c = 0 := by
          by_contra hne
          exact hc (x.2.mem_toFinset.mpr hne)
        simp [hxc]))
    ((summable_norm_sq_apply x.1).mul_left _)

theorem norm_coreAnnihilation_le {M : ℕ} {i : ℕ}
    {x : ComplexCore} (hx : SupportedLE M x.1) :
    ‖(coreAnnihilation i x).1‖
      ≤ Real.sqrt (M + 1) * ‖x.1‖ := by
  have hsq := norm_coreAnnihilation_sq_le (i := i) hx
  have hle : ‖(coreAnnihilation i x).1‖ ^ 2
      ≤ (Real.sqrt (M + 1) * ‖x.1‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine hsq.trans ?_
    have hM : (M : ℝ) ≤ (M : ℝ) + 1 := by linarith
    exact mul_le_mul_of_nonneg_right hM (by positivity)
  have h := abs_le_of_sq_le_sq hle (by positivity)
  rwa [abs_of_nonneg (norm_nonneg _)] at h

theorem norm_coreCreation_le {M : ℕ} {i : ℕ}
    {x : ComplexCore} (hx : SupportedLE M x.1) :
    ‖(coreCreation i x).1‖
      ≤ Real.sqrt (M + 1) * ‖x.1‖ := by
  have hsq := norm_coreCreation_sq_le (i := i) hx
  have hle : ‖(coreCreation i x).1‖ ^ 2
      ≤ (Real.sqrt (M + 1) * ‖x.1‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hsq
  have h := abs_le_of_sq_le_sq hle (by positivity)
  rwa [abs_of_nonneg (norm_nonneg _)] at h

/-! ## Displacement generator for a finite-support complex
test sequence -/

/-- Pairing of finite-support complex test sequences,
`⟨α,β⟩ = ∑ᵢ conj(αᵢ) βᵢ`. -/
noncomputable def weylTestInner (α β : ℕ →₀ ℂ) : ℂ :=
  ∑ i ∈ α.support, (starRingEnd ℂ) (α i) * β i

theorem weylTestInner_eq_sum_of_subset {α β : ℕ →₀ ℂ}
    {s : Finset ℕ} (hα : α.support ⊆ s) :
    weylTestInner α β
      = ∑ i ∈ s, (starRingEnd ℂ) (α i) * β i := by
  unfold weylTestInner
  apply Finset.sum_subset hα
  intro i _ hi
  simp [Finsupp.notMem_support_iff.mp hi]

theorem weylTestInner_add_left (α β γ : ℕ →₀ ℂ) :
    weylTestInner (α + β) γ
      = weylTestInner α γ + weylTestInner β γ := by
  set s := (α + β).support ∪ α.support ∪ β.support with hs
  rw [weylTestInner_eq_sum_of_subset
      (Finset.Subset.trans Finset.subset_union_left
        Finset.subset_union_left),
    weylTestInner_eq_sum_of_subset
      (Finset.Subset.trans Finset.subset_union_right
        Finset.subset_union_left),
    weylTestInner_eq_sum_of_subset Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [map_add, add_mul]

theorem weylTestInner_add_right (α β γ : ℕ →₀ ℂ) :
    weylTestInner α (β + γ)
      = weylTestInner α β + weylTestInner α γ := by
  unfold weylTestInner
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_add]

theorem weylTestInner_zero_left (β : ℕ →₀ ℂ) :
    weylTestInner 0 β = 0 := by
  simp [weylTestInner]

theorem weylTestInner_zero_right (α : ℕ →₀ ℂ) :
    weylTestInner α 0 = 0 := by
  simp [weylTestInner]

theorem weylTestInner_neg_left (α β : ℕ →₀ ℂ) :
    weylTestInner (-α) β = -weylTestInner α β := by
  unfold weylTestInner
  rw [Finsupp.support_neg, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem weylTestInner_neg_right (α β : ℕ →₀ ℂ) :
    weylTestInner α (-β) = -weylTestInner α β := by
  unfold weylTestInner
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_neg]

/-- Squared norm of a finite-support complex test
sequence, `‖α‖² = ∑ᵢ ‖αᵢ‖²`. -/
noncomputable def weylNormSq (α : ℕ →₀ ℂ) : ℝ :=
  ∑ i ∈ α.support, ‖α i‖ ^ 2

theorem weylNormSq_nonneg (α : ℕ →₀ ℂ) :
    0 ≤ weylNormSq α :=
  Finset.sum_nonneg fun i _ => by positivity

theorem weylTestInner_self (α : ℕ →₀ ℂ) :
    weylTestInner α α = (weylNormSq α : ℂ) := by
  unfold weylTestInner weylNormSq
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.conj_mul']
  simp

theorem weylNormSq_eq_zero_iff {α : ℕ →₀ ℂ} :
    weylNormSq α = 0 ↔ α = 0 := by
  constructor
  · intro h
    ext i
    by_cases hi : i ∈ α.support
    · have hsum := (Finset.sum_eq_zero_iff_of_nonneg
        (s := α.support) (f := fun i => ‖α i‖ ^ 2)
        (fun j _ => by positivity)).mp h i hi
      simp only [pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0),
        norm_eq_zero] at hsum
      simp [hsum]
    · simp [Finsupp.notMem_support_iff.mp hi]
  · intro h
    simp [h, weylNormSq]

theorem weylNormSq_pos_of_ne_zero {α : ℕ →₀ ℂ}
    (hα : α ≠ 0) : 0 < weylNormSq α :=
  lt_of_le_of_ne (weylNormSq_nonneg α)
    (fun h => hα (weylNormSq_eq_zero_iff.mp h.symm))

/-- The displacement generator
`G(α) = ∑ᵢ αᵢ aᵢ† - conj(αᵢ) aᵢ` on the finite-support
core. -/
noncomputable def weylGenerator (α : ℕ →₀ ℂ) :
    ComplexCore →ₗ[ℂ] ComplexCore :=
  ∑ i ∈ α.support, (α i • coreCreation i
    - (starRingEnd ℂ) (α i) • coreAnnihilation i)

theorem weylGenerator_apply (α : ℕ →₀ ℂ)
    (x : ComplexCore) :
    weylGenerator α x
      = ∑ i ∈ α.support, (α i • coreCreation i x
          - (starRingEnd ℂ) (α i)
            • coreAnnihilation i x) := by
  unfold weylGenerator
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [LinearMap.sub_apply, LinearMap.smul_apply]

theorem weylGenerator_apply_eq_sum_of_subset
    {α : ℕ →₀ ℂ} {s : Finset ℕ} (hα : α.support ⊆ s)
    (x : ComplexCore) :
    weylGenerator α x
      = ∑ i ∈ s, (α i • coreCreation i x
          - (starRingEnd ℂ) (α i)
            • coreAnnihilation i x) := by
  rw [weylGenerator_apply]
  apply Finset.sum_subset hα
  intro i _ hi
  simp [Finsupp.notMem_support_iff.mp hi]

theorem weylGenerator_zero (x : ComplexCore) :
    weylGenerator 0 x = 0 := by
  simp [weylGenerator_apply]

theorem weylGenerator_add (α β : ℕ →₀ ℂ)
    (x : ComplexCore) :
    weylGenerator (α + β) x
      = weylGenerator α x + weylGenerator β x := by
  set s := (α + β).support ∪ α.support ∪ β.support with hs
  rw [weylGenerator_apply_eq_sum_of_subset
      (Finset.Subset.trans Finset.subset_union_left
        Finset.subset_union_left),
    weylGenerator_apply_eq_sum_of_subset
      (Finset.Subset.trans Finset.subset_union_right
        Finset.subset_union_left),
    weylGenerator_apply_eq_sum_of_subset
      Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finsupp.add_apply, map_add, add_smul]
  module

theorem weylGenerator_neg (α : ℕ →₀ ℂ)
    (x : ComplexCore) :
    weylGenerator (-α) x = -weylGenerator α x := by
  rw [weylGenerator_apply, weylGenerator_apply,
    Finsupp.support_neg, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finsupp.neg_apply, map_neg, neg_smul]
  module

theorem weylGenerator_real_smul (t : ℝ) (α : ℕ →₀ ℂ)
    (x : ComplexCore) :
    weylGenerator (t • α) x
      = (t : ℂ) • weylGenerator α x := by
  rw [weylGenerator_apply_eq_sum_of_subset
      (s := α.support) Finsupp.support_smul,
    weylGenerator_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h1 : (t • α) i = (t : ℂ) * α i := by
    simp [Finsupp.smul_apply, smul_eq_mul]
  have h2 : (starRingEnd ℂ) ((t : ℂ) * α i)
      = (t : ℂ) * (starRingEnd ℂ) (α i) := by
    simp [map_mul]
  rw [h1, h2, smul_sub, smul_smul, smul_smul]

theorem supportedLE_weylGenerator {M : ℕ}
    {α : ℕ →₀ ℂ} {x : ComplexCore}
    (hx : SupportedLE M x.1) :
    SupportedLE (M + 1) (weylGenerator α x).1 := by
  intro c hc
  rw [weylGenerator_apply]
  simp only [Submodule.coe_sum, lp.coeFn_sum,
    Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hcre : (coreCreation i x).1 c = 0 :=
    supportedLE_coreCreation hx c hc
  have hann : (coreAnnihilation i x).1 c = 0 :=
    supportedLE_coreAnnihilation hx c (by omega)
  simp only [Submodule.coe_sub, Submodule.coe_smul,
    lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, hcre, hann, mul_zero,
    sub_zero]

/-- Crude generator bound constant
`∑ᵢ 2‖αᵢ‖`. -/
noncomputable def weylGenBound (α : ℕ →₀ ℂ) : ℝ :=
  ∑ i ∈ α.support, 2 * ‖α i‖

theorem weylGenBound_nonneg (α : ℕ →₀ ℂ) :
    0 ≤ weylGenBound α :=
  Finset.sum_nonneg fun i _ => by positivity

theorem norm_weylGenerator_le {M : ℕ}
    {α : ℕ →₀ ℂ} {x : ComplexCore}
    (hx : SupportedLE M x.1) :
    ‖(weylGenerator α x).1‖
      ≤ weylGenBound α * Real.sqrt (M + 1) * ‖x.1‖ := by
  rw [weylGenerator_apply]
  have hcoe : ((∑ i ∈ α.support, (α i • coreCreation i x
        - (starRingEnd ℂ) (α i)
          • coreAnnihilation i x) : ComplexCore) :
        ComplexOccupationHilbert)
      = ∑ i ∈ α.support,
          ((α i • coreCreation i x
            - (starRingEnd ℂ) (α i)
              • coreAnnihilation i x : ComplexCore) :
            ComplexOccupationHilbert) := by
    simp
  rw [hcoe]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i ∈ α.support,
      ‖((α i • coreCreation i x
          - (starRingEnd ℂ) (α i)
            • coreAnnihilation i x : ComplexCore) :
          ComplexOccupationHilbert)‖
        ≤ (2 * ‖α i‖) * Real.sqrt (M + 1) * ‖x.1‖ := by
    intro i _
    have hsub : ((α i • coreCreation i x
          - (starRingEnd ℂ) (α i)
            • coreAnnihilation i x : ComplexCore) :
          ComplexOccupationHilbert)
        = α i • (coreCreation i x).1
          - (starRingEnd ℂ) (α i)
            • (coreAnnihilation i x).1 := by
      simp
    rw [hsub]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have hconj : ‖(starRingEnd ℂ) (α i)‖ = ‖α i‖ := by
      simp
    rw [hconj]
    have h1 := norm_coreCreation_le (i := i) hx
    have h2 := norm_coreAnnihilation_le (i := i) hx
    have hnn : 0 ≤ ‖α i‖ := norm_nonneg _
    calc ‖α i‖ * ‖(coreCreation i x).1‖
          + ‖α i‖ * ‖(coreAnnihilation i x).1‖
        ≤ ‖α i‖ * (Real.sqrt (M + 1) * ‖x.1‖)
          + ‖α i‖ * (Real.sqrt (M + 1) * ‖x.1‖) :=
          add_le_add
            (mul_le_mul_of_nonneg_left h1 hnn)
            (mul_le_mul_of_nonneg_left h2 hnn)
      _ = (2 * ‖α i‖) * Real.sqrt (M + 1) * ‖x.1‖ := by
          ring
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  unfold weylGenBound
  rw [Finset.sum_mul, Finset.sum_mul]

/-- `G(α)` is anti-symmetric on the core. -/
theorem weylGenerator_inner (α : ℕ →₀ ℂ)
    (x y : ComplexCore) :
    inner ℂ (weylGenerator α x).1 y.1
      = -inner ℂ x.1 (weylGenerator α y).1 := by
  rw [weylGenerator_apply, weylGenerator_apply]
  have hcoe : ∀ z : ComplexCore,
      ((∑ i ∈ α.support, (α i • coreCreation i z
          - (starRingEnd ℂ) (α i)
            • coreAnnihilation i z) : ComplexCore) :
          ComplexOccupationHilbert)
        = ∑ i ∈ α.support,
            (α i • (coreCreation i z).1
              - (starRingEnd ℂ) (α i)
                • (coreAnnihilation i z).1) := by
    intro z
    simp
  rw [hcoe x, hcoe y, sum_inner, inner_sum,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right,
    coreCreation_annihilation_inner,
    coreAnnihilation_creation_inner]
  simp only [map_mul, Complex.conj_conj]
  ring

/-- `[aᵢ, G(α)] = αᵢ` on the core. -/
theorem coreAnnihilation_weylGenerator (i : ℕ)
    (α : ℕ →₀ ℂ) (x : ComplexCore) :
    coreAnnihilation i (weylGenerator α x)
      = weylGenerator α (coreAnnihilation i x)
        + α i • x := by
  rw [weylGenerator_apply, weylGenerator_apply,
    map_sum]
  have hterm : ∀ j ∈ α.support,
      coreAnnihilation i
          (α j • coreCreation j x
            - (starRingEnd ℂ) (α j)
              • coreAnnihilation j x)
        - (α j • coreCreation j (coreAnnihilation i x)
            - (starRingEnd ℂ) (α j)
              • coreAnnihilation j (coreAnnihilation i x))
        = if i = j then α j • x else 0 := by
    intro j _
    rw [map_sub, map_smul, map_smul]
    have hcomm1 : coreAnnihilation i (coreCreation j x)
        = coreCreation j (coreAnnihilation i x)
          + (if i = j then x else 0) := by
      have h := coreAnnihilation_coreCreation_sub i j x
      rw [sub_eq_iff_eq_add] at h
      rw [h]
      module
    have hcomm2 : coreAnnihilation i (coreAnnihilation j x)
        = coreAnnihilation j (coreAnnihilation i x) :=
      coreAnnihilation_comm i j x
    rw [hcomm1, hcomm2]
    by_cases hij : i = j <;> simp [hij] <;> module
  have hdiff :
      (∑ j ∈ α.support, coreAnnihilation i
          (α j • coreCreation j x
            - (starRingEnd ℂ) (α j)
              • coreAnnihilation j x))
        - (∑ j ∈ α.support,
            (α j • coreCreation j (coreAnnihilation i x)
              - (starRingEnd ℂ) (α j)
                • coreAnnihilation j
                    (coreAnnihilation i x)))
        = α i • x := by
    rw [← Finset.sum_sub_distrib,
      Finset.sum_congr rfl hterm]
    by_cases hi : i ∈ α.support
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Ne.symm hji]
      · intro hcon
        exact absurd hi hcon
    · have hαi : α i = 0 :=
        Finsupp.notMem_support_iff.mp hi
      rw [hαi, zero_smul]
      apply Finset.sum_eq_zero
      intro j hj
      have hji : i ≠ j := fun h => hi (h ▸ hj)
      simp [hji]
  rw [← hdiff]
  module

/-- `[aᵢ†, G(α)] = conj(αᵢ)` on the core. -/
theorem coreCreation_weylGenerator (i : ℕ)
    (α : ℕ →₀ ℂ) (x : ComplexCore) :
    coreCreation i (weylGenerator α x)
      = weylGenerator α (coreCreation i x)
        + (starRingEnd ℂ) (α i) • x := by
  rw [weylGenerator_apply, weylGenerator_apply,
    map_sum]
  have hterm : ∀ j ∈ α.support,
      coreCreation i
          (α j • coreCreation j x
            - (starRingEnd ℂ) (α j)
              • coreAnnihilation j x)
        - (α j • coreCreation j (coreCreation i x)
            - (starRingEnd ℂ) (α j)
              • coreAnnihilation j (coreCreation i x))
        = if i = j
            then (starRingEnd ℂ) (α j) • x else 0 := by
    intro j _
    rw [map_sub, map_smul, map_smul]
    have hcomm1 : coreCreation i (coreCreation j x)
        = coreCreation j (coreCreation i x) :=
      coreCreation_comm i j x
    have hcomm2 : coreCreation i (coreAnnihilation j x)
        = coreAnnihilation j (coreCreation i x)
          - (if j = i then x else 0) := by
      have h := coreAnnihilation_coreCreation_sub j i x
      rw [sub_eq_iff_eq_add] at h
      have h' : coreAnnihilation j (coreCreation i x)
          = coreCreation i (coreAnnihilation j x)
            + (if j = i then x else 0) := by
        rw [h]
        module
      rw [eq_sub_iff_add_eq]
      rw [h']
    rw [hcomm1, hcomm2]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      module
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  have hdiff :
      (∑ j ∈ α.support, coreCreation i
          (α j • coreCreation j x
            - (starRingEnd ℂ) (α j)
              • coreAnnihilation j x))
        - (∑ j ∈ α.support,
            (α j • coreCreation j (coreCreation i x)
              - (starRingEnd ℂ) (α j)
                • coreAnnihilation j (coreCreation i x)))
        = (starRingEnd ℂ) (α i) • x := by
    rw [← Finset.sum_sub_distrib,
      Finset.sum_congr rfl hterm]
    by_cases hi : i ∈ α.support
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Ne.symm hji]
      · intro hcon
        exact absurd hi hcon
    · have hαi : α i = 0 :=
        Finsupp.notMem_support_iff.mp hi
      rw [hαi]
      simp only [map_zero, zero_smul]
      apply Finset.sum_eq_zero
      intro j hj
      have hji : i ≠ j := fun h => hi (h ▸ hj)
      simp [hji]
  rw [← hdiff]
  module

/-- Generator commutator scalar
`conj(⟨α,β⟩) - ⟨α,β⟩ = -2i Im⟨α,β⟩`. -/
noncomputable def weylCommutatorScalar
    (α β : ℕ →₀ ℂ) : ℂ :=
  (starRingEnd ℂ) (weylTestInner α β) - weylTestInner α β

theorem weylCommutatorScalar_eq (α β : ℕ →₀ ℂ) :
    weylCommutatorScalar α β
      = -2 * Complex.I * (weylTestInner α β).im := by
  unfold weylCommutatorScalar
  apply Complex.ext <;> simp <;> ring

/-- `[G(α), G(β)]` is the scalar
`conj(⟨α,β⟩) - ⟨α,β⟩` on the core. -/
theorem weylGenerator_commutator (α β : ℕ →₀ ℂ)
    (x : ComplexCore) :
    weylGenerator α (weylGenerator β x)
      = weylGenerator β (weylGenerator α x)
        + weylCommutatorScalar α β • x := by
  have hexpand : weylGenerator α (weylGenerator β x)
      = weylGenerator β (weylGenerator α x)
        + (∑ i ∈ α.support,
            (α i * (starRingEnd ℂ) (β i)
              - (starRingEnd ℂ) (α i) * β i)) • x := by
    rw [weylGenerator_apply α (weylGenerator β x)]
    have hterm : ∀ i ∈ α.support,
        α i • coreCreation i (weylGenerator β x)
          - (starRingEnd ℂ) (α i)
            • coreAnnihilation i (weylGenerator β x)
        = (α i • weylGenerator β (coreCreation i x)
            - (starRingEnd ℂ) (α i)
              • weylGenerator β (coreAnnihilation i x))
          + (α i * (starRingEnd ℂ) (β i)
              - (starRingEnd ℂ) (α i) * β i) • x := by
      intro i _
      rw [coreCreation_weylGenerator,
        coreAnnihilation_weylGenerator, smul_add, smul_add,
        smul_smul, smul_smul]
      module
    rw [Finset.sum_congr rfl hterm,
      Finset.sum_add_distrib, ← Finset.sum_smul]
    congr 1
    rw [weylGenerator_apply α x, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sub, map_smul, map_smul]
  rw [hexpand]
  congr 1
  congr 1
  unfold weylCommutatorScalar weylTestInner
  rw [map_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [map_mul, mul_comm]

/-! ## Leibniz rules for powers of the generator -/

theorem weylGenerator_pow_succ_apply (α : ℕ →₀ ℂ)
    (n : ℕ) (x : ComplexCore) :
    ((weylGenerator α) ^ (n + 1)) x
      = weylGenerator α (((weylGenerator α) ^ n) x) := by
  rw [pow_succ']
  rfl

theorem coreAnnihilation_weylGenerator_pow (i : ℕ)
    (α : ℕ →₀ ℂ) (n : ℕ) (x : ComplexCore) :
    coreAnnihilation i (((weylGenerator α) ^ n) x)
      = ((weylGenerator α) ^ n) (coreAnnihilation i x)
        + (n : ℂ) • (α i
            • ((weylGenerator α) ^ (n - 1)) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [weylGenerator_pow_succ_apply,
      coreAnnihilation_weylGenerator, ih, map_add,
      map_smul, map_smul,
      ← weylGenerator_pow_succ_apply α n
        (coreAnnihilation i x)]
    have hpow : weylGenerator α
          (((weylGenerator α) ^ (n - 1)) x)
        = if n = 0 then weylGenerator α x
          else ((weylGenerator α) ^ n) x := by
      by_cases hn : n = 0
      · simp [hn]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        simp [weylGenerator_pow_succ_apply]
    by_cases hn : n = 0
    · subst hn
      simp
    · rw [hpow, if_neg hn]
      have hcast : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by
        push_cast
        ring
      rw [hcast, Nat.add_sub_cancel]
      module

theorem coreCreation_weylGenerator_pow (i : ℕ)
    (α : ℕ →₀ ℂ) (n : ℕ) (x : ComplexCore) :
    coreCreation i (((weylGenerator α) ^ n) x)
      = ((weylGenerator α) ^ n) (coreCreation i x)
        + (n : ℂ) • ((starRingEnd ℂ) (α i)
            • ((weylGenerator α) ^ (n - 1)) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [weylGenerator_pow_succ_apply,
      coreCreation_weylGenerator, ih, map_add,
      map_smul, map_smul,
      ← weylGenerator_pow_succ_apply α n
        (coreCreation i x)]
    have hpow : weylGenerator α
          (((weylGenerator α) ^ (n - 1)) x)
        = if n = 0 then weylGenerator α x
          else ((weylGenerator α) ^ n) x := by
      by_cases hn : n = 0
      · simp [hn]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        simp [weylGenerator_pow_succ_apply]
    by_cases hn : n = 0
    · subst hn
      simp
    · rw [hpow, if_neg hn]
      have hcast : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by
        push_cast
        ring
      rw [hcast, Nat.add_sub_cancel]
      module

theorem supportedLE_weylGenerator_pow {M : ℕ}
    {α : ℕ →₀ ℂ} {x : ComplexCore}
    (hx : SupportedLE M x.1) (n : ℕ) :
    SupportedLE (M + n)
      (((weylGenerator α) ^ n) x).1 := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [weylGenerator_pow_succ_apply]
    have h := supportedLE_weylGenerator (α := α) ih
    have heq : M + n + 1 = M + (n + 1) := by ring
    rwa [heq] at h

theorem norm_weylGenerator_pow_succ_le {M : ℕ}
    {α : ℕ →₀ ℂ} {x : ComplexCore}
    (hx : SupportedLE M x.1) (n : ℕ) :
    ‖(((weylGenerator α) ^ (n + 1)) x).1‖
      ≤ weylGenBound α * Real.sqrt (M + n + 1)
          * ‖(((weylGenerator α) ^ n) x).1‖ := by
  rw [weylGenerator_pow_succ_apply]
  have h := norm_weylGenerator_le (α := α)
    (supportedLE_weylGenerator_pow (α := α) hx n)
  have heq : ((M + n : ℕ) : ℝ) + 1 = (M : ℝ) + n + 1 := by
    push_cast
    ring
  rwa [heq] at h

/-! ## The displacement series on the core -/

theorem eventually_genBound_sqrt_le (K : ℝ) (hK : 0 ≤ K)
    (M : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      K * Real.sqrt (M + n + 1) ≤ (n + 1) / 2 := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (8 * K ^ 2)
  filter_upwards [eventually_ge_atTop (M + N₀ + 1)]
    with n hn
  have hn1 : (8 : ℝ) * K ^ 2 ≤ n + 1 := by
    have h1 : (N₀ : ℝ) ≤ n := by
      have : N₀ ≤ n := by omega
      exact_mod_cast this
    have h2 : (8 : ℝ) * K ^ 2 < N₀ := hN₀
    push_cast
    linarith
  have hMn : (M : ℝ) + n + 1 ≤ 2 * (n + 1) := by
    have hM : (M : ℝ) ≤ n := by
      have : M ≤ n := by omega
      exact_mod_cast this
    push_cast
    linarith
  have hsq : (K * Real.sqrt (M + n + 1)) ^ 2
      ≤ ((n + 1 : ℝ) / 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hn1' : (0 : ℝ) ≤ n + 1 := by positivity
    have hK2 : 0 ≤ K ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hMn hK2,
      mul_le_mul_of_nonneg_right hn1 hn1']
  have h := abs_le_of_sq_le_sq hsq (by positivity)
  rwa [abs_of_nonneg (by positivity)] at h

/-- The `n`-th term of the displacement series. -/
noncomputable def weylTerm (α : ℕ →₀ ℂ) (x : ComplexCore)
    (n : ℕ) : ComplexOccupationHilbert :=
  (((Nat.factorial n : ℕ) : ℂ)⁻¹)
    • (((weylGenerator α) ^ n) x).1

theorem norm_weylTerm (α : ℕ →₀ ℂ) (x : ComplexCore)
    (n : ℕ) :
    ‖weylTerm α x n‖
      = ‖(((weylGenerator α) ^ n) x).1‖
          / (Nat.factorial n : ℝ) := by
  unfold weylTerm
  rw [norm_smul, norm_inv]
  simp [div_eq_mul_inv, mul_comm]

theorem summable_norm_weylTerm (α : ℕ →₀ ℂ)
    (x : ComplexCore) :
    Summable fun n => ‖weylTerm α x n‖ := by
  obtain ⟨M, hM⟩ := exists_supportedLE x
  apply summable_of_ratio_norm_eventually_le
    (r := 1 / 2) (by norm_num)
  have hev := eventually_genBound_sqrt_le
    (weylGenBound α) (weylGenBound_nonneg α) M
  filter_upwards [hev] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (norm_nonneg _),
    norm_weylTerm, norm_weylTerm]
  have hstep := norm_weylGenerator_pow_succ_le
    (α := α) hM n
  have hfact : ((Nat.factorial (n + 1) : ℕ) : ℝ)
      = (n + 1) * (Nat.factorial n : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hfact]
  have hpos : (0 : ℝ)
      < (n + 1) * (Nat.factorial n : ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  calc ‖(((weylGenerator α) ^ (n + 1)) x).1‖
      ≤ weylGenBound α * Real.sqrt (M + n + 1)
          * ‖(((weylGenerator α) ^ n) x).1‖ := hstep
    _ ≤ ((n + 1) / 2)
          * ‖(((weylGenerator α) ^ n) x).1‖ :=
        mul_le_mul_of_nonneg_right hn (norm_nonneg _)
    _ = 1 / 2 * (‖(((weylGenerator α) ^ n) x).1‖
            / (Nat.factorial n : ℝ))
          * ((n + 1) * (Nat.factorial n : ℝ)) := by
        field_simp

theorem summable_weylTerm (α : ℕ →₀ ℂ) (x : ComplexCore) :
    Summable (weylTerm α x) :=
  Summable.of_norm (summable_norm_weylTerm α x)

/-- Displacement on the finite-support core,
`W(α)x = ∑ₙ G(α)ⁿx / n!`, as a linear map into the
completed space. -/
noncomputable def weylDisplacementCore (α : ℕ →₀ ℂ) :
    ComplexCore →ₗ[ℂ] ComplexOccupationHilbert where
  toFun x := ∑' n, weylTerm α x n
  map_add' x y := by
    rw [← Summable.tsum_add (summable_weylTerm α x)
      (summable_weylTerm α y)]
    apply tsum_congr
    intro n
    unfold weylTerm
    rw [map_add]
    simp [smul_add]
  map_smul' r x := by
    simp only [RingHom.id_apply]
    rw [← (summable_weylTerm α x).tsum_const_smul r]
    apply tsum_congr
    intro n
    unfold weylTerm
    rw [map_smul]
    simp [smul_smul, mul_comm]

theorem weylDisplacementCore_apply (α : ℕ →₀ ℂ)
    (x : ComplexCore) :
    weylDisplacementCore α x = ∑' n, weylTerm α x n :=
  rfl

theorem inner_tsum_right {v : ComplexOccupationHilbert}
    {f : ℕ → ComplexOccupationHilbert}
    (hf : Summable f) :
    inner ℂ v (∑' n, f n)
      = ∑' n, inner ℂ v (f n) := by
  have h := (innerSL ℂ v).map_tsum hf
  simpa [innerSL_apply_apply] using h

theorem inner_tsum_left {v : ComplexOccupationHilbert}
    {f : ℕ → ComplexOccupationHilbert}
    (hf : Summable f) :
    inner ℂ (∑' n, f n) v
      = ∑' n, inner ℂ (f n) v := by
  have h1 : inner ℂ (∑' n, f n) v
      = (starRingEnd ℂ) (inner ℂ v (∑' n, f n)) := by
    rw [← inner_conj_symm]
  rw [h1, inner_tsum_right hf, Complex.conj_tsum]
  apply tsum_congr
  intro n
  rw [← inner_conj_symm]
  simp

theorem inner_weylGenerator_pow (α : ℕ →₀ ℂ)
    (m n : ℕ) (x y : ComplexCore) :
    inner ℂ (((weylGenerator α) ^ m) x).1
        (((weylGenerator α) ^ n) y).1
      = (-1 : ℂ) ^ m
          * inner ℂ x.1
              (((weylGenerator α) ^ (m + n)) y).1 := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    have hpow : weylGenerator α
          (((weylGenerator α) ^ n) y)
        = ((weylGenerator α) ^ (n + 1)) y :=
      (weylGenerator_pow_succ_apply α n y).symm
    rw [weylGenerator_pow_succ_apply,
      weylGenerator_inner, hpow, ih (n + 1)]
    have hexp : m + (n + 1) = m + 1 + n := by ring
    rw [hexp, pow_succ]
    ring

theorem antidiagonal_weyl_coeff (k : ℕ) :
    ∑ p ∈ Finset.antidiagonal k,
        (-1 : ℂ) ^ p.1
          / ((Nat.factorial p.1 : ℂ)
            * (Nat.factorial p.2 : ℂ))
      = if k = 0 then 1 else 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun m n => (-1 : ℂ) ^ m
      / ((Nat.factorial m : ℂ)
        * (Nat.factorial n : ℂ)))]
  have hterm : ∀ m ∈ Finset.range (k + 1),
      (-1 : ℂ) ^ m
          / ((Nat.factorial m : ℂ)
            * (Nat.factorial (k - m) : ℂ))
        = ((Nat.factorial k : ℂ))⁻¹
            * ((k.choose m : ℂ) * (-1) ^ m) := by
    intro m hm
    have hmk : m ≤ k := Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hm)
    have hfact : (k.choose m : ℂ)
          * (Nat.factorial m : ℂ)
          * (Nat.factorial (k - m) : ℂ)
        = (Nat.factorial k : ℂ) := by
      exact_mod_cast
        Nat.choose_mul_factorial_mul_factorial hmk
    have hne : ((Nat.factorial m : ℂ)
        * (Nat.factorial (k - m) : ℂ)) ≠ 0 :=
      mul_ne_zero
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
        (Nat.cast_ne_zero.mpr
          (Nat.factorial_ne_zero (k - m)))
    rw [div_eq_iff hne]
    have hgoal : (-1 : ℂ) ^ m
        = ((Nat.factorial k : ℂ))⁻¹
            * ((k.choose m : ℂ) * (-1) ^ m)
            * ((Nat.factorial m : ℂ)
              * (Nat.factorial (k - m) : ℂ)) := by
      rw [← hfact]
      have hcne : (k.choose m : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hmk).ne'
      field_simp [hcne,
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
        Nat.cast_ne_zero.mpr
          (Nat.factorial_ne_zero (k - m))]
    exact hgoal
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum : ∑ m ∈ Finset.range (k + 1),
        (k.choose m : ℂ) * (-1) ^ m
      = if k = 0 then 1 else 0 := by
    have h := add_pow (-1 : ℂ) 1 k
    rw [show (-1 : ℂ) + 1 = 0 by norm_num] at h
    by_cases hk : k = 0
    · subst hk
      simp
    · rw [zero_pow hk] at h
      rw [if_neg hk]
      calc ∑ m ∈ Finset.range (k + 1),
              (k.choose m : ℂ) * (-1) ^ m
          = ∑ m ∈ Finset.range (k + 1),
              (-1) ^ m * 1 ^ (k - m)
                * (k.choose m : ℂ) := by
            apply Finset.sum_congr rfl
            intro m _
            ring
        _ = 0 := h.symm
  rw [hsum]
  by_cases hk : k = 0
  · subst hk
    simp
  · simp [hk]

/-- The displacement series preserves inner products on
the core: `⟨W(α)x, W(α)y⟩ = ⟨x, y⟩`. -/
theorem weylDisplacementCore_inner (α : ℕ →₀ ℂ)
    (x y : ComplexCore) :
    inner ℂ (weylDisplacementCore α x)
        (weylDisplacementCore α y)
      = inner ℂ x.1 y.1 := by
  set F : ℕ × ℕ → ℂ := fun p =>
    inner ℂ (weylTerm α x p.1) (weylTerm α y p.2) with hF
  have hsummF : Summable F := by
    apply Summable.of_norm_bounded
      (g := fun p : ℕ × ℕ =>
        ‖weylTerm α x p.1‖ * ‖weylTerm α y p.2‖)
    · exact Summable.mul_of_nonneg
        (summable_norm_weylTerm α x)
        (summable_norm_weylTerm α y)
        (fun n => norm_nonneg _) (fun n => norm_nonneg _)
    · intro p
      exact norm_inner_le_norm _ _
  have hexpand : inner ℂ (weylDisplacementCore α x)
        (weylDisplacementCore α y)
      = ∑' p : ℕ × ℕ, F p := by
    rw [weylDisplacementCore_apply,
      weylDisplacementCore_apply,
      inner_tsum_left (summable_weylTerm α x)]
    have hcong : (∑' m, inner ℂ (weylTerm α x m)
          (∑' n, weylTerm α y n))
        = ∑' m, ∑' n, F (m, n) := by
      apply tsum_congr
      intro m
      rw [inner_tsum_right (summable_weylTerm α y)]
    rw [hcong, ← hsummF.tsum_prod'
      (fun m => by
        apply Summable.of_norm_bounded
          (g := fun n =>
            ‖weylTerm α x m‖ * ‖weylTerm α y n‖)
        · exact (summable_norm_weylTerm α y).mul_left _
        · intro n
          exact norm_inner_le_norm _ _)]
  rw [hexpand,
    ← Equiv.tsum_eq
        Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd F]
  have hsigma := Summable.tsum_sigma'
    (fun k => Summable.of_finite)
    (hsummF.comp_injective
      (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd).injective)
  rw [show (∑' c : (n : ℕ) × ↥(Finset.antidiagonal n),
        F (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd c))
      = ∑' k, ∑' q : ↥(Finset.antidiagonal k),
          F (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd ⟨k, q⟩)
      from hsigma]
  have hgroup : ∀ k : ℕ,
      ∑' q : ↥(Finset.antidiagonal k),
          F (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd ⟨k, q⟩)
        = (if k = 0 then inner ℂ x.1 y.1 else 0) := by
    intro k
    rw [tsum_fintype]
    have hattach : (∑ b : ↥(Finset.antidiagonal k),
          F (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
            ⟨k, b⟩))
        = ∑ p ∈ Finset.antidiagonal k, F p :=
      Finset.sum_attach _ _
    rw [hattach]
    have hterm : ∀ p ∈ Finset.antidiagonal k,
        F p = ((-1 : ℂ) ^ p.1 / ((Nat.factorial p.1 : ℂ) * (Nat.factorial p.2 : ℂ)))
            * inner ℂ x.1
                (((weylGenerator α) ^ k) y).1 := by
      intro p hp
      have hpk : p.1 + p.2 = k :=
        Finset.mem_antidiagonal.mp hp
      unfold F weylTerm
      rw [inner_smul_left, inner_smul_right,
        inner_weylGenerator_pow, ← hpk]
      simp only [map_inv₀, Complex.conj_natCast]
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
      antidiagonal_weyl_coeff]
    by_cases hk : k = 0
    · subst hk
      simp
    · simp [hk]
  rw [tsum_congr hgroup, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [hk]

theorem norm_weylDisplacementCore (α : ℕ →₀ ℂ)
    (x : ComplexCore) :
    ‖weylDisplacementCore α x‖ = ‖x.1‖ := by
  have h := weylDisplacementCore_inner α x x
  have h1 : ((‖weylDisplacementCore α x‖ ^ 2 : ℝ) : ℂ)
      = ((‖x.1‖ ^ 2 : ℝ) : ℂ) := by
    have e1 := inner_self_eq_norm_sq_to_K
      (𝕜 := ℂ) (weylDisplacementCore α x)
    have e2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x.1
    rw [h] at e1
    have hcast : ((‖weylDisplacementCore α x‖ ^ 2 : ℝ) : ℂ)
        = (‖weylDisplacementCore α x‖ : ℂ) ^ 2 := by
      rw [Complex.ofReal_pow]
    have hcast2 : ((‖x.1‖ ^ 2 : ℝ) : ℂ)
        = (‖x.1‖ : ℂ) ^ 2 := by
      rw [Complex.ofReal_pow]
    rw [hcast, hcast2]
    exact e1.symm.trans e2
  have hsq : ‖weylDisplacementCore α x‖ ^ 2
      = ‖x.1‖ ^ 2 := by
    exact_mod_cast h1
  have hcases := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  rcases hcases with h | h
  · exact h
  · have hnn1 := norm_nonneg (weylDisplacementCore α x)
    have hnn2 := norm_nonneg x.1
    linarith

/-! ## Extension to the whole space and adjoint relation -/

/-- The displacement operator `W(α)` on the whole complex
occupation space: the core series extended by density as a
linear isometry. -/
noncomputable def weylDisplacement (α : ℕ →₀ ℂ) :
    ComplexOccupationHilbert →ₗᵢ[ℂ]
      ComplexOccupationHilbert :=
  (weylDisplacementCore α).extendOfIsometry
    (e := complexFiniteSupportDomain.subtype)
    (by
      rw [DenseRange, Submodule.coe_subtype,
        Subtype.range_coe_subtype]
      exact complexFiniteSupportDomain_dense)
    (fun x => norm_weylDisplacementCore α x)

theorem weylDisplacement_apply_core (α : ℕ →₀ ℂ)
    (x : ComplexCore) :
    weylDisplacement α x.1 = weylDisplacementCore α x :=
  LinearMap.extendOfIsometry_eq _ _ _ x

theorem norm_weylDisplacement (α : ℕ →₀ ℂ)
    (u : ComplexOccupationHilbert) :
    ‖weylDisplacement α u‖ = ‖u‖ :=
  LinearIsometry.norm_map _ u

theorem weylDisplacement_inner (α : ℕ →₀ ℂ)
    (u v : ComplexOccupationHilbert) :
    inner ℂ (weylDisplacement α u)
        (weylDisplacement α v)
      = inner ℂ u v :=
  LinearIsometry.inner_map_map _ u v

theorem weylGenerator_neg_map (α : ℕ →₀ ℂ) :
    weylGenerator (-α) = -weylGenerator α :=
  LinearMap.ext fun x => weylGenerator_neg α x

theorem weylDisplacementCore_adjoint_inner (α : ℕ →₀ ℂ)
    (x y : ComplexCore) :
    inner ℂ (weylDisplacementCore α x) y.1
      = inner ℂ x.1 (weylDisplacementCore (-α) y) := by
  rw [weylDisplacementCore_apply,
    weylDisplacementCore_apply,
    inner_tsum_left (summable_weylTerm α x),
    inner_tsum_right (summable_weylTerm (-α) y)]
  apply tsum_congr
  intro n
  have hpow : ((weylGenerator (-α)) ^ n) y
      = (-1 : ℂ) ^ n • ((weylGenerator α) ^ n) y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul,
        weylGenerator_neg,
        pow_succ' (weylGenerator α) n,
        Module.End.mul_apply, smul_neg, ← neg_smul, pow_succ]
      congr 1
      ring
  have hinner : inner ℂ (((weylGenerator α) ^ n) x).1 y.1
      = (-1 : ℂ) ^ n
          * inner ℂ x.1 (((weylGenerator α) ^ n) y).1 := by
    have h := inner_weylGenerator_pow α n 0 x y
    simpa using h
  unfold weylTerm
  rw [inner_smul_left, inner_smul_right, hpow]
  simp only [Submodule.coe_smul, map_inv₀,
    Complex.conj_natCast]
  rw [inner_smul_right, hinner]

theorem weylDisplacement_adjoint_inner (α : ℕ →₀ ℂ)
    (u v : ComplexOccupationHilbert) :
    inner ℂ (weylDisplacement α u) v
      = inner ℂ u (weylDisplacement (-α) v) := by
  have hdense : DenseRange
      (complexFiniteSupportDomain.subtype :
        ComplexCore → ComplexOccupationHilbert) := by
    rw [DenseRange, Submodule.coe_subtype,
      Subtype.range_coe_subtype]
    exact complexFiniteSupportDomain_dense
  have step1 : ∀ v : ComplexCore,
      ∀ u : ComplexOccupationHilbert,
      inner ℂ (weylDisplacement α u) v.1
        = inner ℂ u (weylDisplacement (-α) v.1) := by
    intro v
    have heq := hdense.equalizer
      (g := fun u =>
        inner ℂ (weylDisplacement α u) v.1)
      (h := fun u =>
        inner ℂ u (weylDisplacement (-α) v.1))
      (by fun_prop)
      (by fun_prop)
      (by
        funext x
        simp only [Function.comp_apply,
          Submodule.coe_subtype]
        rw [weylDisplacement_apply_core,
          weylDisplacement_apply_core]
        exact weylDisplacementCore_adjoint_inner α x v)
    intro u
    exact congrFun heq u
  have heq := hdense.equalizer
    (g := fun v => inner ℂ (weylDisplacement α u) v)
    (h := fun v =>
      inner ℂ u (weylDisplacement (-α) v))
    (by fun_prop)
    (by fun_prop)
    (by
      funext y
      simp only [Function.comp_apply,
        Submodule.coe_subtype]
      exact step1 y u)
  exact congrFun heq v

/-! ## Conjugation on the core -/

theorem weylDisplacementCore_apply_apply (α : ℕ →₀ ℂ)
    (x : ComplexCore) (c : ℕ →₀ ℕ) :
    weylDisplacementCore α x c
      = ∑' n, ((Nat.factorial n : ℂ))⁻¹
          * (((weylGenerator α) ^ n) x).1 c := by
  rw [weylDisplacementCore_apply]
  have h := ContinuousLinearMap.map_tsum
    (lp.evalCLM ℂ (fun _ : ℕ →₀ ℕ => ℂ) 2 c)
    (summable_weylTerm α x)
  have hcoord : (∑' n, weylTerm α x n) c
      = (lp.evalCLM ℂ (fun _ : ℕ →₀ ℕ => ℂ) 2 c)
          (∑' n, weylTerm α x n) := rfl
  rw [hcoord, h]
  apply tsum_congr
  intro n
  unfold weylTerm
  rw [map_smul, smul_eq_mul]
  rfl

theorem summable_weylTerm_apply (α : ℕ →₀ ℂ)
    (x : ComplexCore) (c : ℕ →₀ ℕ) :
    Summable fun n => ((Nat.factorial n : ℂ))⁻¹
      * (((weylGenerator α) ^ n) x).1 c := by
  apply Summable.of_norm_bounded
    (g := fun n => ‖weylTerm α x n‖)
  · exact summable_norm_weylTerm α x
  · intro n
    have hcoord : ‖(((weylGenerator α) ^ n) x).1 c‖
        ≤ ‖(((weylGenerator α) ^ n) x).1‖ :=
      lp.norm_apply_le_norm (by simp) _ c
    unfold weylTerm
    rw [norm_mul, norm_inv]
    simp only [Complex.norm_natCast]
    rw [norm_smul, norm_inv]
    simp only [Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hcoord (by positivity)

/-- Scalar series conjugation: if `T` satisfies the
Leibniz rule against `G(α)` with eigenvalue `γ`, then
`∑ (T G(α)ⁿx)c / n! = ∑ (G(α)ⁿ(Tx + γx))c / n!`. -/
theorem weylTerm_conj_tsum (α : ℕ →₀ ℂ)
    (T : ComplexCore →ₗ[ℂ] ComplexCore) (γ : ℂ)
    (x : ComplexCore) (c : ℕ →₀ ℕ)
    (hLeib : ∀ n : ℕ, T (((weylGenerator α) ^ n) x)
      = ((weylGenerator α) ^ n) (T x)
        + (n : ℂ) • (γ
            • ((weylGenerator α) ^ (n - 1)) x))
    (hSumm : Summable fun n => ((Nat.factorial n : ℂ))⁻¹
      * (T (((weylGenerator α) ^ n) x)).1 c) :
    (∑' n, ((Nat.factorial n : ℂ))⁻¹
        * (T (((weylGenerator α) ^ n) x)).1 c)
      = ∑' n, ((Nat.factorial n : ℂ))⁻¹
          * (((weylGenerator α) ^ n) (T x + γ • x)).1 c := by
  have hfact : ∀ n : ℕ, n ≠ 0 →
      ((Nat.factorial n : ℂ))⁻¹ * n
        = ((Nat.factorial (n - 1) : ℂ))⁻¹ := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [Nat.factorial_succ]
    have hne : ((Nat.factorial m : ℂ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hne]
    push_cast
    ring
  have hleib : ∀ n : ℕ,
      ((Nat.factorial n : ℂ))⁻¹
          * (T (((weylGenerator α) ^ n) x)).1 c
      = ((Nat.factorial n : ℂ))⁻¹
          * (((weylGenerator α) ^ n) (T x)).1 c
        + (if n = 0 then 0
          else γ * ((Nat.factorial (n - 1) : ℂ))⁻¹
            * (((weylGenerator α) ^ (n - 1)) x).1 c) := by
    intro n
    rw [hLeib n]
    by_cases hn : n = 0
    · subst hn
      simp
    · rw [if_neg hn]
      simp only [Submodule.coe_add, Submodule.coe_smul,
        lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [mul_add]
      congr 1
      calc ((Nat.factorial n : ℂ))⁻¹
            * ((n : ℂ) * (γ
                * (((weylGenerator α)
                    ^ (n - 1)) x).1 c))
          = (((Nat.factorial n : ℂ))⁻¹ * n)
              * (γ * (((weylGenerator α)
                  ^ (n - 1)) x).1 c) := by ring
        _ = γ * ((Nat.factorial (n - 1) : ℂ))⁻¹
              * (((weylGenerator α)
                  ^ (n - 1)) x).1 c := by
            rw [hfact n hn]
            ring
  have hshiftSumm : Summable fun n =>
      (if n = 0 then (0 : ℂ)
        else γ * ((Nat.factorial (n - 1) : ℂ))⁻¹
          * (((weylGenerator α) ^ (n - 1)) x).1 c) := by
    have hsub := hSumm.sub
      (summable_weylTerm_apply α (T x) c)
    refine hsub.congr fun n => ?_
    rw [hleib n]
    ring
  have hshift : (∑' n, (if n = 0 then (0 : ℂ)
        else γ * ((Nat.factorial (n - 1) : ℂ))⁻¹
          * (((weylGenerator α) ^ (n - 1)) x).1 c))
      = γ * ∑' n, ((Nat.factorial n : ℂ))⁻¹
          * (((weylGenerator α) ^ n) x).1 c := by
    have hsplit := hshiftSumm.sum_add_tsum_nat_add 1
    simp only [Finset.range_one, Finset.sum_singleton,
      ite_true, zero_add, Nat.add_sub_cancel,
      reduceCtorEq, ↓reduceIte] at hsplit
    rw [← hsplit, ← tsum_mul_left]
    apply tsum_congr
    intro m
    ring
  have hrhs : (∑' n, ((Nat.factorial n : ℂ))⁻¹
        * (((weylGenerator α) ^ n) (T x + γ • x)).1 c)
      = (∑' n, ((Nat.factorial n : ℂ))⁻¹
          * (((weylGenerator α) ^ n) (T x)).1 c)
        + γ * ∑' n, ((Nat.factorial n : ℂ))⁻¹
            * (((weylGenerator α) ^ n) x).1 c := by
    have hterm : ∀ n : ℕ,
        ((Nat.factorial n : ℂ))⁻¹
            * (((weylGenerator α) ^ n)
                (T x + γ • x)).1 c
        = ((Nat.factorial n : ℂ))⁻¹
            * (((weylGenerator α) ^ n) (T x)).1 c
          + γ * (((Nat.factorial n : ℂ))⁻¹
              * (((weylGenerator α) ^ n) x).1 c) := by
      intro n
      rw [map_add, map_smul]
      simp only [Submodule.coe_add, Submodule.coe_smul,
        lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    rw [tsum_congr hterm,
      Summable.tsum_add
        (summable_weylTerm_apply α (T x) c)
        ((summable_weylTerm_apply α x c).mul_left γ),
      ← tsum_mul_left]
  rw [tsum_congr hleib,
    Summable.tsum_add
      (summable_weylTerm_apply α (T x) c) hshiftSumm,
    hshift, hrhs]

theorem summable_annihilation_weylTerm (α : ℕ →₀ ℂ)
    (i : ℕ) (x : ComplexCore) (c : ℕ →₀ ℕ) :
    Summable fun n => ((Nat.factorial n : ℂ))⁻¹
      * (coreAnnihilation i
          (((weylGenerator α) ^ n) x)).1 c := by
  apply Summable.of_norm_bounded
    (g := fun n => Real.sqrt ((c i : ℝ) + 1)
      * ‖weylTerm α x n‖)
  · exact (summable_norm_weylTerm α x).mul_left _
  · intro n
    rw [coreAnnihilation_apply_apply,
      complexAnnihilationFormulaAt, norm_mul, norm_mul,
      norm_weylTerm]
    have hcoord : ‖(((weylGenerator α) ^ n) x).1
          (raiseAt i c)‖
        ≤ ‖(((weylGenerator α) ^ n) x).1‖ :=
      lp.norm_apply_le_norm (by simp) _ _
    have hsqrt : ‖(Real.sqrt ((c i : ℝ) + 1) : ℂ)‖
        = Real.sqrt ((c i : ℝ) + 1) := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [hsqrt, norm_inv]
    simp only [Complex.norm_natCast]
    rw [div_eq_inv_mul]
    calc ((Nat.factorial n : ℝ))⁻¹
          * (Real.sqrt ((c i : ℝ) + 1)
            * ‖(((weylGenerator α) ^ n) x).1
                (raiseAt i c)‖)
        ≤ ((Nat.factorial n : ℝ))⁻¹
            * (Real.sqrt ((c i : ℝ) + 1)
              * ‖(((weylGenerator α) ^ n) x).1‖) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hcoord
            (Real.sqrt_nonneg _)
      _ = Real.sqrt ((c i : ℝ) + 1)
            * (((Nat.factorial n : ℝ))⁻¹
              * ‖(((weylGenerator α) ^ n) x).1‖) := by
          ring

theorem summable_creation_weylTerm (α : ℕ →₀ ℂ)
    (i : ℕ) (x : ComplexCore) (c : ℕ →₀ ℕ) :
    Summable fun n => ((Nat.factorial n : ℂ))⁻¹
      * (coreCreation i
          (((weylGenerator α) ^ n) x)).1 c := by
  apply Summable.of_norm_bounded
    (g := fun n => Real.sqrt (c i : ℝ)
      * ‖weylTerm α x n‖)
  · exact (summable_norm_weylTerm α x).mul_left _
  · intro n
    rw [coreCreation_apply_apply, norm_weylTerm]
    by_cases hc : c i = 0
    · simp [complexCreationFormulaAt, hc]
    · rw [complexCreationFormulaAt, if_neg hc, norm_mul,
        norm_mul]
      have hcoord : ‖(((weylGenerator α) ^ n) x).1
            (lowerAt i c)‖
          ≤ ‖(((weylGenerator α) ^ n) x).1‖ :=
        lp.norm_apply_le_norm (by simp) _ _
      have hsqrt : ‖(Real.sqrt (c i : ℝ) : ℂ)‖
          = Real.sqrt (c i : ℝ) := by
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [hsqrt, norm_inv]
      simp only [Complex.norm_natCast]
      rw [div_eq_inv_mul]
      calc ((Nat.factorial n : ℝ))⁻¹
            * (Real.sqrt (c i : ℝ)
              * ‖(((weylGenerator α) ^ n) x).1
                  (lowerAt i c)‖)
          ≤ ((Nat.factorial n : ℝ))⁻¹
              * (Real.sqrt (c i : ℝ)
                * ‖(((weylGenerator α) ^ n) x).1‖) := by
            apply mul_le_mul_of_nonneg_left _
              (by positivity)
            exact mul_le_mul_of_nonneg_left hcoord
              (Real.sqrt_nonneg _)
        _ = Real.sqrt (c i : ℝ)
              * (((Nat.factorial n : ℝ))⁻¹
                * ‖(((weylGenerator α) ^ n) x).1‖) := by
            ring

/-- Conjugation by displacement, annihilation formula,
on the core: `aᵢ W(α)x = W(α)(aᵢx + αᵢx)` coordinatewise. -/
theorem weylDisplacement_annihilationFormula_core
    (α : ℕ →₀ ℂ) (i : ℕ) (x : ComplexCore) :
    complexAnnihilationFormulaAt i
        (weylDisplacement α x.1)
      = fun c => weylDisplacement α
          ((coreAnnihilation i x + α i • x : ComplexCore)
            : ComplexOccupationHilbert) c := by
  funext c
  rw [complexAnnihilationFormulaAt,
    weylDisplacement_apply_core,
    weylDisplacementCore_apply_apply,
    ← tsum_mul_left]
  have hterm : ∀ n : ℕ,
      (Real.sqrt ((c i : ℝ) + 1) : ℂ)
          * (((Nat.factorial n : ℂ))⁻¹
            * (((weylGenerator α) ^ n) x).1
                (raiseAt i c))
      = ((Nat.factorial n : ℂ))⁻¹
          * (coreAnnihilation i
              (((weylGenerator α) ^ n) x)).1 c := by
    intro n
    rw [coreAnnihilation_apply_apply,
      complexAnnihilationFormulaAt]
    ring
  rw [tsum_congr hterm,
    weylTerm_conj_tsum α (coreAnnihilation i) (α i) x c
      (fun n => coreAnnihilation_weylGenerator_pow i α n x)
      (summable_annihilation_weylTerm α i x c),
    weylDisplacement_apply_core,
    weylDisplacementCore_apply_apply]

/-- Conjugation by displacement, creation formula, on
the core: `aᵢ† W(α)x = W(α)(aᵢ†x + conj(αᵢ)x)`
coordinatewise. -/
theorem weylDisplacement_creationFormula_core
    (α : ℕ →₀ ℂ) (i : ℕ) (x : ComplexCore) :
    complexCreationFormulaAt i
        (weylDisplacement α x.1)
      = fun c => weylDisplacement α
          ((coreCreation i x
            + (starRingEnd ℂ) (α i) • x : ComplexCore)
            : ComplexOccupationHilbert) c := by
  funext c
  have hseries : complexCreationFormulaAt i
        (weylDisplacement α x.1) c
      = ∑' n, ((Nat.factorial n : ℂ))⁻¹
          * (coreCreation i
              (((weylGenerator α) ^ n) x)).1 c := by
    by_cases hc : c i = 0
    · rw [complexCreationFormulaAt, if_pos hc]
      symm
      have hzero : (fun n => ((Nat.factorial n : ℂ))⁻¹
            * (coreCreation i
                (((weylGenerator α) ^ n) x)).1 c)
          = fun _ => (0 : ℂ) := by
        funext n
        rw [coreCreation_apply_apply,
          complexCreationFormulaAt, if_pos hc, mul_zero]
      rw [hzero]
      simp
    · rw [complexCreationFormulaAt, if_neg hc,
        weylDisplacement_apply_core,
        weylDisplacementCore_apply_apply,
        ← tsum_mul_left]
      apply tsum_congr
      intro n
      rw [coreCreation_apply_apply,
        complexCreationFormulaAt, if_neg hc]
      ring
  rw [hseries,
    weylTerm_conj_tsum α (coreCreation i)
      ((starRingEnd ℂ) (α i)) x c
      (fun n => coreCreation_weylGenerator_pow i α n x)
      (summable_creation_weylTerm α i x c),
    weylDisplacement_apply_core,
    weylDisplacementCore_apply_apply]

/-- Displacement of a core vector lies in every weighted
one-mode domain. -/
theorem weylDisplacement_mem_fieldDomainAt (α : ℕ →₀ ℂ)
    (i : ℕ) (x : ComplexCore) :
    weylDisplacement α x.1 ∈ complexFieldDomainAt i := by
  rw [mem_complexFieldDomainAt_iff]
  have hweight : (fun c =>
        (Real.sqrt ((c i : ℝ) + 1) : ℂ)
          * weylDisplacement α x.1 c)
      = complexCreationFormulaAt i
          (weylDisplacement α x.1) ∘ raiseAt i := by
    funext c
    simp only [Function.comp_apply,
      complexCreationFormulaAt, raiseAt_apply_self,
      lowerAt_raiseAt]
    have hne : c i + 1 ≠ 0 := by omega
    rw [if_neg hne]
    congr 2
    push_cast
    ring
  rw [hweight,
    weylDisplacement_creationFormula_core]
  exact memℓpC_comp_injective (lp.memℓp _) (raiseAt_injective i)

/-- Conjugation by displacement, annihilation operator,
on the core. -/
theorem weylDisplacement_annihilation_core
    (α : ℕ →₀ ℂ) (i : ℕ) (x : ComplexCore) :
    complexAnnihilationOperatorAt i
        ⟨weylDisplacement α x.1,
          weylDisplacement_mem_fieldDomainAt α i x⟩
      = weylDisplacement α
          ((coreAnnihilation i x + α i • x : ComplexCore)
            : ComplexOccupationHilbert) := by
  ext c
  rw [complexAnnihilationOperatorAt_apply_apply,
    weylDisplacement_annihilationFormula_core]

/-- Conjugation by displacement, creation operator, on
the core. -/
theorem weylDisplacement_creation_core
    (α : ℕ →₀ ℂ) (i : ℕ) (x : ComplexCore) :
    complexCreationOperatorAt i
        ⟨weylDisplacement α x.1,
          weylDisplacement_mem_fieldDomainAt α i x⟩
      = weylDisplacement α
          ((coreCreation i x
            + (starRingEnd ℂ) (α i) • x : ComplexCore)
            : ComplexOccupationHilbert) := by
  ext c
  rw [complexCreationOperatorAt_apply_apply,
    weylDisplacement_creationFormula_core]

/-! ## Conjugation on the full weighted domain -/

theorem tendsto_tsum_tail_zero
    (y : ComplexOccupationHilbert)
    (P : ℕ → (ℕ →₀ ℕ) → Prop)
    [∀ k c, Decidable (P k c)]
    (hP : ∀ c, ∀ᶠ k in atTop, P k c) :
    Tendsto (fun k => ∑' c,
        if P k c then (0 : ℝ) else ‖y c‖ ^ 2)
      atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence
    (summable_norm_sq_apply y)
    (g := fun _ => (0 : ℝ))
    (f := fun k c =>
      if P k c then (0 : ℝ) else ‖y c‖ ^ 2)
    (fun c => Tendsto.congr'
      ((hP c).mono fun k hk => (if_pos hk).symm)
      tendsto_const_nhds)
    (Eventually.of_forall fun k c => by
      by_cases hc : P k c <;> simp [hc])
  simpa using h

theorem tendsto_zero_of_norm_sq_tendsto_zero
    {u : ℕ → ComplexOccupationHilbert}
    (h : Tendsto (fun k => ‖u k‖ ^ 2) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp h
  simp only [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun k => ?_
  simp only [Function.comp_apply]
  rw [Real.sqrt_sq (norm_nonneg _)]

/-- Coordinate cutoff by configuration weight, complex
seat. -/
noncomputable def complexCutoff (k : ℕ)
    (w : ComplexOccupationHilbert) :
    ComplexOccupationHilbert :=
  ⟨fun c => if configWeight c < k then w c else 0,
    memℓp_config_of_norm_le (lp.memℓp w) fun c => by
      by_cases hc : configWeight c < k <;> simp [hc]⟩

theorem complexCutoff_apply (k : ℕ)
    (w : ComplexOccupationHilbert) (c : ℕ →₀ ℕ) :
    complexCutoff k w c
      = if configWeight c < k then w c else 0 :=
  rfl

theorem complexCutoff_mem_finiteSupportDomain (k : ℕ)
    (w : ComplexOccupationHilbert) :
    complexCutoff k w ∈ complexFiniteSupportDomain := by
  apply Set.Finite.subset (finite_configWeight_lt k)
  intro c hc
  simp only [Function.mem_support, complexCutoff_apply,
    ne_eq] at hc
  by_contra hlt
  simp only [Set.mem_setOf_eq, not_lt] at hlt
  exact hc (if_neg (not_lt.mpr hlt))

theorem complexCutoff_tendsto
    (w : ComplexOccupationHilbert) :
    Tendsto (fun k => complexCutoff k w) atTop (𝓝 w) := by
  have hdiff : Tendsto
      (fun k => complexCutoff k w - w) atTop (𝓝 0) := by
    apply tendsto_zero_of_norm_sq_tendsto_zero
    have heq : ∀ k : ℕ, ‖complexCutoff k w - w‖ ^ 2
        = ∑' c, if configWeight c < k then (0 : ℝ)
            else ‖w c‖ ^ 2 := by
      intro k
      rw [norm_sq_eq_tsum]
      apply tsum_congr
      intro c
      by_cases hc : configWeight c < k
      · simp [hc, complexCutoff_apply]
      · simp [hc, complexCutoff_apply]
    simp_rw [heq]
    exact tendsto_tsum_tail_zero w _
      fun c => eventually_gt_atTop (configWeight c)
  have hsum := hdiff.add (tendsto_const_nhds (x := w))
  simp only [zero_add] at hsum
  refine hsum.congr fun k => ?_
  rw [sub_add_cancel]

theorem coreAnnihilation_complexCutoff_tendsto
    (i : ℕ) (w : ComplexOccupationHilbert)
    (hw : w ∈ complexFieldDomainAt i) :
    Tendsto (fun k => (coreAnnihilation i
        ⟨complexCutoff k w,
          complexCutoff_mem_finiteSupportDomain k w⟩).1)
      atTop
      (𝓝 (complexAnnihilationOperatorAt i ⟨w, hw⟩)) := by
  set A := complexAnnihilationOperatorAt i ⟨w, hw⟩
  have hcoord : ∀ k c,
      (coreAnnihilation i
          ⟨complexCutoff k w,
            complexCutoff_mem_finiteSupportDomain k w⟩).1 c
        = if configWeight (raiseAt i c) < k
          then A c else 0 := by
    intro k c
    rw [coreAnnihilation_apply_apply,
      complexAnnihilationFormulaAt, complexCutoff_apply]
    by_cases hc : configWeight (raiseAt i c) < k
    · rw [if_pos hc, if_pos hc]
      rfl
    · rw [if_neg hc, if_neg hc, mul_zero]
  have hdiff : Tendsto (fun k =>
      (coreAnnihilation i
          ⟨complexCutoff k w,
            complexCutoff_mem_finiteSupportDomain k w⟩).1
        - A) atTop (𝓝 0) := by
    apply tendsto_zero_of_norm_sq_tendsto_zero
    have heq : ∀ k : ℕ,
        ‖(coreAnnihilation i
            ⟨complexCutoff k w,
              complexCutoff_mem_finiteSupportDomain k w⟩).1
          - A‖ ^ 2
        = ∑' c, if configWeight (raiseAt i c) < k
            then (0 : ℝ) else ‖A c‖ ^ 2 := by
      intro k
      rw [norm_sq_eq_tsum]
      apply tsum_congr
      intro c
      by_cases hc : configWeight (raiseAt i c) < k
      · simp [hc, hcoord k c]
      · simp [hc, hcoord k c]
    simp_rw [heq]
    exact tendsto_tsum_tail_zero A _
      fun c => eventually_gt_atTop
        (configWeight (raiseAt i c))
  have hsum := hdiff.add (tendsto_const_nhds (x := A))
  simp only [zero_add] at hsum
  refine hsum.congr fun k => ?_
  rw [sub_add_cancel]

theorem coreCreation_complexCutoff_tendsto
    (i : ℕ) (w : ComplexOccupationHilbert)
    (hw : w ∈ complexFieldDomainAt i) :
    Tendsto (fun k => (coreCreation i
        ⟨complexCutoff k w,
          complexCutoff_mem_finiteSupportDomain k w⟩).1)
      atTop
      (𝓝 (complexCreationOperatorAt i ⟨w, hw⟩)) := by
  set C := complexCreationOperatorAt i ⟨w, hw⟩
  have hcoord : ∀ k c,
      (coreCreation i
          ⟨complexCutoff k w,
            complexCutoff_mem_finiteSupportDomain k w⟩).1 c
        = if configWeight (lowerAt i c) < k
          then C c else 0 := by
    intro k c
    rw [coreCreation_apply_apply]
    by_cases hc : c i = 0
    · have hC : C c = 0 := by
        rw [complexCreationOperatorAt_apply_apply,
          complexCreationFormulaAt, if_pos hc]
      by_cases hk : configWeight (lowerAt i c) < k
      · rw [if_pos hk, hC, complexCreationFormulaAt,
          if_pos hc]
      · rw [if_neg hk, complexCreationFormulaAt,
          if_pos hc]
    · rw [complexCreationFormulaAt, if_neg hc,
        complexCutoff_apply]
      by_cases hk : configWeight (lowerAt i c) < k
      · rw [if_pos hk, if_pos hk,
          complexCreationOperatorAt_apply_apply,
          complexCreationFormulaAt, if_neg hc]
      · rw [if_neg hk, if_neg hk, mul_zero]
  have hdiff : Tendsto (fun k =>
      (coreCreation i
          ⟨complexCutoff k w,
            complexCutoff_mem_finiteSupportDomain k w⟩).1
        - C) atTop (𝓝 0) := by
    apply tendsto_zero_of_norm_sq_tendsto_zero
    have heq : ∀ k : ℕ,
        ‖(coreCreation i
            ⟨complexCutoff k w,
              complexCutoff_mem_finiteSupportDomain k w⟩).1
          - C‖ ^ 2
        = ∑' c, if configWeight (lowerAt i c) < k
            then (0 : ℝ) else ‖C c‖ ^ 2 := by
      intro k
      rw [norm_sq_eq_tsum]
      apply tsum_congr
      intro c
      by_cases hc : configWeight (lowerAt i c) < k
      · simp [hc, hcoord k c]
      · simp [hc, hcoord k c]
    simp_rw [heq]
    exact tendsto_tsum_tail_zero C _
      fun c => eventually_gt_atTop
        (configWeight (lowerAt i c))
  have hsum := hdiff.add (tendsto_const_nhds (x := C))
  simp only [zero_add] at hsum
  refine hsum.congr fun k => ?_
  rw [sub_add_cancel]

theorem weylDisplacement_continuous (α : ℕ →₀ ℂ) :
    Continuous (weylDisplacement α) :=
  LinearIsometry.continuous _

theorem tendsto_apply_apply {u : ℕ →
      ComplexOccupationHilbert}
    {y : ComplexOccupationHilbert}
    (hu : Tendsto u atTop (𝓝 y)) (c : ℕ →₀ ℕ) :
    Tendsto (fun k => u k c) atTop (𝓝 (y c)) :=
  (((lp.evalCLM ℂ (fun _ : ℕ →₀ ℕ => ℂ) 2 c).continuous).tendsto y).comp hu

/-- Conjugation by displacement, annihilation formula,
on the full weighted domain. -/
theorem weylDisplacement_annihilationFormula
    (α : ℕ →₀ ℂ) (i : ℕ) (w : ComplexOccupationHilbert)
    (hw : w ∈ complexFieldDomainAt i) :
    complexAnnihilationFormulaAt i (weylDisplacement α w)
      = fun c => weylDisplacement α
          (complexAnnihilationOperatorAt i ⟨w, hw⟩
            + α i • w) c := by
  funext c
  set x : ℕ → ComplexCore := fun k =>
    ⟨complexCutoff k w,
      complexCutoff_mem_finiteSupportDomain k w⟩
  have hseq : ∀ k,
      complexAnnihilationFormulaAt i
          (weylDisplacement α (x k).1) c
        = weylDisplacement α
            ((coreAnnihilation i (x k)
              + α i • x k : ComplexCore)
              : ComplexOccupationHilbert) c := by
    intro k
    have h := congrFun
      (weylDisplacement_annihilationFormula_core α i (x k)) c
    exact h
  have hleft : Tendsto (fun k =>
        complexAnnihilationFormulaAt i
          (weylDisplacement α (x k).1) c)
      atTop (𝓝 (complexAnnihilationFormulaAt i
        (weylDisplacement α w) c)) := by
    have hW : Tendsto (fun k =>
          weylDisplacement α (x k).1)
        atTop (𝓝 (weylDisplacement α w)) :=
      ((weylDisplacement_continuous α).tendsto w).comp
        (complexCutoff_tendsto w)
    have hcoord := tendsto_apply_apply hW (raiseAt i c)
    have hmul := (tendsto_const_nhds
      (x := (Real.sqrt ((c i : ℝ) + 1) : ℂ))).mul hcoord
    refine hmul.congr fun k => ?_
    rfl
  have hright : Tendsto (fun k =>
        weylDisplacement α
          ((coreAnnihilation i (x k)
            + α i • x k : ComplexCore)
            : ComplexOccupationHilbert) c)
      atTop (𝓝 (weylDisplacement α
        (complexAnnihilationOperatorAt i ⟨w, hw⟩
          + α i • w) c)) := by
    have harg : Tendsto (fun k =>
          ((coreAnnihilation i (x k)
            + α i • x k : ComplexCore)
            : ComplexOccupationHilbert))
        atTop (𝓝 (complexAnnihilationOperatorAt i ⟨w, hw⟩
          + α i • w)) := by
      have h1 := coreAnnihilation_complexCutoff_tendsto
        i w hw
      have h2 := (complexCutoff_tendsto w).const_smul
        (α i)
      have hsum := h1.add h2
      refine hsum.congr fun k => ?_
      simp [x]
    have hW := ((weylDisplacement_continuous α).tendsto
      _).comp harg
    exact tendsto_apply_apply hW c
  exact tendsto_nhds_unique hleft
    (hright.congr fun k => (hseq k).symm)

/-- Conjugation by displacement, creation formula, on
the full weighted domain. -/
theorem weylDisplacement_creationFormula
    (α : ℕ →₀ ℂ) (i : ℕ) (w : ComplexOccupationHilbert)
    (hw : w ∈ complexFieldDomainAt i) :
    complexCreationFormulaAt i (weylDisplacement α w)
      = fun c => weylDisplacement α
          (complexCreationOperatorAt i ⟨w, hw⟩
            + (starRingEnd ℂ) (α i) • w) c := by
  funext c
  set x : ℕ → ComplexCore := fun k =>
    ⟨complexCutoff k w,
      complexCutoff_mem_finiteSupportDomain k w⟩
  have hseq : ∀ k,
      complexCreationFormulaAt i
          (weylDisplacement α (x k).1) c
        = weylDisplacement α
            ((coreCreation i (x k)
              + (starRingEnd ℂ) (α i) • x k : ComplexCore)
              : ComplexOccupationHilbert) c := by
    intro k
    have h := congrFun
      (weylDisplacement_creationFormula_core α i (x k)) c
    exact h
  have hleft : Tendsto (fun k =>
        complexCreationFormulaAt i
          (weylDisplacement α (x k).1) c)
      atTop (𝓝 (complexCreationFormulaAt i
        (weylDisplacement α w) c)) := by
    by_cases hc : c i = 0
    · simp only [complexCreationFormulaAt, if_pos hc]
      exact tendsto_const_nhds
    · have hW : Tendsto (fun k =>
            weylDisplacement α (x k).1)
          atTop (𝓝 (weylDisplacement α w)) :=
        ((weylDisplacement_continuous α).tendsto w).comp
          (complexCutoff_tendsto w)
      have hcoord := tendsto_apply_apply hW (lowerAt i c)
      have hmul := (tendsto_const_nhds
        (x := (Real.sqrt (c i : ℝ) : ℂ))).mul hcoord
      have hval : complexCreationFormulaAt i
            (weylDisplacement α w) c
          = (Real.sqrt (c i : ℝ) : ℂ)
              * weylDisplacement α w (lowerAt i c) := by
        rw [complexCreationFormulaAt, if_neg hc]
      rw [hval]
      refine hmul.congr fun k => ?_
      rw [complexCreationFormulaAt, if_neg hc]
  have hright : Tendsto (fun k =>
        weylDisplacement α
          ((coreCreation i (x k)
            + (starRingEnd ℂ) (α i) • x k : ComplexCore)
            : ComplexOccupationHilbert) c)
      atTop (𝓝 (weylDisplacement α
        (complexCreationOperatorAt i ⟨w, hw⟩
          + (starRingEnd ℂ) (α i) • w) c)) := by
    have harg : Tendsto (fun k =>
          ((coreCreation i (x k)
            + (starRingEnd ℂ) (α i) • x k : ComplexCore)
            : ComplexOccupationHilbert))
        atTop (𝓝 (complexCreationOperatorAt i ⟨w, hw⟩
          + (starRingEnd ℂ) (α i) • w)) := by
      have h1 := coreCreation_complexCutoff_tendsto
        i w hw
      have h2 := (complexCutoff_tendsto w).const_smul
        ((starRingEnd ℂ) (α i))
      have hsum := h1.add h2
      refine hsum.congr fun k => ?_
      simp [x]
    have hW := ((weylDisplacement_continuous α).tendsto
      _).comp harg
    exact tendsto_apply_apply hW c
  exact tendsto_nhds_unique hleft
    (hright.congr fun k => (hseq k).symm)

/-- Displacement preserves every weighted one-mode
domain. -/
theorem weylDisplacement_mem_fieldDomainAt_of_mem
    (α : ℕ →₀ ℂ) (i : ℕ) (w : ComplexOccupationHilbert)
    (hw : w ∈ complexFieldDomainAt i) :
    weylDisplacement α w ∈ complexFieldDomainAt i := by
  rw [mem_complexFieldDomainAt_iff]
  have hweight : (fun c =>
        (Real.sqrt ((c i : ℝ) + 1) : ℂ)
          * weylDisplacement α w c)
      = complexCreationFormulaAt i
          (weylDisplacement α w) ∘ raiseAt i := by
    funext c
    simp only [Function.comp_apply,
      complexCreationFormulaAt, raiseAt_apply_self,
      lowerAt_raiseAt]
    have hne : c i + 1 ≠ 0 := by omega
    rw [if_neg hne]
    congr 2
    push_cast
    ring
  rw [hweight, weylDisplacement_creationFormula α i w hw]
  exact memℓpC_comp_injective (lp.memℓp _)
    (raiseAt_injective i)

/-- Conjugation by displacement, annihilation operator,
on the full weighted domain:
`aᵢ W(α)w = W(α)(aᵢw + αᵢw)`. -/
theorem weylDisplacement_annihilation
    (α : ℕ →₀ ℂ) (i : ℕ) (w : ComplexOccupationHilbert)
    (hw : w ∈ complexFieldDomainAt i) :
    complexAnnihilationOperatorAt i
        ⟨weylDisplacement α w,
          weylDisplacement_mem_fieldDomainAt_of_mem
            α i w hw⟩
      = weylDisplacement α
          (complexAnnihilationOperatorAt i ⟨w, hw⟩
            + α i • w) := by
  ext c
  rw [complexAnnihilationOperatorAt_apply_apply,
    weylDisplacement_annihilationFormula α i w hw]

/-- Conjugation by displacement, creation operator, on
the full weighted domain:
`aᵢ† W(α)w = W(α)(aᵢ†w + conj(αᵢ)w)`. -/
theorem weylDisplacement_creation
    (α : ℕ →₀ ℂ) (i : ℕ) (w : ComplexOccupationHilbert)
    (hw : w ∈ complexFieldDomainAt i) :
    complexCreationOperatorAt i
        ⟨weylDisplacement α w,
          weylDisplacement_mem_fieldDomainAt_of_mem
            α i w hw⟩
      = weylDisplacement α
          (complexCreationOperatorAt i ⟨w, hw⟩
            + (starRingEnd ℂ) (α i) • w) := by
  ext c
  rw [complexCreationOperatorAt_apply_apply,
    weylDisplacement_creationFormula α i w hw]

/-! ## Scaling derivative on the core -/

theorem weylGenerator_pow_real_smul (t : ℝ)
    (α : ℕ →₀ ℂ) (n : ℕ) (x : ComplexCore) :
    ((weylGenerator (t • α)) ^ n) x
      = ((t : ℂ) ^ n) • ((weylGenerator α) ^ n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul,
      weylGenerator_real_smul, smul_smul,
      pow_succ' (weylGenerator α) n,
      Module.End.mul_apply]
    congr 1

theorem weylDisplacement_real_smul_series (t : ℝ)
    (α : ℕ →₀ ℂ) (x : ComplexCore) :
    weylDisplacement (t • α) x.1
      = ∑' n, (((t : ℂ) ^ n)
          * ((Nat.factorial n : ℂ))⁻¹)
          • (((weylGenerator α) ^ n) x).1 := by
  rw [weylDisplacement_apply_core,
    weylDisplacementCore_apply]
  apply tsum_congr
  intro n
  unfold weylTerm
  rw [weylGenerator_pow_real_smul]
  simp only [Submodule.coe_smul, smul_smul]
  congr 1
  ring

/-- Scaling derivative on the core:
`(d/dt) W(tα)x = W(tα)(G(α)x)` for finite-support `x`. -/
theorem hasDerivAt_weylDisplacement_real_smul_core
    (α : ℕ →₀ ℂ) (x : ComplexCore) (t0 : ℝ) :
    HasDerivAt (fun t => weylDisplacement (t • α) x.1)
      (weylDisplacement (t0 • α)
        ((weylGenerator α x : ComplexCore)
          : ComplexOccupationHilbert)) t0 := by
  set v : ℕ → ComplexOccupationHilbert := fun n =>
    (((weylGenerator α) ^ n) x).1 with hv
  set g : ℕ → ℝ → ComplexOccupationHilbert := fun n t =>
    (((t : ℂ) ^ n) * ((Nat.factorial n : ℂ))⁻¹) • v n
    with hg
  set g' : ℕ → ℝ → ComplexOccupationHilbert := fun n t =>
    ((((n : ℝ) * t ^ (n - 1) : ℝ) : ℂ)
      * ((Nat.factorial n : ℂ))⁻¹) • v n with hg'
  set R : ℝ := |t0| + 1 with hR
  have hRpos : 0 < R := by
    rw [hR]
    positivity
  set u : ℕ → ℝ := fun n =>
    if n = 0 then 0
    else R ^ (n - 1) * ‖v n‖
      / (Nat.factorial (n - 1) : ℝ) with hu
  have hu_summ : Summable u := by
    rw [← summable_nat_add_iff 1]
    have h := summable_norm_weylTerm (R • α)
      (weylGenerator α x)
    refine h.congr fun n => ?_
    rw [norm_weylTerm, weylGenerator_pow_real_smul]
    have hpow : ((weylGenerator α) ^ n)
          (weylGenerator α x)
        = ((weylGenerator α) ^ (n + 1)) x := by
      rw [pow_succ, Module.End.mul_apply]
    rw [hpow]
    have hne : ¬ (n + 1 = 0) := by omega
    simp only [hu, hv, Nat.add_sub_cancel]
    rw [if_neg hne, Submodule.coe_smul, norm_smul,
      norm_pow,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hRpos.le]
  have hg_deriv : ∀ n t, HasDerivAt (g n) (g' n t) t := by
    intro n t
    have hscalar : HasDerivAt
        (fun t : ℝ => ((t : ℂ) ^ n)
          * ((Nat.factorial n : ℂ))⁻¹)
        ((((n : ℝ) * t ^ (n - 1) : ℝ) : ℂ)
          * ((Nat.factorial n : ℂ))⁻¹) t := by
      have h1 : HasDerivAt
          (fun t : ℝ => ((t ^ n : ℝ) : ℂ))
          (((n : ℝ) * t ^ (n - 1) : ℝ) : ℂ) t := by
        exact (hasDerivAt_pow n t).ofReal_comp
      have h2 := h1.mul_const
        ((Nat.factorial n : ℂ))⁻¹
      have hfun : (fun t : ℝ => ((t : ℂ) ^ n)
            * ((Nat.factorial n : ℂ))⁻¹)
          = fun t : ℝ => ((t ^ n : ℝ) : ℂ)
            * ((Nat.factorial n : ℂ))⁻¹ := by
        funext s
        push_cast
        ring
      rw [hfun]
      exact h2
    exact hscalar.smul_const (v n)
  have hg_bound : ∀ n t, t ∈ Set.Ioo (-R) R →
      ‖g' n t‖ ≤ u n := by
    intro n t ht
    have htR : |t| < R := by
      rw [abs_lt]
      exact ht
    cases n with
    | zero =>
      simp [hg', hu]
    | succ m =>
      have hfact : ((Nat.factorial (m + 1) : ℂ))⁻¹
          = ((m + 1 : ℕ) : ℂ)⁻¹
            * ((Nat.factorial m : ℂ))⁻¹ := by
        rw [Nat.factorial_succ]
        push_cast
        rw [mul_inv]
      have hnorm : ‖g' (m + 1) t‖
          = |t| ^ m * ‖v (m + 1)‖
            / (Nat.factorial m : ℝ) := by
        rw [hg']
        simp only [Nat.add_sub_cancel]
        rw [hfact, norm_smul, norm_mul, norm_mul,
          norm_inv, norm_inv]
        simp only [Complex.norm_natCast,
          Complex.norm_real, Real.norm_eq_abs]
        field_simp
        rw [abs_mul, abs_pow,
          abs_of_nonneg (Nat.cast_nonneg (m + 1))]
        push_cast
        ring
      rw [hnorm]
      simp only [hu, Nat.add_sub_cancel, ↓reduceIte]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg t) htR.le m)
        (norm_nonneg _)
  have hg0 : Summable fun n => g n 0 := by
    have hfin : (fun n => g n 0)
        = fun n => if n = 0 then v 0 else 0 := by
      funext n
      cases n with
      | zero => simp [hg]
      | succ m => simp [hg]
    rw [hfin]
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp only [Finset.mem_singleton] at hn
    simp [hn]
  have ht0_mem : t0 ∈ Set.Ioo (-R) R := by
    constructor <;> rw [hR] <;> linarith [neg_abs_le t0,
      le_abs_self t0]
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-R) R := by
    constructor <;> linarith [hRpos]
  have hderiv := hasDerivAt_tsum_of_isPreconnected
    hu_summ isOpen_Ioo isPreconnected_Ioo
    (fun n t _ => hg_deriv n t)
    (fun n t ht => hg_bound n t ht)
    h0_mem hg0 ht0_mem
  have hfun : (fun t => weylDisplacement (t • α) x.1)
      = fun t => ∑' n, g n t := by
    funext t
    rw [weylDisplacement_real_smul_series]
  have hderiv_val : (∑' n, g' n t0)
      = weylDisplacement (t0 • α)
          ((weylGenerator α x : ComplexCore)
            : ComplexOccupationHilbert) := by
    have hg'_summ : Summable fun n => g' n t0 :=
      hu_summ.of_norm_bounded fun n =>
        hg_bound n t0 ht0_mem
    have hshift := hg'_summ.sum_add_tsum_nat_add 1
    simp only [Finset.range_one, Finset.sum_singleton]
      at hshift
    have hg'0 : g' 0 t0 = 0 := by simp [hg']
    rw [hg'0, zero_add] at hshift
    rw [← hshift, weylDisplacement_apply_core,
      weylDisplacementCore_apply]
    apply tsum_congr
    intro m
    unfold weylTerm
    rw [weylGenerator_pow_real_smul]
    have hpow : ((weylGenerator α) ^ m)
          (weylGenerator α x)
        = ((weylGenerator α) ^ (m + 1)) x := by
      rw [pow_succ, Module.End.mul_apply]
    rw [hpow]
    simp only [hg', Nat.add_sub_cancel, hv]
    rw [Nat.factorial_succ]
    simp only [Submodule.coe_smul, smul_smul]
    congr 1
    push_cast
    field_simp
  rw [hfun, ← hderiv_val]
  exact hderiv

/-! ## Vacuum, coherent state, vacuum coordinate -/

theorem weylDisplacement_zero_apply_core
    (x : ComplexCore) :
    weylDisplacement 0 x.1 = x.1 := by
  rw [weylDisplacement_apply_core,
    weylDisplacementCore_apply]
  have hterm : ∀ n : ℕ, weylTerm 0 x n
      = if n = 0 then x.1 else 0 := by
    intro n
    cases n with
    | zero => simp [weylTerm]
    | succ m =>
      have hgen : weylGenerator (0 : ℕ →₀ ℂ) = 0 :=
        LinearMap.ext fun y => weylGenerator_zero y
      simp [weylTerm, hgen, pow_succ']
  rw [tsum_congr hterm]
  simp

theorem weylDisplacement_zero
    (u : ComplexOccupationHilbert) :
    weylDisplacement 0 u = u := by
  have hdense : DenseRange
      (complexFiniteSupportDomain.subtype :
        ComplexCore → ComplexOccupationHilbert) := by
    rw [DenseRange, Submodule.coe_subtype,
      Subtype.range_coe_subtype]
    exact complexFiniteSupportDomain_dense
  have heq := hdense.equalizer
    (g := fun u => weylDisplacement 0 u)
    (h := fun u => u)
    (weylDisplacement_continuous 0)
    continuous_id
    (by
      funext x
      simp only [Function.comp_apply,
        Submodule.coe_subtype]
      exact weylDisplacement_zero_apply_core x)
  exact congrFun heq u

/-- The vacuum as an element of the finite-support
core. -/
noncomputable def complexVacuumCore : ComplexCore :=
  ⟨complexOccupationVacuum,
    complexOccupationVacuum_mem_finiteSupportDomain⟩

theorem coreAnnihilation_vacuumCore (i : ℕ) :
    coreAnnihilation i complexVacuumCore = 0 := by
  apply Subtype.ext
  rw [coreAnnihilation_coe]
  exact complexAnnihilationOperatorAt_vacuum i _

theorem weylDisplacement_vacuum_mem_fieldDomainAt
    (α : ℕ →₀ ℂ) (i : ℕ) :
    weylDisplacement α complexOccupationVacuum
      ∈ complexFieldDomainAt i :=
  weylDisplacement_mem_fieldDomainAt α i complexVacuumCore

/-- Coherent eigenvector: `aᵢ W(α)Ω = αᵢ W(α)Ω`. -/
theorem weylDisplacement_vacuum_annihilation
    (α : ℕ →₀ ℂ) (i : ℕ) :
    complexAnnihilationOperatorAt i
        ⟨weylDisplacement α complexOccupationVacuum,
          weylDisplacement_vacuum_mem_fieldDomainAt α i⟩
      = α i • weylDisplacement α
          complexOccupationVacuum := by
  have h := weylDisplacement_annihilation_core α i
    complexVacuumCore
  rw [coreAnnihilation_vacuumCore] at h
  simp only [zero_add] at h
  simpa [complexVacuumCore] using h

theorem inner_vacuum_apply
    (y : ComplexOccupationHilbert) :
    inner ℂ complexOccupationVacuum y = y 0 := by
  rw [complexOccupationVacuum, lp.inner_single_left]
  simp

theorem weylGenerator_vacuumCore (α : ℕ →₀ ℂ) :
    weylGenerator α complexVacuumCore
      = ∑ i ∈ α.support,
          α i • coreCreation i complexVacuumCore := by
  rw [weylGenerator_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [coreAnnihilation_vacuumCore]
  simp

/-- Scalar ODE: `φ' = -(tc + d)φ` integrates to
`φ(1) = exp(-c/2 - d) φ(0)`. -/
theorem exp_eq_of_hasDerivAt_eq_neg_linear
    {φ : ℝ → ℂ} {c : ℝ} {d : ℂ}
    (hφ : ∀ t, HasDerivAt φ
      (-(((t * c : ℝ) : ℂ) + d) * φ t) t) :
    φ 1 = Complex.exp (-(c / 2 : ℂ) - d) * φ 0 := by
  set E : ℝ → ℂ := fun t =>
    ((t ^ 2 * c / 2 : ℝ) : ℂ) + (t : ℂ) * d with hE
  set ψ : ℝ → ℂ := fun t => Complex.exp (E t) * φ t
    with hψ
  have hE_deriv : ∀ t, HasDerivAt E
      (((t * c : ℝ) : ℂ) + d) t := by
    intro t
    have h1 : HasDerivAt
        (fun t : ℝ => ((t ^ 2 * c / 2 : ℝ) : ℂ))
        ((t * c : ℝ) : ℂ) t := by
      have hreal : HasDerivAt
          (fun t : ℝ => t ^ 2 * c / 2) (t * c) t := by
        have h := ((hasDerivAt_pow 2 t).mul_const c).div_const 2
        refine h.congr_deriv ?_
        ring
      exact hreal.ofReal_comp
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * d)
        d t := by
      have h := (hasDerivAt_id t).ofReal_comp.mul_const d
      simpa using h
    exact h1.add h2
  have hψ_deriv : ∀ t, HasDerivAt ψ 0 t := by
    intro t
    have hexp : HasDerivAt (fun t => Complex.exp (E t))
        (Complex.exp (E t)
          * (((t * c : ℝ) : ℂ) + d)) t :=
      (Complex.hasDerivAt_exp (E t)).comp t
        (hE_deriv t)
    have hprod := hexp.mul (hφ t)
    refine hprod.congr_deriv ?_
    ring
  have hconst : ψ 1 = ψ 0 :=
    is_const_of_deriv_eq_zero
      (fun t => (hψ_deriv t).differentiableAt)
      (fun t => (hψ_deriv t).deriv) 1 0
  have hψ1 : ψ 1
      = Complex.exp ((c / 2 : ℂ) + d) * φ 1 := by
    simp [hψ, hE]
  have hψ0 : ψ 0 = φ 0 := by
    simp [hψ, hE]
  rw [hψ1, hψ0] at hconst
  have hexp_ne : Complex.exp ((c / 2 : ℂ) + d) ≠ 0 :=
    Complex.exp_ne_zero _
  calc φ 1 = Complex.exp (-(c / 2 : ℂ) - d)
        * (Complex.exp ((c / 2 : ℂ) + d) * φ 1) := by
        rw [← mul_assoc, ← Complex.exp_add]
        simp
    _ = Complex.exp (-(c / 2 : ℂ) - d) * φ 0 := by
        rw [hconst]

/-- Vacuum coordinate of the coherent state:
`(W(α)Ω)₀ = exp(-‖α‖²/2)`. -/
theorem weylDisplacement_vacuum_apply_zero
    (α : ℕ →₀ ℂ) :
    weylDisplacement α complexOccupationVacuum 0
      = Complex.exp (-(weylNormSq α / 2 : ℂ)) := by
  set φ : ℝ → ℂ := fun t =>
    inner ℂ complexOccupationVacuum
      (weylDisplacement (t • α)
        complexOccupationVacuum) with hφ
  have hφ0 : φ 0 = 1 := by
    simp only [hφ, zero_smul, weylDisplacement_zero]
    exact complexInner_vacuum_self
  have hφ_deriv : ∀ t, HasDerivAt φ
      (-(((t * weylNormSq α : ℝ) : ℂ) + 0) * φ t) t := by
    intro t
    have hderiv_vec :=
      hasDerivAt_weylDisplacement_real_smul_core α
        complexVacuumCore t
    have hderiv_inner : HasDerivAt φ
        (inner ℂ complexOccupationVacuum
          (weylDisplacement (t • α)
            ((weylGenerator α complexVacuumCore :
              ComplexCore)
              : ComplexOccupationHilbert))) t := by
      have h := (hasDerivAt_const t
        complexOccupationVacuum).inner ℂ hderiv_vec
      simpa [hφ, complexVacuumCore] using h
    refine hderiv_inner.congr_deriv ?_
    have hadjoint : inner ℂ complexOccupationVacuum
          (weylDisplacement (t • α)
            ((weylGenerator α complexVacuumCore :
              ComplexCore)
              : ComplexOccupationHilbert))
        = inner ℂ
            (weylDisplacement ((-t) • α)
              complexOccupationVacuum)
            ((weylGenerator α complexVacuumCore :
              ComplexCore)
              : ComplexOccupationHilbert) := by
      have h := weylDisplacement_adjoint_inner (-(t • α))
        complexOccupationVacuum
        ((weylGenerator α complexVacuumCore : ComplexCore)
          : ComplexOccupationHilbert)
      rw [neg_neg] at h
      have hneg : -(t • α) = (-t) • α := by
        simp [neg_smul]
      rw [hneg] at h
      exact h.symm
    rw [hadjoint, weylGenerator_vacuumCore]
    set z := weylDisplacement ((-t) • α)
      complexOccupationVacuum with hz
    have hconjφ : (starRingEnd ℂ) (φ (-t)) = φ t := by
      have h := weylDisplacement_adjoint_inner ((-t) • α)
        complexOccupationVacuum
        complexOccupationVacuum
      have hneg : -((-t) • α) = t • α := by
        simp [neg_smul]
      rw [hneg] at h
      have h2 : inner ℂ z complexOccupationVacuum
          = φ t := h
      rw [← inner_conj_symm] at h2
      exact h2
    have hterm : ∀ i : ℕ,
        inner ℂ z
            ((α i • coreCreation i complexVacuumCore :
              ComplexCore)
              : ComplexOccupationHilbert)
          = α i * (-(t : ℂ)
              * (starRingEnd ℂ) (α i) * φ t) := by
      intro i
      rw [Submodule.coe_smul, inner_smul_right,
        coreCreation_coe, ← inner_conj_symm]
      have hadj : inner ℂ
            (complexCreationOperatorAt i
              ⟨complexVacuumCore.1,
                complexFinite_le_fieldDomainAt i
                  complexVacuumCore.2⟩) z
          = inner ℂ complexVacuumCore.1
              (complexAnnihilationOperatorAt i
                ⟨z, weylDisplacement_vacuum_mem_fieldDomainAt
                  ((-t) • α) i⟩) :=
        by simpa using
          complexCreationAt_annihilationAt_inner i
            ⟨complexVacuumCore.1,
              complexFinite_le_fieldDomainAt i
                complexVacuumCore.2⟩
            ⟨z, weylDisplacement_vacuum_mem_fieldDomainAt
              ((-t) • α) i⟩
      rw [hadj]
      have hAz : complexAnnihilationOperatorAt i
            ⟨z, weylDisplacement_vacuum_mem_fieldDomainAt
              ((-t) • α) i⟩
          = (-(t : ℂ) * α i) • z := by
        have h := weylDisplacement_vacuum_annihilation
          ((-t) • α) i
        rw [h]
        congr 1
        simp [Finsupp.smul_apply, smul_eq_mul]
      rw [hAz, inner_smul_right]
      have hφneg : inner ℂ
            (complexVacuumCore : ComplexOccupationHilbert) z
          = φ (-t) := rfl
      rw [hφneg]
      simp only [map_mul, map_neg, Complex.conj_ofReal]
      rw [hconjφ]
    have hsum : inner ℂ z
          ((∑ i ∈ α.support,
              α i • coreCreation i complexVacuumCore :
              ComplexCore)
            : ComplexOccupationHilbert)
        = ∑ i ∈ α.support,
            α i * (-(t : ℂ)
              * (starRingEnd ℂ) (α i) * φ t) := by
      rw [Submodule.coe_sum, inner_sum]
      exact Finset.sum_congr rfl fun i _ => hterm i
    rw [hsum]
    have hnorm : ∑ i ∈ α.support,
          α i * (starRingEnd ℂ) (α i)
        = (weylNormSq α : ℂ) := by
      rw [← weylTestInner_self]
      unfold weylTestInner
      apply Finset.sum_congr rfl
      intro i _
      ring
    calc ∑ i ∈ α.support,
            α i * (-(t : ℂ)
              * (starRingEnd ℂ) (α i) * φ t)
        = -(t : ℂ) * φ t
            * ∑ i ∈ α.support,
                α i * (starRingEnd ℂ) (α i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = -(((t * weylNormSq α : ℝ) : ℂ) + 0)
            * φ t := by
          rw [hnorm]
          push_cast
          ring
  have hφ1 := exp_eq_of_hasDerivAt_eq_neg_linear
    (c := weylNormSq α) (d := 0) hφ_deriv
  rw [hφ0, mul_one] at hφ1
  have hcoord : weylDisplacement α
        complexOccupationVacuum 0 = φ 1 := by
    rw [← inner_vacuum_apply]
    simp [hφ]
  rw [hcoord, hφ1]
  congr 1
  push_cast
  ring

/-! ## Coherent uniqueness and product law on vacuum -/

theorem weylTestInner_conj_symm (α β : ℕ →₀ ℂ) :
    (starRingEnd ℂ) (weylTestInner α β)
      = weylTestInner β α := by
  rw [weylTestInner_eq_sum_of_subset
      (s := α.support ∪ β.support) Finset.subset_union_left,
    weylTestInner_eq_sum_of_subset
      (s := α.support ∪ β.support)
      Finset.subset_union_right, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [map_mul]
  ring

theorem weylNormSq_add (α β : ℕ →₀ ℂ) :
    weylNormSq (α + β)
      = weylNormSq α + weylNormSq β
        + 2 * (weylTestInner α β).re := by
  have h := weylTestInner_self (α + β)
  rw [weylTestInner_add_left, weylTestInner_add_right,
    weylTestInner_add_right, weylTestInner_self,
    weylTestInner_self] at h
  have hconj : weylTestInner β α
      = (starRingEnd ℂ) (weylTestInner α β) :=
    (weylTestInner_conj_symm α β).symm
  rw [hconj] at h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re,
    Complex.conj_re] at hre
  linarith

/-- Coherent eigenvectors are determined by their vacuum
coordinate. -/
theorem coherent_eq_of_apply_zero_eq
    {γ : ℕ →₀ ℂ} {y z : ComplexOccupationHilbert}
    (hy_mem : ∀ i, y ∈ complexFieldDomainAt i)
    (hy : ∀ i, complexAnnihilationOperatorAt i
        ⟨y, hy_mem i⟩ = γ i • y)
    (hz_mem : ∀ i, z ∈ complexFieldDomainAt i)
    (hz : ∀ i, complexAnnihilationOperatorAt i
        ⟨z, hz_mem i⟩ = γ i • z)
    (h0 : y 0 = z 0) : y = z := by
  have key : ∀ n : ℕ, ∀ c : ℕ →₀ ℕ,
      totalOcc c = n → y c = z c := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro c hc
      by_cases hn : n = 0
      · subst hn
        have hc0 : c = 0 := by
          ext i
          have hle := apply_le_totalOcc c i
          simp [hc] at hle
          omega
        subst hc0
        exact h0
      · obtain ⟨i, hi⟩ : ∃ i, 0 < c i := by
          by_contra hcon
          push_neg at hcon
          have hc0 : c = 0 := by
            ext i
            simp [Nat.eq_zero_of_le_zero (hcon i)]
          subst hc0
          simp [totalOcc_zero] at hc
          exact hn hc.symm
        have hlower : totalOcc (lowerAt i c) < n := by
          have h := totalOcc_raiseAt i (lowerAt i c)
          rw [raiseAt_lowerAt (Nat.pos_iff_ne_zero.mp hi)]
            at h
          omega
        have hrec_y : (Real.sqrt (c i : ℝ) : ℂ) * y c
            = γ i * y (lowerAt i c) := by
          have h := congrArg
            (fun v : ComplexOccupationHilbert =>
              v (lowerAt i c)) (hy i)
          rw [complexAnnihilationOperatorAt_apply_apply,
            complexAnnihilationFormulaAt,
            raiseAt_lowerAt (Nat.pos_iff_ne_zero.mp hi)]
            at h
          simp only [lp.coeFn_smul, Pi.smul_apply,
            smul_eq_mul] at h
          rw [lowerAt_apply_self] at h
          have hcast : ((c i - 1 : ℕ) : ℝ) + 1
              = (c i : ℝ) := by
            rw [Nat.cast_sub hi]
            push_cast
            ring
          rw [hcast] at h
          exact h
        have hrec_z : (Real.sqrt (c i : ℝ) : ℂ) * z c
            = γ i * z (lowerAt i c) := by
          have h := congrArg
            (fun v : ComplexOccupationHilbert =>
              v (lowerAt i c)) (hz i)
          rw [complexAnnihilationOperatorAt_apply_apply,
            complexAnnihilationFormulaAt,
            raiseAt_lowerAt (Nat.pos_iff_ne_zero.mp hi)]
            at h
          simp only [lp.coeFn_smul, Pi.smul_apply,
            smul_eq_mul] at h
          rw [lowerAt_apply_self] at h
          have hcast : ((c i - 1 : ℕ) : ℝ) + 1
              = (c i : ℝ) := by
            rw [Nat.cast_sub hi]
            push_cast
            ring
          rw [hcast] at h
          exact h
        have hsqrt_ne : (Real.sqrt (c i : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr
            (Real.sqrt_pos.mpr
              (Nat.cast_pos.mpr hi)).ne'
        apply mul_left_cancel₀ hsqrt_ne
        rw [hrec_y, hrec_z,
          ih (totalOcc (lowerAt i c)) hlower
            (lowerAt i c) rfl]
  ext c
  exact key (totalOcc c) c rfl

set_option maxHeartbeats 800000 in
/-- Weyl product law on the vacuum, with phase
`exp(-i Im⟨α,β⟩)`. -/
theorem weylDisplacement_mul_vacuum (α β : ℕ →₀ ℂ) :
    weylDisplacement α
        (weylDisplacement β complexOccupationVacuum)
      = Complex.exp
            (-Complex.I * (weylTestInner α β).im)
          • weylDisplacement (α + β)
              complexOccupationVacuum := by
  set phase : ℂ := Complex.exp
    (-Complex.I * (weylTestInner α β).im) with hphase
  have hcoh_left_mem : ∀ i,
      weylDisplacement α
          (weylDisplacement β complexOccupationVacuum)
        ∈ complexFieldDomainAt i :=
    fun i => weylDisplacement_mem_fieldDomainAt_of_mem
      α i _ (weylDisplacement_vacuum_mem_fieldDomainAt β i)
  have hcoh_left : ∀ i,
      complexAnnihilationOperatorAt i
          ⟨weylDisplacement α
              (weylDisplacement β
                complexOccupationVacuum),
            hcoh_left_mem i⟩
        = (α + β) i • weylDisplacement α
            (weylDisplacement β
              complexOccupationVacuum) := by
    intro i
    rw [weylDisplacement_annihilation α i _
      (weylDisplacement_vacuum_mem_fieldDomainAt β i),
      weylDisplacement_vacuum_annihilation]
    simp only [Finsupp.add_apply]
    rw [← add_smul, map_smul]
    congr 1
    ring
  have hcoh_right_mem : ∀ i,
      phase • weylDisplacement (α + β)
          complexOccupationVacuum
        ∈ complexFieldDomainAt i :=
    fun i => Submodule.smul_mem _ _
      (weylDisplacement_vacuum_mem_fieldDomainAt
        (α + β) i)
  have hcoh_right : ∀ i,
      complexAnnihilationOperatorAt i
          ⟨phase • weylDisplacement (α + β)
              complexOccupationVacuum,
            hcoh_right_mem i⟩
        = (α + β) i • (phase
            • weylDisplacement (α + β)
                complexOccupationVacuum) := by
    intro i
    have hsmul : (⟨phase • weylDisplacement (α + β)
            complexOccupationVacuum,
          hcoh_right_mem i⟩ : complexFieldDomainAt i)
        = phase • ⟨weylDisplacement (α + β)
            complexOccupationVacuum,
          weylDisplacement_vacuum_mem_fieldDomainAt
            (α + β) i⟩ := rfl
    rw [hsmul]
    have hmap := map_smul
      (complexAnnihilationOperatorAt i).toFun phase
      ⟨weylDisplacement (α + β)
          complexOccupationVacuum,
        weylDisplacement_vacuum_mem_fieldDomainAt
          (α + β) i⟩
    change (complexAnnihilationOperatorAt i).toFun
        (phase • ⟨weylDisplacement (α + β)
            complexOccupationVacuum,
          weylDisplacement_vacuum_mem_fieldDomainAt
            (α + β) i⟩) = _
    rw [hmap]
    have hvac := weylDisplacement_vacuum_annihilation
      (α + β) i
    change phase • complexAnnihilationOperatorAt i
        ⟨weylDisplacement (α + β)
            complexOccupationVacuum,
          weylDisplacement_vacuum_mem_fieldDomainAt
            (α + β) i⟩ = _
    rw [hvac, smul_smul, smul_smul]
    congr 1
    ring
  apply coherent_eq_of_apply_zero_eq
    hcoh_left_mem hcoh_left hcoh_right_mem hcoh_right
  -- Vacuum coordinates via the scalar ODE.
  set φ : ℝ → ℂ := fun t =>
    inner ℂ complexOccupationVacuum
      (weylDisplacement (t • α)
        (weylDisplacement β
          complexOccupationVacuum)) with hφ
  have hφ0 : φ 0
      = Complex.exp (-(weylNormSq β / 2 : ℂ)) := by
    simp only [hφ, zero_smul, weylDisplacement_zero]
    rw [inner_vacuum_apply,
      weylDisplacement_vacuum_apply_zero]
  have hφ_deriv : ∀ t, HasDerivAt φ
      (-(((t * weylNormSq α : ℝ) : ℂ)
          + weylTestInner α β) * φ t) t := by
    intro t
    set ψ : ℝ → ℂ := fun t =>
      inner ℂ
        (weylDisplacement ((-t) • α)
          complexOccupationVacuum)
        (weylDisplacement β
          complexOccupationVacuum) with hψ
    have hψ_eq_φ : ψ = φ := by
      funext s
      have h := weylDisplacement_adjoint_inner
        ((-s) • α) complexOccupationVacuum
        (weylDisplacement β complexOccupationVacuum)
      have hneg : -((-s) • α) = s • α := by
        simp [neg_smul]
      rw [hneg] at h
      exact h
    have hderiv_vec :
        HasDerivAt
          (fun s => weylDisplacement ((-s) • α)
            complexOccupationVacuum)
          (weylDisplacement ((-t) • α)
            ((weylGenerator (-α) complexVacuumCore :
              ComplexCore)
              : ComplexOccupationHilbert)) t := by
      have h := hasDerivAt_weylDisplacement_real_smul_core
        (-α) complexVacuumCore t
      simpa only [neg_smul, smul_neg, complexVacuumCore]
        using h
    have hderiv_inner : HasDerivAt ψ
        (inner ℂ
          (weylDisplacement ((-t) • α)
            ((weylGenerator (-α) complexVacuumCore :
              ComplexCore)
              : ComplexOccupationHilbert))
          (weylDisplacement β
            complexOccupationVacuum)) t := by
      have h := hderiv_vec.inner ℂ
        (hasDerivAt_const t
          (weylDisplacement β
            complexOccupationVacuum))
      simpa [hψ] using h
    rw [← hψ_eq_φ]
    refine hderiv_inner.congr_deriv ?_
    have hgen_neg : weylGenerator (-α) complexVacuumCore
        = -weylGenerator α complexVacuumCore :=
      weylGenerator_neg α complexVacuumCore
    rw [hgen_neg]
    simp only [Submodule.coe_neg, map_neg,
      inner_neg_left]
    have hadjoint : inner ℂ
          (weylDisplacement ((-t) • α)
            ((weylGenerator α complexVacuumCore :
              ComplexCore)
              : ComplexOccupationHilbert))
          (weylDisplacement β
            complexOccupationVacuum)
        = inner ℂ
            ((weylGenerator α complexVacuumCore :
              ComplexCore)
              : ComplexOccupationHilbert)
            (weylDisplacement (t • α)
              (weylDisplacement β
                complexOccupationVacuum)) := by
      have h := weylDisplacement_adjoint_inner
        ((-t) • α)
        ((weylGenerator α complexVacuumCore : ComplexCore)
          : ComplexOccupationHilbert)
        (weylDisplacement β complexOccupationVacuum)
      have hneg : -((-t) • α) = t • α := by
        simp [neg_smul]
      rw [hneg] at h
      exact h
    rw [hadjoint, weylGenerator_vacuumCore]
    set z := weylDisplacement (t • α)
      (weylDisplacement β
        complexOccupationVacuum) with hz
    have hAz : ∀ i : ℕ,
        complexAnnihilationOperatorAt i
            ⟨z, weylDisplacement_mem_fieldDomainAt_of_mem
              (t • α) i _
              (weylDisplacement_vacuum_mem_fieldDomainAt
                β i)⟩
          = (β i + (t : ℂ) * α i) • z := by
      intro i
      rw [weylDisplacement_annihilation (t • α) i _
        (weylDisplacement_vacuum_mem_fieldDomainAt β i),
        weylDisplacement_vacuum_annihilation]
      simp only [Finsupp.smul_apply, smul_eq_mul]
      rw [← add_smul, map_smul]
      congr 1
    have hterm : ∀ i : ℕ,
        inner ℂ
            ((α i • coreCreation i complexVacuumCore :
              ComplexCore)
              : ComplexOccupationHilbert) z
          = (starRingEnd ℂ) (α i)
              * ((β i + (t : ℂ) * α i) * φ t) := by
      intro i
      rw [Submodule.coe_smul, inner_smul_left,
        coreCreation_coe]
      have hadj : inner ℂ
            (complexCreationOperatorAt i
              ⟨complexVacuumCore.1,
                complexFinite_le_fieldDomainAt i
                  complexVacuumCore.2⟩) z
          = inner ℂ complexVacuumCore.1
              (complexAnnihilationOperatorAt i
                ⟨z, weylDisplacement_mem_fieldDomainAt_of_mem
                  (t • α) i _
                  (weylDisplacement_vacuum_mem_fieldDomainAt
                    β i)⟩) := by
        simpa using
          complexCreationAt_annihilationAt_inner i
            ⟨complexVacuumCore.1,
              complexFinite_le_fieldDomainAt i
                complexVacuumCore.2⟩
            ⟨z, weylDisplacement_mem_fieldDomainAt_of_mem
              (t • α) i _
              (weylDisplacement_vacuum_mem_fieldDomainAt
                β i)⟩
      rw [hadj, hAz i, inner_smul_right]
      rfl
    have hsum : inner ℂ
          ((∑ i ∈ α.support,
              α i • coreCreation i complexVacuumCore :
              ComplexCore)
            : ComplexOccupationHilbert) z
        = ∑ i ∈ α.support,
            (starRingEnd ℂ) (α i)
              * ((β i + (t : ℂ) * α i) * φ t) := by
      rw [Submodule.coe_sum, sum_inner]
      exact Finset.sum_congr rfl fun i _ => hterm i
    rw [hsum]
    have hinner_sum : ∑ i ∈ α.support,
          (starRingEnd ℂ) (α i) * β i
        = weylTestInner α β := rfl
    have hnorm_sum : ∑ i ∈ α.support,
          (starRingEnd ℂ) (α i) * α i
        = (weylNormSq α : ℂ) := by
      rw [← weylTestInner_self]
      rfl
    rw [hψ_eq_φ]
    calc -(∑ i ∈ α.support,
            (starRingEnd ℂ) (α i)
              * ((β i + (t : ℂ) * α i) * φ t))
        = -(((∑ i ∈ α.support,
              (starRingEnd ℂ) (α i) * β i)
            + (t : ℂ) * ∑ i ∈ α.support,
                (starRingEnd ℂ) (α i) * α i) * φ t) := by
          congr 1
          rw [add_mul, Finset.sum_mul, Finset.mul_sum,
            Finset.sum_mul, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = -(((t * weylNormSq α : ℝ) : ℂ)
            + weylTestInner α β) * φ t := by
          rw [hinner_sum, hnorm_sum]
          push_cast
          ring
  have hφ1 := exp_eq_of_hasDerivAt_eq_neg_linear
    (c := weylNormSq α) (d := weylTestInner α β) hφ_deriv
  rw [hφ0] at hφ1
  have hleft_coord : weylDisplacement α
        (weylDisplacement β
          complexOccupationVacuum) 0 = φ 1 := by
    rw [← inner_vacuum_apply]
    simp [hφ]
  have hright_coord : (phase • weylDisplacement (α + β)
        complexOccupationVacuum) 0
      = phase * Complex.exp
          (-(weylNormSq (α + β) / 2 : ℂ)) := by
    simp [weylDisplacement_vacuum_apply_zero]
  rw [hleft_coord, hright_coord, hφ1, hphase,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [weylNormSq_add]
  apply Complex.ext <;> simp <;> ring

/-! ## Product law on the whole space, unitarity -/

/-- Rearranged creation conjugation:
`W(α)(aᵢ†w) = aᵢ†(W(α)w) - conj(αᵢ) W(α)w`. -/
theorem weylDisplacement_creation_apply
    (α : ℕ →₀ ℂ) (i : ℕ) (w : ComplexOccupationHilbert)
    (hw : w ∈ complexFieldDomainAt i) :
    weylDisplacement α
        (complexCreationOperatorAt i ⟨w, hw⟩)
      = complexCreationOperatorAt i
          ⟨weylDisplacement α w,
            weylDisplacement_mem_fieldDomainAt_of_mem
              α i w hw⟩
        - (starRingEnd ℂ) (α i)
            • weylDisplacement α w := by
  have h := weylDisplacement_creation α i w hw
  rw [map_add, map_smul] at h
  rw [h]
  module

theorem weylDisplacement_mul_single (α β : ℕ →₀ ℂ)
    (c : ℕ →₀ ℕ) :
    weylDisplacement α
        (weylDisplacement β (lp.single 2 c 1))
      = Complex.exp
            (-Complex.I * (weylTestInner α β).im)
          • weylDisplacement (α + β)
              (lp.single 2 c 1) := by
  set phase : ℂ := Complex.exp
    (-Complex.I * (weylTestInner α β).im) with hphase
  have key : ∀ n : ℕ, ∀ c : ℕ →₀ ℕ,
      totalOcc c = n →
      weylDisplacement α
          (weylDisplacement β (lp.single 2 c 1))
        = phase • weylDisplacement (α + β)
            (lp.single 2 c 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro c hc
      by_cases hn : n = 0
      · subst hn
        have hc0 : c = 0 := by
          ext i
          have hle := apply_le_totalOcc c i
          simp [hc] at hle
          omega
        subst hc0
        have h := weylDisplacement_mul_vacuum α β
        simpa [complexOccupationVacuum, hphase] using h
      · obtain ⟨i, hi⟩ : ∃ i, 0 < c i := by
          by_contra hcon
          push_neg at hcon
          have hc0 : c = 0 := by
            ext i
            simp [Nat.eq_zero_of_le_zero (hcon i)]
          subst hc0
          simp [totalOcc_zero] at hc
          exact hn hc.symm
        set d := lowerAt i c with hd
        have hc_raise : raiseAt i d = c :=
          raiseAt_lowerAt (Nat.pos_iff_ne_zero.mp hi)
        have hd_total : totalOcc d < n := by
          have h := totalOcc_raiseAt i d
          rw [hc_raise] at h
          omega
        have hih := ih (totalOcc d) hd_total d rfl
        set s : ℂ := (Real.sqrt ((d i : ℝ) + 1) : ℂ)
          with hs
        have hs_ne : s ≠ 0 :=
          Complex.ofReal_ne_zero.mpr
            (Real.sqrt_pos.mpr (by positivity)).ne'
        have hsingle : lp.single 2 c 1
            = s⁻¹ • complexCreationOperatorAt i
                ⟨lp.single 2 d 1,
                  complexSingle_mem_fieldDomainAt i d 1⟩ := by
          rw [complexCreationOperatorAt_single, hc_raise,
            smul_smul]
          rw [← hs, inv_mul_cancel₀ hs_ne, one_smul]
        have hC_phase : complexCreationOperatorAt i
              ⟨phase • weylDisplacement (α + β)
                  (lp.single 2 d 1),
                Submodule.smul_mem _ _
                  (weylDisplacement_mem_fieldDomainAt_of_mem
                    (α + β) i _
                    (complexSingle_mem_fieldDomainAt
                      i d 1))⟩
            = phase • complexCreationOperatorAt i
                ⟨weylDisplacement (α + β)
                    (lp.single 2 d 1),
                  weylDisplacement_mem_fieldDomainAt_of_mem
                    (α + β) i _
                    (complexSingle_mem_fieldDomainAt
                      i d 1)⟩ := by
          have hmap := map_smul
            (complexCreationOperatorAt i).toFun phase
            ⟨weylDisplacement (α + β)
                (lp.single 2 d 1),
              weylDisplacement_mem_fieldDomainAt_of_mem
                (α + β) i _
                (complexSingle_mem_fieldDomainAt i d 1)⟩
          exact hmap
        calc weylDisplacement α
              (weylDisplacement β (lp.single 2 c 1))
            = s⁻¹ • weylDisplacement α
                (complexCreationOperatorAt i
                  ⟨weylDisplacement β (lp.single 2 d 1),
                    weylDisplacement_mem_fieldDomainAt_of_mem
                      β i _
                      (complexSingle_mem_fieldDomainAt
                        i d 1)⟩
                  - (starRingEnd ℂ) (β i)
                      • weylDisplacement β
                          (lp.single 2 d 1)) := by
              rw [hsingle, map_smul, map_smul,
                weylDisplacement_creation_apply β i _
                  (complexSingle_mem_fieldDomainAt i d 1)]
          _ = s⁻¹ • (complexCreationOperatorAt i
                  ⟨phase • weylDisplacement (α + β)
                      (lp.single 2 d 1),
                    Submodule.smul_mem _ _
                      (weylDisplacement_mem_fieldDomainAt_of_mem
                        (α + β) i _
                        (complexSingle_mem_fieldDomainAt
                          i d 1))⟩
                - ((starRingEnd ℂ) (α i)
                    + (starRingEnd ℂ) (β i))
                    • (phase • weylDisplacement (α + β)
                        (lp.single 2 d 1))) := by
              congr 1
              rw [map_sub, map_smul,
                weylDisplacement_creation_apply α i _
                  (weylDisplacement_mem_fieldDomainAt_of_mem
                    β i _
                    (complexSingle_mem_fieldDomainAt
                      i d 1))]
              have hsubtype :
                  (⟨weylDisplacement α
                      (weylDisplacement β
                        (lp.single 2 d 1)),
                    weylDisplacement_mem_fieldDomainAt_of_mem
                      α i _
                      (weylDisplacement_mem_fieldDomainAt_of_mem
                        β i _
                        (complexSingle_mem_fieldDomainAt
                          i d 1))⟩ :
                    complexFieldDomainAt i)
                  = ⟨phase • weylDisplacement (α + β)
                        (lp.single 2 d 1),
                      Submodule.smul_mem _ _
                        (weylDisplacement_mem_fieldDomainAt_of_mem
                          (α + β) i _
                          (complexSingle_mem_fieldDomainAt
                            i d 1))⟩ :=
                Subtype.ext hih
              rw [hsubtype, hih]
              module
          _ = phase • weylDisplacement (α + β)
                (lp.single 2 c 1) := by
              rw [hsingle, map_smul,
                weylDisplacement_creation_apply (α + β) i _
                  (complexSingle_mem_fieldDomainAt i d 1),
                hC_phase]
              simp only [Finsupp.add_apply, map_add]
              module
  exact key (totalOcc c) c rfl

theorem core_eq_sum_single (x : ComplexCore) :
    x.1 = ∑ c ∈ x.2.toFinset,
      (x.1 c) • lp.single 2 c 1 := by
  ext d
  simp only [lp.coeFn_sum, Finset.sum_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lp.single_apply]
  by_cases hd : x.1 d = 0
  · rw [hd]
    symm
    apply Finset.sum_eq_zero
    intro c _
    by_cases hcd : c = d
    · subst hcd
      rw [hd, zero_mul]
    · simp [hcd]
  · have hd_mem : d ∈ x.2.toFinset :=
      x.2.mem_toFinset.mpr hd
    rw [Finset.sum_eq_single d]
    · simp
    · intro c _ hcd
      simp [hcd]
    · intro hcon
      exact absurd hd_mem hcon

theorem weylDisplacement_mul_core (α β : ℕ →₀ ℂ)
    (x : ComplexCore) :
    weylDisplacement α (weylDisplacement β x.1)
      = Complex.exp
            (-Complex.I * (weylTestInner α β).im)
          • weylDisplacement (α + β) x.1 := by
  conv_lhs => rw [core_eq_sum_single x]
  conv_rhs => rw [core_eq_sum_single x]
  simp only [map_sum, map_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [weylDisplacement_mul_single, smul_smul,
    smul_smul]
  congr 1
  ring

/-- **Weyl product law** on the whole space:
`W(α) W(β) = exp(-i Im⟨α,β⟩) • W(α + β)`. -/
theorem weylDisplacement_mul (α β : ℕ →₀ ℂ)
    (u : ComplexOccupationHilbert) :
    weylDisplacement α (weylDisplacement β u)
      = Complex.exp
            (-Complex.I * (weylTestInner α β).im)
          • weylDisplacement (α + β) u := by
  have hdense : DenseRange
      (complexFiniteSupportDomain.subtype :
        ComplexCore → ComplexOccupationHilbert) := by
    rw [DenseRange, Submodule.coe_subtype,
      Subtype.range_coe_subtype]
    exact complexFiniteSupportDomain_dense
  have heq := hdense.equalizer
    (g := fun u => weylDisplacement α
      (weylDisplacement β u))
    (h := fun u => Complex.exp
        (-Complex.I * (weylTestInner α β).im)
      • weylDisplacement (α + β) u)
    (by fun_prop)
    (by fun_prop)
    (by
      funext x
      simp only [Function.comp_apply,
        Submodule.coe_subtype]
      exact weylDisplacement_mul_core α β x)
  exact congrFun heq u

theorem weylDisplacement_inv_apply (α : ℕ →₀ ℂ)
    (u : ComplexOccupationHilbert) :
    weylDisplacement α (weylDisplacement (-α) u) = u := by
  rw [weylDisplacement_mul, weylTestInner_neg_right,
    weylTestInner_self]
  simp [weylDisplacement_zero]

theorem weylDisplacement_inv_apply' (α : ℕ →₀ ℂ)
    (u : ComplexOccupationHilbert) :
    weylDisplacement (-α) (weylDisplacement α u) = u := by
  have h := weylDisplacement_inv_apply (-α) u
  rwa [neg_neg] at h

theorem weylDisplacement_surjective (α : ℕ →₀ ℂ) :
    Function.Surjective (weylDisplacement α) :=
  fun u => ⟨weylDisplacement (-α) u,
    weylDisplacement_inv_apply α u⟩

/-- Displacement as a continuous linear map. -/
noncomputable def weylDisplacementCLM (α : ℕ →₀ ℂ) :
    ComplexOccupationHilbert →L[ℂ]
      ComplexOccupationHilbert :=
  (weylDisplacement α).toContinuousLinearMap

theorem weylDisplacementCLM_apply (α : ℕ →₀ ℂ)
    (u : ComplexOccupationHilbert) :
    weylDisplacementCLM α u = weylDisplacement α u :=
  rfl

theorem weylDisplacementCLM_adjoint (α : ℕ →₀ ℂ) :
    ContinuousLinearMap.adjoint (weylDisplacementCLM α)
      = weylDisplacementCLM (-α) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left,
    weylDisplacementCLM_apply, weylDisplacementCLM_apply]
  have h := weylDisplacement_adjoint_inner (-α) u v
  rw [neg_neg] at h
  exact h.symm

/-- Displacement is a unitary operator. -/
theorem weylDisplacementCLM_mem_unitary (α : ℕ →₀ ℂ) :
    weylDisplacementCLM α
      ∈ unitary (ComplexOccupationHilbert →L[ℂ]
          ComplexOccupationHilbert) := by
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint,
    weylDisplacementCLM_adjoint]
  constructor
  · apply ContinuousLinearMap.ext
    intro u
    simp only [ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.one_apply,
      weylDisplacementCLM_apply]
    exact weylDisplacement_inv_apply' α u
  · apply ContinuousLinearMap.ext
    intro u
    simp only [ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.one_apply,
      weylDisplacementCLM_apply]
    exact weylDisplacement_inv_apply α u

/-! ## Field and momentum Weyl unitaries -/

/-- Complexification of a finite-support real test
sequence. -/
noncomputable def complexOfRealTest (f : ℕ →₀ ℝ) :
    ℕ →₀ ℂ :=
  f.mapRange (fun r : ℝ => (r : ℂ)) (by simp)

theorem complexOfRealTest_apply (f : ℕ →₀ ℝ) (i : ℕ) :
    complexOfRealTest f i = (f i : ℂ) := by
  simp [complexOfRealTest]

theorem complexOfRealTest_support_subset (f : ℕ →₀ ℝ) :
    (complexOfRealTest f).support ⊆ f.support := by
  intro i hi
  rw [Finsupp.mem_support_iff, complexOfRealTest_apply]
    at hi
  rw [Finsupp.mem_support_iff]
  exact fun h => hi (by simp [h])

theorem complexOfRealTest_add (f g : ℕ →₀ ℝ) :
    complexOfRealTest (f + g)
      = complexOfRealTest f + complexOfRealTest g := by
  ext i
  simp [complexOfRealTest_apply]

theorem complexOfRealTest_real_smul (t : ℝ)
    (f : ℕ →₀ ℝ) :
    complexOfRealTest (t • f)
      = t • complexOfRealTest f := by
  ext i
  simp [complexOfRealTest_apply, Finsupp.smul_apply,
    smul_eq_mul]

theorem weylTestInner_complexOfRealTest (f g : ℕ →₀ ℝ) :
    weylTestInner (complexOfRealTest f)
        (complexOfRealTest g)
      = (testInner f g : ℂ) := by
  rw [weylTestInner_eq_sum_of_subset
    (complexOfRealTest_support_subset f)]
  unfold testInner
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [complexOfRealTest_apply]

theorem weylTestInner_smul_left (c : ℂ) (α β : ℕ →₀ ℂ) :
    weylTestInner (c • α) β
      = (starRingEnd ℂ) c * weylTestInner α β := by
  rw [weylTestInner_eq_sum_of_subset
      (s := α.support) Finsupp.support_smul]
  unfold weylTestInner
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Finsupp.smul_apply, smul_eq_mul, map_mul]
  ring

theorem weylTestInner_smul_right (c : ℂ) (α β : ℕ →₀ ℂ) :
    weylTestInner α (c • β) = c * weylTestInner α β := by
  unfold weylTestInner
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Finsupp.smul_apply, smul_eq_mul]
  ring

/-- Field Weyl unitary `U(f) = W(i f)`. -/
noncomputable def weylFieldUnitary (f : ℕ →₀ ℝ) :
    ComplexOccupationHilbert →L[ℂ]
      ComplexOccupationHilbert :=
  weylDisplacementCLM (Complex.I • complexOfRealTest f)

/-- Momentum Weyl unitary `V(g) = W(-g/2)` in the
ledger-364 normalization `π = (a - a†)/(2i)`. -/
noncomputable def weylMomentumUnitary (g : ℕ →₀ ℝ) :
    ComplexOccupationHilbert →L[ℂ]
      ComplexOccupationHilbert :=
  weylDisplacementCLM ((-1 / 2 : ℝ) • complexOfRealTest g)

theorem weylFieldUnitary_apply (f : ℕ →₀ ℝ)
    (u : ComplexOccupationHilbert) :
    weylFieldUnitary f u
      = weylDisplacement (Complex.I • complexOfRealTest f)
          u :=
  rfl

theorem weylMomentumUnitary_apply (g : ℕ →₀ ℝ)
    (u : ComplexOccupationHilbert) :
    weylMomentumUnitary g u
      = weylDisplacement
          ((-1 / 2 : ℝ) • complexOfRealTest g) u :=
  rfl

theorem weylFieldUnitary_mem_unitary (f : ℕ →₀ ℝ) :
    weylFieldUnitary f
      ∈ unitary (ComplexOccupationHilbert →L[ℂ]
          ComplexOccupationHilbert) :=
  weylDisplacementCLM_mem_unitary _

theorem weylMomentumUnitary_mem_unitary (g : ℕ →₀ ℝ) :
    weylMomentumUnitary g
      ∈ unitary (ComplexOccupationHilbert →L[ℂ]
          ComplexOccupationHilbert) :=
  weylDisplacementCLM_mem_unitary _

theorem weylFieldUnitary_add_apply (f g : ℕ →₀ ℝ)
    (u : ComplexOccupationHilbert) :
    weylFieldUnitary (f + g) u
      = weylFieldUnitary f (weylFieldUnitary g u) := by
  rw [weylFieldUnitary_apply, weylFieldUnitary_apply,
    weylFieldUnitary_apply, weylDisplacement_mul]
  have hinner : weylTestInner
        (Complex.I • complexOfRealTest f)
        (Complex.I • complexOfRealTest g)
      = (testInner f g : ℂ) := by
    rw [weylTestInner_smul_left, weylTestInner_smul_right,
      weylTestInner_complexOfRealTest]
    simp only [Complex.conj_I]
    linear_combination
      -(testInner f g : ℂ) * Complex.I_mul_I
  rw [hinner]
  simp
  congr 2
  rw [complexOfRealTest_add, smul_add]

theorem weylMomentumUnitary_add_apply (f g : ℕ →₀ ℝ)
    (u : ComplexOccupationHilbert) :
    weylMomentumUnitary (f + g) u
      = weylMomentumUnitary f (weylMomentumUnitary g u) := by
  rw [weylMomentumUnitary_apply,
    weylMomentumUnitary_apply, weylMomentumUnitary_apply,
    weylDisplacement_mul]
  have hsmul : ∀ h : ℕ →₀ ℝ,
      (-1 / 2 : ℝ) • complexOfRealTest h
        = ((-1 / 2 : ℝ) : ℂ) • complexOfRealTest h := by
    intro h
    ext i
    simp [Finsupp.smul_apply, smul_eq_mul]
  have hinner : weylTestInner
        ((-1 / 2 : ℝ) • complexOfRealTest f)
        ((-1 / 2 : ℝ) • complexOfRealTest g)
      = ((testInner f g / 4 : ℝ) : ℂ) := by
    rw [hsmul f, hsmul g, weylTestInner_smul_left,
      weylTestInner_smul_right, weylTestInner_complexOfRealTest]
    push_cast
    simp only [map_div₀, Complex.conj_ofReal, map_neg,
      map_one, map_ofNat]
    ring
  rw [hinner]
  simp
  congr 2
  rw [complexOfRealTest_add, smul_add]

/-- **Weyl relation**:
`U(f) V(g) = exp(-i⟨f,g⟩) • V(g) U(f)`. -/
theorem weyl_relation (f g : ℕ →₀ ℝ)
    (u : ComplexOccupationHilbert) :
    weylFieldUnitary f (weylMomentumUnitary g u)
      = Complex.exp (-Complex.I * (testInner f g : ℂ))
          • weylMomentumUnitary g
              (weylFieldUnitary f u) := by
  have hsmul : (-1 / 2 : ℝ) • complexOfRealTest g
      = ((-1 / 2 : ℝ) : ℂ) • complexOfRealTest g := by
    ext i
    simp [Finsupp.smul_apply, smul_eq_mul]
  have hinner1 : weylTestInner
        (Complex.I • complexOfRealTest f)
        ((-1 / 2 : ℝ) • complexOfRealTest g)
      = Complex.I / 2 * (testInner f g : ℂ) := by
    rw [hsmul, weylTestInner_smul_left, weylTestInner_smul_right,
      weylTestInner_complexOfRealTest]
    apply Complex.ext <;> simp <;> ring
  have hinner2 : weylTestInner
        ((-1 / 2 : ℝ) • complexOfRealTest g)
        (Complex.I • complexOfRealTest f)
      = -(Complex.I / 2) * (testInner f g : ℂ) := by
    rw [hsmul, weylTestInner_smul_left, weylTestInner_smul_right,
      weylTestInner_complexOfRealTest, testInner_comm g f]
    simp only [map_div₀, Complex.conj_ofReal, map_neg,
      map_one, map_ofNat]
    push_cast
    ring
  rw [weylFieldUnitary_apply, weylMomentumUnitary_apply,
    weylDisplacement_mul, hinner1,
    weylMomentumUnitary_apply, weylFieldUnitary_apply,
    weylDisplacement_mul, hinner2]
  have him1 : (Complex.I / 2
        * (testInner f g : ℂ)).im
      = testInner f g / 2 := by
    simp [Complex.div_re, Complex.div_im]
    ring
  have him2 : (-(Complex.I / 2)
        * (testInner f g : ℂ)).im
      = -(testInner f g / 2) := by
    simp [Complex.div_re, Complex.div_im]
    ring
  rw [him1, him2, smul_smul, ← Complex.exp_add]
  congr 2
  · push_cast
    ring
  · rw [add_comm]

/-! ## Generator identification and strong continuity -/

theorem weylGenerator_field_core (f : ℕ →₀ ℝ)
    (x : ComplexCore) :
    ((weylGenerator (Complex.I • complexOfRealTest f) x :
      ComplexCore) : ComplexOccupationHilbert)
      = Complex.I • complexSmearedField f
          ⟨x.1, complexFinite_le_smearedDomain f x.2⟩ := by
  rw [complexSmearedField_eq_add,
    complexSmearedCreation_eq_sum_attach,
    complexSmearedAnnihilation_eq_sum_attach,
    ← Finset.sum_add_distrib, Finset.smul_sum,
    weylGenerator_apply_eq_sum_of_subset
      (s := f.support)
      (Finset.Subset.trans Finsupp.support_smul
        (complexOfRealTest_support_subset f)),
    Submodule.coe_sum, ← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Submodule.coe_sub, Submodule.coe_smul,
    coreCreation_coe, coreAnnihilation_coe,
    Finsupp.smul_apply, complexOfRealTest_apply,
    smul_eq_mul, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  module

theorem weylGenerator_momentum_core (g : ℕ →₀ ℝ)
    (x : ComplexCore) :
    ((weylGenerator ((-1 / 2 : ℝ)
        • complexOfRealTest g) x :
      ComplexCore) : ComplexOccupationHilbert)
      = Complex.I • complexSmearedMomentum g
          ⟨x.1, complexFinite_le_smearedDomain g x.2⟩ := by
  rw [complexSmearedMomentum_eq,
    complexSmearedCreation_eq_sum_attach,
    complexSmearedAnnihilation_eq_sum_attach,
    ← Finset.sum_sub_distrib, smul_smul, Finset.smul_sum,
    weylGenerator_apply_eq_sum_of_subset
      (s := g.support)
      (Finset.Subset.trans Finsupp.support_smul
        (complexOfRealTest_support_subset g)),
    Submodule.coe_sum, ← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Submodule.coe_sub, Submodule.coe_smul,
    coreCreation_coe, coreAnnihilation_coe,
    Finsupp.smul_apply, complexOfRealTest_apply,
    smul_eq_mul, map_mul, Complex.conj_ofReal]
  have hI : Complex.I * (-Complex.I / 2) = 1 / 2 := by
    have h : Complex.I * (-Complex.I / 2)
        = -(Complex.I * Complex.I) / 2 := by ring
    rw [h, Complex.I_mul_I]
    norm_num
  rw [hI]
  push_cast
  simp only [Complex.real_smul, smul_eq_mul, map_mul,
    Complex.conj_ofReal, map_neg, map_div₀, map_one,
    map_ofNat]
  module

/-- Generator identification, field:
`(d/dt)|₀ U(tf)x = i φ(f)x` on the core. -/
theorem hasDerivAt_weylFieldUnitary_zero_core
    (f : ℕ →₀ ℝ) (x : ComplexCore) :
    HasDerivAt
      (fun t : ℝ => weylFieldUnitary (t • f) x.1)
      (Complex.I • complexSmearedField f
        ⟨x.1, complexFinite_le_smearedDomain f x.2⟩) 0 := by
  have h := hasDerivAt_weylDisplacement_real_smul_core
    (Complex.I • complexOfRealTest f) x 0
  have hfun : (fun t : ℝ =>
        weylFieldUnitary (t • f) x.1)
      = fun t : ℝ => weylDisplacement
          (t • (Complex.I • complexOfRealTest f)) x.1 := by
    funext t
    rw [weylFieldUnitary_apply,
      complexOfRealTest_real_smul]
    congr 2
    ext i
    simp [Finsupp.smul_apply, smul_eq_mul]
    ring
  rw [hfun]
  refine h.congr_deriv ?_
  simp only [zero_smul, weylDisplacement_zero]
  exact weylGenerator_field_core f x

/-- Generator identification, momentum:
`(d/dt)|₀ V(tg)x = i π(g)x` on the core. -/
theorem hasDerivAt_weylMomentumUnitary_zero_core
    (g : ℕ →₀ ℝ) (x : ComplexCore) :
    HasDerivAt
      (fun t : ℝ => weylMomentumUnitary (t • g) x.1)
      (Complex.I • complexSmearedMomentum g
        ⟨x.1, complexFinite_le_smearedDomain g x.2⟩) 0 := by
  have h := hasDerivAt_weylDisplacement_real_smul_core
    ((-1 / 2 : ℝ) • complexOfRealTest g) x 0
  have hfun : (fun t : ℝ =>
        weylMomentumUnitary (t • g) x.1)
      = fun t : ℝ => weylDisplacement
          (t • ((-1 / 2 : ℝ)
            • complexOfRealTest g)) x.1 := by
    funext t
    rw [weylMomentumUnitary_apply,
      complexOfRealTest_real_smul, smul_comm]
  rw [hfun]
  refine h.congr_deriv ?_
  simp only [zero_smul, weylDisplacement_zero]
  exact weylGenerator_momentum_core g x

/-- Strong continuity of displacement in the scaling
parameter, on the whole space. -/
theorem continuous_weylDisplacement_real_smul
    (α : ℕ →₀ ℂ) (u : ComplexOccupationHilbert) :
    Continuous fun t : ℝ =>
      weylDisplacement (t • α) u := by
  rw [Metric.continuous_iff]
  intro t0 ε hε
  obtain ⟨y, hy_mem, hy_dist⟩ :
      ∃ y ∈ complexFiniteSupportDomain,
        dist y u < ε / 3 := by
    have hclosure := complexFiniteSupportDomain_dense u
    rw [Metric.mem_closure_iff] at hclosure
    obtain ⟨y, hy_mem, hy_dist⟩ :=
      hclosure (ε / 3) (by linarith)
    exact ⟨y, hy_mem, by rwa [dist_comm] at hy_dist⟩
  have hcont_core : Continuous fun t : ℝ =>
      weylDisplacement (t • α) y := by
    have hderiv : ∀ t : ℝ, HasDerivAt
        (fun t : ℝ => weylDisplacement (t • α) y)
        (weylDisplacement (t • α)
          ((weylGenerator α ⟨y, hy_mem⟩ : ComplexCore)
            : ComplexOccupationHilbert)) t :=
      fun t =>
        hasDerivAt_weylDisplacement_real_smul_core α
          ⟨y, hy_mem⟩ t
    exact Differentiable.continuous
      (fun t => (hderiv t).differentiableAt)
  obtain ⟨δ, hδpos, hδ⟩ :=
    Metric.continuous_iff.mp hcont_core t0 (ε / 3)
      (by linarith)
  refine ⟨δ, hδpos, fun t ht => ?_⟩
  have hdist_y : dist (weylDisplacement (t • α) y)
      (weylDisplacement (t0 • α) y) < ε / 3 :=
    hδ t ht
  have hiso1 : dist (weylDisplacement (t • α) u)
      (weylDisplacement (t • α) y) = dist u y :=
    LinearIsometry.dist_map _ u y
  have hiso2 : dist (weylDisplacement (t0 • α) y)
      (weylDisplacement (t0 • α) u) = dist y u :=
    LinearIsometry.dist_map _ y u
  calc dist (weylDisplacement (t • α) u)
        (weylDisplacement (t0 • α) u)
      ≤ dist (weylDisplacement (t • α) u)
          (weylDisplacement (t • α) y)
        + dist (weylDisplacement (t • α) y)
            (weylDisplacement (t0 • α) u) :=
        dist_triangle _ _ _
    _ ≤ dist (weylDisplacement (t • α) u)
          (weylDisplacement (t • α) y)
        + (dist (weylDisplacement (t • α) y)
            (weylDisplacement (t0 • α) y)
          + dist (weylDisplacement (t0 • α) y)
              (weylDisplacement (t0 • α) u)) := by
        gcongr
        exact dist_triangle _ _ _
    _ < ε := by
        rw [hiso1, hiso2, dist_comm u y]
        linarith

theorem continuous_weylFieldUnitary_smul
    (f : ℕ →₀ ℝ) (u : ComplexOccupationHilbert) :
    Continuous fun t : ℝ =>
      weylFieldUnitary (t • f) u := by
  have hfun : (fun t : ℝ => weylFieldUnitary (t • f) u)
      = fun t : ℝ => weylDisplacement
          (t • (Complex.I • complexOfRealTest f)) u := by
    funext t
    rw [weylFieldUnitary_apply,
      complexOfRealTest_real_smul]
    congr 2
    ext i
    simp [Finsupp.smul_apply, smul_eq_mul]
    ring
  rw [hfun]
  exact continuous_weylDisplacement_real_smul _ u

theorem continuous_weylMomentumUnitary_smul
    (g : ℕ →₀ ℝ) (u : ComplexOccupationHilbert) :
    Continuous fun t : ℝ =>
      weylMomentumUnitary (t • g) u := by
  have hfun : (fun t : ℝ =>
        weylMomentumUnitary (t • g) u)
      = fun t : ℝ => weylDisplacement
          (t • ((-1 / 2 : ℝ)
            • complexOfRealTest g)) u := by
    funext t
    rw [weylMomentumUnitary_apply,
      complexOfRealTest_real_smul, smul_comm]
  rw [hfun]
  exact continuous_weylDisplacement_real_smul _ u

/-! ## Kills and headline pin -/

/-- Kill: for `α ≠ 0`, displacement does not preserve
the finite-support core: `W(α)Ω` has infinitely many
nonzero coordinates. -/
theorem weylDisplacement_vacuum_not_mem_finiteSupportDomain
    {α : ℕ →₀ ℂ} (hα : α ≠ 0) :
    weylDisplacement α complexOccupationVacuum
      ∉ complexFiniteSupportDomain := by
  obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
    by_contra h
    push Not at h
    exact hα (Finsupp.ext h)
  set y := weylDisplacement α complexOccupationVacuum
    with hy
  have hcoord_ne : ∀ n : ℕ,
      y (Finsupp.single i n) ≠ 0 := by
    intro n
    induction n with
    | zero =>
      simp only [Finsupp.single_zero]
      rw [hy, weylDisplacement_vacuum_apply_zero]
      exact Complex.exp_ne_zero _
    | succ n ih =>
      have hrec : (Real.sqrt ((n : ℝ) + 1) : ℂ)
            * y (Finsupp.single i (n + 1))
          = α i * y (Finsupp.single i n) := by
        have h := congrArg
          (fun v : ComplexOccupationHilbert =>
            v (Finsupp.single i n))
          (weylDisplacement_vacuum_annihilation α i)
        rw [complexAnnihilationOperatorAt_apply_apply,
          complexAnnihilationFormulaAt] at h
        simp only [lp.coeFn_smul, Pi.smul_apply,
          smul_eq_mul] at h
        have hraise : raiseAt i (Finsupp.single i n)
            = Finsupp.single i (n + 1) := by
          ext j
          by_cases hji : j = i
          · subst hji
            simp [raiseAt_apply_self]
          · simp [raiseAt_apply_ne hji, hji]
        rw [hraise] at h
        have hcast : ((Finsupp.single i n i : ℕ) : ℝ)
            = (n : ℝ) := by simp
        rw [hcast] at h
        exact h
      intro hzero
      rw [hzero, mul_zero] at hrec
      exact ih (by
        have := mul_eq_zero.mp hrec.symm
        rcases this with h1 | h1
        · exact absurd h1 hi
        · exact h1)
  intro hmem
  have hfin : (Function.support (⇑y)).Finite := hmem
  have hsubset : Set.range (fun n : ℕ =>
        Finsupp.single i n)
      ⊆ Function.support (⇑y) := by
    rintro c ⟨n, rfl⟩
    exact hcoord_ne n
  have hinj : Function.Injective
      (fun n : ℕ => Finsupp.single i n) := by
    intro m n hmn
    have h := congrFun (congrArg DFunLike.coe hmn) i
    simpa using h
  exact Set.infinite_range_of_injective hinj
    (hfin.subset hsubset)

/-- Kill: field and momentum Weyl unitaries do not
commute in the single-mode case. -/
theorem weylField_momentum_not_commute_single (i : ℕ) :
    ¬ ∀ u : ComplexOccupationHilbert,
      weylFieldUnitary (Finsupp.single i 1)
          (weylMomentumUnitary (Finsupp.single i 1) u)
        = weylMomentumUnitary (Finsupp.single i 1)
            (weylFieldUnitary (Finsupp.single i 1) u) := by
  intro hcomm
  have hrel := weyl_relation (Finsupp.single i 1)
    (Finsupp.single i 1) complexOccupationVacuum
  have htest : testInner (Finsupp.single i 1)
      (Finsupp.single i 1) = 1 := by
    unfold testInner
    simp
  rw [htest] at hrel
  rw [hcomm] at hrel
  set v := weylMomentumUnitary (Finsupp.single i 1)
    (weylFieldUnitary (Finsupp.single i 1)
      complexOccupationVacuum) with hv
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hnorm : ‖v‖ = 1 := by
      rw [hv, weylMomentumUnitary_apply,
        weylFieldUnitary_apply, norm_weylDisplacement,
        norm_weylDisplacement,
        complexOccupationVacuum_norm]
    rw [hv0] at hnorm
    simp at hnorm
  have hexp_ne : Complex.exp (-Complex.I) ≠ 1 := by
    intro hexp
    have him := congrArg Complex.im hexp
    simp only [Complex.exp_im, Complex.neg_re,
      Complex.I_re, neg_zero, Complex.neg_im,
      Complex.I_im] at him
    have hsin : 0 < Real.sin 1 := by
      have h := Real.sin_ge_sub_cube
        (x := (1 : ℝ)) zero_le_one
      norm_num at h
      linarith
    simp at him
    linarith
  have hscalar : (Complex.exp (-Complex.I) - 1) • v
      = 0 := by
    simp only [Complex.ofReal_one, mul_one] at hrel
    rw [sub_smul, one_smul, ← hrel, sub_self]
  rcases smul_eq_zero.mp hscalar with h1 | h1
  · exact hexp_ne (sub_eq_zero.mp h1)
  · exact hv_ne h1

/-- Headline pin, scoped fence on its face: for
finite-support real `f, g` with `f ≠ 0`, the field and
momentum Weyl unitaries are unitary, satisfy the group
laws and the Weyl relation, are strongly continuous in
the scaling parameter with generator `iφ(f)` / `iπ(g)`
on the finite-support core, while `φ(f)`, `π(f)` remain
unbounded with no bounded everywhere-defined extension
and proper weighted domain.  NO CLAIM, dials 1/4: this
is not continuum QFT, not Yang--Mills, not Clay; no
complex essential self-adjointness and no Stone /
functional-calculus identification is claimed. -/
theorem weyl_unitary_seat_pin (f g : ℕ →₀ ℝ)
    (hf : f ≠ 0) :
    weylFieldUnitary f
        ∈ unitary (ComplexOccupationHilbert →L[ℂ]
            ComplexOccupationHilbert)
      ∧ weylMomentumUnitary g
          ∈ unitary (ComplexOccupationHilbert →L[ℂ]
              ComplexOccupationHilbert)
      ∧ (∀ u, weylFieldUnitary f
            (weylMomentumUnitary g u)
          = Complex.exp
                (-Complex.I * (testInner f g : ℂ))
              • weylMomentumUnitary g
                  (weylFieldUnitary f u))
      ∧ (∀ u, weylFieldUnitary (f + g) u
            = weylFieldUnitary f
                (weylFieldUnitary g u))
      ∧ (∀ u, weylMomentumUnitary (f + g) u
            = weylMomentumUnitary f
                (weylMomentumUnitary g u))
      ∧ (∀ x : ComplexCore, HasDerivAt
            (fun t : ℝ => weylFieldUnitary (t • f) x.1)
            (Complex.I • complexSmearedField f
              ⟨x.1, complexFinite_le_smearedDomain
                f x.2⟩) 0)
      ∧ (∀ x : ComplexCore, HasDerivAt
            (fun t : ℝ => weylMomentumUnitary (t • g) x.1)
            (Complex.I • complexSmearedMomentum g
              ⟨x.1, complexFinite_le_smearedDomain
                g x.2⟩) 0)
      ∧ (∀ u, Continuous fun t : ℝ =>
            weylFieldUnitary (t • f) u)
      ∧ (∀ u, Continuous fun t : ℝ =>
            weylMomentumUnitary (t • g) u)
      ∧ (¬ ∃ C : ℝ, ∀ x : complexSmearedDomain f,
            ‖complexSmearedField f x‖ ≤ C * ‖x.1‖)
      ∧ (¬ ∃ C : ℝ, ∀ x : complexSmearedDomain f,
            ‖complexSmearedMomentum f x‖ ≤ C * ‖x.1‖)
      ∧ (¬ ∃ V : ComplexOccupationHilbert →L[ℂ]
              ComplexOccupationHilbert,
            ∀ x : complexSmearedDomain f,
              complexSmearedField f x = V x.1)
      ∧ (¬ ∃ V : ComplexOccupationHilbert →L[ℂ]
              ComplexOccupationHilbert,
            ∀ x : complexSmearedDomain f,
              complexSmearedMomentum f x = V x.1)
      ∧ complexSmearedDomain f ≠ ⊤ := by
  refine ⟨weylFieldUnitary_mem_unitary f,
    weylMomentumUnitary_mem_unitary g,
    fun u => weyl_relation f g u,
    fun u => weylFieldUnitary_add_apply f g u,
    fun u => weylMomentumUnitary_add_apply f g u,
    fun x => hasDerivAt_weylFieldUnitary_zero_core f x,
    fun x => hasDerivAt_weylMomentumUnitary_zero_core g x,
    fun u => continuous_weylFieldUnitary_smul f u,
    fun u => continuous_weylMomentumUnitary_smul g u,
    complexSmearedField_unbounded_of_ne_zero hf,
    complexSmearedMomentum_unbounded_of_ne_zero hf,
    complexSmearedField_not_bounded_operator hf,
    complexSmearedMomentum_not_bounded_operator hf,
    complexSmearedDomain_ne_top_of_ne_zero hf⟩

end ThetLogos
