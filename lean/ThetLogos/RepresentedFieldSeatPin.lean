import ThetLogos.EssentialSelfAdjointnessSeatPin

/-!
# Represented field at the completed occupation seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledger 362 closed essential self-adjointness for the
one-mode (mode 0) field `φ`, `φ²`, and `H_int + gφ²` at the
completed occupation seat and named the represented field
as frontier. This brick represents the field as an
operator-valued distribution on finite-support test
sequences at that same completed seat, fence on its face.

For every mode `i` we build creation `aᵢ†`, annihilation
`aᵢ`, and field `φᵢ = aᵢ + aᵢ†` as weighted shifts on the
completed real `ℓ²` occupation space, on the weighted
domain `{x | (√(cᵢ+1) x_c) ∈ ℓ²}` (mode 0 recovers the
ledger-361/362 operators). For a finite-support test
sequence `f : ℕ →₀ ℝ` the smeared field is
`φ(f) = ∑ᵢ fᵢ φᵢ`, and likewise `a(f)`, `a†(f)`, on the
weighted domain with weight `√(1 + ∑_{i ∈ supp f} cᵢ)`.
We prove: `φ(f)` is densely defined and symmetric,
`a(f)`/`a†(f)` are formal adjoints of each other,
`φ(f) = a(f) + a†(f)`, linearity in `f` on the common
finite-support core (which every `φ(f)`, `a(f)`, `a†(f)`
preserves), the CCR `[a(f), a†(g)] = ⟨f,g⟩` and
`[φ(f), φ(g)] = 0` on that core, the vacuum identities
`a(f)Ω = 0`, `φ(f)Ω = a†(f)Ω`, `⟨Ω, φ(f)Ω⟩ = 0`, and the
two-point function `⟨Ω, φ(f)φ(g)Ω⟩ = ⟨f,g⟩`
(`= ∑ᵢ fᵢ gᵢ`), with `‖φ(f)Ω‖² = ∑ᵢ fᵢ²`. Essential
self-adjointness: `closure φ(f) = φ(f)†` for every
finite-support `f`, the closure is self-adjoint,
finite-support vectors are a core, and the adjoint domain
is exactly the maximal domain
`{y | formal φ(f) y ∈ ℓ²}` with the formal coordinate
action. The proof extends the ledger-362 smooth-cutoff
route mode by mode and sums over the finite support.

Kills at full volume: for `f ≠ 0`, `φ(f)` is unbounded on
its domain, so there is no bounded everywhere-defined
represented field at this seat; the unsmeared / constant
test sequence is not representable — the formal vacuum
image `∑ᵢ e_{eᵢ}` is not in `ℓ²` (its partial sums have
norm `√N` and are not Cauchy), so smearing with an `ℓ²`
(here finite-support) test sequence is not optional; the
weighted domain of `φ(f)` for `f ≠ 0` is proper, not
everything. No momentum operator / `[φ, π] = i` is
claimed: this is the real seat, where `a - a†` is
antisymmetric and the factor `i` is unavailable —
complexification is frontier, as is any Weyl form.

FENCE ON ITS FACE: finite-support test sequences at the
completed occupation seat only (finite modes at a time,
real Hilbert space). No all-mode field sum for
non-`ℓ²` test data, no OS bundle inhabited, no continuum
spacetime field, no represented-theory mass gap, NOT
continuum QFT/Yang--Mills/Clay. Euclidean covariance (E1)
stands. FRONTIER: complexified Weyl/CCR form with
momentum, `ℓ²` (non-finite-support) test sequences,
OS bundle / continuum represented field.
-/
open Filter Topology
open scoped LinearPMap ENNReal

namespace ThetLogos

/-! ## Raise/lower at an arbitrary mode -/

/-- Add one quantum in mode `i` to a configuration. -/
noncomputable def raiseAt (i : ℕ) (c : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  c + Finsupp.single i 1

/-- Remove one quantum in mode `i` (truncated at zero). -/
noncomputable def lowerAt (i : ℕ) (c : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  c - Finsupp.single i 1

theorem raiseAt_apply_self (i : ℕ) (c : ℕ →₀ ℕ) :
    raiseAt i c i = c i + 1 := by
  simp [raiseAt]

theorem raiseAt_apply_ne {i j : ℕ} (h : j ≠ i) (c : ℕ →₀ ℕ) :
    raiseAt i c j = c j := by
  simp [raiseAt, h]

theorem lowerAt_apply_self (i : ℕ) (c : ℕ →₀ ℕ) :
    lowerAt i c i = c i - 1 := by
  simp [lowerAt]

theorem lowerAt_apply_ne {i j : ℕ} (h : j ≠ i) (c : ℕ →₀ ℕ) :
    lowerAt i c j = c j := by
  simp [lowerAt, h]

theorem raiseAt_injective (i : ℕ) :
    Function.Injective (raiseAt i) := by
  intro a b h
  ext j
  have hj := congrFun (congrArg DFunLike.coe h) j
  simp only [raiseAt, Finsupp.add_apply,
    Finsupp.single_apply] at hj
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte] at hj
    omega
  · simpa [hji] using hj

theorem lowerAt_raiseAt (i : ℕ) (c : ℕ →₀ ℕ) :
    lowerAt i (raiseAt i c) = c := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp [raiseAt_apply_self, lowerAt_apply_self]
  · simp [raiseAt_apply_ne hji, lowerAt_apply_ne hji]

theorem raiseAt_lowerAt {i : ℕ} {c : ℕ →₀ ℕ}
    (hc : c i ≠ 0) : raiseAt i (lowerAt i c) = c := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp [raiseAt_apply_self, lowerAt_apply_self]
    omega
  · simp [raiseAt_apply_ne hji, lowerAt_apply_ne hji]

theorem lowerAt_eq_self_of_zero {i : ℕ} {c : ℕ →₀ ℕ}
    (hc : c i = 0) : lowerAt i c = c := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp [lowerAt_apply_self, hc]
  · simp [lowerAt_apply_ne hji]

theorem lowerAt_ne_raiseAt (i : ℕ) (c : ℕ →₀ ℕ) :
    lowerAt i c ≠ raiseAt i c := by
  intro h
  have h0 := congrFun (congrArg DFunLike.coe h) i
  rw [lowerAt_apply_self, raiseAt_apply_self] at h0
  omega

theorem raiseAt_ne_self (i : ℕ) (c : ℕ →₀ ℕ) :
    raiseAt i c ≠ c := by
  intro h
  have h0 := congrFun (congrArg DFunLike.coe h) i
  rw [raiseAt_apply_self] at h0
  omega

theorem raiseAt_comm {i j : ℕ} (c : ℕ →₀ ℕ) :
    raiseAt i (raiseAt j c) = raiseAt j (raiseAt i c) := by
  ext k
  simp only [raiseAt, Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> omega

theorem lowerAt_comm {i j : ℕ} (c : ℕ →₀ ℕ) :
    lowerAt i (lowerAt j c) = lowerAt j (lowerAt i c) := by
  ext k
  by_cases hki : k = i <;> by_cases hkj : k = j
  · subst hki; subst hkj; rfl
  · subst hki
    simp [lowerAt_apply_self, lowerAt_apply_ne hkj,
      lowerAt_apply_ne (Ne.symm hkj)]
  · subst hkj
    simp [lowerAt_apply_self, lowerAt_apply_ne hki,
      lowerAt_apply_ne (Ne.symm hki)]
  · simp [lowerAt_apply_ne hki, lowerAt_apply_ne hkj]

theorem lowerAt_raiseAt_comm {i j : ℕ} (h : i ≠ j)
    (c : ℕ →₀ ℕ) :
    lowerAt i (raiseAt j c) = raiseAt j (lowerAt i c) := by
  ext k
  by_cases hki : k = i
  · subst hki
    simp [lowerAt_apply_self, raiseAt_apply_ne h,
      raiseAt_apply_ne (Ne.symm h), lowerAt_apply_self]
  · by_cases hkj : k = j
    · subst hkj
      simp [lowerAt_apply_ne hki, raiseAt_apply_self,
        lowerAt_apply_ne (Ne.symm h)]
    · simp [lowerAt_apply_ne hki, raiseAt_apply_ne hkj]

theorem configWeight_raiseAt (i : ℕ) (c : ℕ →₀ ℕ) :
    configWeight (raiseAt i c) = configWeight c + (i + 1) := by
  unfold configWeight raiseAt
  rw [Finsupp.sum_add_index' (fun j => by simp)
    (fun j a b => by ring), Finsupp.sum_single_index (by simp)]; simp

theorem configWeight_lowerAt_le (i : ℕ) (c : ℕ →₀ ℕ) :
    configWeight (lowerAt i c) ≤ configWeight c
      ∧ configWeight c
        ≤ configWeight (lowerAt i c) + (i + 1) := by
  by_cases hc : c i = 0
  · rw [lowerAt_eq_self_of_zero hc]
    omega
  · have h := configWeight_raiseAt i (lowerAt i c)
    rw [raiseAt_lowerAt hc] at h
    omega

theorem raiseAt_zero (i : ℕ) :
    raiseAt i (0 : ℕ →₀ ℕ) = Finsupp.single i 1 := by
  simp [raiseAt]

theorem lowerAt_single_self (i : ℕ) :
    lowerAt i (Finsupp.single i 1) = 0 := by
  ext j
  by_cases hji : j = i
  · subst hji; simp [lowerAt_apply_self]
  · simp [lowerAt_apply_ne hji, hji]

/-! ## `ℓ²` shift helpers at an arbitrary mode -/

theorem memℓp_raiseAt_supported (i : ℕ)
    {f t : (ℕ →₀ ℕ) → ℝ} (hf : Memℓp f 2)
    (ht0 : ∀ c, c i = 0 → t c = 0)
    (ht : ∀ d, t (raiseAt i d) = f d) :
    Memℓp t 2 := by
  apply memℓp_gen
  have hiff := Function.Injective.summable_iff
    (raiseAt_injective i)
    (f := fun c => ‖t c‖ ^ (2 : ℝ≥0∞).toReal)
    (g := raiseAt i) (by
      intro c hc
      have hci : c i = 0 := by
        by_contra hne
        exact hc ⟨lowerAt i c, raiseAt_lowerAt hne⟩
      simp [ht0 c hci])
  rw [← hiff]
  have hcomp : (fun c => ‖t c‖ ^ (2 : ℝ≥0∞).toReal)
        ∘ raiseAt i
      = fun d => ‖f d‖ ^ (2 : ℝ≥0∞).toReal := by
    funext d
    simp [ht d]
  rw [hcomp]
  exact hf.summable (by simp)

theorem memℓp_comp_lowerAt (i : ℕ)
    {f : (ℕ →₀ ℕ) → ℝ}
    (hf : Memℓp f 2) : Memℓp (f ∘ lowerAt i) 2 := by
  have h1 : Memℓp
      (fun c => if c i = 0 then (0 : ℝ)
        else f (lowerAt i c)) 2 := by
    refine memℓp_raiseAt_supported i hf (fun c hc => ?_)
      (fun d => ?_)
    · simp [hc]
    · have hne : raiseAt i d i ≠ 0 := by
        rw [raiseAt_apply_self]; omega
      simp [hne, lowerAt_raiseAt]
  have h2 : Memℓp
      (fun c => if c i = 0 then f c else (0 : ℝ)) 2 :=
    memℓp_of_abs_le hf fun c => by
      by_cases hc : c i = 0 <;> simp [hc]
  have hsum := h1.add h2
  refine memℓp_of_abs_le hsum fun c => ?_
  by_cases hc : c i = 0
  · simp [hc, Function.comp_apply, lowerAt_eq_self_of_zero hc]
  · simp [hc, Function.comp_apply]

theorem tsum_raiseAt_supported (i : ℕ)
    {t : (ℕ →₀ ℕ) → ℝ}
    (ht0 : ∀ c, c i = 0 → t c = 0) :
    ∑' c, t c = ∑' d, t (raiseAt i d) := by
  symm
  refine tsum_eq_tsum_of_ne_zero_bij
    (i := fun c : Function.support t => lowerAt i c.1) ?_ ?_ ?_
  · intro a b hab
    have ha0 : a.1 i ≠ 0 := fun h0 => a.2 (ht0 a.1 h0)
    have hb0 : b.1 i ≠ 0 := fun h0 => b.2 (ht0 b.1 h0)
    apply Subtype.ext
    have h := congrArg (raiseAt i) hab
    rwa [raiseAt_lowerAt ha0, raiseAt_lowerAt hb0] at h
  · intro d hd
    simp only [Function.mem_support, Function.comp_apply] at hd
    exact ⟨⟨raiseAt i d, hd⟩, lowerAt_raiseAt i d⟩
  · intro c
    have hc0 : c.1 i ≠ 0 := fun h0 => c.2 (ht0 c.1 h0)
    simp only [Function.comp_apply, raiseAt_lowerAt hc0]

theorem summable_comp_lowerAt (i : ℕ)
    {G : (ℕ →₀ ℕ) → ℝ}
    (hG : Summable G) (hGnn : ∀ c, 0 ≤ G c) :
    Summable (G ∘ lowerAt i) := by
  have hfirst : Summable fun c =>
      if c i = 0 then G c else 0 :=
    Summable.of_nonneg_of_le
      (fun c => by by_cases hc : c i = 0 <;> simp [hc, hGnn c])
      (fun c => by by_cases hc : c i = 0 <;> simp [hc, hGnn c])
      hG
  have hsecond : Summable fun c =>
      if c i = 0 then 0 else G (lowerAt i c) := by
    have hiff := Function.Injective.summable_iff
      (raiseAt_injective i)
      (f := fun c => if c i = 0 then 0 else G (lowerAt i c))
      (g := raiseAt i)
      (by
        intro c hc
        by_cases hc0 : c i = 0
        · simp [hc0]
        · exact absurd ⟨lowerAt i c,
            raiseAt_lowerAt hc0⟩ hc)
    rw [← hiff]
    have hcomp : (fun c =>
          if c i = 0 then 0 else G (lowerAt i c))
        ∘ raiseAt i = G := by
      funext d
      have hne : raiseAt i d i ≠ 0 := by
        rw [raiseAt_apply_self]; omega
      simp [hne, lowerAt_raiseAt]
    rw [hcomp]
    exact hG
  have hsum := hfirst.add hsecond
  refine hsum.congr fun c => ?_
  by_cases hc : c i = 0
  · simp [hc, Function.comp_apply, lowerAt_eq_self_of_zero hc]
  · simp [hc, Function.comp_apply]

theorem tsum_comp_lowerAt_le (i : ℕ)
    {G : (ℕ →₀ ℕ) → ℝ}
    (hG : Summable G) (hGnn : ∀ c, 0 ≤ G c) :
    ∑' c, G (lowerAt i c) ≤ 2 * ∑' c, G c := by
  have hfirst : Summable fun c =>
      if c i = 0 then G c else 0 :=
    Summable.of_nonneg_of_le
      (fun c => by by_cases hc : c i = 0 <;> simp [hc, hGnn c])
      (fun c => by by_cases hc : c i = 0 <;> simp [hc, hGnn c])
      hG
  have hsecond : Summable fun c =>
      if c i = 0 then 0 else G (lowerAt i c) := by
    have hiff := Function.Injective.summable_iff
      (raiseAt_injective i)
      (f := fun c => if c i = 0 then 0 else G (lowerAt i c))
      (g := raiseAt i)
      (by
        intro c hc
        by_cases hc0 : c i = 0
        · simp [hc0]
        · exact absurd ⟨lowerAt i c,
            raiseAt_lowerAt hc0⟩ hc)
    rw [← hiff]
    have hcomp : (fun c =>
          if c i = 0 then 0 else G (lowerAt i c))
        ∘ raiseAt i = G := by
      funext d
      have hne : raiseAt i d i ≠ 0 := by
        rw [raiseAt_apply_self]; omega
      simp [hne, lowerAt_raiseAt]
    rw [hcomp]
    exact hG
  have hdecomp : (fun c => G (lowerAt i c))
      = (fun c => if c i = 0 then G c else 0)
        + (fun c => if c i = 0 then 0 else G (lowerAt i c)) := by
    funext c
    by_cases hc : c i = 0
    · simp [hc, lowerAt_eq_self_of_zero hc]
    · simp [hc]
  have hsecond_tsum : ∑' c,
        (if c i = 0 then 0 else G (lowerAt i c))
      = ∑' c, G c := by
    rw [tsum_raiseAt_supported i
      (t := fun c => if c i = 0 then 0 else G (lowerAt i c))
      (fun c hc => by simp [hc])]
    apply tsum_congr
    intro d
    have hne : raiseAt i d i ≠ 0 := by
      rw [raiseAt_apply_self]; omega
    simp [hne, lowerAt_raiseAt]
  have hfirst_le : ∑' c, (if c i = 0 then G c else 0)
      ≤ ∑' c, G c :=
    Summable.tsum_le_tsum
      (fun c => by by_cases hc : c i = 0 <;> simp [hc, hGnn c])
      hfirst hG
  calc ∑' c, G (lowerAt i c)
      = (∑' c, if c i = 0 then G c else 0)
        + ∑' c, (if c i = 0 then 0 else G (lowerAt i c)) := by
        rw [hdecomp]
        exact Summable.tsum_add hfirst hsecond
    _ ≤ ∑' c, G c + ∑' c, G c := by
        rw [hsecond_tsum]
        exact add_le_add hfirst_le le_rfl
    _ = 2 * ∑' c, G c := by ring

/-! ## Creation, annihilation, field at mode `i` -/

/-- Coordinate formula for mode-`i` creation `aᵢ†`. -/
noncomputable def creationFormulaAt (i : ℕ)
    (x : OccupationHilbert) (c : ℕ →₀ ℕ) : ℝ :=
  if c i = 0 then 0
  else Real.sqrt (c i) * x (lowerAt i c)

/-- Coordinate formula for mode-`i` annihilation `aᵢ`. -/
noncomputable def annihilationFormulaAt (i : ℕ)
    (x : OccupationHilbert) (c : ℕ →₀ ℕ) : ℝ :=
  Real.sqrt ((c i : ℝ) + 1) * x (raiseAt i c)

/-- Coordinate formula for the mode-`i` field `φᵢ = aᵢ + aᵢ†`. -/
noncomputable def fieldFormulaAt (i : ℕ)
    (x : OccupationHilbert) (c : ℕ →₀ ℕ) : ℝ :=
  creationFormulaAt i x c + annihilationFormulaAt i x c

/-- Weighted domain of `aᵢ`, `aᵢ†`, `φᵢ`. -/
noncomputable abbrev fieldDomainAt (i : ℕ) :
    Submodule ℝ OccupationHilbert :=
  diagonalDomain (fun c => Real.sqrt ((c i : ℝ) + 1))

theorem mem_fieldDomainAt_iff {i : ℕ} {x : OccupationHilbert} :
    x ∈ fieldDomainAt i
      ↔ Memℓp (fun c => Real.sqrt ((c i : ℝ) + 1) * x c) 2 :=
  Iff.rfl

theorem creationFormulaAt_memℓp {i : ℕ} {x : OccupationHilbert}
    (hx : x ∈ fieldDomainAt i) :
    Memℓp (creationFormulaAt i x) 2 := by
  rw [mem_fieldDomainAt_iff] at hx
  refine memℓp_raiseAt_supported i hx (fun c hc => ?_)
    (fun d => ?_)
  · simp [creationFormulaAt, hc]
  · have hne : raiseAt i d i ≠ 0 := by
      rw [raiseAt_apply_self]; omega
    simp only [creationFormulaAt, hne, ↓reduceIte,
      lowerAt_raiseAt, raiseAt_apply_self]
    congr 2
    push_cast
    ring

theorem annihilationFormulaAt_memℓp {i : ℕ}
    {x : OccupationHilbert}
    (hx : x ∈ fieldDomainAt i) :
    Memℓp (annihilationFormulaAt i x) 2 := by
  rw [mem_fieldDomainAt_iff] at hx
  have hcomp := memℓp_comp_injective hx (raiseAt_injective i)
  refine memℓp_of_abs_le hcomp fun c => ?_
  simp only [annihilationFormulaAt, Function.comp_apply,
    raiseAt_apply_self]
  rw [abs_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply Real.sqrt_le_sqrt
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) (c i)]

theorem fieldFormulaAt_memℓp {i : ℕ} {x : OccupationHilbert}
    (hx : x ∈ fieldDomainAt i) :
    Memℓp (fieldFormulaAt i x) 2 :=
  (creationFormulaAt_memℓp hx).add
    (annihilationFormulaAt_memℓp hx)

/-- Mode-`i` creation operator `aᵢ†` on its weighted domain. -/
noncomputable abbrev creationOperatorAt (i : ℕ) :
    OccupationHilbert →ₗ.[ℝ] OccupationHilbert where
  domain := fieldDomainAt i
  toFun :=
    { toFun := fun x =>
        ⟨creationFormulaAt i x.1, creationFormulaAt_memℓp x.2⟩
      map_add' := by
        intro x y
        ext c
        simp only [lp.coeFn_add, Pi.add_apply]
        unfold creationFormulaAt
        by_cases hc : c i = 0 <;> simp [hc, mul_add]
      map_smul' := by
        intro r x
        ext c
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        unfold creationFormulaAt
        by_cases hc : c i = 0 <;> simp [hc] <;> ring }

/-- Mode-`i` annihilation operator `aᵢ` on its weighted domain. -/
noncomputable abbrev annihilationOperatorAt (i : ℕ) :
    OccupationHilbert →ₗ.[ℝ] OccupationHilbert where
  domain := fieldDomainAt i
  toFun :=
    { toFun := fun x =>
        ⟨annihilationFormulaAt i x.1,
          annihilationFormulaAt_memℓp x.2⟩
      map_add' := by
        intro x y
        ext c
        show annihilationFormulaAt i (x.1 + y.1) c
          = annihilationFormulaAt i x.1 c
            + annihilationFormulaAt i y.1 c
        simp [annihilationFormulaAt, mul_add]
      map_smul' := by
        intro r x
        ext c
        simp [annihilationFormulaAt]
        ring }

/-- Mode-`i` field operator `φᵢ` on its weighted domain. -/
noncomputable abbrev fieldOperatorAt (i : ℕ) :
    OccupationHilbert →ₗ.[ℝ] OccupationHilbert where
  domain := fieldDomainAt i
  toFun :=
    { toFun := fun x =>
        ⟨fieldFormulaAt i x.1, fieldFormulaAt_memℓp x.2⟩
      map_add' := by
        intro x y
        ext c
        simp only [lp.coeFn_add, Pi.add_apply]
        unfold fieldFormulaAt creationFormulaAt
          annihilationFormulaAt
        by_cases hc : c i = 0 <;> simp [hc] <;> ring
      map_smul' := by
        intro r x
        ext c
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        unfold fieldFormulaAt creationFormulaAt
          annihilationFormulaAt
        by_cases hc : c i = 0 <;> simp [hc] <;> ring }

theorem creationOperatorAt_apply_apply (i : ℕ)
    (x : fieldDomainAt i) (c : ℕ →₀ ℕ) :
    creationOperatorAt i x c = creationFormulaAt i x.1 c :=
  rfl

theorem annihilationOperatorAt_apply_apply (i : ℕ)
    (x : fieldDomainAt i) (c : ℕ →₀ ℕ) :
    annihilationOperatorAt i x c
      = annihilationFormulaAt i x.1 c :=
  rfl

theorem fieldOperatorAt_apply_apply (i : ℕ)
    (x : fieldDomainAt i) (c : ℕ →₀ ℕ) :
    fieldOperatorAt i x c = fieldFormulaAt i x.1 c :=
  rfl

theorem fieldDomainAt_dense (i : ℕ) :
    Dense (fieldDomainAt i : Set OccupationHilbert) :=
  diagonalDomain_dense _

theorem single_mem_fieldDomainAt (i : ℕ) (c : ℕ →₀ ℕ) (r : ℝ) :
    lp.single 2 c r ∈ fieldDomainAt i :=
  single_mem_diagonalDomain _ c r

theorem finite_le_fieldDomainAt (i : ℕ) :
    finiteSupportDomain ≤ fieldDomainAt i :=
  fun _ hx => finite_mem_diagonalDomain _ hx

/-- Mode 0 recovers the ledger-361 field domain. -/
theorem fieldDomainAt_zero : fieldDomainAt 0 = fieldDomain :=
  rfl

/-- Mode 0 recovers the ledger-361 field operator. -/
theorem fieldOperatorAt_zero : fieldOperatorAt 0 = fieldOperator := by
  apply LinearPMap.ext
  · rfl
  · intro x _ _
    ext c
    simp only [fieldOperatorAt_apply_apply,
      fieldOperator_apply_apply, fieldFormulaAt, fieldFormula,
      creationFormulaAt, creationFormula,
      annihilationFormulaAt, annihilationFormula, raiseAt,
      lowerAt, raiseConfig, lowerConfig]

/-! ## Formal adjoint pair and symmetry at mode `i` -/

theorem creationAt_annihilationAt_inner (i : ℕ)
    (x y : fieldDomainAt i) :
    inner ℝ (creationOperatorAt i x) y.1
      = inner ℝ x.1 (annihilationOperatorAt i y) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum,
    tsum_raiseAt_supported i
      (t := fun c => inner ℝ (creationOperatorAt i x c) (y.1 c))
      (by
        intro c hc
        simp [creationOperatorAt_apply_apply, creationFormulaAt,
          hc])]
  apply tsum_congr
  intro d
  have hne : raiseAt i d i ≠ 0 := by
    rw [raiseAt_apply_self]; omega
  simp only [creationOperatorAt_apply_apply,
    annihilationOperatorAt_apply_apply, creationFormulaAt,
    annihilationFormulaAt, hne, ↓reduceIte,
    lowerAt_raiseAt, raiseAt_apply_self,
    RCLike.inner_apply, conj_trivial]
  push_cast
  ring

theorem annihilationAt_creationAt_inner (i : ℕ)
    (x y : fieldDomainAt i) :
    inner ℝ (annihilationOperatorAt i x) y.1
      = inner ℝ x.1 (creationOperatorAt i y) :=
  calc inner ℝ (annihilationOperatorAt i x) y.1
      = inner ℝ y.1 (annihilationOperatorAt i x) :=
        real_inner_comm _ _
    _ = inner ℝ (creationOperatorAt i y) x.1 :=
        (creationAt_annihilationAt_inner i y x).symm
    _ = inner ℝ x.1 (creationOperatorAt i y) :=
        real_inner_comm _ _

theorem fieldOperatorAt_eq_add (i : ℕ) (x : fieldDomainAt i) :
    fieldOperatorAt i x
      = creationOperatorAt i x + annihilationOperatorAt i x := by
  ext c
  simp only [fieldOperatorAt_apply_apply,
    creationOperatorAt_apply_apply,
    annihilationOperatorAt_apply_apply, lp.coeFn_add,
    Pi.add_apply, fieldFormulaAt]

theorem fieldOperatorAt_symmetric (i : ℕ)
    (x y : fieldDomainAt i) :
    inner ℝ (fieldOperatorAt i x) y.1
      = inner ℝ x.1 (fieldOperatorAt i y) := by
  rw [fieldOperatorAt_eq_add, fieldOperatorAt_eq_add,
    inner_add_left, inner_add_right,
    creationAt_annihilationAt_inner,
    annihilationAt_creationAt_inner, add_comm]

theorem fieldOperatorAt_isFormalAdjoint (i : ℕ) :
    (fieldOperatorAt i).IsFormalAdjoint (fieldOperatorAt i) :=
  fun x y => fieldOperatorAt_symmetric i x y

/-! ## Basis action and finite-support invariance -/

theorem creationOperatorAt_single (i : ℕ) (c : ℕ →₀ ℕ) :
    creationOperatorAt i
        ⟨lp.single 2 c 1, single_mem_fieldDomainAt i c 1⟩
      = Real.sqrt ((c i : ℝ) + 1)
          • lp.single 2 (raiseAt i c) 1 := by
  ext d
  simp only [creationOperatorAt_apply_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, lp.single_apply]
  by_cases hd : d = raiseAt i c
  · subst hd
    have hne : raiseAt i c i ≠ 0 := by
      rw [raiseAt_apply_self]; omega
    simp [creationFormulaAt, hne, lowerAt_raiseAt,
      raiseAt_apply_self]
  · by_cases hd0 : d i = 0
    · simp [creationFormulaAt, hd0, Pi.single_eq_of_ne hd]
    · have hlow : lowerAt i d ≠ c := by
        intro h
        apply hd
        rw [← h, raiseAt_lowerAt hd0]
      simp [creationFormulaAt, hd0, Pi.single_eq_of_ne hd,
        Pi.single_eq_of_ne hlow]

theorem annihilationOperatorAt_single (i : ℕ) (c : ℕ →₀ ℕ) :
    annihilationOperatorAt i
        ⟨lp.single 2 c 1, single_mem_fieldDomainAt i c 1⟩
      = Real.sqrt (c i) • lp.single 2 (lowerAt i c) 1 := by
  ext d
  simp only [annihilationOperatorAt_apply_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, lp.single_apply]
  by_cases hd : d = lowerAt i c
  · subst hd
    by_cases hc : c i = 0
    · simp [annihilationFormulaAt, hc,
        lowerAt_eq_self_of_zero hc,
        Pi.single_eq_of_ne (raiseAt_ne_self i c)]
    · have hcast : (((lowerAt i c) i : ℕ) : ℝ) + 1
          = (c i : ℝ) := by
        rw [lowerAt_apply_self,
          Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hc)]
        push_cast
        ring
      simp [annihilationFormulaAt, raiseAt_lowerAt hc, hcast]
  · have hraise : raiseAt i d ≠ c := by
      intro h
      exact hd (by rw [← h, lowerAt_raiseAt])
    simp [annihilationFormulaAt, Pi.single_eq_of_ne hd,
      Pi.single_eq_of_ne hraise]

theorem fieldOperatorAt_single (i : ℕ) (c : ℕ →₀ ℕ) :
    fieldOperatorAt i
        ⟨lp.single 2 c 1, single_mem_fieldDomainAt i c 1⟩
      = Real.sqrt (c i) • lp.single 2 (lowerAt i c) 1
        + Real.sqrt ((c i : ℝ) + 1)
          • lp.single 2 (raiseAt i c) 1 := by
  rw [fieldOperatorAt_eq_add, creationOperatorAt_single,
    annihilationOperatorAt_single, add_comm]

theorem creationOperatorAt_mem_finiteSupportDomain (i : ℕ)
    {x : OccupationHilbert} (hx : x ∈ finiteSupportDomain)
    (hxd : x ∈ fieldDomainAt i) :
    creationOperatorAt i ⟨x, hxd⟩ ∈ finiteSupportDomain := by
  apply Set.Finite.subset (hx.image (raiseAt i))
  intro c hc
  simp only [Function.mem_support, ne_eq,
    creationOperatorAt_apply_apply, creationFormulaAt] at hc
  by_cases hci : c i = 0
  · simp [hci] at hc
  · have hxne : x (lowerAt i c) ≠ 0 := by
      intro h0
      exact hc (by rw [ite_eq_right hci, h0, mul_zero])
    exact ⟨lowerAt i c, hxne, raiseAt_lowerAt hci⟩

theorem annihilationOperatorAt_mem_finiteSupportDomain (i : ℕ)
    {x : OccupationHilbert} (hx : x ∈ finiteSupportDomain)
    (hxd : x ∈ fieldDomainAt i) :
    annihilationOperatorAt i ⟨x, hxd⟩
      ∈ finiteSupportDomain := by
  apply Set.Finite.subset (hx.image (lowerAt i))
  intro c hc
  simp only [Function.mem_support, ne_eq,
    annihilationOperatorAt_apply_apply,
    annihilationFormulaAt] at hc
  have hxne : x (raiseAt i c) ≠ 0 := by
    intro h0
    exact hc (by rw [h0, mul_zero])
  exact ⟨raiseAt i c, hxne, lowerAt_raiseAt i c⟩

theorem fieldOperatorAt_mem_finiteSupportDomain (i : ℕ)
    {x : OccupationHilbert} (hx : x ∈ finiteSupportDomain)
    (hxd : x ∈ fieldDomainAt i) :
    fieldOperatorAt i ⟨x, hxd⟩ ∈ finiteSupportDomain := by
  rw [fieldOperatorAt_eq_add]
  exact Submodule.add_mem _
    (creationOperatorAt_mem_finiteSupportDomain i hx hxd)
    (annihilationOperatorAt_mem_finiteSupportDomain i hx hxd)

/-! ## Smeared operators for finite-support test sequences -/

/-- Pairing of test sequences, `⟨f,g⟩ = ∑ᵢ fᵢ gᵢ`. -/
noncomputable def testInner (f g : ℕ →₀ ℝ) : ℝ :=
  ∑ i ∈ f.support, f i * g i

theorem testInner_eq_sum_union (f g : ℕ →₀ ℝ)
    {s : Finset ℕ} (hf : f.support ⊆ s) :
    testInner f g = ∑ i ∈ s, f i * g i := by
  unfold testInner
  apply Finset.sum_subset hf
  intro i _ hi
  simp [Finsupp.notMem_support_iff.mp hi]

theorem testInner_comm (f g : ℕ →₀ ℝ) :
    testInner f g = testInner g f := by
  rw [testInner_eq_sum_union f g
      (Finset.subset_union_left),
    testInner_eq_sum_union g f
      (Finset.subset_union_right)]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem testInner_self_nonneg (f : ℕ →₀ ℝ) :
    0 ≤ testInner f f := by
  unfold testInner
  apply Finset.sum_nonneg
  intro i _
  nlinarith [sq_nonneg (f i)]

theorem testInner_self_eq_zero_iff {f : ℕ →₀ ℝ} :
    testInner f f = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext i
    by_cases hi : i ∈ f.support
    · have hsum := (Finset.sum_eq_zero_iff_of_nonneg
        (s := f.support)
        (f := fun i => f i * f i)
        (fun j _ => by nlinarith [sq_nonneg (f j)])).mp h i hi
      simp only [Finsupp.zero_apply]
      nlinarith [sq_nonneg (f i)]
    · simp [Finsupp.notMem_support_iff.mp hi]
  · intro h
    simp [testInner, h]

theorem testInner_pos_of_ne_zero {f : ℕ →₀ ℝ} (hf : f ≠ 0) :
    0 < testInner f f :=
  lt_of_le_of_ne (testInner_self_nonneg f)
    (fun h => hf (testInner_self_eq_zero_iff.mp h.symm))

/-- Weighted domain of the smeared operators for `f`:
weight `√(1 + ∑_{i ∈ supp f} cᵢ)`. -/
noncomputable abbrev smearedDomain (f : ℕ →₀ ℝ) :
    Submodule ℝ OccupationHilbert :=
  diagonalDomain (fun c =>
    Real.sqrt (1 + ∑ i ∈ f.support, (c i : ℝ)))

theorem smearedDomain_dense (f : ℕ →₀ ℝ) :
    Dense (smearedDomain f : Set OccupationHilbert) :=
  diagonalDomain_dense _

theorem finite_le_smearedDomain (f : ℕ →₀ ℝ) :
    finiteSupportDomain ≤ smearedDomain f :=
  fun _ hx => finite_mem_diagonalDomain _ hx

theorem single_mem_smearedDomain (f : ℕ →₀ ℝ)
    (c : ℕ →₀ ℕ) (r : ℝ) :
    lp.single 2 c r ∈ smearedDomain f :=
  single_mem_diagonalDomain _ c r

theorem smearedDomain_le_fieldDomainAt {f : ℕ →₀ ℝ} {i : ℕ}
    (hi : i ∈ f.support) :
    smearedDomain f ≤ fieldDomainAt i := by
  intro x hx
  rw [mem_fieldDomainAt_iff]
  refine memℓp_of_abs_le hx fun c => ?_
  have hci : (c i : ℝ) ≤ ∑ j ∈ f.support, (c j : ℝ) :=
    Finset.single_le_sum
      (fun j _ => Nat.cast_nonneg (c j)) hi
  have hsqrt : Real.sqrt ((c i : ℝ) + 1)
      ≤ Real.sqrt (1 + ∑ j ∈ f.support, (c j : ℝ)) :=
    Real.sqrt_le_sqrt (by linarith)
  rw [abs_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right hsqrt (abs_nonneg _)

/-- Coordinate formula for smeared creation `a†(f)`. -/
noncomputable def smearedCreationFormula (f : ℕ →₀ ℝ)
    (x : OccupationHilbert) (c : ℕ →₀ ℕ) : ℝ :=
  ∑ i ∈ f.support, f i * creationFormulaAt i x c

/-- Coordinate formula for smeared annihilation `a(f)`. -/
noncomputable def smearedAnnihilationFormula (f : ℕ →₀ ℝ)
    (x : OccupationHilbert) (c : ℕ →₀ ℕ) : ℝ :=
  ∑ i ∈ f.support, f i * annihilationFormulaAt i x c

/-- Coordinate formula for the smeared field `φ(f)`. -/
noncomputable def smearedFieldFormula (f : ℕ →₀ ℝ)
    (x : OccupationHilbert) (c : ℕ →₀ ℕ) : ℝ :=
  ∑ i ∈ f.support, f i * fieldFormulaAt i x c

theorem smearedFieldFormula_eq_add (f : ℕ →₀ ℝ)
    (x : OccupationHilbert) (c : ℕ →₀ ℕ) :
    smearedFieldFormula f x c
      = smearedCreationFormula f x c
        + smearedAnnihilationFormula f x c := by
  unfold smearedFieldFormula smearedCreationFormula
    smearedAnnihilationFormula
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold fieldFormulaAt
  ring

theorem smearedCreationFormula_memℓp {f : ℕ →₀ ℝ}
    {x : OccupationHilbert} (hx : x ∈ smearedDomain f) :
    Memℓp (smearedCreationFormula f x) 2 := by
  apply Memℓp.finsetSum
  intro i hi
  exact (creationFormulaAt_memℓp
    (smearedDomain_le_fieldDomainAt hi hx)).const_mul (f i)

theorem smearedAnnihilationFormula_memℓp {f : ℕ →₀ ℝ}
    {x : OccupationHilbert} (hx : x ∈ smearedDomain f) :
    Memℓp (smearedAnnihilationFormula f x) 2 := by
  apply Memℓp.finsetSum
  intro i hi
  exact (annihilationFormulaAt_memℓp
    (smearedDomain_le_fieldDomainAt hi hx)).const_mul (f i)

theorem smearedFieldFormula_memℓp {f : ℕ →₀ ℝ}
    {x : OccupationHilbert} (hx : x ∈ smearedDomain f) :
    Memℓp (smearedFieldFormula f x) 2 := by
  apply Memℓp.finsetSum
  intro i hi
  exact (fieldFormulaAt_memℓp
    (smearedDomain_le_fieldDomainAt hi hx)).const_mul (f i)

/-- Smeared creation `a†(f)` on its weighted domain. -/
noncomputable abbrev smearedCreation (f : ℕ →₀ ℝ) :
    OccupationHilbert →ₗ.[ℝ] OccupationHilbert where
  domain := smearedDomain f
  toFun :=
    { toFun := fun x =>
        ⟨smearedCreationFormula f x.1,
          smearedCreationFormula_memℓp x.2⟩
      map_add' := by
        intro x y
        ext c
        simp only [lp.coeFn_add, Pi.add_apply,
          smearedCreationFormula]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        unfold creationFormulaAt
        by_cases hc : c i = 0 <;> simp [hc] <;> ring
      map_smul' := by
        intro r x
        ext c
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, smearedCreationFormula,
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        unfold creationFormulaAt
        by_cases hc : c i = 0 <;> simp [hc] <;> ring }

/-- Smeared annihilation `a(f)` on its weighted domain. -/
noncomputable abbrev smearedAnnihilation (f : ℕ →₀ ℝ) :
    OccupationHilbert →ₗ.[ℝ] OccupationHilbert where
  domain := smearedDomain f
  toFun :=
    { toFun := fun x =>
        ⟨smearedAnnihilationFormula f x.1,
          smearedAnnihilationFormula_memℓp x.2⟩
      map_add' := by
        intro x y
        ext c
        simp only [lp.coeFn_add, Pi.add_apply,
          smearedAnnihilationFormula]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp [annihilationFormulaAt]
        ring
      map_smul' := by
        intro r x
        ext c
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, smearedAnnihilationFormula,
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp [annihilationFormulaAt]
        ring }

/-- The represented (smeared) field `φ(f)` on its weighted
domain. -/
noncomputable abbrev smearedField (f : ℕ →₀ ℝ) :
    OccupationHilbert →ₗ.[ℝ] OccupationHilbert where
  domain := smearedDomain f
  toFun :=
    { toFun := fun x =>
        ⟨smearedFieldFormula f x.1,
          smearedFieldFormula_memℓp x.2⟩
      map_add' := by
        intro x y
        ext c
        simp only [lp.coeFn_add, Pi.add_apply,
          smearedFieldFormula]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        unfold fieldFormulaAt creationFormulaAt
          annihilationFormulaAt
        by_cases hc : c i = 0 <;> simp [hc] <;> ring
      map_smul' := by
        intro r x
        ext c
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, smearedFieldFormula,
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        unfold fieldFormulaAt creationFormulaAt
          annihilationFormulaAt
        by_cases hc : c i = 0 <;> simp [hc] <;> ring }

theorem smearedCreation_apply_apply (f : ℕ →₀ ℝ)
    (x : smearedDomain f) (c : ℕ →₀ ℕ) :
    smearedCreation f x c = smearedCreationFormula f x.1 c :=
  rfl

theorem smearedAnnihilation_apply_apply (f : ℕ →₀ ℝ)
    (x : smearedDomain f) (c : ℕ →₀ ℕ) :
    smearedAnnihilation f x c
      = smearedAnnihilationFormula f x.1 c :=
  rfl

theorem smearedField_apply_apply (f : ℕ →₀ ℝ)
    (x : smearedDomain f) (c : ℕ →₀ ℕ) :
    smearedField f x c = smearedFieldFormula f x.1 c :=
  rfl

theorem smearedCreation_eq_sum_attach (f : ℕ →₀ ℝ)
    (x : smearedDomain f) :
    smearedCreation f x
      = ∑ i ∈ f.support.attach, f i.1 • creationOperatorAt i.1
          ⟨x.1, smearedDomain_le_fieldDomainAt i.2 x.2⟩ := by
  ext c
  simp only [smearedCreation_apply_apply,
    smearedCreationFormula, lp.coeFn_sum, Finset.sum_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    creationOperatorAt_apply_apply]
  exact (Finset.sum_attach f.support
    (fun i => f i * creationFormulaAt i x.1 c)).symm

theorem smearedAnnihilation_eq_sum_attach (f : ℕ →₀ ℝ)
    (x : smearedDomain f) :
    smearedAnnihilation f x
      = ∑ i ∈ f.support.attach, f i.1
          • annihilationOperatorAt i.1
            ⟨x.1, smearedDomain_le_fieldDomainAt i.2 x.2⟩ := by
  ext c
  simp only [smearedAnnihilation_apply_apply,
    smearedAnnihilationFormula, lp.coeFn_sum, Finset.sum_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    annihilationOperatorAt_apply_apply]
  exact (Finset.sum_attach f.support
    (fun i => f i * annihilationFormulaAt i x.1 c)).symm

theorem smearedField_eq_sum_attach (f : ℕ →₀ ℝ)
    (x : smearedDomain f) :
    smearedField f x
      = ∑ i ∈ f.support.attach, f i.1 • fieldOperatorAt i.1
          ⟨x.1, smearedDomain_le_fieldDomainAt i.2 x.2⟩ := by
  ext c
  simp only [smearedField_apply_apply,
    smearedFieldFormula, lp.coeFn_sum, Finset.sum_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    fieldOperatorAt_apply_apply]
  exact (Finset.sum_attach f.support
    (fun i => f i * fieldFormulaAt i x.1 c)).symm

theorem smearedField_eq_add (f : ℕ →₀ ℝ)
    (x : smearedDomain f) :
    smearedField f x
      = smearedCreation f x + smearedAnnihilation f x := by
  ext c
  simp only [smearedField_apply_apply,
    smearedCreation_apply_apply, smearedAnnihilation_apply_apply,
    lp.coeFn_add, Pi.add_apply]
  exact smearedFieldFormula_eq_add f x.1 c

theorem smearedCreation_annihilation_inner (f : ℕ →₀ ℝ)
    (x y : smearedDomain f) :
    inner ℝ (smearedCreation f x) y.1
      = inner ℝ x.1 (smearedAnnihilation f y) := by
  rw [smearedCreation_eq_sum_attach,
    smearedAnnihilation_eq_sum_attach, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_left, real_inner_smul_right]
  have h := creationAt_annihilationAt_inner i.1
    ⟨x.1, smearedDomain_le_fieldDomainAt i.2 x.2⟩
    ⟨y.1, smearedDomain_le_fieldDomainAt i.2 y.2⟩
  congr 1

theorem smearedAnnihilation_creation_inner (f : ℕ →₀ ℝ)
    (x y : smearedDomain f) :
    inner ℝ (smearedAnnihilation f x) y.1
      = inner ℝ x.1 (smearedCreation f y) := by
  rw [smearedAnnihilation_eq_sum_attach,
    smearedCreation_eq_sum_attach, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_left, real_inner_smul_right]
  have h := annihilationAt_creationAt_inner i.1
    ⟨x.1, smearedDomain_le_fieldDomainAt i.2 x.2⟩
    ⟨y.1, smearedDomain_le_fieldDomainAt i.2 y.2⟩
  congr 1

theorem smearedField_symmetric (f : ℕ →₀ ℝ)
    (x y : smearedDomain f) :
    inner ℝ (smearedField f x) y.1
      = inner ℝ x.1 (smearedField f y) := by
  rw [smearedField_eq_sum_attach, smearedField_eq_sum_attach,
    sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_left, real_inner_smul_right]
  have h := fieldOperatorAt_symmetric i.1
    ⟨x.1, smearedDomain_le_fieldDomainAt i.2 x.2⟩
    ⟨y.1, smearedDomain_le_fieldDomainAt i.2 y.2⟩
  congr 1

theorem smearedField_isFormalAdjoint (f : ℕ →₀ ℝ) :
    (smearedField f).IsFormalAdjoint (smearedField f) :=
  fun x y => smearedField_symmetric f x y

theorem smearedCreation_mem_finiteSupportDomain (f : ℕ →₀ ℝ)
    {x : OccupationHilbert} (hx : x ∈ finiteSupportDomain)
    (hxd : x ∈ smearedDomain f) :
    smearedCreation f ⟨x, hxd⟩ ∈ finiteSupportDomain := by
  rw [smearedCreation_eq_sum_attach]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _
    (creationOperatorAt_mem_finiteSupportDomain i.1 hx
      (smearedDomain_le_fieldDomainAt i.2 hxd))

theorem smearedAnnihilation_mem_finiteSupportDomain
    (f : ℕ →₀ ℝ)
    {x : OccupationHilbert} (hx : x ∈ finiteSupportDomain)
    (hxd : x ∈ smearedDomain f) :
    smearedAnnihilation f ⟨x, hxd⟩ ∈ finiteSupportDomain := by
  rw [smearedAnnihilation_eq_sum_attach]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _
    (annihilationOperatorAt_mem_finiteSupportDomain i.1 hx
      (smearedDomain_le_fieldDomainAt i.2 hxd))

theorem smearedField_mem_finiteSupportDomain (f : ℕ →₀ ℝ)
    {x : OccupationHilbert} (hx : x ∈ finiteSupportDomain)
    (hxd : x ∈ smearedDomain f) :
    smearedField f ⟨x, hxd⟩ ∈ finiteSupportDomain := by
  rw [smearedField_eq_sum_attach]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _
    (fieldOperatorAt_mem_finiteSupportDomain i.1 hx
      (smearedDomain_le_fieldDomainAt i.2 hxd))

/-! ## Linearity in the test sequence on the common core -/

theorem smearedFieldFormula_eq_sum_of_subset
    {f : ℕ →₀ ℝ} {s : Finset ℕ} (hf : f.support ⊆ s)
    (x : OccupationHilbert) (c : ℕ →₀ ℕ) :
    smearedFieldFormula f x c
      = ∑ i ∈ s, f i * fieldFormulaAt i x c := by
  unfold smearedFieldFormula
  apply Finset.sum_subset hf
  intro i _ hi
  simp [Finsupp.notMem_support_iff.mp hi]

theorem smearedCreationFormula_eq_sum_of_subset
    {f : ℕ →₀ ℝ} {s : Finset ℕ} (hf : f.support ⊆ s)
    (x : OccupationHilbert) (c : ℕ →₀ ℕ) :
    smearedCreationFormula f x c
      = ∑ i ∈ s, f i * creationFormulaAt i x c := by
  unfold smearedCreationFormula
  apply Finset.sum_subset hf
  intro i _ hi
  simp [Finsupp.notMem_support_iff.mp hi]

theorem smearedAnnihilationFormula_eq_sum_of_subset
    {f : ℕ →₀ ℝ} {s : Finset ℕ} (hf : f.support ⊆ s)
    (x : OccupationHilbert) (c : ℕ →₀ ℕ) :
    smearedAnnihilationFormula f x c
      = ∑ i ∈ s, f i * annihilationFormulaAt i x c := by
  unfold smearedAnnihilationFormula
  apply Finset.sum_subset hf
  intro i _ hi
  simp [Finsupp.notMem_support_iff.mp hi]

theorem smearedField_add_on_core (f g : ℕ →₀ ℝ)
    {x : OccupationHilbert} (hx : x ∈ finiteSupportDomain) :
    smearedField (f + g)
        ⟨x, finite_le_smearedDomain (f + g) hx⟩
      = smearedField f ⟨x, finite_le_smearedDomain f hx⟩
        + smearedField g ⟨x, finite_le_smearedDomain g hx⟩ := by
  ext c
  simp only [smearedField_apply_apply, lp.coeFn_add,
    Pi.add_apply]
  set s := (f + g).support ∪ f.support ∪ g.support with hs
  rw [smearedFieldFormula_eq_sum_of_subset
      (f := f + g) (s := s)
      (Finset.Subset.trans Finset.subset_union_left
        Finset.subset_union_left),
    smearedFieldFormula_eq_sum_of_subset
      (f := f) (s := s)
      (Finset.Subset.trans Finset.subset_union_right
        Finset.subset_union_left),
    smearedFieldFormula_eq_sum_of_subset
      (f := g) (s := s) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [add_mul]

theorem smearedCreation_add_on_core (f g : ℕ →₀ ℝ)
    {x : OccupationHilbert} (hx : x ∈ finiteSupportDomain) :
    smearedCreation (f + g)
        ⟨x, finite_le_smearedDomain (f + g) hx⟩
      = smearedCreation f ⟨x, finite_le_smearedDomain f hx⟩
        + smearedCreation g ⟨x, finite_le_smearedDomain g hx⟩ := by
  ext c
  simp only [smearedCreation_apply_apply, lp.coeFn_add,
    Pi.add_apply]
  set s := (f + g).support ∪ f.support ∪ g.support with hs
  rw [smearedCreationFormula_eq_sum_of_subset
      (f := f + g) (s := s)
      (Finset.Subset.trans Finset.subset_union_left
        Finset.subset_union_left),
    smearedCreationFormula_eq_sum_of_subset
      (f := f) (s := s)
      (Finset.Subset.trans Finset.subset_union_right
        Finset.subset_union_left),
    smearedCreationFormula_eq_sum_of_subset
      (f := g) (s := s) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [add_mul]

theorem smearedAnnihilation_add_on_core (f g : ℕ →₀ ℝ)
    {x : OccupationHilbert} (hx : x ∈ finiteSupportDomain) :
    smearedAnnihilation (f + g)
        ⟨x, finite_le_smearedDomain (f + g) hx⟩
      = smearedAnnihilation f
          ⟨x, finite_le_smearedDomain f hx⟩
        + smearedAnnihilation g
          ⟨x, finite_le_smearedDomain g hx⟩ := by
  ext c
  simp only [smearedAnnihilation_apply_apply, lp.coeFn_add,
    Pi.add_apply]
  set s := (f + g).support ∪ f.support ∪ g.support with hs
  rw [smearedAnnihilationFormula_eq_sum_of_subset
      (f := f + g) (s := s)
      (Finset.Subset.trans Finset.subset_union_left
        Finset.subset_union_left),
    smearedAnnihilationFormula_eq_sum_of_subset
      (f := f) (s := s)
      (Finset.Subset.trans Finset.subset_union_right
        Finset.subset_union_left),
    smearedAnnihilationFormula_eq_sum_of_subset
      (f := g) (s := s) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [add_mul]

theorem smearedField_smul_on_core (r : ℝ) (f : ℕ →₀ ℝ)
    {x : OccupationHilbert} (hx : x ∈ finiteSupportDomain) :
    smearedField (r • f)
        ⟨x, finite_le_smearedDomain (r • f) hx⟩
      = r • smearedField f ⟨x, finite_le_smearedDomain f hx⟩ := by
  ext c
  simp only [smearedField_apply_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [smearedFieldFormula_eq_sum_of_subset
      (f := r • f) (s := f.support)
      Finsupp.support_smul,
    smearedFieldFormula, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp
  ring

theorem smearedField_zero_on_core
    {x : OccupationHilbert} (hx : x ∈ finiteSupportDomain) :
    smearedField (0 : ℕ →₀ ℝ)
        ⟨x, finite_le_smearedDomain 0 hx⟩ = 0 := by
  ext c
  simp [smearedField_apply_apply, smearedFieldFormula]

theorem smearedField_single_on_core (i : ℕ) (a : ℝ)
    {x : OccupationHilbert} (hx : x ∈ finiteSupportDomain) :
    smearedField (Finsupp.single i a)
        ⟨x, finite_le_smearedDomain (Finsupp.single i a) hx⟩
      = a • fieldOperatorAt i
          ⟨x, finite_le_fieldDomainAt i hx⟩ := by
  ext c
  simp only [smearedField_apply_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, fieldOperatorAt_apply_apply]
  rw [smearedFieldFormula_eq_sum_of_subset
      (f := Finsupp.single i a) (s := {i})
      Finsupp.support_single_subset]
  simp

/-- The represented field at a single mode with unit test
sequence is exactly that mode's field operator. -/
theorem smearedField_single_one (i : ℕ) :
    smearedField (Finsupp.single i 1) = fieldOperatorAt i := by
  apply LinearPMap.ext
  · show smearedDomain (Finsupp.single i 1) = fieldDomainAt i
    unfold smearedDomain fieldDomainAt
    congr 1
    funext c
    rw [Finsupp.support_single i one_ne_zero]
    simp
    rw [add_comm]
  · intro x _ _
    ext c
    simp only [smearedField_apply_apply,
      fieldOperatorAt_apply_apply]
    rw [smearedFieldFormula_eq_sum_of_subset
        (f := Finsupp.single i 1) (s := {i})
        Finsupp.support_single_subset]
    simp

/-! ## CCR coordinate pair identities -/

/-- Coordinate of `aᵢ aⱼ† x` at `c`. -/
noncomputable def annCreationCoord (i j : ℕ)
    (x : OccupationHilbert) (c : ℕ →₀ ℕ) : ℝ :=
  Real.sqrt ((c i : ℝ) + 1) * creationFormulaAt j x (raiseAt i c)

/-- Coordinate of `aᵢ† aⱼ x` at `c`. -/
noncomputable def creationAnnCoord (i j : ℕ)
    (x : OccupationHilbert) (c : ℕ →₀ ℕ) : ℝ :=
  if c i = 0 then 0
  else Real.sqrt (c i) * annihilationFormulaAt j x (lowerAt i c)

/-- Coordinate of `aᵢ aⱼ x` at `c`. -/
noncomputable def annAnnCoord (i j : ℕ)
    (x : OccupationHilbert) (c : ℕ →₀ ℕ) : ℝ :=
  Real.sqrt ((c i : ℝ) + 1)
    * annihilationFormulaAt j x (raiseAt i c)

/-- Coordinate of `aᵢ† aⱼ† x` at `c`. -/
noncomputable def creationCreationCoord (i j : ℕ)
    (x : OccupationHilbert) (c : ℕ →₀ ℕ) : ℝ :=
  if c i = 0 then 0
  else Real.sqrt (c i) * creationFormulaAt j x (lowerAt i c)

/-- Coordinate of `φᵢ φⱼ x` at `c`, as the four pair terms. -/
noncomputable def fieldPairCoord (i j : ℕ)
    (x : OccupationHilbert) (c : ℕ →₀ ℕ) : ℝ :=
  creationCreationCoord i j x c + creationAnnCoord i j x c
    + annCreationCoord i j x c + annAnnCoord i j x c

/-- The one-mode-pair CCR at coordinate level:
`aᵢaⱼ† - aⱼ†aᵢ = δᵢⱼ`. -/
theorem annCreationCoord_sub_creationAnnCoord (i j : ℕ)
    (x : OccupationHilbert) (c : ℕ →₀ ℕ) :
    annCreationCoord i j x c - creationAnnCoord j i x c
      = if i = j then x c else 0 := by
  by_cases hij : i = j
  · subst hij
    have hraise_ne : raiseAt i c i ≠ 0 := by
      rw [raiseAt_apply_self]; omega
    by_cases hc : c i = 0
    · simp [annCreationCoord, creationAnnCoord,
        creationFormulaAt, annihilationFormulaAt, hc,
        hraise_ne, lowerAt_raiseAt, raiseAt_apply_self]
    · have hcast : (((lowerAt i c) i : ℕ) : ℝ) + 1
          = (c i : ℝ) := by
        rw [lowerAt_apply_self,
          Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hc)]
        push_cast
        ring
      simp only [annCreationCoord, creationAnnCoord,
        creationFormulaAt, annihilationFormulaAt, hc,
        ↓reduceIte, hraise_ne, lowerAt_raiseAt,
        raiseAt_apply_self, raiseAt_lowerAt hc, hcast,
        if_pos rfl, show ¬ c i + 1 = 0 by omega,
        Nat.cast_add, Nat.cast_one]
      have h1 : Real.sqrt ((c i : ℝ) + 1)
          * Real.sqrt ((c i : ℝ) + 1) = (c i : ℝ) + 1 :=
        Real.mul_self_sqrt (by positivity)
      have h2 : Real.sqrt (c i : ℝ) * Real.sqrt (c i : ℝ)
          = (c i : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg _)
      have e1 : Real.sqrt ((c i : ℝ) + 1)
            * (Real.sqrt ((c i : ℝ) + 1) * x c)
          = ((c i : ℝ) + 1) * x c := by
        rw [← mul_assoc, h1]
      have e2 : Real.sqrt (c i : ℝ)
            * (Real.sqrt (c i : ℝ) * x c)
          = (c i : ℝ) * x c := by
        rw [← mul_assoc, h2]
      rw [e1, e2]
      ring
  · have hraise_j : raiseAt i c j = c j :=
      raiseAt_apply_ne (Ne.symm hij) c
    have hlower_i : lowerAt j c i = c i :=
      lowerAt_apply_ne hij c
    have hcomm : lowerAt j (raiseAt i c)
        = raiseAt i (lowerAt j c) :=
      lowerAt_raiseAt_comm (Ne.symm hij) c
    by_cases hc : c j = 0
    · simp [annCreationCoord, creationAnnCoord,
        creationFormulaAt, hc, hraise_j, hij]
    · simp only [annCreationCoord, creationAnnCoord,
        creationFormulaAt, annihilationFormulaAt, hc,
        ↓reduceIte, hraise_j, hlower_i, hcomm, ite_eq_right hij]
      ring

theorem annAnnCoord_comm (i j : ℕ)
    (x : OccupationHilbert) (c : ℕ →₀ ℕ) :
    annAnnCoord i j x c = annAnnCoord j i x c := by
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [annAnnCoord, annihilationFormulaAt,
      raiseAt_apply_ne (Ne.symm hij) c,
      raiseAt_apply_ne hij c, raiseAt_comm]
    ring

theorem creationCreationCoord_comm (i j : ℕ)
    (x : OccupationHilbert) (c : ℕ →₀ ℕ) :
    creationCreationCoord i j x c
      = creationCreationCoord j i x c := by
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases hi : c i = 0
    · by_cases hj : c j = 0
      · simp [creationCreationCoord, hi, hj]
      · simp [creationCreationCoord, creationFormulaAt, hi, hj,
          lowerAt_apply_ne hij c]
    · by_cases hj : c j = 0
      · simp [creationCreationCoord, creationFormulaAt, hi, hj,
          lowerAt_apply_ne (Ne.symm hij) c]
      · simp only [creationCreationCoord, creationFormulaAt,
          hi, hj, ↓reduceIte, lowerAt_apply_ne hij c,
          lowerAt_apply_ne (Ne.symm hij) c, lowerAt_comm]
        ring

/-- Field pair coordinates commute: `φᵢφⱼ = φⱼφᵢ` at
coordinate level. The two CCR deltas cancel. -/
theorem fieldPairCoord_comm (i j : ℕ)
    (x : OccupationHilbert) (c : ℕ →₀ ℕ) :
    fieldPairCoord i j x c = fieldPairCoord j i x c := by
  have h1 := annCreationCoord_sub_creationAnnCoord i j x c
  have h2 := annCreationCoord_sub_creationAnnCoord j i x c
  have hδ : (if i = j then x c else (0 : ℝ))
      = (if j = i then x c else 0) := by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  unfold fieldPairCoord
  linear_combination h1 - h2 + hδ
    + creationCreationCoord_comm i j x c
    + annAnnCoord_comm i j x c

/-! ## Smeared commutators on the finite-support core -/

theorem annihilationFormulaAt_smearedCreation (i : ℕ)
    (g : ℕ →₀ ℝ) {x : OccupationHilbert}
    (hx : x ∈ smearedDomain g) (c : ℕ →₀ ℕ) :
    annihilationFormulaAt i (smearedCreation g ⟨x, hx⟩) c
      = ∑ j ∈ g.support, g j * annCreationCoord i j x c := by
  unfold annihilationFormulaAt annCreationCoord
  rw [smearedCreation_apply_apply, smearedCreationFormula,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem creationFormulaAt_smearedAnnihilation (j : ℕ)
    (f : ℕ →₀ ℝ) {x : OccupationHilbert}
    (hx : x ∈ smearedDomain f) (c : ℕ →₀ ℕ) :
    creationFormulaAt j (smearedAnnihilation f ⟨x, hx⟩) c
      = ∑ i ∈ f.support, f i * creationAnnCoord j i x c := by
  unfold creationFormulaAt creationAnnCoord
  by_cases hc : c j = 0
  · simp [hc]
  · simp only [hc, ↓reduceIte, smearedAnnihilation_apply_apply,
      smearedAnnihilationFormula, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold annihilationFormulaAt
    ring

theorem annihilationFormulaAt_smearedAnnihilation (i : ℕ)
    (g : ℕ →₀ ℝ) {x : OccupationHilbert}
    (hx : x ∈ smearedDomain g) (c : ℕ →₀ ℕ) :
    annihilationFormulaAt i (smearedAnnihilation g ⟨x, hx⟩) c
      = ∑ j ∈ g.support, g j * annAnnCoord i j x c := by
  unfold annihilationFormulaAt annAnnCoord
  rw [smearedAnnihilation_apply_apply,
    smearedAnnihilationFormula, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem creationFormulaAt_smearedCreation (i : ℕ)
    (g : ℕ →₀ ℝ) {x : OccupationHilbert}
    (hx : x ∈ smearedDomain g) (c : ℕ →₀ ℕ) :
    creationFormulaAt i (smearedCreation g ⟨x, hx⟩) c
      = ∑ j ∈ g.support, g j
          * creationCreationCoord i j x c := by
  unfold creationFormulaAt creationCreationCoord
  by_cases hc : c i = 0
  · simp [hc]
  · simp only [hc, ↓reduceIte, smearedCreation_apply_apply,
      smearedCreationFormula, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold creationFormulaAt
    by_cases hj : lowerAt i c j = 0 <;> simp [hj] <;> ring

theorem fieldFormulaAt_smearedField (i : ℕ)
    (g : ℕ →₀ ℝ) {x : OccupationHilbert}
    (hx : x ∈ smearedDomain g) (c : ℕ →₀ ℕ) :
    fieldFormulaAt i (smearedField g ⟨x, hx⟩) c
      = ∑ j ∈ g.support, g j * fieldPairCoord i j x c := by
  have hcreation : creationFormulaAt i
        (smearedField g ⟨x, hx⟩) c
      = ∑ j ∈ g.support, g j
          * (creationCreationCoord i j x c
            + creationAnnCoord i j x c) := by
    unfold creationFormulaAt creationCreationCoord
      creationAnnCoord
    by_cases hc : c i = 0
    · simp [hc]
    · simp only [hc, ↓reduceIte, smearedField_apply_apply,
        smearedFieldFormula, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold fieldFormulaAt creationFormulaAt
        annihilationFormulaAt
      by_cases hj : lowerAt i c j = 0 <;> simp [hj] <;> ring
  have hannihilation : annihilationFormulaAt i
        (smearedField g ⟨x, hx⟩) c
      = ∑ j ∈ g.support, g j
          * (annCreationCoord i j x c
            + annAnnCoord i j x c) := by
    unfold annihilationFormulaAt annCreationCoord annAnnCoord
    rw [smearedField_apply_apply, smearedFieldFormula,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold fieldFormulaAt
    ring
  unfold fieldFormulaAt fieldPairCoord
  rw [hcreation, hannihilation, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Double-sum commutator algebra for smeared coordinates. -/
theorem smeared_commutator_coord (f g : ℕ →₀ ℝ)
    (F G : ℕ → ℕ → ℝ) :
    (∑ i ∈ f.support, f i
        * (∑ j ∈ g.support, g j * F i j))
      - (∑ j ∈ g.support, g j
          * (∑ i ∈ f.support, f i * G j i))
      = ∑ i ∈ f.support, ∑ j ∈ g.support,
          f i * g j * (F i j - G j i) := by
  have hfirst : (∑ i ∈ f.support, f i
        * (∑ j ∈ g.support, g j * F i j))
      = ∑ i ∈ f.support, ∑ j ∈ g.support,
          f i * g j * F i j := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hsecond : (∑ j ∈ g.support, g j
        * (∑ i ∈ f.support, f i * G j i))
      = ∑ i ∈ f.support, ∑ j ∈ g.support,
          f i * g j * G j i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hfirst, hsecond, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- **CCR**: `[a(f), a†(g)] = ⟨f,g⟩` on the
finite-support core. -/
theorem smearedAnnihilation_smearedCreation_sub
    (f g : ℕ →₀ ℝ)
    {x : OccupationHilbert} (hx : x ∈ finiteSupportDomain) :
    smearedAnnihilation f
        ⟨smearedCreation g ⟨x, finite_le_smearedDomain g hx⟩,
          finite_le_smearedDomain f
            (smearedCreation_mem_finiteSupportDomain g hx
              (finite_le_smearedDomain g hx))⟩
      - smearedCreation g
          ⟨smearedAnnihilation f
              ⟨x, finite_le_smearedDomain f hx⟩,
            finite_le_smearedDomain g
              (smearedAnnihilation_mem_finiteSupportDomain f hx
                (finite_le_smearedDomain f hx))⟩
      = testInner f g • x := by
  ext c
  simp only [lp.coeFn_sub, Pi.sub_apply,
    smearedAnnihilation_apply_apply, smearedCreation_apply_apply,
    smearedAnnihilationFormula, smearedCreationFormula,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [show (∑ i ∈ f.support, f i
        * annihilationFormulaAt i
            (smearedCreation g ⟨x, finite_le_smearedDomain g hx⟩)
            c)
      = ∑ i ∈ f.support, f i
          * (∑ j ∈ g.support, g j * annCreationCoord i j x c)
    from Finset.sum_congr rfl fun i _ => by
      rw [annihilationFormulaAt_smearedCreation],
    show (∑ j ∈ g.support, g j
        * creationFormulaAt j
            (smearedAnnihilation f
              ⟨x, finite_le_smearedDomain f hx⟩) c)
      = ∑ j ∈ g.support, g j
          * (∑ i ∈ f.support, f i * creationAnnCoord j i x c)
    from Finset.sum_congr rfl fun j _ => by
      rw [creationFormulaAt_smearedAnnihilation],
    smeared_commutator_coord]
  have hinner : ∀ i : ℕ,
      (∑ j ∈ g.support, f i * g j
          * (annCreationCoord i j x c
            - creationAnnCoord j i x c))
        = f i * g i * x c := by
    intro i
    by_cases hi : i ∈ g.support
    · rw [Finset.sum_eq_single i]
      · rw [annCreationCoord_sub_creationAnnCoord]
        simp
      · intro j _ hji
        rw [annCreationCoord_sub_creationAnnCoord]
        simp [Ne.symm hji]
      · intro hcon
        exact absurd hi hcon
    · have hgi : g i = 0 := Finsupp.notMem_support_iff.mp hi
      rw [hgi, mul_zero, zero_mul]
      apply Finset.sum_eq_zero
      intro j hj
      have hji : i ≠ j := by
        intro h
        exact hi (h ▸ hj)
      rw [annCreationCoord_sub_creationAnnCoord]
      simp [hji]
  rw [Finset.sum_congr rfl (fun i _ => hinner i)]
  unfold testInner
  rw [Finset.sum_mul]

/-- `[a(f), a(g)] = 0` on the finite-support core. -/
theorem smearedAnnihilation_comm (f g : ℕ →₀ ℝ)
    {x : OccupationHilbert} (hx : x ∈ finiteSupportDomain) :
    smearedAnnihilation f
        ⟨smearedAnnihilation g ⟨x, finite_le_smearedDomain g hx⟩,
          finite_le_smearedDomain f
            (smearedAnnihilation_mem_finiteSupportDomain g hx
              (finite_le_smearedDomain g hx))⟩
      = smearedAnnihilation g
          ⟨smearedAnnihilation f
              ⟨x, finite_le_smearedDomain f hx⟩,
            finite_le_smearedDomain g
              (smearedAnnihilation_mem_finiteSupportDomain f hx
                (finite_le_smearedDomain f hx))⟩ := by
  ext c
  simp only [smearedAnnihilation_apply_apply,
    smearedAnnihilationFormula]
  rw [show (∑ i ∈ f.support, f i
        * annihilationFormulaAt i
            (smearedAnnihilation g
              ⟨x, finite_le_smearedDomain g hx⟩) c)
      = ∑ i ∈ f.support, f i
          * (∑ j ∈ g.support, g j * annAnnCoord i j x c)
    from Finset.sum_congr rfl fun i _ => by
      rw [annihilationFormulaAt_smearedAnnihilation],
    show (∑ j ∈ g.support, g j
        * annihilationFormulaAt j
            (smearedAnnihilation f
              ⟨x, finite_le_smearedDomain f hx⟩) c)
      = ∑ j ∈ g.support, g j
          * (∑ i ∈ f.support, f i * annAnnCoord j i x c)
    from Finset.sum_congr rfl fun j _ => by
      rw [annihilationFormulaAt_smearedAnnihilation]]
  have h := smeared_commutator_coord f g
    (fun i j => annAnnCoord i j x c)
    (fun j i => annAnnCoord j i x c)
  have hzero : (∑ i ∈ f.support, ∑ j ∈ g.support,
        f i * g j * (annAnnCoord i j x c
          - annAnnCoord j i x c)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rw [annAnnCoord_comm, sub_self, mul_zero]
  linarith [h, hzero]

/-- `[a†(f), a†(g)] = 0` on the finite-support core. -/
theorem smearedCreation_comm (f g : ℕ →₀ ℝ)
    {x : OccupationHilbert} (hx : x ∈ finiteSupportDomain) :
    smearedCreation f
        ⟨smearedCreation g ⟨x, finite_le_smearedDomain g hx⟩,
          finite_le_smearedDomain f
            (smearedCreation_mem_finiteSupportDomain g hx
              (finite_le_smearedDomain g hx))⟩
      = smearedCreation g
          ⟨smearedCreation f ⟨x, finite_le_smearedDomain f hx⟩,
            finite_le_smearedDomain g
              (smearedCreation_mem_finiteSupportDomain f hx
                (finite_le_smearedDomain f hx))⟩ := by
  ext c
  simp only [smearedCreation_apply_apply,
    smearedCreationFormula]
  rw [show (∑ i ∈ f.support, f i
        * creationFormulaAt i
            (smearedCreation g ⟨x, finite_le_smearedDomain g hx⟩)
            c)
      = ∑ i ∈ f.support, f i
          * (∑ j ∈ g.support, g j
              * creationCreationCoord i j x c)
    from Finset.sum_congr rfl fun i _ => by
      rw [creationFormulaAt_smearedCreation],
    show (∑ j ∈ g.support, g j
        * creationFormulaAt j
            (smearedCreation f ⟨x, finite_le_smearedDomain f hx⟩)
            c)
      = ∑ j ∈ g.support, g j
          * (∑ i ∈ f.support, f i
              * creationCreationCoord j i x c)
    from Finset.sum_congr rfl fun j _ => by
      rw [creationFormulaAt_smearedCreation]]
  have h := smeared_commutator_coord f g
    (fun i j => creationCreationCoord i j x c)
    (fun j i => creationCreationCoord j i x c)
  have hzero : (∑ i ∈ f.support, ∑ j ∈ g.support,
        f i * g j * (creationCreationCoord i j x c
          - creationCreationCoord j i x c)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rw [creationCreationCoord_comm, sub_self, mul_zero]
  linarith [h, hzero]

/-- `[φ(f), φ(g)] = 0` on the finite-support core: the
represented real fields commute. -/
theorem smearedField_comm (f g : ℕ →₀ ℝ)
    {x : OccupationHilbert} (hx : x ∈ finiteSupportDomain) :
    smearedField f
        ⟨smearedField g ⟨x, finite_le_smearedDomain g hx⟩,
          finite_le_smearedDomain f
            (smearedField_mem_finiteSupportDomain g hx
              (finite_le_smearedDomain g hx))⟩
      = smearedField g
          ⟨smearedField f ⟨x, finite_le_smearedDomain f hx⟩,
            finite_le_smearedDomain g
              (smearedField_mem_finiteSupportDomain f hx
                (finite_le_smearedDomain f hx))⟩ := by
  ext c
  simp only [smearedField_apply_apply, smearedFieldFormula]
  rw [show (∑ i ∈ f.support, f i
        * fieldFormulaAt i
            (smearedField g ⟨x, finite_le_smearedDomain g hx⟩) c)
      = ∑ i ∈ f.support, f i
          * (∑ j ∈ g.support, g j * fieldPairCoord i j x c)
    from Finset.sum_congr rfl fun i _ => by
      rw [fieldFormulaAt_smearedField],
    show (∑ j ∈ g.support, g j
        * fieldFormulaAt j
            (smearedField f ⟨x, finite_le_smearedDomain f hx⟩) c)
      = ∑ j ∈ g.support, g j
          * (∑ i ∈ f.support, f i * fieldPairCoord j i x c)
    from Finset.sum_congr rfl fun j _ => by
      rw [fieldFormulaAt_smearedField]]
  have h := smeared_commutator_coord f g
    (fun i j => fieldPairCoord i j x c)
    (fun j i => fieldPairCoord j i x c)
  have hzero : (∑ i ∈ f.support, ∑ j ∈ g.support,
        f i * g j * (fieldPairCoord i j x c
          - fieldPairCoord j i x c)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rw [fieldPairCoord_comm, sub_self, mul_zero]
  linarith [h, hzero]

/-! ## Vacuum, expectation, two-point function -/

/-- The occupation vacuum `Ω = e₀`. -/
noncomputable def occupationVacuum : OccupationHilbert :=
  lp.single 2 (0 : ℕ →₀ ℕ) 1

theorem occupationVacuum_mem_finiteSupportDomain :
    occupationVacuum ∈ finiteSupportDomain := by
  apply Set.Finite.subset (Set.finite_singleton (0 : ℕ →₀ ℕ))
  intro c hc
  simp only [Function.mem_support, ne_eq, occupationVacuum,
    lp.single_apply] at hc
  by_contra hne
  simp only [Set.mem_singleton_iff] at hne
  exact hc (by simp [hne])

theorem occupationVacuum_norm : ‖occupationVacuum‖ = 1 := by
  simp [occupationVacuum, lp.norm_single]

theorem inner_occupationVacuum_self :
    inner ℝ occupationVacuum occupationVacuum = 1 := by
  simp [occupationVacuum]

theorem annihilationOperatorAt_vacuum (i : ℕ)
    (hxd : occupationVacuum ∈ fieldDomainAt i) :
    annihilationOperatorAt i ⟨occupationVacuum, hxd⟩ = 0 := by
  have h : (⟨occupationVacuum, hxd⟩ : fieldDomainAt i)
      = ⟨lp.single 2 (0 : ℕ →₀ ℕ) 1,
          single_mem_fieldDomainAt i 0 1⟩ := rfl
  rw [h, annihilationOperatorAt_single]
  simp

theorem creationOperatorAt_vacuum (i : ℕ)
    (hxd : occupationVacuum ∈ fieldDomainAt i) :
    creationOperatorAt i ⟨occupationVacuum, hxd⟩
      = lp.single 2 (Finsupp.single i 1) 1 := by
  have h : (⟨occupationVacuum, hxd⟩ : fieldDomainAt i)
      = ⟨lp.single 2 (0 : ℕ →₀ ℕ) 1,
          single_mem_fieldDomainAt i 0 1⟩ := rfl
  rw [h, creationOperatorAt_single]
  simp [raiseAt_zero]

theorem fieldOperatorAt_vacuum (i : ℕ)
    (hxd : occupationVacuum ∈ fieldDomainAt i) :
    fieldOperatorAt i ⟨occupationVacuum, hxd⟩
      = lp.single 2 (Finsupp.single i 1) 1 := by
  rw [fieldOperatorAt_eq_add, creationOperatorAt_vacuum,
    annihilationOperatorAt_vacuum, add_zero]

theorem smearedAnnihilation_vacuum (f : ℕ →₀ ℝ)
    (hxd : occupationVacuum ∈ smearedDomain f) :
    smearedAnnihilation f ⟨occupationVacuum, hxd⟩ = 0 := by
  rw [smearedAnnihilation_eq_sum_attach]
  apply Finset.sum_eq_zero
  intro i _
  rw [annihilationOperatorAt_vacuum, smul_zero]

theorem smearedCreation_vacuum (f : ℕ →₀ ℝ)
    (hxd : occupationVacuum ∈ smearedDomain f) :
    smearedCreation f ⟨occupationVacuum, hxd⟩
      = ∑ i ∈ f.support.attach, f i.1
          • lp.single 2 (Finsupp.single i.1 1) 1 := by
  rw [smearedCreation_eq_sum_attach]
  apply Finset.sum_congr rfl
  intro i _
  rw [creationOperatorAt_vacuum]

theorem smearedField_vacuum (f : ℕ →₀ ℝ)
    (hxd : occupationVacuum ∈ smearedDomain f) :
    smearedField f ⟨occupationVacuum, hxd⟩
      = ∑ i ∈ f.support.attach, f i.1
          • lp.single 2 (Finsupp.single i.1 1) 1 := by
  rw [smearedField_eq_sum_attach]
  apply Finset.sum_congr rfl
  intro i _
  rw [fieldOperatorAt_vacuum]

theorem inner_single_single_one (a b : ℕ →₀ ℕ) :
    inner ℝ (lp.single 2 a (1 : ℝ) : OccupationHilbert)
      (lp.single 2 b 1)
      = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst h
    simp
  · simp [lp.inner_single_left, lp.single_apply,
      Pi.single_eq_of_ne h, h]

theorem single_one_injective :
    Function.Injective (fun i : ℕ => Finsupp.single i 1) := by
  intro i j h
  by_contra hij
  have hi := congrFun (congrArg DFunLike.coe h) i
  simp [hij] at hi

/-- Vacuum expectation vanishes: `⟨Ω, φ(f)Ω⟩ = 0`. -/
theorem inner_vacuum_smearedField_vacuum (f : ℕ →₀ ℝ)
    (hxd : occupationVacuum ∈ smearedDomain f) :
    inner ℝ occupationVacuum
        (smearedField f ⟨occupationVacuum, hxd⟩) = 0 := by
  rw [smearedField_vacuum, inner_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [real_inner_smul_right]
  have hne : (0 : ℕ →₀ ℕ) ≠ Finsupp.single i.1 1 := by
    intro h
    have hi := congrFun (congrArg DFunLike.coe h) i.1
    simp at hi
  have hinner : inner ℝ occupationVacuum
      (lp.single 2 (Finsupp.single i.1 1) (1 : ℝ)) = 0 := by
    unfold occupationVacuum
    rw [inner_single_single_one, ite_eq_right hne]
  rw [hinner, mul_zero]

theorem sum_ite_testInner (f g : ℕ →₀ ℝ) :
    (∑ i ∈ f.support, ∑ j ∈ g.support,
        f i * g j * (if i = j then (1 : ℝ) else 0))
      = testInner f g := by
  unfold testInner
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ g.support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hcon
      exact absurd hi hcon
  · have hgi : g i = 0 := Finsupp.notMem_support_iff.mp hi
    rw [hgi, mul_zero]
    apply Finset.sum_eq_zero
    intro j hj
    have hji : i ≠ j := fun h => hi (h ▸ hj)
    simp [hji]

/-- `⟨φ(f)Ω, φ(g)Ω⟩ = ⟨f,g⟩`. -/
theorem inner_smearedField_vacuum_smearedField_vacuum
    (f g : ℕ →₀ ℝ)
    (hfd : occupationVacuum ∈ smearedDomain f)
    (hgd : occupationVacuum ∈ smearedDomain g) :
    inner ℝ (smearedField f ⟨occupationVacuum, hfd⟩)
        (smearedField g ⟨occupationVacuum, hgd⟩)
      = testInner f g := by
  rw [smearedField_vacuum, smearedField_vacuum, sum_inner]
  have hterm : ∀ i : f.support,
      inner ℝ (f i.1 • lp.single 2 (Finsupp.single i.1 1) 1
            : OccupationHilbert)
          (∑ j ∈ g.support.attach, g j.1
            • lp.single 2 (Finsupp.single j.1 1) 1)
        = ∑ j ∈ g.support, f i.1 * g j
            * (if i.1 = j then (1 : ℝ) else 0) := by
    intro i
    rw [inner_sum, ← Finset.sum_attach g.support
      (fun j => f i.1 * g j
        * (if i.1 = j then (1 : ℝ) else 0))]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_smul_left, real_inner_smul_right,
      inner_single_single_one]
    by_cases hij : i.1 = j.1
    · simp [hij]
    · have hne : Finsupp.single i.1 1
          ≠ Finsupp.single j.1 1 :=
        fun h => hij (single_one_injective h)
      simp [hij, hne]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  exact (Finset.sum_attach f.support
    (fun i => ∑ j ∈ g.support, f i * g j
      * (if i = j then (1 : ℝ) else 0))).trans
    (sum_ite_testInner f g)

/-- `‖φ(f)Ω‖² = ∑ᵢ fᵢ²`. -/
theorem smearedField_vacuum_norm_sq (f : ℕ →₀ ℝ)
    (hxd : occupationVacuum ∈ smearedDomain f) :
    ‖smearedField f ⟨occupationVacuum, hxd⟩‖ ^ 2
      = testInner f f := by
  rw [← real_inner_self_eq_norm_sq]
  exact inner_smearedField_vacuum_smearedField_vacuum f f hxd hxd

/-- **Two-point function**:
`⟨Ω, φ(f)φ(g)Ω⟩ = ⟨f,g⟩ = ∑ᵢ fᵢgᵢ`. -/
theorem vacuum_two_point (f g : ℕ →₀ ℝ) :
    inner ℝ occupationVacuum
        (smearedField f
          ⟨smearedField g
              ⟨occupationVacuum,
                finite_le_smearedDomain g
                  occupationVacuum_mem_finiteSupportDomain⟩,
            finite_le_smearedDomain f
              (smearedField_mem_finiteSupportDomain g
                occupationVacuum_mem_finiteSupportDomain
                (finite_le_smearedDomain g
                  occupationVacuum_mem_finiteSupportDomain))⟩)
      = testInner f g := by
  have hsym := smearedField_symmetric f
    ⟨occupationVacuum, finite_le_smearedDomain f
      occupationVacuum_mem_finiteSupportDomain⟩
    ⟨smearedField g
        ⟨occupationVacuum, finite_le_smearedDomain g
          occupationVacuum_mem_finiteSupportDomain⟩,
      finite_le_smearedDomain f
        (smearedField_mem_finiteSupportDomain g
          occupationVacuum_mem_finiteSupportDomain
          (finite_le_smearedDomain g
            occupationVacuum_mem_finiteSupportDomain))⟩
  rw [← hsym]
  exact inner_smearedField_vacuum_smearedField_vacuum f g _ _

/-- `a(f)a†(g)Ω = ⟨f,g⟩Ω`, from the CCR and `a(f)Ω = 0`. -/
theorem smearedAnnihilation_smearedCreation_vacuum
    (f g : ℕ →₀ ℝ) :
    smearedAnnihilation f
        ⟨smearedCreation g
            ⟨occupationVacuum, finite_le_smearedDomain g
              occupationVacuum_mem_finiteSupportDomain⟩,
          finite_le_smearedDomain f
            (smearedCreation_mem_finiteSupportDomain g
              occupationVacuum_mem_finiteSupportDomain
              (finite_le_smearedDomain g
                occupationVacuum_mem_finiteSupportDomain))⟩
      = testInner f g • occupationVacuum := by
  have h := smearedAnnihilation_smearedCreation_sub f g
    occupationVacuum_mem_finiteSupportDomain
  have hsub : (⟨smearedAnnihilation f
        ⟨occupationVacuum, finite_le_smearedDomain f
          occupationVacuum_mem_finiteSupportDomain⟩,
      finite_le_smearedDomain g
        (smearedAnnihilation_mem_finiteSupportDomain f
          occupationVacuum_mem_finiteSupportDomain
          (finite_le_smearedDomain f
            occupationVacuum_mem_finiteSupportDomain))⟩
      : smearedDomain g)
      = ⟨0, Submodule.zero_mem _⟩ :=
    Subtype.ext (smearedAnnihilation_vacuum f _)
  rw [hsub] at h
  have hzero : smearedCreation g
      ⟨0, Submodule.zero_mem (smearedDomain g)⟩ = 0 :=
    map_zero _
  rw [hzero, sub_zero] at h
  exact h

/-! ## Kills: unboundedness, proper domain, unsmeared field -/

theorem lowerAt_single_succ (i n : ℕ) :
    lowerAt i (Finsupp.single i (n + 1))
      = Finsupp.single i n := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp [lowerAt_apply_self]
  · simp [lowerAt_apply_ne hji, hji]

/-- Coordinate of `φ(f)` on the `n`-quantum mode-`i` basis
vector, read at `n+1` quanta: exactly `fᵢ√(n+1)`. -/
theorem smearedField_single_mode_coord (f : ℕ →₀ ℝ)
    (i n : ℕ) (hi : i ∈ f.support) :
    smearedField f
        ⟨lp.single 2 (Finsupp.single i n) 1,
          single_mem_smearedDomain f _ 1⟩
        (Finsupp.single i (n + 1))
      = f i * Real.sqrt ((n : ℝ) + 1) := by
  rw [smearedField_apply_apply, smearedFieldFormula,
    Finset.sum_eq_single i]
  · unfold fieldFormulaAt creationFormulaAt
      annihilationFormulaAt
    have hci : Finsupp.single i (n + 1) i = n + 1 := by simp
    have hne : Finsupp.single i (n + 1) i ≠ 0 := by
      rw [hci]; omega
    simp only [hne, ↓reduceIte, hci, lowerAt_single_succ,
      lp.single_apply, Pi.single_eq_same, mul_one]
    have hraise_ne : raiseAt i (Finsupp.single i (n + 1))
        ≠ Finsupp.single i n := by
      intro h
      have hi' := congrFun (congrArg DFunLike.coe h) i
      simp [raiseAt_apply_self] at hi'
      omega
    rw [Pi.single_eq_of_ne hraise_ne]
    simp
  · intro j _ hji
    have hcj : Finsupp.single i (n + 1) j = 0 := by
      simp [Ne.symm hji]
    have hraise_ne : raiseAt j (Finsupp.single i (n + 1))
        ≠ Finsupp.single i n := by
      intro h
      have hj := congrFun (congrArg DFunLike.coe h) j
      simp only [raiseAt_apply_self] at hj
      rw [show Finsupp.single i n j = 0 by simp [Ne.symm hji]]
        at hj
      omega
    have hzero : fieldFormulaAt j
        (lp.single 2 (Finsupp.single i n) 1)
        (Finsupp.single i (n + 1)) = 0 := by
      unfold fieldFormulaAt creationFormulaAt
        annihilationFormulaAt
      simp only [hcj, ↓reduceIte, lp.single_apply,
        Pi.single_eq_of_ne hraise_ne, mul_zero, add_zero]
    rw [hzero, mul_zero]
  · intro hcon
    exact absurd hi hcon

/-- Kill: for `f ≠ 0`, `φ(f)` is unbounded on its domain. -/
theorem smearedField_unbounded_of_ne_zero {f : ℕ →₀ ℝ}
    (hf : f ≠ 0) :
    ¬ ∃ C : ℝ, ∀ x : smearedDomain f,
        ‖smearedField f x‖ ≤ C * ‖x.1‖ := by
  rintro ⟨C, hC⟩
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (Finsupp.ext h)
  have hi_mem : i ∈ f.support :=
    Finsupp.mem_support_iff.mpr hi
  have hbound : ∀ n : ℕ,
      |f i| * Real.sqrt ((n : ℝ) + 1) ≤ C := by
    intro n
    have h := hC ⟨lp.single 2 (Finsupp.single i n) 1,
      single_mem_smearedDomain f _ 1⟩
    have hnorm : ‖(⟨lp.single 2 (Finsupp.single i n) 1,
        single_mem_smearedDomain f _ 1⟩
        : smearedDomain f).1‖ = 1 := by
      simp [lp.norm_single]
    rw [hnorm, mul_one] at h
    have hcoord := lp.norm_apply_le_norm (by simp)
      (smearedField f ⟨lp.single 2 (Finsupp.single i n) 1,
        single_mem_smearedDomain f _ 1⟩)
      (Finsupp.single i (n + 1))
    rw [smearedField_single_mode_coord f i n hi_mem,
      Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)] at hcoord
    exact hcoord.trans h
  have hC0 : 0 ≤ C := by
    have h := hbound 0
    simp at h
    exact le_trans (abs_nonneg _) h
  obtain ⟨n, hn⟩ := exists_nat_gt ((C / |f i|) ^ 2)
  have h := hbound n
  have hfi : 0 < |f i| := abs_pos.mpr hi
  have hsq : (|f i| * Real.sqrt ((n : ℝ) + 1)) ^ 2 ≤ C ^ 2 :=
    pow_le_pow_left₀ (by positivity) h 2
  have hleft : (|f i| * Real.sqrt ((n : ℝ) + 1)) ^ 2
      = (f i) ^ 2 * ((n : ℝ) + 1) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
  rw [hleft] at hsq
  have hn' : (C / |f i|) ^ 2 < (n : ℝ) + 1 := by
    have hn1 : ((C / |f i|) ^ 2) < n := hn
    linarith
  have hgt : C ^ 2 < (f i) ^ 2 * ((n : ℝ) + 1) := by
    have hfi2 : (0 : ℝ) < (f i) ^ 2 := sq_pos_of_ne_zero hi
    have := mul_lt_mul_of_pos_left hn' hfi2
    rw [div_pow, sq_abs] at this
    have hcancel : (f i) ^ 2 * (C ^ 2 / (f i) ^ 2) = C ^ 2 :=
      mul_div_cancel₀ _ (ne_of_gt hfi2)
    linarith [this, hcancel]
  linarith

/-- Kill: no bounded everywhere-defined operator extends
`φ(f)` for `f ≠ 0`. -/
theorem smearedField_not_bounded_operator {f : ℕ →₀ ℝ}
    (hf : f ≠ 0) :
    ¬ ∃ V : OccupationHilbert →L[ℝ] OccupationHilbert,
        ∀ x : smearedDomain f, smearedField f x = V x.1 := by
  rintro ⟨V, hV⟩
  exact smearedField_unbounded_of_ne_zero hf
    ⟨‖V‖, fun x => by
      rw [hV x]
      exact ContinuousLinearMap.le_opNorm V x.1⟩

/-- Kill: the weighted domain of `φ(f)` is proper for
`f ≠ 0`. Witness `1/(n+1)` on mode-`i` configurations:
in `ℓ²`, but its weighted square is harmonic. -/
theorem smearedDomain_ne_top_of_ne_zero {f : ℕ →₀ ℝ}
    (hf : f ≠ 0) : smearedDomain f ≠ ⊤ := by
  intro htop
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (Finsupp.ext h)
  have hi_mem : i ∈ f.support :=
    Finsupp.mem_support_iff.mpr hi
  set w : (ℕ →₀ ℕ) → ℝ := fun c =>
    if c = Finsupp.single i (c i) then 1 / ((c i : ℝ) + 1)
    else 0 with hw
  have hinj : Function.Injective
      (fun n : ℕ => Finsupp.single i n) := by
    intro a b hab
    have h0 := congrFun (congrArg DFunLike.coe hab) i
    simpa using h0
  have hmem : Memℓp w 2 := by
    apply memℓp_gen
    have hiff := Function.Injective.summable_iff hinj
      (f := fun c => ‖w c‖ ^ (2 : ℝ≥0∞).toReal) (by
        intro c hc
        have hne : c ≠ Finsupp.single i (c i) :=
          fun h => hc ⟨c i, h.symm⟩
        simp [hw, hne])
    rw [← hiff]
    have hsum : Summable fun n : ℕ =>
        ‖(1 : ℝ) / ((n : ℝ) + 1)‖ ^ (2 : ℝ≥0∞).toReal := by
      have h := (summable_nat_add_iff 1).mpr
        ((Real.summable_one_div_nat_pow).mpr (by norm_num : 1 < 2))
      refine h.congr fun n => ?_
      simp [Real.norm_eq_abs]
    refine hsum.congr fun n => ?_
    simp [hw]
  set x : OccupationHilbert := ⟨w, hmem⟩ with hx
  have hxdom : x ∈ smearedDomain f := by
    rw [htop]; exact Submodule.mem_top
  have hsumm := hxdom.summable (by simp)
  have hcomp := hsumm.comp_injective hinj
  have hterm : ∀ n : ℕ,
      ‖Real.sqrt (1 + ∑ j ∈ f.support,
            ((Finsupp.single i n) j : ℝ))
          * x (Finsupp.single i n)‖ ^ (2 : ℝ≥0∞).toReal
        = 1 / ((n : ℝ) + 1) := by
    intro n
    have hsum_eq : (∑ j ∈ f.support,
          ((Finsupp.single i n) j : ℝ)) = n := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Ne.symm hji]
      · intro hcon
        exact absurd hi_mem hcon
    have hnn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [hx, hw, Finsupp.single_eq_same, ↓reduceIte,
      hsum_eq]
    rw [show (1 : ℝ) + n = (n : ℝ) + 1 by ring,
      Real.norm_eq_abs,
      abs_of_nonneg (by positivity :
        (0 : ℝ) ≤ Real.sqrt ((n : ℝ) + 1)
          * (1 / ((n : ℝ) + 1)))]
    norm_num
    rw [mul_pow, Real.sq_sqrt hnn]
    field_simp
  have hsumm_harm : Summable fun n : ℕ =>
      1 / ((n : ℝ) + 1) :=
    hcomp.congr fun n => hterm n
  have hnot : ¬ Summable fun n : ℕ =>
      1 / ((n : ℝ) + 1) := by
    have h := Real.not_summable_one_div_natCast
    intro hs
    apply h
    apply (summable_nat_add_iff 1).mp
    refine hs.congr fun n => ?_
    push_cast
    ring_nf
  exact hnot hsumm_harm

open Classical in
/-- Formal vacuum image of the unsmeared field:
`∑ᵢ e_{eᵢ}` coordinate function. -/
noncomputable def unsmearedVacuumImageFun (c : ℕ →₀ ℕ) : ℝ :=
  if ∃ i, c = Finsupp.single i 1 then 1 else 0

/-- Kill: the unsmeared vacuum image is not in `ℓ²`.
Smearing is not optional. -/
theorem unsmearedVacuumImageFun_not_memℓp :
    ¬ Memℓp unsmearedVacuumImageFun 2 := by
  intro h
  have hsumm := h.summable (by simp)
  have hcomp := hsumm.comp_injective single_one_injective
  have hterm : ∀ i : ℕ,
      ‖unsmearedVacuumImageFun (Finsupp.single i 1)‖
          ^ (2 : ℝ≥0∞).toReal = 1 := by
    intro i
    simp only [unsmearedVacuumImageFun,
      ite_eq_left (⟨i, rfl⟩ : ∃ j, Finsupp.single i 1
        = Finsupp.single j 1)]
    norm_num
  have hsumm_one : Summable fun _ : ℕ => (1 : ℝ) :=
    hcomp.congr fun i => hterm i
  have htend := hsumm_one.tendsto_atTop_zero
  have hle := htend.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨n, hn⟩ := hle.exists
  norm_num at hn

/-- Kill: partial sums of the unsmeared vacuum image do
not converge in the completed space (consecutive partial
sums differ by a unit vector). -/
theorem unsmeared_partial_sums_not_tendsto :
    ¬ ∃ y : OccupationHilbert,
      Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N,
          (lp.single 2 (Finsupp.single i 1) (1 : ℝ) : OccupationHilbert))
        atTop (𝓝 y) := by
  rintro ⟨y, hy⟩
  have hdiff : Tendsto (fun N : ℕ =>
        (∑ i ∈ Finset.range (N + 1),
            (lp.single 2 (Finsupp.single i 1) (1 : ℝ) : OccupationHilbert))
          - ∑ i ∈ Finset.range N,
            (lp.single 2 (Finsupp.single i 1) (1 : ℝ) : OccupationHilbert))
      atTop (𝓝 0) := by
    have h := (hy.comp (tendsto_add_atTop_nat 1)).sub hy
    simpa using h
  have hnorm : ∀ N : ℕ,
      ‖(∑ i ∈ Finset.range (N + 1),
            (lp.single 2 (Finsupp.single i 1) (1 : ℝ) : OccupationHilbert))
          - ∑ i ∈ Finset.range N,
            (lp.single 2 (Finsupp.single i 1) (1 : ℝ) : OccupationHilbert)‖ = 1 := by
    intro N
    rw [Finset.sum_range_succ, add_sub_cancel_left]
    simp [lp.norm_single]
  have htend := (continuous_norm.tendsto 0).comp hdiff
  simp only [Function.comp_apply, hnorm, norm_zero] at htend
  have hle := htend.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨n, hn⟩ := hle.exists
  simp only [Function.comp_apply] at hn
  rw [hnorm n] at hn
  norm_num at hn

/-- Kill: the constant test sequence is not `ℓ²`, so it
is outside the represented-field test class. -/
theorem constant_test_sequence_not_memℓp :
    ¬ Memℓp (fun _ : ℕ => (1 : ℝ)) 2 := by
  intro h
  have hsumm := h.summable (by simp)
  have htend := hsumm.tendsto_atTop_zero
  have hle := htend.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨n, hn⟩ := hle.exists
  simp at hn
  norm_num at hn

/-! ## Essential self-adjointness of `φ(f)`:
generalized cutoff helpers -/

theorem tail_tendsto_at (u : OccupationHilbert) (C : ℝ)
    (A : ℕ) :
    Tendsto (fun k => ∑' c,
      if k ≤ configWeight c + A then C * (u c) ^ 2 else 0)
      atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun k c => if k ≤ configWeight c + A
      then C * (u c) ^ 2 else 0)
    (bound := fun c => |C| * (u c) ^ 2)
    ((diagHilbert_summable_sq u).mul_left |C|)
    (g := fun _ => 0)
    (fun c => by
      apply tendsto_atTop_of_eventually_const
        (i₀ := configWeight c + A + 1)
      intro k hk
      simp [show ¬ k ≤ configWeight c + A by omega])
    (by
      filter_upwards with k c
      by_cases hc : k ≤ configWeight c + A
      · rw [if_pos hc, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (sq_nonneg (u c))]
      · simp [hc, mul_nonneg (abs_nonneg C) (sq_nonneg _)])
  simpa using h

theorem summable_if_shift_sq_at
    {shift : (ℕ →₀ ℕ) → (ℕ →₀ ℕ)} {A B : ℕ}
    (hW : ∀ c, configWeight c
      ≤ configWeight (shift c) + B)
    (hsumm : ∀ G : (ℕ →₀ ℕ) → ℝ, Summable G →
      (∀ c, 0 ≤ G c) → Summable (G ∘ shift))
    (u : OccupationHilbert) {C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    Summable fun c => if k ≤ configWeight c + A
      then C * (u (shift c)) ^ 2 else 0 := by
  set G : (ℕ →₀ ℕ) → ℝ := fun c =>
    if k ≤ configWeight c + (A + B) then C * (u c) ^ 2 else 0
    with hGdef
  have hGnn : ∀ c, 0 ≤ G c := by
    intro c
    by_cases hc : k ≤ configWeight c + (A + B) <;>
      simp [hGdef, hc, mul_nonneg hC (sq_nonneg _)]
  have hG : Summable G :=
    Summable.of_nonneg_of_le hGnn
      (fun c => by
        by_cases hc : k ≤ configWeight c + (A + B) <;>
          simp [hGdef, hc, mul_nonneg hC (sq_nonneg _)])
      ((diagHilbert_summable_sq u).mul_left C)
  refine Summable.of_nonneg_of_le
    (fun c => by
      by_cases hc : k ≤ configWeight c + A <;>
        simp [hc, mul_nonneg hC (sq_nonneg _)])
    (fun c => ?_) (hsumm G hG hGnn)
  by_cases hc : k ≤ configWeight c + A
  · have hc' : k ≤ configWeight (shift c) + (A + B) := by
      have h := hW c
      omega
    simp [hGdef, hc, hc', Function.comp_apply]
  · simp [hc, hGnn (shift c), Function.comp_apply]

theorem tail_comp_le_at
    {shift : (ℕ →₀ ℕ) → (ℕ →₀ ℕ)} {m : ℝ} {A B : ℕ}
    (hW : ∀ c, configWeight c
      ≤ configWeight (shift c) + B)
    (hbound : ∀ G : (ℕ →₀ ℕ) → ℝ, Summable G →
      (∀ c, 0 ≤ G c) →
      ∑' c, G (shift c) ≤ m * ∑' c, G c)
    (hsumm : ∀ G : (ℕ →₀ ℕ) → ℝ, Summable G →
      (∀ c, 0 ≤ G c) → Summable (G ∘ shift))
    (u : OccupationHilbert) {C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    ∑' c, (if k ≤ configWeight c + A
        then C * (u (shift c)) ^ 2 else 0)
      ≤ m * ∑' c, (if k ≤ configWeight c + (A + B)
          then C * (u c) ^ 2 else 0) := by
  set G : (ℕ →₀ ℕ) → ℝ := fun c =>
    if k ≤ configWeight c + (A + B) then C * (u c) ^ 2 else 0
    with hGdef
  have hGnn : ∀ c, 0 ≤ G c := by
    intro c
    by_cases hc : k ≤ configWeight c + (A + B) <;>
      simp [hGdef, hc, mul_nonneg hC (sq_nonneg _)]
  have hG : Summable G :=
    Summable.of_nonneg_of_le hGnn
      (fun c => by
        by_cases hc : k ≤ configWeight c + (A + B) <;>
          simp [hGdef, hc, mul_nonneg hC (sq_nonneg _)])
      ((diagHilbert_summable_sq u).mul_left C)
  have hpoint : ∀ c,
      (if k ≤ configWeight c + A
          then C * (u (shift c)) ^ 2 else 0)
        ≤ G (shift c) := by
    intro c
    by_cases hc : k ≤ configWeight c + A
    · have hc' : k ≤ configWeight (shift c) + (A + B) := by
        have h := hW c
        omega
      simp [hGdef, hc, hc']
    · simp [hc, hGnn (shift c)]
  have hsumm_lhs : Summable fun c =>
      if k ≤ configWeight c + A
        then C * (u (shift c)) ^ 2 else 0 :=
    Summable.of_nonneg_of_le
      (fun c => by
        by_cases hc : k ≤ configWeight c + A <;>
          simp [hc, mul_nonneg hC (sq_nonneg _)])
      hpoint (hsumm G hG hGnn)
  calc ∑' c, (if k ≤ configWeight c + A
          then C * (u (shift c)) ^ 2 else 0)
      ≤ ∑' c, G (shift c) :=
        Summable.tsum_le_tsum hpoint hsumm_lhs (hsumm G hG hGnn)
    _ ≤ m * ∑' c, G c := hbound G hG hGnn

/-- One commutator term at arbitrary move size `s`. -/
theorem commutator_term_sq_le_at {k : ℕ} {c c' : ℕ →₀ ℕ}
    {s : ℕ} {coef C : ℝ} (hcoef_nn : 0 ≤ coef)
    (h0le : c' 0 ≤ c 0 + s)
    (hWle : configWeight c' ≤ configWeight c + s)
    (hW'le : configWeight c ≤ configWeight c' + s)
    (h0abs : |(c' 0 : ℝ) - c 0| ≤ s)
    (hWabs : |(configWeight c' : ℝ) - configWeight c| ≤ s)
    (hcoef : configWeight c < 2 * (k + 1) + s →
      coef * (2 * s / (k + 1)) ≤ C)
    (y : OccupationHilbert) :
    (coef * (cutoffMult k c' - cutoffMult k c) * y c') ^ 2
      ≤ C ^ 2 * (if k ≤ configWeight c + s
          then (y c') ^ 2 else 0) := by
  by_cases hΔ : cutoffMult k c' = cutoffMult k c
  · rw [hΔ, sub_self, mul_zero, zero_mul,
      show (0 : ℝ) ^ 2 = 0 by norm_num]
    apply mul_nonneg (sq_nonneg C)
    split_ifs <;> positivity
  · have hshell := weight_shell_of_cutoffMult_ne h0le hWle
      hW'le hΔ
    have hk_shell : k ≤ configWeight c + s := by omega
    rw [if_pos hk_shell]
    have hΔbound : |cutoffMult k c' - cutoffMult k c|
        ≤ 2 * s / (k + 1) :=
      abs_cutoffMult_sub_le h0abs hWabs
    have hprod : |coef * (cutoffMult k c' - cutoffMult k c)|
        ≤ C := by
      rw [abs_mul, abs_of_nonneg hcoef_nn]
      calc coef * |cutoffMult k c' - cutoffMult k c|
          ≤ coef * (2 * s / (k + 1)) :=
            mul_le_mul_of_nonneg_left hΔbound hcoef_nn
        _ ≤ C := hcoef hshell.2
    have h := sq_mul_le_of_abs_le (a :=
      coef * (cutoffMult k c' - cutoffMult k c))
      (y := y c') hprod
    refine h.trans_eq ?_
    ring

theorem lowerAt_zero_le (i : ℕ) (c : ℕ →₀ ℕ) :
    lowerAt i c 0 ≤ c 0 + (i + 1)
      ∧ c 0 ≤ lowerAt i c 0 + (i + 1) := by
  by_cases hi : i = 0
  · subst hi
    simp only [lowerAt_apply_self]
    omega
  · simp only [lowerAt_apply_ne (Ne.symm hi)]
    omega

theorem raiseAt_zero_le (i : ℕ) (c : ℕ →₀ ℕ) :
    raiseAt i c 0 ≤ c 0 + (i + 1)
      ∧ c 0 ≤ raiseAt i c 0 + (i + 1) := by
  by_cases hi : i = 0
  · subst hi
    simp only [raiseAt_apply_self]
    omega
  · simp only [raiseAt_apply_ne (Ne.symm hi)]
    omega

/-- Crude uniform coefficient bound in the cutoff shell
at mode `i`. -/
theorem sqrt_coef_mul_le_at {i k : ℕ} {c : ℕ →₀ ℕ}
    {coef : ℝ} (hcoef_nn : 0 ≤ coef)
    (hcoef_le : coef ≤ Real.sqrt ((c i : ℝ) + 1))
    (hW : configWeight c < 2 * (k + 1) + (i + 1)) :
    coef * (2 * ((i + 1 : ℕ) : ℝ) / (k + 1))
      ≤ 2 * (i + 1) * (i + 4) := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hci_le : c i ≤ configWeight c := by
    have h := le_configWeight c i
    calc c i ≤ (i + 1) * c i :=
          Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ configWeight c := h
  have hsqrt_le : Real.sqrt ((c i : ℝ) + 1)
      ≤ (i + 4) * (k + 1) := by
    have h1 : Real.sqrt ((c i : ℝ) + 1) ≤ (c i : ℝ) + 1 := by
      have ht : (1 : ℝ) ≤ (c i : ℝ) + 1 := by
        have := Nat.cast_nonneg (α := ℝ) (c i)
        linarith
      calc Real.sqrt ((c i : ℝ) + 1)
          ≤ Real.sqrt (((c i : ℝ) + 1) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = (c i : ℝ) + 1 := Real.sqrt_sq (by linarith)
    have h2 : (c i : ℝ) + 1 ≤ (i + 4) * (k + 1) := by
      have hci : (c i : ℝ) ≤ configWeight c := by
        exact_mod_cast hci_le
      have hW' : (configWeight c : ℝ)
          < 2 * (k + 1) + (i + 1) := by
        have h := hW
        have h' : ((configWeight c : ℕ) : ℝ)
            < ((2 * (k + 1) + (i + 1) : ℕ) : ℝ) := by
          exact_mod_cast h
        push_cast at h'
        linarith
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith [hci, hW', hi0, hk0,
        mul_nonneg hi0 hk0]
    exact h1.trans h2
  have hcoef_bound : coef ≤ (i + 4) * (k + 1) :=
    hcoef_le.trans hsqrt_le
  have hdiv : coef * (2 * ((i + 1 : ℕ) : ℝ) / ((k : ℝ) + 1))
      = (coef * (2 * ((i + 1 : ℕ) : ℝ))) / ((k : ℝ) + 1) := by
    ring
  rw [hdiv, div_le_iff₀ hk]
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hs : (((i + 1 : ℕ)) : ℝ) = (i : ℝ) + 1 := by
    push_cast; ring
  rw [hs]
  nlinarith [hcoef_bound, hcoef_nn, hi0, hk0,
    mul_nonneg (show (0 : ℝ) ≤ (i : ℝ) + 1 by linarith)
      (show (0 : ℝ) ≤ (k : ℝ) + 1 by linarith)]

theorem fieldFormulaAt_cutoff_sub (i k : ℕ)
    (y : OccupationHilbert) (c : ℕ →₀ ℕ) :
    fieldFormulaAt i (cutoffVec k y) c - fieldFormulaAt i y c
      = Real.sqrt (c i)
          * (cutoffMult k (lowerAt i c) - cutoffMult k c)
          * y (lowerAt i c)
        + Real.sqrt ((c i : ℝ) + 1)
          * (cutoffMult k (raiseAt i c) - cutoffMult k c)
          * y (raiseAt i c)
        + (cutoffMult k c - 1) * fieldFormulaAt i y c := by
  unfold fieldFormulaAt creationFormulaAt annihilationFormulaAt
  simp only [cutoffVec_apply]
  by_cases hc : c i = 0 <;> simp [hc] <;> ring

/-- Cutoff commutator coordinate at mode `i`. -/
noncomputable def fieldCommutatorCoordAt (i k : ℕ)
    (y : OccupationHilbert) (c : ℕ →₀ ℕ) : ℝ :=
  Real.sqrt (c i)
      * (cutoffMult k (lowerAt i c) - cutoffMult k c)
      * y (lowerAt i c)
    + Real.sqrt ((c i : ℝ) + 1)
      * (cutoffMult k (raiseAt i c) - cutoffMult k c)
      * y (raiseAt i c)

theorem fieldCommutatorCoordAt_sq_le (i k : ℕ)
    (y : OccupationHilbert) (c : ℕ →₀ ℕ) :
    (fieldCommutatorCoordAt i k y c) ^ 2
      ≤ 2 * ((if k ≤ configWeight c + (i + 1)
            then (2 * (i + 1) * (i + 4) : ℝ) ^ 2
              * (y (lowerAt i c)) ^ 2 else 0)
          + (if k ≤ configWeight c + (i + 1)
            then (2 * (i + 1) * (i + 4) : ℝ) ^ 2
              * (y (raiseAt i c)) ^ 2 else 0)) := by
  have hA : (Real.sqrt (c i)
        * (cutoffMult k (lowerAt i c) - cutoffMult k c)
        * y (lowerAt i c)) ^ 2
      ≤ if k ≤ configWeight c + (i + 1)
          then (2 * (i + 1) * (i + 4) : ℝ) ^ 2
            * (y (lowerAt i c)) ^ 2 else 0 := by
    have h := commutator_term_sq_le_at (k := k) (c := c)
      (c' := lowerAt i c) (s := i + 1)
      (coef := Real.sqrt (c i))
      (C := 2 * (i + 1) * (i + 4))
      (Real.sqrt_nonneg _)
      (lowerAt_zero_le i c).1
      (by have h1 := (configWeight_lowerAt_le i c).1; omega)
      (configWeight_lowerAt_le i c).2
      (abs_natCast_sub_le_of_le (lowerAt_zero_le i c).1
        (lowerAt_zero_le i c).2)
      (abs_natCast_sub_le_of_le
        (by have h1 := (configWeight_lowerAt_le i c).1; omega)
        (configWeight_lowerAt_le i c).2)
      (fun hW => sqrt_coef_mul_le_at (Real.sqrt_nonneg _)
        (Real.sqrt_le_sqrt (by
          have := Nat.cast_nonneg (α := ℝ) (c i)
          linarith)) hW) y
    refine h.trans_eq ?_
    split_ifs <;> ring
  have hB : (Real.sqrt ((c i : ℝ) + 1)
        * (cutoffMult k (raiseAt i c) - cutoffMult k c)
        * y (raiseAt i c)) ^ 2
      ≤ if k ≤ configWeight c + (i + 1)
          then (2 * (i + 1) * (i + 4) : ℝ) ^ 2
            * (y (raiseAt i c)) ^ 2 else 0 := by
    have h := commutator_term_sq_le_at (k := k) (c := c)
      (c' := raiseAt i c) (s := i + 1)
      (coef := Real.sqrt ((c i : ℝ) + 1))
      (C := 2 * (i + 1) * (i + 4))
      (Real.sqrt_nonneg _)
      (raiseAt_zero_le i c).1
      (by rw [configWeight_raiseAt])
      (by rw [configWeight_raiseAt]; omega)
      (abs_natCast_sub_le_of_le (raiseAt_zero_le i c).1
        (raiseAt_zero_le i c).2)
      (abs_natCast_sub_le_of_le
        (by rw [configWeight_raiseAt])
        (by rw [configWeight_raiseAt]; omega))
      (fun hW => sqrt_coef_mul_le_at (Real.sqrt_nonneg _)
        le_rfl hW) y
    refine h.trans_eq ?_
    split_ifs <;> ring
  unfold fieldCommutatorCoordAt
  nlinarith [hA, hB,
    sq_nonneg (Real.sqrt (c i)
        * (cutoffMult k (lowerAt i c) - cutoffMult k c)
        * y (lowerAt i c)
      - Real.sqrt ((c i : ℝ) + 1)
        * (cutoffMult k (raiseAt i c) - cutoffMult k c)
        * y (raiseAt i c))]

theorem summable_fieldCommutatorCoordAt_sq_bound (i k : ℕ)
    (y : OccupationHilbert) :
    Summable fun c => 2 * ((if k ≤ configWeight c + (i + 1)
            then (2 * (i + 1) * (i + 4) : ℝ) ^ 2
              * (y (lowerAt i c)) ^ 2 else 0)
          + (if k ≤ configWeight c + (i + 1)
            then (2 * (i + 1) * (i + 4) : ℝ) ^ 2
              * (y (raiseAt i c)) ^ 2 else 0)) := by
  apply Summable.mul_left
  apply Summable.add
  · exact summable_if_shift_sq_at
      (shift := lowerAt i) (A := i + 1) (B := i + 1)
      (fun c => (configWeight_lowerAt_le i c).2)
      (fun G hG hGnn => summable_comp_lowerAt i hG hGnn)
      y (by positivity) k
  · exact summable_if_shift_sq_at
      (shift := raiseAt i) (A := i + 1) (B := i + 1)
      (fun c => by rw [configWeight_raiseAt]; omega)
      (fun G hG _ => hG.comp_injective (raiseAt_injective i))
      y (by positivity) k

theorem memℓp_fieldCommutatorCoordAt (i k : ℕ)
    (y : OccupationHilbert) :
    Memℓp (fieldCommutatorCoordAt i k y) 2 := by
  apply memℓp_gen
  refine Summable.of_nonneg_of_le
    (fun c => by positivity) (fun c => ?_)
    (summable_fieldCommutatorCoordAt_sq_bound i k y)
  have h2 : ((2 : ℝ≥0∞).toReal) = 2 := by simp
  rw [h2, Real.norm_eq_abs,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, sq_abs]
  exact fieldCommutatorCoordAt_sq_le i k y c

/-- Cutoff commutator vector at mode `i`. -/
noncomputable def fieldCommutatorVecAt (i k : ℕ)
    (y : OccupationHilbert) : OccupationHilbert :=
  ⟨fieldCommutatorCoordAt i k y,
    memℓp_fieldCommutatorCoordAt i k y⟩

theorem fieldCommutatorVecAt_apply (i k : ℕ)
    (y : OccupationHilbert) (c : ℕ →₀ ℕ) :
    fieldCommutatorVecAt i k y c
      = fieldCommutatorCoordAt i k y c :=
  rfl

/-- The mode-`i` cutoff commutator vanishes in norm. -/
theorem fieldCommutatorVecAt_tendsto_zero (i : ℕ)
    (y : OccupationHilbert) :
    Tendsto (fun k => fieldCommutatorVecAt i k y)
      atTop (𝓝 0) := by
  apply tendsto_zero_of_norm_sq_le
    (b := fun k => 2 * (2 * (∑' c,
        if k ≤ configWeight c + ((i + 1) + (i + 1))
          then (2 * (i + 1) * (i + 4) : ℝ) ^ 2 * (y c) ^ 2
          else 0)
      + 1 * (∑' c,
        if k ≤ configWeight c + ((i + 1) + (i + 1))
          then (2 * (i + 1) * (i + 4) : ℝ) ^ 2 * (y c) ^ 2
          else 0)))
  · have h := tail_tendsto_at y
      ((2 * (i + 1) * (i + 4) : ℝ) ^ 2) ((i + 1) + (i + 1))
    simpa using ((h.const_mul 2).add
      (h.const_mul 1)).const_mul 2
  · intro k
    have hsumm := summable_fieldCommutatorCoordAt_sq_bound i k y
    calc ‖fieldCommutatorVecAt i k y‖ ^ 2
        ≤ ∑' c, 2 * ((if k ≤ configWeight c + (i + 1)
              then (2 * (i + 1) * (i + 4) : ℝ) ^ 2
                * (y (lowerAt i c)) ^ 2 else 0)
            + (if k ≤ configWeight c + (i + 1)
              then (2 * (i + 1) * (i + 4) : ℝ) ^ 2
                * (y (raiseAt i c)) ^ 2 else 0)) := by
          apply norm_sq_le_tsum hsumm
          intro c
          rw [fieldCommutatorVecAt_apply]
          exact fieldCommutatorCoordAt_sq_le i k y c
      _ = 2 * ((∑' c, if k ≤ configWeight c + (i + 1)
              then (2 * (i + 1) * (i + 4) : ℝ) ^ 2
                * (y (lowerAt i c)) ^ 2 else 0)
            + (∑' c, if k ≤ configWeight c + (i + 1)
              then (2 * (i + 1) * (i + 4) : ℝ) ^ 2
                * (y (raiseAt i c)) ^ 2 else 0)) := by
          rw [tsum_mul_left]
          congr 1
          exact Summable.tsum_add
            (summable_if_shift_sq_at
              (shift := lowerAt i) (A := i + 1) (B := i + 1)
              (fun c => (configWeight_lowerAt_le i c).2)
              (fun G hG hGnn =>
                summable_comp_lowerAt i hG hGnn)
              y (by positivity) k)
            (summable_if_shift_sq_at
              (shift := raiseAt i) (A := i + 1) (B := i + 1)
              (fun c => by rw [configWeight_raiseAt]; omega)
              (fun G hG _ =>
                hG.comp_injective (raiseAt_injective i))
              y (by positivity) k)
      _ ≤ 2 * (2 * (∑' c,
              if k ≤ configWeight c + ((i + 1) + (i + 1))
                then (2 * (i + 1) * (i + 4) : ℝ) ^ 2
                  * (y c) ^ 2 else 0)
            + 1 * (∑' c,
              if k ≤ configWeight c + ((i + 1) + (i + 1))
                then (2 * (i + 1) * (i + 4) : ℝ) ^ 2
                  * (y c) ^ 2 else 0)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply add_le_add
          · exact tail_comp_le_at
              (shift := lowerAt i) (A := i + 1) (B := i + 1)
              (fun c => (configWeight_lowerAt_le i c).2)
              (fun G hG hGnn => tsum_comp_lowerAt_le i hG hGnn)
              (fun G hG hGnn =>
                summable_comp_lowerAt i hG hGnn)
              y (by positivity) k
          · exact tail_comp_le_at
              (shift := raiseAt i) (A := i + 1) (B := i + 1)
              (fun c => by rw [configWeight_raiseAt]; omega)
              (fun G hG hGnn => by
                have h := tsum_comp_le_tsum_of_inj hG hGnn
                  (raiseAt_injective i)
                simpa [Function.comp_def] using h)
              (fun G hG _ =>
                hG.comp_injective (raiseAt_injective i))
              y (by positivity) k

/-- Cutoff convergence for the smeared field: for `y` in
the maximal domain, `φ(f)` of the cutoff vectors converges
to the formal `φ(f) y`. -/
theorem smearedField_cutoff_tendsto (f : ℕ →₀ ℝ)
    (y : OccupationHilbert)
    (hy : Memℓp (smearedFieldFormula f y) 2) :
    Tendsto (fun k => smearedField f
        ⟨cutoffVec k y, finite_le_smearedDomain f
          (cutoffVec_mem_finiteSupportDomain k y)⟩)
      atTop (𝓝 ⟨smearedFieldFormula f y, hy⟩) := by
  -- Dominated part: `(m_k - 1) · formal φ(f) y`.
  set domVec : ℕ → OccupationHilbert := fun k =>
    ⟨fun c => (cutoffMult k c - 1) * smearedFieldFormula f y c,
      memℓp_of_abs_le hy fun c => by
        rw [abs_mul]
        have h01 : |cutoffMult k c - 1| ≤ 1 := by
          rw [abs_le]
          constructor <;>
            linarith [cutoffMult_nonneg k c,
              cutoffMult_le_one k c]
        calc |cutoffMult k c - 1|
              * |smearedFieldFormula f y c|
            ≤ 1 * |smearedFieldFormula f y c| :=
              mul_le_mul_of_nonneg_right h01 (abs_nonneg _)
          _ = |smearedFieldFormula f y c| := one_mul _⟩
    with hdomVec
  have hdom_tendsto : Tendsto domVec atTop (𝓝 0) := by
    apply tendsto_zero_of_norm_sq_le
      (b := fun k => ∑' c, (1 - cutoffMult k c) ^ 2
        * (smearedFieldFormula f y c) ^ 2)
    · exact dom_tendsto ⟨smearedFieldFormula f y, hy⟩
    · intro k
      apply norm_sq_le_tsum (summable_dom
        ⟨smearedFieldFormula f y, hy⟩ k)
      intro c
      show ((cutoffMult k c - 1)
          * smearedFieldFormula f y c) ^ 2
        ≤ (1 - cutoffMult k c) ^ 2
          * (smearedFieldFormula f y c) ^ 2
      rw [mul_pow, show (cutoffMult k c - 1) ^ 2
        = (1 - cutoffMult k c) ^ 2 by ring]
  have hcomm_tendsto : Tendsto
      (fun k => ∑ i ∈ f.support.attach, f i.1
          • fieldCommutatorVecAt i.1 k y)
      atTop (𝓝 0) := by
    have h := tendsto_finsetSum f.support.attach
      (fun i _ => (fieldCommutatorVecAt_tendsto_zero i.1 y).const_smul
        (f i.1))
    simpa using h
  have hdiff : Tendsto (fun k => smearedField f
        ⟨cutoffVec k y, finite_le_smearedDomain f
          (cutoffVec_mem_finiteSupportDomain k y)⟩
      - ⟨smearedFieldFormula f y, hy⟩) atTop (𝓝 0) := by
    have heq : ∀ k, smearedField f
          ⟨cutoffVec k y, finite_le_smearedDomain f
            (cutoffVec_mem_finiteSupportDomain k y)⟩
        - ⟨smearedFieldFormula f y, hy⟩
        = (∑ i ∈ f.support.attach, f i.1
              • fieldCommutatorVecAt i.1 k y) + domVec k := by
      intro k
      ext c
      simp only [lp.coeFn_sub, Pi.sub_apply,
        smearedField_apply_apply, lp.coeFn_add, Pi.add_apply,
        lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
        Pi.smul_apply, smul_eq_mul, fieldCommutatorVecAt_apply]
      have hcoord : smearedFieldFormula f (cutoffVec k y) c
          = (∑ i ∈ f.support, f i
              * fieldCommutatorCoordAt i k y c)
            + cutoffMult k c * smearedFieldFormula f y c := by
        unfold smearedFieldFormula
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        have hsub := fieldFormulaAt_cutoff_sub i k y c
        unfold fieldCommutatorCoordAt
        linear_combination f i * hsub
      rw [hcoord]
      have hattach : (∑ i ∈ f.support.attach, f i.1
            * fieldCommutatorCoordAt i.1 k y c)
          = ∑ i ∈ f.support, f i
              * fieldCommutatorCoordAt i k y c :=
        Finset.sum_attach f.support
          (fun i => f i * fieldCommutatorCoordAt i k y c)
      rw [hattach]
      show (∑ i ∈ f.support, f i
            * fieldCommutatorCoordAt i k y c)
          + cutoffMult k c * smearedFieldFormula f y c
          - smearedFieldFormula f y c
        = (∑ i ∈ f.support, f i
            * fieldCommutatorCoordAt i k y c)
          + (cutoffMult k c - 1)
            * smearedFieldFormula f y c
      ring
    simp only [heq]
    simpa using hcomm_tendsto.add hdom_tendsto
  have h := hdiff.add_const ⟨smearedFieldFormula f y, hy⟩
  simpa using h

theorem smearedField_pairing (f : ℕ →₀ ℝ)
    (y : OccupationHilbert)
    (hy : Memℓp (smearedFieldFormula f y) 2)
    (x : smearedDomain f) :
    inner ℝ ⟨smearedFieldFormula f y, hy⟩ x.1
      = inner ℝ y (smearedField f x) := by
  have hlim1 : Tendsto (fun k => inner ℝ
        (smearedField f ⟨cutoffVec k y, finite_le_smearedDomain f
          (cutoffVec_mem_finiteSupportDomain k y)⟩) x.1)
      atTop (𝓝 (inner ℝ ⟨smearedFieldFormula f y, hy⟩ x.1)) :=
    (continuous_inner.tendsto _).comp
      ((smearedField_cutoff_tendsto f y hy).prodMk_nhds
        tendsto_const_nhds)
  have hlim2 : Tendsto (fun k => inner ℝ (cutoffVec k y)
        (smearedField f x))
      atTop (𝓝 (inner ℝ y (smearedField f x))) :=
    (continuous_inner.tendsto _).comp
      ((cutoffVec_tendsto y).prodMk_nhds tendsto_const_nhds)
  have heq : ∀ k, inner ℝ
        (smearedField f ⟨cutoffVec k y, finite_le_smearedDomain f
          (cutoffVec_mem_finiteSupportDomain k y)⟩) x.1
      = inner ℝ (cutoffVec k y) (smearedField f x) :=
    fun k => smearedField_symmetric f _ x
  exact tendsto_nhds_unique hlim1
    (hlim2.congr (fun k => (heq k).symm))

theorem smearedField_adjoint_apply_coord (f : ℕ →₀ ℝ)
    (y : (smearedField f)†.domain) (c : ℕ →₀ ℕ) :
    (smearedField f)† y c = smearedFieldFormula f y.1 c := by
  have hform := LinearPMap.adjoint_isFormalAdjoint
    (smearedDomain_dense f) y
    ⟨lp.single 2 c 1, single_mem_smearedDomain f c 1⟩
  have hL : inner ℝ ((smearedField f)† y) (lp.single 2 c 1)
      = (smearedField f)† y c := by
    simp [lp.inner_single_right]
  have hR : inner ℝ y.1
        (smearedField f ⟨lp.single 2 c 1,
          single_mem_smearedDomain f c 1⟩)
      = smearedFieldFormula f y.1 c := by
    rw [smearedField_eq_sum_attach, inner_sum]
    unfold smearedFieldFormula
    rw [← Finset.sum_attach f.support
      (fun i => f i * fieldFormulaAt i y.1 c)]
    apply Finset.sum_congr rfl
    intro i _
    rw [fieldOperatorAt_single, real_inner_smul_right,
      inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
    have h1 : inner ℝ y.1
          (lp.single 2 (lowerAt i.1 c) (1 : ℝ)) = y.1 (lowerAt i.1 c) := by
      simp [lp.inner_single_right]
    have h2 : inner ℝ y.1
          (lp.single 2 (raiseAt i.1 c) (1 : ℝ)) = y.1 (raiseAt i.1 c) := by
      simp [lp.inner_single_right]
    rw [h1, h2]
    unfold fieldFormulaAt creationFormulaAt
      annihilationFormulaAt
    by_cases hc : c i.1 = 0 <;> simp [hc]
  rw [hL, hR] at hform
  exact hform

/-- Maximal-domain identification for `φ(f)`. -/
theorem mem_smearedField_adjoint_domain_iff (f : ℕ →₀ ℝ)
    {y : OccupationHilbert} :
    y ∈ (smearedField f)†.domain
      ↔ Memℓp (smearedFieldFormula f y) 2 := by
  constructor
  · intro hy
    have h := lp.memℓp ((smearedField f)† ⟨y, hy⟩)
    have hfun : smearedFieldFormula f y
        = fun c => (smearedField f)† ⟨y, hy⟩ c :=
      funext fun c =>
        (smearedField_adjoint_apply_coord f ⟨y, hy⟩ c).symm
    rw [hfun]
    exact h
  · intro hy
    exact LinearPMap.mem_adjoint_domain_of_exists y
      ⟨⟨smearedFieldFormula f y, hy⟩,
        fun x => smearedField_pairing f y hy x⟩

theorem smearedField_adjoint_apply (f : ℕ →₀ ℝ)
    {y : OccupationHilbert}
    (hy : y ∈ (smearedField f)†.domain) :
    (smearedField f)† ⟨y, hy⟩
      = ⟨smearedFieldFormula f y,
          (mem_smearedField_adjoint_domain_iff f).mp hy⟩ :=
  LinearPMap.adjoint_apply_eq (smearedDomain_dense f) ⟨y, hy⟩
    (fun x => smearedField_pairing f y
      ((mem_smearedField_adjoint_domain_iff f).mp hy) x)

/-- **Essential self-adjointness of the represented field**
`φ(f)` for every finite-support test sequence `f`:
`closure φ(f) = φ(f)†`. -/
theorem smearedField_closure_eq_adjoint (f : ℕ →₀ ℝ) :
    (smearedField f).closure = (smearedField f)† := by
  apply closure_eq_adjoint_of_approx (smearedDomain_dense f)
    (smearedField_isFormalAdjoint f)
  intro y
  refine ⟨fun k => ⟨cutoffVec k y.1, finite_le_smearedDomain f
      (cutoffVec_mem_finiteSupportDomain k y.1)⟩,
    cutoffVec_tendsto y.1, ?_⟩
  rw [smearedField_adjoint_apply f y.2]
  exact smearedField_cutoff_tendsto f y.1 _

/-- The closure of `φ(f)` is self-adjoint. -/
theorem smearedField_closure_isSelfAdjoint (f : ℕ →₀ ℝ) :
    IsSelfAdjoint (smearedField f).closure :=
  isSelfAdjoint_closure_of_esa (smearedDomain_dense f)
    (smearedField_isFormalAdjoint f)
    (smearedField_closure_eq_adjoint f)

/-- Finite-support vectors are a core for `φ(f)`. -/
theorem smearedField_closure_hasCore_finiteSupportDomain
    (f : ℕ →₀ ℝ) :
    (smearedField f).closure.HasCore finiteSupportDomain := by
  apply hasCore_closure_finiteSupportDomain_of_approx
    (smearedDomain_dense f) (smearedField_isFormalAdjoint f)
    (smearedField_closure_eq_adjoint f)
    (finite_le_smearedDomain f)
  intro y
  refine ⟨fun k => ⟨cutoffVec k y.1,
      ⟨cutoffVec_mem_finiteSupportDomain k y.1,
        finite_le_smearedDomain f
          (cutoffVec_mem_finiteSupportDomain k y.1)⟩⟩,
    cutoffVec_tendsto y.1, ?_⟩
  rw [smearedField_adjoint_apply f y.2]
  refine Tendsto.congr (fun k => ?_)
    (smearedField_cutoff_tendsto f y.1 _)
  exact LinearPMap.domRestrict_apply (f := smearedField f)
    (x := (⟨cutoffVec k y.1,
      ⟨cutoffVec_mem_finiteSupportDomain k y.1,
        finite_le_smearedDomain f
          (cutoffVec_mem_finiteSupportDomain k y.1)⟩⟩
      : ↥(finiteSupportDomain ⊓ (smearedField f).domain)))
    (y := (⟨cutoffVec k y.1, finite_le_smearedDomain f
      (cutoffVec_mem_finiteSupportDomain k y.1)⟩
      : (smearedField f).domain)) rfl

/-- The closure domain of `φ(f)` is the maximal domain. -/
theorem mem_smearedField_closure_domain_iff (f : ℕ →₀ ℝ)
    {y : OccupationHilbert} :
    y ∈ (smearedField f).closure.domain
      ↔ Memℓp (smearedFieldFormula f y) 2 := by
  have hdom : (smearedField f).closure.domain
      = (smearedField f)†.domain :=
    congrArg LinearPMap.domain (smearedField_closure_eq_adjoint f)
  rw [hdom]
  exact mem_smearedField_adjoint_domain_iff f

/-- Essential self-adjointness at every mode `i`
(ledger 362 was mode 0). -/
theorem fieldOperatorAt_closure_eq_adjoint (i : ℕ) :
    (fieldOperatorAt i).closure = (fieldOperatorAt i)† := by
  rw [← smearedField_single_one i]
  exact smearedField_closure_eq_adjoint _

theorem fieldOperatorAt_closure_isSelfAdjoint (i : ℕ) :
    IsSelfAdjoint (fieldOperatorAt i).closure := by
  rw [← smearedField_single_one i]
  exact smearedField_closure_isSelfAdjoint _

theorem fieldOperatorAt_closure_hasCore_finiteSupportDomain
    (i : ℕ) :
    (fieldOperatorAt i).closure.HasCore
      finiteSupportDomain := by
  rw [← smearedField_single_one i]
  exact smearedField_closure_hasCore_finiteSupportDomain _

/-- **Represented field seat pin.** For every
finite-support test sequence `f`: `φ(f)` is symmetric and
essentially self-adjoint with self-adjoint closure,
finite-support core, and maximal adjoint domain; the CCR
and field commutator hold on the core; the vacuum
two-point function is `⟨f,g⟩`. NO CLAIM, dials 1/4. -/
theorem represented_field_seat_pin (f : ℕ →₀ ℝ) :
    (smearedField f).IsFormalAdjoint (smearedField f)
      ∧ (smearedField f).closure = (smearedField f)†
      ∧ IsSelfAdjoint (smearedField f).closure
      ∧ (smearedField f).closure.HasCore finiteSupportDomain
      ∧ (∀ y : OccupationHilbert,
          y ∈ (smearedField f)†.domain
            ↔ Memℓp (smearedFieldFormula f y) 2)
      ∧ (∀ g : ℕ →₀ ℝ, ∀ x : OccupationHilbert,
          ∀ hx : x ∈ finiteSupportDomain,
          smearedAnnihilation f
              ⟨smearedCreation g
                  ⟨x, finite_le_smearedDomain g hx⟩,
                finite_le_smearedDomain f
                  (smearedCreation_mem_finiteSupportDomain g hx
                    (finite_le_smearedDomain g hx))⟩
            - smearedCreation g
                ⟨smearedAnnihilation f
                    ⟨x, finite_le_smearedDomain f hx⟩,
                  finite_le_smearedDomain g
                    (smearedAnnihilation_mem_finiteSupportDomain
                      f hx (finite_le_smearedDomain f hx))⟩
            = testInner f g • x)
      ∧ (∀ g : ℕ →₀ ℝ,
          inner ℝ occupationVacuum
              (smearedField f
                ⟨smearedField g
                    ⟨occupationVacuum,
                      finite_le_smearedDomain g
                        occupationVacuum_mem_finiteSupportDomain⟩,
                  finite_le_smearedDomain f
                    (smearedField_mem_finiteSupportDomain g
                      occupationVacuum_mem_finiteSupportDomain
                      (finite_le_smearedDomain g
                        occupationVacuum_mem_finiteSupportDomain))⟩)
            = testInner f g) :=
  ⟨smearedField_isFormalAdjoint f,
    smearedField_closure_eq_adjoint f,
    smearedField_closure_isSelfAdjoint f,
    smearedField_closure_hasCore_finiteSupportDomain f,
    fun _ => mem_smearedField_adjoint_domain_iff f,
    fun g _ hx =>
      smearedAnnihilation_smearedCreation_sub f g hx,
    fun g => vacuum_two_point f g⟩

end ThetLogos
