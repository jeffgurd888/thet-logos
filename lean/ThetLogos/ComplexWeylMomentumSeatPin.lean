import ThetLogos.RepresentedFieldSeatPin

/-!
# Complexified CCR momentum seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledger 363 represented the field `φ(f) = a(f) + a†(f)` for
finite-support real test sequences at the completed real
occupation seat, with CCR `[a(f), a†(g)] = ⟨f,g⟩`, essential
self-adjointness, and the kill that no momentum / Weyl /
`[φ, π] = i` exists at that real seat: `a - a†` is
antisymmetric there and the factor `i` is unavailable. This
brick complexifies honestly, fence on its face.

The complex seat is `ℓ²` over the same occupation
configurations with complex values. For a finite-support
real test sequence `f` we build complex creation `a†(f)`,
annihilation `a(f)`, field `φ(f) = a(f) + a†(f)`, and
momentum `π(f) = (a(f) - a†(f)) / (2i)` on the same
weighted domain shape as ledger 363 (weight
`√(1 + ∑_{i ∈ supp f} cᵢ)`), the factor `1/2` being forced
by the ledger-363 normalization `φ = a + a†`. We prove:
dense weighted domains, the finite-support core is
preserved by all four operators, `a(f)`/`a†(f)` are formal
adjoints of each other, `φ(f)` and `π(f)` are symmetric,
linearity in `f` on the core, the full CCR algebra on the
core — `[a(f), a†(g)] = ⟨f,g⟩`, `[a, a] = [a†, a†] = 0`,
`[φ(f), φ(g)] = [π(f), π(g)] = 0`, and the canonical
`[φ(f), π(g)] = i⟨f,g⟩` — vacuum identities
`a(f)Ω = 0`, `φ(f)Ω = a†(f)Ω`, `π(f)Ω = (i/2)a†(f)Ω`,
vanishing expectations, `‖φ(f)Ω‖² = ⟨f,f⟩`,
`‖π(f)Ω‖² = ⟨f,f⟩/4`, and two-point functions
`⟨Ω, φ(f)φ(g)Ω⟩ = ⟨f,g⟩`, `⟨Ω, π(f)π(g)Ω⟩ = ⟨f,g⟩/4`,
`⟨Ω, φ(f)π(g)Ω⟩ = (i/2)⟨f,g⟩`,
`⟨Ω, π(f)φ(g)Ω⟩ = -(i/2)⟨f,g⟩`. The real seat embeds
isometrically, intertwining `a`, `a†`, `φ`, and coordinate
conjugation fixes `φ` and negates `π`: momentum is exactly
the conjugation-odd part the real seat could not see.

Kills at full volume: for `f ≠ 0`, both `φ(f)` and `π(f)`
are unbounded on their domains, so neither has a bounded
everywhere-defined extension and the bounded-operator
exponential route to Weyl unitaries is blocked at this
seat; the weighted domain is proper for `f ≠ 0`; the
unsmeared momentum vacuum image is not in `ℓ²`, so
smearing is not optional for `π` either. No Weyl unitary
`exp(iφ(f))` / `exp(iπ(f))` and no Weyl relations are
claimed: Mathlib's exponential here is for bounded
operators, and `φ`, `π` are proved unbounded, so Weyl
form needs unbounded functional calculus / Stone theory
or an explicit Fock-space displacement construction,
neither of which is in hand. That is the named frontier,
not a claim.

FENCE ON ITS FACE: finite-support real test sequences at
the complexified completed occupation seat only. No
essential self-adjointness of the complex `φ(f)`/`π(f)`
claimed here, no Weyl operators or Weyl relations, no
`ℓ²` (non-finite-support) test sequences, no OS bundle
inhabited, no continuum spacetime field, no
represented-theory mass gap, NOT continuum
QFT/Yang--Mills/Clay. Euclidean covariance (E1) stands.
FRONTIER: Weyl unitaries and relations via unbounded
functional calculus / Stone / explicit displacement,
complex essential self-adjointness, `ℓ²` test sequences,
OS bundle / continuum represented field.
-/
open Filter Topology
open scoped LinearPMap ENNReal

namespace ThetLogos

/-! ## The complex occupation seat -/

/-- Complexified completed occupation space: complex `ℓ²`
over occupation configurations. -/
noncomputable abbrev ComplexOccupationHilbert :=
  lp (fun _ : ℕ →₀ ℕ => ℂ) 2

/-- `ℓ²` domination across value types, by norms. -/
theorem memℓp_config_of_norm_le {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : (ℕ →₀ ℕ) → E} {g : (ℕ →₀ ℕ) → F}
    (hg : Memℓp g 2) (h : ∀ c, ‖f c‖ ≤ ‖g c‖) :
    Memℓp f 2 := by
  apply memℓp_gen
  refine Summable.of_nonneg_of_le
    (fun c => by positivity) (fun c => ?_)
    (hg.summable (by simp))
  have h2 : ((2 : ℝ≥0∞).toReal) = 2 := by simp
  rw [h2, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast]
  exact pow_le_pow_left₀ (norm_nonneg _) (h c) 2

theorem memℓpC_comp_injective {f : (ℕ →₀ ℕ) → ℂ}
    (hf : Memℓp f 2) {g : (ℕ →₀ ℕ) → (ℕ →₀ ℕ)}
    (hg : Function.Injective g) : Memℓp (f ∘ g) 2 := by
  apply memℓp_gen
  exact (hf.summable (by simp)).comp_injective hg

theorem memℓpC_raiseAt_supported (i : ℕ)
    {f t : (ℕ →₀ ℕ) → ℂ} (hf : Memℓp f 2)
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

theorem memℓpC_comp_lowerAt (i : ℕ)
    {f : (ℕ →₀ ℕ) → ℂ}
    (hf : Memℓp f 2) : Memℓp (f ∘ lowerAt i) 2 := by
  have h1 : Memℓp
      (fun c => if c i = 0 then (0 : ℂ)
        else f (lowerAt i c)) 2 := by
    refine memℓpC_raiseAt_supported i hf (fun c hc => ?_)
      (fun d => ?_)
    · simp [hc]
    · have hne : raiseAt i d i ≠ 0 := by
        rw [raiseAt_apply_self]; omega
      simp [hne, lowerAt_raiseAt]
  have h2 : Memℓp
      (fun c => if c i = 0 then f c else (0 : ℂ)) 2 :=
    memℓp_config_of_norm_le hf fun c => by
      by_cases hc : c i = 0 <;> simp [hc]
  have hsum := h1.add h2
  refine memℓp_config_of_norm_le hsum fun c => ?_
  by_cases hc : c i = 0
  · simp [hc, Function.comp_apply, lowerAt_eq_self_of_zero hc]
  · simp [hc, Function.comp_apply]

theorem tsumC_raiseAt_supported (i : ℕ)
    {t : (ℕ →₀ ℕ) → ℂ}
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
    simp only [Function.mem_support] at hd
    exact ⟨⟨raiseAt i d, hd⟩, lowerAt_raiseAt i d⟩
  · intro c
    have hc0 : c.1 i ≠ 0 := fun h0 => c.2 (ht0 c.1 h0)
    simp only [raiseAt_lowerAt hc0]

/-! ## Finite-support core and weighted domains -/

/-- Finite-support vectors in the complex occupation space. -/
noncomputable def complexFiniteSupportDomain :
    Submodule ℂ ComplexOccupationHilbert where
  carrier := {x | (Function.support (⇑x)).Finite}
  zero_mem' := by
    simp [Function.support]
  add_mem' {x y} hx hy := by
    apply Set.Finite.subset (hx.union hy)
    intro c hc
    simp only [Function.mem_support, lp.coeFn_add, Pi.add_apply,
      ne_eq] at hc
    by_cases hxc : x c = 0
    · right
      simp only [Function.mem_support, ne_eq]
      intro hyc
      exact hc (by rw [hxc, hyc, add_zero])
    · left
      exact hxc
  smul_mem' r x hx := by
    apply Set.Finite.subset hx
    intro c hc
    simp only [Function.mem_support, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, ne_eq] at hc ⊢
    intro hxc
    exact hc (by rw [hxc, mul_zero])

theorem mem_complexFiniteSupportDomain_iff
    {x : ComplexOccupationHilbert} :
    x ∈ complexFiniteSupportDomain
      ↔ (Function.support (⇑x)).Finite :=
  Iff.rfl

theorem complexSingle_mem_finiteSupportDomain
    (c : ℕ →₀ ℕ) (z : ℂ) :
    lp.single 2 c z ∈ complexFiniteSupportDomain := by
  apply Set.Finite.subset (Set.finite_singleton c)
  intro d hd
  simp only [Function.mem_support, ne_eq] at hd
  by_contra hne
  simp only [Set.mem_singleton_iff] at hne
  apply hd
  simp [lp.single_apply, hne]

/-- Weighted domain at mode `i`, complex seat: weight
`√(cᵢ + 1)`, as at the real seat. -/
noncomputable def complexFieldDomainAt (i : ℕ) :
    Submodule ℂ ComplexOccupationHilbert where
  carrier := {x | Memℓp
    (fun c => (Real.sqrt ((c i : ℝ) + 1) : ℂ) * x c) 2}
  zero_mem' := by
    have hfun : (fun c => (Real.sqrt ((c i : ℝ) + 1) : ℂ)
        * (0 : ComplexOccupationHilbert) c) = 0 := by
      funext c
      simp
    rw [Set.mem_ofPred_eq, hfun]
    exact zero_memℓp
  add_mem' {x y} hx hy := by
    have h := hx.add hy
    have hfun : (fun c => (Real.sqrt ((c i : ℝ) + 1) : ℂ)
          * (x + y) c)
        = (fun c => (Real.sqrt ((c i : ℝ) + 1) : ℂ) * x c)
          + (fun c => (Real.sqrt ((c i : ℝ) + 1) : ℂ) * y c) := by
      funext c
      simp [mul_add]
    rw [Set.mem_ofPred_eq, hfun]
    exact h
  smul_mem' r x hx := by
    have h := hx.const_mul r
    have hfun : (fun c => (Real.sqrt ((c i : ℝ) + 1) : ℂ)
          * (r • x) c)
        = fun c => r * ((Real.sqrt ((c i : ℝ) + 1) : ℂ) * x c) := by
      funext c
      simp [mul_assoc, mul_comm r]
    rw [Set.mem_ofPred_eq, hfun]
    exact h

theorem mem_complexFieldDomainAt_iff {i : ℕ}
    {x : ComplexOccupationHilbert} :
    x ∈ complexFieldDomainAt i
      ↔ Memℓp (fun c =>
          (Real.sqrt ((c i : ℝ) + 1) : ℂ) * x c) 2 :=
  Iff.rfl

/-- Weighted domain of the smeared complex operators for
`f`: weight `√(1 + ∑_{i ∈ supp f} cᵢ)`. -/
noncomputable def complexSmearedDomain (f : ℕ →₀ ℝ) :
    Submodule ℂ ComplexOccupationHilbert where
  carrier := {x | Memℓp
    (fun c => (Real.sqrt
      (1 + ∑ i ∈ f.support, (c i : ℝ)) : ℂ) * x c) 2}
  zero_mem' := by
    have hfun : (fun c => (Real.sqrt
          (1 + ∑ i ∈ f.support, (c i : ℝ)) : ℂ)
        * (0 : ComplexOccupationHilbert) c) = 0 := by
      funext c
      simp
    rw [Set.mem_ofPred_eq, hfun]
    exact zero_memℓp
  add_mem' {x y} hx hy := by
    have h := hx.add hy
    have hfun : (fun c => (Real.sqrt
            (1 + ∑ i ∈ f.support, (c i : ℝ)) : ℂ) * (x + y) c)
        = (fun c => (Real.sqrt
              (1 + ∑ i ∈ f.support, (c i : ℝ)) : ℂ) * x c)
          + (fun c => (Real.sqrt
              (1 + ∑ i ∈ f.support, (c i : ℝ)) : ℂ) * y c) := by
      funext c
      simp [mul_add]
    rw [Set.mem_ofPred_eq, hfun]
    exact h
  smul_mem' r x hx := by
    have h := hx.const_mul r
    have hfun : (fun c => (Real.sqrt
            (1 + ∑ i ∈ f.support, (c i : ℝ)) : ℂ) * (r • x) c)
        = fun c => r * ((Real.sqrt
            (1 + ∑ i ∈ f.support, (c i : ℝ)) : ℂ) * x c) := by
      funext c
      simp [mul_assoc, mul_comm r]
    rw [Set.mem_ofPred_eq, hfun]
    exact h

theorem mem_complexSmearedDomain_iff {f : ℕ →₀ ℝ}
    {x : ComplexOccupationHilbert} :
    x ∈ complexSmearedDomain f
      ↔ Memℓp (fun c => (Real.sqrt
          (1 + ∑ i ∈ f.support, (c i : ℝ)) : ℂ) * x c) 2 :=
  Iff.rfl

theorem complexFinite_mem_weighted {w : (ℕ →₀ ℕ) → ℂ}
    {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    Memℓp (fun c => w c * x c) 2 := by
  apply memℓp_gen
  apply summable_of_ne_finset_zero (s := hx.toFinset)
  intro c hc
  have hxc : x c = 0 := by
    by_contra hne
    exact hc (hx.mem_toFinset.mpr hne)
  simp [hxc]

theorem complexFinite_le_fieldDomainAt (i : ℕ) :
    complexFiniteSupportDomain ≤ complexFieldDomainAt i :=
  fun _ hx => complexFinite_mem_weighted hx

theorem complexFinite_le_smearedDomain (f : ℕ →₀ ℝ) :
    complexFiniteSupportDomain ≤ complexSmearedDomain f :=
  fun _ hx => complexFinite_mem_weighted hx

theorem complexSingle_mem_fieldDomainAt (i : ℕ)
    (c : ℕ →₀ ℕ) (z : ℂ) :
    lp.single 2 c z ∈ complexFieldDomainAt i :=
  complexFinite_le_fieldDomainAt i
    (complexSingle_mem_finiteSupportDomain c z)

theorem complexSingle_mem_smearedDomain (f : ℕ →₀ ℝ)
    (c : ℕ →₀ ℕ) (z : ℂ) :
    lp.single 2 c z ∈ complexSmearedDomain f :=
  complexFinite_le_smearedDomain f
    (complexSingle_mem_finiteSupportDomain c z)

theorem complexFiniteSupportDomain_dense :
    Dense (complexFiniteSupportDomain :
      Set ComplexOccupationHilbert) := by
  intro x
  have hsum := lp.hasSum_single (p := (2 : ℝ≥0∞))
    (by simp) x
  have htend : Tendsto
      (fun s : Finset (ℕ →₀ ℕ) =>
        ∑ i ∈ s, lp.single 2 i (x i))
      atTop (𝓝 x) := hsum
  apply mem_closure_of_tendsto htend
  filter_upwards with s
  apply Submodule.sum_mem
  intro i _
  exact complexSingle_mem_finiteSupportDomain i (x i)

theorem complexFieldDomainAt_dense (i : ℕ) :
    Dense (complexFieldDomainAt i :
      Set ComplexOccupationHilbert) :=
  Dense.mono (complexFinite_le_fieldDomainAt i)
    complexFiniteSupportDomain_dense

theorem complexSmearedDomain_dense (f : ℕ →₀ ℝ) :
    Dense (complexSmearedDomain f :
      Set ComplexOccupationHilbert) :=
  Dense.mono (complexFinite_le_smearedDomain f)
    complexFiniteSupportDomain_dense

theorem complexSmearedDomain_le_fieldDomainAt
    {f : ℕ →₀ ℝ} {i : ℕ} (hi : i ∈ f.support) :
    complexSmearedDomain f ≤ complexFieldDomainAt i := by
  intro x hx
  rw [mem_complexFieldDomainAt_iff]
  refine memℓp_config_of_norm_le hx fun c => ?_
  have hci : (c i : ℝ) ≤ ∑ j ∈ f.support, (c j : ℝ) :=
    Finset.single_le_sum
      (fun j _ => Nat.cast_nonneg (c j)) hi
  have hsqrt : Real.sqrt ((c i : ℝ) + 1)
      ≤ Real.sqrt (1 + ∑ j ∈ f.support, (c j : ℝ)) :=
    Real.sqrt_le_sqrt (by linarith)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _)

/-! ## Creation, annihilation, field, momentum at mode `i` -/

/-- Coordinate formula for complex mode-`i` creation `aᵢ†`. -/
noncomputable def complexCreationFormulaAt (i : ℕ)
    (x : ComplexOccupationHilbert) (c : ℕ →₀ ℕ) : ℂ :=
  if c i = 0 then 0
  else (Real.sqrt (c i) : ℂ) * x (lowerAt i c)

/-- Coordinate formula for complex mode-`i` annihilation
`aᵢ`. -/
noncomputable def complexAnnihilationFormulaAt (i : ℕ)
    (x : ComplexOccupationHilbert) (c : ℕ →₀ ℕ) : ℂ :=
  (Real.sqrt ((c i : ℝ) + 1) : ℂ) * x (raiseAt i c)

/-- Coordinate formula for complex mode-`i` field
`φᵢ = aᵢ + aᵢ†`. -/
noncomputable def complexFieldFormulaAt (i : ℕ)
    (x : ComplexOccupationHilbert) (c : ℕ →₀ ℕ) : ℂ :=
  complexCreationFormulaAt i x c
    + complexAnnihilationFormulaAt i x c

/-- Coordinate formula for complex mode-`i` momentum
`πᵢ = (aᵢ - aᵢ†) / (2i)`. -/
noncomputable def complexMomentumFormulaAt (i : ℕ)
    (x : ComplexOccupationHilbert) (c : ℕ →₀ ℕ) : ℂ :=
  (-Complex.I / 2)
    * (complexAnnihilationFormulaAt i x c
      - complexCreationFormulaAt i x c)

theorem complexCreationFormulaAt_memℓp {i : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFieldDomainAt i) :
    Memℓp (complexCreationFormulaAt i x) 2 := by
  rw [mem_complexFieldDomainAt_iff] at hx
  refine memℓpC_raiseAt_supported i hx (fun c hc => ?_)
    (fun d => ?_)
  · simp [complexCreationFormulaAt, hc]
  · have hne : raiseAt i d i ≠ 0 := by
      rw [raiseAt_apply_self]; omega
    simp only [complexCreationFormulaAt, hne, ↓reduceIte,
      lowerAt_raiseAt, raiseAt_apply_self]
    push_cast
    ring

theorem complexAnnihilationFormulaAt_memℓp {i : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFieldDomainAt i) :
    Memℓp (complexAnnihilationFormulaAt i x) 2 := by
  rw [mem_complexFieldDomainAt_iff] at hx
  have hcomp := memℓpC_comp_injective hx (raiseAt_injective i)
  refine memℓp_config_of_norm_le hcomp fun c => ?_
  simp only [complexAnnihilationFormulaAt, Function.comp_apply,
    raiseAt_apply_self, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.sqrt_le_sqrt
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) (c i)]

theorem complexFieldFormulaAt_memℓp {i : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFieldDomainAt i) :
    Memℓp (complexFieldFormulaAt i x) 2 :=
  (complexCreationFormulaAt_memℓp hx).add
    (complexAnnihilationFormulaAt_memℓp hx)

theorem complexMomentumFormulaAt_memℓp {i : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFieldDomainAt i) :
    Memℓp (complexMomentumFormulaAt i x) 2 :=
  ((complexAnnihilationFormulaAt_memℓp hx).sub
    (complexCreationFormulaAt_memℓp hx)).const_mul _

/-- Complex mode-`i` creation `aᵢ†` on its weighted
domain. -/
noncomputable abbrev complexCreationOperatorAt (i : ℕ) :
    ComplexOccupationHilbert →ₗ.[ℂ]
      ComplexOccupationHilbert where
  domain := complexFieldDomainAt i
  toFun :=
    { toFun := fun x =>
        ⟨complexCreationFormulaAt i x.1,
          complexCreationFormulaAt_memℓp x.2⟩
      map_add' := by
        intro x y
        ext c
        simp only [lp.coeFn_add, Pi.add_apply]
        unfold complexCreationFormulaAt
        by_cases hc : c i = 0 <;> simp [hc, mul_add]
      map_smul' := by
        intro r x
        ext c
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        unfold complexCreationFormulaAt
        by_cases hc : c i = 0 <;> simp [hc] <;> ring }

/-- Complex mode-`i` annihilation `aᵢ` on its weighted
domain. -/
noncomputable abbrev complexAnnihilationOperatorAt (i : ℕ) :
    ComplexOccupationHilbert →ₗ.[ℂ]
      ComplexOccupationHilbert where
  domain := complexFieldDomainAt i
  toFun :=
    { toFun := fun x =>
        ⟨complexAnnihilationFormulaAt i x.1,
          complexAnnihilationFormulaAt_memℓp x.2⟩
      map_add' := by
        intro x y
        ext c
        show complexAnnihilationFormulaAt i (x.1 + y.1) c
          = complexAnnihilationFormulaAt i x.1 c
            + complexAnnihilationFormulaAt i y.1 c
        simp [complexAnnihilationFormulaAt, mul_add]
      map_smul' := by
        intro r x
        ext c
        simp [complexAnnihilationFormulaAt]
        ring }

/-- Complex mode-`i` field `φᵢ` on its weighted domain. -/
noncomputable abbrev complexFieldOperatorAt (i : ℕ) :
    ComplexOccupationHilbert →ₗ.[ℂ]
      ComplexOccupationHilbert where
  domain := complexFieldDomainAt i
  toFun :=
    { toFun := fun x =>
        ⟨complexFieldFormulaAt i x.1,
          complexFieldFormulaAt_memℓp x.2⟩
      map_add' := by
        intro x y
        ext c
        simp only [lp.coeFn_add, Pi.add_apply]
        unfold complexFieldFormulaAt complexCreationFormulaAt
          complexAnnihilationFormulaAt
        by_cases hc : c i = 0 <;> simp [hc] <;> ring
      map_smul' := by
        intro r x
        ext c
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        unfold complexFieldFormulaAt complexCreationFormulaAt
          complexAnnihilationFormulaAt
        by_cases hc : c i = 0 <;> simp [hc] <;> ring }

/-- Complex mode-`i` momentum `πᵢ = (aᵢ - aᵢ†)/(2i)` on
its weighted domain. -/
noncomputable abbrev complexMomentumOperatorAt (i : ℕ) :
    ComplexOccupationHilbert →ₗ.[ℂ]
      ComplexOccupationHilbert where
  domain := complexFieldDomainAt i
  toFun :=
    { toFun := fun x =>
        ⟨complexMomentumFormulaAt i x.1,
          complexMomentumFormulaAt_memℓp x.2⟩
      map_add' := by
        intro x y
        ext c
        simp only [lp.coeFn_add, Pi.add_apply]
        unfold complexMomentumFormulaAt
          complexCreationFormulaAt complexAnnihilationFormulaAt
        by_cases hc : c i = 0 <;> simp [hc] <;> ring
      map_smul' := by
        intro r x
        ext c
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        unfold complexMomentumFormulaAt
          complexCreationFormulaAt complexAnnihilationFormulaAt
        by_cases hc : c i = 0 <;> simp [hc] <;> ring }

theorem complexCreationOperatorAt_apply_apply (i : ℕ)
    (x : complexFieldDomainAt i) (c : ℕ →₀ ℕ) :
    complexCreationOperatorAt i x c
      = complexCreationFormulaAt i x.1 c :=
  rfl

theorem complexAnnihilationOperatorAt_apply_apply (i : ℕ)
    (x : complexFieldDomainAt i) (c : ℕ →₀ ℕ) :
    complexAnnihilationOperatorAt i x c
      = complexAnnihilationFormulaAt i x.1 c :=
  rfl

theorem complexFieldOperatorAt_apply_apply (i : ℕ)
    (x : complexFieldDomainAt i) (c : ℕ →₀ ℕ) :
    complexFieldOperatorAt i x c
      = complexFieldFormulaAt i x.1 c :=
  rfl

theorem complexMomentumOperatorAt_apply_apply (i : ℕ)
    (x : complexFieldDomainAt i) (c : ℕ →₀ ℕ) :
    complexMomentumOperatorAt i x c
      = complexMomentumFormulaAt i x.1 c :=
  rfl

theorem complexFieldOperatorAt_eq_add (i : ℕ)
    (x : complexFieldDomainAt i) :
    complexFieldOperatorAt i x
      = complexCreationOperatorAt i x
        + complexAnnihilationOperatorAt i x := by
  ext c
  simp only [complexFieldOperatorAt_apply_apply,
    complexCreationOperatorAt_apply_apply,
    complexAnnihilationOperatorAt_apply_apply, lp.coeFn_add,
    Pi.add_apply, complexFieldFormulaAt]

theorem complexMomentumOperatorAt_eq (i : ℕ)
    (x : complexFieldDomainAt i) :
    complexMomentumOperatorAt i x
      = (-Complex.I / 2) • (complexAnnihilationOperatorAt i x
          - complexCreationOperatorAt i x) := by
  ext c
  simp only [complexMomentumOperatorAt_apply_apply,
    complexAnnihilationOperatorAt_apply_apply,
    complexCreationOperatorAt_apply_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, lp.coeFn_sub, Pi.sub_apply,
    complexMomentumFormulaAt]

/-! ## Formal adjoint pair and symmetry at mode `i` -/

theorem complexCreationAt_annihilationAt_inner (i : ℕ)
    (x y : complexFieldDomainAt i) :
    inner ℂ (complexCreationOperatorAt i x) y.1
      = inner ℂ x.1 (complexAnnihilationOperatorAt i y) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum,
    tsumC_raiseAt_supported i
      (t := fun c => inner ℂ
        (complexCreationOperatorAt i x c) (y.1 c))
      (by
        intro c hc
        simp [complexCreationOperatorAt_apply_apply,
          complexCreationFormulaAt, hc])]
  apply tsum_congr
  intro d
  have hne : raiseAt i d i ≠ 0 := by
    rw [raiseAt_apply_self]; omega
  show inner ℂ (complexCreationFormulaAt i x.1 (raiseAt i d))
        (y.1 (raiseAt i d))
      = inner ℂ (x.1 d)
        (complexAnnihilationFormulaAt i y.1 d)
  have hcre : complexCreationFormulaAt i x.1 (raiseAt i d)
      = (Real.sqrt ((d i : ℝ) + 1) : ℂ) • x.1 d := by
    simp only [complexCreationFormulaAt, hne, ↓reduceIte,
      lowerAt_raiseAt, raiseAt_apply_self, smul_eq_mul]
    push_cast
    ring
  have hann : complexAnnihilationFormulaAt i y.1 d
      = (Real.sqrt ((d i : ℝ) + 1) : ℂ)
        • y.1 (raiseAt i d) := by
    simp [complexAnnihilationFormulaAt, smul_eq_mul]
  rw [hcre, hann, inner_smul_left, inner_smul_right]
  simp

theorem complexAnnihilationAt_creationAt_inner (i : ℕ)
    (x y : complexFieldDomainAt i) :
    inner ℂ (complexAnnihilationOperatorAt i x) y.1
      = inner ℂ x.1 (complexCreationOperatorAt i y) := by
  have h := complexCreationAt_annihilationAt_inner i y x
  rw [← inner_conj_symm, ← h, inner_conj_symm]

theorem complexFieldOperatorAt_symmetric (i : ℕ)
    (x y : complexFieldDomainAt i) :
    inner ℂ (complexFieldOperatorAt i x) y.1
      = inner ℂ x.1 (complexFieldOperatorAt i y) := by
  rw [complexFieldOperatorAt_eq_add,
    complexFieldOperatorAt_eq_add,
    inner_add_left, inner_add_right,
    complexCreationAt_annihilationAt_inner,
    complexAnnihilationAt_creationAt_inner, add_comm]

theorem complexMomentumOperatorAt_symmetric (i : ℕ)
    (x y : complexFieldDomainAt i) :
    inner ℂ (complexMomentumOperatorAt i x) y.1
      = inner ℂ x.1 (complexMomentumOperatorAt i y) := by
  rw [complexMomentumOperatorAt_eq,
    complexMomentumOperatorAt_eq,
    inner_smul_left, inner_smul_right,
    inner_sub_left, inner_sub_right,
    complexAnnihilationAt_creationAt_inner,
    complexCreationAt_annihilationAt_inner]
  simp only [map_div₀, map_neg, Complex.conj_I,
    Complex.conj_ofNat]
  ring

/-! ## Basis action and finite-support invariance at mode `i` -/

theorem complexCreationOperatorAt_single (i : ℕ)
    (c : ℕ →₀ ℕ) :
    complexCreationOperatorAt i
        ⟨lp.single 2 c 1, complexSingle_mem_fieldDomainAt i c 1⟩
      = (Real.sqrt ((c i : ℝ) + 1) : ℂ)
          • lp.single 2 (raiseAt i c) 1 := by
  ext d
  simp only [complexCreationOperatorAt_apply_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
  by_cases hd : d = raiseAt i c
  · subst hd
    have hne : raiseAt i c i ≠ 0 := by
      rw [raiseAt_apply_self]; omega
    simp [complexCreationFormulaAt, hne, lowerAt_raiseAt,
      raiseAt_apply_self]
  · by_cases hd0 : d i = 0
    · simp [complexCreationFormulaAt, hd0,
        Pi.single_eq_of_ne hd]
    · have hlow : lowerAt i d ≠ c := by
        intro h
        apply hd
        rw [← h, raiseAt_lowerAt hd0]
      simp [complexCreationFormulaAt, hd0,
        Pi.single_eq_of_ne hd, Pi.single_eq_of_ne hlow]

theorem complexAnnihilationOperatorAt_single (i : ℕ)
    (c : ℕ →₀ ℕ) :
    complexAnnihilationOperatorAt i
        ⟨lp.single 2 c 1, complexSingle_mem_fieldDomainAt i c 1⟩
      = (Real.sqrt (c i) : ℂ)
          • lp.single 2 (lowerAt i c) 1 := by
  ext d
  simp only [complexAnnihilationOperatorAt_apply_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
  by_cases hd : d = lowerAt i c
  · subst hd
    by_cases hc : c i = 0
    · simp [complexAnnihilationFormulaAt, hc,
        lowerAt_eq_self_of_zero hc,
        Pi.single_eq_of_ne (raiseAt_ne_self i c)]
    · have hcast : (((lowerAt i c) i : ℕ) : ℝ) + 1
          = (c i : ℝ) := by
        rw [lowerAt_apply_self,
          Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hc)]
        push_cast
        ring
      simp [complexAnnihilationFormulaAt, raiseAt_lowerAt hc,
        hcast]
  · have hraise : raiseAt i d ≠ c := by
      intro h
      exact hd (by rw [← h, lowerAt_raiseAt])
    simp [complexAnnihilationFormulaAt,
      Pi.single_eq_of_ne hd, Pi.single_eq_of_ne hraise]

theorem complexFieldOperatorAt_single (i : ℕ) (c : ℕ →₀ ℕ) :
    complexFieldOperatorAt i
        ⟨lp.single 2 c 1, complexSingle_mem_fieldDomainAt i c 1⟩
      = (Real.sqrt (c i) : ℂ)
          • lp.single 2 (lowerAt i c) 1
        + (Real.sqrt ((c i : ℝ) + 1) : ℂ)
          • lp.single 2 (raiseAt i c) 1 := by
  rw [complexFieldOperatorAt_eq_add,
    complexCreationOperatorAt_single,
    complexAnnihilationOperatorAt_single, add_comm]

theorem complexMomentumOperatorAt_single (i : ℕ)
    (c : ℕ →₀ ℕ) :
    complexMomentumOperatorAt i
        ⟨lp.single 2 c 1, complexSingle_mem_fieldDomainAt i c 1⟩
      = (-Complex.I / 2) • ((Real.sqrt (c i) : ℂ)
            • lp.single 2 (lowerAt i c) 1
          - (Real.sqrt ((c i : ℝ) + 1) : ℂ)
            • lp.single 2 (raiseAt i c) 1) := by
  rw [complexMomentumOperatorAt_eq,
    complexAnnihilationOperatorAt_single,
    complexCreationOperatorAt_single]

theorem complexCreationOperatorAt_mem_finiteSupportDomain
    (i : ℕ) {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain)
    (hxd : x ∈ complexFieldDomainAt i) :
    complexCreationOperatorAt i ⟨x, hxd⟩
      ∈ complexFiniteSupportDomain := by
  apply Set.Finite.subset (hx.image (raiseAt i))
  intro c hc
  simp only [Function.mem_support, ne_eq,
    complexCreationOperatorAt_apply_apply,
    complexCreationFormulaAt] at hc
  by_cases hci : c i = 0
  · simp [hci] at hc
  · have hxne : x (lowerAt i c) ≠ 0 := by
      intro h0
      exact hc (by rw [ite_eq_right hci, h0, mul_zero])
    exact ⟨lowerAt i c, hxne, raiseAt_lowerAt hci⟩

theorem complexAnnihilationOperatorAt_mem_finiteSupportDomain
    (i : ℕ) {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain)
    (hxd : x ∈ complexFieldDomainAt i) :
    complexAnnihilationOperatorAt i ⟨x, hxd⟩
      ∈ complexFiniteSupportDomain := by
  apply Set.Finite.subset (hx.image (lowerAt i))
  intro c hc
  simp only [Function.mem_support, ne_eq,
    complexAnnihilationOperatorAt_apply_apply,
    complexAnnihilationFormulaAt] at hc
  have hxne : x (raiseAt i c) ≠ 0 := by
    intro h0
    exact hc (by rw [h0, mul_zero])
  exact ⟨raiseAt i c, hxne, lowerAt_raiseAt i c⟩

theorem complexFieldOperatorAt_mem_finiteSupportDomain
    (i : ℕ) {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain)
    (hxd : x ∈ complexFieldDomainAt i) :
    complexFieldOperatorAt i ⟨x, hxd⟩
      ∈ complexFiniteSupportDomain := by
  rw [complexFieldOperatorAt_eq_add]
  exact Submodule.add_mem _
    (complexCreationOperatorAt_mem_finiteSupportDomain i hx hxd)
    (complexAnnihilationOperatorAt_mem_finiteSupportDomain
      i hx hxd)

theorem complexMomentumOperatorAt_mem_finiteSupportDomain
    (i : ℕ) {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain)
    (hxd : x ∈ complexFieldDomainAt i) :
    complexMomentumOperatorAt i ⟨x, hxd⟩
      ∈ complexFiniteSupportDomain := by
  rw [complexMomentumOperatorAt_eq]
  exact Submodule.smul_mem _ _
    (Submodule.sub_mem _
      (complexAnnihilationOperatorAt_mem_finiteSupportDomain
        i hx hxd)
      (complexCreationOperatorAt_mem_finiteSupportDomain
        i hx hxd))

/-! ## Smeared complex operators for finite-support test
sequences -/

/-- Coordinate formula for smeared complex creation
`a†(f)`. -/
noncomputable def complexSmearedCreationFormula (f : ℕ →₀ ℝ)
    (x : ComplexOccupationHilbert) (c : ℕ →₀ ℕ) : ℂ :=
  ∑ i ∈ f.support, (f i : ℂ)
    * complexCreationFormulaAt i x c

/-- Coordinate formula for smeared complex annihilation
`a(f)`. -/
noncomputable def complexSmearedAnnihilationFormula
    (f : ℕ →₀ ℝ) (x : ComplexOccupationHilbert)
    (c : ℕ →₀ ℕ) : ℂ :=
  ∑ i ∈ f.support, (f i : ℂ)
    * complexAnnihilationFormulaAt i x c

/-- Coordinate formula for smeared complex field
`φ(f) = a(f) + a†(f)`. -/
noncomputable def complexSmearedFieldFormula (f : ℕ →₀ ℝ)
    (x : ComplexOccupationHilbert) (c : ℕ →₀ ℕ) : ℂ :=
  complexSmearedCreationFormula f x c
    + complexSmearedAnnihilationFormula f x c

/-- Coordinate formula for smeared complex momentum
`π(f) = (a(f) - a†(f)) / (2i)`. -/
noncomputable def complexSmearedMomentumFormula (f : ℕ →₀ ℝ)
    (x : ComplexOccupationHilbert) (c : ℕ →₀ ℕ) : ℂ :=
  (-Complex.I / 2)
    * (complexSmearedAnnihilationFormula f x c
      - complexSmearedCreationFormula f x c)

theorem complexSmearedCreationFormula_memℓp {f : ℕ →₀ ℝ}
    {x : ComplexOccupationHilbert}
    (hx : x ∈ complexSmearedDomain f) :
    Memℓp (complexSmearedCreationFormula f x) 2 := by
  apply Memℓp.finsetSum
  intro i hi
  exact (complexCreationFormulaAt_memℓp
    (complexSmearedDomain_le_fieldDomainAt hi hx)).const_mul
    (f i : ℂ)

theorem complexSmearedAnnihilationFormula_memℓp {f : ℕ →₀ ℝ}
    {x : ComplexOccupationHilbert}
    (hx : x ∈ complexSmearedDomain f) :
    Memℓp (complexSmearedAnnihilationFormula f x) 2 := by
  apply Memℓp.finsetSum
  intro i hi
  exact (complexAnnihilationFormulaAt_memℓp
    (complexSmearedDomain_le_fieldDomainAt hi hx)).const_mul
    (f i : ℂ)

theorem complexSmearedFieldFormula_memℓp {f : ℕ →₀ ℝ}
    {x : ComplexOccupationHilbert}
    (hx : x ∈ complexSmearedDomain f) :
    Memℓp (complexSmearedFieldFormula f x) 2 :=
  (complexSmearedCreationFormula_memℓp hx).add
    (complexSmearedAnnihilationFormula_memℓp hx)

theorem complexSmearedMomentumFormula_memℓp {f : ℕ →₀ ℝ}
    {x : ComplexOccupationHilbert}
    (hx : x ∈ complexSmearedDomain f) :
    Memℓp (complexSmearedMomentumFormula f x) 2 :=
  ((complexSmearedAnnihilationFormula_memℓp hx).sub
    (complexSmearedCreationFormula_memℓp hx)).const_mul _

/-- Smeared complex creation `a†(f)` on its weighted
domain. -/
noncomputable abbrev complexSmearedCreation (f : ℕ →₀ ℝ) :
    ComplexOccupationHilbert →ₗ.[ℂ]
      ComplexOccupationHilbert where
  domain := complexSmearedDomain f
  toFun :=
    { toFun := fun x =>
        ⟨complexSmearedCreationFormula f x.1,
          complexSmearedCreationFormula_memℓp x.2⟩
      map_add' := by
        intro x y
        ext c
        simp only [lp.coeFn_add, Pi.add_apply,
          complexSmearedCreationFormula]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        unfold complexCreationFormulaAt
        by_cases hc : c i = 0 <;> simp [hc] <;> ring
      map_smul' := by
        intro r x
        ext c
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, complexSmearedCreationFormula,
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        unfold complexCreationFormulaAt
        by_cases hc : c i = 0 <;> simp [hc] <;> ring }

/-- Smeared complex annihilation `a(f)` on its weighted
domain. -/
noncomputable abbrev complexSmearedAnnihilation (f : ℕ →₀ ℝ) :
    ComplexOccupationHilbert →ₗ.[ℂ]
      ComplexOccupationHilbert where
  domain := complexSmearedDomain f
  toFun :=
    { toFun := fun x =>
        ⟨complexSmearedAnnihilationFormula f x.1,
          complexSmearedAnnihilationFormula_memℓp x.2⟩
      map_add' := by
        intro x y
        ext c
        simp only [lp.coeFn_add, Pi.add_apply,
          complexSmearedAnnihilationFormula]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp [complexAnnihilationFormulaAt]
        ring
      map_smul' := by
        intro r x
        ext c
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, complexSmearedAnnihilationFormula,
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp [complexAnnihilationFormulaAt]
        ring }

/-- The smeared complex field `φ(f)` on its weighted
domain. -/
noncomputable abbrev complexSmearedField (f : ℕ →₀ ℝ) :
    ComplexOccupationHilbert →ₗ.[ℂ]
      ComplexOccupationHilbert where
  domain := complexSmearedDomain f
  toFun :=
    { toFun := fun x =>
        ⟨complexSmearedFieldFormula f x.1,
          complexSmearedFieldFormula_memℓp x.2⟩
      map_add' := by
        intro x y
        ext c
        have h1 : complexSmearedCreationFormula f (x + y).1 c
            = complexSmearedCreationFormula f x.1 c
              + complexSmearedCreationFormula f y.1 c := by
          have h := congrArg (fun v : ComplexOccupationHilbert => v c)
            (map_add (complexSmearedCreation f).toFun x y)
          exact h
        have h2 : complexSmearedAnnihilationFormula f (x + y).1 c
            = complexSmearedAnnihilationFormula f x.1 c
              + complexSmearedAnnihilationFormula f y.1 c := by
          have h := congrArg (fun v : ComplexOccupationHilbert => v c)
            (map_add (complexSmearedAnnihilation f).toFun x y)
          exact h
        simp only [lp.coeFn_add, Pi.add_apply,
          complexSmearedFieldFormula]
        rw [h1, h2]
        ring
      map_smul' := by
        intro r x
        ext c
        have h1 : complexSmearedCreationFormula f (r • x).1 c
            = r * complexSmearedCreationFormula f x.1 c := by
          have h := congrArg (fun v : ComplexOccupationHilbert => v c)
            (map_smul (complexSmearedCreation f).toFun r x)
          exact h
        have h2 : complexSmearedAnnihilationFormula f (r • x).1 c
            = r * complexSmearedAnnihilationFormula f x.1 c := by
          have h := congrArg (fun v : ComplexOccupationHilbert => v c)
            (map_smul (complexSmearedAnnihilation f).toFun r x)
          exact h
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, complexSmearedFieldFormula]
        rw [h1, h2]
        ring }

/-- The smeared complex momentum `π(f) = (a(f)-a†(f))/(2i)`
on its weighted domain. -/
noncomputable abbrev complexSmearedMomentum (f : ℕ →₀ ℝ) :
    ComplexOccupationHilbert →ₗ.[ℂ]
      ComplexOccupationHilbert where
  domain := complexSmearedDomain f
  toFun :=
    { toFun := fun x =>
        ⟨complexSmearedMomentumFormula f x.1,
          complexSmearedMomentumFormula_memℓp x.2⟩
      map_add' := by
        intro x y
        ext c
        have h1 : complexSmearedCreationFormula f (x + y).1 c
            = complexSmearedCreationFormula f x.1 c
              + complexSmearedCreationFormula f y.1 c := by
          have h := congrArg (fun v : ComplexOccupationHilbert => v c)
            (map_add (complexSmearedCreation f).toFun x y)
          exact h
        have h2 : complexSmearedAnnihilationFormula f (x + y).1 c
            = complexSmearedAnnihilationFormula f x.1 c
              + complexSmearedAnnihilationFormula f y.1 c := by
          have h := congrArg (fun v : ComplexOccupationHilbert => v c)
            (map_add (complexSmearedAnnihilation f).toFun x y)
          exact h
        simp only [lp.coeFn_add, Pi.add_apply,
          complexSmearedMomentumFormula]
        rw [h1, h2]
        ring
      map_smul' := by
        intro r x
        ext c
        have h1 : complexSmearedCreationFormula f (r • x).1 c
            = r * complexSmearedCreationFormula f x.1 c := by
          have h := congrArg (fun v : ComplexOccupationHilbert => v c)
            (map_smul (complexSmearedCreation f).toFun r x)
          exact h
        have h2 : complexSmearedAnnihilationFormula f (r • x).1 c
            = r * complexSmearedAnnihilationFormula f x.1 c := by
          have h := congrArg (fun v : ComplexOccupationHilbert => v c)
            (map_smul (complexSmearedAnnihilation f).toFun r x)
          exact h
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, complexSmearedMomentumFormula]
        rw [h1, h2]
        ring }

theorem complexSmearedCreation_apply_apply (f : ℕ →₀ ℝ)
    (x : complexSmearedDomain f) (c : ℕ →₀ ℕ) :
    complexSmearedCreation f x c
      = complexSmearedCreationFormula f x.1 c :=
  rfl

theorem complexSmearedAnnihilation_apply_apply (f : ℕ →₀ ℝ)
    (x : complexSmearedDomain f) (c : ℕ →₀ ℕ) :
    complexSmearedAnnihilation f x c
      = complexSmearedAnnihilationFormula f x.1 c :=
  rfl

theorem complexSmearedField_apply_apply (f : ℕ →₀ ℝ)
    (x : complexSmearedDomain f) (c : ℕ →₀ ℕ) :
    complexSmearedField f x c
      = complexSmearedFieldFormula f x.1 c :=
  rfl

theorem complexSmearedMomentum_apply_apply (f : ℕ →₀ ℝ)
    (x : complexSmearedDomain f) (c : ℕ →₀ ℕ) :
    complexSmearedMomentum f x c
      = complexSmearedMomentumFormula f x.1 c :=
  rfl

theorem complexSmearedField_eq_add (f : ℕ →₀ ℝ)
    (x : complexSmearedDomain f) :
    complexSmearedField f x
      = complexSmearedCreation f x
        + complexSmearedAnnihilation f x := by
  ext c
  simp only [complexSmearedField_apply_apply,
    complexSmearedCreation_apply_apply,
    complexSmearedAnnihilation_apply_apply, lp.coeFn_add,
    Pi.add_apply, complexSmearedFieldFormula]

theorem complexSmearedMomentum_eq (f : ℕ →₀ ℝ)
    (x : complexSmearedDomain f) :
    complexSmearedMomentum f x
      = (-Complex.I / 2) • (complexSmearedAnnihilation f x
          - complexSmearedCreation f x) := by
  ext c
  simp only [complexSmearedMomentum_apply_apply,
    complexSmearedAnnihilation_apply_apply,
    complexSmearedCreation_apply_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, lp.coeFn_sub, Pi.sub_apply,
    complexSmearedMomentumFormula]

theorem complexSmearedCreation_eq_sum_attach (f : ℕ →₀ ℝ)
    (x : complexSmearedDomain f) :
    complexSmearedCreation f x
      = ∑ i ∈ f.support.attach, (f i.1 : ℂ)
          • complexCreationOperatorAt i.1
            ⟨x.1, complexSmearedDomain_le_fieldDomainAt
              i.2 x.2⟩ := by
  ext c
  simp only [complexSmearedCreation_apply_apply,
    complexSmearedCreationFormula, lp.coeFn_sum,
    Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, complexCreationOperatorAt_apply_apply]
  exact (Finset.sum_attach f.support
    (fun i => (f i : ℂ)
      * complexCreationFormulaAt i x.1 c)).symm

theorem complexSmearedAnnihilation_eq_sum_attach
    (f : ℕ →₀ ℝ) (x : complexSmearedDomain f) :
    complexSmearedAnnihilation f x
      = ∑ i ∈ f.support.attach, (f i.1 : ℂ)
          • complexAnnihilationOperatorAt i.1
            ⟨x.1, complexSmearedDomain_le_fieldDomainAt
              i.2 x.2⟩ := by
  ext c
  simp only [complexSmearedAnnihilation_apply_apply,
    complexSmearedAnnihilationFormula, lp.coeFn_sum,
    Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, complexAnnihilationOperatorAt_apply_apply]
  exact (Finset.sum_attach f.support
    (fun i => (f i : ℂ)
      * complexAnnihilationFormulaAt i x.1 c)).symm

theorem complexSmearedCreation_annihilation_inner
    (f : ℕ →₀ ℝ) (x y : complexSmearedDomain f) :
    inner ℂ (complexSmearedCreation f x) y.1
      = inner ℂ x.1 (complexSmearedAnnihilation f y) := by
  rw [complexSmearedCreation_eq_sum_attach,
    complexSmearedAnnihilation_eq_sum_attach, sum_inner,
    inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_left, inner_smul_right]
  have h := complexCreationAt_annihilationAt_inner i.1
    ⟨x.1, complexSmearedDomain_le_fieldDomainAt i.2 x.2⟩
    ⟨y.1, complexSmearedDomain_le_fieldDomainAt i.2 y.2⟩
  rw [h]
  simp

theorem complexSmearedAnnihilation_creation_inner
    (f : ℕ →₀ ℝ) (x y : complexSmearedDomain f) :
    inner ℂ (complexSmearedAnnihilation f x) y.1
      = inner ℂ x.1 (complexSmearedCreation f y) := by
  rw [complexSmearedAnnihilation_eq_sum_attach,
    complexSmearedCreation_eq_sum_attach, sum_inner,
    inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_left, inner_smul_right]
  have h := complexAnnihilationAt_creationAt_inner i.1
    ⟨x.1, complexSmearedDomain_le_fieldDomainAt i.2 x.2⟩
    ⟨y.1, complexSmearedDomain_le_fieldDomainAt i.2 y.2⟩
  rw [h]
  simp

theorem complexSmearedField_symmetric (f : ℕ →₀ ℝ)
    (x y : complexSmearedDomain f) :
    inner ℂ (complexSmearedField f x) y.1
      = inner ℂ x.1 (complexSmearedField f y) := by
  rw [complexSmearedField_eq_add, complexSmearedField_eq_add,
    inner_add_left, inner_add_right,
    complexSmearedCreation_annihilation_inner,
    complexSmearedAnnihilation_creation_inner, add_comm]

theorem complexSmearedMomentum_symmetric (f : ℕ →₀ ℝ)
    (x y : complexSmearedDomain f) :
    inner ℂ (complexSmearedMomentum f x) y.1
      = inner ℂ x.1 (complexSmearedMomentum f y) := by
  rw [complexSmearedMomentum_eq, complexSmearedMomentum_eq,
    inner_smul_left, inner_smul_right,
    inner_sub_left, inner_sub_right,
    complexSmearedAnnihilation_creation_inner,
    complexSmearedCreation_annihilation_inner]
  simp only [map_div₀, map_neg, Complex.conj_I,
    Complex.conj_ofNat]
  ring

theorem complexSmearedCreation_isFormalAdjoint
    (f : ℕ →₀ ℝ) :
    (complexSmearedCreation f).IsFormalAdjoint
      (complexSmearedAnnihilation f) :=
  fun x y => complexSmearedCreation_annihilation_inner f x y

theorem complexSmearedAnnihilation_isFormalAdjoint
    (f : ℕ →₀ ℝ) :
    (complexSmearedAnnihilation f).IsFormalAdjoint
      (complexSmearedCreation f) :=
  fun x y => complexSmearedAnnihilation_creation_inner f x y

theorem complexSmearedField_isFormalAdjoint (f : ℕ →₀ ℝ) :
    (complexSmearedField f).IsFormalAdjoint
      (complexSmearedField f) :=
  fun x y => complexSmearedField_symmetric f x y

theorem complexSmearedMomentum_isFormalAdjoint
    (f : ℕ →₀ ℝ) :
    (complexSmearedMomentum f).IsFormalAdjoint
      (complexSmearedMomentum f) :=
  fun x y => complexSmearedMomentum_symmetric f x y

theorem complexSmearedCreation_mem_finiteSupportDomain
    (f : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain)
    (hxd : x ∈ complexSmearedDomain f) :
    complexSmearedCreation f ⟨x, hxd⟩
      ∈ complexFiniteSupportDomain := by
  rw [complexSmearedCreation_eq_sum_attach]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _
    (complexCreationOperatorAt_mem_finiteSupportDomain i.1 hx
      (complexSmearedDomain_le_fieldDomainAt i.2 hxd))

theorem complexSmearedAnnihilation_mem_finiteSupportDomain
    (f : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain)
    (hxd : x ∈ complexSmearedDomain f) :
    complexSmearedAnnihilation f ⟨x, hxd⟩
      ∈ complexFiniteSupportDomain := by
  rw [complexSmearedAnnihilation_eq_sum_attach]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _
    (complexAnnihilationOperatorAt_mem_finiteSupportDomain
      i.1 hx (complexSmearedDomain_le_fieldDomainAt i.2 hxd))

theorem complexSmearedField_mem_finiteSupportDomain
    (f : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain)
    (hxd : x ∈ complexSmearedDomain f) :
    complexSmearedField f ⟨x, hxd⟩
      ∈ complexFiniteSupportDomain := by
  rw [complexSmearedField_eq_add]
  exact Submodule.add_mem _
    (complexSmearedCreation_mem_finiteSupportDomain f hx hxd)
    (complexSmearedAnnihilation_mem_finiteSupportDomain
      f hx hxd)

theorem complexSmearedMomentum_mem_finiteSupportDomain
    (f : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain)
    (hxd : x ∈ complexSmearedDomain f) :
    complexSmearedMomentum f ⟨x, hxd⟩
      ∈ complexFiniteSupportDomain := by
  rw [complexSmearedMomentum_eq]
  exact Submodule.smul_mem _ _
    (Submodule.sub_mem _
      (complexSmearedAnnihilation_mem_finiteSupportDomain
        f hx hxd)
      (complexSmearedCreation_mem_finiteSupportDomain
        f hx hxd))

/-! ## Linearity in the test sequence on the common core -/

theorem complexSmearedCreationFormula_eq_sum_of_subset
    {f : ℕ →₀ ℝ} {s : Finset ℕ} (hf : f.support ⊆ s)
    (x : ComplexOccupationHilbert) (c : ℕ →₀ ℕ) :
    complexSmearedCreationFormula f x c
      = ∑ i ∈ s, (f i : ℂ)
          * complexCreationFormulaAt i x c := by
  unfold complexSmearedCreationFormula
  apply Finset.sum_subset hf
  intro i _ hi
  simp [Finsupp.notMem_support_iff.mp hi]

theorem complexSmearedAnnihilationFormula_eq_sum_of_subset
    {f : ℕ →₀ ℝ} {s : Finset ℕ} (hf : f.support ⊆ s)
    (x : ComplexOccupationHilbert) (c : ℕ →₀ ℕ) :
    complexSmearedAnnihilationFormula f x c
      = ∑ i ∈ s, (f i : ℂ)
          * complexAnnihilationFormulaAt i x c := by
  unfold complexSmearedAnnihilationFormula
  apply Finset.sum_subset hf
  intro i _ hi
  simp [Finsupp.notMem_support_iff.mp hi]

theorem complexSmearedCreation_add_on_core (f g : ℕ →₀ ℝ)
    {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    complexSmearedCreation (f + g)
        ⟨x, complexFinite_le_smearedDomain (f + g) hx⟩
      = complexSmearedCreation f
          ⟨x, complexFinite_le_smearedDomain f hx⟩
        + complexSmearedCreation g
          ⟨x, complexFinite_le_smearedDomain g hx⟩ := by
  ext c
  simp only [complexSmearedCreation_apply_apply,
    lp.coeFn_add, Pi.add_apply]
  set s := (f + g).support ∪ f.support ∪ g.support with hs
  rw [complexSmearedCreationFormula_eq_sum_of_subset
      (f := f + g) (s := s)
      (Finset.Subset.trans Finset.subset_union_left
        Finset.subset_union_left),
    complexSmearedCreationFormula_eq_sum_of_subset
      (f := f) (s := s)
      (Finset.Subset.trans Finset.subset_union_right
        Finset.subset_union_left),
    complexSmearedCreationFormula_eq_sum_of_subset
      (f := g) (s := s) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finsupp.add_apply, Complex.ofReal_add, mul_add,
    mul_comm]

theorem complexSmearedAnnihilation_add_on_core
    (f g : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    complexSmearedAnnihilation (f + g)
        ⟨x, complexFinite_le_smearedDomain (f + g) hx⟩
      = complexSmearedAnnihilation f
          ⟨x, complexFinite_le_smearedDomain f hx⟩
        + complexSmearedAnnihilation g
          ⟨x, complexFinite_le_smearedDomain g hx⟩ := by
  ext c
  simp only [complexSmearedAnnihilation_apply_apply,
    lp.coeFn_add, Pi.add_apply]
  set s := (f + g).support ∪ f.support ∪ g.support with hs
  rw [complexSmearedAnnihilationFormula_eq_sum_of_subset
      (f := f + g) (s := s)
      (Finset.Subset.trans Finset.subset_union_left
        Finset.subset_union_left),
    complexSmearedAnnihilationFormula_eq_sum_of_subset
      (f := f) (s := s)
      (Finset.Subset.trans Finset.subset_union_right
        Finset.subset_union_left),
    complexSmearedAnnihilationFormula_eq_sum_of_subset
      (f := g) (s := s) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finsupp.add_apply, Complex.ofReal_add, mul_add,
    mul_comm]

theorem complexSmearedField_add_on_core (f g : ℕ →₀ ℝ)
    {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    complexSmearedField (f + g)
        ⟨x, complexFinite_le_smearedDomain (f + g) hx⟩
      = complexSmearedField f
          ⟨x, complexFinite_le_smearedDomain f hx⟩
        + complexSmearedField g
          ⟨x, complexFinite_le_smearedDomain g hx⟩ := by
  rw [complexSmearedField_eq_add, complexSmearedField_eq_add,
    complexSmearedField_eq_add,
    complexSmearedCreation_add_on_core f g hx,
    complexSmearedAnnihilation_add_on_core f g hx]
  abel

theorem complexSmearedMomentum_add_on_core (f g : ℕ →₀ ℝ)
    {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    complexSmearedMomentum (f + g)
        ⟨x, complexFinite_le_smearedDomain (f + g) hx⟩
      = complexSmearedMomentum f
          ⟨x, complexFinite_le_smearedDomain f hx⟩
        + complexSmearedMomentum g
          ⟨x, complexFinite_le_smearedDomain g hx⟩ := by
  rw [complexSmearedMomentum_eq, complexSmearedMomentum_eq,
    complexSmearedMomentum_eq,
    complexSmearedCreation_add_on_core f g hx,
    complexSmearedAnnihilation_add_on_core f g hx]
  module

theorem complexSmearedCreation_smul_on_core (r : ℝ)
    (f : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    complexSmearedCreation (r • f)
        ⟨x, complexFinite_le_smearedDomain (r • f) hx⟩
      = (r : ℂ) • complexSmearedCreation f
          ⟨x, complexFinite_le_smearedDomain f hx⟩ := by
  ext c
  simp only [complexSmearedCreation_apply_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [complexSmearedCreationFormula_eq_sum_of_subset
      (f := r • f) (s := f.support) Finsupp.support_smul,
    complexSmearedCreationFormula, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp
  ring

theorem complexSmearedAnnihilation_smul_on_core (r : ℝ)
    (f : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    complexSmearedAnnihilation (r • f)
        ⟨x, complexFinite_le_smearedDomain (r • f) hx⟩
      = (r : ℂ) • complexSmearedAnnihilation f
          ⟨x, complexFinite_le_smearedDomain f hx⟩ := by
  ext c
  simp only [complexSmearedAnnihilation_apply_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [complexSmearedAnnihilationFormula_eq_sum_of_subset
      (f := r • f) (s := f.support) Finsupp.support_smul,
    complexSmearedAnnihilationFormula, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp
  ring

theorem complexSmearedField_smul_on_core (r : ℝ)
    (f : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    complexSmearedField (r • f)
        ⟨x, complexFinite_le_smearedDomain (r • f) hx⟩
      = (r : ℂ) • complexSmearedField f
          ⟨x, complexFinite_le_smearedDomain f hx⟩ := by
  rw [complexSmearedField_eq_add, complexSmearedField_eq_add,
    complexSmearedCreation_smul_on_core r f hx,
    complexSmearedAnnihilation_smul_on_core r f hx,
    smul_add]

theorem complexSmearedMomentum_smul_on_core (r : ℝ)
    (f : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    complexSmearedMomentum (r • f)
        ⟨x, complexFinite_le_smearedDomain (r • f) hx⟩
      = (r : ℂ) • complexSmearedMomentum f
          ⟨x, complexFinite_le_smearedDomain f hx⟩ := by
  rw [complexSmearedMomentum_eq, complexSmearedMomentum_eq,
    complexSmearedCreation_smul_on_core r f hx,
    complexSmearedAnnihilation_smul_on_core r f hx]
  module

theorem complexSmearedCreation_zero_on_core
    {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    complexSmearedCreation (0 : ℕ →₀ ℝ)
        ⟨x, complexFinite_le_smearedDomain 0 hx⟩ = 0 := by
  ext c
  simp [complexSmearedCreation_apply_apply,
    complexSmearedCreationFormula]

theorem complexSmearedAnnihilation_zero_on_core
    {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    complexSmearedAnnihilation (0 : ℕ →₀ ℝ)
        ⟨x, complexFinite_le_smearedDomain 0 hx⟩ = 0 := by
  ext c
  simp [complexSmearedAnnihilation_apply_apply,
    complexSmearedAnnihilationFormula]

theorem complexSmearedField_zero_on_core
    {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    complexSmearedField (0 : ℕ →₀ ℝ)
        ⟨x, complexFinite_le_smearedDomain 0 hx⟩ = 0 := by
  rw [complexSmearedField_eq_add,
    complexSmearedCreation_zero_on_core hx,
    complexSmearedAnnihilation_zero_on_core hx, add_zero]

theorem complexSmearedMomentum_zero_on_core
    {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    complexSmearedMomentum (0 : ℕ →₀ ℝ)
        ⟨x, complexFinite_le_smearedDomain 0 hx⟩ = 0 := by
  rw [complexSmearedMomentum_eq,
    complexSmearedCreation_zero_on_core hx,
    complexSmearedAnnihilation_zero_on_core hx]
  simp

theorem complexSmearedCreation_single_on_core (i : ℕ)
    (a : ℝ) {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    complexSmearedCreation (Finsupp.single i a)
        ⟨x, complexFinite_le_smearedDomain
          (Finsupp.single i a) hx⟩
      = (a : ℂ) • complexCreationOperatorAt i
          ⟨x, complexFinite_le_fieldDomainAt i hx⟩ := by
  ext c
  simp only [complexSmearedCreation_apply_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    complexCreationOperatorAt_apply_apply]
  rw [complexSmearedCreationFormula_eq_sum_of_subset
      (f := Finsupp.single i a) (s := {i})
      Finsupp.support_single_subset]
  simp

theorem complexSmearedAnnihilation_single_on_core (i : ℕ)
    (a : ℝ) {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    complexSmearedAnnihilation (Finsupp.single i a)
        ⟨x, complexFinite_le_smearedDomain
          (Finsupp.single i a) hx⟩
      = (a : ℂ) • complexAnnihilationOperatorAt i
          ⟨x, complexFinite_le_fieldDomainAt i hx⟩ := by
  ext c
  simp only [complexSmearedAnnihilation_apply_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    complexAnnihilationOperatorAt_apply_apply]
  rw [complexSmearedAnnihilationFormula_eq_sum_of_subset
      (f := Finsupp.single i a) (s := {i})
      Finsupp.support_single_subset]
  simp

theorem complexSmearedField_single_on_core (i : ℕ)
    (a : ℝ) {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    complexSmearedField (Finsupp.single i a)
        ⟨x, complexFinite_le_smearedDomain
          (Finsupp.single i a) hx⟩
      = (a : ℂ) • complexFieldOperatorAt i
          ⟨x, complexFinite_le_fieldDomainAt i hx⟩ := by
  rw [complexSmearedField_eq_add,
    complexSmearedCreation_single_on_core i a hx,
    complexSmearedAnnihilation_single_on_core i a hx,
    complexFieldOperatorAt_eq_add, smul_add]

theorem complexSmearedMomentum_single_on_core (i : ℕ)
    (a : ℝ) {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    complexSmearedMomentum (Finsupp.single i a)
        ⟨x, complexFinite_le_smearedDomain
          (Finsupp.single i a) hx⟩
      = (a : ℂ) • complexMomentumOperatorAt i
          ⟨x, complexFinite_le_fieldDomainAt i hx⟩ := by
  rw [complexSmearedMomentum_eq,
    complexSmearedCreation_single_on_core i a hx,
    complexSmearedAnnihilation_single_on_core i a hx,
    complexMomentumOperatorAt_eq]
  module

theorem complexSmearedDomain_single_one (i : ℕ) :
    complexSmearedDomain (Finsupp.single i 1)
      = complexFieldDomainAt i := by
  apply Submodule.ext
  intro x
  rw [mem_complexSmearedDomain_iff,
    mem_complexFieldDomainAt_iff]
  simp only [Finsupp.support_single i one_ne_zero,
    Finset.sum_singleton,
    show ∀ r : ℝ, (1 : ℝ) + r = r + 1 from
      fun r => add_comm 1 r]

theorem complexSmearedField_single_one (i : ℕ) :
    complexSmearedField (Finsupp.single i 1)
      = complexFieldOperatorAt i := by
  apply LinearPMap.ext
  · exact complexSmearedDomain_single_one i
  · intro x _ _
    ext c
    simp only [complexSmearedField_apply_apply,
      complexFieldOperatorAt_apply_apply,
      complexSmearedFieldFormula,
      complexSmearedCreationFormula,
      complexSmearedAnnihilationFormula,
      complexFieldFormulaAt]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hcon
      exact absurd (Finsupp.mem_support_iff.mpr (by simp)) hcon
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hcon
      exact absurd (Finsupp.mem_support_iff.mpr (by simp)) hcon

theorem complexSmearedMomentum_single_one (i : ℕ) :
    complexSmearedMomentum (Finsupp.single i 1)
      = complexMomentumOperatorAt i := by
  apply LinearPMap.ext
  · exact complexSmearedDomain_single_one i
  · intro x _ _
    ext c
    simp only [complexSmearedMomentum_apply_apply,
      complexMomentumOperatorAt_apply_apply,
      complexSmearedMomentumFormula,
      complexSmearedCreationFormula,
      complexSmearedAnnihilationFormula,
      complexMomentumFormulaAt]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hcon
      exact absurd (Finsupp.mem_support_iff.mpr (by simp)) hcon
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hcon
      exact absurd (Finsupp.mem_support_iff.mpr (by simp)) hcon

/-! ## CCR coordinate pair identities, complex seat -/

/-- Coordinate of `aᵢ aⱼ† x` at `c`, complex seat. -/
noncomputable def complexAnnCreationCoord (i j : ℕ)
    (x : ComplexOccupationHilbert) (c : ℕ →₀ ℕ) : ℂ :=
  (Real.sqrt ((c i : ℝ) + 1) : ℂ)
    * complexCreationFormulaAt j x (raiseAt i c)

/-- Coordinate of `aᵢ† aⱼ x` at `c`, complex seat. -/
noncomputable def complexCreationAnnCoord (i j : ℕ)
    (x : ComplexOccupationHilbert) (c : ℕ →₀ ℕ) : ℂ :=
  if c i = 0 then 0
  else (Real.sqrt (c i) : ℂ)
    * complexAnnihilationFormulaAt j x (lowerAt i c)

/-- Coordinate of `aᵢ aⱼ x` at `c`, complex seat. -/
noncomputable def complexAnnAnnCoord (i j : ℕ)
    (x : ComplexOccupationHilbert) (c : ℕ →₀ ℕ) : ℂ :=
  (Real.sqrt ((c i : ℝ) + 1) : ℂ)
    * complexAnnihilationFormulaAt j x (raiseAt i c)

/-- Coordinate of `aᵢ† aⱼ† x` at `c`, complex seat. -/
noncomputable def complexCreationCreationCoord (i j : ℕ)
    (x : ComplexOccupationHilbert) (c : ℕ →₀ ℕ) : ℂ :=
  if c i = 0 then 0
  else (Real.sqrt (c i) : ℂ)
    * complexCreationFormulaAt j x (lowerAt i c)

/-- The one-mode-pair CCR at coordinate level, complex
seat: `aᵢaⱼ† - aⱼ†aᵢ = δᵢⱼ`. -/
theorem complexAnnCreationCoord_sub_creationAnnCoord
    (i j : ℕ) (x : ComplexOccupationHilbert) (c : ℕ →₀ ℕ) :
    complexAnnCreationCoord i j x c
        - complexCreationAnnCoord j i x c
      = if i = j then x c else 0 := by
  by_cases hij : i = j
  · subst hij
    have hraise_ne : raiseAt i c i ≠ 0 := by
      rw [raiseAt_apply_self]; omega
    by_cases hc : c i = 0
    · simp [complexAnnCreationCoord, complexCreationAnnCoord,
        complexCreationFormulaAt, complexAnnihilationFormulaAt,
        hc, hraise_ne, lowerAt_raiseAt, raiseAt_apply_self]
    · have hcast : (((lowerAt i c) i : ℕ) : ℝ) + 1
          = (c i : ℝ) := by
        rw [lowerAt_apply_self,
          Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hc)]
        push_cast
        ring
      simp only [complexAnnCreationCoord,
        complexCreationAnnCoord, complexCreationFormulaAt,
        complexAnnihilationFormulaAt, hc, ↓reduceIte,
        hraise_ne, lowerAt_raiseAt, raiseAt_apply_self,
        raiseAt_lowerAt hc, hcast,
        show ¬ c i + 1 = 0 by omega, Nat.cast_add,
        Nat.cast_one]
      have h1 : (Real.sqrt ((c i : ℝ) + 1) : ℂ)
            * (Real.sqrt ((c i : ℝ) + 1) : ℂ)
          = ((c i : ℝ) + 1 : ℂ) := by
        rw [← Complex.ofReal_mul,
          Real.mul_self_sqrt (by positivity)]
        push_cast
        ring
      have h2 : (Real.sqrt (c i : ℝ) : ℂ)
            * (Real.sqrt (c i : ℝ) : ℂ)
          = (c i : ℂ) := by
        rw [← Complex.ofReal_mul,
          Real.mul_self_sqrt (Nat.cast_nonneg _)]
        push_cast
        ring
      have e1 : (Real.sqrt ((c i : ℝ) + 1) : ℂ)
            * ((Real.sqrt ((c i : ℝ) + 1) : ℂ) * x c)
          = (((c i : ℝ) + 1 : ℂ)) * x c := by
        rw [← mul_assoc, h1]
      have e2 : (Real.sqrt (c i : ℝ) : ℂ)
            * ((Real.sqrt (c i : ℝ) : ℂ) * x c)
          = (c i : ℂ) * x c := by
        rw [← mul_assoc, h2]
      rw [e1, e2]
      push_cast
      ring
  · have hraise_j : raiseAt i c j = c j :=
      raiseAt_apply_ne (Ne.symm hij) c
    have hlower_i : lowerAt j c i = c i :=
      lowerAt_apply_ne hij c
    have hcomm : lowerAt j (raiseAt i c)
        = raiseAt i (lowerAt j c) :=
      lowerAt_raiseAt_comm (Ne.symm hij) c
    by_cases hc : c j = 0
    · simp [complexAnnCreationCoord, complexCreationAnnCoord,
        complexCreationFormulaAt, hc, hraise_j, hij]
    · simp only [complexAnnCreationCoord,
        complexCreationAnnCoord, complexCreationFormulaAt,
        complexAnnihilationFormulaAt, hc, ↓reduceIte,
        hraise_j, hlower_i, hcomm, ite_eq_right hij]
      ring

theorem complexAnnAnnCoord_comm (i j : ℕ)
    (x : ComplexOccupationHilbert) (c : ℕ →₀ ℕ) :
    complexAnnAnnCoord i j x c
      = complexAnnAnnCoord j i x c := by
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [complexAnnAnnCoord,
      complexAnnihilationFormulaAt,
      raiseAt_apply_ne (Ne.symm hij) c,
      raiseAt_apply_ne hij c, raiseAt_comm]
    ring

theorem complexCreationCreationCoord_comm (i j : ℕ)
    (x : ComplexOccupationHilbert) (c : ℕ →₀ ℕ) :
    complexCreationCreationCoord i j x c
      = complexCreationCreationCoord j i x c := by
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases hi : c i = 0
    · by_cases hj : c j = 0
      · simp [complexCreationCreationCoord, hi, hj]
      · simp [complexCreationCreationCoord,
          complexCreationFormulaAt, hi, hj,
          lowerAt_apply_ne hij c]
    · by_cases hj : c j = 0
      · simp [complexCreationCreationCoord,
          complexCreationFormulaAt, hi, hj,
          lowerAt_apply_ne (Ne.symm hij) c]
      · simp only [complexCreationCreationCoord,
          complexCreationFormulaAt, hi, hj, ↓reduceIte,
          lowerAt_apply_ne hij c, lowerAt_apply_ne (Ne.symm hij) c,
          lowerAt_comm]
        ring

/-! ## Smeared commutators on the finite-support core -/

theorem complexAnnihilationFormulaAt_smearedCreation
    (i : ℕ) (g : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : x ∈ complexSmearedDomain g) (c : ℕ →₀ ℕ) :
    complexAnnihilationFormulaAt i
        (complexSmearedCreation g ⟨x, hx⟩) c
      = ∑ j ∈ g.support, (g j : ℂ)
          * complexAnnCreationCoord i j x c := by
  unfold complexAnnihilationFormulaAt complexAnnCreationCoord
  rw [complexSmearedCreation_apply_apply,
    complexSmearedCreationFormula, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem complexCreationFormulaAt_smearedAnnihilation
    (j : ℕ) (f : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : x ∈ complexSmearedDomain f) (c : ℕ →₀ ℕ) :
    complexCreationFormulaAt j
        (complexSmearedAnnihilation f ⟨x, hx⟩) c
      = ∑ i ∈ f.support, (f i : ℂ)
          * complexCreationAnnCoord j i x c := by
  unfold complexCreationFormulaAt complexCreationAnnCoord
  by_cases hc : c j = 0
  · simp [hc]
  · simp only [hc, ↓reduceIte,
      complexSmearedAnnihilation_apply_apply,
      complexSmearedAnnihilationFormula, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold complexAnnihilationFormulaAt
    ring

theorem complexAnnihilationFormulaAt_smearedAnnihilation
    (i : ℕ) (g : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : x ∈ complexSmearedDomain g) (c : ℕ →₀ ℕ) :
    complexAnnihilationFormulaAt i
        (complexSmearedAnnihilation g ⟨x, hx⟩) c
      = ∑ j ∈ g.support, (g j : ℂ)
          * complexAnnAnnCoord i j x c := by
  unfold complexAnnihilationFormulaAt complexAnnAnnCoord
  rw [complexSmearedAnnihilation_apply_apply,
    complexSmearedAnnihilationFormula, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem complexCreationFormulaAt_smearedCreation
    (i : ℕ) (g : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : x ∈ complexSmearedDomain g) (c : ℕ →₀ ℕ) :
    complexCreationFormulaAt i
        (complexSmearedCreation g ⟨x, hx⟩) c
      = ∑ j ∈ g.support, (g j : ℂ)
          * complexCreationCreationCoord i j x c := by
  unfold complexCreationFormulaAt
    complexCreationCreationCoord
  by_cases hc : c i = 0
  · simp [hc]
  · simp only [hc, ↓reduceIte,
      complexSmearedCreation_apply_apply,
      complexSmearedCreationFormula, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold complexCreationFormulaAt
    by_cases hj : lowerAt i c j = 0 <;> simp [hj] <;> ring

/-- Double-sum commutator algebra for smeared complex
coordinates. -/
theorem complexSmeared_commutator_coord (f g : ℕ →₀ ℝ)
    (F G : ℕ → ℕ → ℂ) :
    (∑ i ∈ f.support, (f i : ℂ)
        * (∑ j ∈ g.support, (g j : ℂ) * F i j))
      - (∑ j ∈ g.support, (g j : ℂ)
          * (∑ i ∈ f.support, (f i : ℂ) * G j i))
      = ∑ i ∈ f.support, ∑ j ∈ g.support,
          (f i : ℂ) * (g j : ℂ) * (F i j - G j i) := by
  have hfirst : (∑ i ∈ f.support, (f i : ℂ)
        * (∑ j ∈ g.support, (g j : ℂ) * F i j))
      = ∑ i ∈ f.support, ∑ j ∈ g.support,
          (f i : ℂ) * (g j : ℂ) * F i j := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hsecond : (∑ j ∈ g.support, (g j : ℂ)
        * (∑ i ∈ f.support, (f i : ℂ) * G j i))
      = ∑ i ∈ f.support, ∑ j ∈ g.support,
          (f i : ℂ) * (g j : ℂ) * G j i := by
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
finite-support core, complex seat. -/
theorem complexSmearedAnnihilation_smearedCreation_sub
    (f g : ℕ →₀ ℝ)
    {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    complexSmearedAnnihilation f
        ⟨complexSmearedCreation g
            ⟨x, complexFinite_le_smearedDomain g hx⟩,
          complexFinite_le_smearedDomain f
            (complexSmearedCreation_mem_finiteSupportDomain
              g hx (complexFinite_le_smearedDomain g hx))⟩
      - complexSmearedCreation g
          ⟨complexSmearedAnnihilation f
              ⟨x, complexFinite_le_smearedDomain f hx⟩,
            complexFinite_le_smearedDomain g
              (complexSmearedAnnihilation_mem_finiteSupportDomain
                f hx (complexFinite_le_smearedDomain f hx))⟩
      = (testInner f g : ℂ) • x := by
  ext c
  simp only [lp.coeFn_sub, Pi.sub_apply,
    complexSmearedAnnihilation_apply_apply,
    complexSmearedCreation_apply_apply,
    complexSmearedAnnihilationFormula,
    complexSmearedCreationFormula, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [show (∑ i ∈ f.support, (f i : ℂ)
        * complexAnnihilationFormulaAt i
            (complexSmearedCreation g
              ⟨x, complexFinite_le_smearedDomain g hx⟩) c)
      = ∑ i ∈ f.support, (f i : ℂ)
          * (∑ j ∈ g.support, (g j : ℂ)
              * complexAnnCreationCoord i j x c)
    from Finset.sum_congr rfl fun i _ => by
      rw [complexAnnihilationFormulaAt_smearedCreation],
    show (∑ j ∈ g.support, (g j : ℂ)
        * complexCreationFormulaAt j
            (complexSmearedAnnihilation f
              ⟨x, complexFinite_le_smearedDomain f hx⟩) c)
      = ∑ j ∈ g.support, (g j : ℂ)
          * (∑ i ∈ f.support, (f i : ℂ)
              * complexCreationAnnCoord j i x c)
    from Finset.sum_congr rfl fun j _ => by
      rw [complexCreationFormulaAt_smearedAnnihilation],
    complexSmeared_commutator_coord]
  have hinner : ∀ i : ℕ,
      (∑ j ∈ g.support, (f i : ℂ) * (g j : ℂ)
          * (complexAnnCreationCoord i j x c
            - complexCreationAnnCoord j i x c))
        = (f i : ℂ) * (g i : ℂ) * x c := by
    intro i
    by_cases hi : i ∈ g.support
    · rw [Finset.sum_eq_single i]
      · rw [complexAnnCreationCoord_sub_creationAnnCoord]
        simp
      · intro j _ hji
        rw [complexAnnCreationCoord_sub_creationAnnCoord]
        simp [Ne.symm hji]
      · intro hcon
        exact absurd hi hcon
    · have hgi : g i = 0 := Finsupp.notMem_support_iff.mp hi
      rw [hgi]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul]
      apply Finset.sum_eq_zero
      intro j hj
      have hji : i ≠ j := by
        intro h
        exact hi (h ▸ hj)
      rw [complexAnnCreationCoord_sub_creationAnnCoord]
      simp [hji]
  rw [Finset.sum_congr rfl (fun i _ => hinner i)]
  unfold testInner
  push_cast
  rw [Finset.sum_mul]

/-- `[a(f), a(g)] = 0` on the finite-support core,
complex seat. -/
theorem complexSmearedAnnihilation_comm (f g : ℕ →₀ ℝ)
    {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    complexSmearedAnnihilation f
        ⟨complexSmearedAnnihilation g
            ⟨x, complexFinite_le_smearedDomain g hx⟩,
          complexFinite_le_smearedDomain f
            (complexSmearedAnnihilation_mem_finiteSupportDomain
              g hx (complexFinite_le_smearedDomain g hx))⟩
      = complexSmearedAnnihilation g
          ⟨complexSmearedAnnihilation f
              ⟨x, complexFinite_le_smearedDomain f hx⟩,
            complexFinite_le_smearedDomain g
              (complexSmearedAnnihilation_mem_finiteSupportDomain
                f hx (complexFinite_le_smearedDomain f hx))⟩ := by
  ext c
  simp only [complexSmearedAnnihilation_apply_apply,
    complexSmearedAnnihilationFormula]
  rw [show (∑ i ∈ f.support, (f i : ℂ)
        * complexAnnihilationFormulaAt i
            (complexSmearedAnnihilation g
              ⟨x, complexFinite_le_smearedDomain g hx⟩) c)
      = ∑ i ∈ f.support, (f i : ℂ)
          * (∑ j ∈ g.support, (g j : ℂ)
              * complexAnnAnnCoord i j x c)
    from Finset.sum_congr rfl fun i _ => by
      rw [complexAnnihilationFormulaAt_smearedAnnihilation],
    show (∑ j ∈ g.support, (g j : ℂ)
        * complexAnnihilationFormulaAt j
            (complexSmearedAnnihilation f
              ⟨x, complexFinite_le_smearedDomain f hx⟩) c)
      = ∑ j ∈ g.support, (g j : ℂ)
          * (∑ i ∈ f.support, (f i : ℂ)
              * complexAnnAnnCoord j i x c)
    from Finset.sum_congr rfl fun j _ => by
      rw [complexAnnihilationFormulaAt_smearedAnnihilation]]
  have h := complexSmeared_commutator_coord f g
    (fun i j => complexAnnAnnCoord i j x c)
    (fun j i => complexAnnAnnCoord j i x c)
  have hzero : (∑ i ∈ f.support, ∑ j ∈ g.support,
        (f i : ℂ) * (g j : ℂ)
          * (complexAnnAnnCoord i j x c
            - complexAnnAnnCoord j i x c)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rw [complexAnnAnnCoord_comm, sub_self, mul_zero]
  linear_combination h + hzero

/-- `[a†(f), a†(g)] = 0` on the finite-support core,
complex seat. -/
theorem complexSmearedCreation_comm (f g : ℕ →₀ ℝ)
    {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    complexSmearedCreation f
        ⟨complexSmearedCreation g
            ⟨x, complexFinite_le_smearedDomain g hx⟩,
          complexFinite_le_smearedDomain f
            (complexSmearedCreation_mem_finiteSupportDomain
              g hx (complexFinite_le_smearedDomain g hx))⟩
      = complexSmearedCreation g
          ⟨complexSmearedCreation f
              ⟨x, complexFinite_le_smearedDomain f hx⟩,
            complexFinite_le_smearedDomain g
              (complexSmearedCreation_mem_finiteSupportDomain
                f hx (complexFinite_le_smearedDomain f hx))⟩ := by
  ext c
  simp only [complexSmearedCreation_apply_apply,
    complexSmearedCreationFormula]
  rw [show (∑ i ∈ f.support, (f i : ℂ)
        * complexCreationFormulaAt i
            (complexSmearedCreation g
              ⟨x, complexFinite_le_smearedDomain g hx⟩) c)
      = ∑ i ∈ f.support, (f i : ℂ)
          * (∑ j ∈ g.support, (g j : ℂ)
              * complexCreationCreationCoord i j x c)
    from Finset.sum_congr rfl fun i _ => by
      rw [complexCreationFormulaAt_smearedCreation],
    show (∑ j ∈ g.support, (g j : ℂ)
        * complexCreationFormulaAt j
            (complexSmearedCreation f
              ⟨x, complexFinite_le_smearedDomain f hx⟩) c)
      = ∑ j ∈ g.support, (g j : ℂ)
          * (∑ i ∈ f.support, (f i : ℂ)
              * complexCreationCreationCoord j i x c)
    from Finset.sum_congr rfl fun j _ => by
      rw [complexCreationFormulaAt_smearedCreation]]
  have h := complexSmeared_commutator_coord f g
    (fun i j => complexCreationCreationCoord i j x c)
    (fun j i => complexCreationCreationCoord j i x c)
  have hzero : (∑ i ∈ f.support, ∑ j ∈ g.support,
        (f i : ℂ) * (g j : ℂ)
          * (complexCreationCreationCoord i j x c
            - complexCreationCreationCoord j i x c)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rw [complexCreationCreationCoord_comm, sub_self, mul_zero]
  linear_combination h + hzero

theorem complexPMap_apply_add
    (T : ComplexOccupationHilbert →ₗ.[ℂ]
      ComplexOccupationHilbert)
    {y z : ComplexOccupationHilbert}
    (hy : y ∈ T.domain) (hz : z ∈ T.domain) :
    T ⟨y + z, T.domain.add_mem hy hz⟩
      = T ⟨y, hy⟩ + T ⟨z, hz⟩ :=
  map_add T.toFun ⟨y, hy⟩ ⟨z, hz⟩

theorem complexPMap_apply_sub
    (T : ComplexOccupationHilbert →ₗ.[ℂ]
      ComplexOccupationHilbert)
    {y z : ComplexOccupationHilbert}
    (hy : y ∈ T.domain) (hz : z ∈ T.domain) :
    T ⟨y - z, T.domain.sub_mem hy hz⟩
      = T ⟨y, hy⟩ - T ⟨z, hz⟩ :=
  map_sub T.toFun ⟨y, hy⟩ ⟨z, hz⟩

theorem complexPMap_apply_smul
    (T : ComplexOccupationHilbert →ₗ.[ℂ]
      ComplexOccupationHilbert) (w : ℂ)
    {y : ComplexOccupationHilbert} (hy : y ∈ T.domain) :
    T ⟨w • y, T.domain.smul_mem w hy⟩ = w • T ⟨y, hy⟩ :=
  map_smul T.toFun w ⟨y, hy⟩

theorem complexPMap_apply_eq_of_eq
    (T : ComplexOccupationHilbert →ₗ.[ℂ]
      ComplexOccupationHilbert)
    {y z : ComplexOccupationHilbert} (h : y = z)
    (hy : y ∈ T.domain) (hz : z ∈ T.domain) :
    T ⟨y, hy⟩ = T ⟨z, hz⟩ := by
  subst h
  rfl


/-- Expansion of `φ(f)φ(g)` on the core into creation/annihilation terms. -/
theorem complexSmearedField_apply_field_core (f g : ℕ →₀ ℝ)
    {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    complexSmearedField f ⟨complexSmearedField g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedField_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩
      = complexSmearedCreation f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ + complexSmearedCreation f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ + complexSmearedAnnihilation f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ + complexSmearedAnnihilation f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ := by
  calc complexSmearedField f ⟨complexSmearedField g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedField_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩
      = complexSmearedField f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩ + complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (Submodule.add_mem _ (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx)) (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx)))⟩ :=
        complexPMap_apply_eq_of_eq _
          (complexSmearedField_eq_add g
            ⟨x, complexFinite_le_smearedDomain g hx⟩) _ _
    _ = complexSmearedField f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ + complexSmearedField f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ :=
        complexPMap_apply_add _ _ _
    _ = complexSmearedCreation f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ + complexSmearedCreation f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ + complexSmearedAnnihilation f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ + complexSmearedAnnihilation f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ := by
        rw [complexSmearedField_eq_add, complexSmearedField_eq_add]
        abel


/-- Expansion of `φ(f)π(g)` on the core into creation/annihilation terms. -/
theorem complexSmearedField_apply_momentum_core (f g : ℕ →₀ ℝ)
    {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    complexSmearedField f ⟨complexSmearedMomentum g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedMomentum_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩
      = (-Complex.I / 2) • (complexSmearedCreation f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ + complexSmearedAnnihilation f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ - (complexSmearedCreation f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ + complexSmearedAnnihilation f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩)) := by
  calc complexSmearedField f ⟨complexSmearedMomentum g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedMomentum_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩
      = complexSmearedField f ⟨(-Complex.I / 2) • (complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩ - complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩), complexFinite_le_smearedDomain f (Submodule.smul_mem _ _ (Submodule.sub_mem _ (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx)) (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))))⟩ :=
        complexPMap_apply_eq_of_eq _
          (complexSmearedMomentum_eq g
            ⟨x, complexFinite_le_smearedDomain g hx⟩) _ _
    _ = (-Complex.I / 2)
          • (complexSmearedField f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ - complexSmearedField f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩) := by
        rw [complexPMap_apply_smul _ (-Complex.I / 2)
              (complexFinite_le_smearedDomain f
                (Submodule.sub_mem _
                  (complexSmearedAnnihilation_mem_finiteSupportDomain
                    g hx (complexFinite_le_smearedDomain g hx))
                  (complexSmearedCreation_mem_finiteSupportDomain
                    g hx (complexFinite_le_smearedDomain g hx)))),
            complexPMap_apply_sub _
              (complexFinite_le_smearedDomain f
                (complexSmearedAnnihilation_mem_finiteSupportDomain
                  g hx (complexFinite_le_smearedDomain g hx)))
              (complexFinite_le_smearedDomain f
                (complexSmearedCreation_mem_finiteSupportDomain
                  g hx (complexFinite_le_smearedDomain g hx)))]
    _ = (-Complex.I / 2) • (complexSmearedCreation f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ + complexSmearedAnnihilation f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ - (complexSmearedCreation f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ + complexSmearedAnnihilation f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩)) := by
        rw [complexSmearedField_eq_add, complexSmearedField_eq_add]


/-- Expansion of `π(f)φ(g)` on the core into creation/annihilation terms. -/
theorem complexSmearedMomentum_apply_field_core (f g : ℕ →₀ ℝ)
    {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    complexSmearedMomentum f ⟨complexSmearedField g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedField_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩
      = (-Complex.I / 2) • (complexSmearedAnnihilation f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ + complexSmearedAnnihilation f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ - (complexSmearedCreation f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ + complexSmearedCreation f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩)) := by
  calc complexSmearedMomentum f ⟨complexSmearedField g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedField_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩
      = complexSmearedMomentum f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩ + complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (Submodule.add_mem _ (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx)) (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx)))⟩ :=
        complexPMap_apply_eq_of_eq _
          (complexSmearedField_eq_add g
            ⟨x, complexFinite_le_smearedDomain g hx⟩) _ _
    _ = complexSmearedMomentum f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ + complexSmearedMomentum f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ :=
        complexPMap_apply_add _ _ _
    _ = (-Complex.I / 2) • (complexSmearedAnnihilation f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ + complexSmearedAnnihilation f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ - (complexSmearedCreation f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ + complexSmearedCreation f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩)) := by
        rw [complexSmearedMomentum_eq, complexSmearedMomentum_eq]
        module


/-- Expansion of `π(f)π(g)` on the core into creation/annihilation terms. -/
theorem complexSmearedMomentum_apply_momentum_core (f g : ℕ →₀ ℝ)
    {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    complexSmearedMomentum f ⟨complexSmearedMomentum g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedMomentum_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩
      = (-Complex.I / 2) • ((-Complex.I / 2) • (complexSmearedAnnihilation f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ - complexSmearedCreation f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩) - (-Complex.I / 2) • (complexSmearedAnnihilation f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ - complexSmearedCreation f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩)) := by
  calc complexSmearedMomentum f ⟨complexSmearedMomentum g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedMomentum_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩
      = complexSmearedMomentum f ⟨(-Complex.I / 2) • (complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩ - complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩), complexFinite_le_smearedDomain f (Submodule.smul_mem _ _ (Submodule.sub_mem _ (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx)) (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))))⟩ :=
        complexPMap_apply_eq_of_eq _
          (complexSmearedMomentum_eq g
            ⟨x, complexFinite_le_smearedDomain g hx⟩) _ _
    _ = (-Complex.I / 2)
          • (complexSmearedMomentum f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ - complexSmearedMomentum f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩) := by
        rw [complexPMap_apply_smul _ (-Complex.I / 2)
              (complexFinite_le_smearedDomain f
                (Submodule.sub_mem _
                  (complexSmearedAnnihilation_mem_finiteSupportDomain
                    g hx (complexFinite_le_smearedDomain g hx))
                  (complexSmearedCreation_mem_finiteSupportDomain
                    g hx (complexFinite_le_smearedDomain g hx)))),
            complexPMap_apply_sub _
              (complexFinite_le_smearedDomain f
                (complexSmearedAnnihilation_mem_finiteSupportDomain
                  g hx (complexFinite_le_smearedDomain g hx)))
              (complexFinite_le_smearedDomain f
                (complexSmearedCreation_mem_finiteSupportDomain
                  g hx (complexFinite_le_smearedDomain g hx)))]
    _ = (-Complex.I / 2) • ((-Complex.I / 2) • (complexSmearedAnnihilation f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ - complexSmearedCreation f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩) - (-Complex.I / 2) • (complexSmearedAnnihilation f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ - complexSmearedCreation f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩)) := by
        rw [complexSmearedMomentum_eq, complexSmearedMomentum_eq]


/-- `[φ(f), φ(g)] = 0` on the finite-support core. -/
theorem complexSmearedField_comm (f g : ℕ →₀ ℝ)
    {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    complexSmearedField f ⟨complexSmearedField g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedField_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩
      - complexSmearedField g ⟨complexSmearedField f ⟨x, complexFinite_le_smearedDomain f hx⟩, complexFinite_le_smearedDomain g (complexSmearedField_mem_finiteSupportDomain f hx (complexFinite_le_smearedDomain f hx))⟩
      = 0 := by

  have h1 := complexSmearedAnnihilation_smearedCreation_sub
    f g hx
  have h2 := complexSmearedAnnihilation_smearedCreation_sub
    g f hx
  rw [testInner_comm g f] at h2
  have e1 : complexSmearedAnnihilation f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩
      = (testInner f g : ℂ) • x + complexSmearedCreation g ⟨complexSmearedAnnihilation f ⟨x, complexFinite_le_smearedDomain f hx⟩, complexFinite_le_smearedDomain g (complexSmearedAnnihilation_mem_finiteSupportDomain f hx (complexFinite_le_smearedDomain f hx))⟩ := by
    calc complexSmearedAnnihilation f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩
        = (complexSmearedAnnihilation f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩
            - complexSmearedCreation g ⟨complexSmearedAnnihilation f ⟨x, complexFinite_le_smearedDomain f hx⟩, complexFinite_le_smearedDomain g (complexSmearedAnnihilation_mem_finiteSupportDomain f hx (complexFinite_le_smearedDomain f hx))⟩)
          + complexSmearedCreation g ⟨complexSmearedAnnihilation f ⟨x, complexFinite_le_smearedDomain f hx⟩, complexFinite_le_smearedDomain g (complexSmearedAnnihilation_mem_finiteSupportDomain f hx (complexFinite_le_smearedDomain f hx))⟩ := by abel
      _ = (testInner f g : ℂ) • x
            + complexSmearedCreation g ⟨complexSmearedAnnihilation f ⟨x, complexFinite_le_smearedDomain f hx⟩, complexFinite_le_smearedDomain g (complexSmearedAnnihilation_mem_finiteSupportDomain f hx (complexFinite_le_smearedDomain f hx))⟩ := by rw [h1]
  have e2 : complexSmearedAnnihilation g ⟨complexSmearedCreation f ⟨x, complexFinite_le_smearedDomain f hx⟩, complexFinite_le_smearedDomain g (complexSmearedCreation_mem_finiteSupportDomain f hx (complexFinite_le_smearedDomain f hx))⟩
      = (testInner f g : ℂ) • x + complexSmearedCreation f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ := by
    calc complexSmearedAnnihilation g ⟨complexSmearedCreation f ⟨x, complexFinite_le_smearedDomain f hx⟩, complexFinite_le_smearedDomain g (complexSmearedCreation_mem_finiteSupportDomain f hx (complexFinite_le_smearedDomain f hx))⟩
        = (complexSmearedAnnihilation g ⟨complexSmearedCreation f ⟨x, complexFinite_le_smearedDomain f hx⟩, complexFinite_le_smearedDomain g (complexSmearedCreation_mem_finiteSupportDomain f hx (complexFinite_le_smearedDomain f hx))⟩
            - complexSmearedCreation f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩)
          + complexSmearedCreation f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ := by abel
      _ = (testInner f g : ℂ) • x
            + complexSmearedCreation f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ := by rw [h2]
  have h3 := complexSmearedAnnihilation_comm f g hx
  have h4 := complexSmearedCreation_comm f g hx
  rw [complexSmearedField_apply_field_core f g hx, complexSmearedField_apply_field_core g f hx, e1, e2, h3, h4]
  module


/-- `[π(f), π(g)] = 0` on the finite-support core. -/
theorem complexSmearedMomentum_comm (f g : ℕ →₀ ℝ)
    {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    complexSmearedMomentum f ⟨complexSmearedMomentum g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedMomentum_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩
      - complexSmearedMomentum g ⟨complexSmearedMomentum f ⟨x, complexFinite_le_smearedDomain f hx⟩, complexFinite_le_smearedDomain g (complexSmearedMomentum_mem_finiteSupportDomain f hx (complexFinite_le_smearedDomain f hx))⟩
      = 0 := by

  have h1 := complexSmearedAnnihilation_smearedCreation_sub
    f g hx
  have h2 := complexSmearedAnnihilation_smearedCreation_sub
    g f hx
  rw [testInner_comm g f] at h2
  have e1 : complexSmearedAnnihilation f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩
      = (testInner f g : ℂ) • x + complexSmearedCreation g ⟨complexSmearedAnnihilation f ⟨x, complexFinite_le_smearedDomain f hx⟩, complexFinite_le_smearedDomain g (complexSmearedAnnihilation_mem_finiteSupportDomain f hx (complexFinite_le_smearedDomain f hx))⟩ := by
    calc complexSmearedAnnihilation f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩
        = (complexSmearedAnnihilation f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩
            - complexSmearedCreation g ⟨complexSmearedAnnihilation f ⟨x, complexFinite_le_smearedDomain f hx⟩, complexFinite_le_smearedDomain g (complexSmearedAnnihilation_mem_finiteSupportDomain f hx (complexFinite_le_smearedDomain f hx))⟩)
          + complexSmearedCreation g ⟨complexSmearedAnnihilation f ⟨x, complexFinite_le_smearedDomain f hx⟩, complexFinite_le_smearedDomain g (complexSmearedAnnihilation_mem_finiteSupportDomain f hx (complexFinite_le_smearedDomain f hx))⟩ := by abel
      _ = (testInner f g : ℂ) • x
            + complexSmearedCreation g ⟨complexSmearedAnnihilation f ⟨x, complexFinite_le_smearedDomain f hx⟩, complexFinite_le_smearedDomain g (complexSmearedAnnihilation_mem_finiteSupportDomain f hx (complexFinite_le_smearedDomain f hx))⟩ := by rw [h1]
  have e2 : complexSmearedAnnihilation g ⟨complexSmearedCreation f ⟨x, complexFinite_le_smearedDomain f hx⟩, complexFinite_le_smearedDomain g (complexSmearedCreation_mem_finiteSupportDomain f hx (complexFinite_le_smearedDomain f hx))⟩
      = (testInner f g : ℂ) • x + complexSmearedCreation f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ := by
    calc complexSmearedAnnihilation g ⟨complexSmearedCreation f ⟨x, complexFinite_le_smearedDomain f hx⟩, complexFinite_le_smearedDomain g (complexSmearedCreation_mem_finiteSupportDomain f hx (complexFinite_le_smearedDomain f hx))⟩
        = (complexSmearedAnnihilation g ⟨complexSmearedCreation f ⟨x, complexFinite_le_smearedDomain f hx⟩, complexFinite_le_smearedDomain g (complexSmearedCreation_mem_finiteSupportDomain f hx (complexFinite_le_smearedDomain f hx))⟩
            - complexSmearedCreation f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩)
          + complexSmearedCreation f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ := by abel
      _ = (testInner f g : ℂ) • x
            + complexSmearedCreation f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ := by rw [h2]
  have h3 := complexSmearedAnnihilation_comm f g hx
  have h4 := complexSmearedCreation_comm f g hx
  rw [complexSmearedMomentum_apply_momentum_core f g hx, complexSmearedMomentum_apply_momentum_core g f hx, e1, e2, h3, h4]
  module


/-- **Canonical CCR**: `[φ(f), π(g)] = i⟨f,g⟩` on the finite-support core. -/
theorem complexSmearedField_momentum_commutator (f g : ℕ →₀ ℝ)
    {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    complexSmearedField f ⟨complexSmearedMomentum g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedMomentum_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩
      - complexSmearedMomentum g ⟨complexSmearedField f ⟨x, complexFinite_le_smearedDomain f hx⟩, complexFinite_le_smearedDomain g (complexSmearedField_mem_finiteSupportDomain f hx (complexFinite_le_smearedDomain f hx))⟩
      = (Complex.I * (testInner f g : ℂ)) • x := by

  have h1 := complexSmearedAnnihilation_smearedCreation_sub
    f g hx
  have h2 := complexSmearedAnnihilation_smearedCreation_sub
    g f hx
  rw [testInner_comm g f] at h2
  have e1 : complexSmearedAnnihilation f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩
      = (testInner f g : ℂ) • x + complexSmearedCreation g ⟨complexSmearedAnnihilation f ⟨x, complexFinite_le_smearedDomain f hx⟩, complexFinite_le_smearedDomain g (complexSmearedAnnihilation_mem_finiteSupportDomain f hx (complexFinite_le_smearedDomain f hx))⟩ := by
    calc complexSmearedAnnihilation f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩
        = (complexSmearedAnnihilation f ⟨complexSmearedCreation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedCreation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩
            - complexSmearedCreation g ⟨complexSmearedAnnihilation f ⟨x, complexFinite_le_smearedDomain f hx⟩, complexFinite_le_smearedDomain g (complexSmearedAnnihilation_mem_finiteSupportDomain f hx (complexFinite_le_smearedDomain f hx))⟩)
          + complexSmearedCreation g ⟨complexSmearedAnnihilation f ⟨x, complexFinite_le_smearedDomain f hx⟩, complexFinite_le_smearedDomain g (complexSmearedAnnihilation_mem_finiteSupportDomain f hx (complexFinite_le_smearedDomain f hx))⟩ := by abel
      _ = (testInner f g : ℂ) • x
            + complexSmearedCreation g ⟨complexSmearedAnnihilation f ⟨x, complexFinite_le_smearedDomain f hx⟩, complexFinite_le_smearedDomain g (complexSmearedAnnihilation_mem_finiteSupportDomain f hx (complexFinite_le_smearedDomain f hx))⟩ := by rw [h1]
  have e2 : complexSmearedAnnihilation g ⟨complexSmearedCreation f ⟨x, complexFinite_le_smearedDomain f hx⟩, complexFinite_le_smearedDomain g (complexSmearedCreation_mem_finiteSupportDomain f hx (complexFinite_le_smearedDomain f hx))⟩
      = (testInner f g : ℂ) • x + complexSmearedCreation f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ := by
    calc complexSmearedAnnihilation g ⟨complexSmearedCreation f ⟨x, complexFinite_le_smearedDomain f hx⟩, complexFinite_le_smearedDomain g (complexSmearedCreation_mem_finiteSupportDomain f hx (complexFinite_le_smearedDomain f hx))⟩
        = (complexSmearedAnnihilation g ⟨complexSmearedCreation f ⟨x, complexFinite_le_smearedDomain f hx⟩, complexFinite_le_smearedDomain g (complexSmearedCreation_mem_finiteSupportDomain f hx (complexFinite_le_smearedDomain f hx))⟩
            - complexSmearedCreation f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩)
          + complexSmearedCreation f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ := by abel
      _ = (testInner f g : ℂ) • x
            + complexSmearedCreation f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩ := by rw [h2]
  have h3 := complexSmearedAnnihilation_comm f g hx
  have h4 := complexSmearedCreation_comm f g hx
  rw [complexSmearedField_apply_momentum_core f g hx, complexSmearedMomentum_apply_field_core g f hx, e1, e2, h3, h4]
  module


/-- `[π(f), φ(g)] = -i⟨f,g⟩` on the finite-support
core. -/
theorem complexSmearedMomentum_field_commutator
    (f g : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    complexSmearedMomentum f ⟨complexSmearedField g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedField_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩
      - complexSmearedField g ⟨complexSmearedMomentum f ⟨x, complexFinite_le_smearedDomain f hx⟩, complexFinite_le_smearedDomain g (complexSmearedMomentum_mem_finiteSupportDomain f hx (complexFinite_le_smearedDomain f hx))⟩
      = (-(Complex.I * (testInner f g : ℂ))) • x := by
  have h := complexSmearedField_momentum_commutator g f hx
  rw [testInner_comm g f] at h
  rw [← neg_sub, h]
  module

/-- `[a†(f), a(g)] = -⟨f,g⟩` on the finite-support
core. -/
theorem complexSmearedCreation_smearedAnnihilation_sub
    (f g : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    complexSmearedCreation f ⟨complexSmearedAnnihilation g ⟨x, complexFinite_le_smearedDomain g hx⟩, complexFinite_le_smearedDomain f (complexSmearedAnnihilation_mem_finiteSupportDomain g hx (complexFinite_le_smearedDomain g hx))⟩
      - complexSmearedAnnihilation g ⟨complexSmearedCreation f ⟨x, complexFinite_le_smearedDomain f hx⟩, complexFinite_le_smearedDomain g (complexSmearedCreation_mem_finiteSupportDomain f hx (complexFinite_le_smearedDomain f hx))⟩
      = (-(testInner f g : ℂ)) • x := by
  have h := complexSmearedAnnihilation_smearedCreation_sub
    g f hx
  rw [testInner_comm g f] at h
  rw [← neg_sub, h]
  module

/-! ## Vacuum, expectation, two-point functions -/

/-- The complex occupation vacuum `Ω = e₀`. -/
noncomputable def complexOccupationVacuum :
    ComplexOccupationHilbert :=
  lp.single 2 (0 : ℕ →₀ ℕ) 1

theorem complexOccupationVacuum_mem_finiteSupportDomain :
    complexOccupationVacuum ∈ complexFiniteSupportDomain :=
  complexSingle_mem_finiteSupportDomain 0 1

theorem complexOccupationVacuum_norm :
    ‖complexOccupationVacuum‖ = 1 := by
  simp [complexOccupationVacuum, lp.norm_single]

theorem complexInner_vacuum_self :
    inner ℂ complexOccupationVacuum complexOccupationVacuum
      = 1 := by
  simp [complexOccupationVacuum]

theorem complexAnnihilationOperatorAt_vacuum (i : ℕ)
    (hxd : complexOccupationVacuum
      ∈ complexFieldDomainAt i) :
    complexAnnihilationOperatorAt i
        ⟨complexOccupationVacuum, hxd⟩ = 0 := by
  have h : (⟨complexOccupationVacuum, hxd⟩ :
        complexFieldDomainAt i)
      = ⟨lp.single 2 (0 : ℕ →₀ ℕ) 1,
          complexSingle_mem_fieldDomainAt i 0 1⟩ := rfl
  rw [h, complexAnnihilationOperatorAt_single]
  simp

theorem complexCreationOperatorAt_vacuum (i : ℕ)
    (hxd : complexOccupationVacuum
      ∈ complexFieldDomainAt i) :
    complexCreationOperatorAt i
        ⟨complexOccupationVacuum, hxd⟩
      = lp.single 2 (Finsupp.single i 1) 1 := by
  have h : (⟨complexOccupationVacuum, hxd⟩ :
        complexFieldDomainAt i)
      = ⟨lp.single 2 (0 : ℕ →₀ ℕ) 1,
          complexSingle_mem_fieldDomainAt i 0 1⟩ := rfl
  rw [h, complexCreationOperatorAt_single]
  simp [raiseAt_zero]

theorem complexFieldOperatorAt_vacuum (i : ℕ)
    (hxd : complexOccupationVacuum
      ∈ complexFieldDomainAt i) :
    complexFieldOperatorAt i
        ⟨complexOccupationVacuum, hxd⟩
      = lp.single 2 (Finsupp.single i 1) 1 := by
  rw [complexFieldOperatorAt_eq_add,
    complexCreationOperatorAt_vacuum,
    complexAnnihilationOperatorAt_vacuum, add_zero]

theorem complexMomentumOperatorAt_vacuum (i : ℕ)
    (hxd : complexOccupationVacuum
      ∈ complexFieldDomainAt i) :
    complexMomentumOperatorAt i
        ⟨complexOccupationVacuum, hxd⟩
      = (Complex.I / 2)
          • lp.single 2 (Finsupp.single i 1) 1 := by
  rw [complexMomentumOperatorAt_eq,
    complexCreationOperatorAt_vacuum,
    complexAnnihilationOperatorAt_vacuum]
  module

theorem complexSmearedAnnihilation_vacuum (f : ℕ →₀ ℝ)
    (hxd : complexOccupationVacuum
      ∈ complexSmearedDomain f) :
    complexSmearedAnnihilation f
        ⟨complexOccupationVacuum, hxd⟩ = 0 := by
  rw [complexSmearedAnnihilation_eq_sum_attach]
  apply Finset.sum_eq_zero
  intro i _
  rw [complexAnnihilationOperatorAt_vacuum, smul_zero]

theorem complexSmearedCreation_vacuum (f : ℕ →₀ ℝ)
    (hxd : complexOccupationVacuum
      ∈ complexSmearedDomain f) :
    complexSmearedCreation f
        ⟨complexOccupationVacuum, hxd⟩
      = ∑ i ∈ f.support.attach, (f i.1 : ℂ)
          • lp.single 2 (Finsupp.single i.1 1) 1 := by
  rw [complexSmearedCreation_eq_sum_attach]
  apply Finset.sum_congr rfl
  intro i _
  rw [complexCreationOperatorAt_vacuum]

theorem complexSmearedField_vacuum (f : ℕ →₀ ℝ)
    (hxd : complexOccupationVacuum
      ∈ complexSmearedDomain f) :
    complexSmearedField f
        ⟨complexOccupationVacuum, hxd⟩
      = ∑ i ∈ f.support.attach, (f i.1 : ℂ)
          • lp.single 2 (Finsupp.single i.1 1) 1 := by
  rw [complexSmearedField_eq_add,
    complexSmearedCreation_vacuum,
    complexSmearedAnnihilation_vacuum, add_zero]

theorem complexSmearedMomentum_vacuum (f : ℕ →₀ ℝ)
    (hxd : complexOccupationVacuum
      ∈ complexSmearedDomain f) :
    complexSmearedMomentum f
        ⟨complexOccupationVacuum, hxd⟩
      = (Complex.I / 2) • complexSmearedCreation f
          ⟨complexOccupationVacuum, hxd⟩ := by
  rw [complexSmearedMomentum_eq,
    complexSmearedAnnihilation_vacuum]
  module

theorem complexSmearedMomentum_vacuum_eq_field (f : ℕ →₀ ℝ)
    (hxd : complexOccupationVacuum
      ∈ complexSmearedDomain f) :
    complexSmearedMomentum f
        ⟨complexOccupationVacuum, hxd⟩
      = (Complex.I / 2) • complexSmearedField f
          ⟨complexOccupationVacuum, hxd⟩ := by
  rw [complexSmearedMomentum_vacuum, complexSmearedField_eq_add,
    complexSmearedAnnihilation_vacuum, add_zero]

theorem complexInner_single_single_one (a b : ℕ →₀ ℕ) :
    inner ℂ (lp.single 2 a (1 : ℂ) :
        ComplexOccupationHilbert)
      (lp.single 2 b 1)
      = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst h
    simp
  · simp [lp.inner_single_left, lp.single_apply,
      Pi.single_eq_of_ne h, h]

theorem complexInner_smearedField_vacuum_smearedField_vacuum
    (f g : ℕ →₀ ℝ)
    (hfd : complexOccupationVacuum
      ∈ complexSmearedDomain f)
    (hgd : complexOccupationVacuum
      ∈ complexSmearedDomain g) :
    inner ℂ (complexSmearedField f
        ⟨complexOccupationVacuum, hfd⟩)
      (complexSmearedField g
        ⟨complexOccupationVacuum, hgd⟩)
      = (testInner f g : ℂ) := by
  rw [complexSmearedField_vacuum, complexSmearedField_vacuum,
    sum_inner]
  have hterm : ∀ i : f.support,
      inner ℂ ((f i.1 : ℂ)
          • lp.single 2 (Finsupp.single i.1 1) 1 :
          ComplexOccupationHilbert)
        (∑ j ∈ g.support.attach, (g j.1 : ℂ)
          • lp.single 2 (Finsupp.single j.1 1) 1)
        = ∑ j ∈ g.support, (f i.1 : ℂ) * (g j : ℂ)
            * (if i.1 = j then (1 : ℂ) else 0) := by
    intro i
    rw [inner_sum, ← Finset.sum_attach g.support
      (fun j => (f i.1 : ℂ) * (g j : ℂ)
        * (if i.1 = j then (1 : ℂ) else 0))]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_smul_left, inner_smul_right,
      complexInner_single_single_one]
    by_cases hij : i.1 = j.1
    · have hsingle : Finsupp.single i.1 1
          = Finsupp.single j.1 1 := by rw [hij]
      simp [hij, hsingle]
    · have hne : Finsupp.single i.1 1
          ≠ Finsupp.single j.1 1 :=
        fun h => hij (single_one_injective h)
      simp [hij, hne]
  rw [Finset.sum_congr rfl (fun i _ => hterm i),
    Finset.sum_attach f.support
      (fun i => ∑ j ∈ g.support, (f i : ℂ) * (g j : ℂ)
        * (if i = j then (1 : ℂ) else 0))]
  have hreal := sum_ite_testInner f g
  rw [← hreal]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j <;> simp [hij]

theorem complexSmearedField_vacuum_norm_sq (f : ℕ →₀ ℝ)
    (hxd : complexOccupationVacuum
      ∈ complexSmearedDomain f) :
    ‖complexSmearedField f
        ⟨complexOccupationVacuum, hxd⟩‖ ^ 2
      = testInner f f := by
  have h := complexInner_smearedField_vacuum_smearedField_vacuum
    f f hxd hxd
  rw [inner_self_eq_norm_sq_to_K] at h
  have h2 : ((‖complexSmearedField f
        ⟨complexOccupationVacuum, hxd⟩‖ ^ 2 : ℝ) : ℂ)
      = (testInner f f : ℂ) := by
    push_cast
    exact h
  exact_mod_cast h2

theorem complexSmearedMomentum_vacuum_norm_sq (f : ℕ →₀ ℝ)
    (hxd : complexOccupationVacuum
      ∈ complexSmearedDomain f) :
    ‖complexSmearedMomentum f
        ⟨complexOccupationVacuum, hxd⟩‖ ^ 2
      = testInner f f / 4 := by
  rw [complexSmearedMomentum_vacuum_eq_field, norm_smul]
  have hnorm : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by
    simp [norm_div]
  rw [hnorm, mul_pow,
    complexSmearedField_vacuum_norm_sq f hxd]
  ring

theorem complexInner_vacuum_smearedField_vacuum
    (f : ℕ →₀ ℝ)
    (hxd : complexOccupationVacuum
      ∈ complexSmearedDomain f) :
    inner ℂ complexOccupationVacuum
        (complexSmearedField f
          ⟨complexOccupationVacuum, hxd⟩) = 0 := by
  have hsym := complexSmearedField_symmetric f
    ⟨complexOccupationVacuum, hxd⟩
    ⟨complexOccupationVacuum, hxd⟩
  rw [← hsym, complexSmearedField_eq_add,
    inner_add_left]
  have h1 : inner ℂ (complexSmearedCreation f
        ⟨complexOccupationVacuum, hxd⟩)
      complexOccupationVacuum = 0 := by
    have h := complexSmearedCreation_annihilation_inner f
      ⟨complexOccupationVacuum, hxd⟩
      ⟨complexOccupationVacuum, hxd⟩
    rw [complexSmearedAnnihilation_vacuum] at h
    simpa using h
  have h2 : inner ℂ (complexSmearedAnnihilation f
        ⟨complexOccupationVacuum, hxd⟩)
      complexOccupationVacuum = 0 := by
    rw [complexSmearedAnnihilation_vacuum]
    simp
  rw [h1, h2, add_zero]

theorem complexInner_vacuum_smearedMomentum_vacuum
    (f : ℕ →₀ ℝ)
    (hxd : complexOccupationVacuum
      ∈ complexSmearedDomain f) :
    inner ℂ complexOccupationVacuum
        (complexSmearedMomentum f
          ⟨complexOccupationVacuum, hxd⟩) = 0 := by
  rw [complexSmearedMomentum_vacuum_eq_field,
    inner_smul_right,
    complexInner_vacuum_smearedField_vacuum f hxd, mul_zero]

/-- Two-point function `⟨Ω, φ(f)φ(g)Ω⟩ = ⟨f,g⟩`,
complex seat. -/
theorem complexVacuum_two_point_field (f g : ℕ →₀ ℝ) :
    inner ℂ complexOccupationVacuum
        (complexSmearedField f
          ⟨complexSmearedField g
              ⟨complexOccupationVacuum,
                complexFinite_le_smearedDomain g
                  complexOccupationVacuum_mem_finiteSupportDomain⟩,
            complexFinite_le_smearedDomain f
              (complexSmearedField_mem_finiteSupportDomain g
                complexOccupationVacuum_mem_finiteSupportDomain
                (complexFinite_le_smearedDomain g
                  complexOccupationVacuum_mem_finiteSupportDomain))⟩)
      = (testInner f g : ℂ) := by
  have hsym := complexSmearedField_symmetric f
    ⟨complexOccupationVacuum,
      complexFinite_le_smearedDomain f
        complexOccupationVacuum_mem_finiteSupportDomain⟩
    ⟨complexSmearedField g
        ⟨complexOccupationVacuum,
          complexFinite_le_smearedDomain g
            complexOccupationVacuum_mem_finiteSupportDomain⟩,
      complexFinite_le_smearedDomain f
        (complexSmearedField_mem_finiteSupportDomain g
          complexOccupationVacuum_mem_finiteSupportDomain
          (complexFinite_le_smearedDomain g
            complexOccupationVacuum_mem_finiteSupportDomain))⟩
  rw [← hsym]
  exact complexInner_smearedField_vacuum_smearedField_vacuum
    f g _ _

/-- Two-point function `⟨Ω, π(f)π(g)Ω⟩ = ⟨f,g⟩/4`. -/
theorem complexVacuum_two_point_momentum (f g : ℕ →₀ ℝ) :
    inner ℂ complexOccupationVacuum
        (complexSmearedMomentum f
          ⟨complexSmearedMomentum g
              ⟨complexOccupationVacuum,
                complexFinite_le_smearedDomain g
                  complexOccupationVacuum_mem_finiteSupportDomain⟩,
            complexFinite_le_smearedDomain f
              (complexSmearedMomentum_mem_finiteSupportDomain g
                complexOccupationVacuum_mem_finiteSupportDomain
                (complexFinite_le_smearedDomain g
                  complexOccupationVacuum_mem_finiteSupportDomain))⟩)
      = ((testInner f g / 4 : ℝ) : ℂ) := by
  have hsym := complexSmearedMomentum_symmetric f
    ⟨complexOccupationVacuum,
      complexFinite_le_smearedDomain f
        complexOccupationVacuum_mem_finiteSupportDomain⟩
    ⟨complexSmearedMomentum g
        ⟨complexOccupationVacuum,
          complexFinite_le_smearedDomain g
            complexOccupationVacuum_mem_finiteSupportDomain⟩,
      complexFinite_le_smearedDomain f
        (complexSmearedMomentum_mem_finiteSupportDomain g
          complexOccupationVacuum_mem_finiteSupportDomain
          (complexFinite_le_smearedDomain g
            complexOccupationVacuum_mem_finiteSupportDomain))⟩
  rw [← hsym]
  show inner ℂ (complexSmearedMomentum f
        ⟨complexOccupationVacuum,
          complexFinite_le_smearedDomain f
            complexOccupationVacuum_mem_finiteSupportDomain⟩)
      (complexSmearedMomentum g
        ⟨complexOccupationVacuum,
          complexFinite_le_smearedDomain g
            complexOccupationVacuum_mem_finiteSupportDomain⟩)
      = ((testInner f g / 4 : ℝ) : ℂ)
  rw [complexSmearedMomentum_vacuum_eq_field f,
    complexSmearedMomentum_vacuum_eq_field g,
    inner_smul_left, inner_smul_right,
    complexInner_smearedField_vacuum_smearedField_vacuum]
  simp only [map_div₀, Complex.conj_I, Complex.conj_ofNat]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Mixed two-point `⟨Ω, φ(f)π(g)Ω⟩ = (i/2)⟨f,g⟩`. -/
theorem complexVacuum_two_point_field_momentum
    (f g : ℕ →₀ ℝ) :
    inner ℂ complexOccupationVacuum
        (complexSmearedField f
          ⟨complexSmearedMomentum g
              ⟨complexOccupationVacuum,
                complexFinite_le_smearedDomain g
                  complexOccupationVacuum_mem_finiteSupportDomain⟩,
            complexFinite_le_smearedDomain f
              (complexSmearedMomentum_mem_finiteSupportDomain g
                complexOccupationVacuum_mem_finiteSupportDomain
                (complexFinite_le_smearedDomain g
                  complexOccupationVacuum_mem_finiteSupportDomain))⟩)
      = (Complex.I / 2) * (testInner f g : ℂ) := by
  have hsym := complexSmearedField_symmetric f
    ⟨complexOccupationVacuum,
      complexFinite_le_smearedDomain f
        complexOccupationVacuum_mem_finiteSupportDomain⟩
    ⟨complexSmearedMomentum g
        ⟨complexOccupationVacuum,
          complexFinite_le_smearedDomain g
            complexOccupationVacuum_mem_finiteSupportDomain⟩,
      complexFinite_le_smearedDomain f
        (complexSmearedMomentum_mem_finiteSupportDomain g
          complexOccupationVacuum_mem_finiteSupportDomain
          (complexFinite_le_smearedDomain g
            complexOccupationVacuum_mem_finiteSupportDomain))⟩
  rw [← hsym]
  show inner ℂ (complexSmearedField f
        ⟨complexOccupationVacuum,
          complexFinite_le_smearedDomain f
            complexOccupationVacuum_mem_finiteSupportDomain⟩)
      (complexSmearedMomentum g
        ⟨complexOccupationVacuum,
          complexFinite_le_smearedDomain g
            complexOccupationVacuum_mem_finiteSupportDomain⟩)
      = (Complex.I / 2) * (testInner f g : ℂ)
  rw [complexSmearedMomentum_vacuum_eq_field g,
    inner_smul_right,
    complexInner_smearedField_vacuum_smearedField_vacuum]

/-- Mixed two-point `⟨Ω, π(f)φ(g)Ω⟩ = -(i/2)⟨f,g⟩`.
The difference with `φπ` is the CCR `i⟨f,g⟩`. -/
theorem complexVacuum_two_point_momentum_field
    (f g : ℕ →₀ ℝ) :
    inner ℂ complexOccupationVacuum
        (complexSmearedMomentum f
          ⟨complexSmearedField g
              ⟨complexOccupationVacuum,
                complexFinite_le_smearedDomain g
                  complexOccupationVacuum_mem_finiteSupportDomain⟩,
            complexFinite_le_smearedDomain f
              (complexSmearedField_mem_finiteSupportDomain g
                complexOccupationVacuum_mem_finiteSupportDomain
                (complexFinite_le_smearedDomain g
                  complexOccupationVacuum_mem_finiteSupportDomain))⟩)
      = (-(Complex.I / 2)) * (testInner f g : ℂ) := by
  have hsym := complexSmearedMomentum_symmetric f
    ⟨complexOccupationVacuum,
      complexFinite_le_smearedDomain f
        complexOccupationVacuum_mem_finiteSupportDomain⟩
    ⟨complexSmearedField g
        ⟨complexOccupationVacuum,
          complexFinite_le_smearedDomain g
            complexOccupationVacuum_mem_finiteSupportDomain⟩,
      complexFinite_le_smearedDomain f
        (complexSmearedField_mem_finiteSupportDomain g
          complexOccupationVacuum_mem_finiteSupportDomain
          (complexFinite_le_smearedDomain g
            complexOccupationVacuum_mem_finiteSupportDomain))⟩
  rw [← hsym, complexSmearedMomentum_vacuum_eq_field,
    inner_smul_left,
    complexInner_smearedField_vacuum_smearedField_vacuum]
  simp only [map_div₀, Complex.conj_I, Complex.conj_ofNat]
  ring

/-- Vacuum uncertainty saturation at this normalization:
`‖φ(f)Ω‖² · ‖π(f)Ω‖² = ⟨f,f⟩² / 4`. -/
theorem complexVacuum_uncertainty_product (f : ℕ →₀ ℝ)
    (hxd : complexOccupationVacuum
      ∈ complexSmearedDomain f) :
    ‖complexSmearedField f
        ⟨complexOccupationVacuum, hxd⟩‖ ^ 2
      * ‖complexSmearedMomentum f
          ⟨complexOccupationVacuum, hxd⟩‖ ^ 2
      = (testInner f f) ^ 2 / 4 := by
  rw [complexSmearedField_vacuum_norm_sq f hxd,
    complexSmearedMomentum_vacuum_norm_sq f hxd]
  ring

/-! ## The real seat embeds; conjugation -/

theorem memℓp_ofReal_iff {g : (ℕ →₀ ℕ) → ℝ} :
    Memℓp (fun c => (g c : ℂ)) 2 ↔ Memℓp g 2 := by
  constructor
  · intro h
    refine memℓp_config_of_norm_le h fun c => ?_
    simp [Complex.norm_real]
  · intro h
    refine memℓp_config_of_norm_le h fun c => ?_
    simp [Complex.norm_real]

/-- Embedding of the real occupation seat into the
complex seat, coordinatewise. -/
noncomputable def realToComplexOccupation
    (x : OccupationHilbert) : ComplexOccupationHilbert :=
  ⟨fun c => (x c : ℂ),
    memℓp_ofReal_iff.mpr (lp.memℓp x)⟩

theorem realToComplexOccupation_apply
    (x : OccupationHilbert) (c : ℕ →₀ ℕ) :
    realToComplexOccupation x c = (x c : ℂ) :=
  rfl

theorem realToComplexOccupation_zero :
    realToComplexOccupation 0 = 0 := by
  ext c
  simp [realToComplexOccupation_apply]

theorem realToComplexOccupation_add (x y : OccupationHilbert) :
    realToComplexOccupation (x + y)
      = realToComplexOccupation x
        + realToComplexOccupation y := by
  ext c
  simp [realToComplexOccupation_apply]

theorem realToComplexOccupation_sub (x y : OccupationHilbert) :
    realToComplexOccupation (x - y)
      = realToComplexOccupation x
        - realToComplexOccupation y := by
  ext c
  simp [realToComplexOccupation_apply]

theorem realToComplexOccupation_smul (r : ℝ)
    (x : OccupationHilbert) :
    realToComplexOccupation (r • x)
      = (r : ℂ) • realToComplexOccupation x := by
  ext c
  show ((r • x) c : ℂ) = (r : ℂ) * (x c : ℂ)
  simp [smul_eq_mul]

theorem realToComplexOccupation_injective :
    Function.Injective realToComplexOccupation := by
  intro x y h
  ext c
  have hc := congrArg (fun v : ComplexOccupationHilbert => v c) h
  simp only [realToComplexOccupation_apply] at hc
  exact_mod_cast hc

theorem complexInner_realToComplex (x y : OccupationHilbert) :
    inner ℂ (realToComplexOccupation x)
        (realToComplexOccupation y)
      = (inner ℝ x y : ℂ) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum,
    Complex.ofReal_tsum]
  apply tsum_congr
  intro c
  simp [realToComplexOccupation_apply, RCLike.inner_apply,
    mul_comm]

theorem norm_realToComplex (x : OccupationHilbert) :
    ‖realToComplexOccupation x‖ = ‖x‖ := by
  have h := complexInner_realToComplex x x
  rw [inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖realToComplexOccupation x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h3 : ((‖realToComplexOccupation x‖ ^ 2 : ℝ) : ℂ)
        = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      push_cast at h
      exact h
    exact_mod_cast h3
  nlinarith [norm_nonneg (realToComplexOccupation x),
    norm_nonneg x, sq_nonneg
      (‖realToComplexOccupation x‖ - ‖x‖)]

theorem realToComplex_mem_complexSmearedDomain_iff
    (f : ℕ →₀ ℝ) (x : OccupationHilbert) :
    realToComplexOccupation x ∈ complexSmearedDomain f
      ↔ x ∈ smearedDomain f := by
  rw [mem_complexSmearedDomain_iff]
  have hfun : (fun c => (Real.sqrt
        (1 + ∑ i ∈ f.support, (c i : ℝ)) : ℂ)
        * realToComplexOccupation x c)
      = fun c => ((Real.sqrt
          (1 + ∑ i ∈ f.support, (c i : ℝ)) * x c : ℝ) : ℂ) := by
    funext c
    simp [realToComplexOccupation_apply]
  rw [hfun, memℓp_ofReal_iff]
  exact Iff.rfl

theorem realToComplex_mem_complexFieldDomainAt_iff
    (i : ℕ) (x : OccupationHilbert) :
    realToComplexOccupation x ∈ complexFieldDomainAt i
      ↔ x ∈ fieldDomainAt i := by
  rw [mem_complexFieldDomainAt_iff]
  have hfun : (fun c =>
        (Real.sqrt ((c i : ℝ) + 1) : ℂ)
          * realToComplexOccupation x c)
      = fun c => ((Real.sqrt ((c i : ℝ) + 1) * x c : ℝ) : ℂ) := by
    funext c
    simp [realToComplexOccupation_apply]
  rw [hfun, memℓp_ofReal_iff]
  exact Iff.rfl

theorem complexCreationFormulaAt_embed (i : ℕ)
    (x : OccupationHilbert) (c : ℕ →₀ ℕ) :
    complexCreationFormulaAt i (realToComplexOccupation x) c
      = (creationFormulaAt i x c : ℂ) := by
  by_cases hc : c i = 0
  · simp [complexCreationFormulaAt, creationFormulaAt, hc]
  · simp [complexCreationFormulaAt, creationFormulaAt, hc,
      realToComplexOccupation_apply]

theorem complexAnnihilationFormulaAt_embed (i : ℕ)
    (x : OccupationHilbert) (c : ℕ →₀ ℕ) :
    complexAnnihilationFormulaAt i
        (realToComplexOccupation x) c
      = (annihilationFormulaAt i x c : ℂ) := by
  simp [complexAnnihilationFormulaAt, annihilationFormulaAt,
    realToComplexOccupation_apply]

theorem complexSmearedCreation_embed (f : ℕ →₀ ℝ)
    {x : OccupationHilbert} (hx : x ∈ smearedDomain f) :
    complexSmearedCreation f
        ⟨realToComplexOccupation x,
          (realToComplex_mem_complexSmearedDomain_iff f x).mpr
            hx⟩
      = realToComplexOccupation
          (smearedCreation f ⟨x, hx⟩) := by
  ext c
  simp only [complexSmearedCreation_apply_apply,
    realToComplexOccupation_apply, smearedCreation_apply_apply,
    complexSmearedCreationFormula, smearedCreationFormula,
    complexCreationFormulaAt_embed]
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

theorem complexSmearedAnnihilation_embed (f : ℕ →₀ ℝ)
    {x : OccupationHilbert} (hx : x ∈ smearedDomain f) :
    complexSmearedAnnihilation f
        ⟨realToComplexOccupation x,
          (realToComplex_mem_complexSmearedDomain_iff f x).mpr
            hx⟩
      = realToComplexOccupation
          (smearedAnnihilation f ⟨x, hx⟩) := by
  ext c
  simp only [complexSmearedAnnihilation_apply_apply,
    realToComplexOccupation_apply,
    smearedAnnihilation_apply_apply,
    complexSmearedAnnihilationFormula,
    smearedAnnihilationFormula,
    complexAnnihilationFormulaAt_embed]
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

theorem complexSmearedField_embed (f : ℕ →₀ ℝ)
    {x : OccupationHilbert} (hx : x ∈ smearedDomain f) :
    complexSmearedField f
        ⟨realToComplexOccupation x,
          (realToComplex_mem_complexSmearedDomain_iff f x).mpr
            hx⟩
      = realToComplexOccupation
          (smearedField f ⟨x, hx⟩) := by
  rw [complexSmearedField_eq_add,
    complexSmearedCreation_embed f hx,
    complexSmearedAnnihilation_embed f hx,
    smearedField_eq_add, realToComplexOccupation_add]

/-- Momentum on an embedded real vector is purely
imaginary: `π(f)` of a real vector is `-(i/2)` times the
embedded real antisymmetric part. This is exactly what
the real seat could not form. -/
theorem complexSmearedMomentum_embed (f : ℕ →₀ ℝ)
    {x : OccupationHilbert} (hx : x ∈ smearedDomain f) :
    complexSmearedMomentum f
        ⟨realToComplexOccupation x,
          (realToComplex_mem_complexSmearedDomain_iff f x).mpr
            hx⟩
      = (-Complex.I / 2) • realToComplexOccupation
          (smearedAnnihilation f ⟨x, hx⟩
            - smearedCreation f ⟨x, hx⟩) := by
  rw [complexSmearedMomentum_eq,
    complexSmearedAnnihilation_embed f hx,
    complexSmearedCreation_embed f hx,
    realToComplexOccupation_sub]

/-- Coordinate conjugation on the complex seat. -/
noncomputable def complexConjugationOccupation
    (x : ComplexOccupationHilbert) :
    ComplexOccupationHilbert :=
  ⟨fun c => (starRingEnd ℂ) (x c),
    memℓp_config_of_norm_le (lp.memℓp x) fun c => by
      simp⟩

theorem complexConjugationOccupation_apply
    (x : ComplexOccupationHilbert) (c : ℕ →₀ ℕ) :
    complexConjugationOccupation x c
      = (starRingEnd ℂ) (x c) :=
  rfl

theorem complexConjugationOccupation_add
    (x y : ComplexOccupationHilbert) :
    complexConjugationOccupation (x + y)
      = complexConjugationOccupation x
        + complexConjugationOccupation y := by
  ext c
  simp [complexConjugationOccupation_apply]

theorem complexConjugationOccupation_smul (z : ℂ)
    (x : ComplexOccupationHilbert) :
    complexConjugationOccupation (z • x)
      = (starRingEnd ℂ) z
        • complexConjugationOccupation x := by
  ext c
  simp [complexConjugationOccupation_apply, smul_eq_mul]

theorem complexConjugationOccupation_involutive :
    Function.Involutive complexConjugationOccupation := by
  intro x
  ext c
  simp [complexConjugationOccupation_apply]

theorem complexConjugationOccupation_embed
    (x : OccupationHilbert) :
    complexConjugationOccupation
        (realToComplexOccupation x)
      = realToComplexOccupation x := by
  ext c
  simp [complexConjugationOccupation_apply,
    realToComplexOccupation_apply]

theorem complexInner_conjugation
    (x y : ComplexOccupationHilbert) :
    inner ℂ (complexConjugationOccupation x)
        (complexConjugationOccupation y)
      = (starRingEnd ℂ) (inner ℂ x y) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro c
  simp [complexConjugationOccupation_apply,
    RCLike.inner_apply, mul_comm]

theorem norm_complexConjugation
    (x : ComplexOccupationHilbert) :
    ‖complexConjugationOccupation x‖ = ‖x‖ := by
  have h := complexInner_conjugation x x
  rw [inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at h
  simp only [map_pow] at h
  simp at h
  have h2 : ‖complexConjugationOccupation x‖ ^ 2
      = ‖x‖ ^ 2 := by
    have h3 : ((‖complexConjugationOccupation x‖ ^ 2 : ℝ) : ℂ)
        = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      push_cast at h
      exact h
    exact_mod_cast h3
  nlinarith [norm_nonneg (complexConjugationOccupation x),
    norm_nonneg x, sq_nonneg
      (‖complexConjugationOccupation x‖ - ‖x‖)]

theorem complexConjugation_mem_smearedDomain_iff
    (f : ℕ →₀ ℝ) (x : ComplexOccupationHilbert) :
    complexConjugationOccupation x
        ∈ complexSmearedDomain f
      ↔ x ∈ complexSmearedDomain f := by
  rw [mem_complexSmearedDomain_iff,
    mem_complexSmearedDomain_iff]
  constructor
  · intro h
    refine memℓp_config_of_norm_le h fun c => ?_
    simp [complexConjugationOccupation_apply, norm_mul]
  · intro h
    refine memℓp_config_of_norm_le h fun c => ?_
    simp [complexConjugationOccupation_apply, norm_mul]

theorem complexCreationFormulaAt_conj (i : ℕ)
    (x : ComplexOccupationHilbert) (c : ℕ →₀ ℕ) :
    (starRingEnd ℂ) (complexCreationFormulaAt i x c)
      = complexCreationFormulaAt i
          (complexConjugationOccupation x) c := by
  by_cases hc : c i = 0
  · simp [complexCreationFormulaAt, hc]
  · simp [complexCreationFormulaAt, hc,
      complexConjugationOccupation_apply]

theorem complexAnnihilationFormulaAt_conj (i : ℕ)
    (x : ComplexOccupationHilbert) (c : ℕ →₀ ℕ) :
    (starRingEnd ℂ) (complexAnnihilationFormulaAt i x c)
      = complexAnnihilationFormulaAt i
          (complexConjugationOccupation x) c := by
  simp [complexAnnihilationFormulaAt,
    complexConjugationOccupation_apply]

theorem complexSmearedCreationFormula_conj (f : ℕ →₀ ℝ)
    (x : ComplexOccupationHilbert) (c : ℕ →₀ ℕ) :
    (starRingEnd ℂ) (complexSmearedCreationFormula f x c)
      = complexSmearedCreationFormula f
          (complexConjugationOccupation x) c := by
  simp only [complexSmearedCreationFormula, map_sum,
    map_mul, Complex.conj_ofReal,
    complexCreationFormulaAt_conj]

theorem complexSmearedAnnihilationFormula_conj (f : ℕ →₀ ℝ)
    (x : ComplexOccupationHilbert) (c : ℕ →₀ ℕ) :
    (starRingEnd ℂ)
        (complexSmearedAnnihilationFormula f x c)
      = complexSmearedAnnihilationFormula f
          (complexConjugationOccupation x) c := by
  simp only [complexSmearedAnnihilationFormula, map_sum,
    map_mul, Complex.conj_ofReal,
    complexAnnihilationFormulaAt_conj]

/-- Conjugation fixes the field: `J φ(f) = φ(f) J`. -/
theorem complexConjugation_smearedField (f : ℕ →₀ ℝ)
    {x : ComplexOccupationHilbert}
    (hx : x ∈ complexSmearedDomain f) :
    complexConjugationOccupation
        (complexSmearedField f ⟨x, hx⟩)
      = complexSmearedField f
          ⟨complexConjugationOccupation x,
            (complexConjugation_mem_smearedDomain_iff f x).mpr
              hx⟩ := by
  ext c
  simp only [complexConjugationOccupation_apply,
    complexSmearedField_apply_apply,
    complexSmearedFieldFormula, map_add,
    complexSmearedCreationFormula_conj,
    complexSmearedAnnihilationFormula_conj]

/-- Conjugation negates momentum: `J π(f) = -π(f) J`.
Momentum is the conjugation-odd operator. -/
theorem complexConjugation_smearedMomentum (f : ℕ →₀ ℝ)
    {x : ComplexOccupationHilbert}
    (hx : x ∈ complexSmearedDomain f) :
    complexConjugationOccupation
        (complexSmearedMomentum f ⟨x, hx⟩)
      = -complexSmearedMomentum f
          ⟨complexConjugationOccupation x,
            (complexConjugation_mem_smearedDomain_iff f x).mpr
              hx⟩ := by
  ext c
  simp only [complexConjugationOccupation_apply,
    complexSmearedMomentum_apply_apply,
    complexSmearedMomentumFormula, lp.coeFn_neg,
    Pi.neg_apply, map_mul, map_sub, map_div₀, map_neg,
    Complex.conj_I, Complex.conj_ofNat,
    complexSmearedCreationFormula_conj,
    complexSmearedAnnihilationFormula_conj]
  ring

/-! ## Kills: unboundedness, proper domain, unsmeared
momentum -/

theorem complexSmearedCreation_single_mode_coord
    (f : ℕ →₀ ℝ) (i n : ℕ) (hi : i ∈ f.support) :
    complexSmearedCreation f
        ⟨lp.single 2 (Finsupp.single i n) 1,
          complexSingle_mem_smearedDomain f _ 1⟩
        (Finsupp.single i (n + 1))
      = (f i : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ) := by
  rw [complexSmearedCreation_apply_apply,
    complexSmearedCreationFormula, Finset.sum_eq_single i]
  · unfold complexCreationFormulaAt
    have hci : Finsupp.single i (n + 1) i = n + 1 := by simp
    have hne : Finsupp.single i (n + 1) i ≠ 0 := by
      rw [hci]; omega
    simp only [hne, ↓reduceIte, hci, lowerAt_single_succ,
      lp.single_apply, Pi.single_eq_same, mul_one]
    push_cast
    ring
  · intro j _ hji
    have hcj : Finsupp.single i (n + 1) j = 0 := by
      simp [Ne.symm hji]
    simp only [complexCreationFormulaAt, hcj, ↓reduceIte,
      mul_zero]
  · intro hcon
    exact absurd hi hcon

theorem complexSmearedAnnihilation_single_mode_coord
    (f : ℕ →₀ ℝ) (i n : ℕ) :
    complexSmearedAnnihilation f
        ⟨lp.single 2 (Finsupp.single i n) 1,
          complexSingle_mem_smearedDomain f _ 1⟩
        (Finsupp.single i (n + 1)) = 0 := by
  rw [complexSmearedAnnihilation_apply_apply,
    complexSmearedAnnihilationFormula]
  apply Finset.sum_eq_zero
  intro j _
  have hraise_ne : raiseAt j (Finsupp.single i (n + 1))
      ≠ Finsupp.single i n := by
    intro h
    have hj := congrFun (congrArg DFunLike.coe h) j
    simp only [raiseAt_apply_self] at hj
    by_cases hji : j = i
    · subst hji
      simp at hj
      omega
    · simp [Ne.symm hji] at hj
  simp only [complexAnnihilationFormulaAt, lp.single_apply,
    Pi.single_eq_of_ne hraise_ne, mul_zero]

theorem complexSmearedField_single_mode_coord
    (f : ℕ →₀ ℝ) (i n : ℕ) (hi : i ∈ f.support) :
    complexSmearedField f
        ⟨lp.single 2 (Finsupp.single i n) 1,
          complexSingle_mem_smearedDomain f _ 1⟩
        (Finsupp.single i (n + 1))
      = (f i : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ) := by
  rw [complexSmearedField_eq_add]
  simp only [lp.coeFn_add, Pi.add_apply,
    complexSmearedCreation_single_mode_coord f i n hi,
    complexSmearedAnnihilation_single_mode_coord f i n,
    add_zero]

theorem complexSmearedMomentum_single_mode_coord
    (f : ℕ →₀ ℝ) (i n : ℕ) (hi : i ∈ f.support) :
    complexSmearedMomentum f
        ⟨lp.single 2 (Finsupp.single i n) 1,
          complexSingle_mem_smearedDomain f _ 1⟩
        (Finsupp.single i (n + 1))
      = (Complex.I / 2) * (f i : ℂ)
          * (Real.sqrt ((n : ℝ) + 1) : ℂ) := by
  rw [complexSmearedMomentum_eq]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lp.coeFn_sub, Pi.sub_apply,
    complexSmearedCreation_single_mode_coord f i n hi,
    complexSmearedAnnihilation_single_mode_coord f i n]
  ring

theorem not_exists_bound_sqrt_mul {a : ℝ} (ha : 0 < a) :
    ¬ ∃ C : ℝ, ∀ n : ℕ,
        a * Real.sqrt ((n : ℝ) + 1) ≤ C := by
  rintro ⟨C, hC⟩
  have hC0 : 0 ≤ C := by
    have h := hC 0
    simp at h
    exact le_trans (by positivity) h
  obtain ⟨n, hn⟩ := exists_nat_gt ((C / a) ^ 2)
  have h := hC n
  have hsq : (a * Real.sqrt ((n : ℝ) + 1)) ^ 2 ≤ C ^ 2 :=
    pow_le_pow_left₀ (by positivity) h 2
  have hleft : (a * Real.sqrt ((n : ℝ) + 1)) ^ 2
      = a ^ 2 * ((n : ℝ) + 1) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [hleft] at hsq
  have hn' : (C / a) ^ 2 < (n : ℝ) + 1 := by
    have hn1 : ((C / a) ^ 2) < n := hn
    linarith
  have hgt : C ^ 2 < a ^ 2 * ((n : ℝ) + 1) := by
    have ha2 : (0 : ℝ) < a ^ 2 := by positivity
    have hmul := mul_lt_mul_of_pos_left hn' ha2
    rw [div_pow] at hmul
    have hcancel : a ^ 2 * (C ^ 2 / a ^ 2) = C ^ 2 :=
      mul_div_cancel₀ _ (ne_of_gt ha2)
    linarith [hmul, hcancel]
  linarith

/-- Kill: for `f ≠ 0`, `φ(f)` is unbounded on its domain
at the complex seat. -/
theorem complexSmearedField_unbounded_of_ne_zero
    {f : ℕ →₀ ℝ} (hf : f ≠ 0) :
    ¬ ∃ C : ℝ, ∀ x : complexSmearedDomain f,
        ‖complexSmearedField f x‖ ≤ C * ‖x.1‖ := by
  rintro ⟨C, hC⟩
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (Finsupp.ext h)
  have hi_mem : i ∈ f.support :=
    Finsupp.mem_support_iff.mpr hi
  apply not_exists_bound_sqrt_mul (abs_pos.mpr hi)
  refine ⟨C, fun n => ?_⟩
  have h := hC ⟨lp.single 2 (Finsupp.single i n) 1,
    complexSingle_mem_smearedDomain f _ 1⟩
  have hnorm : ‖(⟨lp.single 2 (Finsupp.single i n) 1,
      complexSingle_mem_smearedDomain f _ 1⟩ :
      complexSmearedDomain f).1‖ = 1 := by
    simp [lp.norm_single]
  rw [hnorm, mul_one] at h
  have hcoord := lp.norm_apply_le_norm (by simp)
    (complexSmearedField f
      ⟨lp.single 2 (Finsupp.single i n) 1,
        complexSingle_mem_smearedDomain f _ 1⟩)
    (Finsupp.single i (n + 1))
  rw [complexSmearedField_single_mode_coord f i n hi_mem,
    norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hcoord
  exact hcoord.trans h

/-- Kill: for `f ≠ 0`, `π(f)` is unbounded on its domain.
Momentum does not become bounded by complexifying. -/
theorem complexSmearedMomentum_unbounded_of_ne_zero
    {f : ℕ →₀ ℝ} (hf : f ≠ 0) :
    ¬ ∃ C : ℝ, ∀ x : complexSmearedDomain f,
        ‖complexSmearedMomentum f x‖ ≤ C * ‖x.1‖ := by
  rintro ⟨C, hC⟩
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (Finsupp.ext h)
  have hi_mem : i ∈ f.support :=
    Finsupp.mem_support_iff.mpr hi
  have ha : (0 : ℝ) < |f i| / 2 := by
    have := abs_pos.mpr hi
    linarith
  apply not_exists_bound_sqrt_mul ha
  refine ⟨C, fun n => ?_⟩
  have h := hC ⟨lp.single 2 (Finsupp.single i n) 1,
    complexSingle_mem_smearedDomain f _ 1⟩
  have hnorm : ‖(⟨lp.single 2 (Finsupp.single i n) 1,
      complexSingle_mem_smearedDomain f _ 1⟩ :
      complexSmearedDomain f).1‖ = 1 := by
    simp [lp.norm_single]
  rw [hnorm, mul_one] at h
  have hcoord := lp.norm_apply_le_norm (by simp)
    (complexSmearedMomentum f
      ⟨lp.single 2 (Finsupp.single i n) 1,
        complexSingle_mem_smearedDomain f _ 1⟩)
    (Finsupp.single i (n + 1))
  rw [complexSmearedMomentum_single_mode_coord f i n hi_mem,
    norm_mul, norm_mul] at hcoord
  have hnormI : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by
    simp [norm_div]
  rw [hnormI, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hcoord
  have hgoal : |f i| / 2 * Real.sqrt ((n : ℝ) + 1)
      = 1 / 2 * |f i| * Real.sqrt ((n : ℝ) + 1) := by
    ring
  rw [hgoal]
  exact hcoord.trans h

/-- Kill: no bounded everywhere-defined operator extends
`φ(f)` for `f ≠ 0`, so the bounded-operator exponential
route to a Weyl unitary `exp(iφ(f))` is blocked here. -/
theorem complexSmearedField_not_bounded_operator
    {f : ℕ →₀ ℝ} (hf : f ≠ 0) :
    ¬ ∃ V : ComplexOccupationHilbert →L[ℂ]
          ComplexOccupationHilbert,
        ∀ x : complexSmearedDomain f,
          complexSmearedField f x = V x.1 := by
  rintro ⟨V, hV⟩
  exact complexSmearedField_unbounded_of_ne_zero hf
    ⟨‖V‖, fun x => by
      rw [hV x]
      exact ContinuousLinearMap.le_opNorm V x.1⟩

/-- Kill: no bounded everywhere-defined operator extends
`π(f)` for `f ≠ 0`, so the bounded-operator exponential
route to a Weyl unitary `exp(iπ(f))` is blocked here. -/
theorem complexSmearedMomentum_not_bounded_operator
    {f : ℕ →₀ ℝ} (hf : f ≠ 0) :
    ¬ ∃ V : ComplexOccupationHilbert →L[ℂ]
          ComplexOccupationHilbert,
        ∀ x : complexSmearedDomain f,
          complexSmearedMomentum f x = V x.1 := by
  rintro ⟨V, hV⟩
  exact complexSmearedMomentum_unbounded_of_ne_zero hf
    ⟨‖V‖, fun x => by
      rw [hV x]
      exact ContinuousLinearMap.le_opNorm V x.1⟩

/-- Kill: the complex weighted domain is proper for
`f ≠ 0`, by embedding the real-seat witness. -/
theorem complexSmearedDomain_ne_top_of_ne_zero
    {f : ℕ →₀ ℝ} (hf : f ≠ 0) :
    complexSmearedDomain f ≠ ⊤ := by
  intro htop
  apply smearedDomain_ne_top_of_ne_zero hf
  apply Submodule.eq_top_iff'.mpr
  intro x
  have hmem : realToComplexOccupation x
      ∈ complexSmearedDomain f := by
    rw [htop]
    exact Submodule.mem_top
  exact (realToComplex_mem_complexSmearedDomain_iff f x).mp
    hmem

open Classical in
/-- Formal vacuum image of the unsmeared momentum:
`(i/2) ∑ᵢ e_{eᵢ}` coordinate function. -/
noncomputable def complexUnsmearedMomentumVacuumImageFun
    (c : ℕ →₀ ℕ) : ℂ :=
  if ∃ i, c = Finsupp.single i 1 then Complex.I / 2 else 0

/-- Kill: the unsmeared momentum vacuum image is not in
`ℓ²`. Smearing is not optional for `π` either. -/
theorem complexUnsmearedMomentumVacuumImageFun_not_memℓp :
    ¬ Memℓp complexUnsmearedMomentumVacuumImageFun 2 := by
  intro h
  have hsumm := h.summable (by simp)
  have hcomp := hsumm.comp_injective single_one_injective
  have hterm : ∀ i : ℕ,
      ‖complexUnsmearedMomentumVacuumImageFun
          (Finsupp.single i 1)‖
        ^ (2 : ℝ≥0∞).toReal = 1 / 4 := by
    intro i
    simp only [complexUnsmearedMomentumVacuumImageFun,
      ite_eq_left (⟨i, rfl⟩ : ∃ j, Finsupp.single i 1
        = Finsupp.single j 1)]
    have hnorm : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by
      simp [norm_div]
    rw [hnorm]
    norm_num
  have hsumm_const : Summable fun _ : ℕ => (1 / 4 : ℝ) :=
    hcomp.congr fun i => hterm i
  have htend := hsumm_const.tendsto_atTop_zero
  have hle := htend.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  obtain ⟨n, hn⟩ := hle.exists
  norm_num at hn

/-! ## Weyl phase (operators are frontier) -/

/-- The phase `exp(i⟨f,g⟩)` a Weyl relation at this
normalization would carry. The Weyl unitaries themselves
are frontier: `φ(f)`, `π(f)` are proved unbounded above,
so no bounded exponential forms them. -/
noncomputable def weylPhase (f g : ℕ →₀ ℝ) : ℂ :=
  Complex.exp (Complex.I * (testInner f g : ℂ))

theorem norm_weylPhase (f g : ℕ →₀ ℝ) :
    ‖weylPhase f g‖ = 1 := by
  simp [weylPhase, Complex.norm_exp]

theorem weylPhase_zero_left (g : ℕ →₀ ℝ) :
    weylPhase 0 g = 1 := by
  simp [weylPhase, testInner]

theorem weylPhase_comm (f g : ℕ →₀ ℝ) :
    weylPhase f g = weylPhase g f := by
  unfold weylPhase
  rw [testInner_comm]

/-- Single-mode canonical CCR: `[φᵢ, πᵢ] = i` on the
core. -/
theorem complexFieldOperatorAt_momentumOperatorAt_commutator
    (i : ℕ) {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    complexFieldOperatorAt i
        ⟨complexMomentumOperatorAt i
            ⟨x, complexFinite_le_fieldDomainAt i hx⟩,
          complexFinite_le_fieldDomainAt i
            (complexMomentumOperatorAt_mem_finiteSupportDomain
              i hx (complexFinite_le_fieldDomainAt i hx))⟩
      - complexMomentumOperatorAt i
          ⟨complexFieldOperatorAt i
              ⟨x, complexFinite_le_fieldDomainAt i hx⟩,
            complexFinite_le_fieldDomainAt i
              (complexFieldOperatorAt_mem_finiteSupportDomain
                i hx (complexFinite_le_fieldDomainAt i hx))⟩
      = Complex.I • x := by
  have h := complexSmearedField_momentum_commutator
    (Finsupp.single i 1) (Finsupp.single i 1) hx
  have htest : testInner (Finsupp.single i 1)
      (Finsupp.single i 1) = 1 := by
    unfold testInner
    rw [Finsupp.support_single i one_ne_zero]
    simp
  rw [htest] at h
  have hφcore : ∀ y : ComplexOccupationHilbert,
      ∀ hy : y ∈ complexFiniteSupportDomain,
      complexFieldOperatorAt i
          ⟨y, complexFinite_le_fieldDomainAt i hy⟩
        = complexSmearedField (Finsupp.single i 1)
            ⟨y, complexFinite_le_smearedDomain
              (Finsupp.single i 1) hy⟩ :=
    fun y hy => by
      simpa using
        (complexSmearedField_single_on_core i 1 hy).symm
  have hπcore : ∀ y : ComplexOccupationHilbert,
      ∀ hy : y ∈ complexFiniteSupportDomain,
      complexMomentumOperatorAt i
          ⟨y, complexFinite_le_fieldDomainAt i hy⟩
        = complexSmearedMomentum (Finsupp.single i 1)
            ⟨y, complexFinite_le_smearedDomain
              (Finsupp.single i 1) hy⟩ :=
    fun y hy => by
      simpa using
        (complexSmearedMomentum_single_on_core i 1 hy).symm
  have e1 : complexSmearedField (Finsupp.single i 1)
        ⟨complexMomentumOperatorAt i
            ⟨x, complexFinite_le_fieldDomainAt i hx⟩,
          complexFinite_le_smearedDomain (Finsupp.single i 1)
            (complexMomentumOperatorAt_mem_finiteSupportDomain
              i hx (complexFinite_le_fieldDomainAt i hx))⟩
      = complexSmearedField (Finsupp.single i 1)
          ⟨complexSmearedMomentum (Finsupp.single i 1)
              ⟨x, complexFinite_le_smearedDomain
                (Finsupp.single i 1) hx⟩,
            complexFinite_le_smearedDomain
              (Finsupp.single i 1)
              (complexSmearedMomentum_mem_finiteSupportDomain
                (Finsupp.single i 1) hx
                (complexFinite_le_smearedDomain
                  (Finsupp.single i 1) hx))⟩ :=
    complexPMap_apply_eq_of_eq _ (hπcore x hx) _ _
  have e2 : complexSmearedMomentum (Finsupp.single i 1)
        ⟨complexFieldOperatorAt i
            ⟨x, complexFinite_le_fieldDomainAt i hx⟩,
          complexFinite_le_smearedDomain (Finsupp.single i 1)
            (complexFieldOperatorAt_mem_finiteSupportDomain
              i hx (complexFinite_le_fieldDomainAt i hx))⟩
      = complexSmearedMomentum (Finsupp.single i 1)
          ⟨complexSmearedField (Finsupp.single i 1)
              ⟨x, complexFinite_le_smearedDomain
                (Finsupp.single i 1) hx⟩,
            complexFinite_le_smearedDomain
              (Finsupp.single i 1)
              (complexSmearedField_mem_finiteSupportDomain
                (Finsupp.single i 1) hx
                (complexFinite_le_smearedDomain
                  (Finsupp.single i 1) hx))⟩ :=
    complexPMap_apply_eq_of_eq _ (hφcore x hx) _ _
  rw [hφcore _ (complexMomentumOperatorAt_mem_finiteSupportDomain
        i hx (complexFinite_le_fieldDomainAt i hx)), e1,
    hπcore _ (complexFieldOperatorAt_mem_finiteSupportDomain
        i hx (complexFinite_le_fieldDomainAt i hx)), e2]
  simpa using h

/-- Distinct modes commute across field/momentum:
`[φᵢ, πⱼ] = 0` for `i ≠ j`, on the core. -/
theorem complexFieldOperatorAt_momentumOperatorAt_comm_of_ne
    {i j : ℕ} (hij : i ≠ j)
    {x : ComplexOccupationHilbert}
    (hx : x ∈ complexFiniteSupportDomain) :
    complexFieldOperatorAt i
        ⟨complexMomentumOperatorAt j
            ⟨x, complexFinite_le_fieldDomainAt j hx⟩,
          complexFinite_le_fieldDomainAt i
            (complexMomentumOperatorAt_mem_finiteSupportDomain
              j hx (complexFinite_le_fieldDomainAt j hx))⟩
      - complexMomentumOperatorAt j
          ⟨complexFieldOperatorAt i
              ⟨x, complexFinite_le_fieldDomainAt i hx⟩,
            complexFinite_le_fieldDomainAt j
              (complexFieldOperatorAt_mem_finiteSupportDomain
                i hx (complexFinite_le_fieldDomainAt i hx))⟩
      = 0 := by
  have h := complexSmearedField_momentum_commutator
    (Finsupp.single i 1) (Finsupp.single j 1) hx
  have htest : testInner (Finsupp.single i 1)
      (Finsupp.single j 1) = 0 := by
    unfold testInner
    rw [Finsupp.support_single i one_ne_zero]
    simp [hij]
  rw [htest] at h
  have hφcore : ∀ y : ComplexOccupationHilbert,
      ∀ hy : y ∈ complexFiniteSupportDomain,
      complexFieldOperatorAt i
          ⟨y, complexFinite_le_fieldDomainAt i hy⟩
        = complexSmearedField (Finsupp.single i 1)
            ⟨y, complexFinite_le_smearedDomain
              (Finsupp.single i 1) hy⟩ :=
    fun y hy => by
      simpa using
        (complexSmearedField_single_on_core i 1 hy).symm
  have hπcore : ∀ y : ComplexOccupationHilbert,
      ∀ hy : y ∈ complexFiniteSupportDomain,
      complexMomentumOperatorAt j
          ⟨y, complexFinite_le_fieldDomainAt j hy⟩
        = complexSmearedMomentum (Finsupp.single j 1)
            ⟨y, complexFinite_le_smearedDomain
              (Finsupp.single j 1) hy⟩ :=
    fun y hy => by
      simpa using
        (complexSmearedMomentum_single_on_core j 1 hy).symm
  have e1 : complexSmearedField (Finsupp.single i 1)
        ⟨complexMomentumOperatorAt j
            ⟨x, complexFinite_le_fieldDomainAt j hx⟩,
          complexFinite_le_smearedDomain (Finsupp.single i 1)
            (complexMomentumOperatorAt_mem_finiteSupportDomain
              j hx (complexFinite_le_fieldDomainAt j hx))⟩
      = complexSmearedField (Finsupp.single i 1)
          ⟨complexSmearedMomentum (Finsupp.single j 1)
              ⟨x, complexFinite_le_smearedDomain
                (Finsupp.single j 1) hx⟩,
            complexFinite_le_smearedDomain
              (Finsupp.single i 1)
              (complexSmearedMomentum_mem_finiteSupportDomain
                (Finsupp.single j 1) hx
                (complexFinite_le_smearedDomain
                  (Finsupp.single j 1) hx))⟩ :=
    complexPMap_apply_eq_of_eq _ (hπcore x hx) _ _
  have e2 : complexSmearedMomentum (Finsupp.single j 1)
        ⟨complexFieldOperatorAt i
            ⟨x, complexFinite_le_fieldDomainAt i hx⟩,
          complexFinite_le_smearedDomain (Finsupp.single j 1)
            (complexFieldOperatorAt_mem_finiteSupportDomain
              i hx (complexFinite_le_fieldDomainAt i hx))⟩
      = complexSmearedMomentum (Finsupp.single j 1)
          ⟨complexSmearedField (Finsupp.single i 1)
              ⟨x, complexFinite_le_smearedDomain
                (Finsupp.single i 1) hx⟩,
            complexFinite_le_smearedDomain
              (Finsupp.single j 1)
              (complexSmearedField_mem_finiteSupportDomain
                (Finsupp.single i 1) hx
                (complexFinite_le_smearedDomain
                  (Finsupp.single i 1) hx))⟩ :=
    complexPMap_apply_eq_of_eq _ (hφcore x hx) _ _
  rw [hφcore _ (complexMomentumOperatorAt_mem_finiteSupportDomain
        j hx (complexFinite_le_fieldDomainAt j hx)), e1,
    hπcore _ (complexFieldOperatorAt_mem_finiteSupportDomain
        i hx (complexFinite_le_fieldDomainAt i hx)), e2]
  simpa using h

/-! ## Headline pin -/

/-- **Complexified CCR momentum seat pin.** For every
finite-support real test sequence `f`: `φ(f)` and `π(f)`
are symmetric (formal adjoints of themselves) on the
dense weighted domain, the canonical CCR
`[φ(f), π(g)] = i⟨f,g⟩` and `[φ,φ] = [π,π] = 0` hold
on the finite-support core, vacuum two-point functions
are `⟨f,g⟩` and `⟨f,g⟩/4`, and for `f ≠ 0` both
operators are unbounded with proper domain — so Weyl
unitaries are not formed by bounded exponential here and
remain frontier. NO CLAIM, dials 1/4. -/
theorem complex_weyl_momentum_seat_pin (f : ℕ →₀ ℝ) :
    (complexSmearedField f).IsFormalAdjoint
        (complexSmearedField f)
      ∧ (complexSmearedMomentum f).IsFormalAdjoint
          (complexSmearedMomentum f)
      ∧ Dense (complexSmearedDomain f :
          Set ComplexOccupationHilbert)
      ∧ (∀ g : ℕ →₀ ℝ, ∀ x : ComplexOccupationHilbert,
          ∀ hx : x ∈ complexFiniteSupportDomain,
          complexSmearedField f
              ⟨complexSmearedMomentum g
                  ⟨x, complexFinite_le_smearedDomain g hx⟩,
                complexFinite_le_smearedDomain f
                  (complexSmearedMomentum_mem_finiteSupportDomain
                    g hx
                    (complexFinite_le_smearedDomain g hx))⟩
            - complexSmearedMomentum g
                ⟨complexSmearedField f
                    ⟨x, complexFinite_le_smearedDomain f hx⟩,
                  complexFinite_le_smearedDomain g
                    (complexSmearedField_mem_finiteSupportDomain
                      f hx
                      (complexFinite_le_smearedDomain f hx))⟩
            = (Complex.I * (testInner f g : ℂ)) • x)
      ∧ (∀ g : ℕ →₀ ℝ,
          inner ℂ complexOccupationVacuum
              (complexSmearedField f
                ⟨complexSmearedField g
                    ⟨complexOccupationVacuum,
                      complexFinite_le_smearedDomain g
                        complexOccupationVacuum_mem_finiteSupportDomain⟩,
                  complexFinite_le_smearedDomain f
                    (complexSmearedField_mem_finiteSupportDomain
                      g
                      complexOccupationVacuum_mem_finiteSupportDomain
                      (complexFinite_le_smearedDomain g
                        complexOccupationVacuum_mem_finiteSupportDomain))⟩)
            = (testInner f g : ℂ))
      ∧ (∀ g : ℕ →₀ ℝ,
          inner ℂ complexOccupationVacuum
              (complexSmearedMomentum f
                ⟨complexSmearedMomentum g
                    ⟨complexOccupationVacuum,
                      complexFinite_le_smearedDomain g
                        complexOccupationVacuum_mem_finiteSupportDomain⟩,
                  complexFinite_le_smearedDomain f
                    (complexSmearedMomentum_mem_finiteSupportDomain
                      g
                      complexOccupationVacuum_mem_finiteSupportDomain
                      (complexFinite_le_smearedDomain g
                        complexOccupationVacuum_mem_finiteSupportDomain))⟩)
            = ((testInner f g / 4 : ℝ) : ℂ))
      ∧ (f ≠ 0 →
          (¬ ∃ C : ℝ, ∀ x : complexSmearedDomain f,
              ‖complexSmearedField f x‖ ≤ C * ‖x.1‖)
          ∧ (¬ ∃ C : ℝ, ∀ x : complexSmearedDomain f,
              ‖complexSmearedMomentum f x‖ ≤ C * ‖x.1‖)
          ∧ complexSmearedDomain f ≠ ⊤) :=
  ⟨complexSmearedField_isFormalAdjoint f,
    complexSmearedMomentum_isFormalAdjoint f,
    complexSmearedDomain_dense f,
    fun g _ hx =>
      complexSmearedField_momentum_commutator f g hx,
    fun g => complexVacuum_two_point_field f g,
    fun g => complexVacuum_two_point_momentum f g,
    fun hf =>
      ⟨complexSmearedField_unbounded_of_ne_zero hf,
        complexSmearedMomentum_unbounded_of_ne_zero hf,
        complexSmearedDomain_ne_top_of_ne_zero hf⟩⟩

end ThetLogos
