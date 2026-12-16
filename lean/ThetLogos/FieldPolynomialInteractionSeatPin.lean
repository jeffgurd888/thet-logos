import ThetLogos.OffDiagonalInteractionSeatPin

/-!
# Ledger 361 candidate — Unbounded field-polynomial interaction
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledger 360 named the unbounded field-polynomial
(creation/annihilation) interaction at the completed seat as
frontier: its off-diagonal perturbations were bounded. This
brick builds that interaction for one mode (mode 0, other
modes spectators) at the completed occupation seat, fence on
its face.

Creation `a†` and annihilation `a` for mode 0 act on the
completed real `ℓ²` occupation space by the usual weighted
shifts `a† e_c = √(c₀+1) e_{c+e₀}`, `a e_c = √c₀ e_{c-e₀}`,
on the weighted domain `{x | (√(c₀+1) x_c) ∈ ℓ²}`. They are
formal adjoints of each other there, the field `φ = a + a†`
is symmetric there, and on the smaller weighted domain
`{x | ((c₀+1) x_c) ∈ ℓ²}` the field square `φ²` (a genuine
degree-two polynomial in `a, a†`) is symmetric with
`⟨x, φ²x⟩ = ‖φx‖² ≥ 0`, and the CCR `[a, a†] = 1` holds.
The total Hamiltonian `H_int + g φ²` is defined on the
intersection of the ledger-359 interacting domain with the
`φ²` domain, is densely defined and symmetric, and for
repulsive density--density coupling `λ > 0` (and `ω ≥ 0`)
its domain is exactly the interacting domain. It obeys a
form relative bound against the interacting Hamiltonian
with explicit constants, and for `g ≥ 0` the ledger-359 gap
form persists exactly on its domain.

Kills at full volume: `φ` and `φ²` are unbounded (norms
`√(2n+1)` and at least `2n+1` on unit basis vectors), so
`φ²` is not a bounded perturbation in the ledger-360 sense;
the `φ²` domain is proper, not everything; for unit
frequency, no density--density coupling, and
`g < -1/2` the total form is unbounded below (mode-0
pile-up), so no ground state and no gap persistence in
general; for `g ≠ 0` the vacuum is no longer an eigenvector
(`φ²` mixes it with the double-occupancy configuration).

FENCE ON ITS FACE: one-mode (mode 0) field polynomial
`φ² = (a + a†)²` at the completed occupation seat only,
symmetry and form bounds on the stated weighted domains.
Essential self-adjointness of `φ`, `φ²`, and the total
Hamiltonian, and self-adjointness of the total Hamiltonian
on the interacting domain, are NOT proved here and remain
frontier; no all-mode field sum, no OS bundle inhabited,
no represented field, no represented-theory mass gap, NOT
continuum QFT/Yang--Mills/Clay. Euclidean covariance (E1)
stands. FRONTIER: essential self-adjointness / closure
self-adjointness of the field-polynomial Hamiltonian,
represented field.
-/
open Filter Topology
open scoped LinearPMap ENNReal

namespace ThetLogos

/-! ## Mode-0 raise/lower on configurations -/

/-- Add one quantum in mode 0 to a configuration. -/
noncomputable def raiseConfig (c : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  c + Finsupp.single 0 1

/-- Remove one quantum in mode 0 from a configuration
(truncated at zero). -/
noncomputable def lowerConfig (c : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  c - Finsupp.single 0 1

theorem raiseConfig_zero_apply (c : ℕ →₀ ℕ) :
    raiseConfig c 0 = c 0 + 1 := by
  simp [raiseConfig]

theorem lowerConfig_zero_apply (c : ℕ →₀ ℕ) :
    lowerConfig c 0 = c 0 - 1 := by
  simp [lowerConfig]

theorem raiseConfig_injective :
    Function.Injective raiseConfig := by
  intro a b h
  ext i
  have hi := congrFun (congrArg DFunLike.coe h) i
  simp only [raiseConfig, Finsupp.add_apply,
    Finsupp.single_apply] at hi
  by_cases hi0 : i = 0
  · subst hi0
    simp only [↓reduceIte] at hi
    omega
  · simpa [hi0] using hi

theorem lowerConfig_raiseConfig (c : ℕ →₀ ℕ) :
    lowerConfig (raiseConfig c) = c := by
  ext i
  by_cases hi0 : i = 0
  · subst hi0
    simp [raiseConfig, lowerConfig]
  · simp [raiseConfig, lowerConfig, hi0]

theorem raiseConfig_lowerConfig {c : ℕ →₀ ℕ}
    (hc : c 0 ≠ 0) : raiseConfig (lowerConfig c) = c := by
  ext i
  by_cases hi0 : i = 0
  · subst hi0
    simp [raiseConfig, lowerConfig]
    omega
  · simp [raiseConfig, lowerConfig, hi0]

theorem lowerConfig_ne_raiseConfig (c : ℕ →₀ ℕ) :
    lowerConfig c ≠ raiseConfig c := by
  intro h
  have h0 := congrFun (congrArg DFunLike.coe h) 0
  rw [lowerConfig_zero_apply, raiseConfig_zero_apply] at h0
  omega

theorem raiseConfig_ne_self (c : ℕ →₀ ℕ) :
    raiseConfig c ≠ c := by
  intro h
  have h0 := congrFun (congrArg DFunLike.coe h) 0
  rw [raiseConfig_zero_apply] at h0
  omega

theorem lowerConfig_eq_self_of_zero {c : ℕ →₀ ℕ}
    (hc : c 0 = 0) : lowerConfig c = c := by
  ext i
  by_cases hi0 : i = 0
  · subst hi0
    simp [lowerConfig, hc]
  · simp [lowerConfig, hi0]

/-! ## `ℓ²` domination and shift helpers -/

theorem memℓp_of_abs_le {f g : (ℕ →₀ ℕ) → ℝ}
    (hg : Memℓp g 2) (h : ∀ c, |f c| ≤ |g c|) :
    Memℓp f 2 := by
  apply memℓp_gen
  refine Summable.of_nonneg_of_le
    (fun c => by positivity) (fun c => ?_)
    (hg.summable (by simp))
  have h2 : ((2 : ℝ≥0∞).toReal) = 2 := by simp
  rw [h2]
  have hf : ‖f c‖ = |f c| := Real.norm_eq_abs _
  have hg' : ‖g c‖ = |g c| := Real.norm_eq_abs _
  rw [hf, hg', show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast]
  exact pow_le_pow_left₀ (abs_nonneg _) (h c) 2

theorem memℓp_abs {f : (ℕ →₀ ℕ) → ℝ} (hf : Memℓp f 2) :
    Memℓp (fun c => |f c|) 2 :=
  memℓp_of_abs_le hf fun c => le_of_eq (abs_abs _)

theorem memℓp_comp_injective {f : (ℕ →₀ ℕ) → ℝ}
    (hf : Memℓp f 2) {g : (ℕ →₀ ℕ) → (ℕ →₀ ℕ)}
    (hg : Function.Injective g) : Memℓp (f ∘ g) 2 := by
  apply memℓp_gen
  exact (hf.summable (by simp)).comp_injective hg

theorem memℓp_raiseConfig_supported
    {f t : (ℕ →₀ ℕ) → ℝ} (hf : Memℓp f 2)
    (ht0 : ∀ c, c 0 = 0 → t c = 0)
    (ht : ∀ d, t (raiseConfig d) = f d) :
    Memℓp t 2 := by
  apply memℓp_gen
  have hiff := Function.Injective.summable_iff
    raiseConfig_injective
    (f := fun c => ‖t c‖ ^ (2 : ℝ≥0∞).toReal)
    (g := raiseConfig) (by
      intro c hc
      have hc0 : c 0 = 0 := by
        by_contra hne
        exact hc ⟨lowerConfig c,
          raiseConfig_lowerConfig hne⟩
      simp [ht0 c hc0])
  rw [← hiff]
  have hcomp : (fun c => ‖t c‖ ^ (2 : ℝ≥0∞).toReal)
        ∘ raiseConfig
      = fun d => ‖f d‖ ^ (2 : ℝ≥0∞).toReal := by
    funext d
    simp [ht d]
  rw [hcomp]
  exact hf.summable (by simp)

theorem memℓp_comp_lowerConfig {f : (ℕ →₀ ℕ) → ℝ}
    (hf : Memℓp f 2) : Memℓp (f ∘ lowerConfig) 2 := by
  have h1 : Memℓp
      (fun c => if c 0 = 0 then (0 : ℝ)
        else f (lowerConfig c)) 2 := by
    refine memℓp_raiseConfig_supported hf (fun c hc => ?_)
      (fun d => ?_)
    · simp [hc]
    · have hne : raiseConfig d 0 ≠ 0 := by
        rw [raiseConfig_zero_apply]; omega
      simp [hne, lowerConfig_raiseConfig]
  have h2 : Memℓp
      (fun c => if c 0 = 0 then f c else (0 : ℝ)) 2 :=
    memℓp_of_abs_le hf fun c => by
      by_cases hc : c 0 = 0 <;> simp [hc]
  have hsum := h1.add h2
  refine memℓp_of_abs_le hsum fun c => ?_
  by_cases hc : c 0 = 0
  · simp [hc, Function.comp_apply, lowerConfig_eq_self_of_zero hc]
  · simp [hc, Function.comp_apply]

theorem tsum_raiseConfig_supported {t : (ℕ →₀ ℕ) → ℝ}
    (ht0 : ∀ c, c 0 = 0 → t c = 0) :
    ∑' c, t c = ∑' d, t (raiseConfig d) := by
  symm
  refine tsum_eq_tsum_of_ne_zero_bij
    (i := fun c : Function.support t => lowerConfig c.1) ?_ ?_ ?_
  · intro a b hab
    have ha0 : a.1 0 ≠ 0 := fun h0 => a.2 (ht0 a.1 h0)
    have hb0 : b.1 0 ≠ 0 := fun h0 => b.2 (ht0 b.1 h0)
    apply Subtype.ext
    have h := congrArg raiseConfig hab
    rwa [raiseConfig_lowerConfig ha0,
      raiseConfig_lowerConfig hb0] at h
  · intro d hd
    simp only [Function.mem_support, Function.comp_apply] at hd
    exact ⟨⟨raiseConfig d, hd⟩, lowerConfig_raiseConfig d⟩
  · intro c
    have hc0 : c.1 0 ≠ 0 := fun h0 => c.2 (ht0 c.1 h0)
    simp only [Function.comp_apply, raiseConfig_lowerConfig hc0]

/-! ## Creation, annihilation, field, field square -/

/-- Coordinate formula for mode-0 creation `a†`. -/
noncomputable def creationFormula (x : OccupationHilbert)
    (c : ℕ →₀ ℕ) : ℝ :=
  if c 0 = 0 then 0
  else Real.sqrt (c 0) * x (lowerConfig c)

/-- Coordinate formula for mode-0 annihilation `a`. -/
noncomputable def annihilationFormula (x : OccupationHilbert)
    (c : ℕ →₀ ℕ) : ℝ :=
  Real.sqrt ((c 0 : ℝ) + 1) * x (raiseConfig c)

/-- Coordinate formula for the mode-0 field `φ = a + a†`. -/
noncomputable def fieldFormula (x : OccupationHilbert)
    (c : ℕ →₀ ℕ) : ℝ :=
  creationFormula x c + annihilationFormula x c

/-- Coordinate formula for `φ² = (a + a†)²`. -/
noncomputable def fieldSquareFormula (x : OccupationHilbert)
    (c : ℕ →₀ ℕ) : ℝ :=
  Real.sqrt ((c 0 : ℝ) * ((c 0 : ℝ) - 1))
      * x (lowerConfig (lowerConfig c))
    + (2 * (c 0 : ℝ) + 1) * x c
    + Real.sqrt (((c 0 : ℝ) + 1) * ((c 0 : ℝ) + 2))
      * x (raiseConfig (raiseConfig c))

/-- Natural weighted domain of `a`, `a†`, `φ`:
`{x | (√(c₀+1) x_c) ∈ ℓ²}`. -/
noncomputable abbrev fieldDomain :
    Submodule ℝ OccupationHilbert :=
  diagonalDomain (fun c => Real.sqrt ((c 0 : ℝ) + 1))

/-- Weighted domain of `φ²`: `{x | ((c₀+1) x_c) ∈ ℓ²}`. -/
noncomputable abbrev fieldSquareDomain :
    Submodule ℝ OccupationHilbert :=
  diagonalDomain (fun c => (c 0 : ℝ) + 1)

theorem mem_fieldDomain_iff {x : OccupationHilbert} :
    x ∈ fieldDomain
      ↔ Memℓp (fun c => Real.sqrt ((c 0 : ℝ) + 1) * x c) 2 :=
  Iff.rfl

theorem mem_fieldSquareDomain_iff {x : OccupationHilbert} :
    x ∈ fieldSquareDomain
      ↔ Memℓp (fun c => ((c 0 : ℝ) + 1) * x c) 2 :=
  Iff.rfl

theorem fieldSquareDomain_le_fieldDomain :
    fieldSquareDomain ≤ fieldDomain := by
  intro x hx
  rw [mem_fieldSquareDomain_iff] at hx
  rw [mem_fieldDomain_iff]
  refine memℓp_of_abs_le hx fun c => ?_
  have hn : (1 : ℝ) ≤ (c 0 : ℝ) + 1 := by
    have := Nat.cast_nonneg (α := ℝ) (c 0); linarith
  have hsqrt : Real.sqrt ((c 0 : ℝ) + 1) ≤ (c 0 : ℝ) + 1 := by
    rw [Real.sqrt_le_left (by linarith : (0:ℝ) ≤ (c 0 : ℝ) + 1)]
    nlinarith
  rw [abs_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (by linarith : (0:ℝ) ≤ (c 0 : ℝ) + 1)]
  exact mul_le_mul_of_nonneg_right hsqrt (abs_nonneg _)

theorem creationFormula_memℓp {x : OccupationHilbert}
    (hx : x ∈ fieldDomain) :
    Memℓp (creationFormula x) 2 := by
  rw [mem_fieldDomain_iff] at hx
  refine memℓp_raiseConfig_supported hx (fun c hc => ?_)
    (fun d => ?_)
  · simp [creationFormula, hc]
  · have hne : raiseConfig d 0 ≠ 0 := by
      rw [raiseConfig_zero_apply]; omega
    simp only [creationFormula, hne, ↓reduceIte,
      lowerConfig_raiseConfig, raiseConfig_zero_apply]
    congr 2
    push_cast
    ring

theorem annihilationFormula_memℓp {x : OccupationHilbert}
    (hx : x ∈ fieldDomain) :
    Memℓp (annihilationFormula x) 2 := by
  rw [mem_fieldDomain_iff] at hx
  have hcomp := memℓp_comp_injective hx raiseConfig_injective
  refine memℓp_of_abs_le hcomp fun c => ?_
  simp only [annihilationFormula, Function.comp_apply,
    raiseConfig_zero_apply]
  rw [abs_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply Real.sqrt_le_sqrt
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) (c 0)]

theorem fieldFormula_memℓp {x : OccupationHilbert}
    (hx : x ∈ fieldDomain) : Memℓp (fieldFormula x) 2 :=
  (creationFormula_memℓp hx).add (annihilationFormula_memℓp hx)

theorem fieldSquareFormula_memℓp {x : OccupationHilbert}
    (hx : x ∈ fieldSquareDomain) :
    Memℓp (fieldSquareFormula x) 2 := by
  rw [mem_fieldSquareDomain_iff] at hx
  have hlow2 : Memℓp
      ((fun c => ((c 0 : ℝ) + 1) * x c)
        ∘ lowerConfig ∘ lowerConfig) 2 :=
    memℓp_comp_lowerConfig
      (f := (fun c => ((c 0 : ℝ) + 1) * x c) ∘ lowerConfig)
      (memℓp_comp_lowerConfig
        (f := fun c => ((c 0 : ℝ) + 1) * x c) hx)
  have hraise2 : Memℓp
      ((fun c => ((c 0 : ℝ) + 1) * x c)
        ∘ raiseConfig ∘ raiseConfig) 2 :=
    memℓp_comp_injective
      (f := (fun c => ((c 0 : ℝ) + 1) * x c) ∘ raiseConfig)
      (memℓp_comp_injective
        (f := fun c => ((c 0 : ℝ) + 1) * x c)
        hx raiseConfig_injective)
      raiseConfig_injective
  have h1 : ∀ c,
      |Real.sqrt ((c 0 : ℝ) * ((c 0 : ℝ) - 1))
          * x (lowerConfig (lowerConfig c))|
        ≤ |(3 : ℝ) * ((fun d => ((d 0 : ℝ) + 1) * x d)
            ∘ lowerConfig ∘ lowerConfig) c| := by
    intro c
    by_cases hc : c 0 < 2
    · have h01 : c 0 = 0 ∨ c 0 = 1 := by omega
      rcases h01 with h | h <;> simp [h] <;> positivity
    · have hc2 : (2 : ℝ) ≤ (c 0 : ℝ) := by
        exact_mod_cast Nat.le_of_not_lt hc
      have hsqrt : Real.sqrt ((c 0 : ℝ) * ((c 0 : ℝ) - 1))
          ≤ 3 * (((lowerConfig (lowerConfig c)) 0 : ℝ) + 1) := by
        rw [lowerConfig_zero_apply, lowerConfig_zero_apply]
        have hcast : (((c 0 - 1 - 1 : ℕ)) : ℝ) + 1
            = (c 0 : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ c 0 - 1),
            Nat.cast_sub (by omega : 1 ≤ c 0)]
          push_cast
          ring
        rw [hcast, Real.sqrt_le_left (by linarith)]
        nlinarith [sq_nonneg ((c 0 : ℝ) - 1)]
      simp only [Function.comp_apply]
      rw [abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3),
        abs_of_nonneg (by
          have hnn := Nat.cast_nonneg (α := ℝ)
            ((lowerConfig (lowerConfig c)) 0)
          linarith : (0:ℝ) ≤
            ((lowerConfig (lowerConfig c)) 0 : ℝ) + 1)]
      calc Real.sqrt ((c 0 : ℝ) * ((c 0 : ℝ) - 1))
            * |x (lowerConfig (lowerConfig c))|
          ≤ (3 * (((lowerConfig (lowerConfig c)) 0 : ℝ) + 1))
            * |x (lowerConfig (lowerConfig c))| :=
            mul_le_mul_of_nonneg_right hsqrt (abs_nonneg _)
        _ = 3 * ((((lowerConfig (lowerConfig c)) 0 : ℝ) + 1)
            * |x (lowerConfig (lowerConfig c))|) := by ring
  have h2 : ∀ c, |(2 * (c 0 : ℝ) + 1) * x c|
      ≤ |(2 : ℝ) * (((c 0 : ℝ) + 1) * x c)| := by
    intro c
    have hn : (0 : ℝ) ≤ (c 0 : ℝ) := Nat.cast_nonneg _
    rw [abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 * (c 0 : ℝ) + 1),
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      abs_of_nonneg (by linarith : (0:ℝ) ≤ (c 0 : ℝ) + 1)]
    calc (2 * (c 0 : ℝ) + 1) * |x c|
        ≤ (2 * ((c 0 : ℝ) + 1)) * |x c| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ = 2 * (((c 0 : ℝ) + 1) * |x c|) := by ring
  have h3 : ∀ c,
      |Real.sqrt (((c 0 : ℝ) + 1) * ((c 0 : ℝ) + 2))
          * x (raiseConfig (raiseConfig c))|
        ≤ |((fun d => ((d 0 : ℝ) + 1) * x d)
            ∘ raiseConfig ∘ raiseConfig) c| := by
    intro c
    have hn : (0 : ℝ) ≤ (c 0 : ℝ) := Nat.cast_nonneg _
    have hsqrt : Real.sqrt (((c 0 : ℝ) + 1) * ((c 0 : ℝ) + 2))
        ≤ ((raiseConfig (raiseConfig c)) 0 : ℝ) + 1 := by
      rw [raiseConfig_zero_apply, raiseConfig_zero_apply,
        Real.sqrt_le_left (by positivity)]
      push_cast
      nlinarith
    simp only [Function.comp_apply]
    rw [abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (by
        have hnn := Nat.cast_nonneg (α := ℝ)
          ((raiseConfig (raiseConfig c)) 0)
        linarith : (0:ℝ) ≤
          ((raiseConfig (raiseConfig c)) 0 : ℝ) + 1)]
    exact mul_le_mul_of_nonneg_right hsqrt (abs_nonneg _)
  have ht1 : Memℓp (fun c =>
      Real.sqrt ((c 0 : ℝ) * ((c 0 : ℝ) - 1))
        * x (lowerConfig (lowerConfig c))) 2 :=
    memℓp_of_abs_le (hlow2.const_mul (3 : ℝ)) h1
  have ht2 : Memℓp (fun c => (2 * (c 0 : ℝ) + 1) * x c) 2 :=
    memℓp_of_abs_le (hx.const_mul (2 : ℝ)) h2
  have ht3 : Memℓp (fun c =>
      Real.sqrt (((c 0 : ℝ) + 1) * ((c 0 : ℝ) + 2))
        * x (raiseConfig (raiseConfig c))) 2 :=
    memℓp_of_abs_le hraise2 h3
  have hsum := (ht1.add ht2).add ht3
  refine memℓp_of_abs_le hsum fun c => ?_
  simp [fieldSquareFormula]

/-- Mode-0 creation operator `a†` on its weighted domain. -/
noncomputable abbrev creationOperator :
    OccupationHilbert →ₗ.[ℝ] OccupationHilbert where
  domain := fieldDomain
  toFun :=
    { toFun := fun x =>
        ⟨creationFormula x.1, creationFormula_memℓp x.2⟩
      map_add' := by
        intro x y
        ext c
        simp only [lp.coeFn_add, Pi.add_apply]
        unfold creationFormula
        by_cases hc : c 0 = 0 <;> simp [hc, mul_add]
      map_smul' := by
        intro r x
        ext c
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        unfold creationFormula
        by_cases hc : c 0 = 0 <;> simp [hc] <;> ring }

/-- Mode-0 annihilation operator `a` on its weighted domain. -/
noncomputable abbrev annihilationOperator :
    OccupationHilbert →ₗ.[ℝ] OccupationHilbert where
  domain := fieldDomain
  toFun :=
    { toFun := fun x =>
        ⟨annihilationFormula x.1, annihilationFormula_memℓp x.2⟩
      map_add' := by
        intro x y
        ext c
        show annihilationFormula (x.1 + y.1) c
          = annihilationFormula x.1 c + annihilationFormula y.1 c
        simp [annihilationFormula, mul_add]
      map_smul' := by
        intro r x
        ext c
        simp [annihilationFormula]
        ring }

/-- Mode-0 field operator `φ = a + a†` on its weighted domain. -/
noncomputable abbrev fieldOperator :
    OccupationHilbert →ₗ.[ℝ] OccupationHilbert where
  domain := fieldDomain
  toFun :=
    { toFun := fun x =>
        ⟨fieldFormula x.1, fieldFormula_memℓp x.2⟩
      map_add' := by
        intro x y
        ext c
        simp only [lp.coeFn_add, Pi.add_apply]
        unfold fieldFormula creationFormula annihilationFormula
        by_cases hc : c 0 = 0 <;> simp [hc] <;> ring
      map_smul' := by
        intro r x
        ext c
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        unfold fieldFormula creationFormula annihilationFormula
        by_cases hc : c 0 = 0 <;> simp [hc] <;> ring }

/-- Field square `φ²` on its weighted domain. -/
noncomputable abbrev fieldSquareOperator :
    OccupationHilbert →ₗ.[ℝ] OccupationHilbert where
  domain := fieldSquareDomain
  toFun :=
    { toFun := fun x =>
        ⟨fieldSquareFormula x.1, fieldSquareFormula_memℓp x.2⟩
      map_add' := by
        intro x y
        ext c
        show fieldSquareFormula (x.1 + y.1) c
          = fieldSquareFormula x.1 c + fieldSquareFormula y.1 c
        simp [fieldSquareFormula, mul_add]
        ring
      map_smul' := by
        intro r x
        ext c
        show fieldSquareFormula (r • x.1) c
          = r • fieldSquareFormula x.1 c
        simp [fieldSquareFormula, smul_eq_mul]
        ring }

theorem creationOperator_apply_apply
    (x : fieldDomain) (c : ℕ →₀ ℕ) :
    creationOperator x c = creationFormula x.1 c :=
  rfl

theorem annihilationOperator_apply_apply
    (x : fieldDomain) (c : ℕ →₀ ℕ) :
    annihilationOperator x c = annihilationFormula x.1 c :=
  rfl

theorem fieldOperator_apply_apply
    (x : fieldDomain) (c : ℕ →₀ ℕ) :
    fieldOperator x c = fieldFormula x.1 c :=
  rfl

theorem fieldSquareOperator_apply_apply
    (x : fieldSquareDomain) (c : ℕ →₀ ℕ) :
    fieldSquareOperator x c = fieldSquareFormula x.1 c :=
  rfl

theorem fieldDomain_dense :
    Dense (fieldDomain : Set OccupationHilbert) :=
  diagonalDomain_dense _

theorem fieldSquareDomain_dense :
    Dense (fieldSquareDomain : Set OccupationHilbert) :=
  diagonalDomain_dense _

theorem single_mem_fieldDomain (c : ℕ →₀ ℕ) (r : ℝ) :
    lp.single 2 c r ∈ fieldDomain :=
  single_mem_diagonalDomain _ c r

theorem single_mem_fieldSquareDomain (c : ℕ →₀ ℕ) (r : ℝ) :
    lp.single 2 c r ∈ fieldSquareDomain :=
  single_mem_diagonalDomain _ c r

/-! ## Formal adjoint pair and symmetry -/

theorem creation_annihilation_inner (x y : fieldDomain) :
    inner ℝ (creationOperator x) y.1
      = inner ℝ x.1 (annihilationOperator y) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum,
    tsum_raiseConfig_supported
      (t := fun c => inner ℝ (creationOperator x c) (y.1 c))
      (by
        intro c hc
        simp [creationOperator_apply_apply, creationFormula, hc])]
  apply tsum_congr
  intro d
  have hne : raiseConfig d 0 ≠ 0 := by
    rw [raiseConfig_zero_apply]; omega
  simp only [creationOperator_apply_apply,
    annihilationOperator_apply_apply, creationFormula,
    annihilationFormula, hne, ↓reduceIte,
    lowerConfig_raiseConfig, raiseConfig_zero_apply,
    RCLike.inner_apply, conj_trivial]
  push_cast
  ring

theorem annihilation_creation_inner (x y : fieldDomain) :
    inner ℝ (annihilationOperator x) y.1
      = inner ℝ x.1 (creationOperator y) :=
  calc inner ℝ (annihilationOperator x) y.1
      = inner ℝ y.1 (annihilationOperator x) :=
        real_inner_comm _ _
    _ = inner ℝ (creationOperator y) x.1 :=
        (creation_annihilation_inner y x).symm
    _ = inner ℝ x.1 (creationOperator y) :=
        real_inner_comm _ _

theorem fieldOperator_eq_add (x : fieldDomain) :
    fieldOperator x
      = creationOperator x + annihilationOperator x := by
  ext c
  simp only [fieldOperator_apply_apply, creationOperator_apply_apply,
    annihilationOperator_apply_apply, lp.coeFn_add, Pi.add_apply,
    fieldFormula]

theorem fieldOperator_symmetric (x y : fieldDomain) :
    inner ℝ (fieldOperator x) y.1
      = inner ℝ x.1 (fieldOperator y) := by
  rw [fieldOperator_eq_add, fieldOperator_eq_add,
    inner_add_left, inner_add_right,
    creation_annihilation_inner, annihilation_creation_inner,
    add_comm]

theorem fieldOperator_isFormalAdjoint :
    fieldOperator.IsFormalAdjoint fieldOperator :=
  fun x y => fieldOperator_symmetric x y

/-! ## `φ`, `a`, `a†` map the `φ²` domain into the `φ` domain -/

theorem creationFormula_mem_fieldDomain
    {x : OccupationHilbert} (hx : x ∈ fieldSquareDomain) :
    Memℓp (fun c => Real.sqrt ((c 0 : ℝ) + 1)
      * creationFormula x c) 2 := by
  rw [mem_fieldSquareDomain_iff] at hx
  have hlow : Memℓp
      ((fun c => ((c 0 : ℝ) + 1) * x c) ∘ lowerConfig) 2 :=
    memℓp_comp_lowerConfig
      (f := fun c => ((c 0 : ℝ) + 1) * x c) hx
  refine memℓp_of_abs_le (hlow.const_mul (2 : ℝ)) fun c => ?_
  by_cases hc : c 0 = 0
  · simp only [creationFormula, hc, ↓reduceIte, mul_zero, abs_zero]
    positivity
  · have hc1 : (1 : ℝ) ≤ (c 0 : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc
    have hsqrt : Real.sqrt ((c 0 : ℝ) + 1) * Real.sqrt (c 0)
        ≤ 2 * (((lowerConfig c) 0 : ℝ) + 1) := by
      rw [lowerConfig_zero_apply]
      have hcast : (((c 0 - 1 : ℕ)) : ℝ) + 1 = (c 0 : ℝ) := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hc)]
        push_cast
        ring
      rw [hcast, ← Real.sqrt_mul (by linarith : (0:ℝ) ≤ (c 0 : ℝ) + 1),
        Real.sqrt_le_left (by linarith : (0:ℝ) ≤ 2 * (c 0 : ℝ))]
      nlinarith
    simp only [creationFormula, hc, ↓reduceIte,
      Function.comp_apply]
    rw [abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      abs_of_nonneg (by
        have hnn := Nat.cast_nonneg (α := ℝ) ((lowerConfig c) 0)
        linarith : (0:ℝ) ≤ ((lowerConfig c) 0 : ℝ) + 1)]
    calc Real.sqrt ((c 0 : ℝ) + 1)
          * (Real.sqrt (c 0) * |x (lowerConfig c)|)
        = (Real.sqrt ((c 0 : ℝ) + 1) * Real.sqrt (c 0))
          * |x (lowerConfig c)| := by ring
      _ ≤ (2 * (((lowerConfig c) 0 : ℝ) + 1))
          * |x (lowerConfig c)| :=
          mul_le_mul_of_nonneg_right hsqrt (abs_nonneg _)
      _ = 2 * ((((lowerConfig c) 0 : ℝ) + 1)
          * |x (lowerConfig c)|) := by ring

theorem annihilationFormula_mem_fieldDomain
    {x : OccupationHilbert} (hx : x ∈ fieldSquareDomain) :
    Memℓp (fun c => Real.sqrt ((c 0 : ℝ) + 1)
      * annihilationFormula x c) 2 := by
  rw [mem_fieldSquareDomain_iff] at hx
  have hraise : Memℓp
      ((fun c => ((c 0 : ℝ) + 1) * x c) ∘ raiseConfig) 2 :=
    memℓp_comp_injective
      (f := fun c => ((c 0 : ℝ) + 1) * x c)
      hx raiseConfig_injective
  refine memℓp_of_abs_le hraise fun c => ?_
  have hn : (0 : ℝ) ≤ (c 0 : ℝ) := Nat.cast_nonneg _
  simp only [annihilationFormula, Function.comp_apply,
    raiseConfig_zero_apply]
  rw [abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (by push_cast; linarith :
      (0:ℝ) ≤ ((c 0 + 1 : ℕ) : ℝ) + 1)]
  have hprod : Real.sqrt ((c 0 : ℝ) + 1)
        * Real.sqrt ((c 0 : ℝ) + 1) = (c 0 : ℝ) + 1 :=
    Real.mul_self_sqrt (by linarith)
  calc Real.sqrt ((c 0 : ℝ) + 1)
        * (Real.sqrt ((c 0 : ℝ) + 1) * |x (raiseConfig c)|)
      = ((c 0 : ℝ) + 1) * |x (raiseConfig c)| := by
        rw [← mul_assoc, hprod]
    _ ≤ (((c 0 + 1 : ℕ) : ℝ) + 1) * |x (raiseConfig c)| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        push_cast
        linarith

theorem fieldFormula_mem_fieldDomain
    {x : OccupationHilbert} (hx : x ∈ fieldSquareDomain) :
    Memℓp (fun c => Real.sqrt ((c 0 : ℝ) + 1)
      * fieldFormula x c) 2 := by
  have hsum := (creationFormula_mem_fieldDomain hx).add
    (annihilationFormula_mem_fieldDomain hx)
  refine memℓp_of_abs_le hsum fun c => ?_
  simp [fieldFormula, mul_add]

theorem creationOperator_mem_fieldDomain
    (x : fieldSquareDomain) :
    creationOperator ⟨x.1, fieldSquareDomain_le_fieldDomain x.2⟩
      ∈ fieldDomain :=
  creationFormula_mem_fieldDomain x.2

theorem annihilationOperator_mem_fieldDomain
    (x : fieldSquareDomain) :
    annihilationOperator
        ⟨x.1, fieldSquareDomain_le_fieldDomain x.2⟩
      ∈ fieldDomain :=
  annihilationFormula_mem_fieldDomain x.2

theorem fieldOperator_mem_fieldDomain
    (x : fieldSquareDomain) :
    fieldOperator ⟨x.1, fieldSquareDomain_le_fieldDomain x.2⟩
      ∈ fieldDomain :=
  fieldFormula_mem_fieldDomain x.2

/-- `φ²` is the composite `φ ∘ φ` on its weighted domain. -/
theorem fieldSquareOperator_eq_field_field
    (x : fieldSquareDomain) :
    fieldSquareOperator x
      = fieldOperator ⟨fieldOperator
          ⟨x.1, fieldSquareDomain_le_fieldDomain x.2⟩,
        fieldOperator_mem_fieldDomain x⟩ := by
  ext c
  have hn : (0 : ℝ) ≤ (c 0 : ℝ) := Nat.cast_nonneg _
  simp only [fieldSquareOperator_apply_apply,
    fieldOperator_apply_apply, fieldSquareFormula, fieldFormula,
    creationFormula, annihilationFormula]
  by_cases hc : c 0 = 0
  · have hraise0 : raiseConfig c 0 ≠ 0 := by
      rw [raiseConfig_zero_apply]; omega
    simp only [hc, Nat.cast_zero, hraise0, ↓reduceIte,
      lowerConfig_raiseConfig, raiseConfig_zero_apply]
    norm_num [Real.sqrt_one]
  · have hc1 : (1 : ℝ) ≤ (c 0 : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc
    have hraise0 : raiseConfig c 0 ≠ 0 := by
      rw [raiseConfig_zero_apply]; omega
    have hlower0 : (lowerConfig c) 0 = c 0 - 1 :=
      lowerConfig_zero_apply c
    by_cases hc1' : c 0 = 1
    · simp [hc, hc1', hraise0, hlower0,
        lowerConfig_raiseConfig, raiseConfig_lowerConfig hc,
        raiseConfig_zero_apply]
      rw [show (1 : ℝ) + 1 = 2 by norm_num,
        show (1 : ℝ) + 2 = 3 by norm_num,
        show (2 : ℝ) + 1 = 3 by norm_num]
      linear_combination
        -(x.1 c) * Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    · have hlower_ne : (lowerConfig c) 0 ≠ 0 := by
        rw [hlower0]; omega
      have hcast : (((c 0 - 1 : ℕ)) : ℝ) + 1 = (c 0 : ℝ) := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hc)]
        push_cast
        ring
      have hcast2 : (((c 0 - 1 : ℕ)) : ℝ) = (c 0 : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hc)]
        push_cast
        ring
      have hsub_ne : c 0 - 1 ≠ 0 := by omega
      simp only [hc, hraise0, hlower_ne, hsub_ne, ↓reduceIte,
        lowerConfig_raiseConfig, raiseConfig_lowerConfig hc,
        raiseConfig_zero_apply, hlower0]
      rw [hcast, hcast2]
      have hsqrt1 : Real.sqrt (c 0) * Real.sqrt ((c 0 : ℝ) - 1)
          = Real.sqrt ((c 0 : ℝ) * ((c 0 : ℝ) - 1)) := by
        rw [← Real.sqrt_mul hn]
      have hsqrt2 : Real.sqrt ((c 0 : ℝ) + 1)
            * Real.sqrt ((c 0 : ℝ) + 2)
          = Real.sqrt (((c 0 : ℝ) + 1) * ((c 0 : ℝ) + 2)) := by
        rw [← Real.sqrt_mul (by linarith)]
      have hself1 : Real.sqrt (c 0) * Real.sqrt (c 0)
          = (c 0 : ℝ) := Real.mul_self_sqrt hn
      have hself2 : Real.sqrt ((c 0 : ℝ) + 1)
            * Real.sqrt ((c 0 : ℝ) + 1) = (c 0 : ℝ) + 1 :=
        Real.mul_self_sqrt (by linarith)
      push_cast
      rw [show (c 0 : ℝ) + 1 + 1 = (c 0 : ℝ) + 2 by ring]
      linear_combination
        -(x.1 (lowerConfig (lowerConfig c))) * hsqrt1
        - (x.1 (raiseConfig (raiseConfig c))) * hsqrt2
        - (x.1 c) * hself1 - (x.1 c) * hself2

theorem fieldSquareOperator_symmetric
    (x y : fieldSquareDomain) :
    inner ℝ (fieldSquareOperator x) y.1
      = inner ℝ x.1 (fieldSquareOperator y) := by
  rw [fieldSquareOperator_eq_field_field,
    fieldSquareOperator_eq_field_field,
    fieldOperator_symmetric
      ⟨fieldOperator ⟨x.1, fieldSquareDomain_le_fieldDomain x.2⟩,
        fieldOperator_mem_fieldDomain x⟩
      ⟨y.1, fieldSquareDomain_le_fieldDomain y.2⟩,
    ← fieldOperator_symmetric
      ⟨x.1, fieldSquareDomain_le_fieldDomain x.2⟩
      ⟨fieldOperator ⟨y.1, fieldSquareDomain_le_fieldDomain y.2⟩,
        fieldOperator_mem_fieldDomain y⟩]

theorem fieldSquareOperator_isFormalAdjoint :
    fieldSquareOperator.IsFormalAdjoint fieldSquareOperator :=
  fun x y => fieldSquareOperator_symmetric x y

theorem fieldSquareOperator_inner_self_eq_norm_field
    (x : fieldSquareDomain) :
    inner ℝ x.1 (fieldSquareOperator x)
      = ‖fieldOperator
          ⟨x.1, fieldSquareDomain_le_fieldDomain x.2⟩‖ ^ 2 := by
  rw [fieldSquareOperator_eq_field_field,
    ← fieldOperator_symmetric
      ⟨x.1, fieldSquareDomain_le_fieldDomain x.2⟩
      ⟨fieldOperator ⟨x.1, fieldSquareDomain_le_fieldDomain x.2⟩,
        fieldOperator_mem_fieldDomain x⟩,
    real_inner_self_eq_norm_sq]

theorem fieldSquareOperator_inner_self_nonneg
    (x : fieldSquareDomain) :
    0 ≤ inner ℝ x.1 (fieldSquareOperator x) := by
  rw [fieldSquareOperator_inner_self_eq_norm_field]
  positivity

/-! ## CCR on the `φ²` domain -/

theorem annihilation_creation_apply_apply
    (x : fieldSquareDomain) (c : ℕ →₀ ℕ) :
    annihilationOperator
        ⟨creationOperator
            ⟨x.1, fieldSquareDomain_le_fieldDomain x.2⟩,
          creationOperator_mem_fieldDomain x⟩ c
      = ((c 0 : ℝ) + 1) * x.1 c := by
  have hn : (0 : ℝ) ≤ (c 0 : ℝ) := Nat.cast_nonneg _
  have hne : raiseConfig c 0 ≠ 0 := by
    rw [raiseConfig_zero_apply]; omega
  simp only [annihilationOperator_apply_apply,
    creationOperator_apply_apply, annihilationFormula,
    creationFormula, hne, ↓reduceIte, lowerConfig_raiseConfig,
    raiseConfig_zero_apply]
  push_cast
  rw [← mul_assoc,
    Real.mul_self_sqrt (by linarith : (0:ℝ) ≤ (c 0 : ℝ) + 1)]

theorem creation_annihilation_apply_apply
    (x : fieldSquareDomain) (c : ℕ →₀ ℕ) :
    creationOperator
        ⟨annihilationOperator
            ⟨x.1, fieldSquareDomain_le_fieldDomain x.2⟩,
          annihilationOperator_mem_fieldDomain x⟩ c
      = (c 0 : ℝ) * x.1 c := by
  by_cases hc : c 0 = 0
  · simp [creationFormula, hc]
  · have hn : (0 : ℝ) ≤ (c 0 : ℝ) := Nat.cast_nonneg _
    have hcast : (((lowerConfig c) 0 : ℕ) : ℝ) + 1
        = (c 0 : ℝ) := by
      rw [lowerConfig_zero_apply,
        Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hc)]
      push_cast
      ring
    simp only [creationOperator_apply_apply,
      annihilationOperator_apply_apply, creationFormula,
      annihilationFormula, hc, ↓reduceIte,
      raiseConfig_lowerConfig hc]
    rw [hcast, ← mul_assoc, Real.mul_self_sqrt hn]

/-- The CCR `[a, a†] = 1` on the `φ²` domain. -/
theorem field_ccr (x : fieldSquareDomain) :
    annihilationOperator
        ⟨creationOperator
            ⟨x.1, fieldSquareDomain_le_fieldDomain x.2⟩,
          creationOperator_mem_fieldDomain x⟩
      - creationOperator
          ⟨annihilationOperator
              ⟨x.1, fieldSquareDomain_le_fieldDomain x.2⟩,
            annihilationOperator_mem_fieldDomain x⟩
      = x.1 := by
  ext c
  simp only [lp.coeFn_sub, Pi.sub_apply,
    annihilation_creation_apply_apply,
    creation_annihilation_apply_apply]
  ring

/-! ## Basis action, vacuum, unboundedness kills -/

theorem fieldOperator_single (c : ℕ →₀ ℕ) :
    fieldOperator ⟨lp.single 2 c 1, single_mem_fieldDomain c 1⟩
      = Real.sqrt (c 0) • lp.single 2 (lowerConfig c) 1
        + Real.sqrt ((c 0 : ℝ) + 1)
          • lp.single 2 (raiseConfig c) 1 := by
  ext d
  simp only [fieldOperator_apply_apply, lp.coeFn_add, lp.coeFn_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, lp.single_apply]
  by_cases hlow : d = lowerConfig c
  · subst hlow
    by_cases hc : c 0 = 0
    · have hdc : lowerConfig c = c := lowerConfig_eq_self_of_zero hc
      simp only [fieldFormula, creationFormula, annihilationFormula,
        hc, hdc, lp.single_apply, Nat.cast_zero, Real.sqrt_zero,
        zero_add, Pi.single_eq_same, mul_one,
        Pi.single_eq_of_ne (raiseConfig_ne_self c), ↓reduceIte,
        add_zero]
      simp only [Pi.single_eq_of_ne (Ne.symm (raiseConfig_ne_self c)),
        mul_zero]
    · have hne1 : lowerConfig (lowerConfig c) ≠ c := by
        intro h
        have h0 := congrFun (congrArg DFunLike.coe h) 0
        rw [lowerConfig_zero_apply, lowerConfig_zero_apply] at h0
        omega
      have hcast : (((lowerConfig c) 0 : ℕ) : ℝ) + 1
          = (c 0 : ℝ) := by
        rw [lowerConfig_zero_apply,
          Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hc)]
        push_cast
        ring
      by_cases hc1 : c 0 = 1
      · simp [fieldFormula, creationFormula, annihilationFormula,
          lp.single_apply, Pi.single_eq_of_ne hne1,
          Pi.single_eq_of_ne (lowerConfig_ne_raiseConfig c),
          raiseConfig_lowerConfig hc, hcast, hc1,
          lowerConfig_zero_apply]
      · simp [fieldFormula, creationFormula, annihilationFormula,
          lp.single_apply, Pi.single_eq_of_ne hne1,
          Pi.single_eq_of_ne (lowerConfig_ne_raiseConfig c),
          raiseConfig_lowerConfig hc, hcast,
          show (lowerConfig c) 0 ≠ 0 from by
            rw [lowerConfig_zero_apply]; omega]
  · by_cases hraise : d = raiseConfig c
    · subst hraise
      have hne1 : raiseConfig (raiseConfig c) ≠ c := by
        intro h
        have h0 := congrFun (congrArg DFunLike.coe h) 0
        rw [raiseConfig_zero_apply, raiseConfig_zero_apply] at h0
        omega
      simp [fieldFormula, creationFormula, annihilationFormula,
        lp.single_apply, Pi.single_eq_of_ne hne1,
        Pi.single_eq_of_ne (Ne.symm (lowerConfig_ne_raiseConfig c)),
        lowerConfig_raiseConfig, raiseConfig_zero_apply,
        show raiseConfig c 0 ≠ 0 from by
          rw [raiseConfig_zero_apply]; omega]
    · have hlow_ne : lowerConfig d ≠ c := by
        intro h
        by_cases hd : d 0 = 0
        · have hc0 : c 0 = 0 := by
            rw [← h, lowerConfig_zero_apply, hd]
          exact hlow (by
            rw [lowerConfig_eq_self_of_zero hc0, ← h,
              lowerConfig_eq_self_of_zero hd])
        · exact hraise (by rw [← h, raiseConfig_lowerConfig hd])
      have hraise_ne : raiseConfig d ≠ c := by
        intro h
        exact hlow (by rw [← h, lowerConfig_raiseConfig])
      simp [fieldFormula, creationFormula, annihilationFormula,
        lp.single_apply, Pi.single_eq_of_ne hlow_ne,
        Pi.single_eq_of_ne hraise_ne, Pi.single_eq_of_ne hlow,
        Pi.single_eq_of_ne hraise]

theorem fieldOperator_single_norm_sq (c : ℕ →₀ ℕ) :
    ‖fieldOperator ⟨lp.single 2 c 1, single_mem_fieldDomain c 1⟩‖ ^ 2
      = 2 * (c 0 : ℝ) + 1 := by
  have hn : (0 : ℝ) ≤ (c 0 : ℝ) := Nat.cast_nonneg _
  have hll : inner ℝ (lp.single 2 (lowerConfig c) (1 : ℝ)
        : OccupationHilbert)
      (lp.single 2 (lowerConfig c) 1) = 1 := by simp
  have hrr : inner ℝ (lp.single 2 (raiseConfig c) (1 : ℝ)
        : OccupationHilbert)
      (lp.single 2 (raiseConfig c) 1) = 1 := by simp
  have hlr : inner ℝ (lp.single 2 (lowerConfig c) (1 : ℝ)
        : OccupationHilbert)
      (lp.single 2 (raiseConfig c) 1) = 0 := by
    simp [lp.inner_single_left, lp.single_apply,
      Pi.single_eq_of_ne (lowerConfig_ne_raiseConfig c)]
  have hrl : inner ℝ (lp.single 2 (raiseConfig c) (1 : ℝ)
        : OccupationHilbert)
      (lp.single 2 (lowerConfig c) 1) = 0 := by
    simp [lp.inner_single_left, lp.single_apply,
      Pi.single_eq_of_ne (Ne.symm (lowerConfig_ne_raiseConfig c))]
  calc ‖fieldOperator ⟨lp.single 2 c 1,
          single_mem_fieldDomain c 1⟩‖ ^ 2
      = inner ℝ (fieldOperator ⟨lp.single 2 c 1,
            single_mem_fieldDomain c 1⟩)
          (fieldOperator ⟨lp.single 2 c 1,
            single_mem_fieldDomain c 1⟩) :=
        (real_inner_self_eq_norm_sq _).symm
    _ = 2 * (c 0 : ℝ) + 1 := by
        rw [fieldOperator_single]
        simp only [inner_add_left, inner_add_right, inner_smul_left,
          inner_smul_right, hll, hrr, hlr, hrl, RCLike.conj_to_real,
          Real.sq_sqrt hn,
          Real.sq_sqrt (show (0:ℝ) ≤ (c 0 : ℝ) + 1 by linarith),
          mul_one, mul_zero, add_zero, zero_add]
        rw [Real.mul_self_sqrt hn,
          Real.mul_self_sqrt (show (0:ℝ) ≤ (c 0 : ℝ) + 1 by linarith)]
        ring

theorem lowerConfig_single_one :
    lowerConfig (Finsupp.single 0 1) = 0 := by
  ext i
  by_cases hi : i = 0
  · subst hi; simp [lowerConfig]
  · simp [lowerConfig, hi]

theorem raiseConfig_single_one :
    raiseConfig (Finsupp.single 0 1) = Finsupp.single 0 2 := by
  ext i
  by_cases hi : i = 0
  · subst hi; simp [raiseConfig]
  · simp [raiseConfig, hi]

theorem raiseConfig_zero :
    raiseConfig (0 : ℕ →₀ ℕ) = Finsupp.single 0 1 := by
  ext i
  by_cases hi : i = 0
  · subst hi; simp [raiseConfig]
  · simp [raiseConfig, hi]

theorem fieldOperator_vacuum :
    fieldOperator ⟨lp.single 2 (0 : ℕ →₀ ℕ) 1,
        single_mem_fieldDomain 0 1⟩
      = lp.single 2 (Finsupp.single 0 1) 1 := by
  rw [fieldOperator_single]
  simp [raiseConfig_zero]

theorem fieldSquareOperator_vacuum :
    fieldSquareOperator ⟨lp.single 2 (0 : ℕ →₀ ℕ) 1,
        single_mem_fieldSquareDomain 0 1⟩
      = lp.single 2 (0 : ℕ →₀ ℕ) 1
        + Real.sqrt 2 • lp.single 2 (Finsupp.single 0 2) 1 := by
  rw [fieldSquareOperator_eq_field_field]
  have h1 : fieldOperator
        ⟨lp.single 2 (0 : ℕ →₀ ℕ) 1,
          fieldSquareDomain_le_fieldDomain
            (single_mem_fieldSquareDomain 0 1)⟩
      = lp.single 2 (Finsupp.single 0 1) 1 :=
    fieldOperator_vacuum
  have hsub : (⟨fieldOperator
          ⟨lp.single 2 (0 : ℕ →₀ ℕ) 1,
            fieldSquareDomain_le_fieldDomain
              (single_mem_fieldSquareDomain 0 1)⟩,
        fieldOperator_mem_fieldDomain
          ⟨lp.single 2 (0 : ℕ →₀ ℕ) 1,
            single_mem_fieldSquareDomain 0 1⟩⟩ : fieldDomain)
      = ⟨lp.single 2 (Finsupp.single 0 1) 1,
          single_mem_fieldDomain _ 1⟩ :=
    Subtype.ext h1
  rw [hsub, fieldOperator_single]
  simp [lowerConfig_single_one, raiseConfig_single_one]
  norm_num

/-- Kill: `φ` is unbounded on its weighted domain. -/
theorem fieldOperator_unbounded :
    ¬ ∃ C : ℝ, ∀ x : fieldDomain,
        ‖fieldOperator x‖ ≤ C * ‖x.1‖ := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2)
  have h := hC ⟨lp.single 2 (Finsupp.single 0 n) 1,
    single_mem_fieldDomain _ 1⟩
  have hnorm : ‖(⟨lp.single 2 (Finsupp.single 0 n) 1,
      single_mem_fieldDomain _ 1⟩ : fieldDomain).1‖ = 1 := by
    simp [lp.norm_single]
  rw [hnorm, mul_one] at h
  have hsq := fieldOperator_single_norm_sq (Finsupp.single 0 n)
  simp only [Finsupp.single_eq_same] at hsq
  by_cases hC0 : 0 ≤ C
  · have h2 : ‖fieldOperator ⟨lp.single 2 (Finsupp.single 0 n) 1,
          single_mem_fieldDomain _ 1⟩‖ ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [hsq] at h2
    have hn' : C ^ 2 < (n : ℝ) := hn
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    linarith
  · have := norm_nonneg (fieldOperator
      ⟨lp.single 2 (Finsupp.single 0 n) 1,
        single_mem_fieldDomain _ 1⟩)
    linarith

/-- Kill: `φ²` is unbounded on its weighted domain; in
particular it is not a bounded perturbation in the
ledger-360 sense. -/
theorem fieldSquareOperator_unbounded :
    ¬ ∃ C : ℝ, ∀ x : fieldSquareDomain,
        ‖fieldSquareOperator x‖ ≤ C * ‖x.1‖ := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (C / 2)
  have hform := fieldSquareOperator_inner_self_eq_norm_field
    ⟨lp.single 2 (Finsupp.single 0 n) 1,
      single_mem_fieldSquareDomain _ 1⟩
  have hnormsq := fieldOperator_single_norm_sq (Finsupp.single 0 n)
  simp only [Finsupp.single_eq_same] at hnormsq
  rw [hnormsq] at hform
  have hle : 2 * (n : ℝ) + 1
      ≤ ‖fieldSquareOperator
          ⟨lp.single 2 (Finsupp.single 0 n) 1,
            single_mem_fieldSquareDomain _ 1⟩‖ := by
    have h := abs_real_inner_le_norm
      (lp.single 2 (Finsupp.single 0 n) (1 : ℝ))
      (fieldSquareOperator
        ⟨lp.single 2 (Finsupp.single 0 n) 1,
          single_mem_fieldSquareDomain _ 1⟩)
    rw [hform] at h
    simp [lp.norm_single] at h
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    exact le_trans (le_abs_self _) h
  have hbound := hC ⟨lp.single 2 (Finsupp.single 0 n) 1,
    single_mem_fieldSquareDomain _ 1⟩
  have hnorm : ‖(⟨lp.single 2 (Finsupp.single 0 n) 1,
      single_mem_fieldSquareDomain _ 1⟩ : fieldSquareDomain).1‖
      = 1 := by
    simp [lp.norm_single]
  rw [hnorm, mul_one] at hbound
  have hn' : C / 2 < (n : ℝ) := hn
  linarith

theorem fieldSquareOperator_not_bounded_operator :
    ¬ ∃ V : OccupationHilbert →L[ℝ] OccupationHilbert,
        ∀ x : fieldSquareDomain, fieldSquareOperator x = V x.1 := by
  rintro ⟨V, hV⟩
  exact fieldSquareOperator_unbounded ⟨‖V‖, fun x => by
    rw [hV x]
    exact ContinuousLinearMap.le_opNorm V x.1⟩

/-- Kill: the `φ²` domain is proper, not everything. -/
theorem fieldSquareDomain_ne_top : fieldSquareDomain ≠ ⊤ := by
  intro htop
  set f : (ℕ →₀ ℕ) → ℝ := fun c =>
    if c = Finsupp.single 0 (c 0) then 1 / ((c 0 : ℝ) + 1)
    else 0 with hf
  have hmem : Memℓp f 2 := by
    apply memℓp_gen
    have hinj : Function.Injective
        (fun n : ℕ => Finsupp.single 0 n) := by
      intro a b hab
      have h0 := congrFun (congrArg DFunLike.coe hab) 0
      simpa using h0
    have hiff := Function.Injective.summable_iff hinj
      (f := fun c => ‖f c‖ ^ (2 : ℝ≥0∞).toReal) (by
        intro c hc
        have hne : c ≠ Finsupp.single 0 (c 0) :=
          fun h => hc ⟨c 0, h.symm⟩
        simp [hf, hne])
    rw [← hiff]
    have hsum : Summable fun n : ℕ =>
        ‖(1 : ℝ) / ((n : ℝ) + 1)‖ ^ (2 : ℝ≥0∞).toReal := by
      have h := (summable_nat_add_iff 1).mpr
        ((Real.summable_one_div_nat_pow).mpr (by norm_num : 1 < 2))
      refine h.congr fun n => ?_
      simp [Real.norm_eq_abs]
    refine hsum.congr fun n => ?_
    simp [hf]
  set x : OccupationHilbert := ⟨f, hmem⟩ with hx
  have hxdom : x ∈ fieldSquareDomain := by
    rw [htop]; exact Submodule.mem_top
  rw [mem_fieldSquareDomain_iff] at hxdom
  have hsumm := hxdom.summable (by simp)
  have hcomp := hsumm.comp_injective
    (i := fun n : ℕ => Finsupp.single 0 n) (by
      intro a b hab
      have h0 := congrFun (congrArg DFunLike.coe hab) 0
      simpa using h0)
  have htend := hcomp.tendsto_atTop_zero
  have hterm : ∀ n : ℕ,
      ‖(((Finsupp.single 0 n) 0 : ℝ) + 1)
          * x (Finsupp.single 0 n)‖ ^ (2 : ℝ≥0∞).toReal
        = 1 := by
    intro n
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    simp only [hx, hf, Finsupp.single_eq_same, ↓reduceIte]
    rw [show ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) = 1 by
      field_simp]
    simp
  have hle := htend.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨n, hn⟩ := hle.exists
  rw [Function.comp_apply, hterm n] at hn
  norm_num at hn

/-! ## Total field-polynomial Hamiltonian -/

/-- Total Hamiltonian `H_int + g φ²` on the intersection of
the interacting domain with the `φ²` domain. -/
noncomputable abbrev fieldHamiltonian (ω : ℕ → ℝ) (lam g : ℝ) :
    OccupationHilbert →ₗ.[ℝ] OccupationHilbert where
  domain := (interactingHamiltonian ω lam).domain
    ⊓ fieldSquareDomain
  toFun :=
    { toFun := fun x =>
        interactingHamiltonian ω lam ⟨x.1, x.2.1⟩
          + g • fieldSquareOperator ⟨x.1, x.2.2⟩
      map_add' := by
        intro x y
        show interactingHamiltonian ω lam ⟨(x + y).1, (x + y).2.1⟩
              + g • fieldSquareOperator ⟨(x + y).1, (x + y).2.2⟩
            = (interactingHamiltonian ω lam ⟨x.1, x.2.1⟩
              + g • fieldSquareOperator ⟨x.1, x.2.2⟩)
              + (interactingHamiltonian ω lam ⟨y.1, y.2.1⟩
              + g • fieldSquareOperator ⟨y.1, y.2.2⟩)
        have h1 : (⟨(x + y).1, (x + y).2.1⟩ :
              (interactingHamiltonian ω lam).domain)
            = ⟨x.1, x.2.1⟩ + ⟨y.1, y.2.1⟩ := rfl
        have h2 : (⟨(x + y).1, (x + y).2.2⟩ : fieldSquareDomain)
            = ⟨x.1, x.2.2⟩ + ⟨y.1, y.2.2⟩ := rfl
        rw [h1, h2, LinearPMap.map_add, LinearPMap.map_add,
          smul_add]
        abel
      map_smul' := by
        intro r x
        show interactingHamiltonian ω lam ⟨(r • x).1, (r • x).2.1⟩
              + g • fieldSquareOperator ⟨(r • x).1, (r • x).2.2⟩
            = r • (interactingHamiltonian ω lam ⟨x.1, x.2.1⟩
              + g • fieldSquareOperator ⟨x.1, x.2.2⟩)
        have h1 : (⟨(r • x).1, (r • x).2.1⟩ :
              (interactingHamiltonian ω lam).domain)
            = r • ⟨x.1, x.2.1⟩ := rfl
        have h2 : (⟨(r • x).1, (r • x).2.2⟩ : fieldSquareDomain)
            = r • ⟨x.1, x.2.2⟩ := rfl
        rw [h1, h2, LinearPMap.map_smul, LinearPMap.map_smul,
          smul_add, smul_smul, mul_comm g r, smul_smul] }


theorem fieldHamiltonian_apply (ω : ℕ → ℝ) (lam g : ℝ)
    (x : (fieldHamiltonian ω lam g).domain) :
    fieldHamiltonian ω lam g x
      = interactingHamiltonian ω lam ⟨x.1, x.2.1⟩
        + g • fieldSquareOperator ⟨x.1, x.2.2⟩ :=
  rfl

theorem fieldHamiltonian_domain_dense (ω : ℕ → ℝ) (lam g : ℝ) :
    Dense ((fieldHamiltonian ω lam g).domain :
      Set OccupationHilbert) := by
  intro x
  have hsum := lp.hasSum_single (p := (2 : ℝ≥0∞)) (by simp) x
  apply mem_closure_of_tendsto hsum
  filter_upwards with s
  exact ⟨finite_sum_single_mem_diagonalDomain _ x s,
    finite_sum_single_mem_diagonalDomain _ x s⟩

theorem fieldHamiltonian_symmetric (ω : ℕ → ℝ) (lam g : ℝ)
    (x y : (fieldHamiltonian ω lam g).domain) :
    inner ℝ (fieldHamiltonian ω lam g x) y.1
      = inner ℝ x.1 (fieldHamiltonian ω lam g y) := by
  have hH : inner ℝ (interactingHamiltonian ω lam ⟨x.1, x.2.1⟩)
        y.1
      = inner ℝ x.1 (interactingHamiltonian ω lam ⟨y.1, y.2.1⟩) :=
    diagonalOperator_isFormalAdjoint
      (interactingHamiltonianEnergy ω lam)
      ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩
  rw [fieldHamiltonian_apply, fieldHamiltonian_apply,
    inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, hH,
    fieldSquareOperator_symmetric ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩]
  simp [RCLike.conj_to_real]

theorem fieldHamiltonian_isFormalAdjoint (ω : ℕ → ℝ)
    (lam g : ℝ) :
    (fieldHamiltonian ω lam g).IsFormalAdjoint
      (fieldHamiltonian ω lam g) :=
  fun x y => fieldHamiltonian_symmetric ω lam g x y

theorem fieldHamiltonian_inner_self (ω : ℕ → ℝ) (lam g : ℝ)
    (x : (fieldHamiltonian ω lam g).domain) :
    inner ℝ x.1 (fieldHamiltonian ω lam g x)
      = inner ℝ x.1 (interactingHamiltonian ω lam ⟨x.1, x.2.1⟩)
        + g * ‖fieldOperator
            ⟨x.1, fieldSquareDomain_le_fieldDomain x.2.2⟩‖ ^ 2 := by
  rw [fieldHamiltonian_apply, inner_add_right, inner_smul_right,
    fieldSquareOperator_inner_self_eq_norm_field ⟨x.1, x.2.2⟩]

theorem fieldHamiltonian_zero_coupling (ω : ℕ → ℝ) (lam : ℝ)
    (x : (fieldHamiltonian ω lam 0).domain) :
    fieldHamiltonian ω lam 0 x
      = interactingHamiltonian ω lam ⟨x.1, x.2.1⟩ := by
  simp [fieldHamiltonian_apply]

/-- Gap persistence for nonnegative field coupling: the
ledger-359 gap form persists exactly, since `φ² ≥ 0`. -/
theorem fieldHamiltonian_form_ge_gap {ω : ℕ → ℝ}
    {μ lam g : ℝ} (hμ0 : 0 ≤ μ) (hμ : ∀ i, μ ≤ ω i)
    (hlam : 0 ≤ lam) (hg : 0 ≤ g)
    (x : (fieldHamiltonian ω lam g).domain) :
    μ * (‖x.1‖ ^ 2 - (x.1 0) ^ 2)
      ≤ inner ℝ x.1 (fieldHamiltonian ω lam g x) := by
  rw [fieldHamiltonian_inner_self]
  have hgap := interactingHamiltonian_form_ge_gap hμ0 hμ hlam
    ⟨x.1, x.2.1⟩
  have hnonneg : 0 ≤ g * ‖fieldOperator
      ⟨x.1, fieldSquareDomain_le_fieldDomain x.2.2⟩‖ ^ 2 :=
    mul_nonneg hg (sq_nonneg _)
  linarith

/-! ## Domain identification for repulsive coupling -/

theorem pairCount_ge_mode_zero (c : ℕ →₀ ℕ) :
    (c 0 : ℝ) * ((c 0 : ℝ) - 1) / 2 ≤ pairCount c := by
  by_cases hc : c 0 = 0
  · simp [hc, pairCount_nonneg]
  · have hmem : (0 : ℕ) ∈ c.support :=
      Finsupp.mem_support_iff.mpr hc
    unfold pairCount
    calc (c 0 : ℝ) * ((c 0 : ℝ) - 1) / 2
        = ∑ i ∈ ({0} : Finset ℕ),
            (c i : ℝ) * ((c i : ℝ) - 1) / 2 := by simp
      _ ≤ ∑ i ∈ c.support,
            (c i : ℝ) * ((c i : ℝ) - 1) / 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.singleton_subset_iff.mpr hmem) fun i _ _ => ?_
          by_cases hi : c i = 0
          · simp [hi]
          · have h1 : (1 : ℝ) ≤ c i := by
              exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
            positivity

theorem interactingHamiltonianEnergy_ge_mode_zero
    {ω : ℕ → ℝ} {lam : ℝ} (hω : ∀ i, 0 ≤ ω i)
    (hlam : 0 ≤ lam) (c : ℕ →₀ ℕ) :
    lam * ((c 0 : ℝ) * ((c 0 : ℝ) - 1) / 2)
      ≤ interactingHamiltonianEnergy ω lam c := by
  unfold interactingHamiltonianEnergy
  have h1 := occupationEnergy_nonneg hω c
  have h2 := mul_le_mul_of_nonneg_left
    (pairCount_ge_mode_zero c) hlam
  linarith

theorem interacting_domain_le_fieldSquareDomain
    {ω : ℕ → ℝ} {lam : ℝ} (hω : ∀ i, 0 ≤ ω i)
    (hlam : 0 < lam) :
    (interactingHamiltonian ω lam).domain
      ≤ fieldSquareDomain := by
  intro x hx
  rw [mem_fieldSquareDomain_iff]
  have hxH : Memℓp (fun c =>
      interactingHamiltonianEnergy ω lam c * x c) 2 := hx
  set K : ℝ := 3 + 2 / lam with hK
  have hK3 : 3 ≤ K := by
    rw [hK]
    have : 0 ≤ 2 / lam := by positivity
    linarith
  have hg : Memℓp (fun c => K *
      (|interactingHamiltonianEnergy ω lam c * x c|
        + |x c|)) 2 :=
    ((memℓp_abs hxH).add (memℓp_abs x.2)).const_mul K
  refine memℓp_of_abs_le hg fun c => ?_
  have hn : (0 : ℝ) ≤ (c 0 : ℝ) := Nat.cast_nonneg _
  have hd_nonneg : 0 ≤ interactingHamiltonianEnergy ω lam c :=
    interactingHamiltonianEnergy_nonneg hω hlam.le c
  have hd_ge := interactingHamiltonianEnergy_ge_mode_zero
    hω hlam.le c
  have hcoef : (c 0 : ℝ) + 1
      ≤ K * (interactingHamiltonianEnergy ω lam c + 1) := by
    by_cases hc : c 0 ≤ 2
    · have hc' : (c 0 : ℝ) ≤ 2 := by exact_mod_cast hc
      have hKpos : 0 ≤ K := by linarith
      nlinarith [mul_le_mul_of_nonneg_left
        (show (1:ℝ) ≤ interactingHamiltonianEnergy ω lam c + 1
          by linarith) hKpos]
    · have hc3 : (3 : ℝ) ≤ (c 0 : ℝ) := by
        have : 3 ≤ c 0 := Nat.lt_of_not_le hc
        exact_mod_cast this
      have hd_ge' : lam * (c 0 : ℝ)
          ≤ interactingHamiltonianEnergy ω lam c := by
        refine le_trans ?_ hd_ge
        have : lam * (c 0 : ℝ)
            ≤ lam * ((c 0 : ℝ) * ((c 0 : ℝ) - 1) / 2) := by
          apply mul_le_mul_of_nonneg_left _ hlam.le
          nlinarith
        exact this
      have hKlam : (2 / lam) * (lam * (c 0 : ℝ))
          = 2 * (c 0 : ℝ) := by
        field_simp
      have h1 : 2 * (c 0 : ℝ)
          ≤ K * interactingHamiltonianEnergy ω lam c := by
        calc 2 * (c 0 : ℝ) = (2 / lam) * (lam * (c 0 : ℝ)) :=
              hKlam.symm
          _ ≤ (2 / lam)
              * interactingHamiltonianEnergy ω lam c :=
              mul_le_mul_of_nonneg_left hd_ge' (by positivity)
          _ ≤ K * interactingHamiltonianEnergy ω lam c := by
              apply mul_le_mul_of_nonneg_right _ hd_nonneg
              rw [hK]; linarith
      have hKpos : 0 ≤ K := by linarith
      nlinarith
  rw [abs_mul, abs_mul,
    abs_of_nonneg (by linarith : (0:ℝ) ≤ (c 0 : ℝ) + 1),
    abs_of_nonneg (by linarith : (0:ℝ) ≤ K)]
  calc ((c 0 : ℝ) + 1) * |x c|
      ≤ (K * (interactingHamiltonianEnergy ω lam c + 1))
        * |x c| :=
        mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
    _ = K * (interactingHamiltonianEnergy ω lam c * |x c|
        + |x c|) := by ring
    _ ≤ K * (|interactingHamiltonianEnergy ω lam c * x c|
        + |x c|) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        rw [abs_mul, abs_of_nonneg hd_nonneg]
    _ = K * |(|interactingHamiltonianEnergy ω lam c * x c|
        + |x c|)| := by
        nth_rewrite 3 [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
        rfl

theorem fieldHamiltonian_domain_eq_interacting
    {ω : ℕ → ℝ} {lam : ℝ} (hω : ∀ i, 0 ≤ ω i)
    (hlam : 0 < lam) (g : ℝ) :
    (fieldHamiltonian ω lam g).domain
      = (interactingHamiltonian ω lam).domain :=
  inf_eq_left.mpr
    (interacting_domain_le_fieldSquareDomain hω hlam)

/-! ## Form relative bound -/

theorem fieldOperator_norm_sq_le_tsum (x : fieldSquareDomain) :
    ‖fieldOperator ⟨x.1, fieldSquareDomain_le_fieldDomain x.2⟩‖ ^ 2
      ≤ ∑' c, (4 * (c 0 : ℝ) + 2) * (x.1 c) ^ 2 := by
  have hsum_creation : Summable fun c =>
      (creationFormula x.1 c) ^ 2 :=
    diagHilbert_summable_sq
      (creationOperator ⟨x.1, fieldSquareDomain_le_fieldDomain x.2⟩)
  have hsum_annihilation : Summable fun c =>
      (annihilationFormula x.1 c) ^ 2 :=
    diagHilbert_summable_sq
      (annihilationOperator
        ⟨x.1, fieldSquareDomain_le_fieldDomain x.2⟩)
  have hsum_field : Summable fun c => (fieldFormula x.1 c) ^ 2 :=
    diagHilbert_summable_sq
      (fieldOperator ⟨x.1, fieldSquareDomain_le_fieldDomain x.2⟩)
  have hcreation_tsum : ∑' c, (creationFormula x.1 c) ^ 2
      = ∑' d, ((d 0 : ℝ) + 1) * (x.1 d) ^ 2 := by
    rw [tsum_raiseConfig_supported
      (t := fun c => (creationFormula x.1 c) ^ 2)
      (by intro c hc; simp [creationFormula, hc])]
    apply tsum_congr
    intro d
    have hne : raiseConfig d 0 ≠ 0 := by
      rw [raiseConfig_zero_apply]; omega
    have hd : (0 : ℝ) ≤ (d 0 : ℝ) := Nat.cast_nonneg _
    simp only [creationFormula, hne, ↓reduceIte,
      lowerConfig_raiseConfig, raiseConfig_zero_apply]
    push_cast
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  have hannihilation_tsum_le :
      ∑' c, (annihilationFormula x.1 c) ^ 2
        ≤ ∑' d, (d 0 : ℝ) * (x.1 d) ^ 2 := by
    have hsum_h : Summable fun d => (d 0 : ℝ) * (x.1 d) ^ 2 := by
      have hx2 : Summable fun d =>
          (((d 0 : ℝ) + 1) * x.1 d) ^ 2 := by
        have h := (mem_fieldSquareDomain_iff.mp x.2).summable
          (by simp)
        refine h.congr fun d => ?_
        simp [Real.norm_eq_abs, sq_abs]
        rw [← abs_mul]
        exact sq_abs _
      refine Summable.of_nonneg_of_le
        (fun d => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        (fun d => ?_) hx2
      have hd : (0 : ℝ) ≤ (d 0 : ℝ) := Nat.cast_nonneg _
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith
    have hcomp : (fun c => (annihilationFormula x.1 c) ^ 2)
        = (fun d => (d 0 : ℝ) * (x.1 d) ^ 2) ∘ raiseConfig := by
      funext c
      have hc : (0 : ℝ) ≤ (c 0 : ℝ) := Nat.cast_nonneg _
      simp only [annihilationFormula, Function.comp_apply,
        raiseConfig_zero_apply]
      push_cast
      rw [mul_pow, Real.sq_sqrt (by linarith)]
    rw [hcomp]
    exact tsum_comp_le_tsum_of_inj hsum_h
      (fun d => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      raiseConfig_injective
  have hsum_rhs : Summable fun c =>
      (4 * (c 0 : ℝ) + 2) * (x.1 c) ^ 2 := by
    have h1 : Summable fun d => ((d 0 : ℝ) + 1) * (x.1 d) ^ 2 := by
      have hx2 : Summable fun d =>
          (((d 0 : ℝ) + 1) * x.1 d) ^ 2 := by
        have h := (mem_fieldSquareDomain_iff.mp x.2).summable
          (by simp)
        refine h.congr fun d => ?_
        simp [Real.norm_eq_abs, sq_abs]
        rw [← abs_mul]
        exact sq_abs _
      refine Summable.of_nonneg_of_le
        (fun d => by
          have hd : (0 : ℝ) ≤ (d 0 : ℝ) := Nat.cast_nonneg _
          positivity)
        (fun d => ?_) hx2
      have hd : (0 : ℝ) ≤ (d 0 : ℝ) := Nat.cast_nonneg _
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith
    have h2 : Summable fun d => (d 0 : ℝ) * (x.1 d) ^ 2 := by
      refine Summable.of_nonneg_of_le
        (fun d => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        (fun d => ?_) h1
      have hd : (0 : ℝ) ≤ (d 0 : ℝ) := Nat.cast_nonneg _
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      linarith
    have hsum := (h1.mul_left 2).add (h2.mul_left 2)
    refine hsum.congr fun d => ?_
    ring
  calc ‖fieldOperator ⟨x.1, fieldSquareDomain_le_fieldDomain x.2⟩‖ ^ 2
      = ∑' c, (fieldFormula x.1 c) ^ 2 :=
        diagHilbert_norm_sq_eq_tsum _
    _ ≤ ∑' c, 2 * ((creationFormula x.1 c) ^ 2
          + (annihilationFormula x.1 c) ^ 2) := by
        refine Summable.tsum_le_tsum (fun c => ?_) hsum_field
          (((hsum_creation.add hsum_annihilation).mul_left 2))
        unfold fieldFormula
        nlinarith [sq_nonneg (creationFormula x.1 c
          - annihilationFormula x.1 c)]
    _ = 2 * (∑' c, (creationFormula x.1 c) ^ 2)
        + 2 * (∑' c, (annihilationFormula x.1 c) ^ 2) := by
        rw [tsum_mul_left, Summable.tsum_add hsum_creation
          hsum_annihilation]
        ring
    _ ≤ 2 * (∑' d, ((d 0 : ℝ) + 1) * (x.1 d) ^ 2)
        + 2 * (∑' d, (d 0 : ℝ) * (x.1 d) ^ 2) := by
        rw [hcreation_tsum]
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hannihilation_tsum_le
            (by norm_num))
    _ = ∑' c, (4 * (c 0 : ℝ) + 2) * (x.1 c) ^ 2 := by
        have h1 : Summable fun d =>
            ((d 0 : ℝ) + 1) * (x.1 d) ^ 2 := by
          have hx2 : Summable fun d =>
              (((d 0 : ℝ) + 1) * x.1 d) ^ 2 := by
            have h := (mem_fieldSquareDomain_iff.mp x.2).summable
              (by simp)
            refine h.congr fun d => ?_
            simp [Real.norm_eq_abs, sq_abs]
            rw [← abs_mul]
            exact sq_abs _
          refine Summable.of_nonneg_of_le
            (fun d => by
              have hd : (0 : ℝ) ≤ (d 0 : ℝ) := Nat.cast_nonneg _
              positivity)
            (fun d => ?_) hx2
          have hd : (0 : ℝ) ≤ (d 0 : ℝ) := Nat.cast_nonneg _
          rw [mul_pow]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          nlinarith
        have h2 : Summable fun d => (d 0 : ℝ) * (x.1 d) ^ 2 := by
          refine Summable.of_nonneg_of_le
            (fun d => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
            (fun d => ?_) h1
          have hd : (0 : ℝ) ≤ (d 0 : ℝ) := Nat.cast_nonneg _
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          linarith
        rw [← tsum_mul_left, ← tsum_mul_left,
          ← Summable.tsum_add (h1.mul_left 2) (h2.mul_left 2)]
        apply tsum_congr
        intro d
        ring

/-- Form relative bound: `φ²` is form-bounded against the
repulsive interacting Hamiltonian with explicit constants
`a = 8|g|/λ`, `b = 10|g|`. -/
theorem fieldHamiltonian_form_relative_bound
    {ω : ℕ → ℝ} {lam g : ℝ} (hω : ∀ i, 0 ≤ ω i)
    (hlam : 0 < lam) (x : (fieldHamiltonian ω lam g).domain) :
    |g| * ‖fieldOperator
        ⟨x.1, fieldSquareDomain_le_fieldDomain x.2.2⟩‖ ^ 2
      ≤ (|g| * 8 / lam)
          * inner ℝ x.1
              (interactingHamiltonian ω lam ⟨x.1, x.2.1⟩)
        + (|g| * 10) * ‖x.1‖ ^ 2 := by
  have htsum_le : ∑' c, (4 * (c 0 : ℝ) + 2) * (x.1 c) ^ 2
      ≤ (8 / lam) * ∑' c,
            interactingHamiltonianEnergy ω lam c * (x.1 c) ^ 2
        + 10 * ∑' c, (x.1 c) ^ 2 := by
    have hsum_energy : Summable fun c =>
        interactingHamiltonianEnergy ω lam c * (x.1 c) ^ 2 := by
      have h := lp.summable_inner (𝕜 := ℝ) x.1
        (interactingHamiltonian ω lam ⟨x.1, x.2.1⟩)
      refine h.congr fun c => ?_
      simp [interactingHamiltonian, diagonalOperator_apply_apply,
        sq]
      ring
    have hsum_sq : Summable fun c => (x.1 c) ^ 2 :=
      diagHilbert_summable_sq x.1
    have hsum_lhs : Summable fun c =>
        (4 * (c 0 : ℝ) + 2) * (x.1 c) ^ 2 := by
      refine Summable.of_nonneg_of_le
        (fun c => by
          have hc : (0 : ℝ) ≤ (c 0 : ℝ) := Nat.cast_nonneg _
          positivity)
        (fun c => ?_)
        (((hsum_energy.mul_left (8 / lam)).add
          (hsum_sq.mul_left 10)))
      have hc : (0 : ℝ) ≤ (c 0 : ℝ) := Nat.cast_nonneg _
      have hd_nonneg : 0 ≤ interactingHamiltonianEnergy ω lam c :=
        interactingHamiltonianEnergy_nonneg hω hlam.le c
      have hd_ge := interactingHamiltonianEnergy_ge_mode_zero
        hω hlam.le c
      have hcoef : 4 * (c 0 : ℝ) + 2
          ≤ (8 / lam) * interactingHamiltonianEnergy ω lam c
            + 10 := by
        by_cases hc2 : c 0 ≤ 2
        · have hc2' : (c 0 : ℝ) ≤ 2 := by exact_mod_cast hc2
          have hterm : 0 ≤ (8 / lam)
              * interactingHamiltonianEnergy ω lam c :=
            mul_nonneg (by positivity) hd_nonneg
          linarith
        · have hc3 : (3 : ℝ) ≤ (c 0 : ℝ) := by
            have : 3 ≤ c 0 := Nat.lt_of_not_le hc2
            exact_mod_cast this
          have hd_ge' : lam * (c 0 : ℝ)
              ≤ interactingHamiltonianEnergy ω lam c := by
            refine le_trans ?_ hd_ge
            apply mul_le_mul_of_nonneg_left _ hlam.le
            nlinarith
          have h1 : 8 * (c 0 : ℝ)
              ≤ (8 / lam)
                * interactingHamiltonianEnergy ω lam c := by
            calc 8 * (c 0 : ℝ)
                = (8 / lam) * (lam * (c 0 : ℝ)) := by
                  field_simp
              _ ≤ (8 / lam)
                  * interactingHamiltonianEnergy ω lam c :=
                  mul_le_mul_of_nonneg_left hd_ge' (by positivity)
          linarith
      calc (4 * (c 0 : ℝ) + 2) * (x.1 c) ^ 2
          ≤ ((8 / lam) * interactingHamiltonianEnergy ω lam c
              + 10) * (x.1 c) ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
        _ = (8 / lam)
              * (interactingHamiltonianEnergy ω lam c * (x.1 c) ^ 2)
            + 10 * (x.1 c) ^ 2 := by ring
    calc ∑' c, (4 * (c 0 : ℝ) + 2) * (x.1 c) ^ 2
        ≤ ∑' c, ((8 / lam)
              * (interactingHamiltonianEnergy ω lam c * (x.1 c) ^ 2)
            + 10 * (x.1 c) ^ 2) := by
          refine Summable.tsum_le_tsum (fun c => ?_) hsum_lhs
            (((hsum_energy.mul_left (8 / lam)).add
              (hsum_sq.mul_left 10)))
          have hc : (0 : ℝ) ≤ (c 0 : ℝ) := Nat.cast_nonneg _
          have hd_nonneg :
              0 ≤ interactingHamiltonianEnergy ω lam c :=
            interactingHamiltonianEnergy_nonneg hω hlam.le c
          have hd_ge := interactingHamiltonianEnergy_ge_mode_zero
            hω hlam.le c
          have hcoef : 4 * (c 0 : ℝ) + 2
              ≤ (8 / lam) * interactingHamiltonianEnergy ω lam c
                + 10 := by
            by_cases hc2 : c 0 ≤ 2
            · have hc2' : (c 0 : ℝ) ≤ 2 := by exact_mod_cast hc2
              have hterm : 0 ≤ (8 / lam)
                  * interactingHamiltonianEnergy ω lam c :=
                mul_nonneg (by positivity) hd_nonneg
              linarith
            · have hc3 : (3 : ℝ) ≤ (c 0 : ℝ) := by
                have : 3 ≤ c 0 := Nat.lt_of_not_le hc2
                exact_mod_cast this
              have hd_ge' : lam * (c 0 : ℝ)
                  ≤ interactingHamiltonianEnergy ω lam c := by
                refine le_trans ?_ hd_ge
                apply mul_le_mul_of_nonneg_left _ hlam.le
                nlinarith
              have h1 : 8 * (c 0 : ℝ)
                  ≤ (8 / lam)
                    * interactingHamiltonianEnergy ω lam c := by
                calc 8 * (c 0 : ℝ)
                    = (8 / lam) * (lam * (c 0 : ℝ)) := by
                      field_simp
                  _ ≤ (8 / lam)
                      * interactingHamiltonianEnergy ω lam c :=
                      mul_le_mul_of_nonneg_left hd_ge'
                        (by positivity)
              linarith
          calc (4 * (c 0 : ℝ) + 2) * (x.1 c) ^ 2
              ≤ ((8 / lam)
                    * interactingHamiltonianEnergy ω lam c + 10)
                  * (x.1 c) ^ 2 :=
                mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
            _ = (8 / lam)
                  * (interactingHamiltonianEnergy ω lam c
                      * (x.1 c) ^ 2)
                + 10 * (x.1 c) ^ 2 := by ring
      _ = (8 / lam) * ∑' c,
              interactingHamiltonianEnergy ω lam c * (x.1 c) ^ 2
          + 10 * ∑' c, (x.1 c) ^ 2 := by
          rw [Summable.tsum_add (hsum_energy.mul_left (8 / lam))
            (hsum_sq.mul_left 10), tsum_mul_left, tsum_mul_left]
  have hnorm_le := fieldOperator_norm_sq_le_tsum ⟨x.1, x.2.2⟩
  have hinner : inner ℝ x.1
        (interactingHamiltonian ω lam ⟨x.1, x.2.1⟩)
      = ∑' c, interactingHamiltonianEnergy ω lam c * (x.1 c) ^ 2 :=
    diagonalOperator_inner_self_eq_tsum _ _
  have hnorm : ‖x.1‖ ^ 2 = ∑' c, (x.1 c) ^ 2 :=
    diagHilbert_norm_sq_eq_tsum x.1
  calc |g| * ‖fieldOperator
          ⟨x.1, fieldSquareDomain_le_fieldDomain x.2.2⟩‖ ^ 2
      ≤ |g| * ∑' c, (4 * (c 0 : ℝ) + 2) * (x.1 c) ^ 2 :=
        mul_le_mul_of_nonneg_left hnorm_le (abs_nonneg g)
    _ ≤ |g| * ((8 / lam) * ∑' c,
              interactingHamiltonianEnergy ω lam c * (x.1 c) ^ 2
          + 10 * ∑' c, (x.1 c) ^ 2) :=
        mul_le_mul_of_nonneg_left htsum_le (abs_nonneg g)
    _ = (|g| * 8 / lam)
          * inner ℝ x.1
              (interactingHamiltonian ω lam ⟨x.1, x.2.1⟩)
        + (|g| * 10) * ‖x.1‖ ^ 2 := by
        rw [hinner, hnorm]
        ring

/-! ## Kills for the total Hamiltonian -/

/-- Kill: strong negative field coupling at unit frequency
with no density--density coupling makes the total form
unbounded below. No ground state, no gap persistence. -/
theorem fieldHamiltonian_strong_coupling_unbounded_below
    {g : ℝ} (hg : g < -1 / 2) (C : ℝ) :
    ∃ x : (fieldHamiltonian (fun _ => 1) 0 g).domain,
      inner ℝ x.1 (fieldHamiltonian (fun _ => 1) 0 g x) < C := by
  have hcoef : (0 : ℝ) < -(1 + 2 * g) := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((g - C) / (-(1 + 2 * g)))
  refine ⟨⟨lp.single 2 (Finsupp.single 0 n) 1,
    ⟨single_mem_diagonalDomain _ _ 1,
      single_mem_fieldSquareDomain _ 1⟩⟩, ?_⟩
  rw [fieldHamiltonian_inner_self]
  have hH : inner ℝ (lp.single 2 (Finsupp.single 0 n) (1 : ℝ))
        (interactingHamiltonian (fun _ => 1) 0
          ⟨lp.single 2 (Finsupp.single 0 n) 1,
            single_mem_diagonalDomain _ _ 1⟩)
      = (n : ℝ) := by
    rw [interactingHamiltonian_config_eigenvector]
    by_cases hn0 : n = 0
    · simp [hn0, interactingHamiltonianEnergy, occupationEnergy]
    · rw [interactingHamiltonianEnergy,
        occupationEnergy_single_mul (fun _ => 1) 0 n hn0]
      simp [inner_smul_right]
  have hphi := fieldOperator_single_norm_sq (Finsupp.single 0 n)
  simp only [Finsupp.single_eq_same] at hphi
  rw [hH, hphi]
  have hn' : (g - C) / (-(1 + 2 * g)) < (n : ℝ) := hn
  have h2 : g - C < (n : ℝ) * (-(1 + 2 * g)) := by
    rw [div_lt_iff₀ hcoef] at hn'
    linarith [hn']
  nlinarith

/-- Kill: for nonzero field coupling the vacuum is no
longer an eigenvector. -/
theorem fieldHamiltonian_vacuum_not_eigenvector
    (ω : ℕ → ℝ) (lam : ℝ) {g : ℝ} (hg : g ≠ 0) :
    ¬ ∃ e : ℝ,
      fieldHamiltonian ω lam g
          ⟨lp.single 2 (0 : ℕ →₀ ℕ) 1,
            ⟨single_mem_diagonalDomain _ 0 1,
              single_mem_fieldSquareDomain 0 1⟩⟩
        = e • lp.single 2 (0 : ℕ →₀ ℕ) 1 := by
  rintro ⟨e, he⟩
  have hcoord := congrArg
    (fun y : OccupationHilbert => y (Finsupp.single 0 2)) he
  rw [fieldHamiltonian_apply,
    interactingHamiltonian_vacuum_eigenvector,
    fieldSquareOperator_vacuum] at hcoord
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
    Pi.smul_apply, lp.single_apply, smul_eq_mul] at hcoord
  have hne1 : (0 : ℕ →₀ ℕ) ≠ Finsupp.single 0 2 := by
    intro h
    have h0 := congrFun (congrArg DFunLike.coe h) 0
    simp at h0
  simp [Pi.single_eq_of_ne hne1] at hcoord
  exact hg hcoord

theorem fieldHamiltonian_domain_ne_top (ω : ℕ → ℝ)
    (lam g : ℝ) :
    (fieldHamiltonian ω lam g).domain ≠ ⊤ := by
  intro htop
  apply fieldSquareDomain_ne_top
  apply eq_top_iff.mpr
  intro x _
  have hx : x ∈ (fieldHamiltonian ω lam g).domain := by
    rw [htop]; exact Submodule.mem_top
  exact hx.2

/-- Assembled: the one-mode field-polynomial Hamiltonian
is densely defined and symmetric on the intersection
domain, equals the interacting domain for repulsive
density--density coupling, obeys the explicit form
relative bound, keeps the gap form for `g ≥ 0`, and the
field square is the composite `φ ∘ φ` with CCR
`[a, a†] = 1` on its weighted domain. -/
theorem field_polynomial_interaction_seat
    {ω : ℕ → ℝ} {μ lam g : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : ∀ i, μ ≤ ω i) (hlam : 0 < lam) (hg : 0 ≤ g) :
    Dense ((fieldHamiltonian ω lam g).domain :
        Set OccupationHilbert)
    ∧ (fieldHamiltonian ω lam g).IsFormalAdjoint
        (fieldHamiltonian ω lam g)
    ∧ (fieldHamiltonian ω lam g).domain
        = (interactingHamiltonian ω lam).domain
    ∧ (∀ x : (fieldHamiltonian ω lam g).domain,
        μ * (‖x.1‖ ^ 2 - (x.1 0) ^ 2)
          ≤ inner ℝ x.1 (fieldHamiltonian ω lam g x))
    ∧ (∀ x : (fieldHamiltonian ω lam g).domain,
        |g| * ‖fieldOperator
            ⟨x.1, fieldSquareDomain_le_fieldDomain x.2.2⟩‖ ^ 2
          ≤ (|g| * 8 / lam)
              * inner ℝ x.1
                  (interactingHamiltonian ω lam ⟨x.1, x.2.1⟩)
            + (|g| * 10) * ‖x.1‖ ^ 2)
    ∧ (∀ x : fieldSquareDomain,
        fieldSquareOperator x
          = fieldOperator ⟨fieldOperator
              ⟨x.1, fieldSquareDomain_le_fieldDomain x.2⟩,
            fieldOperator_mem_fieldDomain x⟩)
    ∧ (∀ x : fieldSquareDomain,
        annihilationOperator
            ⟨creationOperator
                ⟨x.1, fieldSquareDomain_le_fieldDomain x.2⟩,
              creationOperator_mem_fieldDomain x⟩
          - creationOperator
              ⟨annihilationOperator
                  ⟨x.1, fieldSquareDomain_le_fieldDomain x.2⟩,
                annihilationOperator_mem_fieldDomain x⟩
          = x.1) :=
  ⟨fieldHamiltonian_domain_dense ω lam g,
    fieldHamiltonian_isFormalAdjoint ω lam g,
    fieldHamiltonian_domain_eq_interacting
      (fun i => le_trans hμ0 (hμ i)) hlam g,
    fun x => fieldHamiltonian_form_ge_gap hμ0 hμ hlam.le hg x,
    fun x => fieldHamiltonian_form_relative_bound
      (fun i => le_trans hμ0 (hμ i)) hlam x,
    fun x => fieldSquareOperator_eq_field_field x,
    fun x => field_ccr x⟩


end ThetLogos
