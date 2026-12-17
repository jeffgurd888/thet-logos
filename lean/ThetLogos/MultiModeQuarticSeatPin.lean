import ThetLogos.QuarticDensityFiniteSeatPin

/-!
# Multi-mode quartic finite seat pin
NO CLAIM, dials 1/4, moved 0. Zero sorry.

The multi-mode lift named as FRONTIER by
`QuarticDensityFiniteSeatPin` (one real mode against
Lebesgue measure), at the finite seat only: finitely many
modes, each taking values in a finite set `A ⊆ ℝ`, with
quartic self-interaction through the one-mode density
`quarticDensity (lam i) (x i) = exp (-lam i * (x i)⁴)` of
that file and a collective quartic cross coupling
`exp (-g * (∑ i, (x i)²)²)`.  All sums are finite sums
over the configuration finset `Fintype.piFinset (fun _ => A)`;
there is no integral and no limit anywhere in this file.
What is proved:

* **Positivity / normalization.** The weight is strictly
  positive, at most `1` for nonnegative couplings, and
  antitone (strictly, on configurations with some
  `x i ≠ 0`) in the cross coupling `g`.  The partition
  sum is strictly positive for nonempty `A`, strictly
  decreasing in `g` when `A` contains a nonzero value
  and there is at least one mode, the normalized weights
  are a probability distribution on configurations
  (each in `(0, 1]`, summing to `1`), and finite-sum
  expectations obey the usual bounds, monotonicity,
  linearity in the observable, and
  `E[F²] - E[F]² = E[(F - E[F])²] ≥ 0`.
* **Factorization at zero coupling.** At `g = 0` the
  weight is the product of the one-mode quartic
  densities, the partition sum factorizes as the product
  of the one-mode partition sums, the unnormalized moment
  of a product observable `∏ i, f i (x i)` factorizes as
  the product of the one-mode moments, and hence so does
  its expectation, as the product of the one-mode
  normalized moments.  In the two-mode sector (pure
  cross coupling `exp (-g x² y²)`) the cross moment
  factorizes at `g = 0`: `E[x² y²] = E[x²]²`.
* **Exact two-mode moments.** For modes taking values in
  `{1, 2}` the partition sum and the moments
  `∑∑ x² w`, `∑∑ x² y² w`, `∑∑ x⁴ w` are computed
  exactly as exponentials in `lam` and `g`, and the
  covariance numerator is exact:
  `Z * C - S² = 9 * (exp (-34 lam - 17 g)
  - exp (-34 lam - 8 g))`.
* **Deviation under coupling (kills).** For `g > 0` the
  covariance is strictly negative,
  `E[x² y²] < E[x²]²`; for `g < 0` it is strictly
  positive; for every `g ≠ 0` the cross moment does not
  factorize, and the coupled two-mode weight is not of
  the form `f x * h y` for any single-mode factors
  `f, h`.  The partition sum at `g > 0` is not the
  zero-coupling partition sum.  The one-mode variance
  `E[x⁴] - E[x²]²` is strictly positive at `{1, 2}` for
  every coupling, with exact numerator
  `9 * (a + b) * (b + d)` in the three distinct weights.

FENCE ON ITS FACE: finitely many modes, finite value
set, finite sums only.  NOT a measure on field
configurations, NOT `exp (-λ ∫ φ⁴)` against a Gaussian
field measure, no dynamics, no OS bundle, no continuum
limit, NOT continuum QFT / Yang--Mills / Clay.
FRONTIER: infinitely many modes, the continuum /
thermodynamic limit as the number of modes and the
value set grow, Lebesgue-measure multi-mode densities
on `ℝⁿ` and their exact moments, scaling limits, and
any field-theoretic lift.
-/

namespace ThetLogos

/-! ## The finite multi-mode system -/

/-- Finite multi-mode quartic weight: product of the
one-mode quartic densities of `QuarticDensityFiniteSeatPin`
times the collective quartic cross coupling
`exp (-g * (∑ i, (x i)²)²)`.  The diagonal part of the
square shifts each self-coupling by `g`; the off-diagonal
part is the cross coupling `2g (x i)² (x j)²`. -/
noncomputable def multiModeQuarticWeight {n : ℕ}
    (lam : Fin n → ℝ) (g : ℝ) (x : Fin n → ℝ) : ℝ :=
  (∏ i, quarticDensity (lam i) (x i))
    * Real.exp (-g * (∑ i, (x i) ^ 2) ^ 2)

/-- Partition sum over the finite configuration set
`A ^ n`. -/
noncomputable def multiModeQuarticPartition {n : ℕ}
    (A : Finset ℝ) (lam : Fin n → ℝ) (g : ℝ) : ℝ :=
  ∑ x ∈ Fintype.piFinset (fun _ : Fin n => A),
    multiModeQuarticWeight lam g x

/-- Normalized weight of one configuration. -/
noncomputable def multiModeQuarticProb {n : ℕ}
    (A : Finset ℝ) (lam : Fin n → ℝ) (g : ℝ)
    (x : Fin n → ℝ) : ℝ :=
  multiModeQuarticWeight lam g x
    / multiModeQuarticPartition A lam g

/-- Finite-sum expectation of an observable `F`. -/
noncomputable def multiModeQuarticExpect {n : ℕ}
    (A : Finset ℝ) (lam : Fin n → ℝ) (g : ℝ)
    (F : (Fin n → ℝ) → ℝ) : ℝ :=
  (∑ x ∈ Fintype.piFinset (fun _ : Fin n => A),
      F x * multiModeQuarticWeight lam g x)
    / multiModeQuarticPartition A lam g

theorem multiModeQuarticWeight_pos {n : ℕ}
    (lam : Fin n → ℝ) (g : ℝ) (x : Fin n → ℝ) :
    0 < multiModeQuarticWeight lam g x :=
  mul_pos
    (Finset.prod_pos fun _i _ => quarticDensity_pos _ _)
    (Real.exp_pos _)

theorem multiModeQuarticWeight_nonneg {n : ℕ}
    (lam : Fin n → ℝ) (g : ℝ) (x : Fin n → ℝ) :
    0 ≤ multiModeQuarticWeight lam g x :=
  (multiModeQuarticWeight_pos lam g x).le

theorem multiModeQuarticWeight_le_one {n : ℕ}
    {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {g : ℝ} (hg : 0 ≤ g) (x : Fin n → ℝ) :
    multiModeQuarticWeight lam g x ≤ 1 := by
  unfold multiModeQuarticWeight
  refine le_trans (mul_le_mul_of_nonneg_right (c := (1 : ℝ)) ?_
    (Real.exp_nonneg _)) ?_
  · exact Finset.prod_le_one₀
      (fun i _ => quarticDensity_nonneg _ _)
      (fun i _ => quarticDensity_le_one (hlam i) _)
  · rw [one_mul]
    apply Real.exp_le_one_iff.mpr
    have h : (0 : ℝ) ≤ g * (∑ i, (x i) ^ 2) ^ 2 :=
      mul_nonneg hg (sq_nonneg _)
    linarith

theorem multiModeQuarticWeight_zero_coupling {n : ℕ}
    (lam : Fin n → ℝ) (x : Fin n → ℝ) :
    multiModeQuarticWeight lam 0 x
      = ∏ i, quarticDensity (lam i) (x i) := by
  simp [multiModeQuarticWeight]

theorem multiModeQuarticWeight_antitone_coupling {n : ℕ}
    (lam : Fin n → ℝ) {g₁ g₂ : ℝ} (h : g₁ ≤ g₂)
    (x : Fin n → ℝ) :
    multiModeQuarticWeight lam g₂ x
      ≤ multiModeQuarticWeight lam g₁ x := by
  unfold multiModeQuarticWeight
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg
    fun i _ => quarticDensity_nonneg _ _)
  apply Real.exp_le_exp.mpr
  have hS : (0 : ℝ) ≤ (∑ i, (x i) ^ 2) ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right h hS]

theorem multiModeQuarticWeight_strictAnti_coupling {n : ℕ}
    (lam : Fin n → ℝ) {g₁ g₂ : ℝ} (h : g₁ < g₂)
    {x : Fin n → ℝ} (hx : (∑ i, (x i) ^ 2) ≠ 0) :
    multiModeQuarticWeight lam g₂ x
      < multiModeQuarticWeight lam g₁ x := by
  unfold multiModeQuarticWeight
  apply mul_lt_mul_of_pos_left _ (Finset.prod_pos
    fun i _ => quarticDensity_pos _ _)
  apply Real.exp_strictMono
  have hS : (0 : ℝ) < (∑ i, (x i) ^ 2) ^ 2 :=
    sq_pos_of_ne_zero hx
  nlinarith [mul_lt_mul_of_pos_right h hS]

/-! ## Partition sum: positivity, monotonicity -/

theorem multiModeQuarticPartition_nonneg {n : ℕ}
    (A : Finset ℝ) (lam : Fin n → ℝ) (g : ℝ) :
    0 ≤ multiModeQuarticPartition A lam g :=
  Finset.sum_nonneg fun x _ =>
    multiModeQuarticWeight_nonneg lam g x

theorem multiModeQuarticPartition_pos {n : ℕ}
    {A : Finset ℝ} (hA : A.Nonempty)
    (lam : Fin n → ℝ) (g : ℝ) :
    0 < multiModeQuarticPartition A lam g := by
  obtain ⟨a, ha⟩ := hA
  apply Finset.sum_pos'
  · intro x _
    exact multiModeQuarticWeight_nonneg lam g x
  · exact ⟨fun _ => a, by simp [Fintype.mem_piFinset, ha],
      multiModeQuarticWeight_pos lam g _⟩

theorem multiModeQuarticPartition_ne_zero {n : ℕ}
    {A : Finset ℝ} (hA : A.Nonempty)
    (lam : Fin n → ℝ) (g : ℝ) :
    multiModeQuarticPartition A lam g ≠ 0 :=
  (multiModeQuarticPartition_pos hA lam g).ne'

theorem multiModeQuarticPartition_antitone_coupling {n : ℕ}
    (A : Finset ℝ) (lam : Fin n → ℝ) {g₁ g₂ : ℝ}
    (h : g₁ ≤ g₂) :
    multiModeQuarticPartition A lam g₂
      ≤ multiModeQuarticPartition A lam g₁ :=
  Finset.sum_le_sum fun x _ =>
    multiModeQuarticWeight_antitone_coupling lam h x

/-- Strict decrease of the partition sum in the cross
coupling, when some value is nonzero and there is at
least one mode: the constant configuration at that value
already strictly decreases. -/
theorem multiModeQuarticPartition_strictAnti_coupling
    {n : ℕ} (hn : 0 < n) {A : Finset ℝ}
    {a : ℝ} (ha : a ∈ A) (ha0 : a ≠ 0)
    (lam : Fin n → ℝ) {g₁ g₂ : ℝ} (h : g₁ < g₂) :
    multiModeQuarticPartition A lam g₂
      < multiModeQuarticPartition A lam g₁ := by
  apply Finset.sum_lt_sum
  · intro x _
    exact multiModeQuarticWeight_antitone_coupling lam h.le x
  · refine ⟨fun _ => a, by simp [Fintype.mem_piFinset, ha], ?_⟩
    apply multiModeQuarticWeight_strictAnti_coupling lam h
    simp only [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
      (pow_ne_zero 2 ha0)

/-- Kill: at positive coupling the partition sum is not
the zero-coupling (factorized) partition sum. -/
theorem multiModeQuarticPartition_ne_zero_coupling
    {n : ℕ} (hn : 0 < n) {A : Finset ℝ}
    {a : ℝ} (ha : a ∈ A) (ha0 : a ≠ 0)
    (lam : Fin n → ℝ) {g : ℝ} (hg : 0 < g) :
    multiModeQuarticPartition A lam g
      ≠ multiModeQuarticPartition A lam 0 :=
  ne_of_lt (multiModeQuarticPartition_strictAnti_coupling
    hn ha ha0 lam hg)

/-! ## Normalization and finite-sum expectations -/

theorem multiModeQuarticProb_pos {n : ℕ}
    {A : Finset ℝ} (hA : A.Nonempty)
    (lam : Fin n → ℝ) (g : ℝ) (x : Fin n → ℝ) :
    0 < multiModeQuarticProb A lam g x :=
  div_pos (multiModeQuarticWeight_pos lam g x)
    (multiModeQuarticPartition_pos hA lam g)

theorem multiModeQuarticProb_le_one {n : ℕ}
    {A : Finset ℝ} (hA : A.Nonempty)
    (lam : Fin n → ℝ) (g : ℝ)
    {x : Fin n → ℝ}
    (hx : x ∈ Fintype.piFinset (fun _ : Fin n => A)) :
    multiModeQuarticProb A lam g x ≤ 1 := by
  rw [multiModeQuarticProb, div_le_one
    (multiModeQuarticPartition_pos hA lam g)]
  exact Finset.single_le_sum
    (fun y _ => multiModeQuarticWeight_nonneg lam g y) hx

theorem sum_multiModeQuarticProb_eq_one {n : ℕ}
    {A : Finset ℝ} (hA : A.Nonempty)
    (lam : Fin n → ℝ) (g : ℝ) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin n => A),
        multiModeQuarticProb A lam g x = 1 := by
  unfold multiModeQuarticProb
  rw [← Finset.sum_div]
  exact div_self
    (multiModeQuarticPartition_ne_zero hA lam g)

theorem multiModeQuarticExpect_const {n : ℕ}
    {A : Finset ℝ} (hA : A.Nonempty)
    (lam : Fin n → ℝ) (g : ℝ) (c : ℝ) :
    multiModeQuarticExpect A lam g (fun _ => c) = c := by
  unfold multiModeQuarticExpect
  dsimp only
  rw [← Finset.mul_sum, mul_comm c]
  exact mul_div_cancel_left₀ c
    (multiModeQuarticPartition_ne_zero hA lam g)

theorem multiModeQuarticExpect_mono {n : ℕ}
    {A : Finset ℝ} (hA : A.Nonempty)
    (lam : Fin n → ℝ) (g : ℝ)
    {F G : (Fin n → ℝ) → ℝ}
    (h : ∀ x ∈ Fintype.piFinset (fun _ : Fin n => A),
      F x ≤ G x) :
    multiModeQuarticExpect A lam g F
      ≤ multiModeQuarticExpect A lam g G := by
  unfold multiModeQuarticExpect
  apply div_le_div_of_nonneg_right _
    (multiModeQuarticPartition_pos hA lam g).le
  exact Finset.sum_le_sum fun x hx =>
    mul_le_mul_of_nonneg_right (h x hx)
      (multiModeQuarticWeight_nonneg lam g x)

theorem multiModeQuarticExpect_nonneg {n : ℕ}
    {A : Finset ℝ} (hA : A.Nonempty)
    (lam : Fin n → ℝ) (g : ℝ)
    {F : (Fin n → ℝ) → ℝ}
    (h : ∀ x ∈ Fintype.piFinset (fun _ : Fin n => A),
      0 ≤ F x) :
    0 ≤ multiModeQuarticExpect A lam g F := by
  have h0 := multiModeQuarticExpect_mono hA lam g
    (F := fun _ => (0 : ℝ)) (G := F) h
  rwa [multiModeQuarticExpect_const hA lam g 0] at h0

theorem multiModeQuarticExpect_le_const {n : ℕ}
    {A : Finset ℝ} (hA : A.Nonempty)
    (lam : Fin n → ℝ) (g : ℝ)
    {F : (Fin n → ℝ) → ℝ} {c : ℝ}
    (h : ∀ x ∈ Fintype.piFinset (fun _ : Fin n => A),
      F x ≤ c) :
    multiModeQuarticExpect A lam g F ≤ c := by
  have h0 := multiModeQuarticExpect_mono hA lam g
    (F := F) (G := fun _ => c) h
  rwa [multiModeQuarticExpect_const hA lam g c] at h0

theorem multiModeQuarticExpect_ge_const {n : ℕ}
    {A : Finset ℝ} (hA : A.Nonempty)
    (lam : Fin n → ℝ) (g : ℝ)
    {F : (Fin n → ℝ) → ℝ} {c : ℝ}
    (h : ∀ x ∈ Fintype.piFinset (fun _ : Fin n => A),
      c ≤ F x) :
    c ≤ multiModeQuarticExpect A lam g F := by
  have h0 := multiModeQuarticExpect_mono hA lam g
    (F := fun _ => c) (G := F) h
  rwa [multiModeQuarticExpect_const hA lam g c] at h0

theorem multiModeQuarticExpect_add {n : ℕ}
    (A : Finset ℝ) (lam : Fin n → ℝ) (g : ℝ)
    (F G : (Fin n → ℝ) → ℝ) :
    multiModeQuarticExpect A lam g (fun x => F x + G x)
      = multiModeQuarticExpect A lam g F
        + multiModeQuarticExpect A lam g G := by
  unfold multiModeQuarticExpect
  rw [← add_div]
  congr 1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem multiModeQuarticExpect_const_mul {n : ℕ}
    (A : Finset ℝ) (lam : Fin n → ℝ) (g : ℝ)
    (c : ℝ) (F : (Fin n → ℝ) → ℝ) :
    multiModeQuarticExpect A lam g (fun x => c * F x)
      = c * multiModeQuarticExpect A lam g F := by
  unfold multiModeQuarticExpect
  dsimp only
  rw [← mul_div_assoc]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Variance identity at the finite seat. -/
theorem multiModeQuarticExpect_variance {n : ℕ}
    {A : Finset ℝ} (hA : A.Nonempty)
    (lam : Fin n → ℝ) (g : ℝ) (F : (Fin n → ℝ) → ℝ) :
    multiModeQuarticExpect A lam g
        (fun x => (F x
          - multiModeQuarticExpect A lam g F) ^ 2)
      = multiModeQuarticExpect A lam g (fun x => F x ^ 2)
        - (multiModeQuarticExpect A lam g F) ^ 2 := by
  set Z := multiModeQuarticPartition A lam g with hZdef
  set S₁ := ∑ x ∈ Fintype.piFinset (fun _ : Fin n => A),
    F x * multiModeQuarticWeight lam g x with hS₁def
  set S₂ := ∑ x ∈ Fintype.piFinset (fun _ : Fin n => A),
    F x ^ 2 * multiModeQuarticWeight lam g x with hS₂def
  have hZ : Z ≠ 0 :=
    multiModeQuarticPartition_ne_zero hA lam g
  have hsum :
      (∑ x ∈ Fintype.piFinset (fun _ : Fin n => A),
          (F x - S₁ / Z) ^ 2
            * multiModeQuarticWeight lam g x)
        = S₂ - 2 * (S₁ / Z) * S₁ + (S₁ / Z) ^ 2 * Z := by
    have hcong :
        (∑ x ∈ Fintype.piFinset (fun _ : Fin n => A),
            (F x - S₁ / Z) ^ 2
              * multiModeQuarticWeight lam g x)
          = ∑ x ∈ Fintype.piFinset (fun _ : Fin n => A),
              (F x ^ 2 * multiModeQuarticWeight lam g x
                - (2 * (S₁ / Z))
                  * (F x * multiModeQuarticWeight lam g x)
                + (S₁ / Z) ^ 2
                  * multiModeQuarticWeight lam g x) :=
      Finset.sum_congr rfl fun x _ => by ring
    rw [hcong, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    rfl
  unfold multiModeQuarticExpect
  rw [← hZdef, ← hS₁def, ← hS₂def, hsum]
  field_simp
  ring

theorem multiModeQuarticExpect_sq_ge_sq_expect {n : ℕ}
    {A : Finset ℝ} (hA : A.Nonempty)
    (lam : Fin n → ℝ) (g : ℝ) (F : (Fin n → ℝ) → ℝ) :
    (multiModeQuarticExpect A lam g F) ^ 2
      ≤ multiModeQuarticExpect A lam g (fun x => F x ^ 2) := by
  have hnn := multiModeQuarticExpect_nonneg hA lam g
    (F := fun x => (F x
      - multiModeQuarticExpect A lam g F) ^ 2)
    (fun x _ => sq_nonneg _)
  rw [multiModeQuarticExpect_variance hA lam g F] at hnn
  linarith

/-! ## Factorization at zero coupling -/

theorem multiModeQuarticPartition_zero_coupling {n : ℕ}
    (A : Finset ℝ) (lam : Fin n → ℝ) :
    multiModeQuarticPartition A lam 0
      = ∏ i, ∑ a ∈ A, quarticDensity (lam i) a := by
  unfold multiModeQuarticPartition
  rw [← Finset.sum_prod_piFinset]
  exact Finset.sum_congr rfl fun x _ =>
    multiModeQuarticWeight_zero_coupling lam x

/-- Unnormalized moment of a product observable
factorizes at zero coupling. -/
theorem multiModeQuarticMoment_prod_zero_coupling {n : ℕ}
    (A : Finset ℝ) (lam : Fin n → ℝ)
    (f : Fin n → ℝ → ℝ) :
    (∑ x ∈ Fintype.piFinset (fun _ : Fin n => A),
        (∏ i, f i (x i))
          * multiModeQuarticWeight lam 0 x)
      = ∏ i, ∑ a ∈ A, f i a * quarticDensity (lam i) a := by
  rw [← Finset.sum_prod_piFinset]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [multiModeQuarticWeight_zero_coupling,
    Finset.prod_mul_distrib]

/-- Expectation of a product observable factorizes at
zero coupling, as the product of the one-mode normalized
moments. -/
theorem multiModeQuarticExpect_prod_zero_coupling {n : ℕ}
    (A : Finset ℝ) (lam : Fin n → ℝ)
    (f : Fin n → ℝ → ℝ) :
    multiModeQuarticExpect A lam 0
        (fun x => ∏ i, f i (x i))
      = ∏ i, (∑ a ∈ A, f i a * quarticDensity (lam i) a)
          / (∑ a ∈ A, quarticDensity (lam i) a) := by
  unfold multiModeQuarticExpect
  rw [multiModeQuarticMoment_prod_zero_coupling,
    multiModeQuarticPartition_zero_coupling,
    Finset.prod_div_distrib]

/-! ## The two-mode sector: pure cross coupling -/

/-- Two-mode quartic weight with pure cross coupling
`exp (-g x² y²)`. -/
noncomputable def twoModeQuarticWeight
    (lam g x y : ℝ) : ℝ :=
  quarticDensity lam x * quarticDensity lam y
    * Real.exp (-g * (x ^ 2 * y ^ 2))

/-- Two-mode partition sum over `A × A`. -/
noncomputable def twoModeQuarticPartition
    (A : Finset ℝ) (lam g : ℝ) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ A, twoModeQuarticWeight lam g x y

/-- Two-mode finite-sum expectation. -/
noncomputable def twoModeQuarticExpect
    (A : Finset ℝ) (lam g : ℝ) (F : ℝ → ℝ → ℝ) : ℝ :=
  (∑ x ∈ A, ∑ y ∈ A, F x y * twoModeQuarticWeight lam g x y)
    / twoModeQuarticPartition A lam g

theorem twoModeQuarticWeight_pos (lam g x y : ℝ) :
    0 < twoModeQuarticWeight lam g x y :=
  mul_pos (mul_pos (quarticDensity_pos _ _)
    (quarticDensity_pos _ _)) (Real.exp_pos _)

theorem twoModeQuarticWeight_nonneg (lam g x y : ℝ) :
    0 ≤ twoModeQuarticWeight lam g x y :=
  (twoModeQuarticWeight_pos lam g x y).le

theorem twoModeQuarticWeight_le_one {lam g : ℝ}
    (hlam : 0 ≤ lam) (hg : 0 ≤ g) (x y : ℝ) :
    twoModeQuarticWeight lam g x y ≤ 1 := by
  unfold twoModeQuarticWeight
  refine le_trans (mul_le_mul_of_nonneg_right (c := (1 : ℝ)) ?_
    (Real.exp_nonneg _)) ?_
  · refine le_trans (mul_le_mul_of_nonneg_right
      (quarticDensity_le_one hlam x)
      (quarticDensity_nonneg lam y)) ?_
    rw [one_mul]
    exact quarticDensity_le_one hlam y
  · rw [one_mul]
    apply Real.exp_le_one_iff.mpr
    have h : (0 : ℝ) ≤ g * (x ^ 2 * y ^ 2) :=
      mul_nonneg hg (mul_nonneg (sq_nonneg x) (sq_nonneg y))
    linarith

theorem twoModeQuarticWeight_zero_coupling
    (lam x y : ℝ) :
    twoModeQuarticWeight lam 0 x y
      = quarticDensity lam x * quarticDensity lam y := by
  simp [twoModeQuarticWeight]

theorem twoModeQuarticWeight_symm (lam g x y : ℝ) :
    twoModeQuarticWeight lam g x y
      = twoModeQuarticWeight lam g y x := by
  unfold twoModeQuarticWeight
  rw [mul_comm (x ^ 2) (y ^ 2)]
  ring

theorem twoModeQuarticWeight_antitone_coupling
    (lam : ℝ) {g₁ g₂ : ℝ} (h : g₁ ≤ g₂) (x y : ℝ) :
    twoModeQuarticWeight lam g₂ x y
      ≤ twoModeQuarticWeight lam g₁ x y := by
  unfold twoModeQuarticWeight
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg
    (quarticDensity_nonneg lam x)
    (quarticDensity_nonneg lam y))
  apply Real.exp_le_exp.mpr
  have hS : (0 : ℝ) ≤ x ^ 2 * y ^ 2 :=
    mul_nonneg (sq_nonneg x) (sq_nonneg y)
  nlinarith [mul_le_mul_of_nonneg_right h hS]

theorem twoModeQuarticWeight_strictAnti_coupling
    (lam : ℝ) {g₁ g₂ : ℝ} (h : g₁ < g₂)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    twoModeQuarticWeight lam g₂ x y
      < twoModeQuarticWeight lam g₁ x y := by
  unfold twoModeQuarticWeight
  apply mul_lt_mul_of_pos_left _ (mul_pos
    (quarticDensity_pos lam x) (quarticDensity_pos lam y))
  apply Real.exp_strictMono
  have hS : (0 : ℝ) < x ^ 2 * y ^ 2 :=
    mul_pos (sq_pos_of_ne_zero hx) (sq_pos_of_ne_zero hy)
  nlinarith [mul_lt_mul_of_pos_right h hS]

theorem twoModeQuarticPartition_nonneg
    (A : Finset ℝ) (lam g : ℝ) :
    0 ≤ twoModeQuarticPartition A lam g :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    twoModeQuarticWeight_nonneg lam g x y

theorem twoModeQuarticPartition_pos {A : Finset ℝ}
    (hA : A.Nonempty) (lam g : ℝ) :
    0 < twoModeQuarticPartition A lam g := by
  obtain ⟨a, ha⟩ := hA
  apply Finset.sum_pos'
  · intro x _
    exact Finset.sum_nonneg fun y _ =>
      twoModeQuarticWeight_nonneg lam g x y
  · refine ⟨a, ha, ?_⟩
    apply Finset.sum_pos'
    · intro y _
      exact twoModeQuarticWeight_nonneg lam g a y
    · exact ⟨a, ha, twoModeQuarticWeight_pos lam g a a⟩

theorem twoModeQuarticPartition_ne_zero {A : Finset ℝ}
    (hA : A.Nonempty) (lam g : ℝ) :
    twoModeQuarticPartition A lam g ≠ 0 :=
  (twoModeQuarticPartition_pos hA lam g).ne'

theorem twoModeQuarticPartition_antitone_coupling
    (A : Finset ℝ) (lam : ℝ) {g₁ g₂ : ℝ} (h : g₁ ≤ g₂) :
    twoModeQuarticPartition A lam g₂
      ≤ twoModeQuarticPartition A lam g₁ :=
  Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    twoModeQuarticWeight_antitone_coupling lam h x y

theorem twoModeQuarticPartition_strictAnti_coupling
    {A : Finset ℝ} {a : ℝ} (ha : a ∈ A) (ha0 : a ≠ 0)
    (lam : ℝ) {g₁ g₂ : ℝ} (h : g₁ < g₂) :
    twoModeQuarticPartition A lam g₂
      < twoModeQuarticPartition A lam g₁ := by
  apply Finset.sum_lt_sum
  · intro x _
    exact Finset.sum_le_sum fun y _ =>
      twoModeQuarticWeight_antitone_coupling lam h.le x y
  · refine ⟨a, ha, ?_⟩
    apply Finset.sum_lt_sum
    · intro y _
      exact twoModeQuarticWeight_antitone_coupling lam h.le a y
    · exact ⟨a, ha,
        twoModeQuarticWeight_strictAnti_coupling lam h ha0 ha0⟩

/-- Normalization: the two-mode normalized weights sum
to `1`. -/
theorem sum_twoModeQuarticWeight_div_partition_eq_one
    {A : Finset ℝ} (hA : A.Nonempty) (lam g : ℝ) :
    (∑ x ∈ A, ∑ y ∈ A,
        twoModeQuarticWeight lam g x y
          / twoModeQuarticPartition A lam g) = 1 := by
  simp_rw [← Finset.sum_div]
  exact div_self (twoModeQuarticPartition_ne_zero hA lam g)

theorem twoModeQuarticExpect_const {A : Finset ℝ}
    (hA : A.Nonempty) (lam g c : ℝ) :
    twoModeQuarticExpect A lam g (fun _ _ => c) = c := by
  unfold twoModeQuarticExpect
  dsimp only
  simp_rw [← Finset.mul_sum]
  rw [mul_comm c]
  exact mul_div_cancel_left₀ c
    (twoModeQuarticPartition_ne_zero hA lam g)

theorem twoModeQuarticExpect_mono {A : Finset ℝ}
    (hA : A.Nonempty) (lam g : ℝ) {F G : ℝ → ℝ → ℝ}
    (h : ∀ x ∈ A, ∀ y ∈ A, F x y ≤ G x y) :
    twoModeQuarticExpect A lam g F
      ≤ twoModeQuarticExpect A lam g G := by
  unfold twoModeQuarticExpect
  apply div_le_div_of_nonneg_right _
    (twoModeQuarticPartition_pos hA lam g).le
  exact Finset.sum_le_sum fun x hx =>
    Finset.sum_le_sum fun y hy =>
      mul_le_mul_of_nonneg_right (h x hx y hy)
        (twoModeQuarticWeight_nonneg lam g x y)

theorem twoModeQuarticExpect_nonneg {A : Finset ℝ}
    (hA : A.Nonempty) (lam g : ℝ) {F : ℝ → ℝ → ℝ}
    (h : ∀ x ∈ A, ∀ y ∈ A, 0 ≤ F x y) :
    0 ≤ twoModeQuarticExpect A lam g F := by
  have h0 := twoModeQuarticExpect_mono hA lam g
    (F := fun _ _ => (0 : ℝ)) (G := F) h
  rwa [twoModeQuarticExpect_const hA lam g 0] at h0

theorem twoModeQuarticExpect_le_const {A : Finset ℝ}
    (hA : A.Nonempty) (lam g : ℝ) {F : ℝ → ℝ → ℝ} {c : ℝ}
    (h : ∀ x ∈ A, ∀ y ∈ A, F x y ≤ c) :
    twoModeQuarticExpect A lam g F ≤ c := by
  have h0 := twoModeQuarticExpect_mono hA lam g
    (F := F) (G := fun _ _ => c) h
  rwa [twoModeQuarticExpect_const hA lam g c] at h0

theorem twoModeQuarticExpect_ge_const {A : Finset ℝ}
    (hA : A.Nonempty) (lam g : ℝ) {F : ℝ → ℝ → ℝ} {c : ℝ}
    (h : ∀ x ∈ A, ∀ y ∈ A, c ≤ F x y) :
    c ≤ twoModeQuarticExpect A lam g F := by
  have h0 := twoModeQuarticExpect_mono hA lam g
    (F := fun _ _ => c) (G := F) h
  rwa [twoModeQuarticExpect_const hA lam g c] at h0

/-! ## Two-mode factorization at zero coupling -/

theorem twoModeQuarticPartition_zero_coupling
    (A : Finset ℝ) (lam : ℝ) :
    twoModeQuarticPartition A lam 0
      = (∑ a ∈ A, quarticDensity lam a) ^ 2 := by
  unfold twoModeQuarticPartition
  rw [pow_two, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ =>
      twoModeQuarticWeight_zero_coupling lam x y

theorem twoModeQuarticMoment_prod_zero_coupling
    (A : Finset ℝ) (lam : ℝ) (F G : ℝ → ℝ) :
    (∑ x ∈ A, ∑ y ∈ A, (F x * G y)
        * twoModeQuarticWeight lam 0 x y)
      = (∑ x ∈ A, F x * quarticDensity lam x)
        * (∑ y ∈ A, G y * quarticDensity lam y) := by
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => by
      rw [twoModeQuarticWeight_zero_coupling]
      ring

theorem twoModeQuarticExpect_prod_zero_coupling
    (A : Finset ℝ) (lam : ℝ) (F G : ℝ → ℝ) :
    twoModeQuarticExpect A lam 0 (fun x y => F x * G y)
      = ((∑ x ∈ A, F x * quarticDensity lam x)
          / (∑ a ∈ A, quarticDensity lam a))
        * ((∑ y ∈ A, G y * quarticDensity lam y)
          / (∑ a ∈ A, quarticDensity lam a)) := by
  unfold twoModeQuarticExpect
  rw [twoModeQuarticMoment_prod_zero_coupling,
    twoModeQuarticPartition_zero_coupling, pow_two,
    div_mul_div_comm]

/-- Cross moment at zero coupling is the square of the
one-mode normalized second moment. -/
theorem twoModeQuarticExpect_cross_zero_coupling
    (A : Finset ℝ) (lam : ℝ) :
    twoModeQuarticExpect A lam 0 (fun x y => x ^ 2 * y ^ 2)
      = ((∑ a ∈ A, a ^ 2 * quarticDensity lam a)
          / (∑ a ∈ A, quarticDensity lam a)) ^ 2 := by
  rw [twoModeQuarticExpect_prod_zero_coupling A lam
    (fun a => a ^ 2) (fun a => a ^ 2), pow_two]

theorem twoModeQuarticExpect_sq_zero_coupling
    {A : Finset ℝ} (hA : A.Nonempty) (lam : ℝ) :
    twoModeQuarticExpect A lam 0 (fun x _ => x ^ 2)
      = (∑ a ∈ A, a ^ 2 * quarticDensity lam a)
          / (∑ a ∈ A, quarticDensity lam a) := by
  have hs : (0 : ℝ) < ∑ a ∈ A, quarticDensity lam a := by
    obtain ⟨a, ha⟩ := hA
    apply Finset.sum_pos'
    · intro b _
      exact quarticDensity_nonneg lam b
    · exact ⟨a, ha, quarticDensity_pos lam a⟩
  have h := twoModeQuarticExpect_prod_zero_coupling A lam
    (fun a => a ^ 2) (fun _ => (1 : ℝ))
  simp only [one_mul] at h
  rw [show (fun x _ : ℝ => x ^ 2)
      = fun x y => x ^ 2 * (1 : ℝ) from by
        funext x y; ring, h]
  field_simp

/-- Factorization of the cross moment at zero coupling:
`E[x² y²] = E[x²]²`. -/
theorem twoModeQuarticExpect_cross_eq_sq_zero_coupling
    {A : Finset ℝ} (hA : A.Nonempty) (lam : ℝ) :
    twoModeQuarticExpect A lam 0 (fun x y => x ^ 2 * y ^ 2)
      = (twoModeQuarticExpect A lam 0
          (fun x _ => x ^ 2)) ^ 2 := by
  rw [twoModeQuarticExpect_cross_zero_coupling,
    twoModeQuarticExpect_sq_zero_coupling hA]

/-! ## Exact two-mode system on `{1, 2}` -/

theorem twoModeQuarticWeight_one_one (lam g : ℝ) :
    twoModeQuarticWeight lam g 1 1
      = Real.exp (-2 * lam - g) := by
  unfold twoModeQuarticWeight quarticDensity
  norm_num only [one_pow, mul_one]
  simp only [← Real.exp_add]
  congr 1
  ring

theorem twoModeQuarticWeight_one_two (lam g : ℝ) :
    twoModeQuarticWeight lam g 1 2
      = Real.exp (-17 * lam - 4 * g) := by
  unfold twoModeQuarticWeight quarticDensity
  norm_num only [one_pow, mul_one]
  simp only [← Real.exp_add]
  congr 1
  ring

theorem twoModeQuarticWeight_two_one (lam g : ℝ) :
    twoModeQuarticWeight lam g 2 1
      = Real.exp (-17 * lam - 4 * g) := by
  rw [twoModeQuarticWeight_symm]
  exact twoModeQuarticWeight_one_two lam g

theorem twoModeQuarticWeight_two_two (lam g : ℝ) :
    twoModeQuarticWeight lam g 2 2
      = Real.exp (-32 * lam - 16 * g) := by
  unfold twoModeQuarticWeight quarticDensity
  norm_num only []
  simp only [← Real.exp_add]
  congr 1
  ring

theorem twoModeQuarticPartition_one_two (lam g : ℝ) :
    twoModeQuarticPartition {1, 2} lam g
      = Real.exp (-2 * lam - g)
        + 2 * Real.exp (-17 * lam - 4 * g)
        + Real.exp (-32 * lam - 16 * g) := by
  unfold twoModeQuarticPartition
  norm_num [Finset.sum_insert, Finset.sum_singleton,
    twoModeQuarticWeight_one_one,
    twoModeQuarticWeight_one_two,
    twoModeQuarticWeight_two_one,
    twoModeQuarticWeight_two_two]
  ring

theorem twoModeQuarticMoment_sq_one_two (lam g : ℝ) :
    (∑ x ∈ ({1, 2} : Finset ℝ), ∑ y ∈ ({1, 2} : Finset ℝ),
        x ^ 2 * twoModeQuarticWeight lam g x y)
      = Real.exp (-2 * lam - g)
        + 5 * Real.exp (-17 * lam - 4 * g)
        + 4 * Real.exp (-32 * lam - 16 * g) := by
  norm_num [Finset.sum_insert, Finset.sum_singleton,
    twoModeQuarticWeight_one_one,
    twoModeQuarticWeight_one_two,
    twoModeQuarticWeight_two_one,
    twoModeQuarticWeight_two_two]
  ring

theorem twoModeQuarticMoment_cross_one_two (lam g : ℝ) :
    (∑ x ∈ ({1, 2} : Finset ℝ), ∑ y ∈ ({1, 2} : Finset ℝ),
        (x ^ 2 * y ^ 2) * twoModeQuarticWeight lam g x y)
      = Real.exp (-2 * lam - g)
        + 8 * Real.exp (-17 * lam - 4 * g)
        + 16 * Real.exp (-32 * lam - 16 * g) := by
  norm_num [Finset.sum_insert, Finset.sum_singleton,
    twoModeQuarticWeight_one_one,
    twoModeQuarticWeight_one_two,
    twoModeQuarticWeight_two_one,
    twoModeQuarticWeight_two_two]
  ring

theorem twoModeQuarticMoment_four_one_two (lam g : ℝ) :
    (∑ x ∈ ({1, 2} : Finset ℝ), ∑ y ∈ ({1, 2} : Finset ℝ),
        x ^ 4 * twoModeQuarticWeight lam g x y)
      = Real.exp (-2 * lam - g)
        + 17 * Real.exp (-17 * lam - 4 * g)
        + 16 * Real.exp (-32 * lam - 16 * g) := by
  norm_num [Finset.sum_insert, Finset.sum_singleton,
    twoModeQuarticWeight_one_one,
    twoModeQuarticWeight_one_two,
    twoModeQuarticWeight_two_one,
    twoModeQuarticWeight_two_two]
  ring

/-- Exact covariance numerator on `{1, 2}`. -/
theorem twoModeQuartic_covariance_numerator_one_two
    (lam g : ℝ) :
    twoModeQuarticPartition {1, 2} lam g
        * (∑ x ∈ ({1, 2} : Finset ℝ),
            ∑ y ∈ ({1, 2} : Finset ℝ),
            (x ^ 2 * y ^ 2)
              * twoModeQuarticWeight lam g x y)
      - (∑ x ∈ ({1, 2} : Finset ℝ),
            ∑ y ∈ ({1, 2} : Finset ℝ),
            x ^ 2 * twoModeQuarticWeight lam g x y) ^ 2
      = 9 * (Real.exp (-34 * lam - 17 * g)
          - Real.exp (-34 * lam - 8 * g)) := by
  rw [twoModeQuarticPartition_one_two,
    twoModeQuarticMoment_cross_one_two,
    twoModeQuarticMoment_sq_one_two]
  have had : Real.exp (-2 * lam - g)
        * Real.exp (-32 * lam - 16 * g)
      = Real.exp (-34 * lam - 17 * g) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hb : (Real.exp (-17 * lam - 4 * g)) ^ 2
      = Real.exp (-34 * lam - 8 * g) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  linear_combination 9 * had - 9 * hb

theorem twoModeQuartic_covariance_numerator_neg_of_pos
    (lam : ℝ) {g : ℝ} (hg : 0 < g) :
    twoModeQuarticPartition {1, 2} lam g
        * (∑ x ∈ ({1, 2} : Finset ℝ),
            ∑ y ∈ ({1, 2} : Finset ℝ),
            (x ^ 2 * y ^ 2)
              * twoModeQuarticWeight lam g x y)
      - (∑ x ∈ ({1, 2} : Finset ℝ),
            ∑ y ∈ ({1, 2} : Finset ℝ),
            x ^ 2 * twoModeQuarticWeight lam g x y) ^ 2
      < 0 := by
  rw [twoModeQuartic_covariance_numerator_one_two]
  have h : Real.exp (-34 * lam - 17 * g)
      < Real.exp (-34 * lam - 8 * g) :=
    Real.exp_strictMono (by linarith)
  linarith

theorem twoModeQuartic_covariance_numerator_pos_of_neg
    (lam : ℝ) {g : ℝ} (hg : g < 0) :
    0 < twoModeQuarticPartition {1, 2} lam g
        * (∑ x ∈ ({1, 2} : Finset ℝ),
            ∑ y ∈ ({1, 2} : Finset ℝ),
            (x ^ 2 * y ^ 2)
              * twoModeQuarticWeight lam g x y)
      - (∑ x ∈ ({1, 2} : Finset ℝ),
            ∑ y ∈ ({1, 2} : Finset ℝ),
            x ^ 2 * twoModeQuarticWeight lam g x y) ^ 2 := by
  rw [twoModeQuartic_covariance_numerator_one_two]
  have h : Real.exp (-34 * lam - 8 * g)
      < Real.exp (-34 * lam - 17 * g) :=
    Real.exp_strictMono (by linarith)
  linarith

theorem twoModeQuartic_covariance_numerator_zero
    (lam : ℝ) :
    twoModeQuarticPartition {1, 2} lam 0
        * (∑ x ∈ ({1, 2} : Finset ℝ),
            ∑ y ∈ ({1, 2} : Finset ℝ),
            (x ^ 2 * y ^ 2)
              * twoModeQuarticWeight lam 0 x y)
      - (∑ x ∈ ({1, 2} : Finset ℝ),
            ∑ y ∈ ({1, 2} : Finset ℝ),
            x ^ 2 * twoModeQuarticWeight lam 0 x y) ^ 2
      = 0 := by
  rw [twoModeQuartic_covariance_numerator_one_two]
  norm_num

/-! ## Deviation under coupling: kills -/

private theorem twoModeQuarticExpect_cross_lt_aux
    (lam : ℝ) {g : ℝ}
    (hnum : twoModeQuarticPartition {1, 2} lam g
        * (∑ x ∈ ({1, 2} : Finset ℝ),
            ∑ y ∈ ({1, 2} : Finset ℝ),
            (x ^ 2 * y ^ 2)
              * twoModeQuarticWeight lam g x y)
      < (∑ x ∈ ({1, 2} : Finset ℝ),
            ∑ y ∈ ({1, 2} : Finset ℝ),
            x ^ 2 * twoModeQuarticWeight lam g x y) ^ 2) :
    twoModeQuarticExpect {1, 2} lam g (fun x y => x ^ 2 * y ^ 2)
      < (twoModeQuarticExpect {1, 2} lam g
          (fun x _ => x ^ 2)) ^ 2 := by
  have hZ : 0 < twoModeQuarticPartition {1, 2} lam g :=
    twoModeQuarticPartition_pos (by norm_num) lam g
  unfold twoModeQuarticExpect
  rw [div_pow, div_lt_div_iff₀ hZ (pow_pos hZ 2)]
  have hmul := mul_lt_mul_of_pos_right hnum hZ
  nlinarith [hmul]

private theorem twoModeQuarticExpect_cross_gt_aux
    (lam : ℝ) {g : ℝ}
    (hnum : (∑ x ∈ ({1, 2} : Finset ℝ),
            ∑ y ∈ ({1, 2} : Finset ℝ),
            x ^ 2 * twoModeQuarticWeight lam g x y) ^ 2
      < twoModeQuarticPartition {1, 2} lam g
        * (∑ x ∈ ({1, 2} : Finset ℝ),
            ∑ y ∈ ({1, 2} : Finset ℝ),
            (x ^ 2 * y ^ 2)
              * twoModeQuarticWeight lam g x y)) :
    (twoModeQuarticExpect {1, 2} lam g
        (fun x _ => x ^ 2)) ^ 2
      < twoModeQuarticExpect {1, 2} lam g
          (fun x y => x ^ 2 * y ^ 2) := by
  have hZ : 0 < twoModeQuarticPartition {1, 2} lam g :=
    twoModeQuarticPartition_pos (by norm_num) lam g
  unfold twoModeQuarticExpect
  rw [div_pow, div_lt_div_iff₀ (pow_pos hZ 2) hZ]
  have hmul := mul_lt_mul_of_pos_right hnum hZ
  nlinarith [hmul]

/-- Kill: at positive cross coupling the cross moment is
strictly below the factorized value -- negative
correlation of the squared modes. -/
theorem twoModeQuarticExpect_cross_lt_sq_of_pos
    (lam : ℝ) {g : ℝ} (hg : 0 < g) :
    twoModeQuarticExpect {1, 2} lam g (fun x y => x ^ 2 * y ^ 2)
      < (twoModeQuarticExpect {1, 2} lam g
          (fun x _ => x ^ 2)) ^ 2 :=
  twoModeQuarticExpect_cross_lt_aux lam
    (by have h :=
          twoModeQuartic_covariance_numerator_neg_of_pos
            lam hg
        linarith)

/-- Kill: at negative cross coupling the cross moment is
strictly above the factorized value. -/
theorem twoModeQuarticExpect_cross_gt_sq_of_neg
    (lam : ℝ) {g : ℝ} (hg : g < 0) :
    (twoModeQuarticExpect {1, 2} lam g
        (fun x _ => x ^ 2)) ^ 2
      < twoModeQuarticExpect {1, 2} lam g
          (fun x y => x ^ 2 * y ^ 2) :=
  twoModeQuarticExpect_cross_gt_aux lam
    (by have h :=
          twoModeQuartic_covariance_numerator_pos_of_neg
            lam hg
        linarith)

/-- Kill: for every nonzero coupling, no factorization of
the cross moment on `{1, 2}`. -/
theorem twoModeQuarticExpect_cross_ne_sq_of_ne_zero
    (lam : ℝ) {g : ℝ} (hg : g ≠ 0) :
    twoModeQuarticExpect {1, 2} lam g (fun x y => x ^ 2 * y ^ 2)
      ≠ (twoModeQuarticExpect {1, 2} lam g
          (fun x _ => x ^ 2)) ^ 2 := by
  rcases lt_trichotomy g 0 with h | h | h
  · exact ne_of_gt
      (twoModeQuarticExpect_cross_gt_sq_of_neg lam h)
  · exact absurd h hg
  · exact ne_of_lt
      (twoModeQuarticExpect_cross_lt_sq_of_pos lam h)

/-- Kill: for nonzero coupling the two-mode weight is not
a product of single-mode factors, for any factors. -/
theorem twoModeQuarticWeight_not_factorized
    (lam : ℝ) {g : ℝ} (hg : g ≠ 0) :
    ¬ ∃ f h : ℝ → ℝ, ∀ x y : ℝ,
        twoModeQuarticWeight lam g x y = f x * h y := by
  rintro ⟨f, h, hfh⟩
  have key : twoModeQuarticWeight lam g 1 1
        * twoModeQuarticWeight lam g 2 2
      = twoModeQuarticWeight lam g 1 2
        * twoModeQuarticWeight lam g 2 1 := by
    rw [hfh 1 1, hfh 2 2, hfh 1 2, hfh 2 1]
    ring
  rw [twoModeQuarticWeight_one_one,
    twoModeQuarticWeight_two_two,
    twoModeQuarticWeight_one_two,
    twoModeQuarticWeight_two_one,
    ← Real.exp_add, ← Real.exp_add] at key
  have hexp : -2 * lam - g + (-32 * lam - 16 * g)
      = -17 * lam - 4 * g + (-17 * lam - 4 * g) :=
    Real.exp_injective key
  apply hg
  linarith

/-- Exact variance numerator on `{1, 2}`. -/
theorem twoModeQuartic_variance_numerator_one_two
    (lam g : ℝ) :
    twoModeQuarticPartition {1, 2} lam g
        * (∑ x ∈ ({1, 2} : Finset ℝ),
            ∑ y ∈ ({1, 2} : Finset ℝ),
            x ^ 4 * twoModeQuarticWeight lam g x y)
      - (∑ x ∈ ({1, 2} : Finset ℝ),
            ∑ y ∈ ({1, 2} : Finset ℝ),
            x ^ 2 * twoModeQuarticWeight lam g x y) ^ 2
      = 9 * (Real.exp (-2 * lam - g)
            + Real.exp (-17 * lam - 4 * g))
          * (Real.exp (-17 * lam - 4 * g)
            + Real.exp (-32 * lam - 16 * g)) := by
  rw [twoModeQuarticPartition_one_two,
    twoModeQuarticMoment_four_one_two,
    twoModeQuarticMoment_sq_one_two]
  ring

/-- The squared mode has strictly positive variance on
`{1, 2}` at every coupling. -/
theorem twoModeQuarticExpect_variance_pos_one_two
    (lam g : ℝ) :
    (twoModeQuarticExpect {1, 2} lam g (fun x _ => x ^ 2)) ^ 2
      < twoModeQuarticExpect {1, 2} lam g (fun x _ => x ^ 4) := by
  have hZ : 0 < twoModeQuarticPartition {1, 2} lam g :=
    twoModeQuarticPartition_pos (by norm_num) lam g
  have hnum := twoModeQuartic_variance_numerator_one_two lam g
  have hpos : (0 : ℝ)
      < 9 * (Real.exp (-2 * lam - g)
            + Real.exp (-17 * lam - 4 * g))
          * (Real.exp (-17 * lam - 4 * g)
            + Real.exp (-32 * lam - 16 * g)) := by
    positivity
  unfold twoModeQuarticExpect
  rw [div_pow, div_lt_div_iff₀ (pow_pos hZ 2) hZ]
  have hlt : (∑ x ∈ ({1, 2} : Finset ℝ),
          ∑ y ∈ ({1, 2} : Finset ℝ),
          x ^ 2 * twoModeQuarticWeight lam g x y) ^ 2
      < twoModeQuarticPartition {1, 2} lam g
        * (∑ x ∈ ({1, 2} : Finset ℝ),
            ∑ y ∈ ({1, 2} : Finset ℝ),
            x ^ 4 * twoModeQuarticWeight lam g x y) := by
    linarith [hnum, hpos]
  have hmul := mul_lt_mul_of_pos_right hlt hZ
  nlinarith [hmul]

/-- Moment bounds on `{1, 2}` from the finite-sum
expectation bounds. -/
theorem twoModeQuarticExpect_sq_mem_Icc_one_two
    (lam g : ℝ) :
    twoModeQuarticExpect {1, 2} lam g (fun x _ => x ^ 2)
      ∈ Set.Icc 1 4 := by
  constructor
  · apply twoModeQuarticExpect_ge_const (by norm_num)
    intro x hx y _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> norm_num
  · apply twoModeQuarticExpect_le_const (by norm_num)
    intro x hx y _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> norm_num

theorem twoModeQuarticExpect_cross_mem_Icc_one_two
    (lam g : ℝ) :
    twoModeQuarticExpect {1, 2} lam g (fun x y => x ^ 2 * y ^ 2)
      ∈ Set.Icc 1 16 := by
  constructor
  · apply twoModeQuarticExpect_ge_const (by norm_num)
    intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      norm_num
  · apply twoModeQuarticExpect_le_const (by norm_num)
    intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      norm_num

/-- Assembled: finite multi-mode quartic system with
positive normalized weights, factorization of partition
sum and product-observable moments at zero coupling,
strict partition decrease and strict cross-moment
deviation under coupling, and the exact `{1, 2}`
two-mode covariance. -/
theorem multi_mode_quartic_seat {n : ℕ} (hn : 0 < n)
    {A : Finset ℝ} (hA : A.Nonempty)
    {a : ℝ} (ha : a ∈ A) (ha0 : a ≠ 0)
    (lam : Fin n → ℝ) (lam₂ g : ℝ) (hg : 0 < g) :
    0 < multiModeQuarticPartition A lam g
    ∧ (∑ x ∈ Fintype.piFinset (fun _ : Fin n => A),
          multiModeQuarticProb A lam g x) = 1
    ∧ multiModeQuarticPartition A lam 0
        = ∏ i, ∑ b ∈ A, quarticDensity (lam i) b
    ∧ multiModeQuarticPartition A lam g
        < multiModeQuarticPartition A lam 0
    ∧ twoModeQuarticExpect {1, 2} lam₂ 0
          (fun x y => x ^ 2 * y ^ 2)
        = (twoModeQuarticExpect {1, 2} lam₂ 0
            (fun x _ => x ^ 2)) ^ 2
    ∧ twoModeQuarticExpect {1, 2} lam₂ g
          (fun x y => x ^ 2 * y ^ 2)
        < (twoModeQuarticExpect {1, 2} lam₂ g
            (fun x _ => x ^ 2)) ^ 2
    ∧ ¬ ∃ f h : ℝ → ℝ, ∀ x y : ℝ,
          twoModeQuarticWeight lam₂ g x y = f x * h y :=
  ⟨multiModeQuarticPartition_pos hA lam g,
    sum_multiModeQuarticProb_eq_one hA lam g,
    multiModeQuarticPartition_zero_coupling A lam,
    multiModeQuarticPartition_strictAnti_coupling
      hn ha ha0 lam hg,
    twoModeQuarticExpect_cross_eq_sq_zero_coupling
      (by norm_num) lam₂,
    twoModeQuarticExpect_cross_lt_sq_of_pos lam₂ hg,
    twoModeQuarticWeight_not_factorized lam₂ hg.ne'⟩

end ThetLogos
