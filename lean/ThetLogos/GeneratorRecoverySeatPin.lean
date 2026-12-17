import ThetLogos.HamiltonianLogTransferSeatPin
import ThetLogos.SemigroupCore

/-!
# GeneratorRecoverySeatPin — `(1 - S_t)/t → H`, Yosida,
# at the diagonal/completed seat

Census at lane start: 21,729 strict / 1,029 modules.
NO CLAIM, dials 1/4, moved 0. Zero sorry.
Parent integration owns any census/root update.

`HamiltonianLogTransferSeatPin` seated `S = exp (-H)` and
`H = -log S` for diagonal `H = diagonalOperator a`, `a ≥ 0`,
on the completed real `ℓ²` space `DiagHilbert α`, with the
contraction semigroup `S_t = expNegTransferAt ha t ht`, and
named as FRONTIER "strong continuity / generator recovery
`(1 - S_t)/t → H` on the domain". This brick seats exactly
that, with the resolvent/Yosida family beside it, and fences
exactly where it stops:

* Strong continuity. `S_t x → x` as `t → 0⁺` for every `x`,
  and `S_t x → S_{t₀} x` as `t → t₀ ≥ 0`; packaged in the
  corpus `C0Semigroup` dialect as `transferSemigroup ha`,
  a contraction semigroup killing no nonzero vector at any
  time.
* Generator recovery. The difference quotient
  `Q_t = t⁻¹ • (1 - S_t)`, `t > 0`, is the bounded diagonal
  multiplier by `(1 - exp (-t aᵢ))/t ∈ [0, min aᵢ t⁻¹]`,
  positive and self-adjoint, with `‖Q_t x‖ ≤ ‖H x‖` on the
  domain, and `Q_t x → H x` as `t → 0⁺` for `x` in the
  maximal domain. In the `C0Semigroup` dialect the generator
  domain is *exactly* the maximal diagonal domain and the
  generator value is `-H x`: `HasGen x y ↔ x ∈ Dom ∧
  y = -H x`. The domain is recovered from the semigroup
  alone, as the set where the quotient has a limit at all.
* Resolvent and Yosida. For `λ > 0` the multiplier
  `R_λ` by `(λ + aᵢ)⁻¹` is the resolvent: `‖R_λ‖ ≤ λ⁻¹`,
  positive, self-adjoint, injective, range exactly `Dom`,
  `(λ + H) R_λ = 1` and `R_λ (λ + H) = 1` on `Dom`, the
  resolvent identity, and `ResolventSpec` for
  `transferSemigroup ha`. The Yosida approximant
  `Y_λ = λ • (1 - λ • R_λ)` is the multiplier by
  `λ aᵢ / (λ + aᵢ) ∈ [0, min aᵢ λ]`, positive,
  self-adjoint, `‖Y_λ x‖ ≤ ‖H x‖` on `Dom`,
  `λ • R_λ x → x` for every `x`, `Y_λ x → H x` on `Dom`
  (also read through the corpus `yosidaApprox`, whose value
  is `-Y_λ`), and the Yosida transfer multiplier
  `exp (-t λ aᵢ / (λ + aᵢ))` converges strongly to `S_t`.
* Kills at full volume. (i) **No limit off the domain**:
  if `x ∉ Dom` then `‖Q_t x‖ → ∞` as `t → 0⁺` and
  `‖Y_λ x‖ → ∞` as `λ → ∞`; neither quotient nor Yosida
  approximant has any limit there. The domain condition is
  necessary, not a technicality. (ii) **Vector-killing is
  exactly the kernel**: `S_t` and `R_λ` kill no nonzero
  vector at any admissible parameter; `Q_t` and `Y_λ` kill
  exactly the vectors supported on `{aᵢ = 0}`, i.e. the
  kernel of `H`, so they are injective iff every `aᵢ > 0`,
  and a single zero weight is killed by both. (iii) No
  bounded shadow and no operator-norm convergence when the
  weights are unbounded: no bounded `B` agrees with `H` on
  `Dom`, `Q_t` and `Y_λ` have no operator-norm limit, and
  `‖S_t - 1‖ ≥ 1/2` for every `t > 0` — strong continuity
  is not norm continuity. (iv) `λ > 0` is essential in the
  strong sense: at `λ = -aⱼ` there is no right inverse of
  `λ + H` at all. (v) The occupation seat: for `ω ≥ 0` all
  of the above holds for `completedHamiltonian ω`, whose
  vacuum is killed by `Q_t`/`Y_λ` (energy `0`) while every
  excited configuration is an eigenvector with the quotient
  / Yosida eigenvalue.

FENCE ON ITS FACE: the diagonal spectral seat on the
completed real `ℓ²` space only — generator recovery,
resolvent, and Yosida approximation for diagonal `H ≥ 0`.
No general Hille--Yosida / Lumer--Phillips generation off
this seat, no Stone theorem for a unitary group, no
spectral theorem for a non-diagonal self-adjoint operator,
no OS reconstruction, no represented field, no interacting
inhabitant, no represented-theory mass gap, NOT continuum
QFT/Yang--Mills/Clay. The Yosida transfer is seated as the
diagonal multiplier `exp (-t Y_λ)` coordinatewise; no
identification with the Banach-algebra exponential of the
bounded operator `Y_λ` is claimed.
FRONTIER: the same recovery off the diagonal seat (general
positive contraction semigroup / general self-adjoint
`H ≥ 0`), interacting Hamiltonian.
-/
open Filter Topology
open scoped LinearPMap ENNReal

namespace ThetLogos

/-! ## Scalar weights: quotient, resolvent, Yosida -/

/-- Difference-quotient weight `(1 - exp (-t a)) / t`. -/
noncomputable def quotientWeight (t a : ℝ) : ℝ :=
  (1 - Real.exp (-t * a)) / t

/-- Yosida weight `λ a / (λ + a)`. -/
noncomputable def yosidaWeight (lam a : ℝ) : ℝ :=
  lam * a / (lam + a)

theorem quotientWeight_nonneg {t a : ℝ} (ht : 0 < t)
    (ha : 0 ≤ a) : 0 ≤ quotientWeight t a := by
  unfold quotientWeight
  apply div_nonneg _ ht.le
  have h : Real.exp (-t * a) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have := mul_nonneg ht.le ha
    linarith
  linarith

theorem quotientWeight_le {t a : ℝ} (ht : 0 < t)
    (_ha : 0 ≤ a) : quotientWeight t a ≤ a := by
  unfold quotientWeight
  rw [div_le_iff₀ ht]
  have h : 1 - t * a ≤ Real.exp (-t * a) := by
    have h1 := Real.add_one_le_exp (-t * a)
    linarith
  nlinarith [mul_comm t a]

theorem quotientWeight_le_inv {t a : ℝ} (ht : 0 < t)
    (_ha : 0 ≤ a) : quotientWeight t a ≤ t⁻¹ := by
  unfold quotientWeight
  rw [div_le_iff₀ ht, inv_mul_cancel₀ ht.ne']
  have h : 0 < Real.exp (-t * a) := Real.exp_pos _
  linarith

theorem quotientWeight_pos_iff {t a : ℝ} (ht : 0 < t)
    (ha : 0 ≤ a) : 0 < quotientWeight t a ↔ 0 < a := by
  constructor
  · intro h
    rcases ha.eq_or_lt with rfl | hpos
    · simp [quotientWeight] at h
    · exact hpos
  · intro hpos
    unfold quotientWeight
    apply div_pos _ ht
    have h : Real.exp (-t * a) < 1 := by
      rw [Real.exp_lt_one_iff]
      have := mul_pos ht hpos
      linarith
    linarith

theorem quotientWeight_eq_zero_iff {t a : ℝ} (ht : 0 < t)
    (ha : 0 ≤ a) : quotientWeight t a = 0 ↔ a = 0 := by
  have h := quotientWeight_nonneg ht ha
  constructor
  · intro hz
    by_contra hne
    exact absurd hz (ne_of_gt
      ((quotientWeight_pos_iff ht ha).mpr
        (lt_of_le_of_ne ha (Ne.symm hne))))
  · intro rfl
    simp [quotientWeight]

/-- Scalar generator recovery: the quotient weight tends to
`a` as `t → 0⁺`. -/
theorem quotientWeight_tendsto (a : ℝ) :
    Tendsto (fun t : ℝ => quotientWeight t a)
      (𝓝[>] 0) (𝓝 a) := by
  have hderiv : HasDerivAt (fun t : ℝ => Real.exp (-t * a))
      (-a) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => -t * a) (-a) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const a)
    simpa using h1.exp
  have hslope := hderiv.tendsto_slope_zero
  have hslope' : Tendsto
      (fun t : ℝ => -(t⁻¹ * (Real.exp (-t * a) - 1)))
      (𝓝[>] 0) (𝓝 a) := by
    have h := hslope.neg.mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0)
        (t := ({0} : Set ℝ)ᶜ) fun t ht => ne_of_gt ht)
    simpa [smul_eq_mul] using h
  apply hslope'.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [quotientWeight]
  field_simp
  ring

theorem yosidaWeight_nonneg {lam a : ℝ} (hlam : 0 < lam)
    (ha : 0 ≤ a) : 0 ≤ yosidaWeight lam a := by
  unfold yosidaWeight
  exact div_nonneg (mul_nonneg hlam.le ha)
    (by linarith)

theorem yosidaWeight_le {lam a : ℝ} (hlam : 0 < lam)
    (ha : 0 ≤ a) : yosidaWeight lam a ≤ a := by
  unfold yosidaWeight
  rw [div_le_iff₀ (by linarith : (0:ℝ) < lam + a)]
  nlinarith [mul_nonneg ha ha, mul_comm lam a]

theorem yosidaWeight_le_lam {lam a : ℝ} (hlam : 0 < lam)
    (ha : 0 ≤ a) : yosidaWeight lam a ≤ lam := by
  unfold yosidaWeight
  rw [div_le_iff₀ (by linarith : (0:ℝ) < lam + a)]
  nlinarith [mul_nonneg hlam.le ha]

theorem yosidaWeight_pos_iff {lam a : ℝ} (hlam : 0 < lam)
    (ha : 0 ≤ a) : 0 < yosidaWeight lam a ↔ 0 < a := by
  constructor
  · intro h
    rcases ha.eq_or_lt with rfl | hpos
    · simp [yosidaWeight] at h
    · exact hpos
  · intro hpos
    unfold yosidaWeight
    exact div_pos (mul_pos hlam hpos) (by linarith)

theorem yosidaWeight_eq_zero_iff {lam a : ℝ} (hlam : 0 < lam)
    (ha : 0 ≤ a) : yosidaWeight lam a = 0 ↔ a = 0 := by
  constructor
  · intro hz
    by_contra hne
    exact absurd hz (ne_of_gt
      ((yosidaWeight_pos_iff hlam ha).mpr
        (lt_of_le_of_ne ha (Ne.symm hne))))
  · intro rfl
    simp [yosidaWeight]

/-- Scalar Yosida convergence: the Yosida weight tends to
`a` as `λ → ∞`. -/
theorem yosidaWeight_tendsto (a : ℝ) :
    Tendsto (fun lam : ℝ => yosidaWeight lam a)
      atTop (𝓝 a) := by
  have heq : ∀ᶠ lam : ℝ in atTop,
      yosidaWeight lam a = a - a ^ 2 / (lam + a) := by
    filter_upwards [eventually_gt_atTop (max 0 (-a))]
      with lam hlam
    have h1 : 0 < lam := lt_of_le_of_lt (le_max_left _ _) hlam
    have h2 : (0:ℝ) < lam + a := by
      have := lt_of_le_of_lt (le_max_right 0 (-a)) hlam
      linarith
    unfold yosidaWeight
    field_simp
    ring
  apply (tendsto_congr' heq).mpr
  have h : Tendsto (fun lam : ℝ => a ^ 2 / (lam + a))
      atTop (𝓝 0) := by
    apply Tendsto.div_atTop tendsto_const_nhds
    exact tendsto_atTop_add_const_right _ a tendsto_id
  simpa using tendsto_const_nhds.sub h

theorem resolventWeight_pos {lam a : ℝ} (hlam : 0 < lam)
    (ha : 0 ≤ a) : 0 < (lam + a)⁻¹ :=
  inv_pos.mpr (by linarith)

theorem resolventWeight_le_inv {lam a : ℝ} (hlam : 0 < lam)
    (ha : 0 ≤ a) : (lam + a)⁻¹ ≤ lam⁻¹ :=
  inv_anti₀ hlam (by linarith)

theorem lam_mul_resolventWeight_le_one {lam a : ℝ}
    (hlam : 0 < lam) (ha : 0 ≤ a) :
    lam * (lam + a)⁻¹ ≤ 1 := by
  rw [mul_inv_le_iff₀ (by linarith : (0:ℝ) < lam + a)]
  linarith

theorem lam_mul_resolventWeight_nonneg {lam a : ℝ}
    (hlam : 0 < lam) (ha : 0 ≤ a) :
    0 ≤ lam * (lam + a)⁻¹ :=
  mul_nonneg hlam.le (resolventWeight_pos hlam ha).le

/-- Scalar strong resolvent convergence `λ/(λ+a) → 1`. -/
theorem lam_mul_resolventWeight_tendsto (a : ℝ) :
    Tendsto (fun lam : ℝ => lam * (lam + a)⁻¹)
      atTop (𝓝 1) := by
  have heq : ∀ᶠ lam : ℝ in atTop,
      lam * (lam + a)⁻¹ = 1 - a / (lam + a) := by
    filter_upwards [eventually_gt_atTop (max 0 (-a))]
      with lam hlam
    have h2 : (0:ℝ) < lam + a := by
      have := lt_of_le_of_lt (le_max_right 0 (-a)) hlam
      linarith
    field_simp
    ring
  apply (tendsto_congr' heq).mpr
  have h : Tendsto (fun lam : ℝ => a / (lam + a))
      atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds
      (tendsto_atTop_add_const_right _ a tendsto_id)
  simpa using tendsto_const_nhds.sub h

/-! ## Coordinate domination on the completed space -/

/-- Coordinatewise domination bounds the `ℓ²` norm. -/
theorem diag_norm_le_of_coord_abs_le {α : Type*}
    {x y : DiagHilbert α}
    (h : ∀ i, |x i| ≤ |y i|) : ‖x‖ ≤ ‖y‖ := by
  have hsq : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [diagHilbert_norm_sq_eq_tsum,
      diagHilbert_norm_sq_eq_tsum]
    refine Summable.tsum_mono (diagHilbert_summable_sq x)
      (diagHilbert_summable_sq y) fun i => ?_
    rw [← sq_abs, ← sq_abs (y i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  have := abs_le_of_sq_le_sq hsq (norm_nonneg y)
  simpa using this

/-- A coordinate of a convergent family converges. -/
theorem diag_coord_tendsto {α β : Type*} {l : Filter β}
    {f : β → DiagHilbert α} {y : DiagHilbert α}
    (h : Tendsto f l (𝓝 y)) (i : α) :
    Tendsto (fun b => f b i) l (𝓝 (y i)) := by
  rw [tendsto_iff_dist_tendsto_zero] at h ⊢
  refine squeeze_zero (fun b => dist_nonneg) (fun b => ?_) h
  rw [dist_eq_norm, dist_eq_norm]
  have hcoord := lp.norm_apply_le_norm
    (p := (2 : ℝ≥0∞)) (by norm_num) (f b - y) i
  simp only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
    at hcoord
  rwa [Real.norm_eq_abs]

/-! ## Dominated strong convergence of multipliers

The two engines. Both are finite-support approximation:
uniform coordinate bounds make the tail uniformly small,
and finitely many coordinates converge outright. -/

/-- Bounded multipliers with weights bounded by `1` in
absolute value converge strongly when every weight
converges. -/
theorem diagMultiplier_tendsto_of_weights_tendsto
    {α β : Type*} {l : Filter β} [NeBot l]
    {w : β → α → ℝ} {w₀ : α → ℝ}
    {T : β → DiagHilbert α →L[ℝ] DiagHilbert α}
    {T₀ : DiagHilbert α →L[ℝ] DiagHilbert α}
    (hT : ∀ᶠ b in l, ∀ x i, T b x i = w b i * x i)
    (hT₀ : ∀ x i, T₀ x i = w₀ i * x i)
    (hw : ∀ᶠ b in l, ∀ i, |w b i| ≤ 1)
    (hw₀ : ∀ i, |w₀ i| ≤ 1)
    (hlim : ∀ i, Tendsto (fun b => w b i) l (𝓝 (w₀ i)))
    (x : DiagHilbert α) :
    Tendsto (fun b => T b x) l (𝓝 (T₀ x)) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htrunc : Tendsto
      (fun s : Finset α => ∑ i ∈ s, lp.single 2 i (x i))
      atTop (𝓝 x) :=
    lp.hasSum_single (p := (2 : ℝ≥0∞)) (by simp) x
  obtain ⟨s, hs⟩ := (Metric.tendsto_atTop.mp htrunc)
    (ε / 4) (by linarith)
  set y : DiagHilbert α := ∑ i ∈ s, lp.single 2 i (x i)
    with hy
  have hyx : ‖x - y‖ < ε / 4 := by
    have h := hs s le_rfl
    rwa [dist_eq_norm, norm_sub_rev] at h
  have hfin : Tendsto (fun b => T b y) l (𝓝 (T₀ y)) := by
    have hsum : ∀ᶠ b in l, T b y
        = ∑ i ∈ s, w b i • lp.single 2 i (x i) := by
      filter_upwards [hT] with b hb
      rw [hy, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      ext j
      by_cases hji : j = i
      · subst hji
        simp [hb]
      · simp [hb, lp.single_apply, hji]
    have hsum₀ : T₀ y
        = ∑ i ∈ s, w₀ i • lp.single 2 i (x i) := by
      rw [hy, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      ext j
      by_cases hji : j = i
      · subst hji
        simp [hT₀]
      · simp [hT₀, lp.single_apply, hji]
    rw [hsum₀]
    apply (tendsto_congr' hsum).mpr
    exact tendsto_finsetSum s fun i _ =>
      (hlim i).smul tendsto_const_nhds
  filter_upwards [(Metric.tendsto_nhds.mp hfin)
    (ε / 2) (by linarith), hT, hw] with b hb hbT hbw
  rw [dist_eq_norm] at hb ⊢
  have h1 : ‖T b (x - y)‖ ≤ ‖x - y‖ := by
    refine diag_norm_le_of_coord_abs_le fun i => ?_
    rw [hbT]
    simp only [lp.coeFn_sub, Pi.sub_apply]
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hbw i)
  have h2 : ‖T₀ (y - x)‖ ≤ ‖y - x‖ := by
    refine diag_norm_le_of_coord_abs_le fun i => ?_
    rw [hT₀]
    simp only [lp.coeFn_sub, Pi.sub_apply]
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hw₀ i)
  have hdecomp : T b x - T₀ x
      = T b (x - y) + (T b y - T₀ y) + T₀ (y - x) := by
    rw [map_sub, map_sub]
    abel
  calc ‖T b x - T₀ x‖
      ≤ ‖T b (x - y)‖ + ‖T b y - T₀ y‖
          + ‖T₀ (y - x)‖ := by
        rw [hdecomp]
        refine (norm_add_le (T b (x - y) + (T b y - T₀ y))
          (T₀ (y - x))).trans ?_
        exact add_le_add
          (norm_add_le (T b (x - y)) (T b y - T₀ y)) le_rfl
    _ < ε / 4 + ε / 2 + ε / 4 := by
        have hyx' : ‖y - x‖ < ε / 4 := by
          rw [norm_sub_rev]; exact hyx
        linarith [h1, h2, hb, hyx, hyx']
    _ = ε := by ring

/-- Multipliers whose weights are dominated by the
Hamiltonian weights `a` converge on the maximal domain to
`H x` when every weight converges to `aᵢ`. This is the
engine behind both `(1 - S_t)/t → H` and `Y_λ → H`. -/
theorem diagMultiplier_tendsto_hamiltonian_of_weights
    {α β : Type*} {l : Filter β} [NeBot l]
    {a : α → ℝ} {w : β → α → ℝ}
    {T : β → DiagHilbert α →L[ℝ] DiagHilbert α}
    (hT : ∀ᶠ b in l, ∀ x i, T b x i = w b i * x i)
    (hw : ∀ᶠ b in l, ∀ i, |w b i| ≤ a i)
    (hlim : ∀ i, Tendsto (fun b => w b i) l (𝓝 (a i)))
    (x : (diagonalOperator a).domain) :
    Tendsto (fun b => T b x.1) l
      (𝓝 (diagonalOperator a x)) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htrunc := diagonalOperator_truncation_tendsto a x
  obtain ⟨s, hs⟩ := (Metric.tendsto_atTop.mp htrunc)
    (ε / 4) (by linarith)
  set y : DiagHilbert α := ∑ i ∈ s, lp.single 2 i (x.1 i)
    with hy
  have hymem : y ∈ diagonalDomain a := by
    rw [hy]
    exact Submodule.sum_mem _ fun i _ =>
      single_mem_diagonalDomain a i _
  set yd : (diagonalOperator a).domain := ⟨y, hymem⟩
    with hyd
  have hHy : diagonalOperator a yd
      = ∑ i ∈ s, lp.single 2 i (a i * x.1 i) := by
    have h := diagonalOperator_finite_sum_single a x.1 s
    convert h using 2
  have hdist := hs s le_rfl
  rw [dist_eq_norm] at hdist
  have hnorm_prod : ‖(y, diagonalOperator a yd)
        - (x.1, diagonalOperator a x)‖ < ε / 4 := by
    have heq : (∑ i ∈ s, lp.single 2 i (x.1 i),
          ∑ i ∈ s, lp.single 2 i (a i * x.1 i))
        = (y, diagonalOperator a yd) := by
      rw [hHy]
    rwa [heq] at hdist
  have hprod : ‖y - x.1‖ < ε / 4
      ∧ ‖diagonalOperator a yd
          - diagonalOperator a x‖ < ε / 4 := by
    simpa [Prod.sub_def] using hnorm_prod
  have h1 : ‖diagonalOperator a yd
      - diagonalOperator a x‖ < ε / 4 := hprod.2
  have hfin : Tendsto (fun b => T b y) l
      (𝓝 (diagonalOperator a yd)) := by
    have hsum : ∀ᶠ b in l, T b y
        = ∑ i ∈ s, w b i • lp.single 2 i (x.1 i) := by
      filter_upwards [hT] with b hb
      rw [hy, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      ext j
      by_cases hji : j = i
      · subst hji
        simp [hb]
      · simp [hb, lp.single_apply, hji]
    rw [hHy]
    apply (tendsto_congr' hsum).mpr
    have heq : (∑ i ∈ s, lp.single 2 i (a i * x.1 i))
        = ∑ i ∈ s, a i • lp.single 2 i (x.1 i) := by
      apply Finset.sum_congr rfl
      intro i _
      ext j
      by_cases hji : j = i
      · subst hji
        simp
      · simp [lp.single_apply, hji]
    rw [heq]
    exact tendsto_finsetSum s fun i _ =>
      (hlim i).smul tendsto_const_nhds
  filter_upwards [(Metric.tendsto_nhds.mp hfin)
    (ε / 2) (by linarith), hT, hw] with b hb hbT hbw
  rw [dist_eq_norm] at hb ⊢
  have hdiff_mem : x.1 - y ∈ diagonalDomain a :=
    Submodule.sub_mem _ x.2 hymem
  have hHdiff : diagonalOperator a ⟨x.1 - y, hdiff_mem⟩
      = diagonalOperator a x
        - diagonalOperator a yd := by
    have hsub : (⟨x.1 - y, hdiff_mem⟩ :
        (diagonalOperator a).domain) = x - yd := by
      ext
      rfl
    rw [hsub]
    ext i
    simp [diagonalOperator_apply_apply]
    ring
  have hbound : ‖T b (x.1 - y)‖
      ≤ ‖diagonalOperator a x
          - diagonalOperator a yd‖ := by
    rw [← hHdiff]
    refine diag_norm_le_of_coord_abs_le fun i => ?_
    rw [hbT, diagonalOperator_apply_apply]
    simp only [lp.coeFn_sub, Pi.sub_apply]
    rw [abs_mul, abs_mul,
      abs_of_nonneg ((abs_nonneg _).trans (hbw i))]
    exact mul_le_mul_of_nonneg_right (hbw i)
      (abs_nonneg _)
  have hdecomp : T b x.1 - diagonalOperator a x
      = T b (x.1 - y) + (T b y - diagonalOperator a yd)
        + (diagonalOperator a yd
          - diagonalOperator a x) := by
    rw [map_sub]
    abel
  calc ‖T b x.1 - diagonalOperator a x‖
      ≤ ‖T b (x.1 - y)‖
          + ‖T b y - diagonalOperator a yd‖
          + ‖diagonalOperator a yd
              - diagonalOperator a x‖ := by
        rw [hdecomp]
        refine (norm_add_le (T b (x.1 - y)
            + (T b y - diagonalOperator a yd))
          (diagonalOperator a yd
            - diagonalOperator a x)).trans ?_
        exact add_le_add (norm_add_le (T b (x.1 - y))
          (T b y - diagonalOperator a yd)) le_rfl
    _ < ε / 4 + ε / 2 + ε / 4 := by
        have hrev : ‖diagonalOperator a x
            - diagonalOperator a yd‖ < ε / 4 := by
          rw [norm_sub_rev]; exact h1
        linarith [hbound, hb, h1, hrev]
    _ = ε := by ring



/-! ## The quotient operator and the transfer semigroup

Operators are totalized (`0` off their parameter range) so
that filter statements about `t → 0⁺` and `λ → ∞` typecheck
without dependent proofs; every fact is stated at admissible
parameters. -/

/-- The difference quotient `Q_t = (1 - S_t)/t`, `t > 0`, as
the bounded diagonal multiplier by `quotientWeight t aᵢ`. -/
noncomputable def quotientOperator {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) (t : ℝ) :
    DiagHilbert α →L[ℝ] DiagHilbert α :=
  if ht : 0 < t then
    diagBoundedMultiplier (inv_nonneg.mpr ht.le)
      (m := fun i => quotientWeight t (a i))
      (fun i => by
        rw [abs_of_nonneg (quotientWeight_nonneg ht (ha i))]
        exact quotientWeight_le_inv ht (ha i))
  else 0

theorem quotientOperator_apply_apply {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) {t : ℝ} (ht : 0 < t)
    (x : DiagHilbert α) (i : α) :
    quotientOperator ha t x i
      = quotientWeight t (a i) * x i := by
  simp [quotientOperator, ht,
    diagBoundedMultiplier_apply_apply]

theorem quotientOperator_opNorm_le {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) {t : ℝ} (ht : 0 < t) :
    ‖quotientOperator ha t‖ ≤ t⁻¹ := by
  rw [quotientOperator, dite_eq_left ht]
  exact diagBoundedMultiplier_opNorm_le _ _

theorem quotientOperator_norm_apply_le {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) {t : ℝ} (ht : 0 < t)
    (x : DiagHilbert α) :
    ‖quotientOperator ha t x‖ ≤ t⁻¹ * ‖x‖ :=
  (quotientOperator ha t).le_opNorm x
    |>.trans (mul_le_mul_of_nonneg_right
      (quotientOperator_opNorm_le ha ht) (norm_nonneg x))

theorem quotientOperator_isSelfAdjoint {α : Type*}
    [DecidableEq α] {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) {t : ℝ} (ht : 0 < t) :
    IsSelfAdjoint (quotientOperator ha t) := by
  rw [quotientOperator, dite_eq_left ht]
  exact diagBoundedMultiplier_isSelfAdjoint _ _

theorem quotientOperator_inner_self_eq_tsum {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {t : ℝ} (ht : 0 < t)
    (x : DiagHilbert α) :
    inner ℝ x (quotientOperator ha t x)
      = ∑' i, quotientWeight t (a i) * (x i) ^ 2 := by
  rw [quotientOperator, dite_eq_left ht]
  exact diagBoundedMultiplier_inner_self_eq_tsum _ _ x

theorem quotientOperator_inner_self_nonneg {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {t : ℝ} (ht : 0 < t)
    (x : DiagHilbert α) :
    0 ≤ inner ℝ x (quotientOperator ha t x) := by
  rw [quotientOperator_inner_self_eq_tsum ha ht x]
  exact tsum_nonneg fun i => mul_nonneg
    (quotientWeight_nonneg ht (ha i)) (sq_nonneg _)

theorem quotientOperator_single {α : Type*} [DecidableEq α]
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {t : ℝ} (ht : 0 < t)
    (i : α) (c : ℝ) :
    quotientOperator ha t (lp.single 2 i c)
      = quotientWeight t (a i) • lp.single 2 i c := by
  rw [quotientOperator, dite_eq_left ht]
  exact diagBoundedMultiplier_single _ _ i c

/-- On the domain the quotient is dominated by `H` itself,
uniformly in `t`: `‖Q_t x‖ ≤ ‖H x‖`. -/
theorem quotientOperator_norm_le_hamiltonian {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {t : ℝ} (ht : 0 < t)
    (x : (diagonalOperator a).domain) :
    ‖quotientOperator ha t x.1‖
      ≤ ‖diagonalOperator a x‖ := by
  refine diag_norm_le_of_coord_abs_le fun i => ?_
  rw [quotientOperator_apply_apply ha ht,
    diagonalOperator_apply_apply, abs_mul, abs_mul,
    abs_of_nonneg (quotientWeight_nonneg ht (ha i)),
    abs_of_nonneg (ha i)]
  exact mul_le_mul_of_nonneg_right
    (quotientWeight_le ht (ha i)) (abs_nonneg _)

/-- A bounded diagonal multiplier preserves the maximal
domain. -/
theorem diagBoundedMultiplier_mem_diagonalDomain {α : Type*}
    {a m : α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ i, |m i| ≤ C) {x : DiagHilbert α}
    (hx : x ∈ diagonalDomain a) :
    diagBoundedMultiplier hC hm x ∈ diagonalDomain a := by
  rw [mem_diagonalDomain_iff] at hx ⊢
  refine Memℓp.mono' (hx.const_mul C) fun i => ?_
  rw [diagBoundedMultiplier_apply_apply, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg hC]
  calc |a i| * (|m i| * |x i|)
      = |m i| * (|a i| * |x i|) := by ring
    _ ≤ C * (|a i| * |x i|) :=
        mul_le_mul_of_nonneg_right (hm i)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = C * |a i * x i| := by rw [abs_mul]

theorem quotientOperator_mem_diagonalDomain {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {t : ℝ} (ht : 0 < t)
    {x : DiagHilbert α} (hx : x ∈ diagonalDomain a) :
    quotientOperator ha t x ∈ diagonalDomain a := by
  rw [quotientOperator, dite_eq_left ht]
  exact diagBoundedMultiplier_mem_diagonalDomain _ _ hx

theorem quotientOperator_commutes_hamiltonian {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {t : ℝ} (ht : 0 < t)
    (x : (diagonalOperator a).domain) :
    quotientOperator ha t (diagonalOperator a x)
      = diagonalOperator a
          ⟨quotientOperator ha t x.1,
            quotientOperator_mem_diagonalDomain ha ht x.2⟩ := by
  ext i
  simp [quotientOperator_apply_apply ha ht,
    diagonalOperator_apply_apply]
  ring

/-- The kernel of `Q_t` is exactly the kernel of `H`:
vectors supported on the zero weights. -/
theorem quotientOperator_eq_zero_iff {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) {t : ℝ} (ht : 0 < t)
    {x : DiagHilbert α} :
    quotientOperator ha t x = 0
      ↔ ∀ i, a i * x i = 0 := by
  constructor
  · intro h i
    have hi := congrArg (fun y : DiagHilbert α => y i) h
    simp only [quotientOperator_apply_apply ha ht,
      lp.coeFn_zero, Pi.zero_apply] at hi
    rcases mul_eq_zero.mp hi with hq | hx
    · rw [(quotientWeight_eq_zero_iff ht (ha i)).mp hq]
      simp
    · simp [hx]
  · intro h
    ext i
    rw [quotientOperator_apply_apply ha ht]
    simp only [lp.coeFn_zero, Pi.zero_apply]
    rcases mul_eq_zero.mp (h i) with hai | hxi
    · rw [(quotientWeight_eq_zero_iff ht (ha i)).mpr hai]
      simp
    · simp [hxi]

theorem quotientOperator_eq_zero_iff_hamiltonian
    {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) {t : ℝ} (ht : 0 < t)
    (x : (diagonalOperator a).domain) :
    quotientOperator ha t x.1 = 0
      ↔ diagonalOperator a x = 0 := by
  rw [quotientOperator_eq_zero_iff ha ht]
  constructor
  · intro h
    ext i
    simp [diagonalOperator_apply_apply, h i]
  · intro h i
    have hi := congrArg (fun y : DiagHilbert α => y i) h
    simpa [diagonalOperator_apply_apply] using hi

/-- `Q_t` is injective iff every weight is positive. -/
theorem quotientOperator_injective_iff {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {t : ℝ} (ht : 0 < t) :
    Function.Injective (quotientOperator ha t)
      ↔ ∀ i, 0 < a i := by
  classical
  constructor
  · intro hinj i
    by_contra hi
    have hai : a i = 0 :=
      le_antisymm (le_of_not_gt hi) (ha i)
    have hkill : quotientOperator ha t (lp.single 2 i 1)
        = quotientOperator ha t 0 := by
      rw [quotientOperator_single ha ht, hai]
      simp [quotientWeight]
    have h := hinj hkill
    have hi2 := congrArg (fun y : DiagHilbert α => y i) h
    simp at hi2
  · intro hpos x y hxy
    have h : quotientOperator ha t (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hcoord := (quotientOperator_eq_zero_iff ha ht).mp h
    ext i
    have hi := hcoord i
    simp only [lp.coeFn_sub, Pi.sub_apply] at hi
    have : x i - y i = 0 :=
      (mul_eq_zero.mp hi).resolve_left (ne_of_gt (hpos i))
    simp [sub_eq_zero.mp this]

/-- The transfer `S_t`, totalized off `t ≥ 0`. -/
noncomputable def transferOperator {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) (t : ℝ) :
    DiagHilbert α →L[ℝ] DiagHilbert α :=
  if ht : 0 ≤ t then expNegTransferAt ha t ht else 1

theorem transferOperator_apply_apply {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) {t : ℝ} (ht : 0 ≤ t)
    (x : DiagHilbert α) (i : α) :
    transferOperator ha t x i
      = Real.exp (-t * a i) * x i := by
  simp [transferOperator, ht, expNegTransferAt_apply_apply]

theorem transferOperator_of_nonneg {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) {t : ℝ} (ht : 0 ≤ t) :
    transferOperator ha t = expNegTransferAt ha t ht := by
  rw [transferOperator, dite_eq_left ht]

theorem transferOperator_zero {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) : transferOperator ha 0 = 1 := by
  rw [transferOperator_of_nonneg ha le_rfl,
    expNegTransferAt_zero]

theorem transferOperator_add {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) :
    transferOperator ha (s + t)
      = (transferOperator ha s).comp
          (transferOperator ha t) := by
  rw [transferOperator_of_nonneg ha (add_nonneg hs ht),
    transferOperator_of_nonneg ha hs,
    transferOperator_of_nonneg ha ht,
    expNegTransferAt_add ha hs ht]

theorem transferOperator_norm_apply_le {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {t : ℝ} (ht : 0 ≤ t)
    (x : DiagHilbert α) :
    ‖transferOperator ha t x‖ ≤ ‖x‖ := by
  rw [transferOperator_of_nonneg ha ht]
  exact expNegTransferAt_norm_apply_le ha t ht x

/-- `S_t` kills no nonzero vector, at any `t ≥ 0`. -/
theorem transferOperator_eq_zero_iff {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) {t : ℝ} (ht : 0 ≤ t)
    {x : DiagHilbert α} :
    transferOperator ha t x = 0 ↔ x = 0 := by
  rw [transferOperator_of_nonneg ha ht]
  exact expNegTransferAt_eq_zero_iff ha t ht

theorem transferOperator_injective {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) {t : ℝ} (ht : 0 ≤ t) :
    Function.Injective (transferOperator ha t) := by
  intro x y hxy
  have h : transferOperator ha t (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  exact sub_eq_zero.mp
    ((transferOperator_eq_zero_iff ha ht).mp h)

/-- Strong continuity of the transfer at every `t₀ ≥ 0`. -/
theorem transferOperator_tendsto {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (x : DiagHilbert α) :
    Tendsto (fun t => transferOperator ha t x)
      (𝓝[Set.Ici 0] t₀)
      (𝓝 (transferOperator ha t₀ x)) := by
  haveI : NeBot (𝓝[Set.Ici 0] t₀) :=
    nhdsWithin_Ici_neBot ht₀
  refine diagMultiplier_tendsto_of_weights_tendsto
    (w := fun t i => Real.exp (-t * a i))
    (w₀ := fun i => Real.exp (-t₀ * a i)) ?_ ?_ ?_ ?_ ?_ x
  · exact eventually_nhdsWithin_of_forall fun t ht =>
      fun y i => transferOperator_apply_apply ha ht y i
  · intro y i
    exact transferOperator_apply_apply ha ht₀ y i
  · refine eventually_nhdsWithin_of_forall fun t ht i => ?_
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.mpr
    have := mul_nonneg ht (ha i)
    linarith
  · intro i
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.mpr
    have := mul_nonneg ht₀ (ha i)
    linarith
  · intro i
    have hcont : Continuous
        (fun t : ℝ => Real.exp (-t * a i)) := by
      fun_prop
    exact (hcont.tendsto t₀).mono_left nhdsWithin_le_nhds

theorem transferOperator_tendsto_zero {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) (x : DiagHilbert α) :
    Tendsto (fun t => transferOperator ha t x)
      (𝓝[>] 0) (𝓝 x) := by
  have h := transferOperator_tendsto ha le_rfl x
  rw [transferOperator_zero] at h
  simp only [one_apply_eq_self] at h
  exact h.mono_left
    (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)

/-- The transfer as a `C0Semigroup` in the corpus dialect:
strongly continuous contraction semigroup with
`S_{s+t} = S_s ∘ S_t`. -/
noncomputable def transferSemigroup {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) : C0Semigroup (DiagHilbert α) where
  toFun := transferOperator ha
  map_zero := transferOperator_zero ha
  map_add := fun _s _t hs ht => transferOperator_add ha hs ht
  strongly_continuous := fun x _t₀ ht₀ =>
    transferOperator_tendsto ha ht₀ x

theorem transferSemigroup_toFun {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) (t : ℝ) :
    (transferSemigroup ha).toFun t = transferOperator ha t :=
  rfl

/-- `Q_t` is literally `(1 - S_t)/t`. -/
theorem quotientOperator_eq_inv_smul_sub {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {t : ℝ} (ht : 0 < t) :
    quotientOperator ha t
      = t⁻¹ • (1 - transferOperator ha t) := by
  ext x i
  simp only [quotientOperator_apply_apply ha ht,
    smul_apply,
    sub_apply,
    one_apply_eq_self, lp.coeFn_smul,
    lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    transferOperator_apply_apply ha ht.le]
  rw [quotientWeight]
  field_simp

theorem quotientOperator_commute_transfer {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {s t : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t) :
    (quotientOperator ha s).comp (transferOperator ha t)
      = (transferOperator ha t).comp
          (quotientOperator ha s) := by
  ext x i
  simp [quotientOperator_apply_apply ha hs,
    transferOperator_apply_apply ha ht]
  ring

/-! ## Generator recovery -/

/-- **Generator recovery.** `(1 - S_t)/t → H` strongly on
the maximal domain as `t → 0⁺`. -/
theorem quotientOperator_tendsto_hamiltonian {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    (x : (diagonalOperator a).domain) :
    Tendsto (fun t => quotientOperator ha t x.1)
      (𝓝[>] 0) (𝓝 (diagonalOperator a x)) := by
  refine diagMultiplier_tendsto_hamiltonian_of_weights
    (w := fun t i => quotientWeight t (a i)) ?_ ?_ ?_ x
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun y i => quotientOperator_apply_apply ha ht y i
  · filter_upwards [self_mem_nhdsWithin] with t ht i
    rw [abs_of_nonneg (quotientWeight_nonneg ht (ha i))]
    exact quotientWeight_le ht (ha i)
  · intro i
    exact quotientWeight_tendsto (a i)

/-- Converse: if the quotient has a limit at all, the
vector is in the domain and the limit is `H x`. -/
theorem mem_diagonalDomain_of_quotient_tendsto {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    {x y : DiagHilbert α}
    (h : Tendsto (fun t => quotientOperator ha t x)
      (𝓝[>] 0) (𝓝 y)) :
    ∃ hx : x ∈ diagonalDomain a,
      y = diagonalOperator a ⟨x, hx⟩ := by
  have hcoord : ∀ i, y i = a i * x i := by
    intro i
    have h1 := diag_coord_tendsto h i
    have h2 : Tendsto
        (fun t => quotientWeight t (a i) * x i)
        (𝓝[>] 0) (𝓝 (a i * x i)) :=
      (quotientWeight_tendsto (a i)).mul tendsto_const_nhds
    have heq : (fun t => quotientOperator ha t x i)
        =ᶠ[𝓝[>] 0]
        fun t => quotientWeight t (a i) * x i := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact quotientOperator_apply_apply ha ht x i
    exact tendsto_nhds_unique h1 ((tendsto_congr' heq).mpr h2)
  have hx : x ∈ diagonalDomain a := by
    rw [mem_diagonalDomain_iff]
    have hfun : (fun i => a i * x i) = fun i => y i :=
      funext fun i => (hcoord i).symm
    rw [hfun]
    exact lp.memℓp y
  exact ⟨hx, by
    ext i
    rw [hcoord i, diagonalOperator_apply_apply]⟩

/-- The quotient has a limit iff the vector is in the
domain, and then the limit is `H x`. -/
theorem quotient_tendsto_iff_mem_diagonalDomain {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) (x : DiagHilbert α) :
    (∃ y, Tendsto (fun t => quotientOperator ha t x)
      (𝓝[>] 0) (𝓝 y))
      ↔ x ∈ diagonalDomain a := by
  constructor
  · rintro ⟨y, hy⟩
    exact (mem_diagonalDomain_of_quotient_tendsto ha hy).1
  · intro hx
    exact ⟨diagonalOperator a ⟨x, hx⟩,
      quotientOperator_tendsto_hamiltonian ha ⟨x, hx⟩⟩

/-- In the `C0Semigroup` dialect: `H` with a sign is the
generator of the transfer semigroup on its maximal
domain. -/
theorem transferSemigroup_hasGen_of_mem {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    (x : (diagonalOperator a).domain) :
    (transferSemigroup ha).HasGen x.1
      (-(diagonalOperator a x)) := by
  have heq : (fun h : ℝ =>
        h⁻¹ • ((transferSemigroup ha).toFun h x.1 - x.1))
      =ᶠ[𝓝[>] 0]
      fun h => -(quotientOperator ha h x.1) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [transferSemigroup_toFun,
      quotientOperator_eq_inv_smul_sub ha hh]
    simp [sub_eq_add_neg]
  exact (tendsto_congr' heq).mpr
    (quotientOperator_tendsto_hamiltonian ha x).neg

/-- The generator domain of the transfer semigroup is
exactly the maximal diagonal domain: the domain is
recovered from the semigroup alone. -/
theorem transferSemigroup_genDom_eq {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    (transferSemigroup ha).genDom = diagonalDomain a := by
  ext x
  constructor
  · rintro ⟨y, hy⟩
    have heq : (fun h : ℝ => quotientOperator ha h x)
        =ᶠ[𝓝[>] 0]
        fun h => -(h⁻¹
          • ((transferSemigroup ha).toFun h x - x)) := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      rw [transferSemigroup_toFun,
        quotientOperator_eq_inv_smul_sub ha hh]
      simp [sub_eq_add_neg]
    have hlim : Tendsto (fun h => quotientOperator ha h x)
        (𝓝[>] 0) (𝓝 (-y)) :=
      (tendsto_congr' heq).mpr hy.neg
    exact (mem_diagonalDomain_of_quotient_tendsto ha hlim).1
  · intro hx
    exact ⟨-(diagonalOperator a ⟨x, hx⟩),
      transferSemigroup_hasGen_of_mem ha ⟨x, hx⟩⟩

/-- `HasGen` characterized: domain membership plus the
value `-H x`. -/
theorem transferSemigroup_hasGen_iff {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) {x y : DiagHilbert α} :
    (transferSemigroup ha).HasGen x y
      ↔ ∃ hx : x ∈ diagonalDomain a,
          y = -(diagonalOperator a ⟨x, hx⟩) := by
  constructor
  · intro hy
    have hx : x ∈ diagonalDomain a := by
      have hmem : x ∈ (transferSemigroup ha).genDom :=
        ⟨y, hy⟩
      rwa [transferSemigroup_genDom_eq ha] at hmem
    refine ⟨hx, ?_⟩
    exact (transferSemigroup ha).hasGen_unique hy
      (transferSemigroup_hasGen_of_mem ha ⟨x, hx⟩)
  · rintro ⟨hx, rfl⟩
    exact transferSemigroup_hasGen_of_mem ha ⟨x, hx⟩

theorem transferSemigroup_genVal_of_mem {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    (x : (diagonalOperator a).domain)
    (hx : x.1 ∈ (transferSemigroup ha).genDom) :
    (transferSemigroup ha).genVal hx
      = -(diagonalOperator a x) :=
  (transferSemigroup ha).hasGen_unique
    ((transferSemigroup ha).hasGen_genVal hx)
    (transferSemigroup_hasGen_of_mem ha x)

theorem transferSemigroup_generator_apply {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    (x : (diagonalOperator a).domain)
    (hx : x.1 ∈ (transferSemigroup ha).genDom) :
    (transferSemigroup ha).generator ⟨x.1, hx⟩
      = -(diagonalOperator a x) :=
  transferSemigroup_genVal_of_mem ha x hx

theorem transferSemigroup_genDom_dense {α : Type*}
    [DecidableEq α] {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) :
    Dense ((transferSemigroup ha).genDom
      : Set (DiagHilbert α)) := by
  rw [transferSemigroup_genDom_eq ha]
  exact diagonalDomain_dense a



/-! ## The resolvent `R_λ = (λ + H)⁻¹`, `λ > 0` -/

/-- The resolvent multiplier by `(λ + aᵢ)⁻¹`. -/
noncomputable def resolventOperator {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) (lam : ℝ) :
    DiagHilbert α →L[ℝ] DiagHilbert α :=
  if hlam : 0 < lam then
    diagBoundedMultiplier (inv_nonneg.mpr hlam.le)
      (m := fun i => (lam + a i)⁻¹)
      (fun i => by
        rw [abs_of_pos (resolventWeight_pos hlam (ha i))]
        exact resolventWeight_le_inv hlam (ha i))
  else 0

theorem resolventOperator_apply_apply {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) {lam : ℝ} (hlam : 0 < lam)
    (x : DiagHilbert α) (i : α) :
    resolventOperator ha lam x i = (lam + a i)⁻¹ * x i := by
  simp [resolventOperator, hlam,
    diagBoundedMultiplier_apply_apply]

theorem resolventOperator_opNorm_le {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) {lam : ℝ} (hlam : 0 < lam) :
    ‖resolventOperator ha lam‖ ≤ lam⁻¹ := by
  rw [resolventOperator, dite_eq_left hlam]
  exact diagBoundedMultiplier_opNorm_le _ _

theorem resolventOperator_norm_apply_le {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {lam : ℝ}
    (hlam : 0 < lam) (x : DiagHilbert α) :
    ‖resolventOperator ha lam x‖ ≤ lam⁻¹ * ‖x‖ :=
  (resolventOperator ha lam).le_opNorm x
    |>.trans (mul_le_mul_of_nonneg_right
      (resolventOperator_opNorm_le ha hlam) (norm_nonneg x))

theorem resolventOperator_isSelfAdjoint {α : Type*}
    [DecidableEq α] {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) {lam : ℝ} (hlam : 0 < lam) :
    IsSelfAdjoint (resolventOperator ha lam) := by
  rw [resolventOperator, dite_eq_left hlam]
  exact diagBoundedMultiplier_isSelfAdjoint _ _

theorem resolventOperator_inner_self_nonneg {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {lam : ℝ}
    (hlam : 0 < lam) (x : DiagHilbert α) :
    0 ≤ inner ℝ x (resolventOperator ha lam x) := by
  have h : inner ℝ x (resolventOperator ha lam x)
      = ∑' i, (lam + a i)⁻¹ * (x i) ^ 2 := by
    rw [resolventOperator, dite_eq_left hlam]
    exact diagBoundedMultiplier_inner_self_eq_tsum _ _ x
  rw [h]
  exact tsum_nonneg fun i => mul_nonneg
    (resolventWeight_pos hlam (ha i)).le (sq_nonneg _)

theorem resolventOperator_single {α : Type*} [DecidableEq α]
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {lam : ℝ}
    (hlam : 0 < lam) (i : α) (c : ℝ) :
    resolventOperator ha lam (lp.single 2 i c)
      = (lam + a i)⁻¹ • lp.single 2 i c := by
  rw [resolventOperator, dite_eq_left hlam]
  exact diagBoundedMultiplier_single _ _ i c

/-- `R_λ` kills no nonzero vector. -/
theorem resolventOperator_eq_zero_iff {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) {lam : ℝ} (hlam : 0 < lam)
    {x : DiagHilbert α} :
    resolventOperator ha lam x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    have hi := congrArg (fun y : DiagHilbert α => y i) h
    simp only [resolventOperator_apply_apply ha hlam,
      lp.coeFn_zero, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left
      (inv_ne_zero (by
        have := ha i
        positivity))
  · intro h
    rw [h, map_zero]

theorem resolventOperator_injective {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) {lam : ℝ} (hlam : 0 < lam) :
    Function.Injective (resolventOperator ha lam) := by
  intro x y hxy
  have h : resolventOperator ha lam (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  exact sub_eq_zero.mp
    ((resolventOperator_eq_zero_iff ha hlam).mp h)

theorem resolventOperator_mem_diagonalDomain {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {lam : ℝ}
    (hlam : 0 < lam) (x : DiagHilbert α) :
    resolventOperator ha lam x ∈ diagonalDomain a := by
  rw [mem_diagonalDomain_iff]
  refine Memℓp.mono' (lp.memℓp x) fun i => ?_
  rw [resolventOperator_apply_apply ha hlam,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (ha i),
    abs_of_pos (resolventWeight_pos hlam (ha i))]
  have hle : a i * (lam + a i)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (by
      have := ha i
      linarith : (0:ℝ) < lam + a i)]
    linarith [ha i]
  calc a i * ((lam + a i)⁻¹ * |x i|)
      = (a i * (lam + a i)⁻¹) * |x i| := by ring
    _ ≤ 1 * |x i| :=
        mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    _ = |x i| := one_mul _

/-- `(λ + H) R_λ = 1`: the resolvent is a right inverse. -/
theorem add_hamiltonian_resolventOperator {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {lam : ℝ}
    (hlam : 0 < lam) (x : DiagHilbert α) :
    lam • resolventOperator ha lam x
      + diagonalOperator a
          ⟨resolventOperator ha lam x,
            resolventOperator_mem_diagonalDomain ha hlam x⟩
      = x := by
  ext i
  have hne : lam + a i ≠ 0 := by
    have := ha i
    positivity
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul,
    resolventOperator_apply_apply ha hlam,
    diagonalOperator_apply_apply]
  field_simp

/-- `R_λ (λ + H) = 1` on the domain: the resolvent is a
left inverse there. -/
theorem resolventOperator_add_hamiltonian {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {lam : ℝ}
    (hlam : 0 < lam) (x : (diagonalOperator a).domain) :
    resolventOperator ha lam
        (lam • x.1 + diagonalOperator a x) = x.1 := by
  ext i
  have hne : lam + a i ≠ 0 := by
    have := ha i
    positivity
  simp only [resolventOperator_apply_apply ha hlam,
    lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, diagonalOperator_apply_apply]
  field_simp

/-- The range of `R_λ` is exactly the maximal domain. -/
theorem resolventOperator_range_eq_diagonalDomain
    {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) {lam : ℝ} (hlam : 0 < lam) :
    Set.range (resolventOperator ha lam)
      = (diagonalDomain a : Set (DiagHilbert α)) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact resolventOperator_mem_diagonalDomain ha hlam x
  · intro hy
    exact ⟨lam • y + diagonalOperator a ⟨y, hy⟩,
      resolventOperator_add_hamiltonian ha hlam ⟨y, hy⟩⟩

/-- The resolvent identity
`R_λ - R_μ = (μ - λ) • R_λ ∘L R_μ`. -/
theorem resolventOperator_identity {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) :
    resolventOperator ha lam - resolventOperator ha mu
      = (mu - lam) • (resolventOperator ha lam).comp
          (resolventOperator ha mu) := by
  ext x i
  have h1 : lam + a i ≠ 0 := by
    have := ha i
    positivity
  have h2 : mu + a i ≠ 0 := by
    have := ha i
    positivity
  simp only [sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply,
    resolventOperator_apply_apply ha hlam,
    resolventOperator_apply_apply ha hmu,
    lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem resolventOperator_commute_transfer {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {lam t : ℝ}
    (hlam : 0 < lam) (ht : 0 ≤ t) :
    (resolventOperator ha lam).comp (transferOperator ha t)
      = (transferOperator ha t).comp
          (resolventOperator ha lam) := by
  ext x i
  simp [resolventOperator_apply_apply ha hlam,
    transferOperator_apply_apply ha ht]
  ring

theorem resolventOperator_commutes_hamiltonian {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {lam : ℝ}
    (hlam : 0 < lam) (x : (diagonalOperator a).domain) :
    resolventOperator ha lam (diagonalOperator a x)
      = diagonalOperator a
          ⟨resolventOperator ha lam x.1,
            resolventOperator_mem_diagonalDomain ha hlam x.1⟩ := by
  ext i
  simp [resolventOperator_apply_apply ha hlam,
    diagonalOperator_apply_apply]
  ring

/-- `R_λ` is the resolvent of the transfer semigroup's
generator at `λ`, in the corpus `ResolventSpec` sense
(generator `-H`, so `λ - (-H) = λ + H`). -/
theorem transferSemigroup_resolventSpec {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {lam : ℝ}
    (hlam : 0 < lam) :
    ResolventSpec (transferSemigroup ha) lam
      (resolventOperator ha lam) := by
  constructor
  · intro x hx
    have hxdom : x ∈ diagonalDomain a := by
      rwa [transferSemigroup_genDom_eq ha] at hx
    have hgen : (transferSemigroup ha).genVal hx
        = -(diagonalOperator a ⟨x, hxdom⟩) :=
      transferSemigroup_genVal_of_mem ha ⟨x, hxdom⟩ hx
    rw [hgen]
    have h := resolventOperator_add_hamiltonian ha hlam
      ⟨x, hxdom⟩
    simpa [sub_neg_eq_add] using h
  · intro y
    have hymem : resolventOperator ha lam y
        ∈ (transferSemigroup ha).genDom := by
      rw [transferSemigroup_genDom_eq ha]
      exact resolventOperator_mem_diagonalDomain ha hlam y
    refine ⟨hymem, ?_⟩
    have hgen : (transferSemigroup ha).genVal hymem
        = -(diagonalOperator a
            ⟨resolventOperator ha lam y,
              resolventOperator_mem_diagonalDomain
                ha hlam y⟩) :=
      transferSemigroup_genVal_of_mem ha
        ⟨resolventOperator ha lam y,
          resolventOperator_mem_diagonalDomain ha hlam y⟩
        hymem
    rw [hgen, sub_neg_eq_add]
    exact add_hamiltonian_resolventOperator ha hlam y

/-! ## The Yosida approximants `Y_λ = λ(1 - λ R_λ)` -/

/-- The Yosida multiplier by `λ aᵢ / (λ + aᵢ)`. -/
noncomputable def yosidaOperator {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) (lam : ℝ) :
    DiagHilbert α →L[ℝ] DiagHilbert α :=
  if hlam : 0 < lam then
    diagBoundedMultiplier hlam.le
      (m := fun i => yosidaWeight lam (a i))
      (fun i => by
        rw [abs_of_nonneg (yosidaWeight_nonneg hlam (ha i))]
        exact yosidaWeight_le_lam hlam (ha i))
  else 0

theorem yosidaOperator_apply_apply {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) {lam : ℝ} (hlam : 0 < lam)
    (x : DiagHilbert α) (i : α) :
    yosidaOperator ha lam x i
      = yosidaWeight lam (a i) * x i := by
  simp [yosidaOperator, hlam,
    diagBoundedMultiplier_apply_apply]

theorem yosidaOperator_opNorm_le {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) {lam : ℝ} (hlam : 0 < lam) :
    ‖yosidaOperator ha lam‖ ≤ lam := by
  rw [yosidaOperator, dite_eq_left hlam]
  exact diagBoundedMultiplier_opNorm_le _ _

theorem yosidaOperator_isSelfAdjoint {α : Type*}
    [DecidableEq α] {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) {lam : ℝ} (hlam : 0 < lam) :
    IsSelfAdjoint (yosidaOperator ha lam) := by
  rw [yosidaOperator, dite_eq_left hlam]
  exact diagBoundedMultiplier_isSelfAdjoint _ _

theorem yosidaOperator_inner_self_nonneg {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {lam : ℝ}
    (hlam : 0 < lam) (x : DiagHilbert α) :
    0 ≤ inner ℝ x (yosidaOperator ha lam x) := by
  have h : inner ℝ x (yosidaOperator ha lam x)
      = ∑' i, yosidaWeight lam (a i) * (x i) ^ 2 := by
    rw [yosidaOperator, dite_eq_left hlam]
    exact diagBoundedMultiplier_inner_self_eq_tsum _ _ x
  rw [h]
  exact tsum_nonneg fun i => mul_nonneg
    (yosidaWeight_nonneg hlam (ha i)) (sq_nonneg _)

theorem yosidaOperator_single {α : Type*} [DecidableEq α]
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {lam : ℝ}
    (hlam : 0 < lam) (i : α) (c : ℝ) :
    yosidaOperator ha lam (lp.single 2 i c)
      = yosidaWeight lam (a i) • lp.single 2 i c := by
  rw [yosidaOperator, dite_eq_left hlam]
  exact diagBoundedMultiplier_single _ _ i c

/-- On the domain, `‖Y_λ x‖ ≤ ‖H x‖` uniformly in `λ`. -/
theorem yosidaOperator_norm_le_hamiltonian {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {lam : ℝ}
    (hlam : 0 < lam) (x : (diagonalOperator a).domain) :
    ‖yosidaOperator ha lam x.1‖
      ≤ ‖diagonalOperator a x‖ := by
  refine diag_norm_le_of_coord_abs_le fun i => ?_
  rw [yosidaOperator_apply_apply ha hlam,
    diagonalOperator_apply_apply, abs_mul, abs_mul,
    abs_of_nonneg (yosidaWeight_nonneg hlam (ha i)),
    abs_of_nonneg (ha i)]
  exact mul_le_mul_of_nonneg_right
    (yosidaWeight_le hlam (ha i)) (abs_nonneg _)

theorem yosidaOperator_mem_diagonalDomain {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {lam : ℝ}
    (hlam : 0 < lam) {x : DiagHilbert α}
    (hx : x ∈ diagonalDomain a) :
    yosidaOperator ha lam x ∈ diagonalDomain a := by
  rw [yosidaOperator, dite_eq_left hlam]
  exact diagBoundedMultiplier_mem_diagonalDomain _ _ hx

theorem yosidaOperator_commutes_hamiltonian {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {lam : ℝ}
    (hlam : 0 < lam) (x : (diagonalOperator a).domain) :
    yosidaOperator ha lam (diagonalOperator a x)
      = diagonalOperator a
          ⟨yosidaOperator ha lam x.1,
            yosidaOperator_mem_diagonalDomain ha hlam x.2⟩ := by
  ext i
  simp [yosidaOperator_apply_apply ha hlam,
    diagonalOperator_apply_apply]
  ring

/-- The kernel of `Y_λ` is exactly the kernel of `H`. -/
theorem yosidaOperator_eq_zero_iff {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) {lam : ℝ} (hlam : 0 < lam)
    {x : DiagHilbert α} :
    yosidaOperator ha lam x = 0
      ↔ ∀ i, a i * x i = 0 := by
  constructor
  · intro h i
    have hi := congrArg (fun y : DiagHilbert α => y i) h
    simp only [yosidaOperator_apply_apply ha hlam,
      lp.coeFn_zero, Pi.zero_apply] at hi
    rcases mul_eq_zero.mp hi with hy | hx
    · rw [(yosidaWeight_eq_zero_iff hlam (ha i)).mp hy]
      simp
    · simp [hx]
  · intro h
    ext i
    rw [yosidaOperator_apply_apply ha hlam]
    simp only [lp.coeFn_zero, Pi.zero_apply]
    rcases mul_eq_zero.mp (h i) with hai | hxi
    · rw [(yosidaWeight_eq_zero_iff hlam (ha i)).mpr hai]
      simp
    · simp [hxi]

theorem yosidaOperator_injective_iff {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {lam : ℝ}
    (hlam : 0 < lam) :
    Function.Injective (yosidaOperator ha lam)
      ↔ ∀ i, 0 < a i := by
  classical
  constructor
  · intro hinj i
    by_contra hi
    have hai : a i = 0 :=
      le_antisymm (le_of_not_gt hi) (ha i)
    have hkill : yosidaOperator ha lam (lp.single 2 i 1)
        = yosidaOperator ha lam 0 := by
      rw [yosidaOperator_single ha hlam, hai]
      simp [yosidaWeight]
    have h := hinj hkill
    have hi2 := congrArg (fun y : DiagHilbert α => y i) h
    simp at hi2
  · intro hpos x y hxy
    have h : yosidaOperator ha lam (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hcoord := (yosidaOperator_eq_zero_iff ha hlam).mp h
    ext i
    have hi := hcoord i
    simp only [lp.coeFn_sub, Pi.sub_apply] at hi
    have : x i - y i = 0 :=
      (mul_eq_zero.mp hi).resolve_left (ne_of_gt (hpos i))
    simp [sub_eq_zero.mp this]

/-- `Y_λ = λ • (1 - λ • R_λ)` as operators. -/
theorem yosidaOperator_eq {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) {lam : ℝ} (hlam : 0 < lam) :
    yosidaOperator ha lam
      = lam • (1 - lam • resolventOperator ha lam) := by
  ext x i
  have hne : lam + a i ≠ 0 := by
    have := ha i
    positivity
  simp only [yosidaOperator_apply_apply ha hlam, smul_apply,
    sub_apply, one_apply_eq_self,
    resolventOperator_apply_apply ha hlam, lp.coeFn_smul,
    lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    yosidaWeight]
  field_simp
  ring

theorem yosidaOperator_commute_transfer {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {lam t : ℝ}
    (hlam : 0 < lam) (ht : 0 ≤ t) :
    (yosidaOperator ha lam).comp (transferOperator ha t)
      = (transferOperator ha t).comp
          (yosidaOperator ha lam) := by
  ext x i
  simp [yosidaOperator_apply_apply ha hlam,
    transferOperator_apply_apply ha ht]
  ring

theorem quotientOperator_commute_yosidaOperator {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {t lam : ℝ}
    (ht : 0 < t) (hlam : 0 < lam) :
    (quotientOperator ha t).comp (yosidaOperator ha lam)
      = (yosidaOperator ha lam).comp
          (quotientOperator ha t) := by
  ext x i
  simp [quotientOperator_apply_apply ha ht,
    yosidaOperator_apply_apply ha hlam]
  ring

/-- Strong resolvent convergence: `λ • R_λ x → x` for
every `x`, as `λ → ∞`. -/
theorem lam_smul_resolventOperator_tendsto {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) (x : DiagHilbert α) :
    Tendsto (fun lam => lam • resolventOperator ha lam x)
      atTop (𝓝 x) := by
  have h := diagMultiplier_tendsto_of_weights_tendsto
    (l := atTop)
    (w := fun lam i => lam * (lam + a i)⁻¹)
    (w₀ := fun _ => (1 : ℝ))
    (T := fun lam => lam • resolventOperator ha lam)
    (T₀ := (1 : DiagHilbert α →L[ℝ] DiagHilbert α))
    ?_ ?_ ?_ ?_ ?_ x
  · simpa using h
  · filter_upwards [eventually_gt_atTop 0] with lam hlam
    intro y i
    simp [resolventOperator_apply_apply ha hlam, smul_eq_mul,
      mul_assoc]
  · intro y i
    simp
  · filter_upwards [eventually_gt_atTop 0] with lam hlam i
    rw [abs_of_nonneg
      (lam_mul_resolventWeight_nonneg hlam (ha i))]
    exact lam_mul_resolventWeight_le_one hlam (ha i)
  · intro i
    simp
  · intro i
    exact lam_mul_resolventWeight_tendsto (a i)

/-- **Yosida convergence.** `Y_λ x → H x` on the maximal
domain as `λ → ∞`. -/
theorem yosidaOperator_tendsto_hamiltonian {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    (x : (diagonalOperator a).domain) :
    Tendsto (fun lam => yosidaOperator ha lam x.1)
      atTop (𝓝 (diagonalOperator a x)) := by
  refine diagMultiplier_tendsto_hamiltonian_of_weights
    (w := fun lam i => yosidaWeight lam (a i)) ?_ ?_ ?_ x
  · filter_upwards [eventually_gt_atTop 0] with lam hlam
    exact fun y i => yosidaOperator_apply_apply ha hlam y i
  · filter_upwards [eventually_gt_atTop 0] with lam hlam i
    rw [abs_of_nonneg (yosidaWeight_nonneg hlam (ha i))]
    exact yosidaWeight_le hlam (ha i)
  · intro i
    exact yosidaWeight_tendsto (a i)

/-- Converse: if `Y_λ x` has a limit at all, `x` is in the
domain and the limit is `H x`. -/
theorem mem_diagonalDomain_of_yosida_tendsto {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    {x y : DiagHilbert α}
    (h : Tendsto (fun lam => yosidaOperator ha lam x)
      atTop (𝓝 y)) :
    ∃ hx : x ∈ diagonalDomain a,
      y = diagonalOperator a ⟨x, hx⟩ := by
  have hcoord : ∀ i, y i = a i * x i := by
    intro i
    have h1 := diag_coord_tendsto h i
    have h2 : Tendsto
        (fun lam => yosidaWeight lam (a i) * x i)
        atTop (𝓝 (a i * x i)) :=
      (yosidaWeight_tendsto (a i)).mul tendsto_const_nhds
    have heq : (fun lam => yosidaOperator ha lam x i)
        =ᶠ[atTop]
        fun lam => yosidaWeight lam (a i) * x i := by
      filter_upwards [eventually_gt_atTop 0] with lam hlam
      exact yosidaOperator_apply_apply ha hlam x i
    exact tendsto_nhds_unique h1 ((tendsto_congr' heq).mpr h2)
  have hx : x ∈ diagonalDomain a := by
    rw [mem_diagonalDomain_iff]
    have hfun : (fun i => a i * x i) = fun i => y i :=
      funext fun i => (hcoord i).symm
    rw [hfun]
    exact lp.memℓp y
  exact ⟨hx, by
    ext i
    rw [hcoord i, diagonalOperator_apply_apply]⟩

theorem yosida_tendsto_iff_mem_diagonalDomain {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) (x : DiagHilbert α) :
    (∃ y, Tendsto (fun lam => yosidaOperator ha lam x)
      atTop (𝓝 y))
      ↔ x ∈ diagonalDomain a := by
  constructor
  · rintro ⟨y, hy⟩
    exact (mem_diagonalDomain_of_yosida_tendsto ha hy).1
  · intro hx
    exact ⟨diagonalOperator a ⟨x, hx⟩,
      yosidaOperator_tendsto_hamiltonian ha ⟨x, hx⟩⟩

/-- The corpus `yosidaApprox` of the transfer semigroup is
`-Y_λ` (generator `-H`). -/
theorem yosidaApprox_transferSemigroup_eq {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {lam : ℝ}
    (hlam : 0 < lam) :
    yosidaApprox (transferSemigroup ha) lam
        (resolventOperator ha lam)
      = -(yosidaOperator ha lam) := by
  rw [yosidaOperator_eq ha hlam]
  unfold yosidaApprox
  simp [sub_eq_add_neg, smul_neg]

theorem yosidaApprox_transferSemigroup_tendsto {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    (x : (diagonalOperator a).domain) :
    Tendsto (fun lam => yosidaApprox (transferSemigroup ha)
        lam (resolventOperator ha lam) x.1)
      atTop (𝓝 (-(diagonalOperator a x))) := by
  have heq : (fun lam => yosidaApprox (transferSemigroup ha)
        lam (resolventOperator ha lam) x.1)
      =ᶠ[atTop] fun lam => -(yosidaOperator ha lam x.1) := by
    filter_upwards [eventually_gt_atTop 0] with lam hlam
    rw [yosidaApprox_transferSemigroup_eq ha hlam]
    simp
  exact (tendsto_congr' heq).mpr
    (yosidaOperator_tendsto_hamiltonian ha x).neg

/-! ## The Yosida transfer `exp (-t Y_λ)` -/

/-- The Yosida transfer multiplier
`exp (-t λ aᵢ / (λ + aᵢ))`, seated coordinatewise. -/
noncomputable def yosidaTransferOperator {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) (lam t : ℝ) :
    DiagHilbert α →L[ℝ] DiagHilbert α :=
  if h : 0 < lam ∧ 0 ≤ t then
    diagBoundedMultiplier zero_le_one
      (m := fun i =>
        Real.exp (-t * yosidaWeight lam (a i)))
      (fun i => by
        rw [abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_one_iff.mpr
        have := mul_nonneg h.2
          (yosidaWeight_nonneg h.1 (ha i))
        linarith)
  else 0

theorem yosidaTransferOperator_apply_apply {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {lam t : ℝ}
    (hlam : 0 < lam) (ht : 0 ≤ t)
    (x : DiagHilbert α) (i : α) :
    yosidaTransferOperator ha lam t x i
      = Real.exp (-t * yosidaWeight lam (a i)) * x i := by
  simp [yosidaTransferOperator, hlam, ht,
    diagBoundedMultiplier_apply_apply]

theorem yosidaTransferOperator_norm_apply_le {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {lam t : ℝ}
    (hlam : 0 < lam) (ht : 0 ≤ t) (x : DiagHilbert α) :
    ‖yosidaTransferOperator ha lam t x‖ ≤ ‖x‖ := by
  refine diag_norm_le_of_coord_abs_le fun i => ?_
  rw [yosidaTransferOperator_apply_apply ha hlam ht, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  apply mul_le_of_le_one_left (abs_nonneg _)
  apply Real.exp_le_one_iff.mpr
  have := mul_nonneg ht (yosidaWeight_nonneg hlam (ha i))
  linarith

theorem yosidaTransferOperator_eq_zero_iff {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {lam t : ℝ}
    (hlam : 0 < lam) (ht : 0 ≤ t) {x : DiagHilbert α} :
    yosidaTransferOperator ha lam t x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    have hi := congrArg (fun y : DiagHilbert α => y i) h
    simp only [yosidaTransferOperator_apply_apply ha hlam ht,
      lp.coeFn_zero, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left
      (Real.exp_ne_zero _)
  · intro h
    rw [h, map_zero]

theorem yosidaTransferOperator_zero_time {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {lam : ℝ}
    (hlam : 0 < lam) :
    yosidaTransferOperator ha lam 0 = 1 := by
  ext x i
  simp [yosidaTransferOperator_apply_apply ha hlam le_rfl]

theorem yosidaTransferOperator_add {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) {lam s t : ℝ} (hlam : 0 < lam)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    yosidaTransferOperator ha lam (s + t)
      = (yosidaTransferOperator ha lam s).comp
          (yosidaTransferOperator ha lam t) := by
  ext x i
  simp only [yosidaTransferOperator_apply_apply ha hlam
      (add_nonneg hs ht),
    ContinuousLinearMap.comp_apply,
    yosidaTransferOperator_apply_apply ha hlam hs,
    yosidaTransferOperator_apply_apply ha hlam ht]
  rw [show -(s + t) * yosidaWeight lam (a i)
      = -s * yosidaWeight lam (a i)
        + -t * yosidaWeight lam (a i) by ring, Real.exp_add]
  ring

/-- Strong convergence of the Yosida transfer to the
transfer: `exp (-t Y_λ) x → S_t x` for every `x`. -/
theorem yosidaTransferOperator_tendsto {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) {t : ℝ} (ht : 0 ≤ t)
    (x : DiagHilbert α) :
    Tendsto (fun lam => yosidaTransferOperator ha lam t x)
      atTop (𝓝 (transferOperator ha t x)) := by
  refine diagMultiplier_tendsto_of_weights_tendsto
    (w := fun lam i =>
      Real.exp (-t * yosidaWeight lam (a i)))
    (w₀ := fun i => Real.exp (-t * a i)) ?_ ?_ ?_ ?_ ?_ x
  · filter_upwards [eventually_gt_atTop 0] with lam hlam
    exact fun y i =>
      yosidaTransferOperator_apply_apply ha hlam ht y i
  · intro y i
    exact transferOperator_apply_apply ha ht y i
  · filter_upwards [eventually_gt_atTop 0] with lam hlam i
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.mpr
    have := mul_nonneg ht (yosidaWeight_nonneg hlam (ha i))
    linarith
  · intro i
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.mpr
    have := mul_nonneg ht (ha i)
    linarith
  · intro i
    have h1 : Tendsto
        (fun lam => -t * yosidaWeight lam (a i))
        atTop (𝓝 (-t * a i)) :=
      tendsto_const_nhds.mul (yosidaWeight_tendsto (a i))
    exact (Real.continuous_exp.tendsto _).comp h1



/-! ## Kills: no limit off the domain -/

/-- Norm blow-up engine: multipliers whose weights converge
coordinatewise to `aᵢ` have `‖T_b x‖ → ∞` off the domain. -/
theorem diagMultiplier_norm_tendsto_atTop_of_not_mem
    {α β : Type*} {l : Filter β} [NeBot l]
    {a : α → ℝ} {w : β → α → ℝ}
    {T : β → DiagHilbert α →L[ℝ] DiagHilbert α}
    (hT : ∀ᶠ b in l, ∀ x i, T b x i = w b i * x i)
    (hlim : ∀ i, Tendsto (fun b => w b i) l (𝓝 (a i)))
    {x : DiagHilbert α} (hx : x ∉ diagonalDomain a) :
    Tendsto (fun b => ‖T b x‖) l atTop := by
  have hnsum : ¬ Summable (fun i => (a i * x i) ^ 2) := by
    intro hsum
    apply hx
    rw [mem_diagonalDomain_iff, memℓp_gen_iff (by norm_num)]
    refine hsum.congr fun i => ?_
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
    rw [Real.rpow_two]
    exact (sq_abs (a i * x i)).symm
  rw [tendsto_atTop]
  intro M
  set K : ℝ := max M 0 + 1 with hK
  have hKpos : 0 < K := by
    have : 0 ≤ max M 0 := le_max_right M 0
    linarith
  obtain ⟨s, hs⟩ : ∃ s : Finset α,
      K ^ 2 < ∑ i ∈ s, (a i * x i) ^ 2 := by
    by_contra hcon
    push Not at hcon
    exact hnsum (summable_of_sum_le
      (fun i => sq_nonneg _) hcon)
  have hfin : Tendsto
      (fun b => ∑ i ∈ s, (w b i * x i) ^ 2)
      l (𝓝 (∑ i ∈ s, (a i * x i) ^ 2)) :=
    tendsto_finsetSum s fun i _ =>
      ((hlim i).mul tendsto_const_nhds).pow 2
  filter_upwards [hT,
    hfin.eventually (Ioi_mem_nhds hs)] with b hbT hb
  have hle : ∑ i ∈ s, (w b i * x i) ^ 2 ≤ ‖T b x‖ ^ 2 := by
    rw [diagHilbert_norm_sq_eq_tsum]
    have heqsum : ∑ i ∈ s, (w b i * x i) ^ 2
        = ∑ i ∈ s, (T b x i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [hbT]
    rw [heqsum]
    exact Summable.sum_le_tsum s
      (fun i _ => sq_nonneg _) (diagHilbert_summable_sq _)
  have hKlt : K < ‖T b x‖ := by
    by_contra hcon
    have hsq : ‖T b x‖ ^ 2 ≤ K ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (le_of_not_gt hcon) 2
    linarith [hb, hle, hsq]
  have : M ≤ max M 0 := le_max_left M 0
  linarith

/-- **Kill: no limit off the domain (quotient).**
`‖Q_t x‖ → ∞` as `t → 0⁺` when `x ∉ Dom`. -/
theorem quotientOperator_norm_tendsto_atTop_of_not_mem
    {α : Type*} {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    {x : DiagHilbert α} (hx : x ∉ diagonalDomain a) :
    Tendsto (fun t => ‖quotientOperator ha t x‖)
      (𝓝[>] 0) atTop := by
  refine diagMultiplier_norm_tendsto_atTop_of_not_mem
    (w := fun t i => quotientWeight t (a i)) ?_ ?_ hx
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun y i => quotientOperator_apply_apply ha ht y i
  · intro i
    exact quotientWeight_tendsto (a i)

/-- **Kill: no limit off the domain (Yosida).**
`‖Y_λ x‖ → ∞` as `λ → ∞` when `x ∉ Dom`. -/
theorem yosidaOperator_norm_tendsto_atTop_of_not_mem
    {α : Type*} {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    {x : DiagHilbert α} (hx : x ∉ diagonalDomain a) :
    Tendsto (fun lam => ‖yosidaOperator ha lam x‖)
      atTop atTop := by
  refine diagMultiplier_norm_tendsto_atTop_of_not_mem
    (w := fun lam i => yosidaWeight lam (a i)) ?_ ?_ hx
  · filter_upwards [eventually_gt_atTop 0] with lam hlam
    exact fun y i => yosidaOperator_apply_apply ha hlam y i
  · intro i
    exact yosidaWeight_tendsto (a i)

theorem quotient_no_limit_of_not_mem {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) {x : DiagHilbert α}
    (hx : x ∉ diagonalDomain a) :
    ¬ ∃ y, Tendsto (fun t => quotientOperator ha t x)
      (𝓝[>] 0) (𝓝 y) :=
  fun h => hx
    ((quotient_tendsto_iff_mem_diagonalDomain ha x).mp h)

theorem yosida_no_limit_of_not_mem {α : Type*} {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) {x : DiagHilbert α}
    (hx : x ∉ diagonalDomain a) :
    ¬ ∃ y, Tendsto (fun lam => yosidaOperator ha lam x)
      atTop (𝓝 y) :=
  fun h => hx
    ((yosida_tendsto_iff_mem_diagonalDomain ha x).mp h)

/-- Boundedness of the quotient near `t = 0` already
characterizes the domain. -/
theorem quotient_norm_bounded_iff_mem_diagonalDomain
    {α : Type*} {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    (x : DiagHilbert α) :
    (∃ C, ∀ᶠ t in 𝓝[>] 0, ‖quotientOperator ha t x‖ ≤ C)
      ↔ x ∈ diagonalDomain a := by
  constructor
  · rintro ⟨C, hC⟩
    by_contra hx
    have hblow := quotientOperator_norm_tendsto_atTop_of_not_mem
      ha hx
    obtain ⟨t, ht1, ht2⟩ :=
      ((hblow.eventually (eventually_gt_atTop C)).and hC).exists
    linarith
  · intro hx
    refine ⟨‖diagonalOperator a ⟨x, hx⟩‖, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact quotientOperator_norm_le_hamiltonian ha ht ⟨x, hx⟩

theorem yosida_norm_bounded_iff_mem_diagonalDomain
    {α : Type*} {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    (x : DiagHilbert α) :
    (∃ C, ∀ᶠ lam in atTop, ‖yosidaOperator ha lam x‖ ≤ C)
      ↔ x ∈ diagonalDomain a := by
  constructor
  · rintro ⟨C, hC⟩
    by_contra hx
    have hblow := yosidaOperator_norm_tendsto_atTop_of_not_mem
      ha hx
    obtain ⟨lam, h1, h2⟩ :=
      ((hblow.eventually (eventually_gt_atTop C)).and hC).exists
    linarith
  · intro hx
    refine ⟨‖diagonalOperator a ⟨x, hx⟩‖, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with lam hlam
    exact yosidaOperator_norm_le_hamiltonian ha hlam ⟨x, hx⟩

/-! ## Kills: vector-killing, bounded shadows, norm limits -/

theorem quotientOperator_single_of_zero_weight {α : Type*}
    [DecidableEq α] {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    {t : ℝ} (ht : 0 < t) {i : α} (hi : a i = 0) (c : ℝ) :
    quotientOperator ha t (lp.single 2 i c) = 0 := by
  rw [quotientOperator_single ha ht, hi]
  simp [quotientWeight]

theorem yosidaOperator_single_of_zero_weight {α : Type*}
    [DecidableEq α] {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    {lam : ℝ} (hlam : 0 < lam) {i : α} (hi : a i = 0)
    (c : ℝ) :
    yosidaOperator ha lam (lp.single 2 i c) = 0 := by
  rw [yosidaOperator_single ha hlam, hi]
  simp [yosidaWeight]

/-- The transfer never kills a basis vector, even at a
zero weight (it fixes it). -/
theorem transferOperator_single_ne_zero {α : Type*}
    [DecidableEq α] {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    {t : ℝ} (ht : 0 ≤ t) (i : α) :
    transferOperator ha t (lp.single 2 i 1) ≠ 0 := by
  intro h
  have h0 : lp.single 2 i (1 : ℝ) = 0 :=
    (transferOperator_eq_zero_iff ha ht).mp h
  have hi := congrArg (fun y : DiagHilbert α => y i) h0
  simp at hi

theorem quotientOperator_weight_le_opNorm {α : Type*}
    [DecidableEq α] {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    {t : ℝ} (ht : 0 < t) (i : α) :
    quotientWeight t (a i) ≤ ‖quotientOperator ha t‖ := by
  have h := (quotientOperator ha t).le_opNorm
    (lp.single 2 i 1)
  rw [quotientOperator_single ha ht] at h
  simp [norm_smul, lp.norm_single,
    abs_of_nonneg (quotientWeight_nonneg ht (ha i))] at h
  exact h

theorem yosidaOperator_weight_le_opNorm {α : Type*}
    [DecidableEq α] {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    {lam : ℝ} (hlam : 0 < lam) (i : α) :
    yosidaWeight lam (a i) ≤ ‖yosidaOperator ha lam‖ := by
  have h := (yosidaOperator ha lam).le_opNorm
    (lp.single 2 i 1)
  rw [yosidaOperator_single ha hlam] at h
  simp [norm_smul, lp.norm_single,
    abs_of_nonneg (yosidaWeight_nonneg hlam (ha i))] at h
  exact h

/-- **Kill: no bounded shadow.** For unbounded weights no
bounded operator agrees with `H` on its domain. -/
theorem no_bounded_eq_hamiltonian_of_unbounded {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hunb : ∀ C : ℝ, ∃ i, C < a i) :
    ¬ ∃ B : DiagHilbert α →L[ℝ] DiagHilbert α,
      ∀ x : (diagonalOperator a).domain,
        B x.1 = diagonalOperator a x := by
  classical
  rintro ⟨B, hB⟩
  obtain ⟨i, hi⟩ := hunb ‖B‖
  have h := hB ⟨lp.single 2 i 1,
    single_mem_diagonalDomain a i 1⟩
  rw [diagonalOperator_single] at h
  have hnorm := B.le_opNorm (lp.single 2 i 1)
  rw [h] at hnorm
  simp [norm_smul, lp.norm_single, abs_of_nonneg (ha i)]
    at hnorm
  linarith

/-- **Kill: no operator-norm limit (quotient).** For
unbounded weights `Q_t` has no limit in operator norm as
`t → 0⁺`, although it converges strongly on `Dom`. -/
theorem quotient_no_opNorm_limit_of_unbounded {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hunb : ∀ C : ℝ, ∃ i, C < a i) :
    ¬ ∃ B : DiagHilbert α →L[ℝ] DiagHilbert α,
      Tendsto (fun t => quotientOperator ha t)
        (𝓝[>] 0) (𝓝 B) := by
  rintro ⟨B, hB⟩
  apply no_bounded_eq_hamiltonian_of_unbounded ha hunb
  refine ⟨B, fun x => ?_⟩
  have h1 : Tendsto (fun t => quotientOperator ha t x.1)
      (𝓝[>] 0) (𝓝 (B x.1)) :=
    ((ContinuousLinearMap.apply ℝ (DiagHilbert α) x.1)
      |>.continuous.tendsto B).comp hB
  exact tendsto_nhds_unique h1
    (quotientOperator_tendsto_hamiltonian ha x)

/-- **Kill: no operator-norm limit (Yosida).** -/
theorem yosida_no_opNorm_limit_of_unbounded {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hunb : ∀ C : ℝ, ∃ i, C < a i) :
    ¬ ∃ B : DiagHilbert α →L[ℝ] DiagHilbert α,
      Tendsto (fun lam => yosidaOperator ha lam)
        atTop (𝓝 B) := by
  rintro ⟨B, hB⟩
  apply no_bounded_eq_hamiltonian_of_unbounded ha hunb
  refine ⟨B, fun x => ?_⟩
  have h1 : Tendsto (fun lam => yosidaOperator ha lam x.1)
      atTop (𝓝 (B x.1)) :=
    ((ContinuousLinearMap.apply ℝ (DiagHilbert α) x.1)
      |>.continuous.tendsto B).comp hB
  exact tendsto_nhds_unique h1
    (yosidaOperator_tendsto_hamiltonian ha x)

/-- **Kill: strong continuity is not norm continuity.**
For unbounded weights `‖S_t - 1‖ ≥ 1/2` for every `t > 0`. -/
theorem transferOperator_sub_one_norm_ge_of_unbounded
    {α : Type*} {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hunb : ∀ C : ℝ, ∃ i, C < a i)
    {t : ℝ} (ht : 0 < t) :
    (1 : ℝ) / 2 ≤ ‖transferOperator ha t - 1‖ := by
  classical
  obtain ⟨i, hi⟩ := hunb (Real.log 2 / t)
  have hta : Real.log 2 < t * a i := by
    have h := (div_lt_iff₀ ht).mp hi
    linarith [mul_comm t (a i)]
  have hexp : Real.exp (-t * a i) < 1 / 2 := by
    have h1 : Real.exp (-t * a i)
        < Real.exp (-Real.log 2) :=
      Real.exp_lt_exp.mpr (by linarith)
    have h2 : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    linarith
  have hcoord : |(transferOperator ha t - 1)
        (lp.single 2 i 1) i| ≤ ‖transferOperator ha t - 1‖ := by
    refine (lp.norm_apply_le_norm (p := (2 : ℝ≥0∞))
      (by norm_num)
      ((transferOperator ha t - 1)
        (lp.single 2 i (1 : ℝ))) i).trans ?_
    have h := (transferOperator ha t - 1).le_opNorm
      (lp.single 2 i (1 : ℝ))
    simpa [lp.norm_single, Real.norm_eq_abs] using h
  have hval : (transferOperator ha t - 1)
        (lp.single 2 i 1) i
      = Real.exp (-t * a i) - 1 := by
    simp [sub_apply, transferOperator_apply_apply ha ht.le]
  rw [hval, abs_of_neg (by
    have := Real.exp_pos (-t * a i)
    linarith)] at hcoord
  linarith [Real.exp_pos (-t * a i)]

theorem transferOperator_not_tendsto_one_of_unbounded
    {α : Type*} {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hunb : ∀ C : ℝ, ∃ i, C < a i) :
    ¬ Tendsto (fun t => transferOperator ha t)
      (𝓝[>] 0) (𝓝 1) := by
  intro h
  have hev := (Metric.tendsto_nhds.mp h) (1 / 4) (by norm_num)
  obtain ⟨t, ht1, ht2⟩ :=
    (hev.and self_mem_nhdsWithin).exists
  have hge := transferOperator_sub_one_norm_ge_of_unbounded
    ha hunb ht2
  rw [dist_eq_norm] at ht1
  linarith

/-- **Kill: `λ > 0` is essential.** At `λ = -aⱼ` there is
no right inverse of `λ + H` at all. -/
theorem no_rightInverse_of_add_eq_zero {α : Type*}
    {a : α → ℝ} {lam : ℝ} {j : α} (h : lam + a j = 0) :
    ¬ ∃ R : DiagHilbert α →L[ℝ] DiagHilbert α,
      ∀ x, ∃ hx : R x ∈ diagonalDomain a,
        lam • R x + diagonalOperator a ⟨R x, hx⟩ = x := by
  classical
  rintro ⟨R, hR⟩
  obtain ⟨hx, heq⟩ := hR (lp.single 2 j (1 : ℝ))
  have hcoord := congrArg (fun y : DiagHilbert α => y j) heq
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, diagonalOperator_apply_apply]
    at hcoord
  have hsingle : (lp.single 2 j (1 : ℝ) : DiagHilbert α) j = 1 := by simp
  rw [hsingle] at hcoord
  have : (lam + a j) * R (lp.single 2 j (1 : ℝ)) j = 1 := by
    linarith [hcoord]
  rw [h] at this
  simp at this

theorem no_rightInverse_zero_of_zero_weight {α : Type*}
    {a : α → ℝ} {j : α} (hj : a j = 0) :
    ¬ ∃ R : DiagHilbert α →L[ℝ] DiagHilbert α,
      ∀ x, ∃ hx : R x ∈ diagonalDomain a,
        (0 : ℝ) • R x + diagonalOperator a ⟨R x, hx⟩ = x :=
  no_rightInverse_of_add_eq_zero (by rw [hj]; simp)

/-! ## The bounded-weights opposite seat

When the weights are bounded the domain is everything and
recovery is even in operator norm; the kills above are
exactly the unbounded phenomenon. -/

theorem quotientWeight_sub_le {t a : ℝ} (ht : 0 < t)
    (ha : 0 ≤ a) : a - quotientWeight t a ≤ t * a ^ 2 := by
  have hu : 0 ≤ t * a := mul_nonneg ht.le ha
  have hexp : Real.exp (-t * a) ≤ (1 + t * a)⁻¹ := by
    rw [show -t * a = -(t * a) by ring, Real.exp_neg]
    refine inv_anti₀ (by linarith) ?_
    have h := Real.add_one_le_exp (t * a)
    linarith
  have h2 : (1 + t * a)⁻¹ ≤ 1 - t * a + (t * a) ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : (0:ℝ) < 1 + t * a)]
    nlinarith [mul_nonneg hu (sq_nonneg (t * a)),
      sq_nonneg (t * a)]
  have he : Real.exp (-t * a) ≤ 1 - t * a + (t * a) ^ 2 :=
    hexp.trans h2
  unfold quotientWeight
  have heq : a - (1 - Real.exp (-t * a)) / t
      = (t * a - 1 + Real.exp (-t * a)) / t := by
    field_simp
    ring
  rw [heq, div_le_iff₀ ht]
  nlinarith [he]

theorem yosidaWeight_sub_eq {lam a : ℝ} (hlam : 0 < lam)
    (ha : 0 ≤ a) :
    a - yosidaWeight lam a = a ^ 2 / (lam + a) := by
  have hne : lam + a ≠ 0 := by
    have := ha
    positivity
  unfold yosidaWeight
  field_simp
  ring

/-- `H` as a bounded operator when the weights are
bounded by `C`. -/
noncomputable def boundedHamiltonianOperator {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ i, a i ≤ C) :
    DiagHilbert α →L[ℝ] DiagHilbert α :=
  diagBoundedMultiplier hC (m := a)
    (fun i => by
      rw [abs_of_nonneg (ha i)]
      exact hbound i)

theorem boundedHamiltonianOperator_apply_apply {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ i, a i ≤ C)
    (x : DiagHilbert α) (i : α) :
    boundedHamiltonianOperator ha hC hbound x i
      = a i * x i :=
  diagBoundedMultiplier_apply_apply _ _ x i

theorem boundedHamiltonianOperator_eq_hamiltonian {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ i, a i ≤ C)
    (x : DiagHilbert α) (hx : x ∈ diagonalDomain a) :
    boundedHamiltonianOperator ha hC hbound x
      = diagonalOperator a ⟨x, hx⟩ := by
  ext i
  rw [boundedHamiltonianOperator_apply_apply,
    diagonalOperator_apply_apply]

theorem quotientOperator_sub_bounded_norm_le {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ i, a i ≤ C)
    {t : ℝ} (ht : 0 < t) :
    ‖quotientOperator ha t
        - boundedHamiltonianOperator ha hC hbound‖
      ≤ t * C ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg ht.le (sq_nonneg C)) fun x => ?_
  refine diagMultiplier_norm_le
    (mul_nonneg ht.le (sq_nonneg C))
    (m := fun i => quotientWeight t (a i) - a i)
    (fun i => ?_) x _ (fun i => ?_)
  · rw [abs_of_nonpos (by
      have := quotientWeight_le ht (ha i)
      linarith)]
    have h1 := quotientWeight_sub_le ht (ha i)
    have h2 : t * (a i) ^ 2 ≤ t * C ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (ha i) (hbound i) 2) ht.le
    linarith
  · simp [quotientOperator_apply_apply ha ht,
      boundedHamiltonianOperator_apply_apply, sub_mul]

theorem yosidaOperator_sub_bounded_norm_le {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ i, a i ≤ C)
    {lam : ℝ} (hlam : 0 < lam) :
    ‖yosidaOperator ha lam
        - boundedHamiltonianOperator ha hC hbound‖
      ≤ C ^ 2 / lam := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (div_nonneg (sq_nonneg C) hlam.le) fun x => ?_
  refine diagMultiplier_norm_le
    (div_nonneg (sq_nonneg C) hlam.le)
    (m := fun i => yosidaWeight lam (a i) - a i)
    (fun i => ?_) x _ (fun i => ?_)
  · rw [abs_of_nonpos (by
      have := yosidaWeight_le hlam (ha i)
      linarith), neg_sub, yosidaWeight_sub_eq hlam (ha i)]
    have h1 : (a i) ^ 2 / (lam + a i) ≤ C ^ 2 / (lam + a i) := by
      apply div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (ha i) (hbound i) 2)
      · have := ha i
        linarith
    have h2 : C ^ 2 / (lam + a i) ≤ C ^ 2 / lam := by
      apply div_le_div_of_nonneg_left (sq_nonneg C) hlam
      linarith [ha i]
    exact h1.trans h2
  · simp [yosidaOperator_apply_apply ha hlam,
      boundedHamiltonianOperator_apply_apply, sub_mul]

/-- Bounded weights: recovery in operator norm, both
quotient and Yosida. Contrast the unbounded kills. -/
theorem bounded_weights_opNorm_recovery {α : Type*}
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ i, a i ≤ C) :
    Tendsto (fun t => quotientOperator ha t)
        (𝓝[>] 0)
        (𝓝 (boundedHamiltonianOperator ha hC hbound))
      ∧ Tendsto (fun lam => yosidaOperator ha lam)
          atTop
          (𝓝 (boundedHamiltonianOperator ha hC hbound)) := by
  constructor
  · rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (h := fun t : ℝ => t * C ^ 2)
      tendsto_const_nhds ?_
      (Eventually.of_forall fun t => dist_nonneg) ?_
    · have h : Tendsto (fun t : ℝ => t * C ^ 2)
          (𝓝 0) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ => t * C ^ 2) := by
          fun_prop
        simpa using hc.tendsto 0
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [dist_eq_norm]
      exact quotientOperator_sub_bounded_norm_le ha hC hbound ht
  · rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (h := fun lam : ℝ => C ^ 2 / lam)
      tendsto_const_nhds ?_
      (Eventually.of_forall fun lam => dist_nonneg) ?_
    · exact Tendsto.div_atTop tendsto_const_nhds tendsto_id
    · filter_upwards [eventually_gt_atTop 0] with lam hlam
      rw [dist_eq_norm]
      exact yosidaOperator_sub_bounded_norm_le ha hC hbound hlam

/-! ## Occupation seat -/

theorem occupation_quotient_tendsto {ω : ℕ → ℝ}
    (hω : ∀ i, 0 ≤ ω i)
    (x : (completedHamiltonian ω).domain) :
    Tendsto (fun t => quotientOperator
        (occupationEnergy_nonneg hω) t x.1)
      (𝓝[>] 0) (𝓝 (completedHamiltonian ω x)) :=
  quotientOperator_tendsto_hamiltonian
    (occupationEnergy_nonneg hω) x

theorem occupation_yosida_tendsto {ω : ℕ → ℝ}
    (hω : ∀ i, 0 ≤ ω i)
    (x : (completedHamiltonian ω).domain) :
    Tendsto (fun lam => yosidaOperator
        (occupationEnergy_nonneg hω) lam x.1)
      atTop (𝓝 (completedHamiltonian ω x)) :=
  yosidaOperator_tendsto_hamiltonian
    (occupationEnergy_nonneg hω) x

/-- The vacuum is killed by `Q_t` and `Y_λ` (energy `0`),
while the transfer fixes it. -/
theorem occupation_vacuum_quotient_yosida {ω : ℕ → ℝ}
    (hω : ∀ i, 0 ≤ ω i) {t lam : ℝ} (ht : 0 < t)
    (hlam : 0 < lam) :
    quotientOperator (occupationEnergy_nonneg hω) t
        (lp.single 2 0 1) = 0
      ∧ yosidaOperator (occupationEnergy_nonneg hω) lam
          (lp.single 2 0 1) = 0
      ∧ transferOperator (occupationEnergy_nonneg hω) t
          (lp.single 2 0 1) = lp.single 2 0 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [quotientOperator_single _ ht,
      occupationEnergy_zero_config]
    simp [quotientWeight]
  · rw [yosidaOperator_single _ hlam,
      occupationEnergy_zero_config]
    simp [yosidaWeight]
  · ext c
    by_cases hc : c = 0
    · subst hc
      simp [transferOperator_apply_apply _ ht.le,
        occupationEnergy_zero_config]
    · simp [transferOperator_apply_apply _ ht.le,
        lp.single_apply, hc]

theorem occupation_single_quantum_quotient {ω : ℕ → ℝ}
    (hω : ∀ i, 0 ≤ ω i) {t : ℝ} (ht : 0 < t) (j : ℕ) :
    quotientOperator (occupationEnergy_nonneg hω) t
        (lp.single 2 (Finsupp.single j 1) 1)
      = quotientWeight t (ω j)
          • lp.single 2 (Finsupp.single j 1) 1 := by
  rw [quotientOperator_single _ ht, occupationEnergy_single]

theorem occupation_single_quantum_yosida {ω : ℕ → ℝ}
    (hω : ∀ i, 0 ≤ ω i) {lam : ℝ} (hlam : 0 < lam) (j : ℕ) :
    yosidaOperator (occupationEnergy_nonneg hω) lam
        (lp.single 2 (Finsupp.single j 1) 1)
      = yosidaWeight lam (ω j)
          • lp.single 2 (Finsupp.single j 1) 1 := by
  rw [yosidaOperator_single _ hlam, occupationEnergy_single]

/-! ## Assembled seat -/

/-- Assembled: strong continuity, generator recovery with
exact domain, resolvent spec, Yosida convergence, and the
no-limit / vector-killing kills, at the diagonal/completed
seat. NO CLAIM, dials 1/4. -/
theorem generator_recovery_seat {α : Type*} [DecidableEq α]
    {a : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam)
    (x : (diagonalOperator a).domain) (y : DiagHilbert α) :
    Tendsto (fun s => transferOperator ha s y)
        (𝓝[>] 0) (𝓝 y)
      ∧ Tendsto (fun s => quotientOperator ha s x.1)
          (𝓝[>] 0) (𝓝 (diagonalOperator a x))
      ∧ (transferSemigroup ha).genDom = diagonalDomain a
      ∧ (transferSemigroup ha).HasGen x.1
          (-(diagonalOperator a x))
      ∧ ResolventSpec (transferSemigroup ha) lam
          (resolventOperator ha lam)
      ∧ Set.range (resolventOperator ha lam)
          = (diagonalDomain a : Set (DiagHilbert α))
      ∧ Tendsto (fun mu => mu • resolventOperator ha mu y)
          atTop (𝓝 y)
      ∧ Tendsto (fun mu => yosidaOperator ha mu x.1)
          atTop (𝓝 (diagonalOperator a x))
      ∧ Tendsto (fun mu => yosidaTransferOperator ha mu t y)
          atTop (𝓝 (transferOperator ha t y))
      ∧ (quotientOperator ha t x.1 = 0
          ↔ diagonalOperator a x = 0)
      ∧ Function.Injective (transferOperator ha t)
      ∧ Function.Injective (resolventOperator ha lam)
      ∧ (∀ z : DiagHilbert α,
          (∃ w, Tendsto (fun s => quotientOperator ha s z)
            (𝓝[>] 0) (𝓝 w)) ↔ z ∈ diagonalDomain a)
      ∧ (∀ z : DiagHilbert α, z ∉ diagonalDomain a →
          Tendsto (fun s => ‖quotientOperator ha s z‖)
            (𝓝[>] 0) atTop
          ∧ Tendsto (fun mu => ‖yosidaOperator ha mu z‖)
              atTop atTop) := by
  exact ⟨transferOperator_tendsto_zero ha y,
    quotientOperator_tendsto_hamiltonian ha x,
    transferSemigroup_genDom_eq ha,
    transferSemigroup_hasGen_of_mem ha x,
    transferSemigroup_resolventSpec ha hlam,
    resolventOperator_range_eq_diagonalDomain ha hlam,
    lam_smul_resolventOperator_tendsto ha y,
    yosidaOperator_tendsto_hamiltonian ha x,
    yosidaTransferOperator_tendsto ha ht.le y,
    quotientOperator_eq_zero_iff_hamiltonian ha ht x,
    transferOperator_injective ha ht.le,
    resolventOperator_injective ha hlam,
    fun z => quotient_tendsto_iff_mem_diagonalDomain ha z,
    fun z hz =>
      ⟨quotientOperator_norm_tendsto_atTop_of_not_mem ha hz,
        yosidaOperator_norm_tendsto_atTop_of_not_mem ha hz⟩⟩

end ThetLogos
