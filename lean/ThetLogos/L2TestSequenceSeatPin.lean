import ThetLogos.WeylUnitarySeatPin

/-!
# ℓ² test sequences at the complex occupation seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledger 364 (`ComplexWeylMomentumSeatPin`) built the field
`φ(f) = a(f) + a†(f)` and momentum
`π(f) = (a(f) - a†(f)) / (2i)` for finite-support real test
sequences `f : ℕ →₀ ℝ`, with `[φ(f), π(g)] = i⟨f,g⟩` on the
finite-support core. Ledger 365 (`WeylUnitarySeatPin`) built
the Weyl displacement unitaries for finite-support test
sequences and named the frontier: Stone identification,
complex essential self-adjointness, `ℓ²` test sequences, OS
bundle, continuum field. This brick takes the `ℓ²` test
sequence piece, fence on its face.

The test space is now the real Hilbert space
`ℓ²(ℕ; ℝ)`: a test sequence `f` need not have finite
support, only `∑ᵢ fᵢ² < ∞`. The operators are built by
density from the finite-support seat: for `f ∈ ℓ²`, the
truncations `f_N` (modes `< N`) are finite-support, and on
vectors of bounded total occupation (`SupportedLE M`, the
finite-particle sectors) the finite-support operators obey
the sector estimates
`‖a(h)x‖² ≤ M‖h‖²‖x‖²`,
`‖a†(h)x‖² ≤ (M+1)‖h‖²‖x‖²`, hence
`‖φ(h)x‖, ‖π(h)x‖ ≤ 2√(M+1)‖h‖‖x‖`.
So `a(f)x`, `a†(f)x`, `φ(f)x`, `π(f)x` exist as norm limits
of the truncated operators, with continuity in the test
sequence at the same sector rate. The domain that carries
all of this is the finite-particle domain
`{x | ∃ M, SupportedLE M x}` — a dense submodule strictly
larger than the finite-support core — and it is preserved:
annihilation keeps the sector, creation/field/momentum
raise it by one. On that domain the full CCR algebra
extends by density/limits:
`[a(f), a†(g)] = ⟨f,g⟩`, `[a(f), a(g)] = [a†(f), a†(g)] = 0`,
`[φ(f), φ(g)] = [π(f), π(g)] = 0`,
`[φ(f), π(g)] = i⟨f,g⟩` for `f, g ∈ ℓ²`, as literal
compositions. The operators are formal adjoints of each
other there, `φ(f)`/`π(f)` are symmetric, linearity in the
test sequence and in the vector holds, the construction
agrees with the ledger-364 operators on finite-support test
sequences, and the vacuum two-point functions extend:
`a(f)Ω = 0`, `φ(f)Ω = a†(f)Ω`, `π(f)Ω = (i/2)a†(f)Ω`,
`‖φ(f)Ω‖² = ‖f‖²`, `‖π(f)Ω‖² = ‖f‖²/4`,
`⟨Ω, φ(f)φ(g)Ω⟩ = ⟨f,g⟩`, `⟨Ω, π(f)π(g)Ω⟩ = ⟨f,g⟩/4`,
`⟨Ω, φ(f)π(g)Ω⟩ = (i/2)⟨f,g⟩`,
`⟨Ω, π(f)φ(g)Ω⟩ = -(i/2)⟨f,g⟩`.

Kills at full volume, where the domains break: the
finite-support core is NOT preserved by `ℓ²` smearing —
for the exhibited `fᵢ = 2⁻ⁱ ∈ ℓ²` of infinite support,
`φ(f)Ω` and `π(f)Ω` have infinitely many nonzero
coordinates and lie outside the core, so the core alone
cannot carry literal compositions `φ(f)φ(g)` at `ℓ²`
smearing; the finite-particle sector domain is the honest
replacement, and it is still proper (not the whole space).
For `f ≠ 0` in `ℓ²`, `φ(f)` and `π(f)` remain unbounded
on their domain, so no bounded everywhere-defined operator
equals them and the bounded-exponential route stays
blocked. The constant sequence `1` is not in `ℓ²` and the
unsmeared vacuum image is not in `ℓ²` (ledger 364):
smearing with an `ℓ²` sequence is not optional, and
`ℓ²` is exactly where the vacuum image lands.

FENCE ON ITS FACE: real `ℓ²` test sequences at the
complexified completed occupation seat, operators on the
finite-particle sector domain only. This domain is a
domain of the operators as constructed by truncation
limits; it is NOT identified with the domain of the
closure of the finite-support operators, nor with the
domain of any self-adjoint extension. No essential
self-adjointness of `φ(f)`/`π(f)` for `ℓ²` `f` is claimed,
no Stone/functional-calculus identification of the
ledger-365 unitaries with `exp(iφ(f))`/`exp(iπ(f))` at
`ℓ²` smearing, no Weyl operators at `ℓ²` smearing are
constructed here, no OS bundle inhabited, no continuum
spacetime field, no represented-theory mass gap, NOT
continuum QFT/Yang--Mills/Clay. Euclidean covariance (E1)
stands.
FRONTIER: complex essential self-adjointness at `ℓ²`
smearing and the Stone identification, closure-domain
identification, Weyl unitaries at `ℓ²` smearing, OS
bundle / continuum represented field.
-/
open Filter Topology
open scoped LinearPMap ENNReal

namespace ThetLogos

/-! ## The real ℓ² test space -/

/-- Real `ℓ²` test sequences: square-summable real
sequences of modes, finite support not required. -/
noncomputable abbrev L2Test := lp (fun _ : ℕ => ℝ) 2

/-- The `ℓ²` pairing of test sequences,
`⟨f,g⟩ = ∑ᵢ fᵢ gᵢ`. -/
noncomputable def l2TestInner (f g : L2Test) : ℝ :=
  inner ℝ f g

theorem l2TestInner_eq_tsum (f g : L2Test) :
    l2TestInner f g = ∑' i, f i * g i := by
  rw [l2TestInner, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  simp [RCLike.inner_apply, mul_comm]

theorem summable_l2Test_mul (f g : L2Test) :
    Summable fun i => f i * g i := by
  have h := lp.summable_mul (p := (2 : ℝ≥0∞))
    (q := (2 : ℝ≥0∞))
    (by rw [show ((2 : ℝ≥0∞).toReal) = 2 by simp]
        exact ⟨by norm_num, by norm_num, by norm_num⟩) f g
  refine Summable.of_norm_bounded h fun i => ?_
  simp [Real.norm_eq_abs, abs_mul]

theorem summable_l2Test_sq (f : L2Test) :
    Summable fun i => (f i) ^ 2 := by
  have h := summable_l2Test_mul f f
  refine h.congr fun i => ?_
  ring

theorem l2TestInner_comm (f g : L2Test) :
    l2TestInner f g = l2TestInner g f := by
  rw [l2TestInner, l2TestInner, real_inner_comm]

theorem l2TestInner_add_left (f g h : L2Test) :
    l2TestInner (f + g) h
      = l2TestInner f h + l2TestInner g h := by
  rw [l2TestInner, l2TestInner, l2TestInner, inner_add_left]

theorem l2TestInner_add_right (f g h : L2Test) :
    l2TestInner f (g + h)
      = l2TestInner f g + l2TestInner f h := by
  rw [l2TestInner, l2TestInner, l2TestInner, inner_add_right]

theorem l2TestInner_smul_left (r : ℝ) (f g : L2Test) :
    l2TestInner (r • f) g = r * l2TestInner f g := by
  rw [l2TestInner, l2TestInner, inner_smul_left]
  simp

theorem l2TestInner_smul_right (r : ℝ) (f g : L2Test) :
    l2TestInner f (r • g) = r * l2TestInner f g := by
  rw [l2TestInner, l2TestInner, inner_smul_right]

theorem l2TestInner_zero_left (g : L2Test) :
    l2TestInner 0 g = 0 := by
  simp [l2TestInner]

theorem l2TestInner_zero_right (f : L2Test) :
    l2TestInner f 0 = 0 := by
  simp [l2TestInner]

theorem l2TestInner_sub_left (f g h : L2Test) :
    l2TestInner (f - g) h
      = l2TestInner f h - l2TestInner g h := by
  rw [l2TestInner, l2TestInner, l2TestInner, inner_sub_left]

theorem l2TestInner_sub_right (f g h : L2Test) :
    l2TestInner f (g - h)
      = l2TestInner f g - l2TestInner f h := by
  rw [l2TestInner, l2TestInner, l2TestInner, inner_sub_right]

theorem l2TestInner_self_nonneg (f : L2Test) :
    0 ≤ l2TestInner f f :=
  real_inner_self_nonneg

theorem l2TestInner_self_eq_zero_iff {f : L2Test} :
    l2TestInner f f = 0 ↔ f = 0 := by
  rw [l2TestInner, inner_self_eq_zero]

theorem norm_sq_l2Test (f : L2Test) :
    ‖f‖ ^ 2 = l2TestInner f f := by
  rw [l2TestInner, real_inner_self_eq_norm_sq]

theorem norm_sq_l2Test_eq_tsum (f : L2Test) :
    ‖f‖ ^ 2 = ∑' i, (f i) ^ 2 := by
  rw [norm_sq_l2Test, l2TestInner_eq_tsum]
  apply tsum_congr
  intro i
  ring

theorem l2TestInner_pos_of_ne_zero {f : L2Test}
    (hf : f ≠ 0) : 0 < l2TestInner f f :=
  lt_of_le_of_ne (l2TestInner_self_nonneg f)
    (fun h => hf (l2TestInner_self_eq_zero_iff.mp h.symm))

theorem abs_l2TestInner_le (f g : L2Test) :
    |l2TestInner f g| ≤ ‖f‖ * ‖g‖ :=
  abs_real_inner_le_norm f g

/-! ## Truncations and the finite-support embedding -/

/-- Truncation of an `ℓ²` test sequence to modes `< N`,
a finite-support test sequence. -/
noncomputable def truncTest (f : L2Test) (N : ℕ) :
    ℕ →₀ ℝ :=
  ∑ i ∈ Finset.range N, Finsupp.single i (f i)

theorem truncTest_apply (f : L2Test) (N i : ℕ) :
    truncTest f N i = if i < N then f i else 0 := by
  rw [truncTest, Finsupp.finset_sum_apply]
  by_cases hi : i < N
  · rw [if_pos hi, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Finsupp.single_apply, Ne.symm hji]
    · intro hcon
      exact absurd (Finset.mem_range.mpr hi) hcon
  · rw [if_neg hi]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    have hji : j ≠ i := by
      intro h
      exact hi (h ▸ hj)
    simp [Finsupp.single_apply, hji]

theorem truncTest_apply_of_lt {f : L2Test} {N i : ℕ}
    (hi : i < N) : truncTest f N i = f i := by
  rw [truncTest_apply, if_pos hi]

theorem truncTest_apply_of_le {f : L2Test} {N i : ℕ}
    (hi : N ≤ i) : truncTest f N i = 0 := by
  rw [truncTest_apply, if_neg (by omega)]

theorem truncTest_support_subset (f : L2Test) (N : ℕ) :
    (truncTest f N).support ⊆ Finset.range N := by
  intro i hi
  rw [Finsupp.mem_support_iff] at hi
  by_contra hcon
  rw [Finset.mem_range, not_lt] at hcon
  exact hi (truncTest_apply_of_le hcon)

theorem truncTest_add (f g : L2Test) (N : ℕ) :
    truncTest (f + g) N = truncTest f N + truncTest g N := by
  ext i
  simp only [Finsupp.add_apply, truncTest_apply,
    lp.coeFn_add, Pi.add_apply]
  by_cases hi : i < N <;> simp [hi]

theorem truncTest_sub (f g : L2Test) (N : ℕ) :
    truncTest (f - g) N = truncTest f N - truncTest g N := by
  ext i
  simp only [Finsupp.sub_apply, truncTest_apply,
    lp.coeFn_sub, Pi.sub_apply]
  by_cases hi : i < N <;> simp [hi]

theorem truncTest_smul (r : ℝ) (f : L2Test) (N : ℕ) :
    truncTest (r • f) N = r • truncTest f N := by
  ext i
  simp only [Finsupp.smul_apply, truncTest_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i < N <;> simp [hi]

theorem truncTest_zero (N : ℕ) :
    truncTest (0 : L2Test) N = 0 := by
  ext i
  rw [truncTest_apply]
  by_cases hi : i < N <;> simp [hi]

theorem truncTest_neg (f : L2Test) (N : ℕ) :
    truncTest (-f) N = -truncTest f N := by
  ext i
  simp only [Finsupp.neg_apply, truncTest_apply,
    lp.coeFn_neg, Pi.neg_apply]
  by_cases hi : i < N <;> simp [hi]

/-- Finite-support test sequences embed in `ℓ²`. -/
noncomputable def finiteToL2 (h : ℕ →₀ ℝ) : L2Test :=
  ⟨fun i => h i, by
    apply memℓp_gen
    apply summable_of_ne_finset_zero (s := h.support)
    intro i hi
    have hhi : h i = 0 := by
      by_contra hne
      exact hi (Finsupp.mem_support_iff.mpr hne)
    simp [hhi]⟩

theorem finiteToL2_apply (h : ℕ →₀ ℝ) (i : ℕ) :
    finiteToL2 h i = h i :=
  rfl

theorem finiteToL2_add (h k : ℕ →₀ ℝ) :
    finiteToL2 (h + k) = finiteToL2 h + finiteToL2 k := by
  ext i
  simp [finiteToL2_apply]

theorem finiteToL2_sub (h k : ℕ →₀ ℝ) :
    finiteToL2 (h - k) = finiteToL2 h - finiteToL2 k := by
  ext i
  simp [finiteToL2_apply]

theorem finiteToL2_smul (r : ℝ) (h : ℕ →₀ ℝ) :
    finiteToL2 (r • h) = r • finiteToL2 h := by
  ext i
  simp [finiteToL2_apply]

theorem finiteToL2_zero :
    finiteToL2 (0 : ℕ →₀ ℝ) = 0 := by
  ext i
  simp [finiteToL2_apply]

theorem finiteToL2_neg (h : ℕ →₀ ℝ) :
    finiteToL2 (-h) = -finiteToL2 h := by
  ext i
  simp [finiteToL2_apply]

theorem finiteToL2_injective :
    Function.Injective finiteToL2 := by
  intro h k hEq
  ext i
  have := congrArg (fun f : L2Test => f i) hEq
  simpa [finiteToL2_apply] using this

theorem finiteToL2_eq_zero_iff {h : ℕ →₀ ℝ} :
    finiteToL2 h = 0 ↔ h = 0 := by
  constructor
  · intro hEq
    have := finiteToL2_injective (hEq.trans finiteToL2_zero.symm)
    exact this
  · intro hEq
    rw [hEq, finiteToL2_zero]

theorem l2TestInner_finiteToL2 (h k : ℕ →₀ ℝ) :
    l2TestInner (finiteToL2 h) (finiteToL2 k)
      = testInner h k := by
  rw [l2TestInner_eq_tsum, testInner]
  symm
  refine (tsum_eq_sum (s := h.support) ?_).symm
  intro i hi
  have hhi : h i = 0 := by
    by_contra hne
    exact hi (Finsupp.mem_support_iff.mpr hne)
  simp [finiteToL2_apply, hhi]

theorem norm_sq_finiteToL2 (h : ℕ →₀ ℝ) :
    ‖finiteToL2 h‖ ^ 2 = testInner h h := by
  rw [norm_sq_l2Test, l2TestInner_finiteToL2]

theorem truncTest_finiteToL2 (h : ℕ →₀ ℝ) {N : ℕ}
    (hN : ∀ i ∈ h.support, i < N) :
    truncTest (finiteToL2 h) N = h := by
  ext i
  rw [truncTest_apply]
  by_cases hi : i < N
  · rw [if_pos hi, finiteToL2_apply]
  · rw [if_neg hi]
    symm
    by_contra hne
    have hmem : i ∈ h.support :=
      Finsupp.mem_support_iff.mpr hne
    exact hi (hN i hmem)

theorem exists_truncTest_finiteToL2 (h : ℕ →₀ ℝ) :
    ∃ N : ℕ, ∀ M ≥ N, truncTest (finiteToL2 h) M = h := by
  refine ⟨∑ i ∈ h.support, (i + 1), fun M hM => ?_⟩
  apply truncTest_finiteToL2
  intro i hi
  have hle : i + 1 ≤ ∑ j ∈ h.support, (j + 1) :=
    Finset.single_le_sum (fun j _ => Nat.zero_le _) hi
  omega

theorem finiteToL2_truncTest_apply (f : L2Test) (N i : ℕ) :
    finiteToL2 (truncTest f N) i
      = if i < N then f i else 0 := by
  rw [finiteToL2_apply, truncTest_apply]

theorem finiteToL2_truncTest_eq_sum_single (f : L2Test)
    (N : ℕ) :
    finiteToL2 (truncTest f N)
      = ∑ i ∈ Finset.range N, lp.single 2 i (f i) := by
  ext i
  rw [finiteToL2_truncTest_apply]
  simp only [lp.coeFn_sum, Finset.sum_apply]
  by_cases hi : i < N
  · rw [if_pos hi, Finset.sum_eq_single i]
    · simp [lp.single_apply]
    · intro j _ hji
      simp [lp.single_apply, Pi.single_eq_of_ne (Ne.symm hji)]
    · intro hcon
      exact absurd (Finset.mem_range.mpr hi) hcon
  · rw [if_neg hi]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    have hji : j ≠ i := by
      intro h
      exact hi (h ▸ hj)
    simp [lp.single_apply, Pi.single_apply, Ne.symm hji]

/-- Truncations converge to the `ℓ²` test sequence:
finite-support test sequences are dense in `ℓ²`. -/
theorem tendsto_finiteToL2_truncTest (f : L2Test) :
    Tendsto (fun N => finiteToL2 (truncTest f N))
      atTop (𝓝 f) := by
  have hsum := lp.hasSum_single (p := (2 : ℝ≥0∞))
    (by simp) f
  have htend : Tendsto
      (fun N => ∑ i ∈ Finset.range N, lp.single 2 i (f i))
      atTop (𝓝 f) :=
    hsum.tendsto_sum_nat
  refine htend.congr fun N => ?_
  rw [finiteToL2_truncTest_eq_sum_single]

theorem tendsto_norm_sub_truncTest_zero (f : L2Test) :
    Tendsto (fun N => ‖f - finiteToL2 (truncTest f N)‖)
      atTop (𝓝 0) := by
  have h := tendsto_finiteToL2_truncTest f
  have hdiff : Tendsto
      (fun N => f - finiteToL2 (truncTest f N))
      atTop (𝓝 (f - f)) :=
    tendsto_const_nhds.sub h
  rw [sub_self] at hdiff
  exact tendsto_zero_iff_norm_tendsto_zero.mp hdiff

theorem tendsto_testInner_truncTest (f g : L2Test) :
    Tendsto
      (fun N => testInner (truncTest f N) (truncTest g N))
      atTop (𝓝 (l2TestInner f g)) := by
  have hcont : Continuous fun p : L2Test × L2Test =>
      l2TestInner p.1 p.2 :=
    continuous_inner
  have h := (hcont.tendsto (f, g)).comp
    ((tendsto_finiteToL2_truncTest f).prodMk_nhds
      (tendsto_finiteToL2_truncTest g))
  refine h.congr fun N => ?_
  simp only [Function.comp_apply, l2TestInner_finiteToL2]

theorem testInner_truncTest_self_le (f : L2Test) (N : ℕ) :
    testInner (truncTest f N) (truncTest f N) ≤ ‖f‖ ^ 2 := by
  have hsum : testInner (truncTest f N) (truncTest f N)
      = ∑ i ∈ Finset.range N, (f i) ^ 2 := by
    rw [testInner]
    calc ∑ i ∈ (truncTest f N).support,
            truncTest f N i * truncTest f N i
        = ∑ i ∈ Finset.range N,
            truncTest f N i * truncTest f N i := by
          refine Finset.sum_subset
            (truncTest_support_subset f N) ?_
          intro i _ hnot
          rw [Finsupp.notMem_support_iff.mp hnot]
          simp
      _ = ∑ i ∈ Finset.range N, (f i) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [truncTest_apply_of_lt (Finset.mem_range.mp hi)]
          ring
  rw [hsum, norm_sq_l2Test_eq_tsum]
  exact (summable_l2Test_sq f).sum_le_tsum (Finset.range N)
    (fun i _ => by positivity)

theorem norm_finiteToL2_truncTest_le (f : L2Test) (N : ℕ) :
    ‖finiteToL2 (truncTest f N)‖ ≤ ‖f‖ := by
  have h := testInner_truncTest_self_le f N
  rw [← norm_sq_finiteToL2] at h
  have h2 := abs_le_of_sq_le_sq h (norm_nonneg f)
  rwa [abs_of_nonneg (norm_nonneg _)] at h2

theorem exists_finiteToL2_close (f : L2Test) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ h : ℕ →₀ ℝ, ‖f - finiteToL2 h‖ < ε := by
  have h := tendsto_norm_sub_truncTest_zero f
  rw [Metric.tendsto_atTop] at h
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨truncTest f N, by
    have := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      at this⟩

theorem finiteToL2_range_dense :
    Dense (Set.range finiteToL2) := by
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨h, hh⟩ := exists_finiteToL2_close f hε
  exact ⟨finiteToL2 h, ⟨h, rfl⟩, by
    rw [dist_eq_norm]
    exact hh⟩

/-! ## An exhibited ℓ² sequence of infinite support,
and the constant sequence kill -/

/-- The geometric test sequence `fᵢ = 2⁻ⁱ`: in `ℓ²`,
every coordinate nonzero, not finite-support. -/
noncomputable def geomTest : L2Test :=
  ⟨fun i => (1 / 2 : ℝ) ^ i, by
    apply memℓp_gen
    have hsum : Summable fun i : ℕ => ((1 / 4 : ℝ)) ^ i :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine hsum.congr fun i => ?_
    have h1 : ‖(1 / 2 : ℝ) ^ i‖ = (1 / 2 : ℝ) ^ i := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [h1, show ((2 : ℝ≥0∞).toReal) = 2 by simp,
      Real.rpow_two]
    rw [← pow_mul, mul_comm i 2, pow_mul]
    norm_num⟩

theorem geomTest_apply (i : ℕ) :
    geomTest i = (1 / 2 : ℝ) ^ i :=
  rfl

theorem geomTest_apply_ne_zero (i : ℕ) :
    geomTest i ≠ 0 := by
  rw [geomTest_apply]
  positivity

theorem geomTest_ne_zero : geomTest ≠ 0 := by
  intro h
  have := congrArg (fun f : L2Test => f 0) h
  simp [geomTest_apply] at this

theorem geomTest_not_mem_range_finiteToL2 :
    geomTest ∉ Set.range finiteToL2 := by
  rintro ⟨h, hh⟩
  obtain ⟨i, hi⟩ := h.support.exists_notMem
  have hcoord := congrArg (fun f : L2Test => f i) hh
  rw [finiteToL2_apply] at hcoord
  have hhi : h i = 0 :=
    Finsupp.notMem_support_iff.mp hi
  rw [hhi] at hcoord
  exact geomTest_apply_ne_zero i hcoord.symm

theorem norm_sq_geomTest :
    ‖geomTest‖ ^ 2 = 4 / 3 := by
  rw [norm_sq_l2Test_eq_tsum]
  have heq : (fun i => (geomTest i) ^ 2)
      = fun i => ((1 / 4 : ℝ)) ^ i := by
    funext i
    rw [geomTest_apply, ← pow_mul, mul_comm i 2, pow_mul]
    norm_num
  rw [heq, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- KILL: the constant sequence `1` is not in `ℓ²`;
unsmeared / non-`ℓ²` smearing does not land. -/
theorem not_memℓp_const_one :
    ¬ Memℓp (fun _ : ℕ => (1 : ℝ)) 2 := by
  intro h
  have hsum := h.summable (by simp)
  have hconst : Summable fun _ : ℕ => (1 : ℝ) := by
    refine hsum.congr fun i => ?_
    simp
  have htend := hconst.tendsto_atTop_zero
  have hle := htend.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨n, hn⟩ := hle.exists
  norm_num at hn

/-! ## The finite-particle sector domain -/

theorem supportedLE_add {M N : ℕ}
    {x y : ComplexOccupationHilbert}
    (hx : SupportedLE M x) (hy : SupportedLE N y) :
    SupportedLE (max M N) (x + y) := by
  intro c hc
  rw [lp.coeFn_add, Pi.add_apply,
    hx c (by omega), hy c (by omega), add_zero]

theorem supportedLE_sub {M N : ℕ}
    {x y : ComplexOccupationHilbert}
    (hx : SupportedLE M x) (hy : SupportedLE N y) :
    SupportedLE (max M N) (x - y) := by
  intro c hc
  rw [lp.coeFn_sub, Pi.sub_apply,
    hx c (by omega), hy c (by omega), sub_zero]

theorem supportedLE_smul {M : ℕ} (r : ℂ)
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    SupportedLE M (r • x) := by
  intro c hc
  rw [lp.coeFn_smul, Pi.smul_apply, hx c hc, smul_zero]

theorem supportedLE_neg {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    SupportedLE M (-x) := by
  intro c hc
  rw [lp.coeFn_neg, Pi.neg_apply, hx c hc, neg_zero]

theorem supportedLE_zero (M : ℕ) :
    SupportedLE M (0 : ComplexOccupationHilbert) := by
  intro c _
  simp

/-- The finite-particle domain: vectors supported on
configurations of some bounded total occupation. This is
the domain that carries `ℓ²` smearing; it strictly
contains the finite-support core. -/
noncomputable def finiteParticleDomain :
    Submodule ℂ ComplexOccupationHilbert where
  carrier := {x | ∃ M : ℕ, SupportedLE M x}
  zero_mem' := ⟨0, supportedLE_zero 0⟩
  add_mem' := by
    rintro x y ⟨M, hx⟩ ⟨N, hy⟩
    exact ⟨max M N, supportedLE_add hx hy⟩
  smul_mem' := by
    rintro r x ⟨M, hx⟩
    exact ⟨M, supportedLE_smul r hx⟩

theorem mem_finiteParticleDomain_iff
    {x : ComplexOccupationHilbert} :
    x ∈ finiteParticleDomain
      ↔ ∃ M : ℕ, SupportedLE M x :=
  Iff.rfl

theorem supportedLE_mem_finiteParticleDomain {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    x ∈ finiteParticleDomain :=
  ⟨M, hx⟩

theorem complexFinite_le_finiteParticleDomain :
    complexFiniteSupportDomain ≤ finiteParticleDomain := by
  intro x hx
  obtain ⟨M, hM⟩ := exists_supportedLE ⟨x, hx⟩
  exact ⟨M, hM⟩

theorem finiteParticleDomain_dense :
    Dense (finiteParticleDomain :
      Set ComplexOccupationHilbert) :=
  Dense.mono complexFinite_le_finiteParticleDomain
    complexFiniteSupportDomain_dense

theorem complexOccupationVacuum_mem_finiteParticleDomain :
    complexOccupationVacuum ∈ finiteParticleDomain :=
  complexFinite_le_finiteParticleDomain
    complexOccupationVacuum_mem_finiteSupportDomain

theorem supportedLE_vacuum :
    SupportedLE 0 complexOccupationVacuum := by
  intro c hc
  rw [complexOccupationVacuum, lp.single_apply]
  by_cases h : c = 0
  · subst h
    simp [totalOcc_zero] at hc
  · simp [Pi.single_eq_of_ne h]

theorem complexSingle_mem_finiteParticleDomain
    (c : ℕ →₀ ℕ) (z : ℂ) :
    lp.single 2 c z ∈ finiteParticleDomain :=
  complexFinite_le_finiteParticleDomain
    (complexSingle_mem_finiteSupportDomain c z)

theorem sum_apply_le_totalOcc (s : Finset ℕ)
    (c : ℕ →₀ ℕ) :
    ∑ i ∈ s, c i ≤ totalOcc c := by
  calc ∑ i ∈ s, c i
      ≤ ∑ i ∈ s ∪ c.support, c i :=
        Finset.sum_le_sum_of_subset_of_nonneg
          Finset.subset_union_left
          (fun i _ _ => Nat.zero_le _)
    _ = ∑ i ∈ c.support, c i := by
        refine (Finset.sum_subset Finset.subset_union_right
          ?_).symm
        intro i _ hi
        exact Finsupp.notMem_support_iff.mp hi
    _ = totalOcc c := rfl

/-- A sector vector lies in every finite-support smeared
weighted domain: the weight is bounded by `√(1+M)` on its
support. -/
theorem supportedLE_mem_complexSmearedDomain {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) (h : ℕ →₀ ℝ) :
    x ∈ complexSmearedDomain h := by
  rw [mem_complexSmearedDomain_iff]
  refine memℓp_config_of_norm_le
    (g := fun c => (Real.sqrt (1 + M) : ℂ) * x c) ?_ ?_
  · exact (lp.memℓp x).const_mul _
  · intro c
    by_cases hxc : x c = 0
    · simp [hxc]
    · have htot : totalOcc c ≤ M := by
        by_contra hcon
        exact hxc (hx c (by omega))
      have hsum_le : ∑ i ∈ h.support, (c i : ℝ)
          ≤ (M : ℝ) := by
        have h1 : ∑ i ∈ h.support, c i ≤ totalOcc c :=
          sum_apply_le_totalOcc h.support c
        have h2 : (∑ i ∈ h.support, c i : ℕ) ≤ M :=
          h1.trans htot
        have h3 : ((∑ i ∈ h.support, c i : ℕ) : ℝ)
            ≤ (M : ℝ) := by exact_mod_cast h2
        rwa [Nat.cast_sum] at h3
      have hsqrt : Real.sqrt
            (1 + ∑ i ∈ h.support, (c i : ℝ))
          ≤ Real.sqrt (1 + M) :=
        Real.sqrt_le_sqrt (by linarith)
      simp only [norm_mul, Complex.norm_real,
        Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _)

theorem supportedLE_mem_complexFieldDomainAt {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) (i : ℕ) :
    x ∈ complexFieldDomainAt i := by
  rw [mem_complexFieldDomainAt_iff]
  refine memℓp_config_of_norm_le
    (g := fun c => (Real.sqrt (1 + M) : ℂ) * x c) ?_ ?_
  · exact (lp.memℓp x).const_mul _
  · intro c
    by_cases hxc : x c = 0
    · simp [hxc]
    · have htot : totalOcc c ≤ M := by
        by_contra hcon
        exact hxc (hx c (by omega))
      have hci : (c i : ℝ) ≤ (M : ℝ) := by
        have h1 : c i ≤ M :=
          (apply_le_totalOcc c i).trans htot
        exact_mod_cast h1
      have hsqrt : Real.sqrt ((c i : ℝ) + 1)
          ≤ Real.sqrt (1 + M) :=
        Real.sqrt_le_sqrt (by linarith)
      simp only [norm_mul, Complex.norm_real,
        Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _)

theorem finiteParticleDomain_le_complexSmearedDomain
    (h : ℕ →₀ ℝ) :
    finiteParticleDomain ≤ complexSmearedDomain h := by
  rintro x ⟨M, hx⟩
  exact supportedLE_mem_complexSmearedDomain hx h

theorem finiteParticleDomain_le_complexFieldDomainAt
    (i : ℕ) :
    finiteParticleDomain ≤ complexFieldDomainAt i := by
  rintro x ⟨M, hx⟩
  exact supportedLE_mem_complexFieldDomainAt hx i

/-! ## Finite-support operators preserve sectors -/

theorem supportedLE_smearedCreation {M : ℕ}
    (h : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    SupportedLE (M + 1)
      (complexSmearedCreation h
        ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩) := by
  intro c hc
  rw [complexSmearedCreation_apply_apply,
    complexSmearedCreationFormula]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hci : c i = 0
  · simp [complexCreationFormulaAt, hci]
  · have hle : M < totalOcc (lowerAt i c) := by
      have h2 := totalOcc_lowerAt_add_le i c
      omega
    simp [complexCreationFormulaAt, hci, hx _ hle]

theorem supportedLE_smearedAnnihilation {M : ℕ}
    (h : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    SupportedLE M
      (complexSmearedAnnihilation h
        ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩) := by
  intro c hc
  rw [complexSmearedAnnihilation_apply_apply,
    complexSmearedAnnihilationFormula]
  apply Finset.sum_eq_zero
  intro i _
  have hle : M < totalOcc (raiseAt i c) := by
    rw [totalOcc_raiseAt]
    omega
  simp [complexAnnihilationFormulaAt, hx _ hle]

theorem supportedLE_succ {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) : SupportedLE (M + 1) x :=
  supportedLE_mono (Nat.le_succ M) hx

theorem supportedLE_smearedField {M : ℕ}
    (h : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    SupportedLE (M + 1)
      (complexSmearedField h
        ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩) := by
  rw [complexSmearedField_eq_add]
  simpa using supportedLE_add
    (supportedLE_smearedCreation h hx)
    (supportedLE_succ
      (supportedLE_smearedAnnihilation h hx))

theorem supportedLE_smearedMomentum {M : ℕ}
    (h : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    SupportedLE (M + 1)
      (complexSmearedMomentum h
        ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩) := by
  rw [complexSmearedMomentum_eq]
  apply supportedLE_smul
  simpa using supportedLE_sub
    (supportedLE_succ
      (supportedLE_smearedAnnihilation h hx))
    (supportedLE_smearedCreation h hx)

theorem smearedCreation_mem_finiteParticleDomain
    (h : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : x ∈ finiteParticleDomain) :
    complexSmearedCreation h
        ⟨x, finiteParticleDomain_le_complexSmearedDomain
          h hx⟩ ∈ finiteParticleDomain := by
  obtain ⟨M, hM⟩ := hx
  exact ⟨M + 1, supportedLE_smearedCreation h hM⟩

theorem smearedAnnihilation_mem_finiteParticleDomain
    (h : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : x ∈ finiteParticleDomain) :
    complexSmearedAnnihilation h
        ⟨x, finiteParticleDomain_le_complexSmearedDomain
          h hx⟩ ∈ finiteParticleDomain := by
  obtain ⟨M, hM⟩ := hx
  exact ⟨M, supportedLE_smearedAnnihilation h hM⟩

theorem smearedField_mem_finiteParticleDomain
    (h : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : x ∈ finiteParticleDomain) :
    complexSmearedField h
        ⟨x, finiteParticleDomain_le_complexSmearedDomain
          h hx⟩ ∈ finiteParticleDomain := by
  obtain ⟨M, hM⟩ := hx
  exact ⟨M + 1, supportedLE_smearedField h hM⟩

theorem smearedMomentum_mem_finiteParticleDomain
    (h : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : x ∈ finiteParticleDomain) :
    complexSmearedMomentum h
        ⟨x, finiteParticleDomain_le_complexSmearedDomain
          h hx⟩ ∈ finiteParticleDomain := by
  obtain ⟨M, hM⟩ := hx
  exact ⟨M + 1, supportedLE_smearedMomentum h hM⟩

/-! ## Linearity in the finite test sequence on sectors

Ledger 364 proved this on the finite-support core; the
coordinate proof is identical on a sector. -/

theorem smearedCreation_add_test_sector {M : ℕ}
    (h k : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    complexSmearedCreation (h + k)
        ⟨x, supportedLE_mem_complexSmearedDomain hx (h + k)⟩
      = complexSmearedCreation h
          ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩
        + complexSmearedCreation k
          ⟨x, supportedLE_mem_complexSmearedDomain hx k⟩ := by
  ext c
  simp only [complexSmearedCreation_apply_apply,
    lp.coeFn_add, Pi.add_apply]
  set s := (h + k).support ∪ h.support ∪ k.support with hs
  rw [complexSmearedCreationFormula_eq_sum_of_subset
      (f := h + k) (s := s)
      (Finset.Subset.trans Finset.subset_union_left
        Finset.subset_union_left),
    complexSmearedCreationFormula_eq_sum_of_subset
      (f := h) (s := s)
      (Finset.Subset.trans Finset.subset_union_right
        Finset.subset_union_left),
    complexSmearedCreationFormula_eq_sum_of_subset
      (f := k) (s := s) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finsupp.add_apply, Complex.ofReal_add, mul_add,
    mul_comm]

theorem smearedAnnihilation_add_test_sector {M : ℕ}
    (h k : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    complexSmearedAnnihilation (h + k)
        ⟨x, supportedLE_mem_complexSmearedDomain hx (h + k)⟩
      = complexSmearedAnnihilation h
          ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩
        + complexSmearedAnnihilation k
          ⟨x, supportedLE_mem_complexSmearedDomain hx k⟩ := by
  ext c
  simp only [complexSmearedAnnihilation_apply_apply,
    lp.coeFn_add, Pi.add_apply]
  set s := (h + k).support ∪ h.support ∪ k.support with hs
  rw [complexSmearedAnnihilationFormula_eq_sum_of_subset
      (f := h + k) (s := s)
      (Finset.Subset.trans Finset.subset_union_left
        Finset.subset_union_left),
    complexSmearedAnnihilationFormula_eq_sum_of_subset
      (f := h) (s := s)
      (Finset.Subset.trans Finset.subset_union_right
        Finset.subset_union_left),
    complexSmearedAnnihilationFormula_eq_sum_of_subset
      (f := k) (s := s) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finsupp.add_apply, Complex.ofReal_add, mul_add,
    mul_comm]

theorem smearedField_add_test_sector {M : ℕ}
    (h k : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    complexSmearedField (h + k)
        ⟨x, supportedLE_mem_complexSmearedDomain hx (h + k)⟩
      = complexSmearedField h
          ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩
        + complexSmearedField k
          ⟨x, supportedLE_mem_complexSmearedDomain hx k⟩ := by
  rw [complexSmearedField_eq_add, complexSmearedField_eq_add,
    complexSmearedField_eq_add,
    smearedCreation_add_test_sector h k hx,
    smearedAnnihilation_add_test_sector h k hx]
  abel

theorem smearedMomentum_add_test_sector {M : ℕ}
    (h k : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    complexSmearedMomentum (h + k)
        ⟨x, supportedLE_mem_complexSmearedDomain hx (h + k)⟩
      = complexSmearedMomentum h
          ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩
        + complexSmearedMomentum k
          ⟨x, supportedLE_mem_complexSmearedDomain hx k⟩ := by
  rw [complexSmearedMomentum_eq, complexSmearedMomentum_eq,
    complexSmearedMomentum_eq,
    smearedCreation_add_test_sector h k hx,
    smearedAnnihilation_add_test_sector h k hx]
  module

theorem smearedCreation_smul_test_sector {M : ℕ}
    (r : ℝ) (h : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    complexSmearedCreation (r • h)
        ⟨x, supportedLE_mem_complexSmearedDomain hx (r • h)⟩
      = (r : ℂ) • complexSmearedCreation h
          ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩ := by
  ext c
  simp only [complexSmearedCreation_apply_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [complexSmearedCreationFormula_eq_sum_of_subset
      (f := r • h) (s := h.support) Finsupp.support_smul,
    complexSmearedCreationFormula, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp
  ring

theorem smearedAnnihilation_smul_test_sector {M : ℕ}
    (r : ℝ) (h : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    complexSmearedAnnihilation (r • h)
        ⟨x, supportedLE_mem_complexSmearedDomain hx (r • h)⟩
      = (r : ℂ) • complexSmearedAnnihilation h
          ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩ := by
  ext c
  simp only [complexSmearedAnnihilation_apply_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [complexSmearedAnnihilationFormula_eq_sum_of_subset
      (f := r • h) (s := h.support) Finsupp.support_smul,
    complexSmearedAnnihilationFormula, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp
  ring

theorem smearedField_smul_test_sector {M : ℕ}
    (r : ℝ) (h : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    complexSmearedField (r • h)
        ⟨x, supportedLE_mem_complexSmearedDomain hx (r • h)⟩
      = (r : ℂ) • complexSmearedField h
          ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩ := by
  rw [complexSmearedField_eq_add, complexSmearedField_eq_add,
    smearedCreation_smul_test_sector r h hx,
    smearedAnnihilation_smul_test_sector r h hx, smul_add]

theorem smearedMomentum_smul_test_sector {M : ℕ}
    (r : ℝ) (h : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    complexSmearedMomentum (r • h)
        ⟨x, supportedLE_mem_complexSmearedDomain hx (r • h)⟩
      = (r : ℂ) • complexSmearedMomentum h
          ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩ := by
  rw [complexSmearedMomentum_eq, complexSmearedMomentum_eq,
    smearedCreation_smul_test_sector r h hx,
    smearedAnnihilation_smul_test_sector r h hx]
  module

theorem smearedCreation_zero_test_sector {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    complexSmearedCreation (0 : ℕ →₀ ℝ)
        ⟨x, supportedLE_mem_complexSmearedDomain hx 0⟩ = 0 := by
  ext c
  simp [complexSmearedCreation_apply_apply,
    complexSmearedCreationFormula]

theorem smearedAnnihilation_zero_test_sector {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    complexSmearedAnnihilation (0 : ℕ →₀ ℝ)
        ⟨x, supportedLE_mem_complexSmearedDomain hx 0⟩ = 0 := by
  ext c
  simp [complexSmearedAnnihilation_apply_apply,
    complexSmearedAnnihilationFormula]

theorem smearedField_zero_test_sector {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    complexSmearedField (0 : ℕ →₀ ℝ)
        ⟨x, supportedLE_mem_complexSmearedDomain hx 0⟩ = 0 := by
  rw [complexSmearedField_eq_add,
    smearedCreation_zero_test_sector hx,
    smearedAnnihilation_zero_test_sector hx, add_zero]

theorem smearedMomentum_zero_test_sector {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    complexSmearedMomentum (0 : ℕ →₀ ℝ)
        ⟨x, supportedLE_mem_complexSmearedDomain hx 0⟩ = 0 := by
  rw [complexSmearedMomentum_eq,
    smearedCreation_zero_test_sector hx,
    smearedAnnihilation_zero_test_sector hx]
  simp

theorem smearedCreation_sub_test_sector {M : ℕ}
    (h k : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    complexSmearedCreation (h - k)
        ⟨x, supportedLE_mem_complexSmearedDomain hx (h - k)⟩
      = complexSmearedCreation h
          ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩
        - complexSmearedCreation k
          ⟨x, supportedLE_mem_complexSmearedDomain hx k⟩ := by
  have hsub : h - k = h + (-1 : ℝ) • k := by
    ext i
    simp
    ring
  rw [hsub, smearedCreation_add_test_sector h ((-1 : ℝ) • k) hx,
    smearedCreation_smul_test_sector (-1) k hx]
  simp [sub_eq_add_neg]

theorem smearedAnnihilation_sub_test_sector {M : ℕ}
    (h k : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    complexSmearedAnnihilation (h - k)
        ⟨x, supportedLE_mem_complexSmearedDomain hx (h - k)⟩
      = complexSmearedAnnihilation h
          ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩
        - complexSmearedAnnihilation k
          ⟨x, supportedLE_mem_complexSmearedDomain hx k⟩ := by
  have hsub : h - k = h + (-1 : ℝ) • k := by
    ext i
    simp
    ring
  rw [hsub,
    smearedAnnihilation_add_test_sector h ((-1 : ℝ) • k) hx,
    smearedAnnihilation_smul_test_sector (-1) k hx]
  simp [sub_eq_add_neg]

theorem smearedField_sub_test_sector {M : ℕ}
    (h k : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    complexSmearedField (h - k)
        ⟨x, supportedLE_mem_complexSmearedDomain hx (h - k)⟩
      = complexSmearedField h
          ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩
        - complexSmearedField k
          ⟨x, supportedLE_mem_complexSmearedDomain hx k⟩ := by
  rw [complexSmearedField_eq_add, complexSmearedField_eq_add,
    complexSmearedField_eq_add,
    smearedCreation_sub_test_sector h k hx,
    smearedAnnihilation_sub_test_sector h k hx]
  abel

theorem smearedMomentum_sub_test_sector {M : ℕ}
    (h k : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    complexSmearedMomentum (h - k)
        ⟨x, supportedLE_mem_complexSmearedDomain hx (h - k)⟩
      = complexSmearedMomentum h
          ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩
        - complexSmearedMomentum k
          ⟨x, supportedLE_mem_complexSmearedDomain hx k⟩ := by
  rw [complexSmearedMomentum_eq, complexSmearedMomentum_eq,
    complexSmearedMomentum_eq,
    smearedCreation_sub_test_sector h k hx,
    smearedAnnihilation_sub_test_sector h k hx]
  module

/-! ## Sector estimates for finite-support smearing

The engine of the extension: on a sector of total
occupation `≤ M`, smeared operators are bounded by the
`ℓ²` norm of the test sequence, with a sector constant. -/

/-- Vector Cauchy--Schwarz for a finite real combination. -/
theorem norm_sum_smul_sq_le {ι : Type*} (s : Finset ι)
    (h : ι → ℝ) (v : ι → ComplexOccupationHilbert) :
    ‖∑ i ∈ s, (h i : ℂ) • v i‖ ^ 2
      ≤ (∑ i ∈ s, (h i) ^ 2) * (∑ i ∈ s, ‖v i‖ ^ 2) := by
  set w := ∑ i ∈ s, (h i : ℂ) • v i with hw
  by_cases hw0 : w = 0
  · rw [hw0]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    apply mul_nonneg <;> apply Finset.sum_nonneg <;>
      intro i _ <;> positivity
  · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hinner : ‖w‖ ^ 2
        ≤ ∑ i ∈ s, |h i| * (‖w‖ * ‖v i‖) := by
      have hself : inner ℂ w w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]
        simp
      have hexpand : inner ℂ w w
          = ∑ i ∈ s, (h i : ℂ) * inner ℂ w (v i) := by
        rw [hw, inner_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [inner_smul_right]
      have hnorm_eq : ‖w‖ ^ 2 = ‖inner ℂ w w‖ := by
        rw [hself]
        rw [Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      rw [hnorm_eq, hexpand]
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (norm_inner_le_norm w (v i)) (abs_nonneg _)
    have hcs : (∑ i ∈ s, |h i| * (‖w‖ * ‖v i‖)) ^ 2
        ≤ (∑ i ∈ s, (h i) ^ 2)
          * (∑ i ∈ s, (‖w‖ * ‖v i‖) ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq s
        (fun i => |h i|) (fun i => ‖w‖ * ‖v i‖)
      refine h.trans_eq ?_
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [sq_abs]
    have hfactor : (∑ i ∈ s, (‖w‖ * ‖v i‖) ^ 2)
        = ‖w‖ ^ 2 * ∑ i ∈ s, ‖v i‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hfactor] at hcs
    have hsq_le : (‖w‖ ^ 2) ^ 2
        ≤ (∑ i ∈ s, (h i) ^ 2)
          * (‖w‖ ^ 2 * ∑ i ∈ s, ‖v i‖ ^ 2) := by
      refine le_trans ?_ hcs
      apply pow_le_pow_left₀ (by positivity) hinner
    have hpos2 : (0 : ℝ) < ‖w‖ ^ 2 := by positivity
    have hcancel := le_of_mul_le_mul_left
      (a := ‖w‖ ^ 2) (by
        calc ‖w‖ ^ 2 * ‖w‖ ^ 2 = (‖w‖ ^ 2) ^ 2 := by ring
          _ ≤ (∑ i ∈ s, (h i) ^ 2)
              * (‖w‖ ^ 2 * ∑ i ∈ s, ‖v i‖ ^ 2) := hsq_le
          _ = ‖w‖ ^ 2 * ((∑ i ∈ s, (h i) ^ 2)
              * ∑ i ∈ s, ‖v i‖ ^ 2) := by ring) hpos2
    exact hcancel

theorem summable_occupation_mul_norm_sq {M : ℕ} (i : ℕ)
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    Summable fun c => (c i : ℝ) * ‖x c‖ ^ 2 := by
  refine Summable.of_nonneg_of_le
    (fun c => by positivity) (fun c => ?_)
    ((summable_norm_sq_apply x).mul_left (M : ℝ))
  by_cases hxc : x c = 0
  · simp [hxc]
  · have hci : (c i : ℝ) ≤ (M : ℝ) := by
      have htot : totalOcc c ≤ M := by
        by_contra hcon
        exact hxc (hx c (by omega))
      have h1 : c i ≤ M := (apply_le_totalOcc c i).trans htot
      exact_mod_cast h1
    exact mul_le_mul_of_nonneg_right hci (by positivity)

theorem supportedLE_annihilationAt {M : ℕ} (i : ℕ)
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    SupportedLE M (complexAnnihilationOperatorAt i
      ⟨x, supportedLE_mem_complexFieldDomainAt hx i⟩) := by
  intro d hd
  rw [complexAnnihilationOperatorAt_apply_apply,
    complexAnnihilationFormulaAt,
    hx (raiseAt i d) (by rw [totalOcc_raiseAt]; omega),
    mul_zero]

theorem creation_annihilation_coord_sector {M : ℕ}
    (i : ℕ) {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) (c : ℕ →₀ ℕ) :
    complexCreationOperatorAt i
        ⟨complexAnnihilationOperatorAt i
            ⟨x, supportedLE_mem_complexFieldDomainAt hx i⟩,
          supportedLE_mem_complexFieldDomainAt
            (supportedLE_annihilationAt i hx) i⟩ c
      = (c i : ℂ) * x c := by
  rw [complexCreationOperatorAt_apply_apply,
    complexCreationFormulaAt]
  by_cases hc : c i = 0
  · simp [hc]
  · simp only [hc, ↓reduceIte,
      complexAnnihilationOperatorAt_apply_apply,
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

theorem norm_annihilationAt_sq_eq_tsum {M : ℕ} (i : ℕ)
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    ‖complexAnnihilationOperatorAt i
        ⟨x, supportedLE_mem_complexFieldDomainAt hx i⟩‖ ^ 2
      = ∑' c, (c i : ℝ) * ‖x c‖ ^ 2 := by
  have hsumm := summable_occupation_mul_norm_sq i hx
  have hinner : inner ℂ
        (complexAnnihilationOperatorAt i
          ⟨x, supportedLE_mem_complexFieldDomainAt hx i⟩)
        (complexAnnihilationOperatorAt i
          ⟨x, supportedLE_mem_complexFieldDomainAt hx i⟩)
      = ((∑' c, (c i : ℝ) * ‖x c‖ ^ 2 : ℝ) : ℂ) := by
    have hadj := complexAnnihilationAt_creationAt_inner i
      ⟨x, supportedLE_mem_complexFieldDomainAt hx i⟩
      ⟨complexAnnihilationOperatorAt i
          ⟨x, supportedLE_mem_complexFieldDomainAt hx i⟩,
        supportedLE_mem_complexFieldDomainAt
          (supportedLE_annihilationAt i hx) i⟩
    rw [hadj, lp.inner_eq_tsum]
    conv_rhs => rw [← Complex.ofRealCLM_apply,
      Complex.ofRealCLM.map_tsum hsumm]
    apply tsum_congr
    intro c
    rw [creation_annihilation_coord_sector i hx c]
    have hsmul : (c i : ℂ) * x c = (c i : ℂ) • x c := by
      rw [smul_eq_mul]
    rw [hsmul, inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    simp [Complex.ofRealCLM_apply]
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
    (complexAnnihilationOperatorAt i
      ⟨x, supportedLE_mem_complexFieldDomainAt hx i⟩)
  rw [hinner] at h
  have hcast : ((‖complexAnnihilationOperatorAt i
        ⟨x, supportedLE_mem_complexFieldDomainAt hx i⟩‖ ^ 2
        : ℝ) : ℂ)
      = ((∑' c, (c i : ℝ) * ‖x c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact h.symm
  exact_mod_cast hcast

theorem sum_norm_annihilationAt_sq_le {M : ℕ}
    (s : Finset ℕ) {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    ∑ i ∈ s, ‖complexAnnihilationOperatorAt i
        ⟨x, supportedLE_mem_complexFieldDomainAt hx i⟩‖ ^ 2
      ≤ (M : ℝ) * ‖x‖ ^ 2 := by
  have hswap : ∑ i ∈ s, ‖complexAnnihilationOperatorAt i
        ⟨x, supportedLE_mem_complexFieldDomainAt hx i⟩‖ ^ 2
      = ∑' c, (∑ i ∈ s, (c i : ℝ)) * ‖x c‖ ^ 2 := by
    rw [Finset.sum_congr rfl
      (fun i _ => norm_annihilationAt_sq_eq_tsum i hx),
      ← Summable.tsum_finsetSum]
    · apply tsum_congr
      intro c
      rw [Finset.sum_mul]
    · intro i _
      exact summable_occupation_mul_norm_sq i hx
  rw [hswap, norm_sq_eq_tsum, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun c => ?_) ?_
    ((summable_norm_sq_apply x).mul_left (M : ℝ))
  · by_cases hxc : x c = 0
    · simp [hxc]
    · have htot : totalOcc c ≤ M := by
        by_contra hcon
        exact hxc (hx c (by omega))
      have hsum_le : ∑ i ∈ s, (c i : ℝ) ≤ (M : ℝ) := by
        have h1 : ∑ i ∈ s, c i ≤ totalOcc c :=
          sum_apply_le_totalOcc s c
        have h2 : (∑ i ∈ s, c i) ≤ M := h1.trans htot
        have h3 : ((∑ i ∈ s, c i : ℕ) : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast h2
        rwa [Nat.cast_sum] at h3
      exact mul_le_mul_of_nonneg_right hsum_le (by positivity)
  · refine Summable.of_nonneg_of_le
      (fun c => by
        apply mul_nonneg _ (by positivity)
        apply Finset.sum_nonneg
        intro i _
        exact Nat.cast_nonneg _)
      (fun c => ?_)
      ((summable_norm_sq_apply x).mul_left (M : ℝ))
    by_cases hxc : x c = 0
    · simp [hxc]
    · have htot : totalOcc c ≤ M := by
        by_contra hcon
        exact hxc (hx c (by omega))
      have hsum_le : ∑ i ∈ s, (c i : ℝ) ≤ (M : ℝ) := by
        have h1 : ∑ i ∈ s, c i ≤ totalOcc c :=
          sum_apply_le_totalOcc s c
        have h2 : (∑ i ∈ s, c i) ≤ M := h1.trans htot
        have h3 : ((∑ i ∈ s, c i : ℕ) : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast h2
        rwa [Nat.cast_sum] at h3
      exact mul_le_mul_of_nonneg_right hsum_le (by positivity)

theorem smearedAnnihilation_eq_sum_support_sector {M : ℕ}
    (h : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    complexSmearedAnnihilation h
        ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩
      = ∑ i ∈ h.support, (h i : ℂ)
          • complexAnnihilationOperatorAt i
            ⟨x, supportedLE_mem_complexFieldDomainAt hx i⟩ := by
  rw [complexSmearedAnnihilation_eq_sum_attach]
  exact Finset.sum_attach h.support
    (fun i => (h i : ℂ) • complexAnnihilationOperatorAt i
      ⟨x, supportedLE_mem_complexFieldDomainAt hx i⟩)

theorem smearedCreation_eq_sum_support_sector {M : ℕ}
    (h : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    complexSmearedCreation h
        ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩
      = ∑ i ∈ h.support, (h i : ℂ)
          • complexCreationOperatorAt i
            ⟨x, supportedLE_mem_complexFieldDomainAt hx i⟩ := by
  rw [complexSmearedCreation_eq_sum_attach]
  exact Finset.sum_attach h.support
    (fun i => (h i : ℂ) • complexCreationOperatorAt i
      ⟨x, supportedLE_mem_complexFieldDomainAt hx i⟩)

theorem testInner_self_eq_sum_sq (h : ℕ →₀ ℝ) :
    testInner h h = ∑ i ∈ h.support, (h i) ^ 2 := by
  rw [testInner]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Sector estimate, annihilation:
`‖a(h)x‖² ≤ M‖h‖²‖x‖²`. -/
theorem norm_smearedAnnihilation_sq_le_sector {M : ℕ}
    (h : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    ‖complexSmearedAnnihilation h
        ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩‖ ^ 2
      ≤ (M : ℝ) * testInner h h * ‖x‖ ^ 2 := by
  rw [smearedAnnihilation_eq_sum_support_sector h hx]
  refine (norm_sum_smul_sq_le h.support (fun i => h i)
    (fun i => complexAnnihilationOperatorAt i
      ⟨x, supportedLE_mem_complexFieldDomainAt hx i⟩)).trans ?_
  rw [← testInner_self_eq_sum_sq]
  have hnn : 0 ≤ testInner h h := testInner_self_nonneg h
  calc testInner h h
        * ∑ i ∈ h.support,
            ‖complexAnnihilationOperatorAt i
              ⟨x, supportedLE_mem_complexFieldDomainAt
                hx i⟩‖ ^ 2
      ≤ testInner h h * ((M : ℝ) * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (sum_norm_annihilationAt_sq_le h.support hx) hnn
    _ = (M : ℝ) * testInner h h * ‖x‖ ^ 2 := by ring

theorem norm_smearedAnnihilation_le_sector {M : ℕ}
    (h : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    ‖complexSmearedAnnihilation h
        ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩‖
      ≤ Real.sqrt (M + 1) * Real.sqrt (testInner h h)
        * ‖x‖ := by
  have hsq := norm_smearedAnnihilation_sq_le_sector h hx
  have hle : ‖complexSmearedAnnihilation h
        ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩‖ ^ 2
      ≤ (Real.sqrt (M + 1) * Real.sqrt (testInner h h)
          * ‖x‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (testInner_self_nonneg h)]
    refine hsq.trans ?_
    have hM : (M : ℝ) ≤ (M : ℝ) + 1 := by linarith
    have hprod : (M : ℝ) * testInner h h
        ≤ ((M : ℝ) + 1) * testInner h h :=
      mul_le_mul_of_nonneg_right hM (testInner_self_nonneg h)
    calc (M : ℝ) * testInner h h * ‖x‖ ^ 2
        ≤ ((M : ℝ) + 1) * testInner h h * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = ((M : ℝ) + 1) * testInner h h * ‖x‖ ^ 2 := rfl
  have h2 := abs_le_of_sq_le_sq hle (by positivity)
  rwa [abs_of_nonneg (norm_nonneg _)] at h2

/-- Sector estimate, creation:
`‖a†(h)x‖ ≤ √(M+1)‖h‖‖x‖`, by duality against the
annihilation estimate on the raised sector. -/
theorem norm_smearedCreation_le_sector {M : ℕ}
    (h : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    ‖complexSmearedCreation h
        ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩‖
      ≤ Real.sqrt (M + 1) * Real.sqrt (testInner h h)
        * ‖x‖ := by
  set y := complexSmearedCreation h
    ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩ with hy
  have hy_sector : SupportedLE (M + 1) y :=
    supportedLE_smearedCreation h hx
  by_cases hy0 : y = 0
  · rw [hy0]
    simp only [norm_zero]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)) (norm_nonneg _)
  · have hnorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hadjoint : inner ℂ y y
        = inner ℂ x (complexSmearedAnnihilation h
            ⟨y, supportedLE_mem_complexSmearedDomain
              hy_sector h⟩) :=
      complexSmearedCreation_annihilation_inner h
        ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩
        ⟨y, supportedLE_mem_complexSmearedDomain
          hy_sector h⟩
    have hnorm_eq : ‖y‖ ^ 2 = ‖inner ℂ y y‖ := by
      rw [inner_self_eq_norm_sq_to_K]
      simp
    have hbound' : ‖y‖ ^ 2
        ≤ ‖x‖ * (Real.sqrt (M + 1)
            * Real.sqrt (testInner h h) * ‖y‖) := by
      have hann_sq : ‖complexSmearedAnnihilation h
            ⟨y, supportedLE_mem_complexSmearedDomain
              hy_sector h⟩‖ ^ 2
          ≤ ((M : ℝ) + 1) * testInner h h * ‖y‖ ^ 2 := by
        have h2 := norm_smearedAnnihilation_sq_le_sector
          (M := M + 1) h hy_sector
        have hcast : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by
          push_cast
          ring
        rwa [hcast] at h2
      have hann_le : ‖complexSmearedAnnihilation h
            ⟨y, supportedLE_mem_complexSmearedDomain
              hy_sector h⟩‖
          ≤ Real.sqrt (M + 1) * Real.sqrt (testInner h h)
            * ‖y‖ := by
        have hle : ‖complexSmearedAnnihilation h
              ⟨y, supportedLE_mem_complexSmearedDomain
                hy_sector h⟩‖ ^ 2
            ≤ (Real.sqrt (M + 1)
                * Real.sqrt (testInner h h) * ‖y‖) ^ 2 := by
          rw [mul_pow, mul_pow,
            Real.sq_sqrt (by positivity : (0:ℝ) ≤ (M:ℝ) + 1),
            Real.sq_sqrt (testInner_self_nonneg h)]
          refine hann_sq.trans_eq ?_
          ring
        have h3 := abs_le_of_sq_le_sq hle (by positivity)
        rwa [abs_of_nonneg (norm_nonneg _)] at h3
      rw [hnorm_eq, hadjoint]
      refine (norm_inner_le_norm x _).trans ?_
      exact mul_le_mul_of_nonneg_left hann_le (norm_nonneg x)
    have hcancel : ‖y‖ * ‖y‖
        ≤ ‖y‖ * (Real.sqrt (M + 1)
            * Real.sqrt (testInner h h) * ‖x‖) := by
      calc ‖y‖ * ‖y‖ = ‖y‖ ^ 2 := by ring
        _ ≤ ‖x‖ * (Real.sqrt (M + 1)
              * Real.sqrt (testInner h h) * ‖y‖) := hbound'
        _ = ‖y‖ * (Real.sqrt (M + 1)
              * Real.sqrt (testInner h h) * ‖x‖) := by ring
    have := le_of_mul_le_mul_left hcancel hnorm_pos
    exact this

theorem norm_smearedCreation_sq_le_sector {M : ℕ}
    (h : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    ‖complexSmearedCreation h
        ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩‖ ^ 2
      ≤ ((M : ℝ) + 1) * testInner h h * ‖x‖ ^ 2 := by
  have hle := norm_smearedCreation_le_sector h hx
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  refine hsq.trans_eq ?_
  rw [mul_pow, mul_pow,
    Real.sq_sqrt (by positivity : (0:ℝ) ≤ (M:ℝ) + 1),
    Real.sq_sqrt (testInner_self_nonneg h)]

/-- Uniform sector constant for all four operators. -/
noncomputable def sectorConst (M : ℕ) : ℝ :=
  2 * Real.sqrt (M + 1)

theorem sectorConst_nonneg (M : ℕ) :
    0 ≤ sectorConst M := by
  rw [sectorConst]
  positivity

theorem sectorConst_pos (M : ℕ) :
    0 < sectorConst M := by
  rw [sectorConst]
  have : (0:ℝ) < Real.sqrt ((M:ℝ) + 1) :=
    Real.sqrt_pos.mpr (by positivity)
  positivity

theorem norm_smearedField_le_sector {M : ℕ}
    (h : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    ‖complexSmearedField h
        ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩‖
      ≤ sectorConst M * Real.sqrt (testInner h h) * ‖x‖ := by
  rw [complexSmearedField_eq_add]
  refine (norm_add_le _ _).trans ?_
  have h1 := norm_smearedCreation_le_sector h hx
  have h2 := norm_smearedAnnihilation_le_sector h hx
  rw [sectorConst]
  calc ‖complexSmearedCreation h
          ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩‖
        + ‖complexSmearedAnnihilation h
          ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩‖
      ≤ Real.sqrt (M + 1) * Real.sqrt (testInner h h) * ‖x‖
        + Real.sqrt (M + 1) * Real.sqrt (testInner h h)
          * ‖x‖ := add_le_add h1 h2
    _ = 2 * Real.sqrt (M + 1) * Real.sqrt (testInner h h)
          * ‖x‖ := by ring

theorem norm_smearedMomentum_le_sector {M : ℕ}
    (h : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    ‖complexSmearedMomentum h
        ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩‖
      ≤ sectorConst M * Real.sqrt (testInner h h) * ‖x‖ := by
  rw [complexSmearedMomentum_eq, norm_smul]
  have hnorm : ‖(-Complex.I / 2 : ℂ)‖ = 1 / 2 := by
    simp [norm_div]
  rw [hnorm]
  refine (mul_le_mul_of_nonneg_left
    (norm_sub_le _ _) (by norm_num)).trans ?_
  have h1 := norm_smearedAnnihilation_le_sector h hx
  have h2 := norm_smearedCreation_le_sector h hx
  rw [sectorConst]
  have hsum : ‖complexSmearedAnnihilation h
          ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩‖
        + ‖complexSmearedCreation h
          ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩‖
      ≤ 2 * Real.sqrt (M + 1) * Real.sqrt (testInner h h)
          * ‖x‖ := by
    calc ‖complexSmearedAnnihilation h
            ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩‖
          + ‖complexSmearedCreation h
            ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩‖
        ≤ Real.sqrt (M + 1) * Real.sqrt (testInner h h) * ‖x‖
          + Real.sqrt (M + 1) * Real.sqrt (testInner h h)
            * ‖x‖ := add_le_add h1 h2
      _ = 2 * Real.sqrt (M + 1) * Real.sqrt (testInner h h)
            * ‖x‖ := by ring
  calc 1 / 2 * (‖complexSmearedAnnihilation h
          ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩‖
        + ‖complexSmearedCreation h
          ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩‖)
      ≤ 1 / 2 * (2 * Real.sqrt (M + 1)
          * Real.sqrt (testInner h h) * ‖x‖) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ 2 * Real.sqrt (M + 1) * Real.sqrt (testInner h h)
          * ‖x‖ := by
        have hnn : 0 ≤ Real.sqrt ((M:ℝ) + 1)
            * Real.sqrt (testInner h h) * ‖x‖ := by positivity
        linarith

theorem norm_smearedCreation_le_sectorConst {M : ℕ}
    (h : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    ‖complexSmearedCreation h
        ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩‖
      ≤ sectorConst M * Real.sqrt (testInner h h) * ‖x‖ := by
  refine (norm_smearedCreation_le_sector h hx).trans ?_
  rw [sectorConst]
  have hnn : 0 ≤ Real.sqrt ((M:ℝ) + 1)
      * Real.sqrt (testInner h h) * ‖x‖ := by positivity
  have heq : Real.sqrt ((M:ℝ) + 1) * Real.sqrt (testInner h h)
        * ‖x‖
      = Real.sqrt ((M:ℝ) + 1) * Real.sqrt (testInner h h)
        * ‖x‖ := rfl
  calc Real.sqrt (M + 1) * Real.sqrt (testInner h h) * ‖x‖
      ≤ 2 * Real.sqrt (M + 1) * Real.sqrt (testInner h h)
          * ‖x‖ := by linarith [hnn]

theorem norm_smearedAnnihilation_le_sectorConst {M : ℕ}
    (h : ℕ →₀ ℝ) {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    ‖complexSmearedAnnihilation h
        ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩‖
      ≤ sectorConst M * Real.sqrt (testInner h h) * ‖x‖ := by
  refine (norm_smearedAnnihilation_le_sector h hx).trans ?_
  rw [sectorConst]
  have hnn : 0 ≤ Real.sqrt ((M:ℝ) + 1)
      * Real.sqrt (testInner h h) * ‖x‖ := by positivity
  calc Real.sqrt (M + 1) * Real.sqrt (testInner h h) * ‖x‖
      ≤ 2 * Real.sqrt (M + 1) * Real.sqrt (testInner h h)
          * ‖x‖ := by linarith [hnn]

/-! ## The ℓ² operators as truncation limits

Creation and annihilation share one construction: a
family of finite-support operators, linear in the test
sequence on sectors, sector-bounded by the `ℓ²` norm of
the test sequence, and raising the sector by at most one.
For such a family the truncated operators converge on
sectors when the test sequence is in `ℓ²`. -/

/-- A family of finite-support smeared operators with the
sector properties needed for `ℓ²` extension. -/
structure SmearedFamily where
  T : (ℕ →₀ ℝ) → ComplexOccupationHilbert →ₗ.[ℂ]
    ComplexOccupationHilbert
  domain_le : ∀ h : ℕ →₀ ℝ,
    finiteParticleDomain ≤ (T h).domain
  add_test : ∀ {M : ℕ} (h k : ℕ →₀ ℝ)
    {x : ComplexOccupationHilbert} (hx : SupportedLE M x),
    T (h + k) ⟨x, domain_le (h + k) ⟨M, hx⟩⟩
      = T h ⟨x, domain_le h ⟨M, hx⟩⟩
        + T k ⟨x, domain_le k ⟨M, hx⟩⟩
  smul_test : ∀ {M : ℕ} (r : ℝ) (h : ℕ →₀ ℝ)
    {x : ComplexOccupationHilbert} (hx : SupportedLE M x),
    T (r • h) ⟨x, domain_le (r • h) ⟨M, hx⟩⟩
      = (r : ℂ) • T h ⟨x, domain_le h ⟨M, hx⟩⟩
  zero_test : ∀ {M : ℕ}
    {x : ComplexOccupationHilbert} (hx : SupportedLE M x),
    T (0 : ℕ →₀ ℝ) ⟨x, domain_le 0 ⟨M, hx⟩⟩ = 0
  estimate : ∀ {M : ℕ} (h : ℕ →₀ ℝ)
    {x : ComplexOccupationHilbert} (hx : SupportedLE M x),
    ‖T h ⟨x, domain_le h ⟨M, hx⟩⟩‖
      ≤ Real.sqrt (M + 1) * Real.sqrt (testInner h h)
        * ‖x‖
  supportedLE_apply : ∀ {M : ℕ} (h : ℕ →₀ ℝ)
    {x : ComplexOccupationHilbert} (hx : SupportedLE M x),
    SupportedLE (M + 1) (T h ⟨x, domain_le h ⟨M, hx⟩⟩)

noncomputable abbrev creationFamily : SmearedFamily where
  T := complexSmearedCreation
  domain_le := finiteParticleDomain_le_complexSmearedDomain
  add_test := fun {M} h k {x} hx =>
    smearedCreation_add_test_sector h k hx
  smul_test := fun {M} r h {x} hx =>
    smearedCreation_smul_test_sector r h hx
  zero_test := fun {M} {x} hx =>
    smearedCreation_zero_test_sector hx
  estimate := fun {M} h {x} hx =>
    norm_smearedCreation_le_sector h hx
  supportedLE_apply := fun {M} h {x} hx =>
    supportedLE_smearedCreation h hx

noncomputable abbrev annihilationFamily : SmearedFamily where
  T := complexSmearedAnnihilation
  domain_le := finiteParticleDomain_le_complexSmearedDomain
  add_test := fun {M} h k {x} hx =>
    smearedAnnihilation_add_test_sector h k hx
  smul_test := fun {M} r h {x} hx =>
    smearedAnnihilation_smul_test_sector r h hx
  zero_test := fun {M} {x} hx =>
    smearedAnnihilation_zero_test_sector hx
  estimate := fun {M} h {x} hx =>
    norm_smearedAnnihilation_le_sector h hx
  supportedLE_apply := fun {M} h {x} hx =>
    supportedLE_succ
      (supportedLE_smearedAnnihilation h hx)

theorem SmearedFamily.sub_test (F : SmearedFamily)
    {M : ℕ} (h k : ℕ →₀ ℝ)
    {x : ComplexOccupationHilbert} (hx : SupportedLE M x) :
    F.T (h - k) ⟨x, F.domain_le (h - k) ⟨M, hx⟩⟩
      = F.T h ⟨x, F.domain_le h ⟨M, hx⟩⟩
        - F.T k ⟨x, F.domain_le k ⟨M, hx⟩⟩ := by
  have hsub : h - k = h + (-1 : ℝ) • k := by
    ext i
    simp
    ring
  rw [hsub, F.add_test h ((-1 : ℝ) • k) hx,
    F.smul_test (-1) k hx]
  simp [sub_eq_add_neg]

theorem sqrt_testInner_truncTest_le (f : L2Test) (N : ℕ) :
    Real.sqrt (testInner (truncTest f N) (truncTest f N))
      ≤ ‖f‖ := by
  have h := testInner_truncTest_self_le f N
  calc Real.sqrt (testInner (truncTest f N) (truncTest f N))
      ≤ Real.sqrt (‖f‖ ^ 2) := Real.sqrt_le_sqrt h
    _ = ‖f‖ := Real.sqrt_sq (norm_nonneg f)

theorem norm_sub_finiteToL2_truncTest_le (f : L2Test)
    (N : ℕ) :
    ‖finiteToL2 (truncTest f N) - f‖
      = ‖f - finiteToL2 (truncTest f N)‖ := by
  rw [norm_sub_rev]

/-- The truncated operators are Cauchy on a sector: the
sector estimate turns `ℓ²` convergence of truncations
into norm convergence of operators. -/
theorem SmearedFamily.cauchySeq_trunc (F : SmearedFamily)
    (f : L2Test) {M : ℕ} {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    CauchySeq fun N => F.T (truncTest f N)
      ⟨x, F.domain_le (truncTest f N) ⟨M, hx⟩⟩ := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  set C := Real.sqrt (M + 1) * ‖x‖ + 1 with hC
  have hCpos : 0 < C := by
    rw [hC]
    have : 0 ≤ Real.sqrt ((M:ℝ) + 1) * ‖x‖ := by positivity
    linarith
  have htend := tendsto_norm_sub_truncTest_zero f
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N₀, hN₀⟩ := htend (ε / (2 * C))
    (by positivity)
  refine ⟨N₀, fun n hn m hm => ?_⟩
  have hbound : ∀ N ≥ N₀,
      ‖f - finiteToL2 (truncTest f N)‖ < ε / (2 * C) := by
    intro N hN
    have h := hN₀ N hN
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (norm_nonneg _)] at h
  have hdiff_eq : F.T (truncTest f n)
        ⟨x, F.domain_le (truncTest f n) ⟨M, hx⟩⟩
      - F.T (truncTest f m)
        ⟨x, F.domain_le (truncTest f m) ⟨M, hx⟩⟩
      = F.T (truncTest f n - truncTest f m)
        ⟨x, F.domain_le (truncTest f n - truncTest f m)
          ⟨M, hx⟩⟩ :=
    (F.sub_test (truncTest f n) (truncTest f m) hx).symm
  have htest_norm : Real.sqrt
        (testInner (truncTest f n - truncTest f m)
          (truncTest f n - truncTest f m))
      = ‖finiteToL2 (truncTest f n)
          - finiteToL2 (truncTest f m)‖ := by
    rw [← finiteToL2_sub, ← norm_sq_finiteToL2]
    rw [Real.sqrt_sq (norm_nonneg _)]
  have htri : ‖finiteToL2 (truncTest f n)
        - finiteToL2 (truncTest f m)‖
      ≤ ‖f - finiteToL2 (truncTest f n)‖
        + ‖f - finiteToL2 (truncTest f m)‖ := by
    calc ‖finiteToL2 (truncTest f n)
            - finiteToL2 (truncTest f m)‖
        = ‖(finiteToL2 (truncTest f n) - f)
            + (f - finiteToL2 (truncTest f m))‖ := by
          congr 1
          abel
      _ ≤ ‖finiteToL2 (truncTest f n) - f‖
            + ‖f - finiteToL2 (truncTest f m)‖ :=
          norm_add_le _ _
      _ = ‖f - finiteToL2 (truncTest f n)‖
            + ‖f - finiteToL2 (truncTest f m)‖ := by
          rw [norm_sub_rev (finiteToL2 (truncTest f n)) f]
  rw [dist_eq_norm, hdiff_eq]
  refine lt_of_le_of_lt
    (b := C * (‖f - finiteToL2 (truncTest f n)‖
      + ‖f - finiteToL2 (truncTest f m)‖)) ?_ ?_
  · refine (F.estimate (truncTest f n - truncTest f m)
      hx).trans ?_
    rw [htest_norm]
    have hsqrt_nn : 0 ≤ Real.sqrt ((M:ℝ) + 1) := by positivity
    have hle : Real.sqrt (M + 1)
          * ‖finiteToL2 (truncTest f n)
              - finiteToL2 (truncTest f m)‖ * ‖x‖
        ≤ C * (‖f - finiteToL2 (truncTest f n)‖
            + ‖f - finiteToL2 (truncTest f m)‖) := by
      rw [hC]
      have h1 : Real.sqrt ((M:ℝ) + 1) * ‖x‖
          ≤ Real.sqrt ((M:ℝ) + 1) * ‖x‖ + 1 := by linarith
      have h2 : 0 ≤ ‖finiteToL2 (truncTest f n)
          - finiteToL2 (truncTest f m)‖ := norm_nonneg _
      refine (le_of_eq (show Real.sqrt (M + 1)
            * ‖finiteToL2 (truncTest f n)
                - finiteToL2 (truncTest f m)‖ * ‖x‖
          = (Real.sqrt ((M : ℝ) + 1) * ‖x‖)
            * ‖finiteToL2 (truncTest f n)
                - finiteToL2 (truncTest f m)‖ from by
          ring)).trans
        (mul_le_mul h1 htri h2 (by positivity))
    exact hle
  · have hCne : C ≠ 0 := hCpos.ne'
    have heq : C * (ε / (2 * C) + ε / (2 * C)) = ε := by
      field_simp
      norm_num
    refine lt_of_lt_of_eq ?_ heq
    apply mul_lt_mul_of_pos_left _ hCpos
    exact add_lt_add (hbound n hn) (hbound m hm)

theorem SmearedFamily.exists_tendsto_trunc
    (F : SmearedFamily) (f : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    ∃ y : ComplexOccupationHilbert,
      Tendsto (fun N => F.T (truncTest f N)
        ⟨x, F.domain_le (truncTest f N) ⟨M, hx⟩⟩)
        atTop (𝓝 y) :=
  cauchySeq_tendsto_of_complete (F.cauchySeq_trunc f hx)

/-- The `ℓ²`-smeared operator of a family, on the
finite-particle domain, as the truncation limit. -/
noncomputable abbrev l2FamilyOperator (F : SmearedFamily)
    (f : L2Test) :
    ComplexOccupationHilbert →ₗ.[ℂ]
      ComplexOccupationHilbert where
  domain := finiteParticleDomain
  toFun :=
    { toFun := fun x =>
        Classical.choose
          (F.exists_tendsto_trunc f
            (Classical.choose_spec x.2))
      map_add' := by
        intro x y
        obtain ⟨M, hx⟩ := x.2
        obtain ⟨N, hy⟩ := y.2
        have hxy : SupportedLE (max M N) (x.1 + y.1) :=
          supportedLE_add hx hy
        have htend_x := Classical.choose_spec
          (F.exists_tendsto_trunc f
            (Classical.choose_spec x.2))
        have htend_y := Classical.choose_spec
          (F.exists_tendsto_trunc f
            (Classical.choose_spec y.2))
        have htend_xy := Classical.choose_spec
          (F.exists_tendsto_trunc f
            (Classical.choose_spec (x + y).2))
        have hseq : (fun k => F.T (truncTest f k)
              ⟨(x + y).1, F.domain_le (truncTest f k)
                ⟨Classical.choose (x + y).2,
                  Classical.choose_spec (x + y).2⟩⟩)
            = fun k => F.T (truncTest f k)
                ⟨x.1, F.domain_le (truncTest f k)
                  ⟨Classical.choose x.2,
                    Classical.choose_spec x.2⟩⟩
              + F.T (truncTest f k)
                ⟨y.1, F.domain_le (truncTest f k)
                  ⟨Classical.choose y.2,
                    Classical.choose_spec y.2⟩⟩ := by
          funext k
          show F.T (truncTest f k)
              ⟨x.1 + y.1, _⟩
            = F.T (truncTest f k) ⟨x.1, _⟩
              + F.T (truncTest f k) ⟨y.1, _⟩
          exact complexPMap_apply_add (F.T (truncTest f k))
            _ _
        have htend_sum := htend_x.add htend_y
        rw [← hseq] at htend_sum
        exact tendsto_nhds_unique htend_xy htend_sum
      map_smul' := by
        intro r x
        have htend_x := Classical.choose_spec
          (F.exists_tendsto_trunc f
            (Classical.choose_spec x.2))
        have htend_rx := Classical.choose_spec
          (F.exists_tendsto_trunc f
            (Classical.choose_spec (r • x).2))
        have hseq : (fun k => F.T (truncTest f k)
              ⟨(r • x).1, F.domain_le (truncTest f k)
                ⟨Classical.choose (r • x).2,
                  Classical.choose_spec (r • x).2⟩⟩)
            = fun k => r • F.T (truncTest f k)
                ⟨x.1, F.domain_le (truncTest f k)
                  ⟨Classical.choose x.2,
                    Classical.choose_spec x.2⟩⟩ := by
          funext k
          show F.T (truncTest f k) ⟨r • x.1, _⟩
            = r • F.T (truncTest f k) ⟨x.1, _⟩
          exact complexPMap_apply_smul (F.T (truncTest f k))
            r _
        have htend_smul := htend_x.const_smul r
        rw [← hseq] at htend_smul
        have h := tendsto_nhds_unique htend_rx htend_smul
        simpa using h }

theorem l2FamilyOperator_domain (F : SmearedFamily)
    (f : L2Test) :
    (l2FamilyOperator F f).domain = finiteParticleDomain :=
  rfl

/-- Truncated finite-support operators converge to the
`ℓ²` operator on every sector. -/
theorem tendsto_trunc_l2FamilyOperator (F : SmearedFamily)
    (f : L2Test) {M : ℕ} {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    Tendsto (fun N => F.T (truncTest f N)
        ⟨x, F.domain_le (truncTest f N) ⟨M, hx⟩⟩)
      atTop (𝓝 (l2FamilyOperator F f
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩)) :=
  Classical.choose_spec
    (F.exists_tendsto_trunc f
      (Classical.choose_spec
        (supportedLE_mem_finiteParticleDomain hx)))

theorem l2FamilyOperator_apply_eq_of_tendsto
    (F : SmearedFamily) (f : L2Test) {M : ℕ}
    {x y : ComplexOccupationHilbert}
    (hx : SupportedLE M x)
    (hy : Tendsto (fun N => F.T (truncTest f N)
        ⟨x, F.domain_le (truncTest f N) ⟨M, hx⟩⟩)
      atTop (𝓝 y)) :
    l2FamilyOperator F f
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩ = y :=
  tendsto_nhds_unique
    (tendsto_trunc_l2FamilyOperator F f hx) hy

/-- Sector estimate for the `ℓ²` operator:
`‖T(f)x‖ ≤ √(M+1)‖f‖₂‖x‖`. -/
theorem norm_l2FamilyOperator_le (F : SmearedFamily)
    (f : L2Test) {M : ℕ} {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    ‖l2FamilyOperator F f
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩‖
      ≤ Real.sqrt (M + 1) * ‖f‖ * ‖x‖ := by
  have htend := (tendsto_trunc_l2FamilyOperator F f hx).norm
  refine le_of_tendsto_of_tendsto htend tendsto_const_nhds
    (Eventually.of_forall fun N => ?_)
  refine (F.estimate (truncTest f N) hx).trans ?_
  have hsqrt_le := sqrt_testInner_truncTest_le f N
  have hnn : 0 ≤ Real.sqrt ((M:ℝ) + 1) * ‖x‖ := by positivity
  calc Real.sqrt (M + 1)
        * Real.sqrt (testInner (truncTest f N)
            (truncTest f N)) * ‖x‖
      = (Real.sqrt ((M:ℝ) + 1) * ‖x‖)
        * Real.sqrt (testInner (truncTest f N)
            (truncTest f N)) := by ring
    _ ≤ (Real.sqrt ((M:ℝ) + 1) * ‖x‖) * ‖f‖ :=
        mul_le_mul_of_nonneg_left hsqrt_le hnn
    _ = Real.sqrt (M + 1) * ‖f‖ * ‖x‖ := by ring

theorem supportedLE_l2FamilyOperator (F : SmearedFamily)
    (f : L2Test) {M : ℕ} {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    SupportedLE (M + 1) (l2FamilyOperator F f
      ⟨x, supportedLE_mem_finiteParticleDomain hx⟩) := by
  intro c hc
  have htend := tendsto_apply_apply
    (tendsto_trunc_l2FamilyOperator F f hx) c
  have hzero : ∀ N, F.T (truncTest f N)
        ⟨x, F.domain_le (truncTest f N) ⟨M, hx⟩⟩ c = 0 :=
    fun N => F.supportedLE_apply (truncTest f N) hx c hc
  have htend0 : Tendsto (fun N => F.T (truncTest f N)
        ⟨x, F.domain_le (truncTest f N) ⟨M, hx⟩⟩ c)
      atTop (𝓝 0) := by
    simp only [hzero]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique htend htend0

theorem l2FamilyOperator_mem_finiteParticleDomain
    (F : SmearedFamily) (f : L2Test)
    {x : ComplexOccupationHilbert}
    (hx : x ∈ finiteParticleDomain) :
    l2FamilyOperator F f ⟨x, hx⟩ ∈ finiteParticleDomain := by
  obtain ⟨M, hM⟩ := hx
  exact ⟨M + 1, supportedLE_l2FamilyOperator F f hM⟩

theorem l2FamilyOperator_add_test (F : SmearedFamily)
    (f g : L2Test) {M : ℕ} {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2FamilyOperator F (f + g)
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
      = l2FamilyOperator F f
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
        + l2FamilyOperator F g
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩ := by
  apply l2FamilyOperator_apply_eq_of_tendsto F (f + g) hx
  have hseq : (fun N => F.T (truncTest (f + g) N)
        ⟨x, F.domain_le (truncTest (f + g) N) ⟨M, hx⟩⟩)
      = fun N => F.T (truncTest f N)
            ⟨x, F.domain_le (truncTest f N) ⟨M, hx⟩⟩
          + F.T (truncTest g N)
            ⟨x, F.domain_le (truncTest g N) ⟨M, hx⟩⟩ := by
    funext N
    rw [truncTest_add]
    exact F.add_test (truncTest f N) (truncTest g N) hx
  rw [hseq]
  exact (tendsto_trunc_l2FamilyOperator F f hx).add
    (tendsto_trunc_l2FamilyOperator F g hx)

theorem l2FamilyOperator_smul_test (F : SmearedFamily)
    (r : ℝ) (f : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2FamilyOperator F (r • f)
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
      = (r : ℂ) • l2FamilyOperator F f
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩ := by
  apply l2FamilyOperator_apply_eq_of_tendsto F (r • f) hx
  have hseq : (fun N => F.T (truncTest (r • f) N)
        ⟨x, F.domain_le (truncTest (r • f) N) ⟨M, hx⟩⟩)
      = fun N => (r : ℂ) • F.T (truncTest f N)
            ⟨x, F.domain_le (truncTest f N) ⟨M, hx⟩⟩ := by
    funext N
    rw [truncTest_smul]
    exact F.smul_test r (truncTest f N) hx
  rw [hseq]
  exact (tendsto_trunc_l2FamilyOperator F f hx).const_smul
    (r : ℂ)

theorem l2FamilyOperator_zero_test (F : SmearedFamily)
    {M : ℕ} {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2FamilyOperator F (0 : L2Test)
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩ = 0 := by
  apply l2FamilyOperator_apply_eq_of_tendsto F 0 hx
  have hseq : (fun N => F.T (truncTest (0 : L2Test) N)
        ⟨x, F.domain_le (truncTest (0 : L2Test) N)
          ⟨M, hx⟩⟩)
      = fun _ => (0 : ComplexOccupationHilbert) := by
    funext N
    rw [truncTest_zero]
    exact F.zero_test hx
  rw [hseq]
  exact tendsto_const_nhds

theorem l2FamilyOperator_sub_test (F : SmearedFamily)
    (f g : L2Test) {M : ℕ} {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2FamilyOperator F (f - g)
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
      = l2FamilyOperator F f
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
        - l2FamilyOperator F g
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩ := by
  have hsub : f - g = f + (-1 : ℝ) • g := by
    ext i
    simp
    ring
  rw [hsub, l2FamilyOperator_add_test F f ((-1 : ℝ) • g) hx,
    l2FamilyOperator_smul_test F (-1) g hx]
  simp [sub_eq_add_neg]

theorem l2FamilyOperator_neg_test (F : SmearedFamily)
    (f : L2Test) {M : ℕ} {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2FamilyOperator F (-f)
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
      = -l2FamilyOperator F f
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩ := by
  have hneg : -f = (-1 : ℝ) • f := by
    ext i
    simp
  rw [hneg, l2FamilyOperator_smul_test F (-1) f hx]
  simp

/-- Continuity in the test sequence, sector rate:
`‖T(f)x - T(g)x‖ ≤ √(M+1)‖f-g‖₂‖x‖`. -/
theorem norm_l2FamilyOperator_sub_le (F : SmearedFamily)
    (f g : L2Test) {M : ℕ} {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    ‖l2FamilyOperator F f
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
      - l2FamilyOperator F g
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩‖
      ≤ Real.sqrt (M + 1) * ‖f - g‖ * ‖x‖ := by
  rw [← l2FamilyOperator_sub_test F f g hx]
  exact norm_l2FamilyOperator_le F (f - g) hx

theorem continuous_l2FamilyOperator_apply (F : SmearedFamily)
    {M : ℕ} {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    Continuous fun f : L2Test => l2FamilyOperator F f
      ⟨x, supportedLE_mem_finiteParticleDomain hx⟩ := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero
    (g := fun e : L2Test =>
      (Real.sqrt ((M : ℝ) + 1) * ‖x‖) * ‖e - f‖)
    (fun _ => norm_nonneg _) (fun g => ?_) ?_
  · exact (norm_l2FamilyOperator_sub_le F g f hx).trans_eq
      (by ring)
  · have hcont : Continuous fun g : L2Test => ‖g - f‖ :=
      continuous_norm.comp
        (continuous_id.sub continuous_const)
    have h : Tendsto (fun g : L2Test => ‖g - f‖)
        (𝓝 f) (𝓝 0) := by
      have h2 := hcont.tendsto f
      simpa using h2
    have h3 := h.const_mul (Real.sqrt ((M:ℝ) + 1) * ‖x‖)
    simpa [mul_assoc] using h3

theorem l2FamilyOperator_finiteToL2 (F : SmearedFamily)
    (h : ℕ →₀ ℝ) {M : ℕ} {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2FamilyOperator F (finiteToL2 h)
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
      = F.T h ⟨x, F.domain_le h ⟨M, hx⟩⟩ := by
  apply l2FamilyOperator_apply_eq_of_tendsto F
    (finiteToL2 h) hx
  obtain ⟨N₀, hN₀⟩ := exists_truncTest_finiteToL2 h
  apply tendsto_atTop_of_eventually_const (i₀ := N₀)
  intro N hN
  rw [hN₀ N hN]

/-! ## Creation, annihilation, field, momentum at ℓ²
smearing -/

/-- Smeared creation `a†(f)` for `f ∈ ℓ²`, on the
finite-particle domain. -/
noncomputable abbrev l2Creation (f : L2Test) :
    ComplexOccupationHilbert →ₗ.[ℂ]
      ComplexOccupationHilbert :=
  l2FamilyOperator creationFamily f

/-- Smeared annihilation `a(f)` for `f ∈ ℓ²`, on the
finite-particle domain. -/
noncomputable abbrev l2Annihilation (f : L2Test) :
    ComplexOccupationHilbert →ₗ.[ℂ]
      ComplexOccupationHilbert :=
  l2FamilyOperator annihilationFamily f

theorem l2Creation_domain (f : L2Test) :
    (l2Creation f).domain = finiteParticleDomain :=
  rfl

theorem l2Annihilation_domain (f : L2Test) :
    (l2Annihilation f).domain = finiteParticleDomain :=
  rfl

theorem tendsto_trunc_l2Creation (f : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    Tendsto (fun N => complexSmearedCreation
        (truncTest f N)
        ⟨x, supportedLE_mem_complexSmearedDomain hx
          (truncTest f N)⟩)
      atTop (𝓝 (l2Creation f
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩)) :=
  tendsto_trunc_l2FamilyOperator creationFamily f hx

theorem tendsto_trunc_l2Annihilation (f : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    Tendsto (fun N => complexSmearedAnnihilation
        (truncTest f N)
        ⟨x, supportedLE_mem_complexSmearedDomain hx
          (truncTest f N)⟩)
      atTop (𝓝 (l2Annihilation f
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩)) :=
  tendsto_trunc_l2FamilyOperator annihilationFamily f hx

theorem norm_l2Creation_le (f : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    ‖l2Creation f
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩‖
      ≤ Real.sqrt (M + 1) * ‖f‖ * ‖x‖ :=
  norm_l2FamilyOperator_le creationFamily f hx

theorem norm_l2Annihilation_le (f : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    ‖l2Annihilation f
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩‖
      ≤ Real.sqrt (M + 1) * ‖f‖ * ‖x‖ :=
  norm_l2FamilyOperator_le annihilationFamily f hx

theorem supportedLE_l2Creation (f : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    SupportedLE (M + 1) (l2Creation f
      ⟨x, supportedLE_mem_finiteParticleDomain hx⟩) :=
  supportedLE_l2FamilyOperator creationFamily f hx

theorem supportedLE_l2Annihilation (f : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    SupportedLE M (l2Annihilation f
      ⟨x, supportedLE_mem_finiteParticleDomain hx⟩) := by
  intro c hc
  have htend := tendsto_apply_apply
    (tendsto_trunc_l2Annihilation f hx) c
  have hzero : ∀ N, complexSmearedAnnihilation
        (truncTest f N)
        ⟨x, supportedLE_mem_complexSmearedDomain hx
          (truncTest f N)⟩ c = 0 :=
    fun N => supportedLE_smearedAnnihilation
      (truncTest f N) hx c hc
  have htend0 : Tendsto (fun N =>
        complexSmearedAnnihilation (truncTest f N)
          ⟨x, supportedLE_mem_complexSmearedDomain hx
            (truncTest f N)⟩ c)
      atTop (𝓝 0) := by
    simp only [hzero]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique htend htend0

theorem l2Creation_mem_finiteParticleDomain (f : L2Test)
    {x : ComplexOccupationHilbert}
    (hx : x ∈ finiteParticleDomain) :
    l2Creation f ⟨x, hx⟩ ∈ finiteParticleDomain :=
  l2FamilyOperator_mem_finiteParticleDomain
    creationFamily f hx

theorem l2Annihilation_mem_finiteParticleDomain
    (f : L2Test) {x : ComplexOccupationHilbert}
    (hx : x ∈ finiteParticleDomain) :
    l2Annihilation f ⟨x, hx⟩ ∈ finiteParticleDomain :=
  l2FamilyOperator_mem_finiteParticleDomain
    annihilationFamily f hx

theorem l2Creation_add_test (f g : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2Creation (f + g)
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
      = l2Creation f
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
        + l2Creation g
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩ :=
  l2FamilyOperator_add_test creationFamily f g hx

theorem l2Annihilation_add_test (f g : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2Annihilation (f + g)
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
      = l2Annihilation f
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
        + l2Annihilation g
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩ :=
  l2FamilyOperator_add_test annihilationFamily f g hx

theorem l2Creation_smul_test (r : ℝ) (f : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2Creation (r • f)
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
      = (r : ℂ) • l2Creation f
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩ :=
  l2FamilyOperator_smul_test creationFamily r f hx

theorem l2Annihilation_smul_test (r : ℝ) (f : L2Test)
    {M : ℕ} {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2Annihilation (r • f)
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
      = (r : ℂ) • l2Annihilation f
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩ :=
  l2FamilyOperator_smul_test annihilationFamily r f hx

theorem l2Creation_sub_test (f g : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2Creation (f - g)
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
      = l2Creation f
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
        - l2Creation g
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩ :=
  l2FamilyOperator_sub_test creationFamily f g hx

theorem l2Annihilation_sub_test (f g : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2Annihilation (f - g)
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
      = l2Annihilation f
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
        - l2Annihilation g
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩ :=
  l2FamilyOperator_sub_test annihilationFamily f g hx

theorem l2Creation_zero_test {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2Creation (0 : L2Test)
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩ = 0 :=
  l2FamilyOperator_zero_test creationFamily hx

theorem l2Annihilation_zero_test {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2Annihilation (0 : L2Test)
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩ = 0 :=
  l2FamilyOperator_zero_test annihilationFamily hx

theorem norm_l2Creation_sub_le (f g : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    ‖l2Creation f
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
      - l2Creation g
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩‖
      ≤ Real.sqrt (M + 1) * ‖f - g‖ * ‖x‖ :=
  norm_l2FamilyOperator_sub_le creationFamily f g hx

theorem norm_l2Annihilation_sub_le (f g : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    ‖l2Annihilation f
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
      - l2Annihilation g
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩‖
      ≤ Real.sqrt (M + 1) * ‖f - g‖ * ‖x‖ :=
  norm_l2FamilyOperator_sub_le annihilationFamily f g hx

theorem continuous_l2Creation_apply {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    Continuous fun f : L2Test => l2Creation f
      ⟨x, supportedLE_mem_finiteParticleDomain hx⟩ :=
  continuous_l2FamilyOperator_apply creationFamily hx

theorem continuous_l2Annihilation_apply {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    Continuous fun f : L2Test => l2Annihilation f
      ⟨x, supportedLE_mem_finiteParticleDomain hx⟩ :=
  continuous_l2FamilyOperator_apply annihilationFamily hx

theorem l2Creation_finiteToL2 (h : ℕ →₀ ℝ) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2Creation (finiteToL2 h)
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
      = complexSmearedCreation h
          ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩ :=
  l2FamilyOperator_finiteToL2 creationFamily h hx

theorem l2Annihilation_finiteToL2 (h : ℕ →₀ ℝ) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2Annihilation (finiteToL2 h)
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
      = complexSmearedAnnihilation h
          ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩ :=
  l2FamilyOperator_finiteToL2 annihilationFamily h hx

/-- The field `φ(f) = a(f) + a†(f)` for `f ∈ ℓ²`, on the
finite-particle domain. -/
noncomputable abbrev l2Field (f : L2Test) :
    ComplexOccupationHilbert →ₗ.[ℂ]
      ComplexOccupationHilbert where
  domain := finiteParticleDomain
  toFun :=
    { toFun := fun x => l2Creation f x + l2Annihilation f x
      map_add' := by
        intro x y
        show l2Creation f (x + y) + l2Annihilation f (x + y)
          = (l2Creation f x + l2Annihilation f x)
            + (l2Creation f y + l2Annihilation f y)
        have h1 : l2Creation f (x + y)
            = l2Creation f x + l2Creation f y :=
          map_add (l2Creation f).toFun x y
        have h2 : l2Annihilation f (x + y)
            = l2Annihilation f x + l2Annihilation f y :=
          map_add (l2Annihilation f).toFun x y
        rw [h1, h2]
        abel
      map_smul' := by
        intro r x
        show l2Creation f (r • x) + l2Annihilation f (r • x)
          = r • (l2Creation f x + l2Annihilation f x)
        have h1 : l2Creation f (r • x)
            = r • l2Creation f x :=
          map_smul (l2Creation f).toFun r x
        have h2 : l2Annihilation f (r • x)
            = r • l2Annihilation f x :=
          map_smul (l2Annihilation f).toFun r x
        rw [h1, h2, smul_add] }

/-- The momentum `π(f) = (a(f) - a†(f)) / (2i)` for
`f ∈ ℓ²`, on the finite-particle domain. -/
noncomputable abbrev l2Momentum (f : L2Test) :
    ComplexOccupationHilbert →ₗ.[ℂ]
      ComplexOccupationHilbert where
  domain := finiteParticleDomain
  toFun :=
    { toFun := fun x =>
        (-Complex.I / 2)
          • (l2Annihilation f x - l2Creation f x)
      map_add' := by
        intro x y
        show (-Complex.I / 2)
            • (l2Annihilation f (x + y)
              - l2Creation f (x + y))
          = (-Complex.I / 2)
              • (l2Annihilation f x - l2Creation f x)
            + (-Complex.I / 2)
              • (l2Annihilation f y - l2Creation f y)
        have h1 : l2Annihilation f (x + y)
            = l2Annihilation f x + l2Annihilation f y :=
          map_add (l2Annihilation f).toFun x y
        have h2 : l2Creation f (x + y)
            = l2Creation f x + l2Creation f y :=
          map_add (l2Creation f).toFun x y
        rw [h1, h2]
        module
      map_smul' := by
        intro r x
        show (-Complex.I / 2)
            • (l2Annihilation f (r • x)
              - l2Creation f (r • x))
          = r • ((-Complex.I / 2)
              • (l2Annihilation f x - l2Creation f x))
        have h1 : l2Annihilation f (r • x)
            = r • l2Annihilation f x :=
          map_smul (l2Annihilation f).toFun r x
        have h2 : l2Creation f (r • x)
            = r • l2Creation f x :=
          map_smul (l2Creation f).toFun r x
        rw [h1, h2]
        module }

theorem l2Field_domain (f : L2Test) :
    (l2Field f).domain = finiteParticleDomain :=
  rfl

theorem l2Momentum_domain (f : L2Test) :
    (l2Momentum f).domain = finiteParticleDomain :=
  rfl

theorem l2Field_apply (f : L2Test)
    (x : finiteParticleDomain) :
    l2Field f x = l2Creation f x + l2Annihilation f x :=
  rfl

theorem l2Momentum_apply (f : L2Test)
    (x : finiteParticleDomain) :
    l2Momentum f x
      = (-Complex.I / 2)
        • (l2Annihilation f x - l2Creation f x) :=
  rfl

theorem supportedLE_l2Field (f : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    SupportedLE (M + 1) (l2Field f
      ⟨x, supportedLE_mem_finiteParticleDomain hx⟩) := by
  rw [l2Field_apply]
  simpa using supportedLE_add (supportedLE_l2Creation f hx)
    (supportedLE_succ
      (supportedLE_l2Annihilation f hx))

theorem supportedLE_l2Momentum (f : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    SupportedLE (M + 1) (l2Momentum f
      ⟨x, supportedLE_mem_finiteParticleDomain hx⟩) := by
  rw [l2Momentum_apply]
  apply supportedLE_smul
  simpa using supportedLE_sub
    (supportedLE_succ
      (supportedLE_l2Annihilation f hx))
    (supportedLE_l2Creation f hx)

theorem l2Field_mem_finiteParticleDomain (f : L2Test)
    {x : ComplexOccupationHilbert}
    (hx : x ∈ finiteParticleDomain) :
    l2Field f ⟨x, hx⟩ ∈ finiteParticleDomain := by
  obtain ⟨M, hM⟩ := hx
  exact ⟨M + 1, supportedLE_l2Field f hM⟩

theorem l2Momentum_mem_finiteParticleDomain (f : L2Test)
    {x : ComplexOccupationHilbert}
    (hx : x ∈ finiteParticleDomain) :
    l2Momentum f ⟨x, hx⟩ ∈ finiteParticleDomain := by
  obtain ⟨M, hM⟩ := hx
  exact ⟨M + 1, supportedLE_l2Momentum f hM⟩

theorem norm_l2Field_le (f : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    ‖l2Field f
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩‖
      ≤ sectorConst M * ‖f‖ * ‖x‖ := by
  rw [l2Field_apply, sectorConst]
  refine (norm_add_le _ _).trans ?_
  calc ‖l2Creation f
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩‖
        + ‖l2Annihilation f
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩‖
      ≤ Real.sqrt (M + 1) * ‖f‖ * ‖x‖
        + Real.sqrt (M + 1) * ‖f‖ * ‖x‖ :=
        add_le_add (norm_l2Creation_le f hx)
          (norm_l2Annihilation_le f hx)
    _ = 2 * Real.sqrt (M + 1) * ‖f‖ * ‖x‖ := by ring

theorem norm_l2Momentum_le (f : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    ‖l2Momentum f
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩‖
      ≤ sectorConst M * ‖f‖ * ‖x‖ := by
  rw [l2Momentum_apply, norm_smul, sectorConst]
  have hnorm : ‖(-Complex.I / 2 : ℂ)‖ = 1 / 2 := by
    simp [norm_div]
  rw [hnorm]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _)
    (by norm_num)).trans ?_
  have hsum : ‖l2Annihilation f
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩‖
        + ‖l2Creation f
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩‖
      ≤ 2 * Real.sqrt (M + 1) * ‖f‖ * ‖x‖ := by
    calc ‖l2Annihilation f
            ⟨x, supportedLE_mem_finiteParticleDomain hx⟩‖
          + ‖l2Creation f
            ⟨x, supportedLE_mem_finiteParticleDomain hx⟩‖
        ≤ Real.sqrt (M + 1) * ‖f‖ * ‖x‖
          + Real.sqrt (M + 1) * ‖f‖ * ‖x‖ :=
          add_le_add (norm_l2Annihilation_le f hx)
            (norm_l2Creation_le f hx)
      _ = 2 * Real.sqrt (M + 1) * ‖f‖ * ‖x‖ := by ring
  calc 1 / 2 * (‖l2Annihilation f
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩‖
        + ‖l2Creation f
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩‖)
      ≤ 1 / 2 * (2 * Real.sqrt (M + 1) * ‖f‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ 2 * Real.sqrt (M + 1) * ‖f‖ * ‖x‖ := by
        have hnn : 0 ≤ Real.sqrt ((M:ℝ) + 1) * ‖f‖ * ‖x‖ := by
          positivity
        linarith

theorem l2Field_add_test (f g : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2Field (f + g)
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
      = l2Field f
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
        + l2Field g
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩ := by
  rw [l2Field_apply, l2Field_apply, l2Field_apply,
    l2Creation_add_test f g hx,
    l2Annihilation_add_test f g hx]
  abel

theorem l2Momentum_add_test (f g : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2Momentum (f + g)
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
      = l2Momentum f
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
        + l2Momentum g
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩ := by
  rw [l2Momentum_apply, l2Momentum_apply, l2Momentum_apply,
    l2Creation_add_test f g hx,
    l2Annihilation_add_test f g hx]
  module

theorem l2Field_smul_test (r : ℝ) (f : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2Field (r • f)
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
      = (r : ℂ) • l2Field f
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩ := by
  rw [l2Field_apply, l2Field_apply,
    l2Creation_smul_test r f hx,
    l2Annihilation_smul_test r f hx, smul_add]

theorem l2Momentum_smul_test (r : ℝ) (f : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2Momentum (r • f)
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
      = (r : ℂ) • l2Momentum f
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩ := by
  rw [l2Momentum_apply, l2Momentum_apply,
    l2Creation_smul_test r f hx,
    l2Annihilation_smul_test r f hx]
  module

theorem l2Field_sub_test (f g : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2Field (f - g)
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
      = l2Field f
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
        - l2Field g
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩ := by
  rw [l2Field_apply, l2Field_apply, l2Field_apply,
    l2Creation_sub_test f g hx,
    l2Annihilation_sub_test f g hx]
  abel

theorem l2Momentum_sub_test (f g : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2Momentum (f - g)
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
      = l2Momentum f
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
        - l2Momentum g
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩ := by
  rw [l2Momentum_apply, l2Momentum_apply, l2Momentum_apply,
    l2Creation_sub_test f g hx,
    l2Annihilation_sub_test f g hx]
  module

theorem l2Field_zero_test {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2Field (0 : L2Test)
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩ = 0 := by
  rw [l2Field_apply, l2Creation_zero_test hx,
    l2Annihilation_zero_test hx, add_zero]

theorem l2Momentum_zero_test {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2Momentum (0 : L2Test)
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩ = 0 := by
  rw [l2Momentum_apply, l2Creation_zero_test hx,
    l2Annihilation_zero_test hx]
  simp

theorem norm_l2Field_sub_le (f g : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    ‖l2Field f
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
      - l2Field g
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩‖
      ≤ sectorConst M * ‖f - g‖ * ‖x‖ := by
  rw [← l2Field_sub_test f g hx]
  exact norm_l2Field_le (f - g) hx

theorem norm_l2Momentum_sub_le (f g : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    ‖l2Momentum f
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
      - l2Momentum g
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩‖
      ≤ sectorConst M * ‖f - g‖ * ‖x‖ := by
  rw [← l2Momentum_sub_test f g hx]
  exact norm_l2Momentum_le (f - g) hx

theorem continuous_l2Field_apply {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    Continuous fun f : L2Test => l2Field f
      ⟨x, supportedLE_mem_finiteParticleDomain hx⟩ := by
  have h : (fun f : L2Test => l2Field f
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩)
      = fun f => l2Creation f
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
        + l2Annihilation f
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩ := by
    funext f
    rw [l2Field_apply]
  rw [h]
  exact (continuous_l2Creation_apply hx).add
    (continuous_l2Annihilation_apply hx)

theorem continuous_l2Momentum_apply {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    Continuous fun f : L2Test => l2Momentum f
      ⟨x, supportedLE_mem_finiteParticleDomain hx⟩ := by
  have h : (fun f : L2Test => l2Momentum f
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩)
      = fun f => (-Complex.I / 2)
          • (l2Annihilation f
              ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
            - l2Creation f
              ⟨x, supportedLE_mem_finiteParticleDomain hx⟩) := by
    funext f
    rw [l2Momentum_apply]
  rw [h]
  exact ((continuous_l2Annihilation_apply hx).sub
    (continuous_l2Creation_apply hx)).const_smul (-Complex.I / 2)

theorem tendsto_trunc_l2Field (f : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    Tendsto (fun N => complexSmearedField (truncTest f N)
        ⟨x, supportedLE_mem_complexSmearedDomain hx
          (truncTest f N)⟩)
      atTop (𝓝 (l2Field f
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩)) := by
  have hseq : (fun N => complexSmearedField (truncTest f N)
        ⟨x, supportedLE_mem_complexSmearedDomain hx
          (truncTest f N)⟩)
      = fun N => complexSmearedCreation (truncTest f N)
            ⟨x, supportedLE_mem_complexSmearedDomain hx
              (truncTest f N)⟩
          + complexSmearedAnnihilation (truncTest f N)
            ⟨x, supportedLE_mem_complexSmearedDomain hx
              (truncTest f N)⟩ := by
    funext N
    rw [complexSmearedField_eq_add]
  rw [hseq, l2Field_apply]
  exact (tendsto_trunc_l2Creation f hx).add
    (tendsto_trunc_l2Annihilation f hx)

theorem tendsto_trunc_l2Momentum (f : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    Tendsto (fun N => complexSmearedMomentum (truncTest f N)
        ⟨x, supportedLE_mem_complexSmearedDomain hx
          (truncTest f N)⟩)
      atTop (𝓝 (l2Momentum f
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩)) := by
  have hseq : (fun N => complexSmearedMomentum
        (truncTest f N)
        ⟨x, supportedLE_mem_complexSmearedDomain hx
          (truncTest f N)⟩)
      = fun N => (-Complex.I / 2)
          • (complexSmearedAnnihilation (truncTest f N)
              ⟨x, supportedLE_mem_complexSmearedDomain hx
                (truncTest f N)⟩
            - complexSmearedCreation (truncTest f N)
              ⟨x, supportedLE_mem_complexSmearedDomain hx
                (truncTest f N)⟩) := by
    funext N
    rw [complexSmearedMomentum_eq]
  rw [hseq, l2Momentum_apply]
  exact ((tendsto_trunc_l2Annihilation f hx).sub
    (tendsto_trunc_l2Creation f hx)).const_smul (-Complex.I / 2)

theorem l2Field_finiteToL2 (h : ℕ →₀ ℝ) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2Field (finiteToL2 h)
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
      = complexSmearedField h
          ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩ := by
  rw [l2Field_apply, l2Creation_finiteToL2 h hx,
    l2Annihilation_finiteToL2 h hx,
    complexSmearedField_eq_add]

theorem l2Momentum_finiteToL2 (h : ℕ →₀ ℝ) {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2Momentum (finiteToL2 h)
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
      = complexSmearedMomentum h
          ⟨x, supportedLE_mem_complexSmearedDomain hx h⟩ := by
  rw [l2Momentum_apply, l2Creation_finiteToL2 h hx,
    l2Annihilation_finiteToL2 h hx,
    complexSmearedMomentum_eq]

/-! ## Formal adjoints and symmetry at ℓ² smearing -/

theorem l2Creation_annihilation_inner (f : L2Test)
    {M N : ℕ} {x y : ComplexOccupationHilbert}
    (hx : SupportedLE M x) (hy : SupportedLE N y) :
    inner ℂ (l2Creation f
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩) y
      = inner ℂ x (l2Annihilation f
          ⟨y, supportedLE_mem_finiteParticleDomain hy⟩) := by
  have hleft : Tendsto (fun k => inner ℂ
        (complexSmearedCreation (truncTest f k)
          ⟨x, supportedLE_mem_complexSmearedDomain hx
            (truncTest f k)⟩) y)
      atTop (𝓝 (inner ℂ (l2Creation f
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩) y)) :=
    (tendsto_trunc_l2Creation f hx).inner tendsto_const_nhds
  have hright : Tendsto (fun k => inner ℂ x
        (complexSmearedAnnihilation (truncTest f k)
          ⟨y, supportedLE_mem_complexSmearedDomain hy
            (truncTest f k)⟩))
      atTop (𝓝 (inner ℂ x (l2Annihilation f
        ⟨y, supportedLE_mem_finiteParticleDomain hy⟩))) :=
    tendsto_const_nhds.inner
      (tendsto_trunc_l2Annihilation f hy)
  have heq : (fun k => inner ℂ
        (complexSmearedCreation (truncTest f k)
          ⟨x, supportedLE_mem_complexSmearedDomain hx
            (truncTest f k)⟩) y)
      = fun k => inner ℂ x
          (complexSmearedAnnihilation (truncTest f k)
            ⟨y, supportedLE_mem_complexSmearedDomain hy
              (truncTest f k)⟩) := by
    funext k
    exact complexSmearedCreation_annihilation_inner
      (truncTest f k)
      ⟨x, supportedLE_mem_complexSmearedDomain hx _⟩
      ⟨y, supportedLE_mem_complexSmearedDomain hy _⟩
  rw [heq] at hleft
  exact tendsto_nhds_unique hleft hright

theorem l2Annihilation_creation_inner (f : L2Test)
    {M N : ℕ} {x y : ComplexOccupationHilbert}
    (hx : SupportedLE M x) (hy : SupportedLE N y) :
    inner ℂ (l2Annihilation f
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩) y
      = inner ℂ x (l2Creation f
          ⟨y, supportedLE_mem_finiteParticleDomain hy⟩) := by
  have hleft : Tendsto (fun k => inner ℂ
        (complexSmearedAnnihilation (truncTest f k)
          ⟨x, supportedLE_mem_complexSmearedDomain hx
            (truncTest f k)⟩) y)
      atTop (𝓝 (inner ℂ (l2Annihilation f
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩) y)) :=
    (tendsto_trunc_l2Annihilation f hx).inner
      tendsto_const_nhds
  have hright : Tendsto (fun k => inner ℂ x
        (complexSmearedCreation (truncTest f k)
          ⟨y, supportedLE_mem_complexSmearedDomain hy
            (truncTest f k)⟩))
      atTop (𝓝 (inner ℂ x (l2Creation f
        ⟨y, supportedLE_mem_finiteParticleDomain hy⟩))) :=
    tendsto_const_nhds.inner (tendsto_trunc_l2Creation f hy)
  have heq : (fun k => inner ℂ
        (complexSmearedAnnihilation (truncTest f k)
          ⟨x, supportedLE_mem_complexSmearedDomain hx
            (truncTest f k)⟩) y)
      = fun k => inner ℂ x
          (complexSmearedCreation (truncTest f k)
            ⟨y, supportedLE_mem_complexSmearedDomain hy
              (truncTest f k)⟩) := by
    funext k
    exact complexSmearedAnnihilation_creation_inner
      (truncTest f k)
      ⟨x, supportedLE_mem_complexSmearedDomain hx _⟩
      ⟨y, supportedLE_mem_complexSmearedDomain hy _⟩
  rw [heq] at hleft
  exact tendsto_nhds_unique hleft hright

theorem l2Field_symmetric (f : L2Test)
    {M N : ℕ} {x y : ComplexOccupationHilbert}
    (hx : SupportedLE M x) (hy : SupportedLE N y) :
    inner ℂ (l2Field f
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩) y
      = inner ℂ x (l2Field f
          ⟨y, supportedLE_mem_finiteParticleDomain hy⟩) := by
  rw [l2Field_apply, l2Field_apply, inner_add_left,
    inner_add_right, l2Creation_annihilation_inner f hx hy,
    l2Annihilation_creation_inner f hx hy, add_comm]

theorem l2Momentum_symmetric (f : L2Test)
    {M N : ℕ} {x y : ComplexOccupationHilbert}
    (hx : SupportedLE M x) (hy : SupportedLE N y) :
    inner ℂ (l2Momentum f
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩) y
      = inner ℂ x (l2Momentum f
          ⟨y, supportedLE_mem_finiteParticleDomain hy⟩) := by
  rw [l2Momentum_apply, l2Momentum_apply, inner_smul_left,
    inner_smul_right, inner_sub_left, inner_sub_right,
    l2Annihilation_creation_inner f hx hy,
    l2Creation_annihilation_inner f hx hy]
  simp only [map_div₀, map_neg, Complex.conj_I,
    Complex.conj_ofNat]
  ring

theorem l2Creation_isFormalAdjoint (f : L2Test) :
    (l2Creation f).IsFormalAdjoint (l2Annihilation f) := by
  intro x y
  obtain ⟨M, hx⟩ := x.2
  obtain ⟨N, hy⟩ := y.2
  exact l2Creation_annihilation_inner f hx hy

theorem l2Annihilation_isFormalAdjoint (f : L2Test) :
    (l2Annihilation f).IsFormalAdjoint (l2Creation f) := by
  intro x y
  obtain ⟨M, hx⟩ := x.2
  obtain ⟨N, hy⟩ := y.2
  exact l2Annihilation_creation_inner f hx hy

theorem l2Field_isFormalAdjoint (f : L2Test) :
    (l2Field f).IsFormalAdjoint (l2Field f) := by
  intro x y
  obtain ⟨M, hx⟩ := x.2
  obtain ⟨N, hy⟩ := y.2
  exact l2Field_symmetric f hx hy

theorem l2Momentum_isFormalAdjoint (f : L2Test) :
    (l2Momentum f).IsFormalAdjoint (l2Momentum f) := by
  intro x y
  obtain ⟨M, hx⟩ := x.2
  obtain ⟨N, hy⟩ := y.2
  exact l2Momentum_symmetric f hx hy

/-! ## CCR at ℓ² smearing by density

Compositions are literal on the finite-particle domain:
each operator raises the sector by at most one, so the
output is again in the domain. The commutator identities
are limits of the finite-support commutators, first on
the core, then on every sector by cutoff approximation. -/

theorem sqrt_le_sectorConst (M : ℕ) :
    Real.sqrt (M + 1) ≤ sectorConst M := by
  rw [sectorConst]
  have hnn : 0 ≤ Real.sqrt ((M:ℝ) + 1) := by positivity
  linarith

theorem norm_l2Creation_le_sectorConst (f : L2Test)
    {M : ℕ} {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    ‖l2Creation f
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩‖
      ≤ sectorConst M * ‖f‖ * ‖x‖ := by
  refine (norm_l2Creation_le f hx).trans ?_
  have hnn : 0 ≤ ‖f‖ * ‖x‖ := by positivity
  calc Real.sqrt (M + 1) * ‖f‖ * ‖x‖
      = Real.sqrt ((M:ℝ) + 1) * (‖f‖ * ‖x‖) := by ring
    _ ≤ sectorConst M * (‖f‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_right (sqrt_le_sectorConst M) hnn
    _ = sectorConst M * ‖f‖ * ‖x‖ := by ring

theorem norm_l2Annihilation_le_sectorConst (f : L2Test)
    {M : ℕ} {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    ‖l2Annihilation f
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩‖
      ≤ sectorConst M * ‖f‖ * ‖x‖ := by
  refine (norm_l2Annihilation_le f hx).trans ?_
  have hnn : 0 ≤ ‖f‖ * ‖x‖ := by positivity
  calc Real.sqrt (M + 1) * ‖f‖ * ‖x‖
      = Real.sqrt ((M:ℝ) + 1) * (‖f‖ * ‖x‖) := by ring
    _ ≤ sectorConst M * (‖f‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_right (sqrt_le_sectorConst M) hnn
    _ = sectorConst M * ‖f‖ * ‖x‖ := by ring

theorem norm_l2Creation_sub_le_sectorConst (f g : L2Test)
    {M : ℕ} {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    ‖l2Creation f
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
      - l2Creation g
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩‖
      ≤ sectorConst M * ‖f - g‖ * ‖x‖ := by
  refine (norm_l2Creation_sub_le f g hx).trans ?_
  have hnn : 0 ≤ ‖f - g‖ * ‖x‖ := by positivity
  calc Real.sqrt (M + 1) * ‖f - g‖ * ‖x‖
      = Real.sqrt ((M:ℝ) + 1) * (‖f - g‖ * ‖x‖) := by ring
    _ ≤ sectorConst M * (‖f - g‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_right (sqrt_le_sectorConst M) hnn
    _ = sectorConst M * ‖f - g‖ * ‖x‖ := by ring

theorem norm_l2Annihilation_sub_le_sectorConst
    (f g : L2Test) {M : ℕ} {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    ‖l2Annihilation f
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
      - l2Annihilation g
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩‖
      ≤ sectorConst M * ‖f - g‖ * ‖x‖ := by
  refine (norm_l2Annihilation_sub_le f g hx).trans ?_
  have hnn : 0 ≤ ‖f - g‖ * ‖x‖ := by positivity
  calc Real.sqrt (M + 1) * ‖f - g‖ * ‖x‖
      = Real.sqrt ((M:ℝ) + 1) * (‖f - g‖ * ‖x‖) := by ring
    _ ≤ sectorConst M * (‖f - g‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_right (sqrt_le_sectorConst M) hnn
    _ = sectorConst M * ‖f - g‖ * ‖x‖ := by ring

/-- An `ℓ²` operator together with its finite-support
counterpart, with the properties compositions need. -/
structure L2OperatorPair where
  op : L2Test → (↥finiteParticleDomain →ₗ[ℂ]
    ComplexOccupationHilbert)
  fin : ∀ h : ℕ →₀ ℝ, (↥(complexSmearedDomain h) →ₗ[ℂ]
    ComplexOccupationHilbert)
  tendsto_trunc : ∀ (f : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert} (hx : SupportedLE M x)
    (hdom : ∀ N, x ∈ complexSmearedDomain (truncTest f N)),
    Tendsto (fun N => fin (truncTest f N) ⟨x, hdom N⟩)
      atTop (𝓝 (op f
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩))
  estimate : ∀ (f : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert} (hx : SupportedLE M x),
    ‖op f ⟨x, supportedLE_mem_finiteParticleDomain hx⟩‖
      ≤ sectorConst M * ‖f‖ * ‖x‖
  sub_le : ∀ (f g : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert} (hx : SupportedLE M x),
    ‖op f ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
      - op g ⟨x, supportedLE_mem_finiteParticleDomain hx⟩‖
      ≤ sectorConst M * ‖f - g‖ * ‖x‖
  supportedLE_op : ∀ (f : L2Test) {M : ℕ}
    {x : ComplexOccupationHilbert} (hx : SupportedLE M x),
    SupportedLE (M + 1) (op f
      ⟨x, supportedLE_mem_finiteParticleDomain hx⟩)
  supportedLE_fin : ∀ (h : ℕ →₀ ℝ) {M : ℕ}
    {x : ComplexOccupationHilbert} (hx : SupportedLE M x)
    (hdom : x ∈ complexSmearedDomain h),
    SupportedLE (M + 1) (fin h ⟨x, hdom⟩)
  consistency : ∀ (h : ℕ →₀ ℝ) {M : ℕ}
    {x : ComplexOccupationHilbert} (hx : SupportedLE M x)
    (hdom : x ∈ complexSmearedDomain h),
    op (finiteToL2 h)
        ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
      = fin h ⟨x, hdom⟩

noncomputable abbrev creationPair : L2OperatorPair where
  op := fun f => (l2Creation f).toFun
  fin := fun h => (complexSmearedCreation h).toFun
  tendsto_trunc := fun f {M} {x} hx _ => tendsto_trunc_l2Creation f hx
  estimate := fun f {M} {x} hx => norm_l2Creation_le_sectorConst f hx
  sub_le := fun f g {M} {x} hx =>
    norm_l2Creation_sub_le_sectorConst f g hx
  supportedLE_op := fun f {M} {x} hx => supportedLE_l2Creation f hx
  supportedLE_fin := fun h {M} {x} hx _ =>
    supportedLE_smearedCreation h hx
  consistency := fun h {M} {x} hx _ => l2Creation_finiteToL2 h hx

noncomputable abbrev annihilationPair : L2OperatorPair where
  op := fun f => (l2Annihilation f).toFun
  fin := fun h => (complexSmearedAnnihilation h).toFun
  tendsto_trunc := fun f {M} {x} hx _ =>
    tendsto_trunc_l2Annihilation f hx
  estimate := fun f {M} {x} hx =>
    norm_l2Annihilation_le_sectorConst f hx
  sub_le := fun f g {M} {x} hx =>
    norm_l2Annihilation_sub_le_sectorConst f g hx
  supportedLE_op := fun f {M} {x} hx =>
    supportedLE_succ (supportedLE_l2Annihilation f hx)
  supportedLE_fin := fun h {M} {x} hx _ =>
    supportedLE_succ
      (supportedLE_smearedAnnihilation h hx)
  consistency := fun h {M} {x} hx _ => l2Annihilation_finiteToL2 h hx

noncomputable abbrev fieldPair : L2OperatorPair where
  op := fun f => (l2Field f).toFun
  fin := fun h => (complexSmearedField h).toFun
  tendsto_trunc := fun f {M} {x} hx _ => tendsto_trunc_l2Field f hx
  estimate := fun f {M} {x} hx => norm_l2Field_le f hx
  sub_le := fun f g {M} {x} hx => norm_l2Field_sub_le f g hx
  supportedLE_op := fun f {M} {x} hx => supportedLE_l2Field f hx
  supportedLE_fin := fun h {M} {x} hx _ => supportedLE_smearedField h hx
  consistency := fun h {M} {x} hx _ => l2Field_finiteToL2 h hx

noncomputable abbrev momentumPair : L2OperatorPair where
  op := fun f => (l2Momentum f).toFun
  fin := fun h => (complexSmearedMomentum h).toFun
  tendsto_trunc := fun f {M} {x} hx _ => tendsto_trunc_l2Momentum f hx
  estimate := fun f {M} {x} hx => norm_l2Momentum_le f hx
  sub_le := fun f g {M} {x} hx => norm_l2Momentum_sub_le f g hx
  supportedLE_op := fun f {M} {x} hx => supportedLE_l2Momentum f hx
  supportedLE_fin := fun h {M} {x} hx _ =>
    supportedLE_smearedMomentum h hx
  consistency := fun h {M} {x} hx _ => l2Momentum_finiteToL2 h hx

theorem L2OperatorPair.fin_mem_domain (A : L2OperatorPair)
    (h : ℕ →₀ ℝ) {M : ℕ} {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    x ∈ complexSmearedDomain h :=
  supportedLE_mem_complexSmearedDomain hx h

/-- Compositions of truncated operators converge to the
composition of the `ℓ²` operators on a sector. -/
theorem tendsto_trunc_comp (A B : L2OperatorPair)
    (f g : L2Test) {M : ℕ} {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    Tendsto (fun N => A.fin (truncTest f N)
        ⟨B.fin (truncTest g N)
            ⟨x, B.fin_mem_domain (truncTest g N) hx⟩,
          A.fin_mem_domain (truncTest f N)
            (B.supportedLE_fin (truncTest g N) hx _)⟩)
      atTop (𝓝 (A.op f
        ⟨B.op g ⟨x, supportedLE_mem_finiteParticleDomain hx⟩,
          supportedLE_mem_finiteParticleDomain
            (B.supportedLE_op g hx)⟩)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set y := B.op g
    ⟨x, supportedLE_mem_finiteParticleDomain hx⟩ with hy
  have hy_sector : SupportedLE (M + 1) y :=
    B.supportedLE_op g hx
  have htendB := B.tendsto_trunc g hx
    (fun N => B.fin_mem_domain (truncTest g N) hx)
  have hnormB : Tendsto (fun N =>
        ‖y - B.fin (truncTest g N)
          ⟨x, B.fin_mem_domain (truncTest g N) hx⟩‖)
      atTop (𝓝 0) := by
    have h := tendsto_iff_norm_sub_tendsto_zero.mp htendB
    refine h.congr fun N => ?_
    rw [norm_sub_rev]
  have hnormf : Tendsto (fun N =>
        ‖f - finiteToL2 (truncTest f N)‖) atTop (𝓝 0) :=
    tendsto_norm_sub_truncTest_zero f
  refine squeeze_zero
    (g := fun N : ℕ => sectorConst (M + 1)
        * ‖f - finiteToL2 (truncTest f N)‖
        * (sectorConst M * ‖g‖ * ‖x‖)
      + sectorConst (M + 1) * ‖f‖
        * ‖y - B.fin (truncTest g N)
          ⟨x, B.fin_mem_domain (truncTest g N) hx⟩‖)
    (fun _ => norm_nonneg _) (fun N => ?_) ?_
  · -- split the difference at the intermediate term
    set zN := B.fin (truncTest g N)
      ⟨x, B.fin_mem_domain (truncTest g N) hx⟩ with hzN
    have hz_sector : SupportedLE (M + 1) zN :=
      B.supportedLE_fin (truncTest g N) hx _
    have hdiff_sector : SupportedLE (M + 1) (y - zN) := by
      have h := supportedLE_sub hy_sector hz_sector
      rwa [max_self] at h
    have hsplit : A.fin (truncTest f N)
          ⟨zN, A.fin_mem_domain (truncTest f N) hz_sector⟩
        - A.op f
          ⟨y, supportedLE_mem_finiteParticleDomain hy_sector⟩
        = (A.fin (truncTest f N)
              ⟨zN, A.fin_mem_domain (truncTest f N)
                hz_sector⟩
            - A.op f
              ⟨zN, supportedLE_mem_finiteParticleDomain
                hz_sector⟩)
          + (A.op f
              ⟨zN, supportedLE_mem_finiteParticleDomain
                hz_sector⟩
            - A.op f
              ⟨y, supportedLE_mem_finiteParticleDomain
                hy_sector⟩) := by
      abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have hterm1 : ‖A.fin (truncTest f N)
          ⟨zN, A.fin_mem_domain (truncTest f N) hz_sector⟩
        - A.op f
          ⟨zN, supportedLE_mem_finiteParticleDomain
            hz_sector⟩‖
        ≤ sectorConst (M + 1)
          * ‖f - finiteToL2 (truncTest f N)‖
          * (sectorConst M * ‖g‖ * ‖x‖) := by
      rw [norm_sub_rev, ← A.consistency (truncTest f N)
        hz_sector]
      refine (A.sub_le f (finiteToL2 (truncTest f N))
        hz_sector).trans ?_
      have hz_norm : ‖zN‖ ≤ sectorConst M * ‖g‖ * ‖x‖ := by
        rw [hzN, ← B.consistency (truncTest g N) hx]
        refine (B.estimate (finiteToL2 (truncTest g N))
          hx).trans ?_
        have hle := norm_finiteToL2_truncTest_le g N
        have hnn : 0 ≤ sectorConst M * ‖x‖ :=
          mul_nonneg (sectorConst_nonneg M) (norm_nonneg x)
        calc sectorConst M * ‖finiteToL2 (truncTest g N)‖
              * ‖x‖
            = (sectorConst M * ‖x‖)
              * ‖finiteToL2 (truncTest g N)‖ := by ring
          _ ≤ (sectorConst M * ‖x‖) * ‖g‖ :=
              mul_le_mul_of_nonneg_left hle hnn
          _ = sectorConst M * ‖g‖ * ‖x‖ := by ring
      have hnn : 0 ≤ sectorConst (M + 1)
          * ‖f - finiteToL2 (truncTest f N)‖ :=
        mul_nonneg (sectorConst_nonneg _)
          (norm_nonneg _)
      calc sectorConst (M + 1)
            * ‖f - finiteToL2 (truncTest f N)‖ * ‖zN‖
          = (sectorConst (M + 1)
              * ‖f - finiteToL2 (truncTest f N)‖) * ‖zN‖ := by
            ring
        _ ≤ (sectorConst (M + 1)
              * ‖f - finiteToL2 (truncTest f N)‖)
            * (sectorConst M * ‖g‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left hz_norm hnn
        _ = sectorConst (M + 1)
            * ‖f - finiteToL2 (truncTest f N)‖
            * (sectorConst M * ‖g‖ * ‖x‖) := by ring
    have hterm2 : ‖A.op f
          ⟨zN, supportedLE_mem_finiteParticleDomain
            hz_sector⟩
        - A.op f
          ⟨y, supportedLE_mem_finiteParticleDomain
            hy_sector⟩‖
        ≤ sectorConst (M + 1) * ‖f‖ * ‖y - zN‖ := by
      have hlin : A.op f
            ⟨zN, supportedLE_mem_finiteParticleDomain
              hz_sector⟩
          - A.op f
            ⟨y, supportedLE_mem_finiteParticleDomain
              hy_sector⟩
          = -(A.op f
              ⟨y - zN,
                supportedLE_mem_finiteParticleDomain
                  hdiff_sector⟩) := by
        have hsub : A.op f
              ⟨y - zN,
                supportedLE_mem_finiteParticleDomain
                  hdiff_sector⟩
            = A.op f
                ⟨y, supportedLE_mem_finiteParticleDomain
                  hy_sector⟩
              - A.op f
                ⟨zN, supportedLE_mem_finiteParticleDomain
                  hz_sector⟩ :=
          map_sub (A.op f)
            ⟨y, supportedLE_mem_finiteParticleDomain
              hy_sector⟩
            ⟨zN, supportedLE_mem_finiteParticleDomain
              hz_sector⟩
        rw [hsub, neg_sub]
      rw [hlin, norm_neg]
      exact A.estimate f hdiff_sector
    exact add_le_add hterm1 hterm2
  · have h1 : Tendsto (fun N => sectorConst (M + 1)
        * ‖f - finiteToL2 (truncTest f N)‖
        * (sectorConst M * ‖g‖ * ‖x‖)) atTop (𝓝 0) := by
      have h := hnormf.const_mul
        (sectorConst (M + 1) * (sectorConst M * ‖g‖ * ‖x‖))
      refine Tendsto.congr
        (f₁ := fun N => sectorConst (M + 1)
          * (sectorConst M * ‖g‖ * ‖x‖)
          * ‖f - finiteToL2 (truncTest f N)‖)
        (fun N => by ring) ?_
      simpa using h
    have h2 : Tendsto (fun N => sectorConst (M + 1) * ‖f‖
        * ‖y - B.fin (truncTest g N)
          ⟨x, B.fin_mem_domain (truncTest g N) hx⟩‖)
        atTop (𝓝 0) := by
      have h := hnormB.const_mul (sectorConst (M + 1) * ‖f‖)
      refine Tendsto.congr
        (f₁ := fun N => sectorConst (M + 1) * ‖f‖
          * ‖y - B.fin (truncTest g N)
            ⟨x, B.fin_mem_domain (truncTest g N) hx⟩‖)
        (fun N => by ring) ?_
      simpa using h
    have hsum := h1.add h2
    simpa using hsum

theorem supportedLE_complexCutoff {M : ℕ}
    {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) (k : ℕ) :
    SupportedLE M (complexCutoff k x) := by
  intro c hc
  rw [complexCutoff_apply]
  by_cases h : configWeight c < k
  · rw [if_pos h]
    exact hx c hc
  · rw [if_neg h]

/-- Generic commutator extension: a finite-support
commutator identity on the core, with scalar converging
under truncation, extends to the `ℓ²` operators on every
finite-particle sector. -/
theorem l2_commutator_of_finite (A B : L2OperatorPair)
    (f g : L2Test) {M : ℕ} {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) (scalar : ℂ)
    (scalarSeq : ℕ → ℂ)
    (hscalar : Tendsto scalarSeq atTop (𝓝 scalar))
    (hfin : ∀ N : ℕ, ∀ {y : ComplexOccupationHilbert}
      (hy : y ∈ complexFiniteSupportDomain)
      {K : ℕ} (hK : SupportedLE K y),
      A.fin (truncTest f N)
          ⟨B.fin (truncTest g N)
              ⟨y, B.fin_mem_domain (truncTest g N)
hK⟩,
            A.fin_mem_domain (truncTest f N)
              (B.supportedLE_fin (truncTest g N)
hK _)⟩
        - B.fin (truncTest g N)
          ⟨A.fin (truncTest f N)
              ⟨y, A.fin_mem_domain (truncTest f N)
hK⟩,
            B.fin_mem_domain (truncTest g N)
              (A.supportedLE_fin (truncTest f N)
hK _)⟩
        = scalarSeq N • y) :
    A.op f
        ⟨B.op g ⟨x, supportedLE_mem_finiteParticleDomain hx⟩,
          supportedLE_mem_finiteParticleDomain
            (B.supportedLE_op g hx)⟩
      - B.op g
        ⟨A.op f ⟨x, supportedLE_mem_finiteParticleDomain hx⟩,
          supportedLE_mem_finiteParticleDomain
            (A.supportedLE_op f hx)⟩
      = scalar • x := by
  -- First the core case, by truncation limits.
  have hcore : ∀ {y : ComplexOccupationHilbert}
      (hy : y ∈ complexFiniteSupportDomain)
      {K : ℕ} (hK : SupportedLE K y),
      A.op f
          ⟨B.op g
              ⟨y, complexFinite_le_finiteParticleDomain
                hy⟩,
            supportedLE_mem_finiteParticleDomain
              (B.supportedLE_op g
hK)⟩
        - B.op g
          ⟨A.op f
              ⟨y, complexFinite_le_finiteParticleDomain
                hy⟩,
            supportedLE_mem_finiteParticleDomain
              (A.supportedLE_op f
hK)⟩
        = scalar • y := by
    intro y hy K hK
    have htend1 := tendsto_trunc_comp A B f g hK
    have htend2 := tendsto_trunc_comp B A g f hK
    have htend_sub := htend1.sub htend2
    have heq : (fun N => A.fin (truncTest f N)
          ⟨B.fin (truncTest g N)
              ⟨y, B.fin_mem_domain (truncTest g N) hK⟩,
            A.fin_mem_domain (truncTest f N)
              (B.supportedLE_fin (truncTest g N) hK _)⟩
        - B.fin (truncTest g N)
          ⟨A.fin (truncTest f N)
              ⟨y, A.fin_mem_domain (truncTest f N) hK⟩,
            B.fin_mem_domain (truncTest g N)
              (A.supportedLE_fin (truncTest f N) hK _)⟩)
        = fun N => scalarSeq N • y := by
      funext N
      exact hfin N hy hK
    rw [heq] at htend_sub
    have htend_scalar : Tendsto (fun N => scalarSeq N • y)
        atTop (𝓝 (scalar • y)) :=
      hscalar.smul tendsto_const_nhds
    exact tendsto_nhds_unique htend_sub htend_scalar
  -- Then every sector, by cutoff approximation in the vector.
  have hcut_sector : ∀ k, SupportedLE M (complexCutoff k x) :=
    fun k => supportedLE_complexCutoff hx k
  have hcut_core : ∀ k,
      complexCutoff k x ∈ complexFiniteSupportDomain :=
    fun k => complexCutoff_mem_finiteSupportDomain k x
  have htend_cut : Tendsto (fun k => complexCutoff k x)
      atTop (𝓝 x) :=
    complexCutoff_tendsto x
  have hnorm_cut : Tendsto
      (fun k => ‖complexCutoff k x - x‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp htend_cut
  -- The commutator applied to cutoffs converges to the
  -- commutator applied to `x`, at a sector rate.
  have hcomp_tendsto : ∀ (P Q : L2OperatorPair)
      (p q : L2Test),
      Tendsto (fun k => P.op p
          ⟨Q.op q
              ⟨complexCutoff k x,
                supportedLE_mem_finiteParticleDomain
                  (hcut_sector k)⟩,
            supportedLE_mem_finiteParticleDomain
              (Q.supportedLE_op q (hcut_sector k))⟩)
        atTop (𝓝 (P.op p
          ⟨Q.op q ⟨x, supportedLE_mem_finiteParticleDomain hx⟩,
            supportedLE_mem_finiteParticleDomain
              (Q.supportedLE_op q hx)⟩)) := by
    intro P Q p q
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero
      (g := fun k : ℕ => (sectorConst (M + 1) * ‖p‖
          * (sectorConst M * ‖q‖))
        * ‖complexCutoff k x - x‖)
      (fun _ => norm_nonneg _) (fun k => ?_) ?_
    · have hdiff_sector : SupportedLE M
          (complexCutoff k x - x) := by
        have h := supportedLE_sub (hcut_sector k) hx
        rwa [max_self] at h
      have hQdiff : Q.op q
            ⟨complexCutoff k x,
              supportedLE_mem_finiteParticleDomain
                (hcut_sector k)⟩
          - Q.op q
            ⟨x, supportedLE_mem_finiteParticleDomain hx⟩
          = Q.op q
            ⟨complexCutoff k x - x,
              supportedLE_mem_finiteParticleDomain
                hdiff_sector⟩ := by
        exact (map_sub (Q.op q)
          ⟨complexCutoff k x,
            supportedLE_mem_finiteParticleDomain
              (hcut_sector k)⟩
          ⟨x, supportedLE_mem_finiteParticleDomain hx⟩).symm
      have hQdiff_sector : SupportedLE (M + 1)
          (Q.op q
            ⟨complexCutoff k x,
              supportedLE_mem_finiteParticleDomain
                (hcut_sector k)⟩
          - Q.op q
            ⟨x, supportedLE_mem_finiteParticleDomain hx⟩) := by
        rw [hQdiff]
        exact Q.supportedLE_op q hdiff_sector
      have hPdiff : P.op p
            ⟨Q.op q
                ⟨complexCutoff k x,
                  supportedLE_mem_finiteParticleDomain
                    (hcut_sector k)⟩,
              supportedLE_mem_finiteParticleDomain
                (Q.supportedLE_op q (hcut_sector k))⟩
          - P.op p
            ⟨Q.op q
                ⟨x, supportedLE_mem_finiteParticleDomain hx⟩,
              supportedLE_mem_finiteParticleDomain
                (Q.supportedLE_op q hx)⟩
          = P.op p
            ⟨Q.op q
                ⟨complexCutoff k x,
                  supportedLE_mem_finiteParticleDomain
                    (hcut_sector k)⟩
              - Q.op q
                ⟨x, supportedLE_mem_finiteParticleDomain hx⟩,
              supportedLE_mem_finiteParticleDomain
                hQdiff_sector⟩ := by
        exact (map_sub (P.op p)
          ⟨Q.op q
            ⟨complexCutoff k x,
              supportedLE_mem_finiteParticleDomain
                (hcut_sector k)⟩,
            supportedLE_mem_finiteParticleDomain
              (Q.supportedLE_op q (hcut_sector k))⟩
          ⟨Q.op q
            ⟨x, supportedLE_mem_finiteParticleDomain hx⟩,
            supportedLE_mem_finiteParticleDomain
              (Q.supportedLE_op q hx)⟩).symm
      rw [hPdiff]
      refine (P.estimate p hQdiff_sector).trans ?_
      have hQnorm : ‖Q.op q
            ⟨complexCutoff k x,
              supportedLE_mem_finiteParticleDomain
                (hcut_sector k)⟩
          - Q.op q
            ⟨x, supportedLE_mem_finiteParticleDomain hx⟩‖
          ≤ sectorConst M * ‖q‖ * ‖complexCutoff k x - x‖ := by
        rw [hQdiff]
        exact Q.estimate q hdiff_sector
      have hnn : 0 ≤ sectorConst (M + 1) * ‖p‖ :=
        mul_nonneg (sectorConst_nonneg _) (norm_nonneg p)
      calc sectorConst (M + 1) * ‖p‖
            * ‖Q.op q
                ⟨complexCutoff k x,
                  supportedLE_mem_finiteParticleDomain
                    (hcut_sector k)⟩
              - Q.op q
                ⟨x, supportedLE_mem_finiteParticleDomain hx⟩‖
          = (sectorConst (M + 1) * ‖p‖)
            * ‖Q.op q
                ⟨complexCutoff k x,
                  supportedLE_mem_finiteParticleDomain
                    (hcut_sector k)⟩
              - Q.op q
                ⟨x, supportedLE_mem_finiteParticleDomain hx⟩‖ := by
            ring
        _ ≤ (sectorConst (M + 1) * ‖p‖)
            * (sectorConst M * ‖q‖
              * ‖complexCutoff k x - x‖) :=
            mul_le_mul_of_nonneg_left hQnorm hnn
        _ = (sectorConst (M + 1) * ‖p‖
              * (sectorConst M * ‖q‖))
            * ‖complexCutoff k x - x‖ := by ring
    · have h := hnorm_cut.const_mul
        (sectorConst (M + 1) * ‖p‖ * (sectorConst M * ‖q‖))
      simpa using h
  have htend_lhs : Tendsto (fun k =>
        A.op f
          ⟨B.op g
              ⟨complexCutoff k x,
                supportedLE_mem_finiteParticleDomain
                  (hcut_sector k)⟩,
            supportedLE_mem_finiteParticleDomain
              (B.supportedLE_op g (hcut_sector k))⟩
        - B.op g
          ⟨A.op f
              ⟨complexCutoff k x,
                supportedLE_mem_finiteParticleDomain
                  (hcut_sector k)⟩,
            supportedLE_mem_finiteParticleDomain
              (A.supportedLE_op f (hcut_sector k))⟩)
      atTop (𝓝 (A.op f
          ⟨B.op g ⟨x, supportedLE_mem_finiteParticleDomain hx⟩,
            supportedLE_mem_finiteParticleDomain
              (B.supportedLE_op g hx)⟩
        - B.op g
          ⟨A.op f ⟨x, supportedLE_mem_finiteParticleDomain hx⟩,
            supportedLE_mem_finiteParticleDomain
              (A.supportedLE_op f hx)⟩)) :=
    (hcomp_tendsto A B f g).sub (hcomp_tendsto B A g f)
  have heq_cut : (fun k =>
        A.op f
          ⟨B.op g
              ⟨complexCutoff k x,
                supportedLE_mem_finiteParticleDomain
                  (hcut_sector k)⟩,
            supportedLE_mem_finiteParticleDomain
              (B.supportedLE_op g (hcut_sector k))⟩
        - B.op g
          ⟨A.op f
              ⟨complexCutoff k x,
                supportedLE_mem_finiteParticleDomain
                  (hcut_sector k)⟩,
            supportedLE_mem_finiteParticleDomain
              (A.supportedLE_op f (hcut_sector k))⟩)
      = fun k => scalar • complexCutoff k x := by
    funext k
    exact hcore (hcut_core k) (hcut_sector k)
  rw [heq_cut] at htend_lhs
  have htend_rhs : Tendsto
      (fun k => scalar • complexCutoff k x)
      atTop (𝓝 (scalar • x)) :=
    tendsto_const_nhds.smul htend_cut
  exact tendsto_nhds_unique htend_lhs htend_rhs

theorem tendsto_testInner_truncTest_coe (f g : L2Test) :
    Tendsto (fun N => (testInner (truncTest f N)
        (truncTest g N) : ℂ))
      atTop (𝓝 (l2TestInner f g : ℂ)) := by
  have h := (Complex.continuous_ofReal.tendsto
    (l2TestInner f g)).comp (tendsto_testInner_truncTest f g)
  exact h.congr fun N => rfl

/-- **CCR at `ℓ²` smearing**: `[a(f), a†(g)] = ⟨f,g⟩`
on every finite-particle sector, literal composition. -/
theorem l2Annihilation_creation_commutator (f g : L2Test)
    {M : ℕ} {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2Annihilation f
        ⟨l2Creation g
            ⟨x, supportedLE_mem_finiteParticleDomain hx⟩,
          supportedLE_mem_finiteParticleDomain
            (supportedLE_l2Creation g hx)⟩
      - l2Creation g
        ⟨l2Annihilation f
            ⟨x, supportedLE_mem_finiteParticleDomain hx⟩,
          supportedLE_mem_finiteParticleDomain
            (supportedLE_succ
              (supportedLE_l2Annihilation f hx))⟩
      = (l2TestInner f g : ℂ) • x :=
  l2_commutator_of_finite annihilationPair creationPair
    f g hx _ _ (tendsto_testInner_truncTest_coe f g)
    (fun N {y} hy {K} _hK =>
      complexSmearedAnnihilation_smearedCreation_sub
        (truncTest f N) (truncTest g N) hy)

/-- `[a†(f), a(g)] = -⟨f,g⟩` at `ℓ²` smearing. -/
theorem l2Creation_annihilation_commutator (f g : L2Test)
    {M : ℕ} {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2Creation f
        ⟨l2Annihilation g
            ⟨x, supportedLE_mem_finiteParticleDomain hx⟩,
          supportedLE_mem_finiteParticleDomain
            (supportedLE_succ
              (supportedLE_l2Annihilation g hx))⟩
      - l2Annihilation g
        ⟨l2Creation f
            ⟨x, supportedLE_mem_finiteParticleDomain hx⟩,
          supportedLE_mem_finiteParticleDomain
            (supportedLE_l2Creation f hx)⟩
      = (-(l2TestInner f g : ℂ)) • x :=
  l2_commutator_of_finite creationPair annihilationPair
    f g hx _ _
    ((tendsto_testInner_truncTest_coe f g).neg)
    (fun N {y} hy {K} _hK =>
      complexSmearedCreation_smearedAnnihilation_sub
        (truncTest f N) (truncTest g N) hy)

/-- `[a(f), a(g)] = 0` at `ℓ²` smearing. -/
theorem l2Annihilation_commutator (f g : L2Test)
    {M : ℕ} {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2Annihilation f
        ⟨l2Annihilation g
            ⟨x, supportedLE_mem_finiteParticleDomain hx⟩,
          supportedLE_mem_finiteParticleDomain
            (supportedLE_succ
              (supportedLE_l2Annihilation g hx))⟩
      - l2Annihilation g
        ⟨l2Annihilation f
            ⟨x, supportedLE_mem_finiteParticleDomain hx⟩,
          supportedLE_mem_finiteParticleDomain
            (supportedLE_succ
              (supportedLE_l2Annihilation f hx))⟩
      = 0 := by
  have h := l2_commutator_of_finite annihilationPair
    annihilationPair f g hx (0 : ℂ) (fun _ => 0)
    tendsto_const_nhds
    (fun N {y} hy {K} _hK => by
      simpa using sub_eq_zero.mpr
        (complexSmearedAnnihilation_comm (truncTest f N) (truncTest g N) hy))
  simpa using h

/-- `[a†(f), a†(g)] = 0` at `ℓ²` smearing. -/
theorem l2Creation_commutator (f g : L2Test)
    {M : ℕ} {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2Creation f
        ⟨l2Creation g
            ⟨x, supportedLE_mem_finiteParticleDomain hx⟩,
          supportedLE_mem_finiteParticleDomain
            (supportedLE_l2Creation g hx)⟩
      - l2Creation g
        ⟨l2Creation f
            ⟨x, supportedLE_mem_finiteParticleDomain hx⟩,
          supportedLE_mem_finiteParticleDomain
            (supportedLE_l2Creation f hx)⟩
      = 0 := by
  have h := l2_commutator_of_finite creationPair
    creationPair f g hx (0 : ℂ) (fun _ => 0)
    tendsto_const_nhds
    (fun N {y} hy {K} _hK => by
      simpa using sub_eq_zero.mpr
        (complexSmearedCreation_comm (truncTest f N) (truncTest g N) hy))
  simpa using h

/-- `[φ(f), φ(g)] = 0` at `ℓ²` smearing. -/
theorem l2Field_commutator (f g : L2Test)
    {M : ℕ} {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2Field f
        ⟨l2Field g
            ⟨x, supportedLE_mem_finiteParticleDomain hx⟩,
          supportedLE_mem_finiteParticleDomain
            (supportedLE_l2Field g hx)⟩
      - l2Field g
        ⟨l2Field f
            ⟨x, supportedLE_mem_finiteParticleDomain hx⟩,
          supportedLE_mem_finiteParticleDomain
            (supportedLE_l2Field f hx)⟩
      = 0 := by
  have h := l2_commutator_of_finite fieldPair fieldPair
    f g hx (0 : ℂ) (fun _ => 0) tendsto_const_nhds
    (fun N {y} hy {K} _hK => by
      simpa using complexSmearedField_comm (truncTest f N) (truncTest g N) hy)
  simpa using h

/-- `[π(f), π(g)] = 0` at `ℓ²` smearing. -/
theorem l2Momentum_commutator (f g : L2Test)
    {M : ℕ} {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2Momentum f
        ⟨l2Momentum g
            ⟨x, supportedLE_mem_finiteParticleDomain hx⟩,
          supportedLE_mem_finiteParticleDomain
            (supportedLE_l2Momentum g hx)⟩
      - l2Momentum g
        ⟨l2Momentum f
            ⟨x, supportedLE_mem_finiteParticleDomain hx⟩,
          supportedLE_mem_finiteParticleDomain
            (supportedLE_l2Momentum f hx)⟩
      = 0 := by
  have h := l2_commutator_of_finite momentumPair momentumPair
    f g hx (0 : ℂ) (fun _ => 0) tendsto_const_nhds
    (fun N {y} hy {K} _hK => by
      simpa using complexSmearedMomentum_comm (truncTest f N) (truncTest g N) hy)
  simpa using h

/-- **Canonical CCR at `ℓ²` smearing**:
`[φ(f), π(g)] = i⟨f,g⟩` on every finite-particle sector,
literal composition. -/
theorem l2Field_momentum_commutator (f g : L2Test)
    {M : ℕ} {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2Field f
        ⟨l2Momentum g
            ⟨x, supportedLE_mem_finiteParticleDomain hx⟩,
          supportedLE_mem_finiteParticleDomain
            (supportedLE_l2Momentum g hx)⟩
      - l2Momentum g
        ⟨l2Field f
            ⟨x, supportedLE_mem_finiteParticleDomain hx⟩,
          supportedLE_mem_finiteParticleDomain
            (supportedLE_l2Field f hx)⟩
      = (Complex.I * (l2TestInner f g : ℂ)) • x :=
  l2_commutator_of_finite fieldPair momentumPair f g hx _ _
    (tendsto_const_nhds.mul
      (tendsto_testInner_truncTest_coe f g))
    (fun N {y} hy {K} _hK => complexSmearedField_momentum_commutator
      (truncTest f N) (truncTest g N) hy)

/-- `[π(f), φ(g)] = -i⟨f,g⟩` at `ℓ²` smearing. -/
theorem l2Momentum_field_commutator (f g : L2Test)
    {M : ℕ} {x : ComplexOccupationHilbert}
    (hx : SupportedLE M x) :
    l2Momentum f
        ⟨l2Field g
            ⟨x, supportedLE_mem_finiteParticleDomain hx⟩,
          supportedLE_mem_finiteParticleDomain
            (supportedLE_l2Field g hx)⟩
      - l2Field g
        ⟨l2Momentum f
            ⟨x, supportedLE_mem_finiteParticleDomain hx⟩,
          supportedLE_mem_finiteParticleDomain
            (supportedLE_l2Momentum f hx)⟩
      = (-(Complex.I * (l2TestInner f g : ℂ))) • x :=
  l2_commutator_of_finite momentumPair fieldPair f g hx _ _
    ((tendsto_const_nhds.mul
      (tendsto_testInner_truncTest_coe f g)).neg)
    (fun N {y} hy {K} _hK => complexSmearedMomentum_field_commutator
      (truncTest f N) (truncTest g N) hy)

/-! ## Vacuum and two-point functions at ℓ² smearing -/

theorem l2Annihilation_vacuum (f : L2Test) :
    l2Annihilation f
        ⟨complexOccupationVacuum,
          supportedLE_mem_finiteParticleDomain
            supportedLE_vacuum⟩ = 0 := by
  have htend := tendsto_trunc_l2Annihilation f
    supportedLE_vacuum
  have hseq : (fun N => complexSmearedAnnihilation
        (truncTest f N)
        ⟨complexOccupationVacuum,
          supportedLE_mem_complexSmearedDomain
            supportedLE_vacuum (truncTest f N)⟩)
      = fun _ => (0 : ComplexOccupationHilbert) := by
    funext N
    exact complexSmearedAnnihilation_vacuum (truncTest f N) _
  rw [hseq] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

theorem l2Field_vacuum (f : L2Test) :
    l2Field f
        ⟨complexOccupationVacuum,
          supportedLE_mem_finiteParticleDomain
            supportedLE_vacuum⟩
      = l2Creation f
          ⟨complexOccupationVacuum,
            supportedLE_mem_finiteParticleDomain
              supportedLE_vacuum⟩ := by
  rw [l2Field_apply, l2Annihilation_vacuum f, add_zero]

theorem l2Momentum_vacuum (f : L2Test) :
    l2Momentum f
        ⟨complexOccupationVacuum,
          supportedLE_mem_finiteParticleDomain
            supportedLE_vacuum⟩
      = (Complex.I / 2) • l2Creation f
          ⟨complexOccupationVacuum,
            supportedLE_mem_finiteParticleDomain
              supportedLE_vacuum⟩ := by
  rw [l2Momentum_apply, l2Annihilation_vacuum f]
  module

theorem l2Momentum_vacuum_eq_field (f : L2Test) :
    l2Momentum f
        ⟨complexOccupationVacuum,
          supportedLE_mem_finiteParticleDomain
            supportedLE_vacuum⟩
      = (Complex.I / 2) • l2Field f
          ⟨complexOccupationVacuum,
            supportedLE_mem_finiteParticleDomain
              supportedLE_vacuum⟩ := by
  rw [l2Momentum_vacuum f, l2Field_vacuum f]

/-- One-particle coordinate of the `ℓ²` creation vacuum
image: `(a†(f)Ω)_{eᵢ} = fᵢ`. -/
theorem l2Creation_vacuum_single_coord (f : L2Test)
    (i : ℕ) :
    l2Creation f
        ⟨complexOccupationVacuum,
          supportedLE_mem_finiteParticleDomain
            supportedLE_vacuum⟩ (Finsupp.single i 1)
      = (f i : ℂ) := by
  have htend := tendsto_apply_apply
    (tendsto_trunc_l2Creation f supportedLE_vacuum)
    (Finsupp.single i 1)
  have hcoord : ∀ N > i,
      complexSmearedCreation (truncTest f N)
          ⟨complexOccupationVacuum,
            supportedLE_mem_complexSmearedDomain
              supportedLE_vacuum (truncTest f N)⟩
          (Finsupp.single i 1) = (f i : ℂ) := by
    intro N hN
    rw [complexSmearedCreation_apply_apply,
      complexSmearedCreationFormula_eq_sum_of_subset
        (truncTest_support_subset f N)]
    rw [Finset.sum_eq_single i]
    · have htrunc : truncTest f N i = f i :=
        truncTest_apply_of_lt hN
      rw [htrunc]
      unfold complexCreationFormulaAt
      have hci : Finsupp.single i 1 i = 1 := by simp
      have hne : Finsupp.single i 1 i ≠ 0 := by
        rw [hci]; omega
      simp only [hne, ↓reduceIte, hci]
      have hlower : lowerAt i (Finsupp.single i 1) = 0 := by
        ext j
        by_cases hji : j = i
        · subst hji
          simp [lowerAt_apply_self]
        · simp [lowerAt_apply_ne hji, Ne.symm hji]
      rw [hlower]
      simp [complexOccupationVacuum]
    · intro j _ hji
      have hcj : Finsupp.single i 1 j = 0 := by
        simp [Ne.symm hji]
      simp [complexCreationFormulaAt, hcj]
    · intro hcon
      exact absurd (Finset.mem_range.mpr hN) hcon
  have htend_const : Tendsto (fun N =>
        complexSmearedCreation (truncTest f N)
          ⟨complexOccupationVacuum,
            supportedLE_mem_complexSmearedDomain
              supportedLE_vacuum (truncTest f N)⟩
          (Finsupp.single i 1))
      atTop (𝓝 (f i : ℂ)) :=
    tendsto_atTop_of_eventually_const (i₀ := i + 1)
      (fun N hN => hcoord N (by omega))
  exact tendsto_nhds_unique htend htend_const

theorem l2Field_vacuum_single_coord (f : L2Test) (i : ℕ) :
    l2Field f
        ⟨complexOccupationVacuum,
          supportedLE_mem_finiteParticleDomain
            supportedLE_vacuum⟩ (Finsupp.single i 1)
      = (f i : ℂ) := by
  rw [l2Field_vacuum f]
  exact l2Creation_vacuum_single_coord f i

theorem l2Momentum_vacuum_single_coord (f : L2Test)
    (i : ℕ) :
    l2Momentum f
        ⟨complexOccupationVacuum,
          supportedLE_mem_finiteParticleDomain
            supportedLE_vacuum⟩ (Finsupp.single i 1)
      = (Complex.I / 2) * (f i : ℂ) := by
  rw [l2Momentum_vacuum f]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    l2Creation_vacuum_single_coord f i]

theorem inner_l2Creation_vacuum_l2Creation_vacuum
    (f g : L2Test) :
    inner ℂ (l2Creation f
        ⟨complexOccupationVacuum,
          supportedLE_mem_finiteParticleDomain
            supportedLE_vacuum⟩)
      (l2Creation g
        ⟨complexOccupationVacuum,
          supportedLE_mem_finiteParticleDomain
            supportedLE_vacuum⟩)
      = (l2TestInner f g : ℂ) := by
  rw [l2Creation_annihilation_inner f supportedLE_vacuum
    (supportedLE_l2Creation g supportedLE_vacuum)]
  have hccr := l2Annihilation_creation_commutator f g
    supportedLE_vacuum
  have hsub0 : (⟨l2Annihilation f
        ⟨complexOccupationVacuum,
          supportedLE_mem_finiteParticleDomain
            supportedLE_vacuum⟩,
      supportedLE_mem_finiteParticleDomain
        (supportedLE_succ
          (supportedLE_l2Annihilation f
            supportedLE_vacuum))⟩ :
        ↥finiteParticleDomain) = 0 :=
    Subtype.ext (l2Annihilation_vacuum f)
  rw [hsub0] at hccr
  have hann : l2Annihilation f
        ⟨l2Creation g
            ⟨complexOccupationVacuum,
              supportedLE_mem_finiteParticleDomain
                supportedLE_vacuum⟩,
          supportedLE_mem_finiteParticleDomain
            (supportedLE_l2Creation g supportedLE_vacuum)⟩
      = (l2TestInner f g : ℂ) • complexOccupationVacuum := by
    have hzero : l2Creation g
          (0 : ↥finiteParticleDomain) = 0 :=
      map_zero (l2Creation g).toFun
    rw [hzero, sub_zero] at hccr
    exact hccr
  rw [hann, inner_smul_right, complexInner_vacuum_self,
    mul_one]

theorem norm_sq_l2Creation_vacuum (f : L2Test) :
    ‖l2Creation f
        ⟨complexOccupationVacuum,
          supportedLE_mem_finiteParticleDomain
            supportedLE_vacuum⟩‖ ^ 2
      = l2TestInner f f := by
  have h := inner_l2Creation_vacuum_l2Creation_vacuum f f
  rw [inner_self_eq_norm_sq_to_K] at h
  have hcast : ((‖l2Creation f
        ⟨complexOccupationVacuum,
          supportedLE_mem_finiteParticleDomain
            supportedLE_vacuum⟩‖ ^ 2 : ℝ) : ℂ)
      = (l2TestInner f f : ℂ) := by
    rw [Complex.ofReal_pow]
    exact h
  exact_mod_cast hcast

theorem norm_sq_l2Field_vacuum (f : L2Test) :
    ‖l2Field f
        ⟨complexOccupationVacuum,
          supportedLE_mem_finiteParticleDomain
            supportedLE_vacuum⟩‖ ^ 2
      = l2TestInner f f := by
  rw [l2Field_vacuum f]
  exact norm_sq_l2Creation_vacuum f

theorem norm_sq_l2Momentum_vacuum (f : L2Test) :
    ‖l2Momentum f
        ⟨complexOccupationVacuum,
          supportedLE_mem_finiteParticleDomain
            supportedLE_vacuum⟩‖ ^ 2
      = l2TestInner f f / 4 := by
  rw [l2Momentum_vacuum_eq_field f, norm_smul]
  have hnorm : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by
    simp [norm_div]
  rw [hnorm, mul_pow, norm_sq_l2Field_vacuum f]
  ring

theorem inner_vacuum_l2Field_vacuum (f : L2Test) :
    inner ℂ complexOccupationVacuum
        (l2Field f
          ⟨complexOccupationVacuum,
            supportedLE_mem_finiteParticleDomain
              supportedLE_vacuum⟩) = 0 := by
  rw [l2Field_vacuum f]
  have h := l2Annihilation_creation_inner f
    supportedLE_vacuum supportedLE_vacuum
  rw [l2Annihilation_vacuum f] at h
  simpa using h.symm

theorem inner_vacuum_l2Momentum_vacuum (f : L2Test) :
    inner ℂ complexOccupationVacuum
        (l2Momentum f
          ⟨complexOccupationVacuum,
            supportedLE_mem_finiteParticleDomain
              supportedLE_vacuum⟩) = 0 := by
  rw [l2Momentum_vacuum_eq_field f, inner_smul_right,
    inner_vacuum_l2Field_vacuum f, mul_zero]

/-- Two-point function at `ℓ²` smearing:
`⟨Ω, φ(f)φ(g)Ω⟩ = ⟨f,g⟩`, literal composition. -/
theorem l2Vacuum_two_point_field (f g : L2Test) :
    inner ℂ complexOccupationVacuum
        (l2Field f
          ⟨l2Field g
              ⟨complexOccupationVacuum,
                supportedLE_mem_finiteParticleDomain
                  supportedLE_vacuum⟩,
            supportedLE_mem_finiteParticleDomain
              (supportedLE_l2Field g supportedLE_vacuum)⟩)
      = (l2TestInner f g : ℂ) := by
  have hsym := l2Field_symmetric f supportedLE_vacuum
    (supportedLE_l2Field g supportedLE_vacuum)
  rw [← hsym, l2Field_vacuum f, l2Field_vacuum g]
  exact inner_l2Creation_vacuum_l2Creation_vacuum f g

/-- `⟨Ω, π(f)π(g)Ω⟩ = ⟨f,g⟩/4` at `ℓ²` smearing. -/
theorem l2Vacuum_two_point_momentum (f g : L2Test) :
    inner ℂ complexOccupationVacuum
        (l2Momentum f
          ⟨l2Momentum g
              ⟨complexOccupationVacuum,
                supportedLE_mem_finiteParticleDomain
                  supportedLE_vacuum⟩,
            supportedLE_mem_finiteParticleDomain
              (supportedLE_l2Momentum g supportedLE_vacuum)⟩)
      = ((l2TestInner f g / 4 : ℝ) : ℂ) := by
  have hsym := l2Momentum_symmetric f supportedLE_vacuum
    (supportedLE_l2Momentum g supportedLE_vacuum)
  rw [← hsym, l2Momentum_vacuum f, l2Momentum_vacuum g,
    inner_smul_left, inner_smul_right,
    inner_l2Creation_vacuum_l2Creation_vacuum f g]
  simp only [map_div₀, Complex.conj_I, Complex.conj_ofNat]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Mixed two-point `⟨Ω, φ(f)π(g)Ω⟩ = (i/2)⟨f,g⟩`
at `ℓ²` smearing. -/
theorem l2Vacuum_two_point_field_momentum (f g : L2Test) :
    inner ℂ complexOccupationVacuum
        (l2Field f
          ⟨l2Momentum g
              ⟨complexOccupationVacuum,
                supportedLE_mem_finiteParticleDomain
                  supportedLE_vacuum⟩,
            supportedLE_mem_finiteParticleDomain
              (supportedLE_l2Momentum g supportedLE_vacuum)⟩)
      = (Complex.I / 2) * (l2TestInner f g : ℂ) := by
  have hsym := l2Field_symmetric f supportedLE_vacuum
    (supportedLE_l2Momentum g supportedLE_vacuum)
  rw [← hsym, l2Field_vacuum f, l2Momentum_vacuum g,
    inner_smul_right,
    inner_l2Creation_vacuum_l2Creation_vacuum f g]

/-- Mixed two-point `⟨Ω, π(f)φ(g)Ω⟩ = -(i/2)⟨f,g⟩`
at `ℓ²` smearing. -/
theorem l2Vacuum_two_point_momentum_field (f g : L2Test) :
    inner ℂ complexOccupationVacuum
        (l2Momentum f
          ⟨l2Field g
              ⟨complexOccupationVacuum,
                supportedLE_mem_finiteParticleDomain
                  supportedLE_vacuum⟩,
            supportedLE_mem_finiteParticleDomain
              (supportedLE_l2Field g supportedLE_vacuum)⟩)
      = (-(Complex.I / 2)) * (l2TestInner f g : ℂ) := by
  have hsym := l2Momentum_symmetric f supportedLE_vacuum
    (supportedLE_l2Field g supportedLE_vacuum)
  rw [← hsym, l2Momentum_vacuum f, l2Field_vacuum g,
    inner_smul_left,
    inner_l2Creation_vacuum_l2Creation_vacuum f g]
  simp only [map_div₀, Complex.conj_I, Complex.conj_ofNat]
  ring

theorem l2Vacuum_uncertainty_product (f : L2Test) :
    ‖l2Field f
        ⟨complexOccupationVacuum,
          supportedLE_mem_finiteParticleDomain
            supportedLE_vacuum⟩‖ ^ 2
      * ‖l2Momentum f
          ⟨complexOccupationVacuum,
            supportedLE_mem_finiteParticleDomain
              supportedLE_vacuum⟩‖ ^ 2
      = (l2TestInner f f) ^ 2 / 4 := by
  rw [norm_sq_l2Field_vacuum f, norm_sq_l2Momentum_vacuum f]
  ring

/-! ## Kills: where the domains break -/

/-- KILL: the finite-support core is not preserved by
`ℓ²` smearing. For `fᵢ = 2⁻ⁱ`, `φ(f)Ω` has every
one-particle coordinate nonzero, so it lies outside the
core; literal compositions at `ℓ²` smearing cannot live
on the core alone. -/
theorem l2Field_geomTest_vacuum_not_mem_core :
    l2Field geomTest
        ⟨complexOccupationVacuum,
          supportedLE_mem_finiteParticleDomain
            supportedLE_vacuum⟩
      ∉ complexFiniteSupportDomain := by
  intro hmem
  rw [mem_complexFiniteSupportDomain_iff] at hmem
  have hsubset : Set.range (fun i : ℕ => Finsupp.single i 1)
      ⊆ Function.support
        (⇑(l2Field geomTest
          ⟨complexOccupationVacuum,
            supportedLE_mem_finiteParticleDomain
              supportedLE_vacuum⟩)) := by
    rintro c ⟨i, rfl⟩
    rw [Function.mem_support,
      l2Field_vacuum_single_coord geomTest i]
    exact_mod_cast geomTest_apply_ne_zero i
  have hfinite := hmem.subset hsubset
  exact (Set.infinite_range_of_injective
    single_one_injective).not_finite hfinite

theorem l2Momentum_geomTest_vacuum_not_mem_core :
    l2Momentum geomTest
        ⟨complexOccupationVacuum,
          supportedLE_mem_finiteParticleDomain
            supportedLE_vacuum⟩
      ∉ complexFiniteSupportDomain := by
  intro hmem
  rw [mem_complexFiniteSupportDomain_iff] at hmem
  have hsubset : Set.range (fun i : ℕ => Finsupp.single i 1)
      ⊆ Function.support
        (⇑(l2Momentum geomTest
          ⟨complexOccupationVacuum,
            supportedLE_mem_finiteParticleDomain
              supportedLE_vacuum⟩)) := by
    rintro c ⟨i, rfl⟩
    rw [Function.mem_support,
      l2Momentum_vacuum_single_coord geomTest i]
    apply mul_ne_zero
    · simp
    · exact_mod_cast geomTest_apply_ne_zero i
  have hfinite := hmem.subset hsubset
  exact (Set.infinite_range_of_injective
    single_one_injective).not_finite hfinite

theorem l2Creation_geomTest_vacuum_not_mem_core :
    l2Creation geomTest
        ⟨complexOccupationVacuum,
          supportedLE_mem_finiteParticleDomain
            supportedLE_vacuum⟩
      ∉ complexFiniteSupportDomain := by
  intro hmem
  rw [mem_complexFiniteSupportDomain_iff] at hmem
  have hsubset : Set.range (fun i : ℕ => Finsupp.single i 1)
      ⊆ Function.support
        (⇑(l2Creation geomTest
          ⟨complexOccupationVacuum,
            supportedLE_mem_finiteParticleDomain
              supportedLE_vacuum⟩)) := by
    rintro c ⟨i, rfl⟩
    rw [Function.mem_support,
      l2Creation_vacuum_single_coord geomTest i]
    exact_mod_cast geomTest_apply_ne_zero i
  have hfinite := hmem.subset hsubset
  exact (Set.infinite_range_of_injective
    single_one_injective).not_finite hfinite

/-- The finite-particle domain strictly contains the
finite-support core. -/
theorem complexFinite_lt_finiteParticleDomain :
    complexFiniteSupportDomain < finiteParticleDomain := by
  refine lt_of_le_not_ge
    complexFinite_le_finiteParticleDomain ?_
  intro hle
  exact l2Field_geomTest_vacuum_not_mem_core
    (hle (l2Field_mem_finiteParticleDomain geomTest
      complexOccupationVacuum_mem_finiteParticleDomain))

theorem totalOcc_single (i n : ℕ) :
    totalOcc (Finsupp.single i n) = n := by
  by_cases hn : n = 0
  · subst hn
    simp [totalOcc]
  · rw [totalOcc, Finsupp.support_single i hn,
      Finset.sum_singleton]
    simp

theorem supportedLE_single_single (i n : ℕ) (z : ℂ) :
    SupportedLE n (lp.single 2 (Finsupp.single i n) z) := by
  intro c hc
  rw [lp.single_apply]
  by_cases h : c = Finsupp.single i n
  · subst h
    rw [totalOcc_single] at hc
    omega
  · simp [Pi.single_eq_of_ne h]

theorem l2Field_single_mode_coord {f : L2Test} {i : ℕ}
    (hi : f i ≠ 0) (n : ℕ) :
    l2Field f
        ⟨lp.single 2 (Finsupp.single i n) 1,
          supportedLE_mem_finiteParticleDomain
            (supportedLE_single_single i n 1)⟩
        (Finsupp.single i (n + 1))
      = (f i : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ) := by
  have htend := tendsto_apply_apply
    (tendsto_trunc_l2Field f (supportedLE_single_single i n 1))
    (Finsupp.single i (n + 1))
  have hcoord : ∀ N > i,
      complexSmearedField (truncTest f N)
          ⟨lp.single 2 (Finsupp.single i n) 1,
            supportedLE_mem_complexSmearedDomain
              (supportedLE_single_single i n 1)
              (truncTest f N)⟩
          (Finsupp.single i (n + 1))
        = (f i : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ) := by
    intro N hN
    have hi_mem : i ∈ (truncTest f N).support := by
      rw [Finsupp.mem_support_iff, truncTest_apply_of_lt hN]
      exact hi
    have h := complexSmearedField_single_mode_coord
      (truncTest f N) i n hi_mem
    rw [truncTest_apply_of_lt hN] at h
    exact h
  have htend_const : Tendsto (fun N =>
        complexSmearedField (truncTest f N)
          ⟨lp.single 2 (Finsupp.single i n) 1,
            supportedLE_mem_complexSmearedDomain
              (supportedLE_single_single i n 1)
              (truncTest f N)⟩
          (Finsupp.single i (n + 1)))
      atTop (𝓝 ((f i : ℂ)
        * (Real.sqrt ((n : ℝ) + 1) : ℂ))) :=
    tendsto_atTop_of_eventually_const (i₀ := i + 1)
      (fun N hN => hcoord N (by omega))
  exact tendsto_nhds_unique htend htend_const

theorem l2Momentum_single_mode_coord {f : L2Test} {i : ℕ}
    (hi : f i ≠ 0) (n : ℕ) :
    l2Momentum f
        ⟨lp.single 2 (Finsupp.single i n) 1,
          supportedLE_mem_finiteParticleDomain
            (supportedLE_single_single i n 1)⟩
        (Finsupp.single i (n + 1))
      = (Complex.I / 2) * (f i : ℂ)
          * (Real.sqrt ((n : ℝ) + 1) : ℂ) := by
  have htend := tendsto_apply_apply
    (tendsto_trunc_l2Momentum f
      (supportedLE_single_single i n 1))
    (Finsupp.single i (n + 1))
  have hcoord : ∀ N > i,
      complexSmearedMomentum (truncTest f N)
          ⟨lp.single 2 (Finsupp.single i n) 1,
            supportedLE_mem_complexSmearedDomain
              (supportedLE_single_single i n 1)
              (truncTest f N)⟩
          (Finsupp.single i (n + 1))
        = (Complex.I / 2) * (f i : ℂ)
            * (Real.sqrt ((n : ℝ) + 1) : ℂ) := by
    intro N hN
    have hi_mem : i ∈ (truncTest f N).support := by
      rw [Finsupp.mem_support_iff, truncTest_apply_of_lt hN]
      exact hi
    have h := complexSmearedMomentum_single_mode_coord
      (truncTest f N) i n hi_mem
    rw [truncTest_apply_of_lt hN] at h
    exact h
  have htend_const : Tendsto (fun N =>
        complexSmearedMomentum (truncTest f N)
          ⟨lp.single 2 (Finsupp.single i n) 1,
            supportedLE_mem_complexSmearedDomain
              (supportedLE_single_single i n 1)
              (truncTest f N)⟩
          (Finsupp.single i (n + 1)))
      atTop (𝓝 ((Complex.I / 2) * (f i : ℂ)
        * (Real.sqrt ((n : ℝ) + 1) : ℂ))) :=
    tendsto_atTop_of_eventually_const (i₀ := i + 1)
      (fun N hN => hcoord N (by omega))
  exact tendsto_nhds_unique htend htend_const

/-- KILL: for `f ≠ 0` in `ℓ²`, `φ(f)` is unbounded on
the finite-particle domain. `ℓ²` smearing does not make
the field bounded. -/
theorem l2Field_unbounded_of_ne_zero {f : L2Test}
    (hf : f ≠ 0) :
    ¬ ∃ C : ℝ, ∀ x : finiteParticleDomain,
        ‖l2Field f x‖ ≤ C * ‖x.1‖ := by
  rintro ⟨C, hC⟩
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (by ext i; simp [h i])
  apply not_exists_bound_sqrt_mul (abs_pos.mpr hi)
  refine ⟨C, fun n => ?_⟩
  have h := hC ⟨lp.single 2 (Finsupp.single i n) 1,
    supportedLE_mem_finiteParticleDomain
      (supportedLE_single_single i n 1)⟩
  have hnorm : ‖(lp.single 2 (Finsupp.single i n) (1 : ℂ) :
      ComplexOccupationHilbert)‖ = 1 := by
    simp [lp.norm_single]
  rw [hnorm, mul_one] at h
  have hcoord := lp.norm_apply_le_norm (by simp)
    (l2Field f ⟨lp.single 2 (Finsupp.single i n) 1,
      supportedLE_mem_finiteParticleDomain
        (supportedLE_single_single i n 1)⟩)
    (Finsupp.single i (n + 1))
  rw [l2Field_single_mode_coord hi n, norm_mul,
    Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hcoord
  exact hcoord.trans h

/-- KILL: for `f ≠ 0` in `ℓ²`, `π(f)` is unbounded on
the finite-particle domain. -/
theorem l2Momentum_unbounded_of_ne_zero {f : L2Test}
    (hf : f ≠ 0) :
    ¬ ∃ C : ℝ, ∀ x : finiteParticleDomain,
        ‖l2Momentum f x‖ ≤ C * ‖x.1‖ := by
  rintro ⟨C, hC⟩
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (by ext i; simp [h i])
  have ha : (0 : ℝ) < |f i| / 2 := by
    have := abs_pos.mpr hi
    linarith
  apply not_exists_bound_sqrt_mul ha
  refine ⟨C, fun n => ?_⟩
  have h := hC ⟨lp.single 2 (Finsupp.single i n) 1,
    supportedLE_mem_finiteParticleDomain
      (supportedLE_single_single i n 1)⟩
  have hnorm : ‖(lp.single 2 (Finsupp.single i n) (1 : ℂ) :
      ComplexOccupationHilbert)‖ = 1 := by
    simp [lp.norm_single]
  rw [hnorm, mul_one] at h
  have hcoord := lp.norm_apply_le_norm (by simp)
    (l2Momentum f ⟨lp.single 2 (Finsupp.single i n) 1,
      supportedLE_mem_finiteParticleDomain
        (supportedLE_single_single i n 1)⟩)
    (Finsupp.single i (n + 1))
  rw [l2Momentum_single_mode_coord hi n, norm_mul,
    norm_mul] at hcoord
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

/-- KILL: no bounded everywhere-defined operator equals
`φ(f)` for `f ≠ 0` in `ℓ²`; the bounded-exponential
route stays blocked at `ℓ²` smearing. -/
theorem l2Field_not_bounded_operator {f : L2Test}
    (hf : f ≠ 0) :
    ¬ ∃ V : ComplexOccupationHilbert →L[ℂ]
          ComplexOccupationHilbert,
        ∀ x : finiteParticleDomain, l2Field f x = V x.1 := by
  rintro ⟨V, hV⟩
  exact l2Field_unbounded_of_ne_zero hf
    ⟨‖V‖, fun x => by
      rw [hV x]
      exact ContinuousLinearMap.le_opNorm V x.1⟩

theorem l2Momentum_not_bounded_operator {f : L2Test}
    (hf : f ≠ 0) :
    ¬ ∃ V : ComplexOccupationHilbert →L[ℂ]
          ComplexOccupationHilbert,
        ∀ x : finiteParticleDomain, l2Momentum f x = V x.1 := by
  rintro ⟨V, hV⟩
  exact l2Momentum_unbounded_of_ne_zero hf
    ⟨‖V‖, fun x => by
      rw [hV x]
      exact ContinuousLinearMap.le_opNorm V x.1⟩

/-- A vector of unbounded total occupation, in `ℓ²`:
coordinates `(1/2)ⁿ` on the configurations `n` particles
in mode `0`, zero elsewhere. -/
noncomputable def unboundedOccupationVector :
    ComplexOccupationHilbert :=
  ⟨fun c => if c = Finsupp.single 0 (c 0)
      then ((1 / 2 : ℝ) ^ (c 0) : ℂ) else 0, by
    apply memℓp_gen
    have hinj : Function.Injective
        (fun n : ℕ => Finsupp.single 0 n) := by
      intro a b hab
      have h := congrFun (congrArg DFunLike.coe hab) 0
      simpa using h
    have hiff := Function.Injective.summable_iff hinj
      (f := fun c => ‖(if c = Finsupp.single 0 (c 0)
          then ((1 / 2 : ℝ) ^ (c 0) : ℂ) else 0)‖
        ^ (2 : ℝ≥0∞).toReal)
      (g := fun n : ℕ => Finsupp.single 0 n) (by
        intro c hc
        by_contra hne
        apply hc
        refine ⟨c 0, ?_⟩
        by_contra hnot
        simp only [Function.mem_support, ne_eq,
          not_not] at hnot
        rw [if_neg (fun h => hnot h.symm)] at hne
        simp at hne)
    rw [← hiff]
    have hsum : Summable fun n : ℕ => ((1 / 4 : ℝ)) ^ n :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine hsum.congr fun n => ?_
    simp only [Function.comp_apply]
    have hsingle : (Finsupp.single 0 n) 0 = n := by simp
    rw [hsingle]
    simp [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/2:ℝ)^n)]
    rw [← pow_mul, mul_comm n 2, pow_mul]
    norm_num⟩

theorem unboundedOccupationVector_apply_single (n : ℕ) :
    unboundedOccupationVector (Finsupp.single 0 n)
      = ((1 / 2 : ℝ) ^ n : ℂ) := by
  show (if Finsupp.single 0 n
        = Finsupp.single 0 ((Finsupp.single 0 n) 0)
      then ((1 / 2 : ℝ) ^ ((Finsupp.single 0 n) 0) : ℂ)
      else 0) = _
  simp

/-- KILL: the finite-particle domain is proper. It is a
dense domain of the `ℓ²` operators as constructed, not
the whole space, and not identified here with any
closure domain. -/
theorem finiteParticleDomain_ne_top :
    finiteParticleDomain ≠ ⊤ := by
  intro htop
  have hmem : unboundedOccupationVector
      ∈ finiteParticleDomain := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨M, hM⟩ := hmem
  have hcoord := hM (Finsupp.single 0 (M + 1)) (by
    rw [totalOcc_single]; omega)
  rw [unboundedOccupationVector_apply_single] at hcoord
  have hne : ((1 / 2 : ℝ) ^ (M + 1) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0:ℝ) < (1/2:ℝ)^(M+1)).ne'
  exact hne hcoord

/-! ## The pin -/

/-- **ℓ² test sequence seat pin.** For `f, g ∈ ℓ²`:
the field and momentum exist on the finite-particle
domain as truncation limits, are symmetric formal
adjoints, obey the canonical CCR as literal compositions,
have the vacuum two-point functions `⟨f,g⟩` and
`⟨f,g⟩/4`, and remain unbounded for `f ≠ 0`; the core is
not preserved and the domain is proper. NO CLAIM,
dials 1/4. -/
theorem l2_test_sequence_seat_pin (f g : L2Test)
    (hf : f ≠ 0) :
    (∀ {M : ℕ} {x : ComplexOccupationHilbert}
      (hx : SupportedLE M x),
      l2Field f
          ⟨l2Momentum g
              ⟨x, supportedLE_mem_finiteParticleDomain hx⟩,
            supportedLE_mem_finiteParticleDomain
              (supportedLE_l2Momentum g hx)⟩
        - l2Momentum g
          ⟨l2Field f
              ⟨x, supportedLE_mem_finiteParticleDomain hx⟩,
            supportedLE_mem_finiteParticleDomain
              (supportedLE_l2Field f hx)⟩
        = (Complex.I * (l2TestInner f g : ℂ)) • x)
    ∧ (l2Field f).IsFormalAdjoint (l2Field f)
    ∧ (l2Momentum f).IsFormalAdjoint (l2Momentum f)
    ∧ inner ℂ complexOccupationVacuum
        (l2Field f
          ⟨l2Field g
              ⟨complexOccupationVacuum,
                supportedLE_mem_finiteParticleDomain
                  supportedLE_vacuum⟩,
            supportedLE_mem_finiteParticleDomain
              (supportedLE_l2Field g supportedLE_vacuum)⟩)
        = (l2TestInner f g : ℂ)
    ∧ inner ℂ complexOccupationVacuum
        (l2Momentum f
          ⟨l2Momentum g
              ⟨complexOccupationVacuum,
                supportedLE_mem_finiteParticleDomain
                  supportedLE_vacuum⟩,
            supportedLE_mem_finiteParticleDomain
              (supportedLE_l2Momentum g supportedLE_vacuum)⟩)
        = ((l2TestInner f g / 4 : ℝ) : ℂ)
    ∧ (∀ {M : ℕ} {x : ComplexOccupationHilbert}
        (hx : SupportedLE M x),
        Tendsto (fun N => complexSmearedField
            (truncTest f N)
            ⟨x, supportedLE_mem_complexSmearedDomain hx
              (truncTest f N)⟩)
          atTop (𝓝 (l2Field f
            ⟨x, supportedLE_mem_finiteParticleDomain hx⟩)))
    ∧ (¬ ∃ C : ℝ, ∀ x : finiteParticleDomain,
        ‖l2Field f x‖ ≤ C * ‖x.1‖)
    ∧ (¬ ∃ C : ℝ, ∀ x : finiteParticleDomain,
        ‖l2Momentum f x‖ ≤ C * ‖x.1‖)
    ∧ complexFiniteSupportDomain < finiteParticleDomain
    ∧ finiteParticleDomain ≠ ⊤
    ∧ l2Field geomTest
        ⟨complexOccupationVacuum,
          supportedLE_mem_finiteParticleDomain
            supportedLE_vacuum⟩
        ∉ complexFiniteSupportDomain := by
  refine ⟨fun hx => l2Field_momentum_commutator f g hx,
    l2Field_isFormalAdjoint f,
    l2Momentum_isFormalAdjoint f,
    l2Vacuum_two_point_field f g,
    l2Vacuum_two_point_momentum f g,
    fun hx => tendsto_trunc_l2Field f hx,
    l2Field_unbounded_of_ne_zero hf,
    l2Momentum_unbounded_of_ne_zero hf,
    complexFinite_lt_finiteParticleDomain,
    finiteParticleDomain_ne_top,
    l2Field_geomTest_vacuum_not_mem_core⟩

end ThetLogos
