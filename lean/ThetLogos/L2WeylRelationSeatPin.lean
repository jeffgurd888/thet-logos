import ThetLogos.L2StoneWeylSeatPin

/-!
# Cross Weyl relation and additivity at `ℓ²` smearing
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

The `ℓ²` Stone brick (`L2StoneWeylSeatPin`) built the Weyl
unitaries `U(f) = exp(iφ(f))`, `V(g) = exp(iπ(g))` in
generator/series form for real `f, g ∈ ℓ²(ℕ; ℝ)`, and named
its frontier exactly: no cross Weyl relation
`U(f)V(g) = e^{-i⟨f,g⟩}V(g)U(f)` and no additivity in the
test sequence was claimed there. This brick closes that
frontier, by limits of the finite-support relations
(`WeylUnitarySeatPin`), not by a new exponential.

Route. First, strong continuity in the test sequence: for
fixed finite-particle `x`, the exponential series
`U(f)x = ∑ₙ (iφ(f))ⁿx/n!` converges uniformly for `f` in a
bounded set, because on the sector `SupportedLE M` each
application of `φ(f)` or `π(f)` raises the sector by one at
cost `sectorConst M * ‖f‖`, and the recursive sector bound
divided by `n!` is summable (ratio test, as in the analytic
vector estimate). Each term `f ↦ φ(f)ⁿx` is continuous
(jointly in the test sequence and the vector, at the sector
rate), so dominated convergence for series gives
`fₖ → f ⇒ U(fₖ)x → U(f)x` on finite-particle vectors, and
density plus isometry extends this to every vector:
`f ↦ U(f)u` and `f ↦ V(f)u` are continuous for every `u`.
Second, identification at finite support: for
`h : ℕ →₀ ℝ`, `U(finiteToL2 h) = weylFieldUnitary h` and
`V(finiteToL2 h) = weylMomentumUnitary h` as operators,
because both sides have the same exponential series on the
finite-support core (`φ(finiteToL2 h)` agrees with the core
field there, iterate by iterate) and the core is dense.
Third, pass to the limit along truncations
`finiteToL2 (truncTest f N) → f` in `ℓ²`: the finite-support
Weyl relation and additivity, applied at the truncations,
converge on both sides (isometry absorbs the moving inner
vector; `testInner` of truncations converges to
`l2TestInner`), giving at `ℓ²` smearing, for all vectors `u`:

* `U(f) (V(g) u) = exp(-i⟨f,g⟩) • V(g) (U(f) u)`,
* `U(f + g) u = U(f) (U(g) u)`, `V(f + g) u = V(f) (V(g) u)`
  (no phase: same-type additivity is exact),
* hence `U(0) = V(0) = id`, `U(-f)` and `V(-f)` are the
  two-sided inverses, same-type unitaries commute, the
  conjugations `U(f)V(g)U(-f) = exp(-i⟨f,g⟩) • V(g)` and
  `V(g)U(f)V(-g) = exp(i⟨f,g⟩) • U(f)` hold pointwise, and
  scaling `U(t • f) = l2FieldGroup f t`,
  `V(t • f) = l2MomentumGroup f t` identifies the
  test-sequence and one-parameter-group pictures.

Kills at full volume: the phase is not removable — for
`⟨f,g⟩ = π` the cross relation reads `U(f)V(g) = -V(g)U(f)`
pointwise, and there exist `f, g, u` with
`U(f)(V(g)u) ≠ V(g)(U(f)u)`, so phase-free cross
commutation at `ℓ²` smearing is false, exactly as at finite
support. Strong continuity is what is proved; no
operator-norm continuity in `f` is claimed.

FENCE ON ITS FACE: real `ℓ²` test sequences at the
complexified completed occupation seat only, unitaries in
the generator/series form of the `ℓ²` Stone brick. No
literal unbounded-operator exponential or spectral
functional calculus is claimed, because Mathlib has none
at this pin. No strictness of the finite-particle domain
inside the closure domains, no preservation of the
finite-particle domain by `U(f)`/`V(f)`, no OS bundle
inhabited, no continuum spacetime field, no represented
mass gap, NOT continuum QFT/Yang--Mills/Clay. Euclidean
covariance (E1) stands.
FRONTIER: literal unbounded functional calculus / spectral
theorem form of `exp(i·closure φ(f))`, operator-norm
continuity in the test sequence, strictness of the
finite-particle domain inside the closure domains,
preservation properties of `U(f)`/`V(f)` on domains, OS
bundle / continuum represented field.
-/
open Filter Topology
open scoped LinearPMap ENNReal

namespace ThetLogos

/-! ## Sector bound for iterates, uniform on bounded
test sequences

The recursive bound obtained by iterating the sector
estimate `‖Lx‖ ≤ sectorConst M * R * ‖x‖` while the sector
rises by one at each step. Divided by `n!` it is summable,
which is the dominating sequence for strong continuity in
the test sequence. -/

/-- Recursive sector bound: `sectorBound M R a n` bounds
`‖Lⁿx‖` when `‖x‖ ≤ a`, `x` is in sector `M`, and each
application of `L` raises the sector by one at cost
`sectorConst · R`. -/
noncomputable def sectorBound (M : ℕ) (R a : ℝ) :
    ℕ → ℝ
  | 0 => a
  | n + 1 => sectorConst (M + n) * R * sectorBound M R a n

theorem sectorBound_zero (M : ℕ) (R a : ℝ) :
    sectorBound M R a 0 = a :=
  rfl

theorem sectorBound_succ (M : ℕ) (R a : ℝ) (n : ℕ) :
    sectorBound M R a (n + 1)
      = sectorConst (M + n) * R * sectorBound M R a n :=
  rfl

theorem sectorBound_nonneg {M : ℕ} {R a : ℝ}
    (hR : 0 ≤ R) (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ sectorBound M R a n := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    rw [sectorBound_succ]
    exact mul_nonneg
      (mul_nonneg (sectorConst_nonneg _) hR) ih

/-- The sector bound divided by `n!` is summable: the
ratio at step `n` is `sectorConst (M+n) * R / (n+1)`,
eventually below `1/2`. -/
theorem summable_sectorBound_div_factorial (M : ℕ)
    {R a : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a) :
    Summable fun n : ℕ =>
      sectorBound M R a n / (Nat.factorial n : ℝ) := by
  apply summable_of_ratio_norm_eventually_le
    (r := 1 / 2) (by norm_num)
  have hev := eventually_genBound_sqrt_le (2 * R)
    (mul_nonneg (by norm_num) hR) M
  filter_upwards [hev] with n hn
  have hnn : ∀ k : ℕ, 0 ≤ sectorBound M R a k
      / (Nat.factorial k : ℝ) := fun k =>
    div_nonneg (sectorBound_nonneg hR ha k) (by positivity)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (hnn (n + 1)), abs_of_nonneg (hnn n)]
  have hfact : ((Nat.factorial (n + 1) : ℕ) : ℝ)
      = (n + 1) * (Nat.factorial n : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hfact, sectorBound_succ]
  have hpos : (0 : ℝ)
      < (n + 1) * (Nat.factorial n : ℝ) := by
    positivity
  rw [div_le_iff₀ hpos]
  have hsec : sectorConst (M + n) * R ≤ (n + 1) / 2 := by
    have h : sectorConst (M + n)
        = 2 * Real.sqrt ((M : ℝ) + n + 1) := by
      rw [sectorConst]
      congr 2
      push_cast
      ring
    rw [h]
    have := hn
    linarith [this]
  calc sectorConst (M + n) * R * sectorBound M R a n
      ≤ ((n + 1) / 2) * sectorBound M R a n :=
        mul_le_mul_of_nonneg_right hsec
          (sectorBound_nonneg hR ha n)
    _ = 1 / 2 * (sectorBound M R a n
          / (Nat.factorial n : ℝ))
          * ((n + 1) * (Nat.factorial n : ℝ)) := by
        field_simp

/-! ## Generic strong continuity in the test sequence

One argument for both `φ` and `π`: an endomorphism family
`End f` of the finite-particle domain raising the sector
by one at cost `sectorConst M * ‖f‖`, linear in `f` in the
subtraction sense, whose exponential series on
finite-particle vectors is a norm-preserving operator
`Unit f`. Then `f ↦ Unit f u` is continuous for every
vector `u`, and `Unit (finiteToL2 h)` is identified with
any finite-support unitary sharing the series on the core. -/

section GenericWeylFamily

variable {End : L2Test → finiteParticleDomain
      →ₗ[ℂ] finiteParticleDomain}
  {Unit : L2Test → ComplexOccupationHilbert
      →L[ℂ] ComplexOccupationHilbert}

theorem supportedLE_end_pow
    (hsupp : ∀ (f : L2Test) {M : ℕ}
        (x : finiteParticleDomain),
      SupportedLE M x.1
        → SupportedLE (M + 1) (End f x).1)
    (f : L2Test) {M : ℕ}
    (x : finiteParticleDomain) (hx : SupportedLE M x.1)
    (n : ℕ) :
    SupportedLE (M + n) ((End f ^ n) x).1 := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have hstep : (End f ^ (n + 1)) x
        = End f ((End f ^ n) x) := by
      rw [pow_succ', Module.End.mul_apply]
    rw [hstep]
    have h := hsupp f ((End f ^ n) x) ih
    have heq : M + n + 1 = M + (n + 1) := by ring
    rwa [heq] at h

theorem norm_end_pow_le
    (hsupp : ∀ (f : L2Test) {M : ℕ}
        (x : finiteParticleDomain),
      SupportedLE M x.1
        → SupportedLE (M + 1) (End f x).1)
    (hnormEnd : ∀ (f : L2Test) {M : ℕ}
        (x : finiteParticleDomain),
      SupportedLE M x.1
        → ‖(End f x).1‖
          ≤ sectorConst M * ‖f‖ * ‖x.1‖)
    (f : L2Test) {M : ℕ} {R : ℝ}
    (hfR : ‖f‖ ≤ R) (x : finiteParticleDomain)
    (hx : SupportedLE M x.1) (n : ℕ) :
    ‖((End f ^ n) x).1‖
      ≤ sectorBound M R ‖x.1‖ n := by
  have hR : 0 ≤ R := le_trans (norm_nonneg f) hfR
  induction n with
  | zero => simp [sectorBound_zero]
  | succ n ih =>
    have hstep : (End f ^ (n + 1)) x
        = End f ((End f ^ n) x) := by
      rw [pow_succ', Module.End.mul_apply]
    rw [hstep, sectorBound_succ]
    refine (hnormEnd f ((End f ^ n) x)
      (supportedLE_end_pow hsupp f x hx n)).trans ?_
    have h1 : sectorConst (M + n) * ‖f‖
          * ‖((End f ^ n) x).1‖
        ≤ sectorConst (M + n) * R
          * sectorBound M R ‖x.1‖ n := by
      apply mul_le_mul _ ih (norm_nonneg _)
        (mul_nonneg (sectorConst_nonneg _) hR)
      exact mul_le_mul_of_nonneg_left hfR
        (sectorConst_nonneg _)
    exact h1

/-- Joint continuity at the sector rate: if `y f` stays in
sector `M` and `(y f).1` is continuous in `f`, so is
`(End f (y f)).1`. -/
theorem continuous_end_apply_of_continuous
    (hnormEnd : ∀ (f : L2Test) {M : ℕ}
        (x : finiteParticleDomain),
      SupportedLE M x.1
        → ‖(End f x).1‖
          ≤ sectorConst M * ‖f‖ * ‖x.1‖)
    (hsub : ∀ (f g : L2Test) {M : ℕ}
        (x : finiteParticleDomain),
      SupportedLE M x.1
        → (End (f - g) x).1
          = (End f x).1 - (End g x).1)
    {M : ℕ} {y : L2Test → finiteParticleDomain}
    (hysec : ∀ f : L2Test, SupportedLE M (y f).1)
    (hy : Continuous fun f : L2Test => (y f).1) :
    Continuous fun f : L2Test => (End f (y f)).1 := by
  rw [continuous_iff_continuousAt]
  intro f0
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero
    (g := fun f : L2Test => sectorConst M
      * (‖f‖ * dist (y f).1 (y f0).1
        + ‖f - f0‖ * ‖(y f0).1‖))
    (fun f => dist_nonneg) _ _
  · intro f
    have hdecomp : (End f (y f)).1 - (End f0 (y f0)).1
        = (End f (y f - y f0)).1
          + (End (f - f0) (y f0)).1 := by
      rw [hsub f f0 (y f0) (hysec f0)]
      have h1 : (End f (y f - y f0)).1
          = (End f (y f)).1 - (End f (y f0)).1 := by
        rw [map_sub]
        rfl
      rw [h1]
      abel
    have hsec_sub : SupportedLE M (y f - y f0).1 := by
      have h := supportedLE_sub (hysec f) (hysec f0)
      simpa using h
    calc dist (End f (y f)).1 (End f0 (y f0)).1
        = ‖(End f (y f)).1 - (End f0 (y f0)).1‖ :=
          dist_eq_norm _ _
      _ ≤ ‖(End f (y f - y f0)).1‖
            + ‖(End (f - f0) (y f0)).1‖ := by
          rw [hdecomp]
          exact norm_add_le _ _
      _ ≤ sectorConst M * ‖f‖ * ‖(y f - y f0).1‖
            + sectorConst M * ‖f - f0‖
              * ‖(y f0).1‖ :=
          add_le_add (hnormEnd f _ hsec_sub)
            (hnormEnd (f - f0) _ (hysec f0))
      _ = sectorConst M
            * (‖f‖ * dist (y f).1 (y f0).1
              + ‖f - f0‖ * ‖(y f0).1‖) := by
          rw [dist_eq_norm]
          have hcoe : (y f - y f0).1
              = (y f).1 - (y f0).1 := rfl
          rw [hcoe]
          ring
  · have h1 : Tendsto (fun f : L2Test => ‖f‖)
        (𝓝 f0) (𝓝 ‖f0‖) :=
      continuous_norm.tendsto f0
    have h2 : Tendsto
        (fun f : L2Test => dist (y f).1 (y f0).1)
        (𝓝 f0) (𝓝 0) := by
      have h : Tendsto
          (fun f : L2Test => dist (y f).1 (y f0).1)
          (𝓝 f0) (𝓝 (dist (y f0).1 (y f0).1)) :=
        (hy.tendsto f0).dist
          (tendsto_const_nhds (x := (y f0).1))
      simpa using h
    have h3 : Tendsto (fun f : L2Test => ‖f - f0‖)
        (𝓝 f0) (𝓝 0) := by
      have h : Tendsto (fun f : L2Test => f - f0)
          (𝓝 f0) (𝓝 (f0 - f0)) :=
        tendsto_id.sub tendsto_const_nhds
      rw [sub_self] at h
      exact tendsto_zero_iff_norm_tendsto_zero.mp h
    have h4 := ((h1.mul h2).add
      (h3.mul (tendsto_const_nhds (x := ‖(y f0).1‖)))).const_mul
      (sectorConst M)
    simpa using h4

theorem continuous_end_pow_apply
    (hsupp : ∀ (f : L2Test) {M : ℕ}
        (x : finiteParticleDomain),
      SupportedLE M x.1
        → SupportedLE (M + 1) (End f x).1)
    (hnormEnd : ∀ (f : L2Test) {M : ℕ}
        (x : finiteParticleDomain),
      SupportedLE M x.1
        → ‖(End f x).1‖
          ≤ sectorConst M * ‖f‖ * ‖x.1‖)
    (hsub : ∀ (f g : L2Test) {M : ℕ}
        (x : finiteParticleDomain),
      SupportedLE M x.1
        → (End (f - g) x).1
          = (End f x).1 - (End g x).1)
    (n : ℕ)
    (x : finiteParticleDomain) :
    Continuous fun f : L2Test => ((End f ^ n) x).1 := by
  obtain ⟨M, hM⟩ := x.2
  induction n with
  | zero =>
    simp only [pow_zero, Module.End.one_apply]
    exact continuous_const
  | succ n ih =>
    have heq : (fun f : L2Test =>
          ((End f ^ (n + 1)) x).1)
        = fun f : L2Test =>
          (End f ((End f ^ n) x)).1 := by
      funext f
      rw [pow_succ', Module.End.mul_apply]
    rw [heq]
    exact continuous_end_apply_of_continuous hnormEnd hsub
      (fun f => supportedLE_end_pow hsupp f x hM n) ih

/-- Strong continuity on finite-particle vectors, by
dominated convergence for the exponential series. -/
theorem tendsto_unit_apply_finiteParticle
    (hseries : ∀ (f : L2Test)
        (x : finiteParticleDomain),
      Unit f x.1 = ∑' n : ℕ,
        ((Nat.factorial n : ℂ))⁻¹
          • (Complex.I ^ n • (((End f ^ n) x :
              finiteParticleDomain) :
              ComplexOccupationHilbert)))
    (hsupp : ∀ (f : L2Test) {M : ℕ}
        (x : finiteParticleDomain),
      SupportedLE M x.1
        → SupportedLE (M + 1) (End f x).1)
    (hnormEnd : ∀ (f : L2Test) {M : ℕ}
        (x : finiteParticleDomain),
      SupportedLE M x.1
        → ‖(End f x).1‖
          ≤ sectorConst M * ‖f‖ * ‖x.1‖)
    (hsub : ∀ (f g : L2Test) {M : ℕ}
        (x : finiteParticleDomain),
      SupportedLE M x.1
        → (End (f - g) x).1
          = (End f x).1 - (End g x).1)
    {ι : Type*} {𝓕 : Filter ι} {seq : ι → L2Test}
    {f : L2Test} (hseq : Tendsto seq 𝓕 (𝓝 f))
    (x : finiteParticleDomain) :
    Tendsto (fun k => Unit (seq k) x.1) 𝓕
      (𝓝 (Unit f x.1)) := by
  obtain ⟨M, hM⟩ := x.2
  have heq : (fun k => Unit (seq k) x.1)
      = fun k => ∑' n : ℕ, ((Nat.factorial n : ℂ))⁻¹
          • (Complex.I ^ n • (((End (seq k) ^ n) x :
              finiteParticleDomain) :
              ComplexOccupationHilbert)) :=
    funext fun k => hseries (seq k) x
  rw [heq, hseries f x]
  apply tendsto_tsum_of_dominated_convergence
    (bound := fun n : ℕ =>
      sectorBound M (‖f‖ + 1) ‖x.1‖ n
        / (Nat.factorial n : ℝ))
  · exact summable_sectorBound_div_factorial M
      (by positivity) (norm_nonneg _)
  · intro n
    have hcont := (continuous_end_pow_apply hsupp
      hnormEnd hsub n x).tendsto f
    exact ((hcont.comp hseq).const_smul
      (Complex.I ^ n)).const_smul
      (((Nat.factorial n : ℂ))⁻¹)
  · have hnorm_tendsto : Tendsto
        (fun k => ‖seq k‖) 𝓕 (𝓝 ‖f‖) :=
      (continuous_norm.tendsto f).comp hseq
    have hev := hnorm_tendsto.eventually
      (gt_mem_nhds (show ‖f‖ < ‖f‖ + 1 by linarith))
    filter_upwards [hev] with k hk n
    have hkR : ‖seq k‖ ≤ ‖f‖ + 1 := le_of_lt hk
    have hbound := norm_end_pow_le hsupp hnormEnd
      (seq k) hkR x hM n
    have hnorm_term : ‖((Nat.factorial n : ℂ))⁻¹
          • (Complex.I ^ n • (((End (seq k) ^ n) x :
              finiteParticleDomain) :
              ComplexOccupationHilbert))‖
        = ‖((End (seq k) ^ n) x).1‖
          / (Nat.factorial n : ℝ) := by
      rw [norm_smul, norm_smul, norm_pow, Complex.norm_I,
        one_pow, one_mul, norm_inv, Complex.norm_natCast]
      rw [div_eq_inv_mul, mul_comm]
    rw [hnorm_term]
    gcongr

theorem dist_unit_apply
    (hnormUnit : ∀ (f : L2Test)
        (u : ComplexOccupationHilbert),
      ‖Unit f u‖ = ‖u‖)
    (f : L2Test)
    (a b : ComplexOccupationHilbert) :
    dist (Unit f a) (Unit f b) = dist a b := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub,
    hnormUnit f (a - b)]

/-- Strong continuity on every vector: density of the
finite-particle domain plus isometry. -/
theorem tendsto_unit_apply
    (hseries : ∀ (f : L2Test)
        (x : finiteParticleDomain),
      Unit f x.1 = ∑' n : ℕ,
        ((Nat.factorial n : ℂ))⁻¹
          • (Complex.I ^ n • (((End f ^ n) x :
              finiteParticleDomain) :
              ComplexOccupationHilbert)))
    (hnormUnit : ∀ (f : L2Test)
        (u : ComplexOccupationHilbert),
      ‖Unit f u‖ = ‖u‖)
    (hsupp : ∀ (f : L2Test) {M : ℕ}
        (x : finiteParticleDomain),
      SupportedLE M x.1
        → SupportedLE (M + 1) (End f x).1)
    (hnormEnd : ∀ (f : L2Test) {M : ℕ}
        (x : finiteParticleDomain),
      SupportedLE M x.1
        → ‖(End f x).1‖
          ≤ sectorConst M * ‖f‖ * ‖x.1‖)
    (hsub : ∀ (f g : L2Test) {M : ℕ}
        (x : finiteParticleDomain),
      SupportedLE M x.1
        → (End (f - g) x).1
          = (End f x).1 - (End g x).1)
    {ι : Type*} {𝓕 : Filter ι} {seq : ι → L2Test}
    {f : L2Test} (hseq : Tendsto seq 𝓕 (𝓝 f))
    (u : ComplexOccupationHilbert) :
    Tendsto (fun k => Unit (seq k) u) 𝓕
      (𝓝 (Unit f u)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨x, hxmem, hxdist⟩ :=
    finiteParticleDomain_dense.exists_dist_lt u
      (show (0 : ℝ) < ε / 3 by linarith)
  have hx_tendsto := tendsto_unit_apply_finiteParticle
    hseries hsupp hnormEnd hsub hseq ⟨x, hxmem⟩
  rw [Metric.tendsto_nhds] at hx_tendsto
  have hev := hx_tendsto (ε / 3) (by linarith)
  filter_upwards [hev] with k hk
  calc dist (Unit (seq k) u) (Unit f u)
      ≤ dist (Unit (seq k) u) (Unit (seq k) x)
          + dist (Unit (seq k) x) (Unit f x)
          + dist (Unit f x) (Unit f u) := by
        refine (dist_triangle _ (Unit (seq k) x) _).trans ?_
        have h := dist_triangle (Unit (seq k) x)
          (Unit f x) (Unit f u)
        linarith
    _ = dist u x + dist (Unit (seq k) x) (Unit f x)
          + dist x u := by
        rw [dist_unit_apply hnormUnit,
          dist_unit_apply hnormUnit]
    _ < ε := by
        rw [dist_comm x u] at *
        linarith [hxdist, hk]

/-- Identification at finite support: if a finite-support
unitary has the same exponential series on the core, it
equals `Unit (finiteToL2 h)`. -/
theorem unit_finiteToL2_eq_of_core_series
    (hseries : ∀ (f : L2Test)
        (x : finiteParticleDomain),
      Unit f x.1 = ∑' n : ℕ,
        ((Nat.factorial n : ℂ))⁻¹
          • (Complex.I ^ n • (((End f ^ n) x :
              finiteParticleDomain) :
              ComplexOccupationHilbert)))
    {coreEnd : (ℕ →₀ ℝ) → ComplexCore →ₗ[ℂ] ComplexCore}
    {finiteUnit : (ℕ →₀ ℝ) →
      ComplexOccupationHilbert →L[ℂ]
        ComplexOccupationHilbert}
    (hfinite_series : ∀ (h : ℕ →₀ ℝ) (y : ComplexCore),
      finiteUnit h y.1 = ∑' n : ℕ,
        ((Nat.factorial n : ℂ))⁻¹
          • (Complex.I ^ n
            • (((coreEnd h ^ n) y : ComplexCore) :
                ComplexOccupationHilbert)))
    (hstep : ∀ (h : ℕ →₀ ℝ) (y : ComplexCore),
      (End (finiteToL2 h)
        ⟨y.1, complexFinite_le_finiteParticleDomain
          y.2⟩).1
        = (coreEnd h y).1)
    (h : ℕ →₀ ℝ) :
    Unit (finiteToL2 h) = finiteUnit h := by
  have hpow : ∀ (n : ℕ) (y : ComplexCore),
      ((End (finiteToL2 h) ^ n)
        ⟨y.1, complexFinite_le_finiteParticleDomain
          y.2⟩).1
        = ((coreEnd h ^ n) y).1 := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih =>
      intro y
      have hsubtype : (End (finiteToL2 h) ^ n)
            ⟨y.1, complexFinite_le_finiteParticleDomain
              y.2⟩
          = ⟨((coreEnd h ^ n) y).1,
              complexFinite_le_finiteParticleDomain
                ((coreEnd h ^ n) y).2⟩ :=
        Subtype.ext (ih y)
      have h1 : (End (finiteToL2 h) ^ (n + 1))
            ⟨y.1, complexFinite_le_finiteParticleDomain
              y.2⟩
          = End (finiteToL2 h)
              ((End (finiteToL2 h) ^ n)
                ⟨y.1,
                  complexFinite_le_finiteParticleDomain
                    y.2⟩) := by
        rw [pow_succ', Module.End.mul_apply]
      have h2 : (coreEnd h ^ (n + 1)) y
          = coreEnd h ((coreEnd h ^ n) y) := by
        rw [pow_succ', Module.End.mul_apply]
      rw [h1, hsubtype, h2]
      exact hstep h ((coreEnd h ^ n) y)
  apply ContinuousLinearMap.ext
  intro u
  have hdense : DenseRange
      (complexFiniteSupportDomain.subtype :
        ComplexCore → ComplexOccupationHilbert) := by
    rw [DenseRange, Submodule.coe_subtype,
      Subtype.range_coe_subtype]
    exact complexFiniteSupportDomain_dense
  have heq := hdense.equalizer
    (g := fun u => Unit (finiteToL2 h) u)
    (h := fun u => finiteUnit h u)
    (by fun_prop) (by fun_prop)
    (by
      funext y
      simp only [Function.comp_apply,
        Submodule.coe_subtype]
      rw [hseries (finiteToL2 h)
          ⟨y.1, complexFinite_le_finiteParticleDomain
            y.2⟩,
        hfinite_series h y]
      apply tsum_congr
      intro n
      rw [hpow n y])
  exact congrFun heq u

end GenericWeylFamily
/-! ## Field and momentum instances -/

theorem supportedLE_l2FieldEnd (f : L2Test) {M : ℕ}
    (x : finiteParticleDomain)
    (hx : SupportedLE M x.1) :
    SupportedLE (M + 1) (l2FieldEnd f x).1 :=
  supportedLE_l2Field f hx

theorem supportedLE_l2MomentumEnd (f : L2Test) {M : ℕ}
    (x : finiteParticleDomain)
    (hx : SupportedLE M x.1) :
    SupportedLE (M + 1) (l2MomentumEnd f x).1 :=
  supportedLE_l2Momentum f hx

theorem norm_l2FieldEnd_le (f : L2Test) {M : ℕ}
    (x : finiteParticleDomain)
    (hx : SupportedLE M x.1) :
    ‖(l2FieldEnd f x).1‖
      ≤ sectorConst M * ‖f‖ * ‖x.1‖ :=
  norm_l2Field_le f hx

theorem norm_l2MomentumEnd_le (f : L2Test) {M : ℕ}
    (x : finiteParticleDomain)
    (hx : SupportedLE M x.1) :
    ‖(l2MomentumEnd f x).1‖
      ≤ sectorConst M * ‖f‖ * ‖x.1‖ :=
  norm_l2Momentum_le f hx

theorem l2FieldEnd_sub_test_coe (f g : L2Test) {M : ℕ}
    (x : finiteParticleDomain)
    (hx : SupportedLE M x.1) :
    (l2FieldEnd (f - g) x).1
      = (l2FieldEnd f x).1 - (l2FieldEnd g x).1 :=
  l2Field_sub_test f g hx

theorem l2MomentumEnd_sub_test_coe (f g : L2Test)
    {M : ℕ} (x : finiteParticleDomain)
    (hx : SupportedLE M x.1) :
    (l2MomentumEnd (f - g) x).1
      = (l2MomentumEnd f x).1
        - (l2MomentumEnd g x).1 :=
  l2Momentum_sub_test f g hx

theorem norm_l2WeylFieldUnitary (f : L2Test)
    (u : ComplexOccupationHilbert) :
    ‖l2WeylFieldUnitary f u‖ = ‖u‖ :=
  norm_l2FieldGroup f 1 u

theorem norm_l2WeylMomentumUnitary (f : L2Test)
    (u : ComplexOccupationHilbert) :
    ‖l2WeylMomentumUnitary f u‖ = ‖u‖ :=
  norm_l2MomentumGroup f 1 u

/-- **Strong continuity in the test sequence, field**:
`fₖ → f` in `ℓ²` implies `U(fₖ)u → U(f)u` for every
vector `u`. -/
theorem tendsto_l2WeylFieldUnitary_apply
    {ι : Type*} {𝓕 : Filter ι} {seq : ι → L2Test}
    {f : L2Test} (hseq : Tendsto seq 𝓕 (𝓝 f))
    (u : ComplexOccupationHilbert) :
    Tendsto (fun k => l2WeylFieldUnitary (seq k) u) 𝓕
      (𝓝 (l2WeylFieldUnitary f u)) :=
  tendsto_unit_apply l2WeylFieldUnitary_series
    norm_l2WeylFieldUnitary supportedLE_l2FieldEnd
    norm_l2FieldEnd_le l2FieldEnd_sub_test_coe hseq u

/-- **Strong continuity in the test sequence, momentum**:
`fₖ → f` in `ℓ²` implies `V(fₖ)u → V(f)u` for every
vector `u`. -/
theorem tendsto_l2WeylMomentumUnitary_apply
    {ι : Type*} {𝓕 : Filter ι} {seq : ι → L2Test}
    {f : L2Test} (hseq : Tendsto seq 𝓕 (𝓝 f))
    (u : ComplexOccupationHilbert) :
    Tendsto (fun k => l2WeylMomentumUnitary (seq k) u)
      𝓕 (𝓝 (l2WeylMomentumUnitary f u)) :=
  tendsto_unit_apply l2WeylMomentumUnitary_series
    norm_l2WeylMomentumUnitary supportedLE_l2MomentumEnd
    norm_l2MomentumEnd_le l2MomentumEnd_sub_test_coe
    hseq u

theorem continuous_l2WeylFieldUnitary_apply
    (u : ComplexOccupationHilbert) :
    Continuous fun f : L2Test =>
      l2WeylFieldUnitary f u :=
  continuous_iff_continuousAt.mpr fun _f =>
    tendsto_l2WeylFieldUnitary_apply tendsto_id u

theorem continuous_l2WeylMomentumUnitary_apply
    (u : ComplexOccupationHilbert) :
    Continuous fun f : L2Test =>
      l2WeylMomentumUnitary f u :=
  continuous_iff_continuousAt.mpr fun _f =>
    tendsto_l2WeylMomentumUnitary_apply tendsto_id u

/-! ## Identification at finite support -/

/-- The `ℓ²` field unitary at a finite-support test
sequence is the finite-support Weyl unitary. -/
theorem l2WeylFieldUnitary_finiteToL2 (h : ℕ →₀ ℝ) :
    l2WeylFieldUnitary (finiteToL2 h)
      = weylFieldUnitary h :=
  unit_finiteToL2_eq_of_core_series
    l2WeylFieldUnitary_series
    weylFieldUnitary_series_core
    (fun h y => by
      obtain ⟨M, hM⟩ := exists_supportedLE y
      rw [l2FieldEnd_coe, coreField_coe]
      exact l2Field_finiteToL2 h hM) h

/-- The `ℓ²` momentum unitary at a finite-support test
sequence is the finite-support Weyl unitary. -/
theorem l2WeylMomentumUnitary_finiteToL2 (h : ℕ →₀ ℝ) :
    l2WeylMomentumUnitary (finiteToL2 h)
      = weylMomentumUnitary h :=
  unit_finiteToL2_eq_of_core_series
    l2WeylMomentumUnitary_series
    weylMomentumUnitary_series_core
    (fun h y => by
      obtain ⟨M, hM⟩ := exists_supportedLE y
      rw [l2MomentumEnd_coe, coreMomentum_coe]
      exact l2Momentum_finiteToL2 h hM) h

/-- Truncation limit, field: the finite-support unitaries
at the truncations of `f` converge strongly to `U(f)`. -/
theorem tendsto_weylFieldUnitary_truncTest (f : L2Test)
    (u : ComplexOccupationHilbert) :
    Tendsto (fun N => weylFieldUnitary (truncTest f N) u)
      atTop (𝓝 (l2WeylFieldUnitary f u)) := by
  have h := tendsto_l2WeylFieldUnitary_apply
    (tendsto_finiteToL2_truncTest f) u
  exact h.congr fun N => by
    rw [l2WeylFieldUnitary_finiteToL2]

/-- Truncation limit, momentum. -/
theorem tendsto_weylMomentumUnitary_truncTest
    (f : L2Test) (u : ComplexOccupationHilbert) :
    Tendsto
      (fun N => weylMomentumUnitary (truncTest f N) u)
      atTop (𝓝 (l2WeylMomentumUnitary f u)) := by
  have h := tendsto_l2WeylMomentumUnitary_apply
    (tendsto_finiteToL2_truncTest f) u
  exact h.congr fun N => by
    rw [l2WeylMomentumUnitary_finiteToL2]

/-! ## Composition limits -/

/-- Composition of strongly continuous unitary families:
if `seqF → f` and `seqG → g` in `ℓ²`, then
`Unit₁ (seqF N) (Unit₂ (seqG N) u) → Unit₁ f (Unit₂ g u)`;
isometry of `Unit₁` absorbs the moving inner vector. -/
theorem tendsto_unit_comp_apply
    {Unit₁ Unit₂ : L2Test →
      ComplexOccupationHilbert →L[ℂ]
        ComplexOccupationHilbert}
    (hnorm₁ : ∀ (f : L2Test)
        (u : ComplexOccupationHilbert),
      ‖Unit₁ f u‖ = ‖u‖)
    (htend₁ : ∀ {seq : ℕ → L2Test} {f : L2Test},
      Tendsto seq atTop (𝓝 f)
        → ∀ u : ComplexOccupationHilbert,
          Tendsto (fun N => Unit₁ (seq N) u) atTop
            (𝓝 (Unit₁ f u)))
    (htend₂ : ∀ {seq : ℕ → L2Test} {f : L2Test},
      Tendsto seq atTop (𝓝 f)
        → ∀ u : ComplexOccupationHilbert,
          Tendsto (fun N => Unit₂ (seq N) u) atTop
            (𝓝 (Unit₂ f u)))
    {seqF seqG : ℕ → L2Test} {f g : L2Test}
    (hF : Tendsto seqF atTop (𝓝 f))
    (hG : Tendsto seqG atTop (𝓝 g))
    (u : ComplexOccupationHilbert) :
    Tendsto
      (fun N => Unit₁ (seqF N) (Unit₂ (seqG N) u))
      atTop (𝓝 (Unit₁ f (Unit₂ g u))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero
    (g := fun N =>
      dist (Unit₂ (seqG N) u) (Unit₂ g u)
        + dist (Unit₁ (seqF N) (Unit₂ g u))
            (Unit₁ f (Unit₂ g u)))
    (fun N => dist_nonneg) _ _
  · intro N
    calc dist (Unit₁ (seqF N) (Unit₂ (seqG N) u))
          (Unit₁ f (Unit₂ g u))
        ≤ dist (Unit₁ (seqF N) (Unit₂ (seqG N) u))
              (Unit₁ (seqF N) (Unit₂ g u))
            + dist (Unit₁ (seqF N) (Unit₂ g u))
                (Unit₁ f (Unit₂ g u)) :=
          dist_triangle _ _ _
      _ = dist (Unit₂ (seqG N) u) (Unit₂ g u)
            + dist (Unit₁ (seqF N) (Unit₂ g u))
                (Unit₁ f (Unit₂ g u)) := by
          rw [dist_unit_apply hnorm₁]
  · have h1 := tendsto_iff_dist_tendsto_zero.mp
      (htend₂ hG u)
    have h2 := tendsto_iff_dist_tendsto_zero.mp
      (htend₁ hF (Unit₂ g u))
    simpa using h1.add h2
/-! ## The cross Weyl relation at `ℓ²` smearing -/

/-- **Cross Weyl relation at `ℓ²` smearing**:
`U(f) V(g) = exp(-i⟨f,g⟩) • V(g) U(f)` pointwise, for
real `f, g ∈ ℓ²`, by truncation limits of the
finite-support relation. -/
theorem l2Weyl_relation (f g : L2Test)
    (u : ComplexOccupationHilbert) :
    l2WeylFieldUnitary f (l2WeylMomentumUnitary g u)
      = Complex.exp
            (-Complex.I * (l2TestInner f g : ℂ))
          • l2WeylMomentumUnitary g
              (l2WeylFieldUnitary f u) := by
  have hLHS : Tendsto
      (fun N => l2WeylFieldUnitary
          (finiteToL2 (truncTest f N))
          (l2WeylMomentumUnitary
            (finiteToL2 (truncTest g N)) u))
      atTop
      (𝓝 (l2WeylFieldUnitary f
        (l2WeylMomentumUnitary g u))) :=
    tendsto_unit_comp_apply norm_l2WeylFieldUnitary
      (fun hseq u =>
        tendsto_l2WeylFieldUnitary_apply hseq u)
      (fun hseq u =>
        tendsto_l2WeylMomentumUnitary_apply hseq u)
      (tendsto_finiteToL2_truncTest f)
      (tendsto_finiteToL2_truncTest g) u
  have hphase : Tendsto
      (fun N => Complex.exp
        (-Complex.I
          * (testInner (truncTest f N)
              (truncTest g N) : ℂ)))
      atTop
      (𝓝 (Complex.exp
        (-Complex.I * (l2TestInner f g : ℂ)))) := by
    have h1 := ((Complex.continuous_ofReal.tendsto _).comp
      (tendsto_testInner_truncTest f g)).const_mul
      (-Complex.I)
    exact (Complex.continuous_exp.tendsto _).comp h1
  have hRHS : Tendsto
      (fun N => Complex.exp
            (-Complex.I
              * (testInner (truncTest f N)
                  (truncTest g N) : ℂ))
          • l2WeylMomentumUnitary
              (finiteToL2 (truncTest g N))
              (l2WeylFieldUnitary
                (finiteToL2 (truncTest f N)) u))
      atTop
      (𝓝 (Complex.exp
            (-Complex.I * (l2TestInner f g : ℂ))
          • l2WeylMomentumUnitary g
              (l2WeylFieldUnitary f u))) :=
    hphase.smul
      (tendsto_unit_comp_apply norm_l2WeylMomentumUnitary
        (fun hseq u =>
          tendsto_l2WeylMomentumUnitary_apply hseq u)
        (fun hseq u =>
          tendsto_l2WeylFieldUnitary_apply hseq u)
        (tendsto_finiteToL2_truncTest g)
        (tendsto_finiteToL2_truncTest f) u)
  have heq : ∀ N : ℕ,
      l2WeylFieldUnitary (finiteToL2 (truncTest f N))
          (l2WeylMomentumUnitary
            (finiteToL2 (truncTest g N)) u)
        = Complex.exp
              (-Complex.I
                * (testInner (truncTest f N)
                    (truncTest g N) : ℂ))
            • l2WeylMomentumUnitary
                (finiteToL2 (truncTest g N))
                (l2WeylFieldUnitary
                  (finiteToL2 (truncTest f N)) u) := by
    intro N
    rw [l2WeylFieldUnitary_finiteToL2,
      l2WeylMomentumUnitary_finiteToL2]
    exact weyl_relation _ _ _
  exact tendsto_nhds_unique hLHS
    (hRHS.congr' (Filter.Eventually.of_forall
      fun N => (heq N).symm))

/-! ## Additivity in the test sequence -/

/-- **Additivity, field**: `U(f + g) = U(f) U(g)`
pointwise at `ℓ²` smearing, no phase. -/
theorem l2WeylFieldUnitary_add_apply (f g : L2Test)
    (u : ComplexOccupationHilbert) :
    l2WeylFieldUnitary (f + g) u
      = l2WeylFieldUnitary f (l2WeylFieldUnitary g u) := by
  have hLHS : Tendsto
      (fun N => l2WeylFieldUnitary
        (finiteToL2 (truncTest (f + g) N)) u)
      atTop (𝓝 (l2WeylFieldUnitary (f + g) u)) :=
    tendsto_l2WeylFieldUnitary_apply
      (tendsto_finiteToL2_truncTest (f + g)) u
  have hRHS : Tendsto
      (fun N => l2WeylFieldUnitary
          (finiteToL2 (truncTest f N))
          (l2WeylFieldUnitary
            (finiteToL2 (truncTest g N)) u))
      atTop
      (𝓝 (l2WeylFieldUnitary f
        (l2WeylFieldUnitary g u))) :=
    tendsto_unit_comp_apply norm_l2WeylFieldUnitary
      (fun hseq u =>
        tendsto_l2WeylFieldUnitary_apply hseq u)
      (fun hseq u =>
        tendsto_l2WeylFieldUnitary_apply hseq u)
      (tendsto_finiteToL2_truncTest f)
      (tendsto_finiteToL2_truncTest g) u
  have heq : ∀ N : ℕ,
      l2WeylFieldUnitary
          (finiteToL2 (truncTest (f + g) N)) u
        = l2WeylFieldUnitary
            (finiteToL2 (truncTest f N))
            (l2WeylFieldUnitary
              (finiteToL2 (truncTest g N)) u) := by
    intro N
    have htrunc : finiteToL2 (truncTest (f + g) N)
        = finiteToL2
            (truncTest f N + truncTest g N) := by
      rw [truncTest_add]
    rw [htrunc, l2WeylFieldUnitary_finiteToL2,
      weylFieldUnitary_add_apply,
      ← l2WeylFieldUnitary_finiteToL2,
      ← l2WeylFieldUnitary_finiteToL2]
  exact tendsto_nhds_unique hLHS
    (hRHS.congr' (Filter.Eventually.of_forall
      fun N => (heq N).symm))

/-- **Additivity, momentum**: `V(f + g) = V(f) V(g)`
pointwise at `ℓ²` smearing, no phase. -/
theorem l2WeylMomentumUnitary_add_apply (f g : L2Test)
    (u : ComplexOccupationHilbert) :
    l2WeylMomentumUnitary (f + g) u
      = l2WeylMomentumUnitary f
          (l2WeylMomentumUnitary g u) := by
  have hLHS : Tendsto
      (fun N => l2WeylMomentumUnitary
        (finiteToL2 (truncTest (f + g) N)) u)
      atTop (𝓝 (l2WeylMomentumUnitary (f + g) u)) :=
    tendsto_l2WeylMomentumUnitary_apply
      (tendsto_finiteToL2_truncTest (f + g)) u
  have hRHS : Tendsto
      (fun N => l2WeylMomentumUnitary
          (finiteToL2 (truncTest f N))
          (l2WeylMomentumUnitary
            (finiteToL2 (truncTest g N)) u))
      atTop
      (𝓝 (l2WeylMomentumUnitary f
        (l2WeylMomentumUnitary g u))) :=
    tendsto_unit_comp_apply norm_l2WeylMomentumUnitary
      (fun hseq u =>
        tendsto_l2WeylMomentumUnitary_apply hseq u)
      (fun hseq u =>
        tendsto_l2WeylMomentumUnitary_apply hseq u)
      (tendsto_finiteToL2_truncTest f)
      (tendsto_finiteToL2_truncTest g) u
  have heq : ∀ N : ℕ,
      l2WeylMomentumUnitary
          (finiteToL2 (truncTest (f + g) N)) u
        = l2WeylMomentumUnitary
            (finiteToL2 (truncTest f N))
            (l2WeylMomentumUnitary
              (finiteToL2 (truncTest g N)) u) := by
    intro N
    have htrunc : finiteToL2 (truncTest (f + g) N)
        = finiteToL2
            (truncTest f N + truncTest g N) := by
      rw [truncTest_add]
    rw [htrunc, l2WeylMomentumUnitary_finiteToL2,
      weylMomentumUnitary_add_apply,
      ← l2WeylMomentumUnitary_finiteToL2,
      ← l2WeylMomentumUnitary_finiteToL2]
  exact tendsto_nhds_unique hLHS
    (hRHS.congr' (Filter.Eventually.of_forall
      fun N => (heq N).symm))
/-! ## Corollaries: zero, inverses, commutation,
conjugation -/

theorem l2WeylFieldUnitary_zero_apply
    (u : ComplexOccupationHilbert) :
    l2WeylFieldUnitary 0 u = u := by
  have h0 : complexOfRealTest (0 : ℕ →₀ ℝ) = 0 := by
    ext i
    simp [complexOfRealTest_apply]
  rw [← finiteToL2_zero, l2WeylFieldUnitary_finiteToL2,
    weylFieldUnitary_apply, h0]
  simp [weylDisplacement_zero]

theorem l2WeylMomentumUnitary_zero_apply
    (u : ComplexOccupationHilbert) :
    l2WeylMomentumUnitary 0 u = u := by
  have h0 : complexOfRealTest (0 : ℕ →₀ ℝ) = 0 := by
    ext i
    simp [complexOfRealTest_apply]
  rw [← finiteToL2_zero,
    l2WeylMomentumUnitary_finiteToL2,
    weylMomentumUnitary_apply, h0]
  simp [weylDisplacement_zero]

theorem l2WeylFieldUnitary_neg_apply (f : L2Test)
    (u : ComplexOccupationHilbert) :
    l2WeylFieldUnitary (-f)
        (l2WeylFieldUnitary f u) = u := by
  have h := l2WeylFieldUnitary_add_apply (-f) f u
  rw [neg_add_cancel, l2WeylFieldUnitary_zero_apply] at h
  exact h.symm

theorem l2WeylFieldUnitary_apply_neg (f : L2Test)
    (u : ComplexOccupationHilbert) :
    l2WeylFieldUnitary f
        (l2WeylFieldUnitary (-f) u) = u := by
  have h := l2WeylFieldUnitary_add_apply f (-f) u
  rw [add_neg_cancel, l2WeylFieldUnitary_zero_apply] at h
  exact h.symm

theorem l2WeylMomentumUnitary_neg_apply (f : L2Test)
    (u : ComplexOccupationHilbert) :
    l2WeylMomentumUnitary (-f)
        (l2WeylMomentumUnitary f u) = u := by
  have h := l2WeylMomentumUnitary_add_apply (-f) f u
  rw [neg_add_cancel,
    l2WeylMomentumUnitary_zero_apply] at h
  exact h.symm

theorem l2WeylMomentumUnitary_apply_neg (f : L2Test)
    (u : ComplexOccupationHilbert) :
    l2WeylMomentumUnitary f
        (l2WeylMomentumUnitary (-f) u) = u := by
  have h := l2WeylMomentumUnitary_add_apply f (-f) u
  rw [add_neg_cancel,
    l2WeylMomentumUnitary_zero_apply] at h
  exact h.symm

theorem l2WeylFieldUnitary_comm (f g : L2Test)
    (u : ComplexOccupationHilbert) :
    l2WeylFieldUnitary f (l2WeylFieldUnitary g u)
      = l2WeylFieldUnitary g
          (l2WeylFieldUnitary f u) := by
  rw [← l2WeylFieldUnitary_add_apply,
    ← l2WeylFieldUnitary_add_apply, add_comm]

theorem l2WeylMomentumUnitary_comm (f g : L2Test)
    (u : ComplexOccupationHilbert) :
    l2WeylMomentumUnitary f
        (l2WeylMomentumUnitary g u)
      = l2WeylMomentumUnitary g
          (l2WeylMomentumUnitary f u) := by
  rw [← l2WeylMomentumUnitary_add_apply,
    ← l2WeylMomentumUnitary_add_apply, add_comm]

/-- Cross relation, swapped order:
`V(g) U(f) = exp(i⟨f,g⟩) • U(f) V(g)` pointwise. -/
theorem l2Weyl_relation_swap (f g : L2Test)
    (u : ComplexOccupationHilbert) :
    l2WeylMomentumUnitary g (l2WeylFieldUnitary f u)
      = Complex.exp (Complex.I * (l2TestInner f g : ℂ))
          • l2WeylFieldUnitary f
              (l2WeylMomentumUnitary g u) := by
  have h := l2Weyl_relation f g u
  calc l2WeylMomentumUnitary g (l2WeylFieldUnitary f u)
      = Complex.exp
            (Complex.I * (l2TestInner f g : ℂ))
          • (Complex.exp
              (-Complex.I * (l2TestInner f g : ℂ))
            • l2WeylMomentumUnitary g
                (l2WeylFieldUnitary f u)) := by
        rw [smul_smul, ← Complex.exp_add]
        have hsum : Complex.I * (l2TestInner f g : ℂ)
            + -Complex.I * (l2TestInner f g : ℂ) = 0 := by
          ring
        rw [hsum]
        simp
    _ = Complex.exp
            (Complex.I * (l2TestInner f g : ℂ))
          • l2WeylFieldUnitary f
              (l2WeylMomentumUnitary g u) := by
        rw [← h]

/-- Conjugation of `V(g)` by `U(f)`:
`U(f) V(g) U(-f) = exp(-i⟨f,g⟩) • V(g)` pointwise. -/
theorem l2WeylField_conj_momentum (f g : L2Test)
    (u : ComplexOccupationHilbert) :
    l2WeylFieldUnitary f
        (l2WeylMomentumUnitary g
          (l2WeylFieldUnitary (-f) u))
      = Complex.exp
            (-Complex.I * (l2TestInner f g : ℂ))
          • l2WeylMomentumUnitary g u := by
  rw [l2Weyl_relation f g (l2WeylFieldUnitary (-f) u),
    l2WeylFieldUnitary_apply_neg]

/-- Conjugation of `U(f)` by `V(g)`:
`V(g) U(f) V(-g) = exp(i⟨f,g⟩) • U(f)` pointwise. -/
theorem l2WeylMomentum_conj_field (f g : L2Test)
    (u : ComplexOccupationHilbert) :
    l2WeylMomentumUnitary g
        (l2WeylFieldUnitary f
          (l2WeylMomentumUnitary (-g) u))
      = Complex.exp (Complex.I * (l2TestInner f g : ℂ))
          • l2WeylFieldUnitary f u := by
  rw [l2Weyl_relation_swap f g
      (l2WeylMomentumUnitary (-g) u),
    l2WeylMomentumUnitary_apply_neg]

/-! ## Scaling: test sequence versus one-parameter group -/

theorem l2FieldEnd_smul_test_coe (t : ℝ) (f : L2Test)
    (x : finiteParticleDomain) :
    (l2FieldEnd (t • f) x).1
      = (t : ℂ) • (l2FieldEnd f x).1 := by
  obtain ⟨M, hM⟩ := x.2
  exact l2Field_smul_test t f hM

theorem l2MomentumEnd_smul_test_coe (t : ℝ) (f : L2Test)
    (x : finiteParticleDomain) :
    (l2MomentumEnd (t • f) x).1
      = (t : ℂ) • (l2MomentumEnd f x).1 := by
  obtain ⟨M, hM⟩ := x.2
  exact l2Momentum_smul_test t f hM

theorem end_pow_smul_test_coe
    {End : L2Test → finiteParticleDomain
      →ₗ[ℂ] finiteParticleDomain}
    (hsmul : ∀ (t : ℝ) (f : L2Test)
        (x : finiteParticleDomain),
      (End (t • f) x).1 = (t : ℂ) • (End f x).1)
    (t : ℝ) (f : L2Test) (x : finiteParticleDomain)
    (n : ℕ) :
    ((End (t • f) ^ n) x).1
      = (t : ℂ) ^ n • ((End f ^ n) x).1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (End (t • f) ^ (n + 1)) x
        = End (t • f) ((End (t • f) ^ n) x) := by
      rw [pow_succ', Module.End.mul_apply]
    have h2 : (End f ^ (n + 1)) x
        = End f ((End f ^ n) x) := by
      rw [pow_succ', Module.End.mul_apply]
    have hsubtype : (End (t • f) ^ n) x
        = (t : ℂ) ^ n • ((End f ^ n) x) :=
      Subtype.ext ih
    rw [h1, h2, hsmul t f ((End (t • f) ^ n) x),
      hsubtype, map_smul, Submodule.coe_smul, smul_smul,
      pow_succ']

theorem l2FieldEnd_pow_smul_test_coe (t : ℝ)
    (f : L2Test) (x : finiteParticleDomain) (n : ℕ) :
    ((l2FieldEnd (t • f) ^ n) x).1
      = (t : ℂ) ^ n • ((l2FieldEnd f ^ n) x).1 :=
  end_pow_smul_test_coe l2FieldEnd_smul_test_coe t f x n

theorem l2MomentumEnd_pow_smul_test_coe (t : ℝ)
    (f : L2Test) (x : finiteParticleDomain) (n : ℕ) :
    ((l2MomentumEnd (t • f) ^ n) x).1
      = (t : ℂ) ^ n • ((l2MomentumEnd f ^ n) x).1 :=
  end_pow_smul_test_coe l2MomentumEnd_smul_test_coe
    t f x n

/-- Two continuous linear maps agreeing on the
finite-particle domain are equal. -/
theorem clm_ext_finiteParticle
    {A B : ComplexOccupationHilbert →L[ℂ]
      ComplexOccupationHilbert}
    (h : ∀ x : finiteParticleDomain, A x.1 = B x.1) :
    A = B := by
  apply ContinuousLinearMap.ext
  intro u
  have hdense : DenseRange
      (finiteParticleDomain.subtype :
        finiteParticleDomain →
          ComplexOccupationHilbert) := by
    rw [DenseRange, Submodule.coe_subtype,
      Subtype.range_coe_subtype]
    exact finiteParticleDomain_dense
  have heq := hdense.equalizer
    (g := fun u => A u) (h := fun u => B u)
    (by fun_prop) (by fun_prop)
    (by
      funext x
      simp only [Function.comp_apply,
        Submodule.coe_subtype]
      exact h x)
  exact congrFun heq u

/-- Scaling, field: `U(t • f) = l2FieldGroup f t`, the
test-sequence and one-parameter-group pictures agree. -/
theorem l2WeylFieldUnitary_smul (t : ℝ) (f : L2Test)
    (u : ComplexOccupationHilbert) :
    l2WeylFieldUnitary (t • f) u
      = l2FieldGroup f t u := by
  have h : l2WeylFieldUnitary (t • f)
      = l2FieldGroup f t := by
    apply clm_ext_finiteParticle
    intro x
    rw [l2WeylFieldUnitary_series, l2FieldGroup_series]
    apply tsum_congr
    intro n
    rw [l2FieldEnd_pow_smul_test_coe]
    simp only [smul_smul]
    congr 1
    ring
  rw [h]

/-- Scaling, momentum: `V(t • f) = l2MomentumGroup f t`. -/
theorem l2WeylMomentumUnitary_smul (t : ℝ) (f : L2Test)
    (u : ComplexOccupationHilbert) :
    l2WeylMomentumUnitary (t • f) u
      = l2MomentumGroup f t u := by
  have h : l2WeylMomentumUnitary (t • f)
      = l2MomentumGroup f t := by
    apply clm_ext_finiteParticle
    intro x
    rw [l2WeylMomentumUnitary_series,
      l2MomentumGroup_series]
    apply tsum_congr
    intro n
    rw [l2MomentumEnd_pow_smul_test_coe]
    simp only [smul_smul]
    congr 1
    ring
  rw [h]

theorem l2WeylFieldUnitary_add_smul (s t : ℝ)
    (f : L2Test) (u : ComplexOccupationHilbert) :
    l2WeylFieldUnitary ((s + t) • f) u
      = l2WeylFieldUnitary (s • f)
          (l2WeylFieldUnitary (t • f) u) := by
  rw [add_smul]
  exact l2WeylFieldUnitary_add_apply _ _ _

theorem l2WeylMomentumUnitary_add_smul (s t : ℝ)
    (f : L2Test) (u : ComplexOccupationHilbert) :
    l2WeylMomentumUnitary ((s + t) • f) u
      = l2WeylMomentumUnitary (s • f)
          (l2WeylMomentumUnitary (t • f) u) := by
  rw [add_smul]
  exact l2WeylMomentumUnitary_add_apply _ _ _

/-! ## Kill: the phase is not removable -/

/-- Kill: phase-free cross commutation at `ℓ²` smearing
is false. For the single-mode test sequence embedded in
`ℓ²`, `U(f)(V(f)Ω) ≠ V(f)(U(f)Ω)`. -/
theorem exists_l2Weyl_not_commute :
    ∃ (f g : L2Test) (u : ComplexOccupationHilbert),
      l2WeylFieldUnitary f (l2WeylMomentumUnitary g u)
        ≠ l2WeylMomentumUnitary g
            (l2WeylFieldUnitary f u) := by
  refine ⟨finiteToL2 (Finsupp.single 0 1),
    finiteToL2 (Finsupp.single 0 1),
    complexOccupationVacuum, ?_⟩
  intro hcomm
  have hrel := l2Weyl_relation
    (finiteToL2 (Finsupp.single 0 1))
    (finiteToL2 (Finsupp.single 0 1))
    complexOccupationVacuum
  have hinner : l2TestInner
        (finiteToL2 (Finsupp.single 0 1))
        (finiteToL2 (Finsupp.single 0 1)) = 1 := by
    rw [l2TestInner_finiteToL2]
    unfold testInner
    simp
  rw [hinner, hcomm] at hrel
  set v := l2WeylMomentumUnitary
      (finiteToL2 (Finsupp.single 0 1))
      (l2WeylFieldUnitary
        (finiteToL2 (Finsupp.single 0 1))
        complexOccupationVacuum) with hv
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hnorm : ‖v‖ = 1 := by
      rw [hv, norm_l2WeylMomentumUnitary,
        norm_l2WeylFieldUnitary,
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
/-! ## Headline pin -/

/-- Headline pin, scoped fence on its face: at real `ℓ²`
smearing, `U(f)` and `V(g)` are strongly continuous in
the test sequence, agree with the finite-support Weyl
unitaries at finite support and are strong limits of the
truncation unitaries, satisfy the cross Weyl relation
`U(f)V(g) = exp(-i⟨f,g⟩) • V(g)U(f)` and exact same-type
additivity `U(f+g) = U(f)U(g)`, `V(f+g) = V(f)V(g)`
pointwise, with `U(0) = V(0) = id`, `U(-f)`/`V(-f)` the
inverses, scaling `U(t • f) = l2FieldGroup f t`,
`V(t • f) = l2MomentumGroup f t`, and phase-free cross
commutation false. NO CLAIM, dials 1/4: this is not
continuum QFT, not Yang--Mills, not Clay; no literal
unbounded functional calculus, no operator-norm
continuity in the test sequence, and no OS bundle or
continuum represented field is claimed. -/
theorem l2_weyl_relation_seat_pin (f g : L2Test) :
    (∀ (seq : ℕ → L2Test),
        Tendsto seq atTop (𝓝 f)
          → ∀ u : ComplexOccupationHilbert,
            Tendsto
              (fun N => l2WeylFieldUnitary (seq N) u)
              atTop (𝓝 (l2WeylFieldUnitary f u)))
      ∧ (∀ (seq : ℕ → L2Test),
          Tendsto seq atTop (𝓝 g)
            → ∀ u : ComplexOccupationHilbert,
              Tendsto
                (fun N =>
                  l2WeylMomentumUnitary (seq N) u)
                atTop
                (𝓝 (l2WeylMomentumUnitary g u)))
      ∧ (∀ h : ℕ →₀ ℝ,
          l2WeylFieldUnitary (finiteToL2 h)
            = weylFieldUnitary h
            ∧ l2WeylMomentumUnitary (finiteToL2 h)
              = weylMomentumUnitary h)
      ∧ (∀ u : ComplexOccupationHilbert,
          Tendsto
            (fun N =>
              weylFieldUnitary (truncTest f N) u)
            atTop (𝓝 (l2WeylFieldUnitary f u))
            ∧ Tendsto
              (fun N =>
                weylMomentumUnitary (truncTest g N) u)
              atTop (𝓝 (l2WeylMomentumUnitary g u)))
      ∧ (∀ u : ComplexOccupationHilbert,
          l2WeylFieldUnitary f
              (l2WeylMomentumUnitary g u)
            = Complex.exp
                  (-Complex.I * (l2TestInner f g : ℂ))
                • l2WeylMomentumUnitary g
                    (l2WeylFieldUnitary f u))
      ∧ (∀ u : ComplexOccupationHilbert,
          l2WeylFieldUnitary (f + g) u
            = l2WeylFieldUnitary f
                (l2WeylFieldUnitary g u)
            ∧ l2WeylMomentumUnitary (f + g) u
              = l2WeylMomentumUnitary f
                  (l2WeylMomentumUnitary g u))
      ∧ (∀ u : ComplexOccupationHilbert,
          l2WeylFieldUnitary 0 u = u
            ∧ l2WeylMomentumUnitary 0 u = u
            ∧ l2WeylFieldUnitary (-f)
                (l2WeylFieldUnitary f u) = u
            ∧ l2WeylMomentumUnitary (-g)
                (l2WeylMomentumUnitary g u) = u)
      ∧ (∀ (t : ℝ) (u : ComplexOccupationHilbert),
          l2WeylFieldUnitary (t • f) u
            = l2FieldGroup f t u
            ∧ l2WeylMomentumUnitary (t • g) u
              = l2MomentumGroup g t u)
      ∧ ∃ (f' g' : L2Test)
          (u : ComplexOccupationHilbert),
          l2WeylFieldUnitary f'
              (l2WeylMomentumUnitary g' u)
            ≠ l2WeylMomentumUnitary g'
                (l2WeylFieldUnitary f' u) :=
  ⟨fun _seq hseq u =>
      tendsto_l2WeylFieldUnitary_apply hseq u,
    fun _seq hseq u =>
      tendsto_l2WeylMomentumUnitary_apply hseq u,
    fun h => ⟨l2WeylFieldUnitary_finiteToL2 h,
      l2WeylMomentumUnitary_finiteToL2 h⟩,
    fun u => ⟨tendsto_weylFieldUnitary_truncTest f u,
      tendsto_weylMomentumUnitary_truncTest g u⟩,
    fun u => l2Weyl_relation f g u,
    fun u => ⟨l2WeylFieldUnitary_add_apply f g u,
      l2WeylMomentumUnitary_add_apply f g u⟩,
    fun u => ⟨l2WeylFieldUnitary_zero_apply u,
      l2WeylMomentumUnitary_zero_apply u,
      l2WeylFieldUnitary_neg_apply f u,
      l2WeylMomentumUnitary_neg_apply g u⟩,
    fun t u => ⟨l2WeylFieldUnitary_smul t f u,
      l2WeylMomentumUnitary_smul t g u⟩,
    exists_l2Weyl_not_commute⟩

end ThetLogos
