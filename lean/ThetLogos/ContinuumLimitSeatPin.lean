import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Campaign D (CL) — ContinuumLimitSeatPin, standalone seat, NOT integrated

Audit basis (2026-12-15): in-tree continuum seats exist at finite/truncation
grade (InfiniteModeContinuumSpectrumUniformPin, UniformMassGapPin,
ContinuumGaugeGroupPin, Renormalization tree algebra). No controlled
discretization→continuum convergence theorem, no renormalization-group
convergence, no continuum QFT. This file seats the analytic skeleton only:
mesh → 0, consistency error bound ⇒ observable convergence,
renormalization factor → 1 preserves limit, contractive RG step ⇒ fixed
point. Kills: constant mesh/error does not vanish; diverging renormalization
factor destroys convergence to 0. This is NOT a continuum limit of any
gauge theory, NOT renormalization of Yang–Mills, NOT Clay. NO CLAIM.
-/

namespace CampaignD

open Filter Topology

/-- Lattice spacing at refinement level n. -/
noncomputable def mesh (n : ℕ) : ℝ := 1 / (n + 1)

theorem mesh_pos (n : ℕ) : 0 < mesh n := by
  unfold mesh; positivity

theorem mesh_tendsto_zero : Tendsto mesh atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  exact h

theorem mesh_antitone : Antitone mesh := by
  intro a b hab
  unfold mesh
  apply one_div_le_one_div_of_le
  · positivity
  · exact_mod_cast Nat.add_le_add_right hab 1

/-- Consistency: error bounded by C·mesh vanishes. -/
theorem error_bound_tendsto_zero {C : ℝ} {e : ℕ → ℝ}
    (hC : 0 ≤ C) (he : ∀ n, |e n| ≤ C * mesh n) :
    Tendsto e atTop (𝓝 0) := by
  apply squeeze_zero_norm (f := e) (fun n => by simpa [Real.norm_eq_abs] using he n)
  have : Tendsto (fun n => C * mesh n) atTop (𝓝 (C * 0)) :=
    Tendsto.const_mul C mesh_tendsto_zero
  simpa using this

/-- Consistency + stability seat: observable within C·mesh of L converges to L. -/
theorem observable_converges {C L : ℝ} {a : ℕ → ℝ}
    (hC : 0 ≤ C) (ha : ∀ n, |a n - L| ≤ C * mesh n) :
    Tendsto a atTop (𝓝 L) := by
  have h := error_bound_tendsto_zero hC ha
  have h2 : Tendsto (fun n => (a n - L) + L) atTop (𝓝 (0 + L)) :=
    h.add_const L
  simpa using h2

/-- Renormalization: factor Z n → 1 preserves a convergent observable. -/
theorem renorm_factor_one_preserves {Z a : ℕ → ℝ} {L : ℝ}
    (hZ : Tendsto Z atTop (𝓝 1)) (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun n => Z n * a n) atTop (𝓝 L) := by
  have h := hZ.mul ha
  simpa using h

/-- Renormalized coupling: bare coupling converging, Z → z, product converges. -/
theorem renorm_coupling_converges {Z g : ℕ → ℝ} {z L : ℝ}
    (hZ : Tendsto Z atTop (𝓝 z)) (hg : Tendsto g atTop (𝓝 L)) :
    Tendsto (fun n => Z n * g n) atTop (𝓝 (z * L)) :=
  hZ.mul hg

/-- Contractive RG step: distance to fixed point decays geometrically. -/
theorem rg_distance_bound {g : ℕ → ℝ} {gstar q : ℝ}
    (hq : 0 ≤ q) (hstep : ∀ n, |g (n + 1) - gstar| ≤ q * |g n - gstar|) :
    ∀ n, |g n - gstar| ≤ q ^ n * |g 0 - gstar| := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
      calc |g (k + 1) - gstar| ≤ q * |g k - gstar| := hstep k
        _ ≤ q * (q ^ k * |g 0 - gstar|) :=
            mul_le_mul_of_nonneg_left ih hq
        _ = q ^ (k + 1) * |g 0 - gstar| := by ring

/-- Contractive RG flow (q < 1) converges to the fixed point. -/
theorem rg_converges_to_fixed_point {g : ℕ → ℝ} {gstar q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ n, |g (n + 1) - gstar| ≤ q * |g n - gstar|) :
    Tendsto g atTop (𝓝 gstar) := by
  have hbound := rg_distance_bound hq0 hstep
  have hzero : Tendsto (fun n => q ^ n * |g 0 - gstar|) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
    have h2 := h.mul_const |g 0 - gstar|
    simpa using h2
  have hdiff : Tendsto (fun n => g n - gstar) atTop (𝓝 0) := by
    exact squeeze_zero_norm (f := fun n => g n - gstar) (fun n => by simpa [Real.norm_eq_abs] using hbound n) hzero
  have h2 : Tendsto (fun n => (g n - gstar) + gstar) atTop (𝓝 (0 + gstar)) :=
    hdiff.add_const gstar
  simpa using h2

/-- Boundary compatibility seat: restrictions commuting with refinement
    preserve the limit observable. -/
theorem boundary_compatible_limit {a : ℕ → ℝ} {L c : ℝ}
    (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun n => a n + c) atTop (𝓝 (L + c)) :=
  ha.add_const c

/-- KILL: constant nonzero error does not vanish — consistency is priced. -/
theorem constant_error_not_tendsto_zero {c : ℝ} (hc : c ≠ 0) :
    ¬ Tendsto (fun _ : ℕ => c) atTop (𝓝 0) := by
  intro h
  have := tendsto_nhds_unique h tendsto_const_nhds
  exact hc this.symm

/-- KILL: diverging renormalization factor destroys convergence to zero. -/
theorem diverging_renorm_not_tendsto_zero :
    ¬ Tendsto (fun n : ℕ => (n + 1 : ℝ) * 1) atTop (𝓝 0) := by
  intro h
  rw [Metric.tendsto_atTop] at h
  obtain ⟨N, hN⟩ := h 1 one_pos
  have := hN N le_rfl
  simp only [mul_one, Real.dist_eq, sub_zero] at this
  have hge : (1 : ℝ) ≤ |(N + 1 : ℝ)| := by
    rw [abs_of_nonneg (by positivity)]
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  linarith

end CampaignD
