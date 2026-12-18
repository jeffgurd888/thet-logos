import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Sequences

/-!
# ThetLogos.ScalingLimitShadowSeatPin

**Scaling-limit shadow: lattice spacing `a → 0`, the finite
correlation length `ξ(a)` in lattice units, its physical
length `a * ξ(a)`, the dimensionless lattice gap `Δ(a)` and
its physical gap `Δ(a) / a` — continuum-limit conditions,
and the kill of the fixed lattice gap. Sequence level
only. No continuum limit, continuum theory, or continuum
mass gap is constructed, claimed, or named as existing
for any model.**

The name records the *direction* of the DG lane (scaling /
continuum limit), not a result. Everything proved is about
real sequences indexed by refinement level `n : ℕ`, with
the concrete spacing shadow

`latSpacing n = 1 / (n + 1)`,  positive, antitone, `→ 0`.

**The two conversion faces (definitions, conventions on
their face).** A correlation length counted in lattice
sites, `xiLat : ℕ → ℝ`, has physical length

`physCorrLength xiLat n = latSpacing n * xiLat n`;

a dimensionless lattice spectral gap, `deltaLat : ℕ → ℝ`,
has physical gap

`physGap deltaLat n = deltaLat n / latSpacing n
                    = deltaLat n * (n + 1)`.

**Continuum-limit conditions (proved, shadow level).**

* *Finite nonzero physical correlation length forces
  divergence in lattice units:* if
  `physCorrLength xiLat → L` with `0 < L`, then
  `xiLat → +∞` — explicitly `xiLat n = physCorrLength n *
  (n + 1)`, a positive-limit sequence times a diverging
  factor. In particular `xiLat` is not uniformly bounded.
  The canonical scaling `xiLat n = L * (n + 1)` realises
  it exactly: its physical length is the constant `L`.
* *Finite physical gap forces the lattice gap to close:*
  if `physGap deltaLat → m` (any finite `m`), then
  `deltaLat = latSpacing * physGap → 0`. The canonical
  scaling `deltaLat n = m * latSpacing n` realises it
  exactly: its physical gap is the constant `m`, and the
  lattice gap tends to `0`.
* So a continuum limit at this shadow is a *joint*
  scaling: spacing `→ 0`, lattice correlation length
  `→ ∞` like `L / a`, lattice gap `→ 0` like `m * a`,
  with the two physical products held at their targets.

**Kills (proved, at full volume).**

* *Bounded lattice correlation length gives no physical
  length:* if `xiLat` is uniformly bounded (`|xiLat n| ≤ C`
  for all `n` — the operative meaning of "finite" here;
  pointwise finiteness of real numbers is vacuous), then
  `physCorrLength xiLat → 0`. Hence no uniformly bounded,
  in particular no constant, lattice correlation length
  has a positive finite physical limit. A fixed finite
  `ξ` is scaled away by `a → 0`.
* *Fixed lattice gap is not a continuum gap:* if the
  lattice gap is constant `deltaLat n = c > 0`, then
  `physGap = c * (n + 1) → +∞`; it converges to no finite
  limit. More generally any lattice gap bounded below,
  `deltaLat n ≥ c > 0` for all `n`, has physical gap
  `→ +∞` and no finite limit. A gap that stays open in
  lattice units blows up in physical units — it is not a
  finite continuum (mass) gap, and quoting it as one is
  the error this pin kills.

**Frontier / not claimed:** a continuum limit of any
concrete model; existence of any scaling limit for any
Hamiltonian / gauge family; tuning of any coupling to a
critical point; uniformity in any coupling or volume;
interchange of the spacing limit with any other limit;
a continuum Hilbert space, Hamiltonian, or spectrum;
continuum mass gap; Yang–Mills; Clay. Real sequences,
one spacing sequence, two conversion faces, the joint
scaling conditions, and the two kills — that is the
whole face.

**Grade: NO CLAIM · dials 1/4, move 0.**
-/

open Filter Topology

namespace ThetLogos

/-! ## Lattice spacing -/

/-- Lattice spacing at refinement level `n`:
`a = 1 / (n + 1)`. -/
noncomputable def latSpacing (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem latSpacing_pos (n : ℕ) : 0 < latSpacing n := by
  unfold latSpacing; positivity

theorem latSpacing_tendsto_zero :
    Tendsto latSpacing atTop (nhds 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem latSpacing_antitone : Antitone latSpacing := by
  intro a b hab
  unfold latSpacing
  apply one_div_le_one_div_of_le
  · positivity
  · exact_mod_cast Nat.add_le_add_right hab 1

theorem latSpacing_mul_succ (n : ℕ) :
    latSpacing n * ((n : ℝ) + 1) = 1 := by
  unfold latSpacing
  rw [one_div, inv_mul_cancel₀]
  positivity

theorem succ_mul_latSpacing (n : ℕ) :
    ((n : ℝ) + 1) * latSpacing n = 1 := by
  rw [mul_comm]; exact latSpacing_mul_succ n

/-- The reciprocal spacing sequence `n + 1` diverges. -/
theorem succ_tendsto_atTop :
    Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  exact h.atTop_add tendsto_const_nhds

/-! ## The two conversion faces -/

/-- Physical correlation length: spacing times the
correlation length in lattice units, `a * ξ_lat`. -/
noncomputable def physCorrLength (xiLat : ℕ → ℝ) (n : ℕ) : ℝ :=
  latSpacing n * xiLat n

/-- Physical gap: the dimensionless lattice gap divided
by the spacing, `Δ_lat / a`. -/
noncomputable def physGap (deltaLat : ℕ → ℝ) (n : ℕ) : ℝ :=
  deltaLat n / latSpacing n

theorem physCorrLength_apply (xiLat : ℕ → ℝ) (n : ℕ) :
    physCorrLength xiLat n = latSpacing n * xiLat n := rfl

theorem physGap_apply (deltaLat : ℕ → ℝ) (n : ℕ) :
    physGap deltaLat n = deltaLat n / latSpacing n := rfl

/-- The physical gap is the lattice gap times the
reciprocal spacing `n + 1`. -/
theorem physGap_eq_mul_succ (deltaLat : ℕ → ℝ) (n : ℕ) :
    physGap deltaLat n = deltaLat n * ((n : ℝ) + 1) := by
  unfold physGap latSpacing
  rw [one_div, div_inv_eq_mul]

/-- The lattice correlation length is the physical
length times the reciprocal spacing. -/
theorem xiLat_eq_physCorr_mul_succ (xiLat : ℕ → ℝ) (n : ℕ) :
    xiLat n = physCorrLength xiLat n * ((n : ℝ) + 1) := by
  calc xiLat n = xiLat n * (latSpacing n * ((n : ℝ) + 1)) := by
        rw [latSpacing_mul_succ, mul_one]
    _ = physCorrLength xiLat n * ((n : ℝ) + 1) := by
        rw [physCorrLength_apply]; ring

/-- The lattice gap is the spacing times the physical
gap: `Δ_lat = a * Δ_phys`. -/
theorem deltaLat_eq_spacing_mul_physGap
    (deltaLat : ℕ → ℝ) (n : ℕ) :
    deltaLat n = latSpacing n * physGap deltaLat n := by
  rw [physGap_eq_mul_succ]
  calc deltaLat n = deltaLat n * 1 := (mul_one _).symm
    _ = deltaLat n * (latSpacing n * ((n : ℝ) + 1)) := by
        rw [latSpacing_mul_succ]
    _ = latSpacing n * (deltaLat n * ((n : ℝ) + 1)) := by ring

/-! ## Kill I: bounded lattice correlation length scales away -/

/-- **Bounded `ξ_lat` has vanishing physical length.**
If `|xiLat n| ≤ C` at every level and the spacing tends
to `0`, the physical correlation length tends to `0`. -/
theorem physCorrLength_tendsto_zero_of_bounded
    {xiLat : ℕ → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (h : ∀ n, |xiLat n| ≤ C) :
    Tendsto (physCorrLength xiLat) atTop (nhds 0) := by
  apply squeeze_zero_norm
    (a := fun n => C * latSpacing n)
  · intro n
    rw [Real.norm_eq_abs, physCorrLength_apply, abs_mul]
    calc |latSpacing n| * |xiLat n|
        = latSpacing n * |xiLat n| := by
          rw [abs_of_pos (latSpacing_pos n)]
      _ ≤ latSpacing n * C :=
          mul_le_mul_of_nonneg_left (h n)
            (le_of_lt (latSpacing_pos n))
      _ = C * latSpacing n := by ring
  · have hlim : Tendsto (fun n => C * latSpacing n)
        atTop (nhds (C * 0)) :=
      Tendsto.const_mul C latSpacing_tendsto_zero
    simpa using hlim

/-- Constant (fixed finite) lattice correlation length:
its physical length tends to `0`. -/
theorem physCorrLength_const_tendsto_zero (c : ℝ) :
    Tendsto (physCorrLength (fun _ => c)) atTop (nhds 0) :=
  physCorrLength_tendsto_zero_of_bounded (abs_nonneg c)
    (fun _ => le_refl _)

/-- **Kill I, assembled:** a uniformly bounded lattice
correlation length has no positive physical limit —
any limit it has is `0`. -/
theorem bounded_xiLat_no_positive_phys_limit
    {xiLat : ℕ → ℝ} {C L : ℝ} (hC : 0 ≤ C)
    (h : ∀ n, |xiLat n| ≤ C) (hL : 0 < L)
    (hlim : Tendsto (physCorrLength xiLat) atTop (nhds L)) :
    False := by
  have h0 := physCorrLength_tendsto_zero_of_bounded hC h
  have hLL : L = 0 := tendsto_nhds_unique hlim h0
  exact ne_of_gt hL hLL

/-! ## Continuum correlation scaling: `ξ_lat → ∞` is forced -/

/-- **Continuum condition for correlation:** a positive
finite physical correlation limit forces the lattice
correlation length to diverge to `+∞`. -/
theorem xiLat_tendsto_atTop_of_phys_tendsto_pos
    {xiLat : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (h : Tendsto (physCorrLength xiLat) atTop (nhds L)) :
    Tendsto xiLat atTop atTop := by
  have hprod : Tendsto
      (fun n => physCorrLength xiLat n * ((n : ℝ) + 1))
      atTop atTop :=
    h.pos_mul_atTop hL succ_tendsto_atTop
  have heq : xiLat
      = fun n => physCorrLength xiLat n * ((n : ℝ) + 1) := by
    funext n; exact xiLat_eq_physCorr_mul_succ xiLat n
  rw [heq]; exact hprod

/-- A positive physical correlation limit also rules out
any uniform bound on the lattice correlation length. -/
theorem xiLat_not_bounded_of_phys_tendsto_pos
    {xiLat : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (h : Tendsto (physCorrLength xiLat) atTop (nhds L)) :
    ¬ ∃ C, ∀ n, |xiLat n| ≤ C := by
  rintro ⟨C, hC⟩
  exact bounded_xiLat_no_positive_phys_limit
    (le_trans (abs_nonneg _) (hC 0)) hC hL h

/-- The canonical correlation scaling for target `L`:
`xiLat n = L * (n + 1)`, i.e. `ξ_lat = L / a`. -/
noncomputable def canonicalXiLat (L : ℝ) (n : ℕ) : ℝ := L * ((n : ℝ) + 1)

theorem physCorrLength_canonicalXiLat (L : ℝ) (n : ℕ) :
    physCorrLength (canonicalXiLat L) n = L := by
  calc physCorrLength (canonicalXiLat L) n
      = L * (latSpacing n * ((n : ℝ) + 1)) := by
        rw [physCorrLength_apply]; unfold canonicalXiLat; ring
    _ = L := by rw [latSpacing_mul_succ, mul_one]

/-- The canonical scaling has constant physical length
`L`, hence converges to `L`. -/
theorem physCorrLength_canonicalXiLat_tendsto (L : ℝ) :
    Tendsto (physCorrLength (canonicalXiLat L)) atTop
      (nhds L) := by
  have heq : physCorrLength (canonicalXiLat L) = fun _ => L :=
    funext (physCorrLength_canonicalXiLat L)
  rw [heq]; exact tendsto_const_nhds

/-- For `0 < L` the canonical lattice correlation length
diverges, as the continuum condition requires. -/
theorem canonicalXiLat_tendsto_atTop {L : ℝ} (hL : 0 < L) :
    Tendsto (canonicalXiLat L) atTop atTop :=
  xiLat_tendsto_atTop_of_phys_tendsto_pos hL
    (physCorrLength_canonicalXiLat_tendsto L)

/-! ## Continuum gap scaling: `Δ_lat → 0` is forced -/

/-- **Continuum condition for the gap:** any finite
physical gap limit forces the lattice gap to tend to
`0`, since `Δ_lat = a * Δ_phys` with `a → 0`. -/
theorem deltaLat_tendsto_zero_of_physGap_tendsto
    {deltaLat : ℕ → ℝ} {m : ℝ}
    (h : Tendsto (physGap deltaLat) atTop (nhds m)) :
    Tendsto deltaLat atTop (nhds 0) := by
  have hprod : Tendsto
      (fun n => latSpacing n * physGap deltaLat n)
      atTop (nhds (0 * m)) :=
    latSpacing_tendsto_zero.mul h
  have heq : deltaLat
      = fun n => latSpacing n * physGap deltaLat n := by
    funext n; exact deltaLat_eq_spacing_mul_physGap deltaLat n
  rw [heq]; simpa using hprod

/-- The canonical gap scaling for target `m`:
`deltaLat n = m * latSpacing n`, i.e. `Δ_lat = m * a`. -/
noncomputable def canonicalDeltaLat (m : ℝ) (n : ℕ) : ℝ :=
  m * latSpacing n

theorem physGap_canonicalDeltaLat (m : ℝ) (n : ℕ) :
    physGap (canonicalDeltaLat m) n = m := by
  rw [physGap_eq_mul_succ]
  unfold canonicalDeltaLat
  rw [mul_assoc, latSpacing_mul_succ, mul_one]

/-- The canonical scaling has constant physical gap `m`,
hence converges to `m`. -/
theorem physGap_canonicalDeltaLat_tendsto (m : ℝ) :
    Tendsto (physGap (canonicalDeltaLat m)) atTop
      (nhds m) := by
  have heq : physGap (canonicalDeltaLat m) = fun _ => m :=
    funext (physGap_canonicalDeltaLat m)
  rw [heq]; exact tendsto_const_nhds

/-- The canonical lattice gap tends to `0`, as the
continuum condition requires. -/
theorem canonicalDeltaLat_tendsto_zero (m : ℝ) :
    Tendsto (canonicalDeltaLat m) atTop (nhds 0) := by
  have hlim : Tendsto (fun n => m * latSpacing n)
      atTop (nhds (m * 0)) :=
    Tendsto.const_mul m latSpacing_tendsto_zero
  have heq : canonicalDeltaLat m = fun n => m * latSpacing n :=
    rfl
  rw [heq]; simpa using hlim

/-! ## Kill II: a fixed lattice gap is not a continuum gap -/

/-- A lattice gap bounded below by `c > 0` has physical
gap tending to `+∞`: `Δ_phys ≥ c * (n + 1)`. -/
theorem physGap_tendsto_atTop_of_delta_ge
    {deltaLat : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ n, c ≤ deltaLat n) :
    Tendsto (physGap deltaLat) atTop atTop := by
  have hge : ∀ n : ℕ, c * ((n : ℝ) + 1) ≤ physGap deltaLat n := by
    intro n
    rw [physGap_eq_mul_succ]
    exact mul_le_mul_of_nonneg_right (h n) (by positivity)
  have hlim : Tendsto (fun n : ℕ => c * ((n : ℝ) + 1))
      atTop atTop :=
    (tendsto_const_nhds (x := c)).pos_mul_atTop hc
      succ_tendsto_atTop
  exact tendsto_atTop_mono' atTop
    (Eventually.of_forall hge) hlim

/-- **Kill II: the constant lattice gap.** For
`deltaLat n = c > 0` at every level, the physical gap
tends to `+∞`. -/
theorem physGap_const_tendsto_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (physGap (fun _ => c)) atTop atTop :=
  physGap_tendsto_atTop_of_delta_ge hc (fun _ => le_refl c)

/-- **Kill II, assembled:** a constant positive lattice
gap converges to no finite physical limit. A fixed
lattice gap is therefore not a continuum gap. -/
theorem fixed_lattice_gap_no_finite_phys_limit
    {c m : ℝ} (hc : 0 < c) :
    ¬ Tendsto (physGap (fun _ => c)) atTop (nhds m) := by
  intro hlim
  exact not_tendsto_atTop_of_tendsto_nhds hlim
    (physGap_const_tendsto_atTop hc)

/-- **Kill II, general form:** any lattice gap bounded
below by a positive constant converges to no finite
physical limit. -/
theorem lower_bounded_delta_no_finite_phys_limit
    {deltaLat : ℕ → ℝ} {c m : ℝ} (hc : 0 < c)
    (h : ∀ n, c ≤ deltaLat n) :
    ¬ Tendsto (physGap deltaLat) atTop (nhds m) := by
  intro hlim
  exact not_tendsto_atTop_of_tendsto_nhds hlim
    (physGap_tendsto_atTop_of_delta_ge hc h)

/-! ## The seat, assembled -/

section Assembled

/-- **Continuum scaling conditions, assembled.** A pair
`(xiLat, deltaLat)` whose physical correlation length
tends to `L > 0` and whose physical gap tends to a
finite `m` necessarily scales jointly: `xiLat → +∞` and
`deltaLat → 0`, while the spacing tends to `0`. -/
theorem continuumScalingConditions_forced
    {xiLat deltaLat : ℕ → ℝ} {L m : ℝ} (hL : 0 < L)
    (hcorr : Tendsto (physCorrLength xiLat) atTop (nhds L))
    (hgap : Tendsto (physGap deltaLat) atTop (nhds m)) :
    Tendsto latSpacing atTop (nhds 0)
      ∧ Tendsto xiLat atTop atTop
      ∧ Tendsto deltaLat atTop (nhds 0) :=
  ⟨latSpacing_tendsto_zero,
    xiLat_tendsto_atTop_of_phys_tendsto_pos hL hcorr,
    deltaLat_tendsto_zero_of_physGap_tendsto hgap⟩

/-- **Realisation at the shadow level:** for every
target `0 < L` and every finite `m`, the canonical pair
has physical correlation length constantly `L`,
physical gap constantly `m`, diverging lattice
correlation length, and vanishing lattice gap. This
realises the scaling *relations* only — no model, no
dynamics, and no continuum theory is produced. -/
theorem continuumScalingConditions_realised
    {L m : ℝ} (hL : 0 < L) :
    Tendsto (physCorrLength (canonicalXiLat L)) atTop
        (nhds L)
      ∧ Tendsto (physGap (canonicalDeltaLat m)) atTop
          (nhds m)
      ∧ Tendsto (canonicalXiLat L) atTop atTop
      ∧ Tendsto (canonicalDeltaLat m) atTop (nhds 0) :=
  ⟨physCorrLength_canonicalXiLat_tendsto L,
    physGap_canonicalDeltaLat_tendsto m,
    canonicalXiLat_tendsto_atTop hL,
    canonicalDeltaLat_tendsto_zero m⟩

/-- **Scaling-limit shadow seat, assembled.** The
spacing tends to `0`; the continuum conditions force
`ξ_lat → +∞` and `Δ_lat → 0` and are realised by the
canonical scalings; and both kills stand at full
volume: uniformly bounded lattice correlation length
has vanishing physical length (no positive limit), and
a fixed / lower-bounded positive lattice gap has
physical gap `→ +∞` (no finite limit), so a fixed
lattice gap is not a continuum gap. Sequence level
only; no continuum limit or continuum mass gap of any
model is claimed. -/
theorem scalingLimitShadowSeat_assembled :
    Tendsto latSpacing atTop (nhds 0)
      ∧ (∀ {xiLat : ℕ → ℝ} {L : ℝ}, 0 < L →
          Tendsto (physCorrLength xiLat) atTop (nhds L) →
          Tendsto xiLat atTop atTop)
      ∧ (∀ {deltaLat : ℕ → ℝ} {m : ℝ},
          Tendsto (physGap deltaLat) atTop (nhds m) →
          Tendsto deltaLat atTop (nhds 0))
      ∧ (∀ {xiLat : ℕ → ℝ} {C : ℝ}, 0 ≤ C →
          (∀ n, |xiLat n| ≤ C) →
          Tendsto (physCorrLength xiLat) atTop (nhds 0))
      ∧ (∀ {c m : ℝ}, 0 < c →
          ¬ Tendsto (physGap (fun _ => c)) atTop (nhds m))
      ∧ (∀ {L m : ℝ}, 0 < L →
          Tendsto (physCorrLength (canonicalXiLat L))
              atTop (nhds L)
            ∧ Tendsto (physGap (canonicalDeltaLat m))
                atTop (nhds m)) :=
  ⟨latSpacing_tendsto_zero,
    fun hL h => xiLat_tendsto_atTop_of_phys_tendsto_pos hL h,
    fun h => deltaLat_tendsto_zero_of_physGap_tendsto h,
    fun hC h =>
      physCorrLength_tendsto_zero_of_bounded hC h,
    fun hc => fixed_lattice_gap_no_finite_phys_limit hc,
    fun _hL => ⟨physCorrLength_canonicalXiLat_tendsto _,
      physGap_canonicalDeltaLat_tendsto _⟩⟩

end Assembled

end ThetLogos
