import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-!
# ThetLogos.ThermodynamicLimitShadowSeatPin

**Thermodynamic-limit shadow: finite-volume pressure /
free-energy sequences, convergence under uniform bounds,
subsequential limits — and kills of divergence / no-limit.
Sequence level only. No thermodynamic limit is constructed,
claimed, or named as existing for any model.**

The name records the *direction* of the DG lane
(thermodynamic limit), not a result. Everything proved in
this file is about real sequences indexed by finite volume
`n : ℕ`:

**Setup.** A finite-volume pressure sequence is any
`p : ℕ → ℝ`. The concrete finite-volume face is also
recorded: for a log-partition sequence `logZ : ℕ → ℝ` and
positive volumes `vol : ℕ → ℝ`, the finite-volume pressure
is `logZ n / vol n` (`fvThermoPressure`), and if
`logZ n = vol n * p n` with `vol n ≠ 0` that quotient is
exactly `p n`. The free-energy density shadow is the
negative pressure, `fvThermoFreeEnergy p n = - p n`
(the `β = 1` shadow face; no model, Hamiltonian, or
partition function of any concrete system is part of the
data).

**What is proved.**

* *Uniform bounds:* convergence implies a uniform bound;
  a uniform bound passes to any limit (`|L| ≤ C`) and to
  every subsequence; the free-energy shadow has the same
  uniform bound as the pressure.
* *Subsequential limits (Bolzano–Weierstrass shadow):*
  every uniformly bounded pressure sequence has a
  subsequence converging to some `L` with `|L| ≤ C`.
  This is a **shadow only**: it produces a subsequential
  limit of a real sequence, not a thermodynamic limit of
  any model — no uniformity in any coupling, no
  interchange of limits, no limiting state or measure.
* *When the limit exists, it controls everything:* if
  `p → L` then every subsequence converges to `L`, the
  limit is unique, and the free-energy shadow converges
  to `-L`. Cauchy sequences converge; monotone sequences
  bounded above converge (to their supremum); a sequence
  squeezed between two sequences with the same limit
  converges to that limit.
* *Kills (proved):* a uniform bound does **not** imply
  convergence and does **not** imply a unique
  subsequential limit. The alternating pressure
  `p n = (-1)ⁿ` is bounded by `1`, its even subsequence
  converges to `1`, its odd subsequence converges to
  `-1`, and the full sequence converges to nothing
  (`altThermo_not_tendsto`). Without a uniform bound
  there may be no finite limit at all and no convergent
  subsequence at all: the identity pressure `p n = n`
  is not uniformly bounded, converges to no finite
  limit, and no subsequence of it converges to a finite
  limit (`idThermo_no_convergent_subseq`). So the bound
  is load-bearing for the shadow, and even with the
  bound only subsequential — never full — convergence
  comes out.

**Frontier / not claimed:** a thermodynamic limit of any
concrete model; existence of limiting pressure for any
Hamiltonian / Gibbs family; uniformity of any bound in a
coupling or in boundary conditions; interchange of the
volume limit with any other limit; limiting Gibbs states,
DLR equations in infinite volume, phase transitions
(limit points of subsequences are not identified with
phases); continuum limit; continuum mass gap; Yang–Mills;
Clay. Real sequences, one uniform bound, subsequential
limits, and two kills — that is the whole face.

**Grade: NO CLAIM · dials 1/4, move 0.**
-/

open Filter Topology

namespace ThetLogos

/-! ## Finite-volume pressure, free energy, uniform bounds -/

/-- Finite-volume pressure from a log-partition sequence
and a volume sequence: `logZ n / vol n`. -/
noncomputable def fvThermoPressure (logZ vol : ℕ → ℝ) (n : ℕ) : ℝ :=
  logZ n / vol n

/-- If `logZ n = vol n * p n` and `vol n ≠ 0`, the
finite-volume pressure quotient is exactly `p n`. -/
theorem fvThermoPressure_eq_of_logZ_eq {logZ vol : ℕ → ℝ}
    {p : ℕ → ℝ} (hvol : ∀ n, vol n ≠ 0)
    (h : ∀ n, logZ n = vol n * p n) (n : ℕ) :
    fvThermoPressure logZ vol n = p n := by
  unfold fvThermoPressure
  rw [h n, mul_div_cancel_left₀ _ (hvol n)]

/-- Free-energy density shadow: the negative of the
pressure sequence (the `β = 1` shadow face). -/
def fvThermoFreeEnergy (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  - p n

theorem fvThermoFreeEnergy_apply (p : ℕ → ℝ) (n : ℕ) :
    fvThermoFreeEnergy p n = - p n := rfl

/-- **Uniform bound:** one constant `C` bounds `|p n|`
at every finite volume. -/
def ThermoUniformlyBounded (p : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ n, |p n| ≤ C

theorem thermoUniformlyBounded_nonneg_C {p : ℕ → ℝ} {C : ℝ}
    (h : ThermoUniformlyBounded p C) : 0 ≤ C :=
  le_trans (abs_nonneg _) (h 0)

theorem thermoUniformlyBounded_subseq {p : ℕ → ℝ} {C : ℝ}
    (h : ThermoUniformlyBounded p C) {φ : ℕ → ℕ}
    (_hφ : StrictMono φ) :
    ThermoUniformlyBounded (p ∘ φ) C :=
  fun n => h (φ n)

theorem fvThermoFreeEnergy_uniformlyBounded {p : ℕ → ℝ}
    {C : ℝ} (h : ThermoUniformlyBounded p C) :
    ThermoUniformlyBounded (fvThermoFreeEnergy p) C := by
  intro n
  rw [fvThermoFreeEnergy_apply, abs_neg]
  exact h n

/-! ## Convergence: bounds, uniqueness, subsequences -/

/-- A convergent pressure sequence is uniformly bounded:
past some volume the terms are within `1` of the limit,
and the finitely many earlier terms have a finite sup. -/
theorem thermoUniformlyBounded_of_tendsto {p : ℕ → ℝ}
    {L : ℝ} (hL : Tendsto p atTop (nhds L)) :
    ∃ C, ThermoUniformlyBounded p C := by
  rw [Metric.tendsto_atTop] at hL
  obtain ⟨N, hN⟩ := hL 1 one_pos
  classical
  set B := (Finset.range (N + 1)).sup'
    ⟨0, by simp⟩ (fun n => |p n|) with hB
  refine ⟨max B (|L| + 1), fun n => ?_⟩
  by_cases hn : n ≤ N
  · refine le_trans ?_ (le_max_left _ _)
    exact Finset.le_sup' (fun n => |p n|)
      (Finset.mem_range.mpr (by omega : n < N + 1))
  · have hnN : N ≤ n := by omega
    have hdist := hN n hnN
    rw [Real.dist_eq] at hdist
    refine le_trans ?_ (le_max_right _ _)
    calc |p n| = |(p n - L) + L| := by ring_nf
      _ ≤ |p n - L| + |L| := abs_add_le _ _
      _ ≤ 1 + |L| := add_le_add (le_of_lt hdist) le_rfl
      _ = |L| + 1 := by ring

/-- A uniform bound passes to the limit: if `|p n| ≤ C`
at every volume and `p → L`, then `|L| ≤ C`. -/
theorem abs_limit_le_of_uniformlyBounded {p : ℕ → ℝ} {C L : ℝ}
    (h : ThermoUniformlyBounded p C)
    (hL : Tendsto p atTop (nhds L)) : |L| ≤ C := by
  have habs : Tendsto (fun n => |p n|) atTop (nhds |L|) :=
    hL.abs
  exact le_of_tendsto_of_tendsto' habs tendsto_const_nhds
    (fun n => h n)

/-- The limit of a pressure sequence is unique. -/
theorem thermo_tendsto_unique {p : ℕ → ℝ} {L₁ L₂ : ℝ}
    (h₁ : Tendsto p atTop (nhds L₁))
    (h₂ : Tendsto p atTop (nhds L₂)) : L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

/-- If the full pressure sequence converges, every
subsequence converges to the same limit. -/
theorem thermo_tendsto_subseq {p : ℕ → ℝ} {L : ℝ}
    (hL : Tendsto p atTop (nhds L)) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) :
    Tendsto (p ∘ φ) atTop (nhds L) :=
  hL.comp hφ.tendsto_atTop

/-- A Cauchy pressure sequence converges (completeness of
`ℝ`; the limit is a real number, not a limiting model). -/
theorem thermo_tendsto_of_cauchy {p : ℕ → ℝ}
    (h : CauchySeq p) : ∃ L, Tendsto p atTop (nhds L) :=
  cauchySeq_tendsto_of_complete h

/-- Monotone pressure bounded above converges, to the
supremum of its range. -/
theorem thermo_tendsto_of_monotone_bddAbove {p : ℕ → ℝ}
    (hmono : Monotone p) (hbdd : BddAbove (Set.range p)) :
    Tendsto p atTop (nhds (sSup (Set.range p))) :=
  tendsto_atTop_ciSup hmono hbdd

/-- Squeeze: a pressure sequence trapped between two
sequences with the same limit converges to that limit. -/
theorem thermo_tendsto_of_squeeze {p q r : ℕ → ℝ} {L : ℝ}
    (hq : Tendsto q atTop (nhds L))
    (hr : Tendsto r atTop (nhds L))
    (hqr : ∀ n, q n ≤ p n) (hpr : ∀ n, p n ≤ r n) :
    Tendsto p atTop (nhds L) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hq hr
    (Eventually.of_forall hqr) (Eventually.of_forall hpr)

/-- The free-energy shadow of a convergent pressure
sequence converges to the negative of the pressure
limit. -/
theorem fvThermoFreeEnergy_tendsto {p : ℕ → ℝ} {L : ℝ}
    (hL : Tendsto p atTop (nhds L)) :
    Tendsto (fvThermoFreeEnergy p) atTop (nhds (-L)) := by
  have h : Tendsto (fun n => - p n) atTop (nhds (-L)) :=
    hL.neg
  exact h

theorem thermo_tendsto_of_freeEnergy_tendsto {p : ℕ → ℝ}
    {L : ℝ}
    (h : Tendsto (fvThermoFreeEnergy p) atTop (nhds (-L))) :
    Tendsto p atTop (nhds L) := by
  have h' : Tendsto (fun n => - fvThermoFreeEnergy p n)
      atTop (nhds (- -L)) := h.neg
  simpa [fvThermoFreeEnergy_apply] using h'

/-! ## Subsequential limits: the Bolzano–Weierstrass shadow -/

/-- **Subsequential limit from a uniform bound
(Bolzano–Weierstrass shadow).** Every uniformly bounded
pressure sequence has a subsequence converging to some
`L` with `|L| ≤ C`: the terms live in the compact
interval `[-C, C]`, which is sequentially compact. A
subsequential limit of a real sequence only — no
thermodynamic limit of any model is produced. -/
theorem thermo_exists_subseq_tendsto {p : ℕ → ℝ} {C : ℝ}
    (h : ThermoUniformlyBounded p C) :
    ∃ (L : ℝ) (φ : ℕ → ℕ), |L| ≤ C ∧ StrictMono φ
      ∧ Tendsto (p ∘ φ) atTop (nhds L) := by
  have hmem : ∀ n, p n ∈ Set.Icc (-C) C := by
    intro n
    rw [Set.mem_Icc, ← abs_le]
    exact h n
  obtain ⟨L, hLmem, φ, hφ, hlim⟩ :=
    (isCompact_Icc (a := -C) (b := C)).tendsto_subseq hmem
  exact ⟨L, φ, abs_le.mpr (Set.mem_Icc.mp hLmem), hφ, hlim⟩

/-- The free-energy shadow inherits subsequential limits:
a uniformly bounded pressure sequence has a subsequence
along which the free energy converges, to the negative
of the pressure subsequential limit. -/
theorem fvThermoFreeEnergy_exists_subseq_tendsto
    {p : ℕ → ℝ} {C : ℝ} (h : ThermoUniformlyBounded p C) :
    ∃ (L : ℝ) (φ : ℕ → ℕ), |L| ≤ C ∧ StrictMono φ
      ∧ Tendsto (fvThermoFreeEnergy p ∘ φ) atTop
          (nhds (-L)) := by
  obtain ⟨L, φ, hLC, hφ, hlim⟩ :=
    thermo_exists_subseq_tendsto h
  refine ⟨L, φ, hLC, hφ, ?_⟩
  have hneg : Tendsto (fun n => - (p ∘ φ) n) atTop
      (nhds (-L)) := hlim.neg
  exact hneg

/-- Two subsequences of one convergent pressure sequence
cannot have different limits: both equal the full limit.
(Contrast the alternating kill below, where the full
sequence does not converge.) -/
theorem thermo_subseq_limits_eq_of_tendsto {p : ℕ → ℝ}
    {L L₁ L₂ : ℝ} (hL : Tendsto p atTop (nhds L))
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (h₁ : Tendsto (p ∘ φ) atTop (nhds L₁))
    (h₂ : Tendsto (p ∘ ψ) atTop (nhds L₂)) : L₁ = L₂ := by
  have e₁ : L₁ = L :=
    tendsto_nhds_unique h₁ (thermo_tendsto_subseq hL hφ)
  have e₂ : L₂ = L :=
    tendsto_nhds_unique h₂ (thermo_tendsto_subseq hL hψ)
  rw [e₁, e₂]

/-! ## Kill: bounded, two subsequential limits, no limit -/

section AltKill

/-- The alternating pressure sequence `p n = (-1)ⁿ`. -/
def altThermo (n : ℕ) : ℝ := (-1) ^ n

theorem altThermo_uniformlyBounded :
    ThermoUniformlyBounded altThermo 1 := by
  intro n
  unfold altThermo
  rw [abs_pow, abs_neg, abs_one, one_pow]

theorem altThermo_even_subseq_tendsto :
    Tendsto (altThermo ∘ fun n => 2 * n) atTop (nhds 1) := by
  have h : (altThermo ∘ fun n => 2 * n) = fun _ => (1 : ℝ) := by
    funext n
    simp only [Function.comp_apply, altThermo]
    rw [pow_mul]
    norm_num
  rw [h]
  exact tendsto_const_nhds

theorem altThermo_odd_subseq_tendsto :
    Tendsto (altThermo ∘ fun n => 2 * n + 1) atTop (nhds (-1)) := by
  have h : (altThermo ∘ fun n => 2 * n + 1)
      = fun _ => (-1 : ℝ) := by
    funext n
    simp only [Function.comp_apply, altThermo, pow_succ]
    rw [pow_mul]
    norm_num
  rw [h]
  exact tendsto_const_nhds

/-- **Kill: the alternating pressure converges to no
finite limit.** Any limit would equal both subsequential
limits `1` and `-1`. -/
theorem altThermo_not_tendsto {L : ℝ} :
    ¬ Tendsto altThermo atTop (nhds L) := by
  intro hL
  have hmono_even : StrictMono (fun n : ℕ => 2 * n) :=
    strictMono_nat_of_lt_succ (fun n => by omega)
  have hmono_odd : StrictMono (fun n : ℕ => 2 * n + 1) :=
    strictMono_nat_of_lt_succ (fun n => by omega)
  have e₁ : (1 : ℝ) = L :=
    tendsto_nhds_unique altThermo_even_subseq_tendsto
      (thermo_tendsto_subseq hL hmono_even)
  have e₂ : (-1 : ℝ) = L :=
    tendsto_nhds_unique altThermo_odd_subseq_tendsto
      (thermo_tendsto_subseq hL hmono_odd)
  rw [← e₁] at e₂
  norm_num at e₂

/-- **Kill, assembled: a uniform bound implies neither
convergence nor a unique subsequential limit.** The
alternating pressure is bounded by `1`, has subsequences
converging to `1` and to `-1`, and converges itself to
nothing. Hence the Bolzano–Weierstrass shadow above
cannot be upgraded: boundedness alone gives
subsequential limits, possibly several, and no limit. -/
theorem thermo_bounded_not_implies_convergent :
    ¬ ∀ p : ℕ → ℝ, (∃ C, ThermoUniformlyBounded p C) →
      ∃ L, Tendsto p atTop (nhds L) := by
  intro hall
  obtain ⟨L, hL⟩ := hall altThermo ⟨1, altThermo_uniformlyBounded⟩
  exact altThermo_not_tendsto hL

theorem thermo_bounded_not_implies_unique_subseq_limit :
    ∃ (p : ℕ → ℝ) (φ ψ : ℕ → ℕ) (L₁ L₂ : ℝ),
      ThermoUniformlyBounded p 1 ∧ StrictMono φ ∧ StrictMono ψ
        ∧ Tendsto (p ∘ φ) atTop (nhds L₁)
        ∧ Tendsto (p ∘ ψ) atTop (nhds L₂) ∧ L₁ ≠ L₂ :=
  ⟨altThermo, fun n => 2 * n, fun n => 2 * n + 1, 1, -1,
    altThermo_uniformlyBounded,
    strictMono_nat_of_lt_succ (fun n => by omega),
    strictMono_nat_of_lt_succ (fun n => by omega),
    altThermo_even_subseq_tendsto,
    altThermo_odd_subseq_tendsto, by norm_num⟩

end AltKill

/-! ## Kill: no uniform bound, no limit, no subseq limit -/

section UnboundedKill

/-- The identity pressure sequence `p n = n`. -/
def idThermo (n : ℕ) : ℝ := n

theorem idThermo_not_uniformlyBounded {C : ℝ} :
    ¬ ThermoUniformlyBounded idThermo C := by
  intro h
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hle := h n
  rw [idThermo, abs_of_nonneg (Nat.cast_nonneg n)] at hle
  exact not_le.mpr hn hle

/-- **Kill: the identity pressure converges to no finite
limit** — it tends to `+∞`, and a sequence tending to
`+∞` has no finite limit. -/
theorem idThermo_not_tendsto {L : ℝ} :
    ¬ Tendsto idThermo atTop (nhds L) := by
  intro hL
  have htop : Tendsto idThermo atTop atTop := by
    unfold idThermo
    exact tendsto_natCast_atTop_atTop
  exact not_tendsto_atTop_of_tendsto_nhds hL htop

/-- **Kill: no subsequence of the identity pressure
converges to a finite limit.** Along any strictly
monotone `φ`, `φ n ≥ n`, so the subsequence still tends
to `+∞`. Without a uniform bound, even the subsequential
shadow fails. -/
theorem idThermo_no_convergent_subseq {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {L : ℝ} :
    ¬ Tendsto (idThermo ∘ φ) atTop (nhds L) := by
  intro hL
  have htop : Tendsto (idThermo ∘ φ) atTop atTop := by
    have hge : ∀ n : ℕ, (n : ℝ) ≤ (idThermo ∘ φ) n := by
      intro n
      show (n : ℝ) ≤ ((φ n : ℕ) : ℝ)
      exact_mod_cast hφ.le_apply
    exact tendsto_atTop_mono' atTop (Eventually.of_forall hge)
      tendsto_natCast_atTop_atTop
  exact not_tendsto_atTop_of_tendsto_nhds hL htop

/-- **Kill, assembled: without a uniform bound there may
be no finite limit and no convergent subsequence at
all.** The identity pressure witnesses both failures at
once, so the uniform bound in the shadow theorem is
load-bearing, not decoration. -/
theorem thermo_unbounded_may_have_no_subseq_limit :
    ∃ p : ℕ → ℝ, (∀ C, ¬ ThermoUniformlyBounded p C)
      ∧ (∀ L, ¬ Tendsto p atTop (nhds L))
      ∧ (∀ (φ : ℕ → ℕ), StrictMono φ →
          ∀ L, ¬ Tendsto (p ∘ φ) atTop (nhds L)) :=
  ⟨idThermo, fun _C => idThermo_not_uniformlyBounded,
    fun _L => idThermo_not_tendsto,
    fun φ hφ _L => idThermo_no_convergent_subseq hφ⟩

end UnboundedKill

/-! ## The seat, assembled -/

section Assembled

/-- **Thermodynamic-limit shadow seat, assembled.** For a
uniformly bounded pressure sequence: a subsequential
limit exists inside the bound, the free-energy shadow
has the corresponding subsequential limit, and any full
limit is unique and controls every subsequence — while
the two kills stand at full volume: boundedness does
not imply convergence or a unique subsequential limit,
and without boundedness even subsequential limits can
fail entirely. Sequence level only; no thermodynamic
limit of any model is claimed. -/
theorem thermoLimitShadowSeat_assembled {p : ℕ → ℝ} {C : ℝ}
    (h : ThermoUniformlyBounded p C) :
    (∃ (L : ℝ) (φ : ℕ → ℕ), |L| ≤ C ∧ StrictMono φ
        ∧ Tendsto (p ∘ φ) atTop (nhds L))
      ∧ (∃ (L : ℝ) (φ : ℕ → ℕ), |L| ≤ C ∧ StrictMono φ
        ∧ Tendsto (fvThermoFreeEnergy p ∘ φ) atTop
            (nhds (-L)))
      ∧ (∀ (L₁ L₂ : ℝ), Tendsto p atTop (nhds L₁) →
          Tendsto p atTop (nhds L₂) → L₁ = L₂)
      ∧ (¬ ∀ q : ℕ → ℝ, (∃ C, ThermoUniformlyBounded q C) →
          ∃ L, Tendsto q atTop (nhds L))
      ∧ ∃ q : ℕ → ℝ, (∀ C, ¬ ThermoUniformlyBounded q C)
          ∧ (∀ L, ¬ Tendsto q atTop (nhds L))
          ∧ (∀ (φ : ℕ → ℕ), StrictMono φ →
              ∀ L, ¬ Tendsto (q ∘ φ) atTop (nhds L)) :=
  ⟨thermo_exists_subseq_tendsto h,
    fvThermoFreeEnergy_exists_subseq_tendsto h,
    fun _L₁ _L₂ h₁ h₂ => thermo_tendsto_unique h₁ h₂,
    thermo_bounded_not_implies_convergent,
    thermo_unbounded_may_have_no_subseq_limit⟩

end Assembled

end ThetLogos
