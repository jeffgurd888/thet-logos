import ThetLogos.FieldPolynomialInteractionSeatPin
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Ledger 362 candidate — Essential self-adjointness at the
# completed occupation seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledger 361 named essential self-adjointness of the field
`φ`, the field square `φ²`, and the total Hamiltonian
`H_int + g φ²` at the completed occupation seat as
frontier. This brick closes that frontier at the one-mode
(mode 0, other modes spectators) completed seat, fence on
its face.

Route: smooth cutoffs, not analytic vectors (Mathlib has
no Nelson / Kato--Rellich / deficiency-index machinery at
this pin, and none is needed). For a configuration `c`
write `W(c) = ∑ᵢ (i+1) cᵢ`. The multiplier
`m_k(c) = χ(c₀/(k+1)) χ(W(c)/(k+1))`, with `χ` the
piecewise-linear cutoff `min 1 (max 0 (2 - t))`, cuts
every vector down to a finite-support vector. The
commutator of `φ`, `φ²`, resp. `H_int + g φ²` with this
multiplier is supported where `W(c) ≳ k` with uniformly
bounded coefficients (the diagonal part commutes with the
multiplier exactly), so it vanishes in norm as `k → ∞`
against the `ℓ²` tail. Hence every adjoint graph pair is
a graph-norm limit of finite-support graph pairs:
`closure T = T†` for `T = φ`, `φ²`, and
`H_int + g φ²` for *every* `ω, λ, g`, the closure is
self-adjoint, and finite-support vectors are a core
(`LinearPMap.HasCore`) of each closure. The adjoint is
identified exactly: `y ∈ D(T†)` iff the formal coordinate
formula for `T y` is in `ℓ²`, and then `T† y` is that
formula (maximal-domain identification).

For repulsive coupling `λ > 0` and `ω ≥ 0` more is true:
`φ²` is operator-relatively-bounded against `H_int` with
arbitrarily small relative bound (quadratic domination
`λ n(n-1)/2` against `n`), so the total Hamiltonian is
closed on the interacting domain and therefore
self-adjoint outright there, for every `g`.

Kills at full volume: `φ` and `φ²` on their weighted
domains are NOT closed and NOT self-adjoint — the
alternating single-mode vector `(-1)^k/(k+1)` at even
mode-0 occupation `2k` lies in both adjoint domains
(formal `φ` and `φ²` images are `ℓ²` by cancellation)
but outside the weighted domains, so the weighted
domains are proper subsets of the maximal domains and
essential self-adjointness, not self-adjointness, is the
correct statement there. The total Hamiltonian at zero
parameters likewise is not closed / not self-adjoint as
stated. No relative-bound conclusion is claimed for
`λ = 0` (there the Hamiltonian is essentially
self-adjoint on its stated domain, and self-adjointness
on that domain is not asserted).

FENCE ON ITS FACE: one-mode (mode 0) field polynomial at
the completed occupation seat only. No all-mode field
sum, no OS bundle inhabited, no represented field, no
represented-theory mass gap, NOT continuum
QFT/Yang--Mills/Clay. Euclidean covariance (E1) stands.
FRONTIER: represented field.
-/
open Filter Topology
open scoped LinearPMap ENNReal

namespace ThetLogos

/-! ## Generic unbounded-operator lemmas -/

section GenericESA

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]
  {T S : E →ₗ.[ℝ] E}

/-- The adjoint reverses extensions (dense domain). -/
theorem adjoint_antitone (hT : Dense (T.domain : Set E))
    (h : T ≤ S) : S† ≤ T† := by
  have hS : Dense (S.domain : Set E) :=
    Dense.mono (fun x hx => h.1 hx) hT
  refine ⟨fun y hy => LinearPMap.mem_adjoint_domain_of_exists y
    ⟨S† ⟨y, hy⟩, fun x => ?_⟩, fun {x y} hxy => ?_⟩
  · have hform := LinearPMap.adjoint_isFormalAdjoint hS
      ⟨y, hy⟩ ⟨x.1, h.1 x.2⟩
    rw [← h.2 (x := x) (y := ⟨x.1, h.1 x.2⟩) rfl] at hform
    simpa using hform
  · have hx : x.1 = y.1 := hxy
    refine (LinearPMap.adjoint_apply_eq hT y ?_).symm
    intro v
    have hform := LinearPMap.adjoint_isFormalAdjoint hS
      x ⟨v.1, h.1 v.2⟩
    rw [← h.2 (x := v) (y := ⟨v.1, h.1 v.2⟩) rfl] at hform
    simpa [hx] using hform

/-- A closed operator equals its closure. -/
theorem closed_closure_eq {T : E →ₗ.[ℝ] E}
    (h : T.IsClosed) : T.closure = T := by
  apply LinearPMap.eq_of_eq_graph
  rw [← h.isClosable.graph_closure_eq_closure_graph,
    h.submodule_topologicalClosure_eq]

/-- The closure of a symmetric densely defined operator is
contained in its adjoint. -/
theorem closure_le_adjoint_of_symmetric
    (hT : Dense (T.domain : Set E))
    (hsym : T.IsFormalAdjoint T) : T.closure ≤ T† := by
  have hle : T ≤ T† := hsym.le_adjoint hT
  have hmono := LinearPMap.IsClosable.closure_mono
    (LinearPMap.adjoint_isClosed hT).isClosable hle
  rwa [closed_closure_eq (LinearPMap.adjoint_isClosed hT)]
    at hmono

/-- Graph approximation criterion: if every adjoint graph
pair is a limit of graph pairs of `R`, then `T† ≤ R.closure`. -/
theorem adjoint_le_closure_of_approx {R : E →ₗ.[ℝ] E}
    (hR : R.IsClosable)
    (happrox : ∀ y : T†.domain,
      ∃ u : ℕ → R.domain,
        Tendsto (fun k => (u k).1) atTop (𝓝 y.1)
        ∧ Tendsto (fun k => R (u k)) atTop (𝓝 (T† y))) :
    T† ≤ R.closure := by
  have key : ∀ y : T†.domain,
      ∃ a : R.closure.domain, a.1 = y.1 ∧ R.closure a = T† y := by
    intro y
    obtain ⟨u, hu1, hu2⟩ := happrox y
    have hmem : (y.1, T† y) ∈ R.closure.graph := by
      rw [← hR.graph_closure_eq_closure_graph]
      have hset : (y.1, T† y)
          ∈ (R.graph.topologicalClosure : Set (E × E)) := by
        rw [Submodule.topologicalClosure_coe]
        apply mem_closure_of_tendsto
          (hu1.prodMk_nhds hu2)
        filter_upwards with k
        exact LinearPMap.mem_graph R (u k)
      exact hset
    rw [LinearPMap.mem_graph_iff] at hmem
    obtain ⟨a, ha1, ha2⟩ := hmem
    exact ⟨a, ha1, ha2⟩
  refine ⟨fun y hy => ?_, fun {x y} hxy => ?_⟩
  · obtain ⟨a, ha1, -⟩ := key ⟨y, hy⟩
    have : a.1 = y := ha1
    rw [← this]
    exact a.2
  · obtain ⟨a, ha1, ha2⟩ := key x
    have haa : y = a := Subtype.ext (hxy.symm.trans ha1.symm)
    rw [haa, ha2]

/-- The closure of a symmetric densely defined operator is
symmetric. -/
theorem closure_isFormalAdjoint_self
    (hT : Dense (T.domain : Set E))
    (hsym : T.IsFormalAdjoint T) :
    T.closure.IsFormalAdjoint T.closure := by
  intro x y
  have hle : T.closure ≤ T† :=
    closure_le_adjoint_of_symmetric hT hsym
  have hy' : T.closure y = T† ⟨y.1, hle.1 y.2⟩ := hle.2 rfl
  have hclos : T.IsClosable :=
    (LinearPMap.adjoint_isClosed hT).isClosable.leIsClosable
      (hsym.le_adjoint hT)
  have hmem : (x.1, T.closure x)
      ∈ closure (T.graph : Set (E × E)) := by
    have h := LinearPMap.mem_graph T.closure x
    rw [← hclos.graph_closure_eq_closure_graph] at h
    have hset : (x.1, T.closure x)
        ∈ (T.graph.topologicalClosure : Set (E × E)) := h
    rwa [Submodule.topologicalClosure_coe] at hset
  rw [mem_closure_iff_seq_limit] at hmem
  obtain ⟨u, hu_mem, hu_lim⟩ := hmem
  have hchoice : ∀ k, ∃ a : T.domain,
      a.1 = (u k).1 ∧ T a = (u k).2 := by
    intro k
    have h : u k ∈ T.graph := hu_mem k
    rw [LinearPMap.mem_graph_iff] at h
    exact h
  choose a ha1 ha2 using hchoice
  have ha_lim : Tendsto (fun k => (a k).1) atTop (𝓝 x.1) := by
    have h := (continuous_fst.tendsto _).comp hu_lim
    simpa [ha1, Function.comp_def] using h
  have hTa_lim : Tendsto (fun k => T (a k)) atTop
      (𝓝 (T.closure x)) := by
    have h := (continuous_snd.tendsto _).comp hu_lim
    simpa [ha2, Function.comp_def] using h
  have hlim1 : Tendsto (fun k => inner ℝ (T (a k)) y.1)
      atTop (𝓝 (inner ℝ (T.closure x) y.1)) :=
    (continuous_inner.tendsto _).comp
      (hTa_lim.prodMk_nhds tendsto_const_nhds)
  have hlim2 : Tendsto (fun k => inner ℝ (a k).1 (T.closure y))
      atTop (𝓝 (inner ℝ x.1 (T.closure y))) :=
    (continuous_inner.tendsto _).comp
      (ha_lim.prodMk_nhds tendsto_const_nhds)
  have heq : ∀ k, inner ℝ (T (a k)) y.1
      = inner ℝ (a k).1 (T.closure y) := by
    intro k
    have hform := LinearPMap.adjoint_isFormalAdjoint hT
      ⟨y.1, hle.1 y.2⟩ (a k)
    rw [← hy'] at hform
    calc inner ℝ (T (a k)) y.1 = inner ℝ y.1 (T (a k)) :=
          real_inner_comm _ _
      _ = inner ℝ (T.closure y) (a k).1 := by
          simpa using hform.symm
      _ = inner ℝ (a k).1 (T.closure y) := real_inner_comm _ _
  exact tendsto_nhds_unique hlim1 (hlim2.congr (fun k => (heq k).symm))

/-- Essential self-adjointness (`closure T = T†`) makes the
closure self-adjoint. -/
theorem isSelfAdjoint_closure_of_esa
    (hT : Dense (T.domain : Set E))
    (hsym : T.IsFormalAdjoint T)
    (hesa : T.closure = T†) : IsSelfAdjoint T.closure := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply le_antisymm
  · calc T.closure† ≤ T† :=
        adjoint_antitone hT T.le_closure
      _ = T.closure := hesa.symm
  · have hdense : Dense (T.closure.domain : Set E) :=
      Dense.mono (fun x hx => T.le_closure.1 hx) hT
    exact (closure_isFormalAdjoint_self hT hsym).le_adjoint hdense

end GenericESA

/-! ## Configuration weight and smooth cutoff -/

/-- Configuration weight `W(c) = ∑ᵢ (i+1) cᵢ`: bounds both
the mode-0 occupation and the mode index, so sublevel sets
are finite. -/
noncomputable def configWeight (c : ℕ →₀ ℕ) : ℕ :=
  c.sum fun i k => (i + 1) * k

theorem configWeight_raiseConfig (c : ℕ →₀ ℕ) :
    configWeight (raiseConfig c) = configWeight c + 1 := by
  unfold configWeight raiseConfig
  rw [Finsupp.sum_add_index' (fun i => by simp)
    (fun i a b => by ring), Finsupp.sum_single_index (by simp)]

theorem configWeight_lowerConfig_le (c : ℕ →₀ ℕ) :
    configWeight (lowerConfig c) ≤ configWeight c
      ∧ configWeight c ≤ configWeight (lowerConfig c) + 1 := by
  by_cases hc : c 0 = 0
  · rw [lowerConfig_eq_self_of_zero hc]
    omega
  · have h := configWeight_raiseConfig (lowerConfig c)
    rw [raiseConfig_lowerConfig hc] at h
    omega

theorem le_configWeight (c : ℕ →₀ ℕ) (i : ℕ) :
    (i + 1) * c i ≤ configWeight c := by
  unfold configWeight
  by_cases hi : i ∈ c.support
  · exact Finset.single_le_sum (f := fun i => (i + 1) * c i)
      (fun j _ => Nat.zero_le _) hi
  · have : c i = 0 := Finsupp.notMem_support_iff.mp hi
    simp [this]

theorem mode_zero_le_configWeight (c : ℕ →₀ ℕ) :
    c 0 ≤ configWeight c := by
  have h := le_configWeight c 0
  simpa using h

theorem configWeight_single_zero (n : ℕ) :
    configWeight (Finsupp.single 0 n) = n := by
  unfold configWeight
  rw [Finsupp.sum_single_index (by simp)]
  simp

/-- Sublevel sets of the configuration weight are finite. -/
theorem finite_configWeight_lt (N : ℕ) :
    {c : ℕ →₀ ℕ | configWeight c < N}.Finite := by
  apply Set.Finite.of_finite_image
    (f := fun c : ℕ →₀ ℕ => fun i : Fin N => c i.1)
  · apply Set.Finite.subset
      (Set.Finite.pi fun _ => Set.finite_Iio N)
    rintro _ ⟨c, hc, rfl⟩
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Iio, forall_const]
    intro i
    have h := le_configWeight c i.1
    have hc' : configWeight c < N := hc
    have h2 : c i.1 ≤ (i.1 + 1) * c i.1 :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  · intro c hc d hd hcd
    ext i
    by_cases hi : i < N
    · have h := congrFun hcd ⟨i, hi⟩
      simpa using h
    · have hc0 : c i = 0 := by
        by_contra hne
        have h := le_configWeight c i
        have hc' : configWeight c < N := hc
        have h1 : 1 ≤ c i := Nat.one_le_iff_ne_zero.mpr hne
        nlinarith
      have hd0 : d i = 0 := by
        by_contra hne
        have h := le_configWeight d i
        have hd' : configWeight d < N := hd
        have h1 : 1 ≤ d i := Nat.one_le_iff_ne_zero.mpr hne
        nlinarith
      rw [hc0, hd0]

/-- Piecewise-linear cutoff: `1` up to `1`, `0` from `2`. -/
noncomputable def cutoffChi (t : ℝ) : ℝ :=
  min 1 (max 0 (2 - t))

theorem cutoffChi_nonneg (t : ℝ) : 0 ≤ cutoffChi t :=
  le_min zero_le_one (le_max_left 0 _)

theorem cutoffChi_le_one (t : ℝ) : cutoffChi t ≤ 1 :=
  min_le_left _ _

theorem cutoffChi_eq_one {t : ℝ} (ht : t ≤ 1) :
    cutoffChi t = 1 := by
  unfold cutoffChi
  rw [min_eq_left]
  exact le_max_of_le_right (by linarith)

theorem cutoffChi_eq_zero {t : ℝ} (ht : 2 ≤ t) :
    cutoffChi t = 0 := by
  unfold cutoffChi
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]

theorem abs_cutoffChi_sub_le (s t : ℝ) :
    |cutoffChi s - cutoffChi t| ≤ |s - t| := by
  unfold cutoffChi
  calc |min 1 (max 0 (2 - s)) - min 1 (max 0 (2 - t))|
      ≤ max |(1 : ℝ) - 1| |max 0 (2 - s) - max 0 (2 - t)| :=
        abs_min_sub_min_le_max _ _ _ _
    _ ≤ |s - t| := by
        have h : |max 0 (2 - s) - max 0 (2 - t)| ≤ |s - t| := by
          calc |max 0 (2 - s) - max 0 (2 - t)|
              ≤ max |(0 : ℝ) - 0| |(2 - s) - (2 - t)| :=
                abs_max_sub_max_le_max _ _ _ _
            _ = |s - t| := by
                rw [show (2 - s) - (2 - t) = -(s - t) by ring,
                  abs_neg]
                simp
        simp [h]

/-- Smooth cutoff multiplier at scale `k+1`. -/
noncomputable def cutoffMult (k : ℕ) (c : ℕ →₀ ℕ) : ℝ :=
  cutoffChi ((c 0 : ℝ) / (k + 1))
    * cutoffChi ((configWeight c : ℝ) / (k + 1))

theorem cutoffMult_nonneg (k : ℕ) (c : ℕ →₀ ℕ) :
    0 ≤ cutoffMult k c :=
  mul_nonneg (cutoffChi_nonneg _) (cutoffChi_nonneg _)

theorem cutoffMult_le_one (k : ℕ) (c : ℕ →₀ ℕ) :
    cutoffMult k c ≤ 1 :=
  by
    calc cutoffMult k c
        ≤ 1 * 1 := mul_le_mul (cutoffChi_le_one _)
          (cutoffChi_le_one _) (cutoffChi_nonneg _) zero_le_one
      _ = 1 := one_mul 1

theorem cutoffMult_eq_one {k : ℕ} {c : ℕ →₀ ℕ}
    (hc : c 0 ≤ k + 1) (hW : configWeight c ≤ k + 1) :
    cutoffMult k c = 1 := by
  unfold cutoffMult
  have hk : (0 : ℝ) < k + 1 := by positivity
  rw [cutoffChi_eq_one (by
      rw [div_le_one hk]
      exact_mod_cast hc),
    cutoffChi_eq_one (by
      rw [div_le_one hk]
      exact_mod_cast hW), mul_one]

theorem cutoffMult_eq_zero_of_weight {k : ℕ} {c : ℕ →₀ ℕ}
    (hW : 2 * (k + 1) ≤ configWeight c) :
    cutoffMult k c = 0 := by
  unfold cutoffMult
  have hk : (0 : ℝ) < k + 1 := by positivity
  rw [cutoffChi_eq_zero (t := (configWeight c : ℝ) / (k + 1)) (by
      rw [le_div_iff₀ hk]
      have h : (2 * (k + 1) : ℕ) ≤ configWeight c := hW
      have h' : ((2 * (k + 1) : ℕ) : ℝ)
          ≤ (configWeight c : ℝ) := by exact_mod_cast h
      push_cast at h'
      linarith), mul_zero]

/-- Lipschitz bound for the cutoff multiplier under a move
changing mode-0 occupation and weight by at most `s`. -/
theorem abs_cutoffMult_sub_le {k : ℕ} {c c' : ℕ →₀ ℕ} {s : ℕ}
    (h0 : |(c' 0 : ℝ) - c 0| ≤ s)
    (hW : |(configWeight c' : ℝ) - configWeight c| ≤ s) :
    |cutoffMult k c' - cutoffMult k c|
      ≤ 2 * s / (k + 1) := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  set a := cutoffChi ((c 0 : ℝ) / (k + 1)) with ha
  set a' := cutoffChi ((c' 0 : ℝ) / (k + 1)) with ha'
  set b := cutoffChi ((configWeight c : ℝ) / (k + 1)) with hb
  set b' := cutoffChi ((configWeight c' : ℝ) / (k + 1)) with hb'
  have ha01 : 0 ≤ a ∧ a ≤ 1 :=
    ⟨cutoffChi_nonneg _, cutoffChi_le_one _⟩
  have ha'01 : 0 ≤ a' ∧ a' ≤ 1 :=
    ⟨cutoffChi_nonneg _, cutoffChi_le_one _⟩
  have hb01 : 0 ≤ b ∧ b ≤ 1 :=
    ⟨cutoffChi_nonneg _, cutoffChi_le_one _⟩
  have hb'01 : 0 ≤ b' ∧ b' ≤ 1 :=
    ⟨cutoffChi_nonneg _, cutoffChi_le_one _⟩
  have hda : |a' - a| ≤ s / (k + 1) := by
    calc |a' - a|
        ≤ |(c' 0 : ℝ) / (k + 1) - c 0 / (k + 1)| :=
          abs_cutoffChi_sub_le _ _
      _ = |(c' 0 : ℝ) - c 0| / (k + 1) := by
          rw [← sub_div, abs_div, abs_of_pos hk]
      _ ≤ s / (k + 1) :=
          div_le_div_of_nonneg_right h0 hk.le
  have hdb : |b' - b| ≤ s / (k + 1) := by
    calc |b' - b|
        ≤ |(configWeight c' : ℝ) / (k + 1)
            - configWeight c / (k + 1)| :=
          abs_cutoffChi_sub_le _ _
      _ = |(configWeight c' : ℝ) - configWeight c| / (k + 1) := by
          rw [← sub_div, abs_div, abs_of_pos hk]
      _ ≤ s / (k + 1) :=
          div_le_div_of_nonneg_right hW hk.le
  have hprod : a' * b' - a * b = a' * (b' - b) + b * (a' - a) := by
    ring
  unfold cutoffMult
  rw [← ha, ← ha', ← hb, ← hb', hprod]
  calc |a' * (b' - b) + b * (a' - a)|
      ≤ |a' * (b' - b)| + |b * (a' - a)| := abs_add_le _ _
    _ ≤ s / (k + 1) + s / (k + 1) := by
        apply add_le_add
        · rw [abs_mul, abs_of_nonneg ha'01.1]
          calc a' * |b' - b| ≤ 1 * (s / (k + 1)) :=
                mul_le_mul ha'01.2 hdb (abs_nonneg _) zero_le_one
            _ = s / (k + 1) := one_mul _
        · rw [abs_mul, abs_of_nonneg hb01.1]
          calc b * |a' - a| ≤ 1 * (s / (k + 1)) :=
                mul_le_mul hb01.2 hda (abs_nonneg _) zero_le_one
            _ = s / (k + 1) := one_mul _
    _ = 2 * s / (k + 1) := by ring

/-- If the multiplier changes under a move of size `s`, the
weight is in the transition shell. -/
theorem weight_shell_of_cutoffMult_ne {k : ℕ} {c c' : ℕ →₀ ℕ}
    {s : ℕ} (h0 : c' 0 ≤ c 0 + s)
    (hW : configWeight c' ≤ configWeight c + s)
    (hW' : configWeight c ≤ configWeight c' + s)
    (hne : cutoffMult k c' ≠ cutoffMult k c) :
    k + 1 < configWeight c + s
      ∧ configWeight c < 2 * (k + 1) + s := by
  constructor
  · by_contra h
    push_neg at h
    apply hne
    rw [cutoffMult_eq_one (by
        have h1 := mode_zero_le_configWeight c
        omega) (by omega),
      cutoffMult_eq_one (by
        have h1 := mode_zero_le_configWeight c
        omega) (by omega)]
  · by_contra h
    push_neg at h
    apply hne
    rw [cutoffMult_eq_zero_of_weight (by omega),
      cutoffMult_eq_zero_of_weight (by omega)]

/-! ## Finite-support domain and cutoff vectors -/

/-- Finite-support vectors in the occupation space. -/
noncomputable def finiteSupportDomain :
    Submodule ℝ OccupationHilbert where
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

theorem mem_finiteSupportDomain_iff {x : OccupationHilbert} :
    x ∈ finiteSupportDomain
      ↔ (Function.support (⇑x)).Finite :=
  Iff.rfl

theorem finite_mem_diagonalDomain (a : (ℕ →₀ ℕ) → ℝ)
    {x : OccupationHilbert} (hx : x ∈ finiteSupportDomain) :
    x ∈ diagonalDomain a := by
  rw [mem_diagonalDomain_iff]
  apply memℓp_gen
  apply summable_of_ne_finset_zero (s := hx.toFinset)
  intro c hc
  have hxc : x c = 0 := by
    by_contra hne
    exact hc (hx.mem_toFinset.mpr hne)
  simp [hxc]

theorem finite_le_fieldDomain :
    finiteSupportDomain ≤ fieldDomain :=
  fun _ hx => finite_mem_diagonalDomain _ hx

theorem finite_le_fieldSquareDomain :
    finiteSupportDomain ≤ fieldSquareDomain :=
  fun _ hx => finite_mem_diagonalDomain _ hx

theorem finite_le_fieldHamiltonian_domain (ω : ℕ → ℝ)
    (lam g : ℝ) :
    finiteSupportDomain ≤ (fieldHamiltonian ω lam g).domain :=
  fun _ hx => ⟨finite_mem_diagonalDomain _ hx,
    finite_le_fieldSquareDomain hx⟩

/-- Cutoff vector `m_k · y`. -/
noncomputable def cutoffVec (k : ℕ) (y : OccupationHilbert) :
    OccupationHilbert :=
  ⟨fun c => cutoffMult k c * y c,
    memℓp_of_abs_le (lp.memℓp y) fun c => by
      rw [abs_mul, abs_of_nonneg (cutoffMult_nonneg k c)]
      calc cutoffMult k c * |y c| ≤ 1 * |y c| :=
            mul_le_mul_of_nonneg_right (cutoffMult_le_one k c)
              (abs_nonneg _)
        _ = |y c| := one_mul _⟩

theorem cutoffVec_apply (k : ℕ) (y : OccupationHilbert)
    (c : ℕ →₀ ℕ) : cutoffVec k y c = cutoffMult k c * y c :=
  rfl

theorem cutoffVec_mem_finiteSupportDomain (k : ℕ)
    (y : OccupationHilbert) :
    cutoffVec k y ∈ finiteSupportDomain := by
  apply Set.Finite.subset (finite_configWeight_lt (2 * (k + 1)))
  intro c hc
  simp only [Function.mem_support, cutoffVec_apply, ne_eq] at hc
  simp only [Set.mem_setOf_eq]
  by_contra hW
  push_neg at hW
  exact hc (by rw [cutoffMult_eq_zero_of_weight hW, zero_mul])

/-! ## Tail and dominated-convergence helpers -/

theorem tendsto_zero_of_norm_sq_le
    {v : ℕ → OccupationHilbert} {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ k, ‖v k‖ ^ 2 ≤ b k) :
    Tendsto v atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun k => norm_nonneg _)
    (fun k => ?_)
    (by simpa using (Real.continuous_sqrt.tendsto 0).comp hb)
  calc ‖v k‖ = Real.sqrt (‖v k‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (b k) := Real.sqrt_le_sqrt (h k)

theorem norm_sq_le_tsum {v : OccupationHilbert}
    {b : (ℕ →₀ ℕ) → ℝ} (hb : Summable b)
    (h : ∀ c, (v c) ^ 2 ≤ b c) :
    ‖v‖ ^ 2 ≤ ∑' c, b c := by
  rw [diagHilbert_norm_sq_eq_tsum]
  exact Summable.tsum_le_tsum h (diagHilbert_summable_sq v) hb

theorem tail_tendsto (u : OccupationHilbert) (C : ℝ) :
    Tendsto (fun k => ∑' c,
      if k ≤ configWeight c + 4 then C * (u c) ^ 2 else 0)
      atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun k c => if k ≤ configWeight c + 4
      then C * (u c) ^ 2 else 0)
    (bound := fun c => |C| * (u c) ^ 2)
    ((diagHilbert_summable_sq u).mul_left |C|)
    (g := fun _ => 0)
    (fun c => by
      apply tendsto_atTop_of_eventually_const
        (i₀ := configWeight c + 5)
      intro k hk
      simp [show ¬ k ≤ configWeight c + 4 by omega])
    (by
      filter_upwards with k c
      by_cases hc : k ≤ configWeight c + 4
      · rw [if_pos hc, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (sq_nonneg (u c))]
      · simp [hc, mul_nonneg (abs_nonneg C) (sq_nonneg _)])
  simpa using h

theorem dom_tendsto (z : OccupationHilbert) :
    Tendsto (fun k => ∑' c,
      (1 - cutoffMult k c) ^ 2 * (z c) ^ 2)
      atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun k c => (1 - cutoffMult k c) ^ 2 * (z c) ^ 2)
    (bound := fun c => (z c) ^ 2)
    (diagHilbert_summable_sq z)
    (g := fun _ => 0)
    (fun c => by
      apply tendsto_atTop_of_eventually_const
        (i₀ := c 0 + configWeight c)
      intro k hk
      have hm : cutoffMult k c = 1 :=
        cutoffMult_eq_one (by omega) (by omega)
      simp [hm])
    (by
      filter_upwards with k c
      have h01 : 0 ≤ 1 - cutoffMult k c ∧
          1 - cutoffMult k c ≤ 1 :=
        ⟨by linarith [cutoffMult_le_one k c],
          by linarith [cutoffMult_nonneg k c]⟩
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (sq_nonneg _)
          (sq_nonneg _))]
      calc (1 - cutoffMult k c) ^ 2 * (z c) ^ 2
          ≤ 1 * (z c) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            nlinarith [h01.1, h01.2]
        _ = (z c) ^ 2 := one_mul _)
  simpa using h

theorem cutoffVec_tendsto (y : OccupationHilbert) :
    Tendsto (fun k => cutoffVec k y) atTop (𝓝 y) := by
  have h0 : Tendsto (fun k => cutoffVec k y - y) atTop
      (𝓝 0) := by
    apply tendsto_zero_of_norm_sq_le (dom_tendsto y)
    intro k
    apply norm_sq_le_tsum
    · exact Summable.of_nonneg_of_le
        (fun c => mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (fun c => by
          have h01 : 0 ≤ 1 - cutoffMult k c ∧
              1 - cutoffMult k c ≤ 1 :=
            ⟨by linarith [cutoffMult_le_one k c],
              by linarith [cutoffMult_nonneg k c]⟩
          calc (1 - cutoffMult k c) ^ 2 * (y c) ^ 2
              ≤ 1 * (y c) ^ 2 := by
                apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
                nlinarith [h01.1, h01.2]
            _ = (y c) ^ 2 := one_mul _)
        (diagHilbert_summable_sq y)
    · intro c
      simp only [lp.coeFn_sub, Pi.sub_apply, cutoffVec_apply]
      have : cutoffMult k c * y c - y c
          = -(1 - cutoffMult k c) * y c := by ring
      rw [this, mul_pow, neg_sq]
  have h := h0.add_const y
  simpa using h

theorem summable_comp_lowerConfig {G : (ℕ →₀ ℕ) → ℝ}
    (hG : Summable G) (hGnn : ∀ c, 0 ≤ G c) :
    Summable (G ∘ lowerConfig) := by
  have hfirst : Summable fun c =>
      if c 0 = 0 then G c else 0 :=
    Summable.of_nonneg_of_le
      (fun c => by by_cases hc : c 0 = 0 <;> simp [hc, hGnn c])
      (fun c => by by_cases hc : c 0 = 0 <;> simp [hc, hGnn c])
      hG
  have hsecond : Summable fun c =>
      if c 0 = 0 then 0 else G (lowerConfig c) := by
    have hiff := Function.Injective.summable_iff
      raiseConfig_injective
      (f := fun c => if c 0 = 0 then 0 else G (lowerConfig c))
      (g := raiseConfig)
      (by
        intro c hc
        by_cases hc0 : c 0 = 0
        · simp [hc0]
        · exact absurd ⟨lowerConfig c,
            raiseConfig_lowerConfig hc0⟩ hc)
    rw [← hiff]
    have hcomp : (fun c =>
          if c 0 = 0 then 0 else G (lowerConfig c))
        ∘ raiseConfig = G := by
      funext d
      have hne : raiseConfig d 0 ≠ 0 := by
        rw [raiseConfig_zero_apply]; omega
      simp [hne, lowerConfig_raiseConfig]
    rw [hcomp]
    exact hG
  have hsum := hfirst.add hsecond
  refine hsum.congr fun c => ?_
  by_cases hc : c 0 = 0
  · simp [hc, Function.comp_apply, lowerConfig_eq_self_of_zero hc]
  · simp [hc, Function.comp_apply]

theorem tsum_comp_lowerConfig_le {G : (ℕ →₀ ℕ) → ℝ}
    (hG : Summable G) (hGnn : ∀ c, 0 ≤ G c) :
    ∑' c, G (lowerConfig c) ≤ 2 * ∑' c, G c := by
  have hfirst : Summable fun c =>
      if c 0 = 0 then G c else 0 :=
    Summable.of_nonneg_of_le
      (fun c => by by_cases hc : c 0 = 0 <;> simp [hc, hGnn c])
      (fun c => by by_cases hc : c 0 = 0 <;> simp [hc, hGnn c])
      hG
  have hsecond : Summable fun c =>
      if c 0 = 0 then 0 else G (lowerConfig c) := by
    have hiff := Function.Injective.summable_iff
      raiseConfig_injective
      (f := fun c => if c 0 = 0 then 0 else G (lowerConfig c))
      (g := raiseConfig)
      (by
        intro c hc
        by_cases hc0 : c 0 = 0
        · simp [hc0]
        · exact absurd ⟨lowerConfig c,
            raiseConfig_lowerConfig hc0⟩ hc)
    rw [← hiff]
    have hcomp : (fun c =>
          if c 0 = 0 then 0 else G (lowerConfig c))
        ∘ raiseConfig = G := by
      funext d
      have hne : raiseConfig d 0 ≠ 0 := by
        rw [raiseConfig_zero_apply]; omega
      simp [hne, lowerConfig_raiseConfig]
    rw [hcomp]
    exact hG
  have hdecomp : (fun c => G (lowerConfig c))
      = (fun c => if c 0 = 0 then G c else 0)
        + (fun c => if c 0 = 0 then 0 else G (lowerConfig c)) := by
    funext c
    by_cases hc : c 0 = 0
    · simp [hc, lowerConfig_eq_self_of_zero hc]
    · simp [hc]
  have hsecond_tsum : ∑' c,
        (if c 0 = 0 then 0 else G (lowerConfig c))
      = ∑' c, G c := by
    rw [tsum_raiseConfig_supported
      (t := fun c => if c 0 = 0 then 0 else G (lowerConfig c))
      (fun c hc => by simp [hc])]
    apply tsum_congr
    intro d
    have hne : raiseConfig d 0 ≠ 0 := by
      rw [raiseConfig_zero_apply]; omega
    simp [hne, lowerConfig_raiseConfig]
  have hfirst_le : ∑' c, (if c 0 = 0 then G c else 0)
      ≤ ∑' c, G c :=
    Summable.tsum_le_tsum
      (fun c => by by_cases hc : c 0 = 0 <;> simp [hc, hGnn c])
      hfirst hG
  calc ∑' c, G (lowerConfig c)
      = (∑' c, if c 0 = 0 then G c else 0)
        + ∑' c, (if c 0 = 0 then 0 else G (lowerConfig c)) := by
        rw [hdecomp]
        exact Summable.tsum_add hfirst hsecond
    _ ≤ ∑' c, G c + ∑' c, G c := by
        rw [hsecond_tsum]
        exact add_le_add hfirst_le le_rfl
    _ = 2 * ∑' c, G c := by ring

/-- Tail bound under a configuration shift of weight at
most `2`, with fiber factor `m`. -/
theorem tail_comp_le {shift : (ℕ →₀ ℕ) → (ℕ →₀ ℕ)} {m : ℝ}
    (hW : ∀ c, configWeight c ≤ configWeight (shift c) + 2)
    (hbound : ∀ G : (ℕ →₀ ℕ) → ℝ, Summable G →
      (∀ c, 0 ≤ G c) →
      ∑' c, G (shift c) ≤ m * ∑' c, G c)
    (hsumm : ∀ G : (ℕ →₀ ℕ) → ℝ, Summable G →
      (∀ c, 0 ≤ G c) → Summable (G ∘ shift))
    (u : OccupationHilbert) {C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    ∑' c, (if k ≤ configWeight c + 2
        then C * (u (shift c)) ^ 2 else 0)
      ≤ m * ∑' c, (if k ≤ configWeight c + 4
        then C * (u c) ^ 2 else 0) := by
  set G : (ℕ →₀ ℕ) → ℝ := fun c =>
    if k ≤ configWeight c + 4 then C * (u c) ^ 2 else 0 with hGdef
  have hGnn : ∀ c, 0 ≤ G c := by
    intro c
    by_cases hc : k ≤ configWeight c + 4 <;>
      simp [hGdef, hc, mul_nonneg hC (sq_nonneg _)]
  have hG : Summable G :=
    Summable.of_nonneg_of_le hGnn
      (fun c => by
        by_cases hc : k ≤ configWeight c + 4 <;>
          simp [hGdef, hc, mul_nonneg hC (sq_nonneg _)])
      ((diagHilbert_summable_sq u).mul_left C)
  have hpoint : ∀ c,
      (if k ≤ configWeight c + 2
          then C * (u (shift c)) ^ 2 else 0)
        ≤ G (shift c) := by
    intro c
    by_cases hc : k ≤ configWeight c + 2
    · have hc' : k ≤ configWeight (shift c) + 4 := by
        have h := hW c
        omega
      simp [hGdef, hc, hc']
    · simp [hc, hGnn (shift c)]
  have hsumm_lhs : Summable fun c =>
      if k ≤ configWeight c + 2
        then C * (u (shift c)) ^ 2 else 0 :=
    Summable.of_nonneg_of_le
      (fun c => by
        by_cases hc : k ≤ configWeight c + 2 <;>
          simp [hc, mul_nonneg hC (sq_nonneg _)])
      hpoint (hsumm G hG hGnn)
  calc ∑' c, (if k ≤ configWeight c + 2
          then C * (u (shift c)) ^ 2 else 0)
      ≤ ∑' c, G (shift c) :=
        Summable.tsum_le_tsum hpoint hsumm_lhs (hsumm G hG hGnn)
    _ ≤ m * ∑' c, G c := hbound G hG hGnn

theorem tail_lowerConfig_le (u : OccupationHilbert)
    {C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    ∑' c, (if k ≤ configWeight c + 2
        then C * (u (lowerConfig c)) ^ 2 else 0)
      ≤ 2 * ∑' c, (if k ≤ configWeight c + 4
        then C * (u c) ^ 2 else 0) :=
  tail_comp_le
    (fun c => by
      have h := (configWeight_lowerConfig_le c).2
      omega)
    (fun G hG hGnn => tsum_comp_lowerConfig_le hG hGnn)
    (fun G hG hGnn => summable_comp_lowerConfig hG hGnn)
    u hC k

theorem tail_raiseConfig_le (u : OccupationHilbert)
    {C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    ∑' c, (if k ≤ configWeight c + 2
        then C * (u (raiseConfig c)) ^ 2 else 0)
      ≤ 1 * ∑' c, (if k ≤ configWeight c + 4
        then C * (u c) ^ 2 else 0) :=
  tail_comp_le
    (fun c => by rw [configWeight_raiseConfig]; omega)
    (fun G hG hGnn => by
      have h := tsum_comp_le_tsum_of_inj hG hGnn
        raiseConfig_injective
      simpa [Function.comp_def] using h)
    (fun G hG _ => hG.comp_injective raiseConfig_injective)
    u hC k

theorem tail_lowerConfig_lowerConfig_le
    (u : OccupationHilbert) {C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    ∑' c, (if k ≤ configWeight c + 2
        then C * (u (lowerConfig (lowerConfig c))) ^ 2 else 0)
      ≤ 4 * ∑' c, (if k ≤ configWeight c + 4
        then C * (u c) ^ 2 else 0) :=
  tail_comp_le (shift := lowerConfig ∘ lowerConfig)
    (fun c => by
      have h1 := (configWeight_lowerConfig_le c).2
      have h2 := (configWeight_lowerConfig_le
        (lowerConfig c)).2
      simp only [Function.comp_apply]
      omega)
    (fun G hG hGnn => by
      have h1 := tsum_comp_lowerConfig_le
        (G := G ∘ lowerConfig)
        (summable_comp_lowerConfig hG hGnn)
        (fun c => hGnn (lowerConfig c))
      have h2 := tsum_comp_lowerConfig_le hG hGnn
      simp only [Function.comp_apply] at h1 ⊢
      linarith)
    (fun G hG hGnn => by
      have h := summable_comp_lowerConfig
        (summable_comp_lowerConfig hG hGnn)
        (fun c => hGnn (lowerConfig c))
      refine h.congr fun c => ?_
      rfl)
    u hC k

theorem tail_raiseConfig_raiseConfig_le
    (u : OccupationHilbert) {C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    ∑' c, (if k ≤ configWeight c + 2
        then C * (u (raiseConfig (raiseConfig c))) ^ 2 else 0)
      ≤ 1 * ∑' c, (if k ≤ configWeight c + 4
        then C * (u c) ^ 2 else 0) :=
  tail_comp_le (shift := raiseConfig ∘ raiseConfig)
    (fun c => by
      simp only [Function.comp_apply, configWeight_raiseConfig]
      omega)
    (fun G hG hGnn => by
      have hinj : Function.Injective
          (raiseConfig ∘ raiseConfig) :=
        raiseConfig_injective.comp raiseConfig_injective
      have h := tsum_comp_le_tsum_of_inj hG hGnn hinj
      simpa [Function.comp_def] using h)
    (fun G hG _ => hG.comp_injective
      (raiseConfig_injective.comp raiseConfig_injective))
    u hC k

/-! ## Commutator term bounds -/

theorem sq_mul_le_of_abs_le {a y C : ℝ} (h : |a| ≤ C) :
    (a * y) ^ 2 ≤ C ^ 2 * y ^ 2 := by
  have ha : a ^ 2 ≤ C ^ 2 := by
    rw [sq_le_sq]
    calc |a| ≤ C := h
      _ ≤ |C| := le_abs_self C
  calc (a * y) ^ 2 = a ^ 2 * y ^ 2 := by ring
    _ ≤ C ^ 2 * y ^ 2 :=
        mul_le_mul_of_nonneg_right ha (sq_nonneg _)

/-- One commutator term: coefficient times multiplier
difference, supported in the weight shell, uniformly
bounded. -/
theorem commutator_term_sq_le {k : ℕ} {c c' : ℕ →₀ ℕ}
    {s : ℕ} {coef C : ℝ} (hcoef_nn : 0 ≤ coef) (hs : s ≤ 4)
    (h0le : c' 0 ≤ c 0 + s)
    (hWle : configWeight c' ≤ configWeight c + s)
    (hW'le : configWeight c ≤ configWeight c' + s)
    (h0abs : |(c' 0 : ℝ) - c 0| ≤ s)
    (hWabs : |(configWeight c' : ℝ) - configWeight c| ≤ s)
    (hcoef : configWeight c < 2 * (k + 1) + s →
      coef * (2 * s / (k + 1)) ≤ C)
    (y : OccupationHilbert) :
    (coef * (cutoffMult k c' - cutoffMult k c) * y c') ^ 2
      ≤ C ^ 2 * (if k ≤ configWeight c + 2
          then (y c') ^ 2 else 0) := by
  by_cases hΔ : cutoffMult k c' = cutoffMult k c
  · rw [hΔ, sub_self, mul_zero, zero_mul,
      show (0 : ℝ) ^ 2 = 0 by norm_num]
    apply mul_nonneg (sq_nonneg C)
    split_ifs <;> positivity
  · have hshell := weight_shell_of_cutoffMult_ne h0le hWle
      hW'le hΔ
    have hk_shell : k ≤ configWeight c + 2 := by omega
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

theorem abs_natCast_sub_le_of_le {a b s : ℕ}
    (h1 : a ≤ b + s) (h2 : b ≤ a + s) :
    |(a : ℝ) - b| ≤ s := by
  rw [abs_le]
  constructor
  · have h : (b : ℝ) ≤ a + s := by exact_mod_cast h2
    push_cast at h
    linarith
  · have h : (a : ℝ) ≤ b + s := by exact_mod_cast h1
    push_cast at h
    linarith

theorem summable_dom (z : OccupationHilbert) (k : ℕ) :
    Summable fun c => (1 - cutoffMult k c) ^ 2 * (z c) ^ 2 :=
  Summable.of_nonneg_of_le
    (fun c => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun c => by
      have h01 : 0 ≤ 1 - cutoffMult k c ∧
          1 - cutoffMult k c ≤ 1 :=
        ⟨by linarith [cutoffMult_le_one k c],
          by linarith [cutoffMult_nonneg k c]⟩
      calc (1 - cutoffMult k c) ^ 2 * (z c) ^ 2
          ≤ 1 * (z c) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            nlinarith [h01.1, h01.2]
        _ = (z c) ^ 2 := one_mul _)
    (diagHilbert_summable_sq z)

theorem summable_if_shift_sq
    {shift : (ℕ →₀ ℕ) → (ℕ →₀ ℕ)}
    (hW : ∀ c, configWeight c ≤ configWeight (shift c) + 2)
    (hsumm : ∀ G : (ℕ →₀ ℕ) → ℝ, Summable G →
      (∀ c, 0 ≤ G c) → Summable (G ∘ shift))
    (u : OccupationHilbert) {C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    Summable fun c => if k ≤ configWeight c + 2
      then C * (u (shift c)) ^ 2 else 0 := by
  set G : (ℕ →₀ ℕ) → ℝ := fun c =>
    if k ≤ configWeight c + 4 then C * (u c) ^ 2 else 0 with hGdef
  have hGnn : ∀ c, 0 ≤ G c := by
    intro c
    by_cases hc : k ≤ configWeight c + 4 <;>
      simp [hGdef, hc, mul_nonneg hC (sq_nonneg _)]
  have hG : Summable G :=
    Summable.of_nonneg_of_le hGnn
      (fun c => by
        by_cases hc : k ≤ configWeight c + 4 <;>
          simp [hGdef, hc, mul_nonneg hC (sq_nonneg _)])
      ((diagHilbert_summable_sq u).mul_left C)
  refine Summable.of_nonneg_of_le
    (fun c => by
      by_cases hc : k ≤ configWeight c + 2 <;>
        simp [hc, mul_nonneg hC (sq_nonneg _)])
    (fun c => ?_) (hsumm G hG hGnn)
  by_cases hc : k ≤ configWeight c + 2
  · have hc' : k ≤ configWeight (shift c) + 4 := by
      have h := hW c
      omega
    simp [hGdef, hc, hc', Function.comp_apply]
  · simp [hc, hGnn (shift c), Function.comp_apply]

/-! ## Commutator convergence -/

theorem fieldFormula_cutoff_sub (k : ℕ)
    (y : OccupationHilbert) (c : ℕ →₀ ℕ) :
    fieldFormula (cutoffVec k y) c - fieldFormula y c
      = Real.sqrt (c 0)
          * (cutoffMult k (lowerConfig c) - cutoffMult k c)
          * y (lowerConfig c)
        + Real.sqrt ((c 0 : ℝ) + 1)
          * (cutoffMult k (raiseConfig c) - cutoffMult k c)
          * y (raiseConfig c)
        + (cutoffMult k c - 1) * fieldFormula y c := by
  unfold fieldFormula creationFormula annihilationFormula
  simp only [cutoffVec_apply]
  by_cases hc : c 0 = 0 <;> simp [hc] <;> ring

theorem fieldSquareFormula_cutoff_sub (k : ℕ)
    (y : OccupationHilbert) (c : ℕ →₀ ℕ) :
    fieldSquareFormula (cutoffVec k y) c
        - fieldSquareFormula y c
      = Real.sqrt ((c 0 : ℝ) * ((c 0 : ℝ) - 1))
          * (cutoffMult k (lowerConfig (lowerConfig c))
            - cutoffMult k c)
          * y (lowerConfig (lowerConfig c))
        + Real.sqrt (((c 0 : ℝ) + 1) * ((c 0 : ℝ) + 2))
          * (cutoffMult k (raiseConfig (raiseConfig c))
            - cutoffMult k c)
          * y (raiseConfig (raiseConfig c))
        + (cutoffMult k c - 1) * fieldSquareFormula y c := by
  unfold fieldSquareFormula
  simp only [cutoffVec_apply]
  ring

/-- Formal coordinate formula for the total Hamiltonian. -/
noncomputable def formalFieldHamiltonian (ω : ℕ → ℝ)
    (lam g : ℝ) (y : OccupationHilbert) (c : ℕ →₀ ℕ) : ℝ :=
  interactingHamiltonianEnergy ω lam c * y c
    + g * fieldSquareFormula y c

theorem fieldHamiltonian_cutoff_apply_coord (ω : ℕ → ℝ)
    (lam g : ℝ) (k : ℕ) (y : OccupationHilbert)
    (c : ℕ →₀ ℕ) :
    fieldHamiltonian ω lam g
        ⟨cutoffVec k y,
          finite_le_fieldHamiltonian_domain ω lam g
            (cutoffVec_mem_finiteSupportDomain k y)⟩ c
      = interactingHamiltonianEnergy ω lam c
          * cutoffVec k y c
        + g * fieldSquareFormula (cutoffVec k y) c := by
  rw [fieldHamiltonian_apply]
  simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [fieldSquareOperator_apply_apply]
  congr 1

theorem fieldHamiltonian_cutoff_sub (ω : ℕ → ℝ)
    (lam g : ℝ) (k : ℕ) (y : OccupationHilbert)
    (c : ℕ →₀ ℕ) :
    fieldHamiltonian ω lam g
        ⟨cutoffVec k y,
          finite_le_fieldHamiltonian_domain ω lam g
            (cutoffVec_mem_finiteSupportDomain k y)⟩ c
      - formalFieldHamiltonian ω lam g y c
      = g * (Real.sqrt ((c 0 : ℝ) * ((c 0 : ℝ) - 1))
          * (cutoffMult k (lowerConfig (lowerConfig c))
            - cutoffMult k c)
          * y (lowerConfig (lowerConfig c)))
        + g * (Real.sqrt (((c 0 : ℝ) + 1) * ((c 0 : ℝ) + 2))
          * (cutoffMult k (raiseConfig (raiseConfig c))
            - cutoffMult k c)
          * y (raiseConfig (raiseConfig c)))
        + (cutoffMult k c - 1)
          * formalFieldHamiltonian ω lam g y c := by
  have h := fieldSquareFormula_cutoff_sub k y c
  rw [fieldHamiltonian_cutoff_apply_coord, cutoffVec_apply]
  unfold formalFieldHamiltonian
  linear_combination g * h

theorem sqrt_mode_mul_le {k : ℕ} {c : ℕ →₀ ℕ}
    (hW : configWeight c < 2 * (k + 1) + 1) :
    Real.sqrt (c 0) * (2 * ((1 : ℕ) : ℝ) / (k + 1)) ≤ 4 := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hsqrt : Real.sqrt (c 0) ≤ 2 * (k + 1) := by
    calc Real.sqrt (c 0) ≤ Real.sqrt (configWeight c) :=
          Real.sqrt_le_sqrt (by
            exact_mod_cast mode_zero_le_configWeight c)
      _ ≤ 2 * (k + 1) := by
          rw [Real.sqrt_le_left (by positivity)]
          have h1 : (configWeight c : ℝ) < 2 * (k + 1) + 1 := by
            exact_mod_cast hW
          have hk' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          nlinarith
  rw [show (2 : ℝ) * ((1 : ℕ) : ℝ) / (k + 1) = 2 / (k + 1)
      by norm_num,
    ← mul_div_assoc, div_le_iff₀ hk]
  linarith

theorem sqrt_mode_add_one_mul_le {k : ℕ} {c : ℕ →₀ ℕ}
    (hW : configWeight c < 2 * (k + 1) + 1) :
    Real.sqrt ((c 0 : ℝ) + 1) * (2 * ((1 : ℕ) : ℝ) / (k + 1)) ≤ 4 := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hsqrt : Real.sqrt ((c 0 : ℝ) + 1) ≤ 2 * (k + 1) := by
    rw [Real.sqrt_le_left (by positivity)]
    have h1 : (c 0 : ℝ) ≤ configWeight c := by
      exact_mod_cast mode_zero_le_configWeight c
    have h2 : (configWeight c : ℝ) < 2 * (k + 1) + 1 := by
      exact_mod_cast hW
    have hk' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  rw [show (2 : ℝ) * ((1 : ℕ) : ℝ) / (k + 1) = 2 / (k + 1)
      by norm_num,
    ← mul_div_assoc, div_le_iff₀ hk]
  linarith

theorem sqrt_mode_mode_sub_one_mul_le {k : ℕ} {c : ℕ →₀ ℕ}
    (hW : configWeight c < 2 * (k + 1) + 2) :
    Real.sqrt ((c 0 : ℝ) * ((c 0 : ℝ) - 1))
        * (2 * ((2 : ℕ) : ℝ) / (k + 1)) ≤ 20 := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hn : (0 : ℝ) ≤ c 0 := Nat.cast_nonneg _
  have hcoef : Real.sqrt ((c 0 : ℝ) * ((c 0 : ℝ) - 1))
      ≤ c 0 := by
    rw [Real.sqrt_le_left hn]
    nlinarith
  have hle : (c 0 : ℝ) ≤ 2 * k + 3 := by
    have h1 : c 0 ≤ 2 * k + 3 := by
      have h2 := mode_zero_le_configWeight c
      omega
    have h3 : (c 0 : ℝ) ≤ ((2 * k + 3 : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h3
    linarith
  rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) / (k + 1) = 4 / (k + 1)
      by norm_num,
    ← mul_div_assoc, div_le_iff₀ hk]
  have hk' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [hcoef, hle, hn]

theorem sqrt_mode_add_one_add_two_mul_le {k : ℕ}
    {c : ℕ →₀ ℕ}
    (hW : configWeight c < 2 * (k + 1) + 2) :
    Real.sqrt (((c 0 : ℝ) + 1) * ((c 0 : ℝ) + 2))
        * (2 * ((2 : ℕ) : ℝ) / (k + 1)) ≤ 20 := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hn : (0 : ℝ) ≤ c 0 := Nat.cast_nonneg _
  have hcoef : Real.sqrt (((c 0 : ℝ) + 1) * ((c 0 : ℝ) + 2))
      ≤ (c 0 : ℝ) + 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hle : (c 0 : ℝ) + 2 ≤ 2 * k + 5 := by
    have h1 : c 0 + 2 ≤ 2 * k + 5 := by
      have h2 := mode_zero_le_configWeight c
      omega
    have h3 : ((c 0 + 2 : ℕ) : ℝ) ≤ ((2 * k + 5 : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h3
    linarith
  rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) / (k + 1) = 4 / (k + 1)
      by norm_num,
    ← mul_div_assoc, div_le_iff₀ hk]
  have hk' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hcoef_nn : 0 ≤ Real.sqrt
      (((c 0 : ℝ) + 1) * ((c 0 : ℝ) + 2)) :=
    Real.sqrt_nonneg _
  nlinarith [hcoef, hle, hcoef_nn]

theorem fieldOperator_cutoff_tendsto (y : OccupationHilbert)
    (hy : Memℓp (fieldFormula y) 2) :
    Tendsto (fun k => fieldOperator
        ⟨cutoffVec k y, finite_le_fieldDomain
          (cutoffVec_mem_finiteSupportDomain k y)⟩)
      atTop (𝓝 ⟨fieldFormula y, hy⟩) := by
  have h0 : Tendsto (fun k => fieldOperator
        ⟨cutoffVec k y, finite_le_fieldDomain
          (cutoffVec_mem_finiteSupportDomain k y)⟩
      - ⟨fieldFormula y, hy⟩) atTop (𝓝 0) := by
    apply tendsto_zero_of_norm_sq_le
      (b := fun k => 3 * (2 * (∑' c,
          if k ≤ configWeight c + 4 then 16 * (y c) ^ 2 else 0)
        + 1 * (∑' c,
          if k ≤ configWeight c + 4 then 16 * (y c) ^ 2 else 0)
        + ∑' c, (1 - cutoffMult k c) ^ 2
            * (fieldFormula y c) ^ 2))
    · have h1 := tail_tendsto y 16
      have h2 := dom_tendsto ⟨fieldFormula y, hy⟩
      simpa using (((h1.const_mul 2).add
        (h1.const_mul 1)).add h2).const_mul 3
    · intro k
      have hsumm_lower := summable_if_shift_sq
        (shift := lowerConfig)
        (fun c => by
          have h := (configWeight_lowerConfig_le c).2
          omega)
        (fun G hG hGnn => summable_comp_lowerConfig hG hGnn)
        y (by norm_num : (0 : ℝ) ≤ 16) k
      have hsumm_raise := summable_if_shift_sq
        (shift := raiseConfig)
        (fun c => by rw [configWeight_raiseConfig]; omega)
        (fun G hG _ => hG.comp_injective raiseConfig_injective)
        y (by norm_num : (0 : ℝ) ≤ 16) k
      have hsumm_dom := summable_dom ⟨fieldFormula y, hy⟩ k
      have hsumm_bound : Summable fun c => 3 *
          ((if k ≤ configWeight c + 2
              then 16 * (y (lowerConfig c)) ^ 2 else 0)
            + (if k ≤ configWeight c + 2
              then 16 * (y (raiseConfig c)) ^ 2 else 0)
            + (1 - cutoffMult k c) ^ 2
              * (fieldFormula y c) ^ 2) :=
        ((hsumm_lower.add hsumm_raise).add hsumm_dom).mul_left 3
      calc ‖fieldOperator
              ⟨cutoffVec k y, finite_le_fieldDomain
                (cutoffVec_mem_finiteSupportDomain k y)⟩
            - ⟨fieldFormula y, hy⟩‖ ^ 2
          ≤ ∑' c, 3 *
              ((if k ≤ configWeight c + 2
                  then 16 * (y (lowerConfig c)) ^ 2 else 0)
                + (if k ≤ configWeight c + 2
                  then 16 * (y (raiseConfig c)) ^ 2 else 0)
                + (1 - cutoffMult k c) ^ 2
                  * (fieldFormula y c) ^ 2) := by
            apply norm_sq_le_tsum hsumm_bound
            intro c
            have hcoord : (fieldOperator
                  ⟨cutoffVec k y, finite_le_fieldDomain
                    (cutoffVec_mem_finiteSupportDomain k y)⟩
                - ⟨fieldFormula y, hy⟩) c
                = Real.sqrt (c 0)
                    * (cutoffMult k (lowerConfig c)
                      - cutoffMult k c)
                    * y (lowerConfig c)
                  + Real.sqrt ((c 0 : ℝ) + 1)
                    * (cutoffMult k (raiseConfig c)
                      - cutoffMult k c)
                    * y (raiseConfig c)
                  + (cutoffMult k c - 1) * fieldFormula y c := by
              simp only [lp.coeFn_sub, Pi.sub_apply,
                fieldOperator_apply_apply]
              exact fieldFormula_cutoff_sub k y c
            rw [hcoord]
            have hA : (Real.sqrt (c 0)
                  * (cutoffMult k (lowerConfig c)
                    - cutoffMult k c)
                  * y (lowerConfig c)) ^ 2
                ≤ if k ≤ configWeight c + 2
                    then 16 * (y (lowerConfig c)) ^ 2 else 0 := by
              have h := commutator_term_sq_le
                (k := k) (c := c) (c' := lowerConfig c) (s := 1)
                (coef := Real.sqrt (c 0)) (C := 4)
                (Real.sqrt_nonneg _) (by norm_num)
                (by rw [lowerConfig_zero_apply]; omega)
                (by have h := (configWeight_lowerConfig_le c).1
                    omega)
                (by have h := (configWeight_lowerConfig_le c).2
                    omega)
                (abs_natCast_sub_le_of_le
                  (by rw [lowerConfig_zero_apply]; omega)
                  (by rw [lowerConfig_zero_apply]; omega))
                (abs_natCast_sub_le_of_le
                  (by have h := (configWeight_lowerConfig_le c).1
                      omega)
                  (by have h := (configWeight_lowerConfig_le c).2
                      omega))
                (fun hW => sqrt_mode_mul_le hW) y
              refine h.trans ?_
              split_ifs <;> norm_num
            have hB : (Real.sqrt ((c 0 : ℝ) + 1)
                  * (cutoffMult k (raiseConfig c)
                    - cutoffMult k c)
                  * y (raiseConfig c)) ^ 2
                ≤ if k ≤ configWeight c + 2
                    then 16 * (y (raiseConfig c)) ^ 2 else 0 := by
              have h := commutator_term_sq_le
                (k := k) (c := c) (c' := raiseConfig c) (s := 1)
                (coef := Real.sqrt ((c 0 : ℝ) + 1)) (C := 4)
                (Real.sqrt_nonneg _) (by norm_num)
                (by rw [raiseConfig_zero_apply])
                (by rw [configWeight_raiseConfig])
                (by rw [configWeight_raiseConfig]; omega)
                (abs_natCast_sub_le_of_le
                  (by rw [raiseConfig_zero_apply])
                  (by rw [raiseConfig_zero_apply]; omega))
                (abs_natCast_sub_le_of_le
                  (by rw [configWeight_raiseConfig])
                  (by rw [configWeight_raiseConfig]; omega))
                (fun hW => sqrt_mode_add_one_mul_le hW) y
              refine h.trans ?_
              split_ifs <;> norm_num
            have hD : ((cutoffMult k c - 1)
                  * fieldFormula y c) ^ 2
                = (1 - cutoffMult k c) ^ 2
                  * (fieldFormula y c) ^ 2 := by ring
            nlinarith [hA, hB, hD,
              sq_nonneg (Real.sqrt (c 0)
                * (cutoffMult k (lowerConfig c)
                  - cutoffMult k c) * y (lowerConfig c)
                - Real.sqrt ((c 0 : ℝ) + 1)
                * (cutoffMult k (raiseConfig c)
                  - cutoffMult k c) * y (raiseConfig c)),
              sq_nonneg (Real.sqrt ((c 0 : ℝ) + 1)
                * (cutoffMult k (raiseConfig c)
                  - cutoffMult k c) * y (raiseConfig c)
                - (cutoffMult k c - 1) * fieldFormula y c),
              sq_nonneg (Real.sqrt (c 0)
                * (cutoffMult k (lowerConfig c)
                  - cutoffMult k c) * y (lowerConfig c)
                - (cutoffMult k c - 1) * fieldFormula y c)]
        _ = 3 * ((∑' c, if k ≤ configWeight c + 2
                then 16 * (y (lowerConfig c)) ^ 2 else 0)
              + (∑' c, if k ≤ configWeight c + 2
                then 16 * (y (raiseConfig c)) ^ 2 else 0)
              + ∑' c, (1 - cutoffMult k c) ^ 2
                * (fieldFormula y c) ^ 2) := by
            rw [tsum_mul_left,
              Summable.tsum_add (hsumm_lower.add hsumm_raise)
                hsumm_dom,
              Summable.tsum_add hsumm_lower hsumm_raise]
        _ ≤ 3 * (2 * (∑' c,
                if k ≤ configWeight c + 4
                  then 16 * (y c) ^ 2 else 0)
              + 1 * (∑' c,
                if k ≤ configWeight c + 4
                  then 16 * (y c) ^ 2 else 0)
              + ∑' c, (1 - cutoffMult k c) ^ 2
                * (fieldFormula y c) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact add_le_add
              (add_le_add (tail_lowerConfig_le y
                  (by norm_num) k)
                (tail_raiseConfig_le y (by norm_num) k))
              le_rfl
  have h := h0.add_const ⟨fieldFormula y, hy⟩
  simpa using h

theorem fieldSquareOperator_cutoff_tendsto
    (y : OccupationHilbert)
    (hy : Memℓp (fieldSquareFormula y) 2) :
    Tendsto (fun k => fieldSquareOperator
        ⟨cutoffVec k y, finite_le_fieldSquareDomain
          (cutoffVec_mem_finiteSupportDomain k y)⟩)
      atTop (𝓝 ⟨fieldSquareFormula y, hy⟩) := by
  have h0 : Tendsto (fun k => fieldSquareOperator
        ⟨cutoffVec k y, finite_le_fieldSquareDomain
          (cutoffVec_mem_finiteSupportDomain k y)⟩
      - ⟨fieldSquareFormula y, hy⟩) atTop (𝓝 0) := by
    apply tendsto_zero_of_norm_sq_le
      (b := fun k => 3 * (4 * (∑' c,
          if k ≤ configWeight c + 4 then 400 * (y c) ^ 2 else 0)
        + 1 * (∑' c,
          if k ≤ configWeight c + 4 then 400 * (y c) ^ 2 else 0)
        + ∑' c, (1 - cutoffMult k c) ^ 2
            * (fieldSquareFormula y c) ^ 2))
    · have h1 := tail_tendsto y 400
      have h2 := dom_tendsto ⟨fieldSquareFormula y, hy⟩
      simpa using (((h1.const_mul 4).add
        (h1.const_mul 1)).add h2).const_mul 3
    · intro k
      have hsumm_lower := summable_if_shift_sq
        (shift := lowerConfig ∘ lowerConfig)
        (fun c => by
          have h1 := (configWeight_lowerConfig_le c).2
          have h2 := (configWeight_lowerConfig_le
            (lowerConfig c)).2
          simp only [Function.comp_apply]
          omega)
        (fun G hG hGnn => by
          have h := summable_comp_lowerConfig
            (summable_comp_lowerConfig hG hGnn)
            (fun c => hGnn (lowerConfig c))
          refine h.congr fun c => ?_
          rfl)
        y (by norm_num : (0 : ℝ) ≤ 400) k
      have hsumm_raise := summable_if_shift_sq
        (shift := raiseConfig ∘ raiseConfig)
        (fun c => by
          simp only [Function.comp_apply,
            configWeight_raiseConfig]
          omega)
        (fun G hG _ => hG.comp_injective
          (raiseConfig_injective.comp raiseConfig_injective))
        y (by norm_num : (0 : ℝ) ≤ 400) k
      have hsumm_dom := summable_dom
        ⟨fieldSquareFormula y, hy⟩ k
      have hsumm_lower' : Summable fun c =>
          if k ≤ configWeight c + 2
            then 400 * (y (lowerConfig (lowerConfig c))) ^ 2
            else 0 := hsumm_lower
      have hsumm_raise' : Summable fun c =>
          if k ≤ configWeight c + 2
            then 400 * (y (raiseConfig (raiseConfig c))) ^ 2
            else 0 := hsumm_raise
      have hsumm_dom' : Summable fun c =>
          (1 - cutoffMult k c) ^ 2
            * (fieldSquareFormula y c) ^ 2 := hsumm_dom
      have hsumm_bound : Summable fun c => 3 *
          ((if k ≤ configWeight c + 2
              then 400 * (y (lowerConfig (lowerConfig c))) ^ 2
              else 0)
            + (if k ≤ configWeight c + 2
              then 400 * (y (raiseConfig (raiseConfig c))) ^ 2
              else 0)
            + (1 - cutoffMult k c) ^ 2
              * (fieldSquareFormula y c) ^ 2) :=
        ((hsumm_lower.add hsumm_raise).add hsumm_dom).mul_left 3
      calc ‖fieldSquareOperator
              ⟨cutoffVec k y, finite_le_fieldSquareDomain
                (cutoffVec_mem_finiteSupportDomain k y)⟩
            - ⟨fieldSquareFormula y, hy⟩‖ ^ 2
          ≤ ∑' c, 3 *
              ((if k ≤ configWeight c + 2
                  then 400 * (y (lowerConfig (lowerConfig c))) ^ 2
                  else 0)
                + (if k ≤ configWeight c + 2
                  then 400 * (y (raiseConfig (raiseConfig c))) ^ 2
                  else 0)
                + (1 - cutoffMult k c) ^ 2
                  * (fieldSquareFormula y c) ^ 2) := by
            apply norm_sq_le_tsum hsumm_bound
            intro c
            have hcoord : (fieldSquareOperator
                  ⟨cutoffVec k y, finite_le_fieldSquareDomain
                    (cutoffVec_mem_finiteSupportDomain k y)⟩
                - ⟨fieldSquareFormula y, hy⟩) c
                = Real.sqrt ((c 0 : ℝ) * ((c 0 : ℝ) - 1))
                    * (cutoffMult k
                        (lowerConfig (lowerConfig c))
                      - cutoffMult k c)
                    * y (lowerConfig (lowerConfig c))
                  + Real.sqrt (((c 0 : ℝ) + 1)
                      * ((c 0 : ℝ) + 2))
                    * (cutoffMult k
                        (raiseConfig (raiseConfig c))
                      - cutoffMult k c)
                    * y (raiseConfig (raiseConfig c))
                  + (cutoffMult k c - 1)
                    * fieldSquareFormula y c := by
              simp only [lp.coeFn_sub, Pi.sub_apply,
                fieldSquareOperator_apply_apply]
              exact fieldSquareFormula_cutoff_sub k y c
            rw [hcoord]
            have hA : (Real.sqrt ((c 0 : ℝ) * ((c 0 : ℝ) - 1))
                  * (cutoffMult k (lowerConfig (lowerConfig c))
                    - cutoffMult k c)
                  * y (lowerConfig (lowerConfig c))) ^ 2
                ≤ if k ≤ configWeight c + 2
                    then 400
                      * (y (lowerConfig (lowerConfig c))) ^ 2
                    else 0 := by
              have h := commutator_term_sq_le
                (k := k) (c := c)
                (c' := lowerConfig (lowerConfig c)) (s := 2)
                (coef := Real.sqrt ((c 0 : ℝ) * ((c 0 : ℝ) - 1)))
                (C := 20)
                (Real.sqrt_nonneg _) (by norm_num)
                (by rw [lowerConfig_zero_apply,
                    lowerConfig_zero_apply]; omega)
                (by have h1 := (configWeight_lowerConfig_le c).1
                    have h2 := (configWeight_lowerConfig_le
                      (lowerConfig c)).1
                    omega)
                (by have h1 := (configWeight_lowerConfig_le c).2
                    have h2 := (configWeight_lowerConfig_le
                      (lowerConfig c)).2
                    omega)
                (abs_natCast_sub_le_of_le
                  (by rw [lowerConfig_zero_apply,
                      lowerConfig_zero_apply]; omega)
                  (by rw [lowerConfig_zero_apply,
                      lowerConfig_zero_apply]; omega))
                (abs_natCast_sub_le_of_le
                  (by have h1 := (configWeight_lowerConfig_le c).1
                      have h2 := (configWeight_lowerConfig_le
                        (lowerConfig c)).1
                      omega)
                  (by have h1 := (configWeight_lowerConfig_le c).2
                      have h2 := (configWeight_lowerConfig_le
                        (lowerConfig c)).2
                      omega))
                (fun hW => sqrt_mode_mode_sub_one_mul_le hW) y
              refine h.trans ?_
              split_ifs <;> norm_num
            have hB : (Real.sqrt (((c 0 : ℝ) + 1)
                    * ((c 0 : ℝ) + 2))
                  * (cutoffMult k (raiseConfig (raiseConfig c))
                    - cutoffMult k c)
                  * y (raiseConfig (raiseConfig c))) ^ 2
                ≤ if k ≤ configWeight c + 2
                    then 400
                      * (y (raiseConfig (raiseConfig c))) ^ 2
                    else 0 := by
              have h := commutator_term_sq_le
                (k := k) (c := c)
                (c' := raiseConfig (raiseConfig c)) (s := 2)
                (coef := Real.sqrt (((c 0 : ℝ) + 1)
                  * ((c 0 : ℝ) + 2)))
                (C := 20)
                (Real.sqrt_nonneg _) (by norm_num)
                (by rw [raiseConfig_zero_apply,
                    raiseConfig_zero_apply])
                (by rw [configWeight_raiseConfig,
                    configWeight_raiseConfig])
                (by rw [configWeight_raiseConfig,
                    configWeight_raiseConfig]; omega)
                (abs_natCast_sub_le_of_le
                  (by rw [raiseConfig_zero_apply,
                      raiseConfig_zero_apply])
                  (by rw [raiseConfig_zero_apply,
                      raiseConfig_zero_apply]; omega))
                (abs_natCast_sub_le_of_le
                  (by rw [configWeight_raiseConfig,
                      configWeight_raiseConfig])
                  (by rw [configWeight_raiseConfig,
                      configWeight_raiseConfig]; omega))
                (fun hW => sqrt_mode_add_one_add_two_mul_le hW) y
              refine h.trans ?_
              split_ifs <;> norm_num
            have hD : ((cutoffMult k c - 1)
                  * fieldSquareFormula y c) ^ 2
                = (1 - cutoffMult k c) ^ 2
                  * (fieldSquareFormula y c) ^ 2 := by ring
            nlinarith [hA, hB, hD,
              sq_nonneg (Real.sqrt ((c 0 : ℝ) * ((c 0 : ℝ) - 1))
                * (cutoffMult k (lowerConfig (lowerConfig c))
                  - cutoffMult k c)
                * y (lowerConfig (lowerConfig c))
                - Real.sqrt (((c 0 : ℝ) + 1) * ((c 0 : ℝ) + 2))
                * (cutoffMult k (raiseConfig (raiseConfig c))
                  - cutoffMult k c)
                * y (raiseConfig (raiseConfig c))),
              sq_nonneg (Real.sqrt (((c 0 : ℝ) + 1)
                  * ((c 0 : ℝ) + 2))
                * (cutoffMult k (raiseConfig (raiseConfig c))
                  - cutoffMult k c)
                * y (raiseConfig (raiseConfig c))
                - (cutoffMult k c - 1)
                  * fieldSquareFormula y c),
              sq_nonneg (Real.sqrt ((c 0 : ℝ) * ((c 0 : ℝ) - 1))
                * (cutoffMult k (lowerConfig (lowerConfig c))
                  - cutoffMult k c)
                * y (lowerConfig (lowerConfig c))
                - (cutoffMult k c - 1)
                  * fieldSquareFormula y c)]
        _ = 3 * ((∑' c, if k ≤ configWeight c + 2
                then 400 * (y (lowerConfig (lowerConfig c))) ^ 2
                else 0)
              + (∑' c, if k ≤ configWeight c + 2
                then 400 * (y (raiseConfig (raiseConfig c))) ^ 2
                else 0)
              + ∑' c, (1 - cutoffMult k c) ^ 2
                * (fieldSquareFormula y c) ^ 2) := by
            rw [tsum_mul_left,
              Summable.tsum_add (hsumm_lower'.add hsumm_raise')
                hsumm_dom',
              Summable.tsum_add hsumm_lower' hsumm_raise']
        _ ≤ 3 * (4 * (∑' c,
                if k ≤ configWeight c + 4
                  then 400 * (y c) ^ 2 else 0)
              + 1 * (∑' c,
                if k ≤ configWeight c + 4
                  then 400 * (y c) ^ 2 else 0)
              + ∑' c, (1 - cutoffMult k c) ^ 2
                * (fieldSquareFormula y c) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact add_le_add
              (add_le_add
                (tail_lowerConfig_lowerConfig_le y
                  (by norm_num) k)
                (tail_raiseConfig_raiseConfig_le y
                  (by norm_num) k))
              le_rfl
  have h := h0.add_const ⟨fieldSquareFormula y, hy⟩
  simpa using h

theorem fieldHamiltonian_cutoff_tendsto (ω : ℕ → ℝ)
    (lam g : ℝ) (y : OccupationHilbert)
    (hy : Memℓp (formalFieldHamiltonian ω lam g y) 2) :
    Tendsto (fun k => fieldHamiltonian ω lam g
        ⟨cutoffVec k y,
          finite_le_fieldHamiltonian_domain ω lam g
            (cutoffVec_mem_finiteSupportDomain k y)⟩)
      atTop (𝓝 ⟨formalFieldHamiltonian ω lam g y, hy⟩) := by
  have h0 : Tendsto (fun k => fieldHamiltonian ω lam g
        ⟨cutoffVec k y,
          finite_le_fieldHamiltonian_domain ω lam g
            (cutoffVec_mem_finiteSupportDomain k y)⟩
      - ⟨formalFieldHamiltonian ω lam g y, hy⟩) atTop (𝓝 0) := by
    apply tendsto_zero_of_norm_sq_le
      (b := fun k => 3 * (g ^ 2 * (4 * (∑' c,
          if k ≤ configWeight c + 4 then 400 * (y c) ^ 2 else 0))
        + g ^ 2 * (1 * (∑' c,
          if k ≤ configWeight c + 4 then 400 * (y c) ^ 2 else 0))
        + ∑' c, (1 - cutoffMult k c) ^ 2
            * (formalFieldHamiltonian ω lam g y c) ^ 2))
    · have h1 := tail_tendsto y 400
      have h2 := dom_tendsto
        ⟨formalFieldHamiltonian ω lam g y, hy⟩
      simpa using ((((h1.const_mul 4).const_mul (g ^ 2)).add
        ((h1.const_mul 1).const_mul (g ^ 2))).add h2).const_mul 3
    · intro k
      have hsumm_lower := summable_if_shift_sq
        (shift := lowerConfig ∘ lowerConfig)
        (fun c => by
          have h1 := (configWeight_lowerConfig_le c).2
          have h2 := (configWeight_lowerConfig_le
            (lowerConfig c)).2
          simp only [Function.comp_apply]
          omega)
        (fun G hG hGnn => by
          have h := summable_comp_lowerConfig
            (summable_comp_lowerConfig hG hGnn)
            (fun c => hGnn (lowerConfig c))
          refine h.congr fun c => ?_
          rfl)
        y (by norm_num : (0 : ℝ) ≤ 400) k
      have hsumm_raise := summable_if_shift_sq
        (shift := raiseConfig ∘ raiseConfig)
        (fun c => by
          simp only [Function.comp_apply,
            configWeight_raiseConfig]
          omega)
        (fun G hG _ => hG.comp_injective
          (raiseConfig_injective.comp raiseConfig_injective))
        y (by norm_num : (0 : ℝ) ≤ 400) k
      have hsumm_dom := summable_dom
        ⟨formalFieldHamiltonian ω lam g y, hy⟩ k
      have hsumm_lower' : Summable fun c =>
          if k ≤ configWeight c + 2
            then 400 * (y (lowerConfig (lowerConfig c))) ^ 2
            else 0 := hsumm_lower
      have hsumm_raise' : Summable fun c =>
          if k ≤ configWeight c + 2
            then 400 * (y (raiseConfig (raiseConfig c))) ^ 2
            else 0 := hsumm_raise
      have hsumm_dom' : Summable fun c =>
          (1 - cutoffMult k c) ^ 2
            * (formalFieldHamiltonian ω lam g y c) ^ 2 :=
        hsumm_dom
      have hsumm_bound : Summable fun c => 3 *
          (g ^ 2 * (if k ≤ configWeight c + 2
              then 400 * (y (lowerConfig (lowerConfig c))) ^ 2
              else 0)
            + g ^ 2 * (if k ≤ configWeight c + 2
              then 400 * (y (raiseConfig (raiseConfig c))) ^ 2
              else 0)
            + (1 - cutoffMult k c) ^ 2
              * (formalFieldHamiltonian ω lam g y c) ^ 2) :=
        (((hsumm_lower.mul_left (g ^ 2)).add
          (hsumm_raise.mul_left (g ^ 2))).add
          hsumm_dom).mul_left 3
      calc ‖fieldHamiltonian ω lam g
              ⟨cutoffVec k y,
                finite_le_fieldHamiltonian_domain ω lam g
                  (cutoffVec_mem_finiteSupportDomain k y)⟩
            - ⟨formalFieldHamiltonian ω lam g y, hy⟩‖ ^ 2
          ≤ ∑' c, 3 *
              (g ^ 2 * (if k ≤ configWeight c + 2
                  then 400 * (y (lowerConfig (lowerConfig c))) ^ 2
                  else 0)
                + g ^ 2 * (if k ≤ configWeight c + 2
                  then 400 * (y (raiseConfig (raiseConfig c))) ^ 2
                  else 0)
                + (1 - cutoffMult k c) ^ 2
                  * (formalFieldHamiltonian ω lam g y c) ^ 2) := by
            apply norm_sq_le_tsum hsumm_bound
            intro c
            have hcoord : (fieldHamiltonian ω lam g
                  ⟨cutoffVec k y,
                    finite_le_fieldHamiltonian_domain ω lam g
                      (cutoffVec_mem_finiteSupportDomain k y)⟩
                - ⟨formalFieldHamiltonian ω lam g y, hy⟩) c
                = g * (Real.sqrt ((c 0 : ℝ) * ((c 0 : ℝ) - 1))
                    * (cutoffMult k
                        (lowerConfig (lowerConfig c))
                      - cutoffMult k c)
                    * y (lowerConfig (lowerConfig c)))
                  + g * (Real.sqrt (((c 0 : ℝ) + 1)
                      * ((c 0 : ℝ) + 2))
                    * (cutoffMult k
                        (raiseConfig (raiseConfig c))
                      - cutoffMult k c)
                    * y (raiseConfig (raiseConfig c)))
                  + (cutoffMult k c - 1)
                    * formalFieldHamiltonian ω lam g y c := by
              simp only [lp.coeFn_sub, Pi.sub_apply]
              exact fieldHamiltonian_cutoff_sub ω lam g k y c
            rw [hcoord]
            have hA : (Real.sqrt ((c 0 : ℝ) * ((c 0 : ℝ) - 1))
                  * (cutoffMult k (lowerConfig (lowerConfig c))
                    - cutoffMult k c)
                  * y (lowerConfig (lowerConfig c))) ^ 2
                ≤ if k ≤ configWeight c + 2
                    then 400
                      * (y (lowerConfig (lowerConfig c))) ^ 2
                    else 0 := by
              have h := commutator_term_sq_le
                (k := k) (c := c)
                (c' := lowerConfig (lowerConfig c)) (s := 2)
                (coef := Real.sqrt ((c 0 : ℝ) * ((c 0 : ℝ) - 1)))
                (C := 20)
                (Real.sqrt_nonneg _) (by norm_num)
                (by rw [lowerConfig_zero_apply,
                    lowerConfig_zero_apply]; omega)
                (by have h1 := (configWeight_lowerConfig_le c).1
                    have h2 := (configWeight_lowerConfig_le
                      (lowerConfig c)).1
                    omega)
                (by have h1 := (configWeight_lowerConfig_le c).2
                    have h2 := (configWeight_lowerConfig_le
                      (lowerConfig c)).2
                    omega)
                (abs_natCast_sub_le_of_le
                  (by rw [lowerConfig_zero_apply,
                      lowerConfig_zero_apply]; omega)
                  (by rw [lowerConfig_zero_apply,
                      lowerConfig_zero_apply]; omega))
                (abs_natCast_sub_le_of_le
                  (by have h1 := (configWeight_lowerConfig_le c).1
                      have h2 := (configWeight_lowerConfig_le
                        (lowerConfig c)).1
                      omega)
                  (by have h1 := (configWeight_lowerConfig_le c).2
                      have h2 := (configWeight_lowerConfig_le
                        (lowerConfig c)).2
                      omega))
                (fun hW => sqrt_mode_mode_sub_one_mul_le hW) y
              refine h.trans ?_
              split_ifs <;> norm_num
            have hB : (Real.sqrt (((c 0 : ℝ) + 1)
                    * ((c 0 : ℝ) + 2))
                  * (cutoffMult k (raiseConfig (raiseConfig c))
                    - cutoffMult k c)
                  * y (raiseConfig (raiseConfig c))) ^ 2
                ≤ if k ≤ configWeight c + 2
                    then 400
                      * (y (raiseConfig (raiseConfig c))) ^ 2
                    else 0 := by
              have h := commutator_term_sq_le
                (k := k) (c := c)
                (c' := raiseConfig (raiseConfig c)) (s := 2)
                (coef := Real.sqrt (((c 0 : ℝ) + 1)
                  * ((c 0 : ℝ) + 2)))
                (C := 20)
                (Real.sqrt_nonneg _) (by norm_num)
                (by rw [raiseConfig_zero_apply,
                    raiseConfig_zero_apply])
                (by rw [configWeight_raiseConfig,
                    configWeight_raiseConfig])
                (by rw [configWeight_raiseConfig,
                    configWeight_raiseConfig]; omega)
                (abs_natCast_sub_le_of_le
                  (by rw [raiseConfig_zero_apply,
                      raiseConfig_zero_apply])
                  (by rw [raiseConfig_zero_apply,
                      raiseConfig_zero_apply]; omega))
                (abs_natCast_sub_le_of_le
                  (by rw [configWeight_raiseConfig,
                      configWeight_raiseConfig])
                  (by rw [configWeight_raiseConfig,
                      configWeight_raiseConfig]; omega))
                (fun hW => sqrt_mode_add_one_add_two_mul_le hW) y
              refine h.trans ?_
              split_ifs <;> norm_num
            have hA2 : (g * (Real.sqrt
                    ((c 0 : ℝ) * ((c 0 : ℝ) - 1))
                  * (cutoffMult k (lowerConfig (lowerConfig c))
                    - cutoffMult k c)
                  * y (lowerConfig (lowerConfig c)))) ^ 2
                ≤ g ^ 2 * (if k ≤ configWeight c + 2
                    then 400
                      * (y (lowerConfig (lowerConfig c))) ^ 2
                    else 0) := by
              rw [show (g * (Real.sqrt ((c 0 : ℝ) * ((c 0 : ℝ) - 1))
                    * (cutoffMult k (lowerConfig (lowerConfig c))
                      - cutoffMult k c)
                    * y (lowerConfig (lowerConfig c)))) ^ 2
                  = g ^ 2 * (Real.sqrt ((c 0 : ℝ) * ((c 0 : ℝ) - 1))
                    * (cutoffMult k (lowerConfig (lowerConfig c))
                      - cutoffMult k c)
                    * y (lowerConfig (lowerConfig c))) ^ 2 by ring]
              exact mul_le_mul_of_nonneg_left hA (sq_nonneg g)
            have hB2 : (g * (Real.sqrt (((c 0 : ℝ) + 1)
                    * ((c 0 : ℝ) + 2))
                  * (cutoffMult k (raiseConfig (raiseConfig c))
                    - cutoffMult k c)
                  * y (raiseConfig (raiseConfig c)))) ^ 2
                ≤ g ^ 2 * (if k ≤ configWeight c + 2
                    then 400
                      * (y (raiseConfig (raiseConfig c))) ^ 2
                    else 0) := by
              rw [show (g * (Real.sqrt (((c 0 : ℝ) + 1)
                      * ((c 0 : ℝ) + 2))
                    * (cutoffMult k (raiseConfig (raiseConfig c))
                      - cutoffMult k c)
                    * y (raiseConfig (raiseConfig c)))) ^ 2
                  = g ^ 2 * (Real.sqrt (((c 0 : ℝ) + 1)
                      * ((c 0 : ℝ) + 2))
                    * (cutoffMult k (raiseConfig (raiseConfig c))
                      - cutoffMult k c)
                    * y (raiseConfig (raiseConfig c))) ^ 2 by ring]
              exact mul_le_mul_of_nonneg_left hB (sq_nonneg g)
            have hD : ((cutoffMult k c - 1)
                  * formalFieldHamiltonian ω lam g y c) ^ 2
                = (1 - cutoffMult k c) ^ 2
                  * (formalFieldHamiltonian ω lam g y c) ^ 2 := by
              ring
            nlinarith [hA2, hB2, hD,
              sq_nonneg (g * (Real.sqrt ((c 0 : ℝ) * ((c 0 : ℝ) - 1))
                * (cutoffMult k (lowerConfig (lowerConfig c))
                  - cutoffMult k c)
                * y (lowerConfig (lowerConfig c)))
                - g * (Real.sqrt (((c 0 : ℝ) + 1)
                    * ((c 0 : ℝ) + 2))
                  * (cutoffMult k (raiseConfig (raiseConfig c))
                    - cutoffMult k c)
                  * y (raiseConfig (raiseConfig c)))),
              sq_nonneg (g * (Real.sqrt (((c 0 : ℝ) + 1)
                    * ((c 0 : ℝ) + 2))
                  * (cutoffMult k (raiseConfig (raiseConfig c))
                    - cutoffMult k c)
                  * y (raiseConfig (raiseConfig c)))
                - (cutoffMult k c - 1)
                  * formalFieldHamiltonian ω lam g y c),
              sq_nonneg (g * (Real.sqrt ((c 0 : ℝ) * ((c 0 : ℝ) - 1))
                * (cutoffMult k (lowerConfig (lowerConfig c))
                  - cutoffMult k c)
                * y (lowerConfig (lowerConfig c)))
                - (cutoffMult k c - 1)
                  * formalFieldHamiltonian ω lam g y c)]
        _ = 3 * (g ^ 2 * (∑' c, if k ≤ configWeight c + 2
                then 400 * (y (lowerConfig (lowerConfig c))) ^ 2
                else 0)
              + g ^ 2 * (∑' c, if k ≤ configWeight c + 2
                then 400 * (y (raiseConfig (raiseConfig c))) ^ 2
                else 0)
              + ∑' c, (1 - cutoffMult k c) ^ 2
                * (formalFieldHamiltonian ω lam g y c) ^ 2) := by
            rw [tsum_mul_left,
              Summable.tsum_add
                ((hsumm_lower'.mul_left (g ^ 2)).add
                  (hsumm_raise'.mul_left (g ^ 2)))
                hsumm_dom',
              Summable.tsum_add (hsumm_lower'.mul_left (g ^ 2))
                (hsumm_raise'.mul_left (g ^ 2)),
              tsum_mul_left, tsum_mul_left]
        _ ≤ 3 * (g ^ 2 * (4 * (∑' c,
                if k ≤ configWeight c + 4
                  then 400 * (y c) ^ 2 else 0))
              + g ^ 2 * (1 * (∑' c,
                if k ≤ configWeight c + 4
                  then 400 * (y c) ^ 2 else 0))
              + ∑' c, (1 - cutoffMult k c) ^ 2
                * (formalFieldHamiltonian ω lam g y c) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact add_le_add
              (add_le_add
                (mul_le_mul_of_nonneg_left
                  (tail_lowerConfig_lowerConfig_le y
                    (by norm_num) k) (sq_nonneg g))
                (mul_le_mul_of_nonneg_left
                  (tail_raiseConfig_raiseConfig_le y
                    (by norm_num) k) (sq_nonneg g)))
              le_rfl
  have h := h0.add_const
    ⟨formalFieldHamiltonian ω lam g y, hy⟩
  simpa using h

/-! ## Pairing identities and maximal-domain identification -/

theorem field_pairing (y : OccupationHilbert)
    (hy : Memℓp (fieldFormula y) 2) (x : fieldDomain) :
    inner ℝ ⟨fieldFormula y, hy⟩ x.1
      = inner ℝ y (fieldOperator x) := by
  have hlim1 : Tendsto (fun k => inner ℝ
        (fieldOperator ⟨cutoffVec k y, finite_le_fieldDomain
          (cutoffVec_mem_finiteSupportDomain k y)⟩) x.1)
      atTop (𝓝 (inner ℝ ⟨fieldFormula y, hy⟩ x.1)) :=
    (continuous_inner.tendsto _).comp
      ((fieldOperator_cutoff_tendsto y hy).prodMk_nhds
        tendsto_const_nhds)
  have hlim2 : Tendsto (fun k => inner ℝ (cutoffVec k y)
        (fieldOperator x))
      atTop (𝓝 (inner ℝ y (fieldOperator x))) :=
    (continuous_inner.tendsto _).comp
      ((cutoffVec_tendsto y).prodMk_nhds tendsto_const_nhds)
  have heq : ∀ k, inner ℝ
        (fieldOperator ⟨cutoffVec k y, finite_le_fieldDomain
          (cutoffVec_mem_finiteSupportDomain k y)⟩) x.1
      = inner ℝ (cutoffVec k y) (fieldOperator x) :=
    fun k => fieldOperator_symmetric _ x
  exact tendsto_nhds_unique hlim1
    (hlim2.congr (fun k => (heq k).symm))

theorem fieldSquare_pairing (y : OccupationHilbert)
    (hy : Memℓp (fieldSquareFormula y) 2)
    (x : fieldSquareDomain) :
    inner ℝ ⟨fieldSquareFormula y, hy⟩ x.1
      = inner ℝ y (fieldSquareOperator x) := by
  have hlim1 : Tendsto (fun k => inner ℝ
        (fieldSquareOperator ⟨cutoffVec k y,
          finite_le_fieldSquareDomain
            (cutoffVec_mem_finiteSupportDomain k y)⟩) x.1)
      atTop (𝓝 (inner ℝ ⟨fieldSquareFormula y, hy⟩ x.1)) :=
    (continuous_inner.tendsto _).comp
      ((fieldSquareOperator_cutoff_tendsto y hy).prodMk_nhds
        tendsto_const_nhds)
  have hlim2 : Tendsto (fun k => inner ℝ (cutoffVec k y)
        (fieldSquareOperator x))
      atTop (𝓝 (inner ℝ y (fieldSquareOperator x))) :=
    (continuous_inner.tendsto _).comp
      ((cutoffVec_tendsto y).prodMk_nhds tendsto_const_nhds)
  have heq : ∀ k, inner ℝ
        (fieldSquareOperator ⟨cutoffVec k y,
          finite_le_fieldSquareDomain
            (cutoffVec_mem_finiteSupportDomain k y)⟩) x.1
      = inner ℝ (cutoffVec k y) (fieldSquareOperator x) :=
    fun k => fieldSquareOperator_symmetric _ x
  exact tendsto_nhds_unique hlim1
    (hlim2.congr (fun k => (heq k).symm))

theorem fieldHamiltonian_pairing (ω : ℕ → ℝ) (lam g : ℝ)
    (y : OccupationHilbert)
    (hy : Memℓp (formalFieldHamiltonian ω lam g y) 2)
    (x : (fieldHamiltonian ω lam g).domain) :
    inner ℝ ⟨formalFieldHamiltonian ω lam g y, hy⟩ x.1
      = inner ℝ y (fieldHamiltonian ω lam g x) := by
  have hlim1 : Tendsto (fun k => inner ℝ
        (fieldHamiltonian ω lam g ⟨cutoffVec k y,
          finite_le_fieldHamiltonian_domain ω lam g
            (cutoffVec_mem_finiteSupportDomain k y)⟩) x.1)
      atTop (𝓝 (inner ℝ
        ⟨formalFieldHamiltonian ω lam g y, hy⟩ x.1)) :=
    (continuous_inner.tendsto _).comp
      ((fieldHamiltonian_cutoff_tendsto ω lam g y hy).prodMk_nhds
        tendsto_const_nhds)
  have hlim2 : Tendsto (fun k => inner ℝ (cutoffVec k y)
        (fieldHamiltonian ω lam g x))
      atTop (𝓝 (inner ℝ y (fieldHamiltonian ω lam g x))) :=
    (continuous_inner.tendsto _).comp
      ((cutoffVec_tendsto y).prodMk_nhds tendsto_const_nhds)
  have heq : ∀ k, inner ℝ
        (fieldHamiltonian ω lam g ⟨cutoffVec k y,
          finite_le_fieldHamiltonian_domain ω lam g
            (cutoffVec_mem_finiteSupportDomain k y)⟩) x.1
      = inner ℝ (cutoffVec k y) (fieldHamiltonian ω lam g x) :=
    fun k => fieldHamiltonian_symmetric ω lam g _ x
  exact tendsto_nhds_unique hlim1
    (hlim2.congr (fun k => (heq k).symm))

theorem field_adjoint_apply_coord
    (y : fieldOperator†.domain) (c : ℕ →₀ ℕ) :
    fieldOperator† y c = fieldFormula y.1 c := by
  have hform := LinearPMap.adjoint_isFormalAdjoint
    fieldDomain_dense y
    ⟨lp.single 2 c 1, single_mem_fieldDomain c 1⟩
  have hL : inner ℝ (fieldOperator† y) (lp.single 2 c 1)
      = fieldOperator† y c := by
    simp [lp.inner_single_right]
  have hR : inner ℝ y.1
        (fieldOperator ⟨lp.single 2 c 1,
          single_mem_fieldDomain c 1⟩)
      = fieldFormula y.1 c := by
    rw [fieldOperator_single]
    simp only [inner_add_right, inner_smul_right,
      lp.inner_single_right, RCLike.inner_apply, conj_trivial,
      mul_one]
    unfold fieldFormula creationFormula annihilationFormula
    by_cases hc : c 0 = 0 <;> simp [hc]
  rw [hL, hR] at hform
  exact hform

theorem fieldSquareOperator_single (c : ℕ →₀ ℕ) :
    fieldSquareOperator
        ⟨lp.single 2 c 1, single_mem_fieldSquareDomain c 1⟩
      = Real.sqrt ((c 0 : ℝ) * ((c 0 : ℝ) - 1))
          • lp.single 2 (lowerConfig (lowerConfig c)) 1
        + (2 * (c 0 : ℝ) + 1) • lp.single 2 c 1
        + Real.sqrt (((c 0 : ℝ) + 1) * ((c 0 : ℝ) + 2))
          • lp.single 2 (raiseConfig (raiseConfig c)) 1 := by
  rw [fieldSquareOperator_eq_field_field]
  by_cases hn : c 0 = 0
  · have hsub : (⟨fieldOperator
          ⟨lp.single 2 c 1, single_mem_fieldDomain c 1⟩,
        fieldOperator_mem_fieldDomain
          ⟨lp.single 2 c 1, single_mem_fieldSquareDomain c 1⟩⟩
        : fieldDomain)
        = ⟨lp.single 2 (raiseConfig c) 1,
            single_mem_fieldDomain (raiseConfig c) 1⟩ := by
      apply Subtype.ext
      show fieldOperator ⟨lp.single 2 c 1,
          single_mem_fieldDomain c 1⟩ = _
      rw [fieldOperator_single]
      simp [hn, lowerConfig_eq_self_of_zero hn]
    rw [hsub, fieldOperator_single]
    simp only [hn, Nat.cast_zero, raiseConfig_zero_apply,
      lowerConfig_raiseConfig, lowerConfig_eq_self_of_zero hn,
      Real.sqrt_zero, zero_mul, zero_add, one_mul, one_smul]
    norm_num
  · have hn1 : (1 : ℝ) ≤ c 0 := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hsub : (⟨fieldOperator
          ⟨lp.single 2 c 1, single_mem_fieldDomain c 1⟩,
        fieldOperator_mem_fieldDomain
          ⟨lp.single 2 c 1, single_mem_fieldSquareDomain c 1⟩⟩
        : fieldDomain)
        = Real.sqrt (c 0)
            • ⟨lp.single 2 (lowerConfig c) 1,
                single_mem_fieldDomain (lowerConfig c) 1⟩
          + Real.sqrt ((c 0 : ℝ) + 1)
            • ⟨lp.single 2 (raiseConfig c) 1,
                single_mem_fieldDomain (raiseConfig c) 1⟩ := by
      apply Subtype.ext
      show fieldOperator ⟨lp.single 2 c 1,
          single_mem_fieldDomain c 1⟩ = _
      rw [fieldOperator_single]
      simp
    rw [hsub, LinearPMap.map_add, LinearPMap.map_smul,
      LinearPMap.map_smul, fieldOperator_single,
      fieldOperator_single]
    have hlower0 : ((lowerConfig c) 0 : ℝ) = (c 0 : ℝ) - 1 := by
      rw [lowerConfig_zero_apply,
        Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn)]
      simp
    have hraise0 : ((raiseConfig c) 0 : ℝ) = (c 0 : ℝ) + 1 := by
      rw [raiseConfig_zero_apply]
      push_cast
      ring
    rw [hlower0, hraise0, lowerConfig_raiseConfig,
      raiseConfig_lowerConfig hn]
    have hn0 : (0 : ℝ) ≤ c 0 := Nat.cast_nonneg _
    have hcoef1 : Real.sqrt (c 0)
        * Real.sqrt ((c 0 : ℝ) - 1)
        = Real.sqrt ((c 0 : ℝ) * ((c 0 : ℝ) - 1)) := by
      rw [← Real.sqrt_mul hn0]
    have hcoef2 : Real.sqrt (c 0)
        * Real.sqrt ((c 0 : ℝ) - 1 + 1) = c 0 := by
      rw [show (c 0 : ℝ) - 1 + 1 = c 0 by ring]
      exact Real.mul_self_sqrt hn0
    have hcoef3 : Real.sqrt ((c 0 : ℝ) + 1)
        * Real.sqrt ((c 0 : ℝ) + 1) = (c 0 : ℝ) + 1 :=
      Real.mul_self_sqrt (by linarith)
    have hcoef4 : Real.sqrt ((c 0 : ℝ) + 1)
        * Real.sqrt ((c 0 : ℝ) + 1 + 1)
        = Real.sqrt (((c 0 : ℝ) + 1) * ((c 0 : ℝ) + 2)) := by
      rw [show (c 0 : ℝ) + 1 + 1 = (c 0 : ℝ) + 2 by ring,
        ← Real.sqrt_mul (by linarith)]
    simp only [smul_add, smul_smul, hcoef1, hcoef2, hcoef3,
      hcoef4]
    module

theorem fieldSquare_adjoint_apply_coord
    (y : fieldSquareOperator†.domain) (c : ℕ →₀ ℕ) :
    fieldSquareOperator† y c = fieldSquareFormula y.1 c := by
  have hform := LinearPMap.adjoint_isFormalAdjoint
    fieldSquareDomain_dense y
    ⟨lp.single 2 c 1, single_mem_fieldSquareDomain c 1⟩
  have hL : inner ℝ (fieldSquareOperator† y) (lp.single 2 c 1)
      = fieldSquareOperator† y c := by
    simp [lp.inner_single_right]
  have hR : inner ℝ y.1
        (fieldSquareOperator ⟨lp.single 2 c 1,
          single_mem_fieldSquareDomain c 1⟩)
      = fieldSquareFormula y.1 c := by
    rw [fieldSquareOperator_single]
    simp only [inner_add_right, inner_smul_right,
      lp.inner_single_right, RCLike.inner_apply, conj_trivial,
      mul_one]
    unfold fieldSquareFormula
    ring
  rw [hL, hR] at hform
  exact hform

theorem fieldHamiltonian_adjoint_apply_coord (ω : ℕ → ℝ)
    (lam g : ℝ) (y : (fieldHamiltonian ω lam g)†.domain)
    (c : ℕ →₀ ℕ) :
    (fieldHamiltonian ω lam g)† y c
      = formalFieldHamiltonian ω lam g y.1 c := by
  have hform := LinearPMap.adjoint_isFormalAdjoint
    (fieldHamiltonian_domain_dense ω lam g) y
    ⟨lp.single 2 c 1,
      finite_le_fieldHamiltonian_domain ω lam g
        (by
          rw [mem_finiteSupportDomain_iff]
          apply Set.Finite.subset (Set.finite_singleton c)
          intro d hd
          simp only [Function.mem_support, lp.single_apply,
            Pi.single_apply, ne_eq] at hd
          by_cases hdc : d = c
          · simp [hdc]
          · simp [hdc] at hd)⟩
  have hL : inner ℝ ((fieldHamiltonian ω lam g)† y)
        (lp.single 2 c 1)
      = (fieldHamiltonian ω lam g)† y c := by
    simp [lp.inner_single_right]
  have hR : inner ℝ y.1
        (fieldHamiltonian ω lam g ⟨lp.single 2 c 1,
          finite_le_fieldHamiltonian_domain ω lam g
            (by
              rw [mem_finiteSupportDomain_iff]
              apply Set.Finite.subset (Set.finite_singleton c)
              intro d hd
              simp only [Function.mem_support, lp.single_apply,
                Pi.single_apply, ne_eq] at hd
              by_cases hdc : d = c
              · simp [hdc]
              · simp [hdc] at hd)⟩)
      = formalFieldHamiltonian ω lam g y.1 c := by
    rw [fieldHamiltonian_apply]
    simp only [inner_add_right, inner_smul_right]
    have h1 : inner ℝ y.1
          (interactingHamiltonian ω lam
            ⟨lp.single 2 c 1, by
              exact finite_mem_diagonalDomain _
                (by
                  rw [mem_finiteSupportDomain_iff]
                  apply Set.Finite.subset (Set.finite_singleton c)
                  intro d hd
                  simp only [Function.mem_support,
                    lp.single_apply, Pi.single_apply, ne_eq] at hd
                  by_cases hdc : d = c
                  · simp [hdc]
                  · simp [hdc] at hd)⟩)
        = interactingHamiltonianEnergy ω lam c * y.1 c := by
      have heig := interactingHamiltonian_config_eigenvector
        ω lam c
      rw [heig]
      simp [inner_smul_right, lp.inner_single_right]
    have h2 : inner ℝ y.1
          (fieldSquareOperator ⟨lp.single 2 c 1,
            single_mem_fieldSquareDomain c 1⟩)
        = fieldSquareFormula y.1 c := by
      rw [fieldSquareOperator_single]
      simp only [inner_add_right, inner_smul_right,
        lp.inner_single_right, RCLike.inner_apply, conj_trivial,
        mul_one]
      unfold fieldSquareFormula
      ring
    rw [h1, h2]
    unfold formalFieldHamiltonian
    simp [RCLike.conj_to_real]
  rw [hL, hR] at hform
  exact hform

/-- Maximal-domain identification for `φ`. -/
theorem mem_field_adjoint_domain_iff {y : OccupationHilbert} :
    y ∈ fieldOperator†.domain
      ↔ Memℓp (fieldFormula y) 2 := by
  constructor
  · intro hy
    have h := lp.memℓp (fieldOperator† ⟨y, hy⟩)
    have hfun : fieldFormula y
        = fun c => fieldOperator† ⟨y, hy⟩ c :=
      funext fun c => (field_adjoint_apply_coord ⟨y, hy⟩ c).symm
    rw [hfun]
    exact h
  · intro hy
    exact LinearPMap.mem_adjoint_domain_of_exists y
      ⟨⟨fieldFormula y, hy⟩, fun x => field_pairing y hy x⟩

theorem field_adjoint_apply {y : OccupationHilbert}
    (hy : y ∈ fieldOperator†.domain) :
    fieldOperator† ⟨y, hy⟩
      = ⟨fieldFormula y,
          mem_field_adjoint_domain_iff.mp hy⟩ :=
  LinearPMap.adjoint_apply_eq fieldDomain_dense ⟨y, hy⟩
    (fun x => field_pairing y
      (mem_field_adjoint_domain_iff.mp hy) x)

/-- Maximal-domain identification for `φ²`. -/
theorem mem_fieldSquare_adjoint_domain_iff
    {y : OccupationHilbert} :
    y ∈ fieldSquareOperator†.domain
      ↔ Memℓp (fieldSquareFormula y) 2 := by
  constructor
  · intro hy
    have h := lp.memℓp (fieldSquareOperator† ⟨y, hy⟩)
    have hfun : fieldSquareFormula y
        = fun c => fieldSquareOperator† ⟨y, hy⟩ c :=
      funext fun c =>
        (fieldSquare_adjoint_apply_coord ⟨y, hy⟩ c).symm
    rw [hfun]
    exact h
  · intro hy
    exact LinearPMap.mem_adjoint_domain_of_exists y
      ⟨⟨fieldSquareFormula y, hy⟩,
        fun x => fieldSquare_pairing y hy x⟩

theorem fieldSquare_adjoint_apply {y : OccupationHilbert}
    (hy : y ∈ fieldSquareOperator†.domain) :
    fieldSquareOperator† ⟨y, hy⟩
      = ⟨fieldSquareFormula y,
          mem_fieldSquare_adjoint_domain_iff.mp hy⟩ :=
  LinearPMap.adjoint_apply_eq fieldSquareDomain_dense ⟨y, hy⟩
    (fun x => fieldSquare_pairing y
      (mem_fieldSquare_adjoint_domain_iff.mp hy) x)

/-- Maximal-domain identification for the total
Hamiltonian. -/
theorem mem_fieldHamiltonian_adjoint_domain_iff (ω : ℕ → ℝ)
    (lam g : ℝ) {y : OccupationHilbert} :
    y ∈ (fieldHamiltonian ω lam g)†.domain
      ↔ Memℓp (formalFieldHamiltonian ω lam g y) 2 := by
  constructor
  · intro hy
    have h := lp.memℓp ((fieldHamiltonian ω lam g)† ⟨y, hy⟩)
    have hfun : formalFieldHamiltonian ω lam g y
        = fun c => (fieldHamiltonian ω lam g)† ⟨y, hy⟩ c :=
      funext fun c =>
        (fieldHamiltonian_adjoint_apply_coord ω lam g
          ⟨y, hy⟩ c).symm
    rw [hfun]
    exact h
  · intro hy
    exact LinearPMap.mem_adjoint_domain_of_exists y
      ⟨⟨formalFieldHamiltonian ω lam g y, hy⟩,
        fun x => fieldHamiltonian_pairing ω lam g y hy x⟩

theorem fieldHamiltonian_adjoint_apply (ω : ℕ → ℝ)
    (lam g : ℝ) {y : OccupationHilbert}
    (hy : y ∈ (fieldHamiltonian ω lam g)†.domain) :
    (fieldHamiltonian ω lam g)† ⟨y, hy⟩
      = ⟨formalFieldHamiltonian ω lam g y,
          (mem_fieldHamiltonian_adjoint_domain_iff ω lam g).mp
            hy⟩ :=
  LinearPMap.adjoint_apply_eq
    (fieldHamiltonian_domain_dense ω lam g) ⟨y, hy⟩
    (fun x => fieldHamiltonian_pairing ω lam g y
      ((mem_fieldHamiltonian_adjoint_domain_iff ω lam g).mp hy)
      x)

/-! ## Essential self-adjointness and finite-support core -/

theorem closure_eq_adjoint_of_approx
    {T : OccupationHilbert →ₗ.[ℝ] OccupationHilbert}
    (hT : Dense (T.domain : Set OccupationHilbert))
    (hsym : T.IsFormalAdjoint T)
    (happrox : ∀ y : T†.domain,
      ∃ u : ℕ → T.domain,
        Tendsto (fun k => (u k).1) atTop (𝓝 y.1)
        ∧ Tendsto (fun k => T (u k)) atTop (𝓝 (T† y))) :
    T.closure = T† :=
  le_antisymm (closure_le_adjoint_of_symmetric hT hsym)
    (adjoint_le_closure_of_approx
      ((LinearPMap.adjoint_isClosed hT).isClosable.leIsClosable
        (hsym.le_adjoint hT)) happrox)

theorem hasCore_closure_finiteSupportDomain_of_approx
    {T : OccupationHilbert →ₗ.[ℝ] OccupationHilbert}
    (hT : Dense (T.domain : Set OccupationHilbert))
    (hsym : T.IsFormalAdjoint T)
    (hesa : T.closure = T†)
    (hfinite_le : finiteSupportDomain ≤ T.domain)
    (happrox : ∀ y : T†.domain,
      ∃ u : ℕ → (T.domRestrict finiteSupportDomain).domain,
        Tendsto (fun k => (u k).1) atTop (𝓝 y.1)
        ∧ Tendsto (fun k => T.domRestrict finiteSupportDomain
            (u k)) atTop (𝓝 (T† y))) :
    T.closure.HasCore finiteSupportDomain := by
  have hrestrict_eq : T.closure.domRestrict finiteSupportDomain
      = T.domRestrict finiteSupportDomain := by
    apply LinearPMap.ext
    · rw [LinearPMap.domRestrict_domain,
        LinearPMap.domRestrict_domain,
        inf_eq_left.mpr (hfinite_le.trans T.le_closure.1),
        inf_eq_left.mpr hfinite_le]
    · intro x hf hg
      calc T.closure.domRestrict finiteSupportDomain ⟨x, hf⟩
          = T.closure ⟨x, hfinite_le.trans T.le_closure.1 hf.1⟩ :=
            LinearPMap.domRestrict_apply (f := T.closure)
              (x := (⟨x, hf⟩
                : ↥(finiteSupportDomain ⊓ T.closure.domain)))
              (y := (⟨x, hfinite_le.trans T.le_closure.1 hf.1⟩
                : T.closure.domain)) rfl
        _ = T ⟨x, hfinite_le hg.1⟩ := (T.le_closure.2 rfl).symm
        _ = T.domRestrict finiteSupportDomain ⟨x, hg⟩ :=
            (LinearPMap.domRestrict_apply (f := T)
              (x := (⟨x, hg⟩
                : ↥(finiteSupportDomain ⊓ T.domain)))
              (y := (⟨x, hfinite_le hg.1⟩ : T.domain)) rfl).symm
  have hclosure_restrict :
      (T.domRestrict finiteSupportDomain).closure = T† := by
    apply le_antisymm
    · calc (T.domRestrict finiteSupportDomain).closure
          ≤ T.closure :=
            LinearPMap.IsClosable.closure_mono
              ((LinearPMap.adjoint_isClosed hT).isClosable
                |>.leIsClosable (hsym.le_adjoint hT))
              LinearPMap.domRestrict_le
        _ = T† := hesa
    · exact adjoint_le_closure_of_approx
        ((LinearPMap.adjoint_isClosed hT).isClosable
          |>.leIsClosable
            (LinearPMap.domRestrict_le.trans
              (hsym.le_adjoint hT))) happrox
  refine ⟨hfinite_le.trans T.le_closure.1, ?_⟩
  rw [hrestrict_eq, hclosure_restrict, ← hesa]

/-- **Essential self-adjointness of `φ`** on its weighted
domain: `closure φ = φ†`. -/
theorem fieldOperator_closure_eq_adjoint :
    fieldOperator.closure = fieldOperator† := by
  apply closure_eq_adjoint_of_approx fieldDomain_dense
    fieldOperator_isFormalAdjoint
  intro y
  refine ⟨fun k => ⟨cutoffVec k y.1, finite_le_fieldDomain
      (cutoffVec_mem_finiteSupportDomain k y.1)⟩,
    cutoffVec_tendsto y.1, ?_⟩
  rw [field_adjoint_apply y.2]
  exact fieldOperator_cutoff_tendsto y.1 _

theorem fieldOperator_closure_isSelfAdjoint :
    IsSelfAdjoint fieldOperator.closure :=
  isSelfAdjoint_closure_of_esa fieldDomain_dense
    fieldOperator_isFormalAdjoint
    fieldOperator_closure_eq_adjoint

theorem fieldOperator_closure_hasCore_finiteSupportDomain :
    fieldOperator.closure.HasCore finiteSupportDomain := by
  apply hasCore_closure_finiteSupportDomain_of_approx
    fieldDomain_dense fieldOperator_isFormalAdjoint
    fieldOperator_closure_eq_adjoint finite_le_fieldDomain
  intro y
  refine ⟨fun k => ⟨cutoffVec k y.1,
      ⟨cutoffVec_mem_finiteSupportDomain k y.1,
        finite_le_fieldDomain
          (cutoffVec_mem_finiteSupportDomain k y.1)⟩⟩,
    cutoffVec_tendsto y.1, ?_⟩
  rw [field_adjoint_apply y.2]
  refine Tendsto.congr (fun k => ?_)
    (fieldOperator_cutoff_tendsto y.1 _)
  exact LinearPMap.domRestrict_apply (f := fieldOperator)
    (x := (⟨cutoffVec k y.1,
      ⟨cutoffVec_mem_finiteSupportDomain k y.1,
        finite_le_fieldDomain
          (cutoffVec_mem_finiteSupportDomain k y.1)⟩⟩
      : ↥(finiteSupportDomain ⊓ fieldOperator.domain)))
    (y := (⟨cutoffVec k y.1, finite_le_fieldDomain
      (cutoffVec_mem_finiteSupportDomain k y.1)⟩
      : fieldOperator.domain)) rfl

/-- **Essential self-adjointness of `φ²`** on its weighted
domain: `closure φ² = (φ²)†`. -/
theorem fieldSquareOperator_closure_eq_adjoint :
    fieldSquareOperator.closure = fieldSquareOperator† := by
  apply closure_eq_adjoint_of_approx fieldSquareDomain_dense
    fieldSquareOperator_isFormalAdjoint
  intro y
  refine ⟨fun k => ⟨cutoffVec k y.1,
      finite_le_fieldSquareDomain
        (cutoffVec_mem_finiteSupportDomain k y.1)⟩,
    cutoffVec_tendsto y.1, ?_⟩
  rw [fieldSquare_adjoint_apply y.2]
  exact fieldSquareOperator_cutoff_tendsto y.1 _

theorem fieldSquareOperator_closure_isSelfAdjoint :
    IsSelfAdjoint fieldSquareOperator.closure :=
  isSelfAdjoint_closure_of_esa fieldSquareDomain_dense
    fieldSquareOperator_isFormalAdjoint
    fieldSquareOperator_closure_eq_adjoint

theorem fieldSquareOperator_closure_hasCore_finiteSupportDomain :
    fieldSquareOperator.closure.HasCore
      finiteSupportDomain := by
  apply hasCore_closure_finiteSupportDomain_of_approx
    fieldSquareDomain_dense fieldSquareOperator_isFormalAdjoint
    fieldSquareOperator_closure_eq_adjoint
    finite_le_fieldSquareDomain
  intro y
  refine ⟨fun k => ⟨cutoffVec k y.1,
      ⟨cutoffVec_mem_finiteSupportDomain k y.1,
        finite_le_fieldSquareDomain
          (cutoffVec_mem_finiteSupportDomain k y.1)⟩⟩,
    cutoffVec_tendsto y.1, ?_⟩
  rw [fieldSquare_adjoint_apply y.2]
  refine Tendsto.congr (fun k => ?_)
    (fieldSquareOperator_cutoff_tendsto y.1 _)
  exact LinearPMap.domRestrict_apply (f := fieldSquareOperator)
    (x := (⟨cutoffVec k y.1,
      ⟨cutoffVec_mem_finiteSupportDomain k y.1,
        finite_le_fieldSquareDomain
          (cutoffVec_mem_finiteSupportDomain k y.1)⟩⟩
      : ↥(finiteSupportDomain ⊓ fieldSquareOperator.domain)))
    (y := (⟨cutoffVec k y.1, finite_le_fieldSquareDomain
      (cutoffVec_mem_finiteSupportDomain k y.1)⟩
      : fieldSquareOperator.domain)) rfl

/-- The closure of `φ²` is positive. -/
theorem fieldSquareOperator_closure_inner_self_nonneg
    (x : fieldSquareOperator.closure.domain) :
    0 ≤ inner ℝ x.1 (fieldSquareOperator.closure x) := by
  have hx2 : x.1 ∈ fieldSquareOperator†.domain := by
    have hdom : fieldSquareOperator.closure.domain
        = fieldSquareOperator†.domain :=
      congrArg LinearPMap.domain
        fieldSquareOperator_closure_eq_adjoint
    exact hdom ▸ x.2
  have hclosure_apply : fieldSquareOperator.closure x
      = fieldSquareOperator† ⟨x.1, hx2⟩ :=
    (closure_le_adjoint_of_symmetric fieldSquareDomain_dense
      fieldSquareOperator_isFormalAdjoint).2 rfl
  have hlim : Tendsto (fun k => inner ℝ (cutoffVec k x.1)
        (fieldSquareOperator ⟨cutoffVec k x.1,
          finite_le_fieldSquareDomain
            (cutoffVec_mem_finiteSupportDomain k x.1)⟩))
      atTop (𝓝 (inner ℝ x.1
        (fieldSquareOperator.closure x))) := by
    rw [hclosure_apply, fieldSquare_adjoint_apply hx2]
    exact (continuous_inner.tendsto _).comp
      ((cutoffVec_tendsto x.1).prodMk_nhds
        (fieldSquareOperator_cutoff_tendsto x.1 _))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun k =>
      fieldSquareOperator_inner_self_nonneg _)

/-- **Essential self-adjointness of the total Hamiltonian**
`H_int + g φ²` on its stated domain, for every `ω, λ, g`:
`closure H = H†`. -/
theorem fieldHamiltonian_closure_eq_adjoint (ω : ℕ → ℝ)
    (lam g : ℝ) :
    (fieldHamiltonian ω lam g).closure
      = (fieldHamiltonian ω lam g)† := by
  apply closure_eq_adjoint_of_approx
    (fieldHamiltonian_domain_dense ω lam g)
    (fieldHamiltonian_isFormalAdjoint ω lam g)
  intro y
  refine ⟨fun k => ⟨cutoffVec k y.1,
      finite_le_fieldHamiltonian_domain ω lam g
        (cutoffVec_mem_finiteSupportDomain k y.1)⟩,
    cutoffVec_tendsto y.1, ?_⟩
  rw [fieldHamiltonian_adjoint_apply ω lam g y.2]
  exact fieldHamiltonian_cutoff_tendsto ω lam g y.1 _

theorem fieldHamiltonian_closure_isSelfAdjoint (ω : ℕ → ℝ)
    (lam g : ℝ) :
    IsSelfAdjoint (fieldHamiltonian ω lam g).closure :=
  isSelfAdjoint_closure_of_esa
    (fieldHamiltonian_domain_dense ω lam g)
    (fieldHamiltonian_isFormalAdjoint ω lam g)
    (fieldHamiltonian_closure_eq_adjoint ω lam g)

theorem fieldHamiltonian_closure_hasCore_finiteSupportDomain
    (ω : ℕ → ℝ) (lam g : ℝ) :
    (fieldHamiltonian ω lam g).closure.HasCore
      finiteSupportDomain := by
  apply hasCore_closure_finiteSupportDomain_of_approx
    (fieldHamiltonian_domain_dense ω lam g)
    (fieldHamiltonian_isFormalAdjoint ω lam g)
    (fieldHamiltonian_closure_eq_adjoint ω lam g)
    (finite_le_fieldHamiltonian_domain ω lam g)
  intro y
  refine ⟨fun k => ⟨cutoffVec k y.1,
      ⟨cutoffVec_mem_finiteSupportDomain k y.1,
        finite_le_fieldHamiltonian_domain ω lam g
          (cutoffVec_mem_finiteSupportDomain k y.1)⟩⟩,
    cutoffVec_tendsto y.1, ?_⟩
  rw [fieldHamiltonian_adjoint_apply ω lam g y.2]
  refine Tendsto.congr (fun k => ?_)
    (fieldHamiltonian_cutoff_tendsto ω lam g y.1 _)
  exact LinearPMap.domRestrict_apply
    (f := fieldHamiltonian ω lam g)
    (x := (⟨cutoffVec k y.1,
      ⟨cutoffVec_mem_finiteSupportDomain k y.1,
        finite_le_fieldHamiltonian_domain ω lam g
          (cutoffVec_mem_finiteSupportDomain k y.1)⟩⟩
      : ↥(finiteSupportDomain
          ⊓ (fieldHamiltonian ω lam g).domain)))
    (y := (⟨cutoffVec k y.1,
      finite_le_fieldHamiltonian_domain ω lam g
        (cutoffVec_mem_finiteSupportDomain k y.1)⟩
      : (fieldHamiltonian ω lam g).domain)) rfl

/-! ## Kill witness: weighted domains are not maximal -/

-- Alternating single-mode coefficients `(-1)^k/(k+1)` at
-- even mode-0 occupation `2k`, zero elsewhere.
open Classical in
noncomputable def esaWitnessFun (c : ℕ →₀ ℕ) : ℝ :=
  if (∀ i, i ≠ 0 → c i = 0) ∧ Even (c 0)
    then (-1 : ℝ) ^ (c 0 / 2) / ((c 0 / 2 : ℝ) + 1)
    else 0

theorem esaWitnessFun_eq_zero_of_not {c : ℕ →₀ ℕ}
    (h : ¬ ((∀ i, i ≠ 0 → c i = 0) ∧ Even (c 0))) :
    esaWitnessFun c = 0 :=
  if_neg h

theorem esaWitnessFun_ne_zero_imp {c : ℕ →₀ ℕ}
    (h : esaWitnessFun c ≠ 0) :
    (∀ i, i ≠ 0 → c i = 0) ∧ Even (c 0) := by
  by_contra hnot
  exact h (esaWitnessFun_eq_zero_of_not hnot)

theorem esaWitnessFun_single_even (k : ℕ) :
    esaWitnessFun (Finsupp.single 0 (2 * k))
      = (-1 : ℝ) ^ k / (k + 1) := by
  unfold esaWitnessFun
  rw [if_pos]
  · have hdiv : (2 * k) / 2 = k := by omega
    simp [hdiv]
  · constructor
    · intro i hi
      simp [Finsupp.single_eq_of_ne hi]
    · simp only [Finsupp.single_eq_same]
      exact ⟨k, by ring⟩

theorem lowerConfig_apply_ne {c : ℕ →₀ ℕ} {i : ℕ}
    (hi : i ≠ 0) : lowerConfig c i = c i := by
  simp [lowerConfig, Finsupp.sub_apply,
    Finsupp.single_eq_of_ne hi]

theorem raiseConfig_apply_ne {c : ℕ →₀ ℕ} {i : ℕ}
    (hi : i ≠ 0) : raiseConfig c i = c i := by
  simp [raiseConfig, Finsupp.add_apply,
    Finsupp.single_eq_of_ne hi]

theorem lowerConfig_single_zero (n : ℕ) :
    lowerConfig (Finsupp.single 0 n)
      = Finsupp.single 0 (n - 1) := by
  ext i
  by_cases hi : i = 0
  · subst hi
    simp [lowerConfig]
  · simp [lowerConfig_apply_ne hi, Finsupp.single_eq_of_ne hi]

theorem raiseConfig_single_zero (n : ℕ) :
    raiseConfig (Finsupp.single 0 n)
      = Finsupp.single 0 (n + 1) := by
  ext i
  by_cases hi : i = 0
  · subst hi
    simp [raiseConfig]
  · simp [raiseConfig_apply_ne hi, Finsupp.single_eq_of_ne hi]

theorem single_zero_even_injective :
    Function.Injective (fun k : ℕ => Finsupp.single 0 (2 * k)) := by
  intro a b hab
  have h0 := congrFun (congrArg DFunLike.coe hab) 0
  simp at h0
  omega

theorem memℓp_esaWitnessFun : Memℓp esaWitnessFun 2 := by
  apply memℓp_gen
  have hiff := Function.Injective.summable_iff
    single_zero_even_injective
    (f := fun c => ‖esaWitnessFun c‖ ^ (2 : ℝ≥0∞).toReal)
    (g := fun k : ℕ => Finsupp.single 0 (2 * k))
    (by
      intro c hc
      by_cases hne : esaWitnessFun c = 0
      · simp [hne]
      · exfalso
        obtain ⟨hother, heven⟩ := esaWitnessFun_ne_zero_imp hne
        obtain ⟨k, hk⟩ := heven
        apply hc
        refine ⟨k, ?_⟩
        ext i
        by_cases hi : i = 0
        · subst hi
          simp [hk]
          omega
        · simp [hother i hi, Finsupp.single_eq_of_ne hi])
  rw [← hiff]
  have hsum : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 := by
    have h := (summable_nat_add_iff 1).mpr
      ((Real.summable_one_div_nat_pow).mpr (by norm_num : 1 < 2))
    refine h.congr fun k => ?_
    push_cast
    ring_nf
  refine hsum.congr fun k => ?_
  simp only [Function.comp_apply, esaWitnessFun_single_even]
  rw [show ((2 : ℝ≥0∞).toReal) = 2 by simp, Real.rpow_two,
    Real.norm_eq_abs, sq_abs, div_pow]
  have hpow : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    simp
  simp [hpow, one_div]

/-- The kill witness vector. -/
noncomputable def esaWitnessVec : OccupationHilbert :=
  ⟨esaWitnessFun, memℓp_esaWitnessFun⟩

theorem esaWitnessVec_apply (c : ℕ →₀ ℕ) :
    esaWitnessVec c = esaWitnessFun c :=
  rfl

theorem esaWitnessVec_not_mem_fieldDomain :
    esaWitnessVec ∉ fieldDomain := by
  intro hmem
  have hsumm := (mem_fieldDomain_iff.mp hmem).summable (by simp)
  have hcomp := hsumm.comp_injective single_zero_even_injective
  have hterm : ∀ k : ℕ,
      ‖Real.sqrt (((Finsupp.single 0 (2 * k)) 0 : ℝ) + 1)
          * esaWitnessVec (Finsupp.single 0 (2 * k))‖
        ^ (2 : ℝ≥0∞).toReal
      = (2 * k + 1) / ((k : ℝ) + 1) ^ 2 := by
    intro k
    simp only [Finsupp.single_eq_same, esaWitnessVec_apply,
      esaWitnessFun_single_even]
    rw [show ((2 : ℝ≥0∞).toReal) = 2 by simp, Real.rpow_two,
      Real.norm_eq_abs, sq_abs, mul_pow, div_pow,
      Real.sq_sqrt (by positivity)]
    have hpow : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      simp
    rw [hpow]
    push_cast
    ring_nf
  have hbound : ∀ k : ℕ, 1 / ((k : ℝ) + 1)
      ≤ (2 * k + 1) / ((k : ℝ) + 1) ^ 2 := by
    intro k
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < k + 1),
      div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hsum1 : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) :=
    Summable.of_nonneg_of_le
      (fun k => by positivity)
      (fun k => by
        rw [Function.comp_apply, hterm k]
        exact hbound k)
      hcomp
  have hnot : ¬ Summable fun k : ℕ => 1 / ((k : ℝ) + 1) := by
    intro h
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff 1).mp
    refine h.congr fun k => ?_
    push_cast
    ring_nf
  exact hnot hsum1

theorem esaWitnessVec_not_mem_fieldSquareDomain :
    esaWitnessVec ∉ fieldSquareDomain :=
  fun h => esaWitnessVec_not_mem_fieldDomain
    (fieldSquareDomain_le_fieldDomain h)

theorem memℓp_fieldFormula_esaWitnessVec :
    Memℓp (fieldFormula esaWitnessVec) 2 := by
  apply memℓp_gen
  have hinj : Function.Injective
      (fun k : ℕ => Finsupp.single 0 (2 * k + 1)) := by
    intro a b hab
    have h0 := congrFun (congrArg DFunLike.coe hab) 0
    simp at h0
    omega
  have hiff := Function.Injective.summable_iff hinj
    (f := fun c => ‖fieldFormula esaWitnessVec c‖
      ^ (2 : ℝ≥0∞).toReal)
    (g := fun k : ℕ => Finsupp.single 0 (2 * k + 1))
    (by
      intro c hc
      have hzero : fieldFormula esaWitnessVec c = 0 := by
        by_cases hother : ∃ i, i ≠ 0 ∧ c i ≠ 0
        · obtain ⟨i, hi0, hi⟩ := hother
          have h1 : esaWitnessFun (lowerConfig c) = 0 :=
            esaWitnessFun_eq_zero_of_not (fun hcond =>
              hi (by
                have h := hcond.1 i hi0
                rwa [lowerConfig_apply_ne hi0] at h))
          have h2 : esaWitnessFun (raiseConfig c) = 0 :=
            esaWitnessFun_eq_zero_of_not (fun hcond =>
              hi (by
                have h := hcond.1 i hi0
                rwa [raiseConfig_apply_ne hi0] at h))
          simp [fieldFormula, creationFormula,
            annihilationFormula, esaWitnessVec_apply, h1, h2]
        · push_neg at hother
          by_cases heven : Even (c 0)
          · have h1 : esaWitnessFun (raiseConfig c) = 0 :=
              esaWitnessFun_eq_zero_of_not (fun hcond => by
                obtain ⟨a, ha⟩ := heven
                obtain ⟨b, hb⟩ := hcond.2
                rw [raiseConfig_zero_apply] at hb
                omega)
            by_cases hc0 : c 0 = 0
            · simp [fieldFormula, creationFormula,
                annihilationFormula, esaWitnessVec_apply, hc0, h1]
            · have h2 : esaWitnessFun (lowerConfig c) = 0 :=
                esaWitnessFun_eq_zero_of_not (fun hcond => by
                  obtain ⟨a, ha⟩ := heven
                  obtain ⟨b, hb⟩ := hcond.2
                  rw [lowerConfig_zero_apply] at hb
                  omega)
              simp [fieldFormula, creationFormula,
                annihilationFormula, esaWitnessVec_apply, hc0,
                h1, h2]
          · exfalso
            obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp heven
            apply hc
            refine ⟨k, ?_⟩
            ext i
            by_cases hi : i = 0
            · subst hi
              simp only [Finsupp.single_eq_same]
              omega
            · simp [hother i hi, Finsupp.single_eq_of_ne hi]
      simp [hzero])
  rw [← hiff]
  have hsum : Summable fun k : ℕ => 9 / ((k : ℝ) + 1) ^ 2 := by
    have h := (summable_nat_add_iff 1).mpr
      ((Real.summable_one_div_nat_pow).mpr (by norm_num : 1 < 2))
    have h9 := h.mul_left 9
    refine h9.congr fun k => ?_
    push_cast
    ring_nf
  refine Summable.of_nonneg_of_le
    (fun k => Real.rpow_nonneg (norm_nonneg _) _)
    (fun k => ?_) hsum
  simp only [Function.comp_apply]
  have hvalue : fieldFormula esaWitnessVec
        (Finsupp.single 0 (2 * k + 1))
      = (-1 : ℝ) ^ k * (Real.sqrt (2 * k + 1) / (k + 1)
          - Real.sqrt (2 * k + 2) / (k + 2)) := by
    unfold fieldFormula creationFormula annihilationFormula
    rw [lowerConfig_single_zero, raiseConfig_single_zero]
    have h1 : 2 * k + 1 - 1 = 2 * k := by omega
    have h2 : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
    rw [h1, h2]
    simp only [Finsupp.single_eq_same, esaWitnessVec_apply,
      esaWitnessFun_single_even]
    have hne : 2 * k + 1 ≠ 0 := by omega
    rw [if_neg hne]
    push_cast
    ring_nf
  rw [hvalue, show ((2 : ℝ≥0∞).toReal) = 2 by simp,
    Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow]
  have hpow : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    simp
  rw [hpow, one_mul]
  set a : ℝ := Real.sqrt (2 * k + 1) / (k + 1) with ha
  set b : ℝ := Real.sqrt (2 * k + 2) / (k + 2) with hb
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ha2 : a ^ 2 = (2 * k + 1) / ((k : ℝ) + 1) ^ 2 := by
    rw [ha, div_pow, Real.sq_sqrt (by positivity)]
  have hb2 : b ^ 2 = (2 * k + 2) / ((k : ℝ) + 2) ^ 2 := by
    rw [hb, div_pow, Real.sq_sqrt (by positivity)]
  have hab : (2 * k + 1) / (((k : ℝ) + 1) * (k + 2)) ≤ a * b := by
    rw [ha, hb, div_mul_div_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc (2 * (k : ℝ) + 1)
        = Real.sqrt ((2 * k + 1) ^ 2) := by
          rw [Real.sqrt_sq (by positivity)]
      _ ≤ Real.sqrt ((2 * k + 1) * (2 * k + 2)) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = Real.sqrt (2 * k + 1) * Real.sqrt (2 * k + 2) := by
          rw [Real.sqrt_mul (by positivity)]
  have hrational : a ^ 2 + b ^ 2
        - 2 * ((2 * k + 1) / (((k : ℝ) + 1) * (k + 2)))
      ≤ 9 / ((k : ℝ) + 1) ^ 2 := by
    rw [ha2, hb2]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k + 1) ^ 2)]
    field_simp
    nlinarith [sq_nonneg (k : ℝ), hk]
  nlinarith [hrational, hab]

theorem abs_sqrt_sub_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) :
    |Real.sqrt A - B| ≤ |A - B ^ 2| / B := by
  rw [le_div_iff₀ hB]
  calc |Real.sqrt A - B| * B
      ≤ |Real.sqrt A - B| * (Real.sqrt A + B) :=
        mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (Real.sqrt_nonneg A))
          (abs_nonneg _)
    _ = |A - B ^ 2| := by
        rw [← abs_of_nonneg
          (add_nonneg (Real.sqrt_nonneg A) hB.le), ← abs_mul]
        congr 1
        have h : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
        linear_combination h

theorem memℓp_fieldSquareFormula_esaWitnessVec :
    Memℓp (fieldSquareFormula esaWitnessVec) 2 := by
  apply memℓp_gen
  have hiff := Function.Injective.summable_iff
    single_zero_even_injective
    (f := fun c => ‖fieldSquareFormula esaWitnessVec c‖
      ^ (2 : ℝ≥0∞).toReal)
    (g := fun k : ℕ => Finsupp.single 0 (2 * k))
    (by
      intro c hc
      have hzero : fieldSquareFormula esaWitnessVec c = 0 := by
        by_cases hother : ∃ i, i ≠ 0 ∧ c i ≠ 0
        · obtain ⟨i, hi0, hi⟩ := hother
          have h1 : esaWitnessFun
                (lowerConfig (lowerConfig c)) = 0 :=
            esaWitnessFun_eq_zero_of_not (fun hcond =>
              hi (by
                have h := hcond.1 i hi0
                rwa [lowerConfig_apply_ne hi0,
                  lowerConfig_apply_ne hi0] at h))
          have h2 : esaWitnessFun c = 0 :=
            esaWitnessFun_eq_zero_of_not (fun hcond =>
              hi (hcond.1 i hi0))
          have h3 : esaWitnessFun
                (raiseConfig (raiseConfig c)) = 0 :=
            esaWitnessFun_eq_zero_of_not (fun hcond =>
              hi (by
                have h := hcond.1 i hi0
                rwa [raiseConfig_apply_ne hi0,
                  raiseConfig_apply_ne hi0] at h))
          simp [fieldSquareFormula, esaWitnessVec_apply,
            h1, h2, h3]
        · push_neg at hother
          by_cases heven : Even (c 0)
          · exfalso
            obtain ⟨k, hk⟩ := heven
            apply hc
            refine ⟨k, ?_⟩
            ext i
            by_cases hi : i = 0
            · subst hi
              simp only [Finsupp.single_eq_same]
              omega
            · simp [hother i hi, Finsupp.single_eq_of_ne hi]
          · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp heven
            have h1 : Real.sqrt ((c 0 : ℝ) * ((c 0 : ℝ) - 1))
                  * esaWitnessVec (lowerConfig (lowerConfig c))
                = 0 := by
              by_cases hc0 : c 0 = 1
              · simp [hc0]
              · have hw : esaWitnessFun
                    (lowerConfig (lowerConfig c)) = 0 :=
                  esaWitnessFun_eq_zero_of_not (fun hcond => by
                    obtain ⟨b, hb⟩ := hcond.2
                    rw [lowerConfig_zero_apply,
                      lowerConfig_zero_apply] at hb
                    omega)
                simp [esaWitnessVec_apply, hw]
            have h2 : esaWitnessFun c = 0 :=
              esaWitnessFun_eq_zero_of_not (fun hcond =>
                heven hcond.2)
            have h3 : esaWitnessFun
                  (raiseConfig (raiseConfig c)) = 0 :=
              esaWitnessFun_eq_zero_of_not (fun hcond => by
                obtain ⟨b, hb⟩ := hcond.2
                rw [raiseConfig_zero_apply,
                  raiseConfig_zero_apply] at hb
                omega)
            unfold fieldSquareFormula
            rw [h1]
            simp [esaWitnessVec_apply, h2, h3]
      simp [hzero])
  rw [← hiff]
  have hsum : Summable fun k : ℕ => 100 / ((k : ℝ) + 1) ^ 2 := by
    have h := (summable_nat_add_iff 1).mpr
      ((Real.summable_one_div_nat_pow).mpr (by norm_num : 1 < 2))
    have h100 := h.mul_left 100
    refine h100.congr fun k => ?_
    push_cast
    ring_nf
  refine Summable.of_nonneg_of_le
    (fun k => Real.rpow_nonneg (norm_nonneg _) _)
    (fun k => ?_) hsum
  simp only [Function.comp_apply]
  rw [show ((2 : ℝ≥0∞).toReal) = 2 by simp, Real.rpow_two,
    Real.norm_eq_abs, sq_abs]
  by_cases hk0 : k = 0
  · subst hk0
    have hvalue : fieldSquareFormula esaWitnessVec
          (Finsupp.single 0 (2 * 0))
        = 1 - Real.sqrt 2 / 2 := by
      unfold fieldSquareFormula
      rw [lowerConfig_single_zero, raiseConfig_single_zero,
        lowerConfig_single_zero, raiseConfig_single_zero]
      norm_num only [Nat.reduceMul, Nat.reduceAdd]
      have hw0 : esaWitnessFun 0 = 1 := by
        have h := esaWitnessFun_single_even 0
        simpa using h
      have hw2 : esaWitnessFun (Finsupp.single 0 2) = -1 / 2 := by
        have h := esaWitnessFun_single_even 1
        norm_num at h
        rw [h]
        norm_num
      simp [esaWitnessVec_apply, hw0, hw2]
      ring
    rw [hvalue]
    have hsqrt2 : Real.sqrt 2 ≤ 3 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hsqrt2sq : Real.sqrt 2 ^ 2 = 2 :=
      Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2, hsqrt2, hsqrt2sq]
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hvalue : fieldSquareFormula esaWitnessVec
          (Finsupp.single 0 (2 * k))
        = (-1 : ℝ) ^ k
          * (-(Real.sqrt (2 * (k : ℝ) * (2 * k - 1)) / k)
            + (4 * k + 1) / (k + 1)
            - Real.sqrt ((2 * (k : ℝ) + 1) * (2 * k + 2)) / (k + 2)) := by
      unfold fieldSquareFormula
      rw [lowerConfig_single_zero, raiseConfig_single_zero,
        lowerConfig_single_zero, raiseConfig_single_zero]
      have h1 : 2 * k - 1 - 1 = 2 * (k - 1) := by omega
      have h2 : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
      rw [h1, h2]
      simp only [Finsupp.single_eq_same, esaWitnessVec_apply,
        esaWitnessFun_single_even]
      have hcast1 : ((k - 1 : ℕ) : ℝ) + 1 = k := by
        rw [Nat.cast_sub hk1]
        simp
      have hpow1 : (-1 : ℝ) ^ (k - 1) = -(-1 : ℝ) ^ k := by
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        simp [pow_succ]
      rw [hcast1, hpow1, pow_succ]
      push_cast
      ring_nf
    rw [hvalue, mul_pow]
    have hpow : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      simp
    rw [hpow, one_mul]
    set X : ℝ := Real.sqrt (2 * (k : ℝ) * (2 * k - 1)) / k with hX
    set Y : ℝ := (4 * k + 1) / (k + 1) with hY
    set Z : ℝ := Real.sqrt ((2 * (k : ℝ) + 1) * (2 * k + 2)) / (k + 2)
      with hZ
    have hXbound : |X - 2| ≤ 2 / ((k : ℝ) + 1) := by
      have h1 : |Real.sqrt (2 * (k : ℝ) * (2 * k - 1)) - 2 * k| ≤ 1 := by
        calc |Real.sqrt (2 * (k : ℝ) * (2 * k - 1)) - 2 * k|
            ≤ |(2 * (k : ℝ) * (2 * k - 1)) - (2 * k) ^ 2|
              / (2 * k) :=
              abs_sqrt_sub_le (by nlinarith [hk]) (by linarith [hk])
          _ = 1 := by
              rw [show (2 * (k : ℝ) * (2 * k - 1)) - (2 * k) ^ 2
                  = -(2 * k) by ring, abs_neg,
                abs_of_nonneg (by positivity)]
              field_simp
      have h2 : |X - 2| ≤ 1 / k := by
        rw [hX, show Real.sqrt (2 * (k : ℝ) * (2 * k - 1)) / k - 2
            = (Real.sqrt (2 * (k : ℝ) * (2 * k - 1)) - 2 * k)
              / k by
            field_simp, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ k)]
        exact div_le_div_of_nonneg_right h1 (by positivity)
      refine h2.trans ?_
      rw [div_le_iff₀ (by linarith [hk] : (0:ℝ) < k),
        div_mul_eq_mul_div,
        le_div_iff₀ (by positivity : (0:ℝ) < k + 1)]
      nlinarith [hk]
    have hYbound : |Y - 4| ≤ 3 / ((k : ℝ) + 1) := by
      rw [hY, show (4 * (k : ℝ) + 1) / (k + 1) - 4
          = -3 / (k + 1) by field_simp; ring, abs_div,
        abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3),
        abs_of_nonneg (by positivity : (0:ℝ) ≤ k + 1)]
    have hZbound : |Z - 2| ≤ 5 / ((k : ℝ) + 1) := by
      have h1 : |Real.sqrt ((2 * (k : ℝ) + 1) * (2 * k + 2))
            - (2 * k + 4)| ≤ 5 := by
        calc |Real.sqrt ((2 * (k : ℝ) + 1) * (2 * k + 2))
              - (2 * k + 4)|
            ≤ |((2 * (k : ℝ) + 1) * (2 * k + 2))
                - (2 * k + 4) ^ 2| / (2 * k + 4) :=
              abs_sqrt_sub_le (by positivity) (by positivity)
          _ ≤ 5 := by
              rw [show ((2 * (k : ℝ) + 1) * (2 * k + 2))
                    - (2 * k + 4) ^ 2
                  = -(10 * k + 14) by ring, abs_neg,
                abs_of_nonneg (by positivity),
                div_le_iff₀ (by positivity : (0:ℝ) < 2 * k + 4)]
              nlinarith
      have h2 : |Z - 2| ≤ 5 / ((k : ℝ) + 2) := by
        rw [hZ, show Real.sqrt ((2 * (k : ℝ) + 1) * (2 * k + 2))
              / (k + 2) - 2
            = (Real.sqrt ((2 * (k : ℝ) + 1) * (2 * k + 2))
              - (2 * k + 4)) / (k + 2) by
            field_simp
            ring, abs_div,
          abs_of_nonneg (by positivity : (0:ℝ) ≤ k + 2)]
        exact div_le_div_of_nonneg_right h1 (by positivity)
      refine h2.trans ?_
      apply div_le_div_of_nonneg_left (by norm_num)
        (by positivity)
      linarith
    have habs : |-X + Y - Z| ≤ 10 / ((k : ℝ) + 1) := by
      have heq : -X + Y - Z = (Y - 4) - (X - 2) - (Z - 2) := by
        ring
      rw [heq]
      calc |(Y - 4) - (X - 2) - (Z - 2)|
          ≤ |Y - 4| + |X - 2| + |Z - 2| := by
            have h := abs_add_le ((Y - 4) + -(X - 2)) (-(Z - 2))
            have h' := abs_add_le (Y - 4) (-(X - 2))
            simp only [abs_neg] at h h'
            have heq2 : (Y - 4) - (X - 2) - (Z - 2)
                = ((Y - 4) + -(X - 2)) + -(Z - 2) := by ring
            rw [heq2]
            linarith [h, h']
        _ ≤ 3 / ((k : ℝ) + 1) + 2 / ((k : ℝ) + 1)
            + 5 / ((k : ℝ) + 1) :=
            add_le_add (add_le_add hYbound hXbound) hZbound
        _ = 10 / ((k : ℝ) + 1) := by
            field_simp
            ring
    calc (-X + Y - Z) ^ 2
        ≤ (10 / ((k : ℝ) + 1)) ^ 2 := by
          rw [sq_le_sq]
          calc |-X + Y - Z| ≤ 10 / ((k : ℝ) + 1) := habs
            _ ≤ |10 / ((k : ℝ) + 1)| := le_abs_self _
      _ = 100 / ((k : ℝ) + 1) ^ 2 := by
          rw [div_pow]
          norm_num

theorem esaWitnessVec_mem_field_adjoint_domain :
    esaWitnessVec ∈ fieldOperator†.domain :=
  mem_field_adjoint_domain_iff.mpr
    memℓp_fieldFormula_esaWitnessVec

theorem esaWitnessVec_mem_fieldSquare_adjoint_domain :
    esaWitnessVec ∈ fieldSquareOperator†.domain :=
  mem_fieldSquare_adjoint_domain_iff.mpr
    memℓp_fieldSquareFormula_esaWitnessVec

/-- Kill: the `φ` weighted domain is a proper subset of
the maximal (adjoint) domain. -/
theorem fieldDomain_lt_adjoint_domain :
    fieldDomain < fieldOperator†.domain :=
  lt_of_le_of_ne
    (fieldOperator_isFormalAdjoint.le_adjoint
      fieldDomain_dense).1
    (fun h => esaWitnessVec_not_mem_fieldDomain
      (h ▸ esaWitnessVec_mem_field_adjoint_domain))

/-- Kill: the `φ²` weighted domain is a proper subset of
the maximal (adjoint) domain. -/
theorem fieldSquareDomain_lt_adjoint_domain :
    fieldSquareDomain < fieldSquareOperator†.domain :=
  lt_of_le_of_ne
    (fieldSquareOperator_isFormalAdjoint.le_adjoint
      fieldSquareDomain_dense).1
    (fun h => esaWitnessVec_not_mem_fieldSquareDomain
      (h ▸ esaWitnessVec_mem_fieldSquare_adjoint_domain))

/-- Kill: `φ` on its weighted domain is not self-adjoint
(essential self-adjointness is the correct statement). -/
theorem fieldOperator_not_isSelfAdjoint :
    ¬ IsSelfAdjoint fieldOperator := by
  intro h
  have heq := LinearPMap.isSelfAdjoint_def.mp h
  apply esaWitnessVec_not_mem_fieldDomain
  have hmem : esaWitnessVec ∈ fieldOperator.domain := by
    rw [← heq]
    exact esaWitnessVec_mem_field_adjoint_domain
  exact hmem

/-- Kill: `φ` on its weighted domain is not closed. -/
theorem fieldOperator_not_isClosed :
    ¬ fieldOperator.IsClosed := by
  intro h
  have heq : fieldOperator = fieldOperator† :=
    (closed_closure_eq h).symm.trans
      fieldOperator_closure_eq_adjoint
  apply esaWitnessVec_not_mem_fieldDomain
  have hmem : esaWitnessVec ∈ fieldOperator.domain := by
    rw [heq]
    exact esaWitnessVec_mem_field_adjoint_domain
  exact hmem

/-- Kill: `φ²` on its weighted domain is not self-adjoint. -/
theorem fieldSquareOperator_not_isSelfAdjoint :
    ¬ IsSelfAdjoint fieldSquareOperator := by
  intro h
  have heq := LinearPMap.isSelfAdjoint_def.mp h
  apply esaWitnessVec_not_mem_fieldSquareDomain
  have hmem : esaWitnessVec ∈ fieldSquareOperator.domain := by
    rw [← heq]
    exact esaWitnessVec_mem_fieldSquare_adjoint_domain
  exact hmem

/-- Kill: `φ²` on its weighted domain is not closed. -/
theorem fieldSquareOperator_not_isClosed :
    ¬ fieldSquareOperator.IsClosed := by
  intro h
  have heq : fieldSquareOperator = fieldSquareOperator† :=
    (closed_closure_eq h).symm.trans
      fieldSquareOperator_closure_eq_adjoint
  apply esaWitnessVec_not_mem_fieldSquareDomain
  have hmem : esaWitnessVec ∈ fieldSquareOperator.domain := by
    rw [heq]
    exact esaWitnessVec_mem_fieldSquare_adjoint_domain
  exact hmem

theorem esaWitnessVec_mem_fieldHamiltonian_zero_adjoint_domain :
    esaWitnessVec
      ∈ (fieldHamiltonian (fun _ => 0) 0 1)†.domain := by
  rw [mem_fieldHamiltonian_adjoint_domain_iff]
  have hfun : formalFieldHamiltonian (fun _ => 0) 0 1
        esaWitnessVec
      = fieldSquareFormula esaWitnessVec := by
    funext c
    unfold formalFieldHamiltonian interactingHamiltonianEnergy
      occupationEnergy
    simp
  rw [hfun]
  exact memℓp_fieldSquareFormula_esaWitnessVec

theorem esaWitnessVec_not_mem_fieldHamiltonian_zero_domain :
    esaWitnessVec ∉ (fieldHamiltonian (fun _ => 0) 0 1).domain := by
  intro hmem
  exact esaWitnessVec_not_mem_fieldSquareDomain hmem.2

/-- Kill: the total Hamiltonian at zero parameters is not
self-adjoint on its stated domain in general. -/
theorem fieldHamiltonian_zero_not_isSelfAdjoint :
    ¬ IsSelfAdjoint (fieldHamiltonian (fun _ => 0) 0 1) := by
  intro h
  have heq := LinearPMap.isSelfAdjoint_def.mp h
  apply esaWitnessVec_not_mem_fieldHamiltonian_zero_domain
  rw [← heq]
  exact esaWitnessVec_mem_fieldHamiltonian_zero_adjoint_domain

/-- Kill: the total Hamiltonian at zero parameters is not
closed on its stated domain in general. -/
theorem fieldHamiltonian_zero_not_isClosed :
    ¬ (fieldHamiltonian (fun _ => 0) 0 1).IsClosed := by
  intro h
  have heq : fieldHamiltonian (fun _ => 0) 0 1
      = (fieldHamiltonian (fun _ => 0) 0 1)† :=
    (closed_closure_eq h).symm.trans
      (fieldHamiltonian_closure_eq_adjoint _ _ _)
  apply esaWitnessVec_not_mem_fieldHamiltonian_zero_domain
  rw [heq]
  exact esaWitnessVec_mem_fieldHamiltonian_zero_adjoint_domain

/-! ## Operator relative bound and self-adjointness for
repulsive coupling -/

theorem mem_diagonalDomain_mode_add_two
    (x : fieldSquareDomain) :
    x.1 ∈ diagonalDomain (fun c => (c 0 : ℝ) + 2) := by
  rw [mem_diagonalDomain_iff]
  refine memℓp_of_abs_le
    ((mem_fieldSquareDomain_iff.mp x.2).const_mul 2) fun c => ?_
  have hn : (0 : ℝ) ≤ c 0 := Nat.cast_nonneg _
  simp only [Pi.mul_apply]
  rw [abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (by linarith : (0:ℝ) ≤ (c 0 : ℝ) + 2),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    abs_of_nonneg (by linarith : (0:ℝ) ≤ (c 0 : ℝ) + 1)]
  calc ((c 0 : ℝ) + 2) * |x.1 c|
      ≤ (2 * ((c 0 : ℝ) + 1)) * |x.1 c| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ = 2 * (((c 0 : ℝ) + 1) * |x.1 c|) := by ring

theorem norm_le_of_sq_le {a b : ℝ} (h : a ^ 2 ≤ b ^ 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : a ≤ b := by
  have h' := abs_le_of_sq_le_sq h hb
  rwa [abs_of_nonneg ha] at h'

theorem memℓp_fieldSquare_lower_term (x : fieldSquareDomain) :
    Memℓp (fun c =>
      Real.sqrt ((c 0 : ℝ) * ((c 0 : ℝ) - 1))
        * x.1 (lowerConfig (lowerConfig c))) 2 := by
  have hweighted_mem : Memℓp (fun c => ((c 0 : ℝ) + 2) * x.1 c)
      2 := mem_diagonalDomain_mode_add_two x
  refine memℓp_raiseConfig_supported
    (f := fun d => Real.sqrt (((d 0 : ℝ) + 1) * (d 0 : ℝ))
      * x.1 (lowerConfig d)) ?_
    (fun c hc => by simp [hc]) (fun d => ?_)
  · refine memℓp_raiseConfig_supported
      (f := fun e => Real.sqrt (((e 0 : ℝ) + 2) * ((e 0 : ℝ) + 1))
        * x.1 e) ?_
      (fun d hd => by simp [hd]) (fun e => ?_)
    · refine memℓp_of_abs_le hweighted_mem fun e => ?_
      have hn : (0 : ℝ) ≤ e 0 := Nat.cast_nonneg _
      rw [abs_mul, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (by linarith : (0:ℝ) ≤ (e 0 : ℝ) + 2)]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    · simp only [raiseConfig_zero_apply, lowerConfig_raiseConfig]
      congr 2
      push_cast
      ring
  · simp only [raiseConfig_zero_apply, lowerConfig_raiseConfig]
    congr 2
    push_cast
    ring

theorem memℓp_fieldSquare_diag_term (x : fieldSquareDomain) :
    Memℓp (fun c => (2 * (c 0 : ℝ) + 1) * x.1 c) 2 := by
  refine memℓp_of_abs_le
    ((mem_fieldSquareDomain_iff.mp x.2).const_mul 2) fun c => ?_
  have hn : (0 : ℝ) ≤ c 0 := Nat.cast_nonneg _
  simp only [Pi.mul_apply]
  rw [abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 * (c 0 : ℝ) + 1),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    abs_of_nonneg (by linarith : (0:ℝ) ≤ (c 0 : ℝ) + 1)]
  calc (2 * (c 0 : ℝ) + 1) * |x.1 c|
      ≤ (2 * ((c 0 : ℝ) + 1)) * |x.1 c| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ = 2 * (((c 0 : ℝ) + 1) * |x.1 c|) := by ring

theorem memℓp_fieldSquare_raise_term (x : fieldSquareDomain) :
    Memℓp (fun c =>
      Real.sqrt (((c 0 : ℝ) + 1) * ((c 0 : ℝ) + 2))
        * x.1 (raiseConfig (raiseConfig c))) 2 := by
  have hweighted_mem : Memℓp (fun c => ((c 0 : ℝ) + 2) * x.1 c)
      2 := mem_diagonalDomain_mode_add_two x
  refine memℓp_of_abs_le
    (memℓp_comp_injective hweighted_mem
      (raiseConfig_injective.comp raiseConfig_injective))
    fun c => ?_
  have hn : (0 : ℝ) ≤ c 0 := Nat.cast_nonneg _
  simp only [Function.comp_apply, raiseConfig_zero_apply]
  rw [abs_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (by push_cast; linarith :
      (0:ℝ) ≤ ((c 0 + 1 + 1 : ℕ) : ℝ) + 2)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [Real.sqrt_le_left (by push_cast; linarith)]
  push_cast
  nlinarith

/-- The lowering term of `φ²`. -/
noncomputable def fieldSquareLowerTerm (x : fieldSquareDomain) :
    OccupationHilbert :=
  ⟨fun c => Real.sqrt ((c 0 : ℝ) * ((c 0 : ℝ) - 1))
      * x.1 (lowerConfig (lowerConfig c)),
    memℓp_fieldSquare_lower_term x⟩

/-- The diagonal term of `φ²`. -/
def fieldSquareDiagTerm (x : fieldSquareDomain) :
    OccupationHilbert :=
  ⟨fun c => (2 * (c 0 : ℝ) + 1) * x.1 c,
    memℓp_fieldSquare_diag_term x⟩

/-- The raising term of `φ²`. -/
noncomputable def fieldSquareRaiseTerm (x : fieldSquareDomain) :
    OccupationHilbert :=
  ⟨fun c => Real.sqrt (((c 0 : ℝ) + 1) * ((c 0 : ℝ) + 2))
      * x.1 (raiseConfig (raiseConfig c)),
    memℓp_fieldSquare_raise_term x⟩

/-- The mode-0 number operator shifted by two. -/
noncomputable def weightedModeOperator :
    OccupationHilbert →ₗ.[ℝ] OccupationHilbert :=
  diagonalOperator (fun c => (c 0 : ℝ) + 2)

theorem mem_weightedModeOperator_domain
    (x : fieldSquareDomain) :
    x.1 ∈ weightedModeOperator.domain :=
  mem_diagonalDomain_mode_add_two x

theorem weightedModeOperator_apply_apply
    (x : fieldSquareDomain) (c : ℕ →₀ ℕ) :
    weightedModeOperator
        ⟨x.1, mem_weightedModeOperator_domain x⟩ c
      = ((c 0 : ℝ) + 2) * x.1 c :=
  diagonalOperator_apply_apply _ _ c

theorem weighted_mode_sq_tsum (x : fieldSquareDomain) :
    ‖weightedModeOperator ⟨x.1, mem_weightedModeOperator_domain x⟩‖ ^ 2
      = ∑' c, ((c 0 : ℝ) + 2) ^ 2 * (x.1 c) ^ 2 := by
  rw [diagHilbert_norm_sq_eq_tsum]
  apply tsum_congr
  intro c
  rw [weightedModeOperator_apply_apply]
  ring

theorem summable_weighted_mode_sq (x : fieldSquareDomain) :
    Summable fun c => ((c 0 : ℝ) + 2) ^ 2 * (x.1 c) ^ 2 := by
  have h := diagHilbert_summable_sq
    (weightedModeOperator ⟨x.1, mem_weightedModeOperator_domain x⟩)
  refine h.congr fun c => ?_
  rw [weightedModeOperator_apply_apply]
  ring

theorem fieldSquareLowerTerm_norm_le (x : fieldSquareDomain) :
    ‖fieldSquareLowerTerm x‖
      ≤ ‖weightedModeOperator ⟨x.1, mem_weightedModeOperator_domain x⟩‖ := by
  apply norm_le_of_sq_le _ (norm_nonneg _) (norm_nonneg _)
  have htsum : ‖fieldSquareLowerTerm x‖ ^ 2
      = ∑' c, ((c 0 : ℝ) + 2) * ((c 0 : ℝ) + 1)
          * (x.1 c) ^ 2 := by
    rw [diagHilbert_norm_sq_eq_tsum]
    have hterm : ∀ c, (fieldSquareLowerTerm x c) ^ 2
        = (c 0 : ℝ) * ((c 0 : ℝ) - 1)
          * (x.1 (lowerConfig (lowerConfig c))) ^ 2 := by
      intro c
      have hn : (0 : ℝ) ≤ c 0 := Nat.cast_nonneg _
      show (Real.sqrt ((c 0 : ℝ) * ((c 0 : ℝ) - 1))
          * x.1 (lowerConfig (lowerConfig c))) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt (by
        by_cases hc : c 0 = 0
        · simp [hc]
        · have h1 : (1 : ℝ) ≤ c 0 := by
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc
          nlinarith)]
    rw [tsum_congr hterm,
      tsum_raiseConfig_supported
        (t := fun c => (c 0 : ℝ) * ((c 0 : ℝ) - 1)
          * (x.1 (lowerConfig (lowerConfig c))) ^ 2)
        (fun c hc => by simp [hc]),
      tsum_raiseConfig_supported
        (t := fun d => ((raiseConfig d) 0 : ℝ)
          * (((raiseConfig d) 0 : ℝ) - 1)
          * (x.1 (lowerConfig (lowerConfig
              (raiseConfig d)))) ^ 2)
        (fun d hd => by
          simp [hd, raiseConfig_zero_apply])]
    apply tsum_congr
    intro e
    simp only [raiseConfig_zero_apply, lowerConfig_raiseConfig]
    push_cast
    ring
  rw [htsum, weighted_mode_sq_tsum]
  have hpoint : ∀ c, ((c 0 : ℝ) + 2) * ((c 0 : ℝ) + 1)
        * (x.1 c) ^ 2
      ≤ ((c 0 : ℝ) + 2) ^ 2 * (x.1 c) ^ 2 := by
    intro c
    have hn : (0 : ℝ) ≤ c 0 := Nat.cast_nonneg _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith
  exact Summable.tsum_le_tsum hpoint
    (Summable.of_nonneg_of_le
      (fun c => by
        have hn : (0 : ℝ) ≤ c 0 := Nat.cast_nonneg _
        positivity)
      hpoint (summable_weighted_mode_sq x))
    (summable_weighted_mode_sq x)

theorem fieldSquareDiagTerm_norm_le (x : fieldSquareDomain) :
    ‖fieldSquareDiagTerm x‖
      ≤ 2 * ‖weightedModeOperator ⟨x.1, mem_weightedModeOperator_domain x⟩‖ := by
  apply norm_le_of_sq_le _ (norm_nonneg _)
    (mul_nonneg (by norm_num) (norm_nonneg _))
  have hpoint : ∀ c, (2 * (c 0 : ℝ) + 1) ^ 2 * (x.1 c) ^ 2
      ≤ 4 * (((c 0 : ℝ) + 2) ^ 2 * (x.1 c) ^ 2) := by
    intro c
    have hn : (0 : ℝ) ≤ c 0 := Nat.cast_nonneg _
    have hcoef : (2 * (c 0 : ℝ) + 1) ^ 2
        ≤ 4 * ((c 0 : ℝ) + 2) ^ 2 := by nlinarith
    calc (2 * (c 0 : ℝ) + 1) ^ 2 * (x.1 c) ^ 2
        ≤ (4 * ((c 0 : ℝ) + 2) ^ 2) * (x.1 c) ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
      _ = 4 * (((c 0 : ℝ) + 2) ^ 2 * (x.1 c) ^ 2) := by ring
  calc ‖fieldSquareDiagTerm x‖ ^ 2
      = ∑' c, (2 * (c 0 : ℝ) + 1) ^ 2 * (x.1 c) ^ 2 := by
        rw [diagHilbert_norm_sq_eq_tsum]
        apply tsum_congr
        intro c
        show ((2 * (c 0 : ℝ) + 1) * x.1 c) ^ 2 = _
        ring
    _ ≤ ∑' c, 4 * (((c 0 : ℝ) + 2) ^ 2 * (x.1 c) ^ 2) :=
        Summable.tsum_le_tsum hpoint
          (Summable.of_nonneg_of_le
            (fun c => by positivity) hpoint
            ((summable_weighted_mode_sq x).mul_left 4))
          ((summable_weighted_mode_sq x).mul_left 4)
    _ = (2 * ‖weightedModeOperator ⟨x.1, mem_weightedModeOperator_domain x⟩‖) ^ 2 := by
        rw [tsum_mul_left, ← weighted_mode_sq_tsum]
        ring

theorem fieldSquareRaiseTerm_norm_le (x : fieldSquareDomain) :
    ‖fieldSquareRaiseTerm x‖
      ≤ ‖weightedModeOperator ⟨x.1, mem_weightedModeOperator_domain x⟩‖ := by
  apply norm_le_of_sq_le _ (norm_nonneg _) (norm_nonneg _)
  have hsummH : Summable fun d =>
      (d 0 : ℝ) * ((d 0 : ℝ) - 1) * (x.1 d) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun d => ?_)
      (fun d => ?_) (summable_weighted_mode_sq x)
    · have hn : (0 : ℝ) ≤ d 0 := Nat.cast_nonneg _
      by_cases hd : d 0 = 0
      · simp [hd]
      · have h1 : (1 : ℝ) ≤ d 0 := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
        positivity
    · have hn : (0 : ℝ) ≤ d 0 := Nat.cast_nonneg _
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith
  calc ‖fieldSquareRaiseTerm x‖ ^ 2
      = ∑' c, ((c 0 : ℝ) + 1) * ((c 0 : ℝ) + 2)
          * (x.1 (raiseConfig (raiseConfig c))) ^ 2 := by
        rw [diagHilbert_norm_sq_eq_tsum]
        apply tsum_congr
        intro c
        have hn : (0 : ℝ) ≤ c 0 := Nat.cast_nonneg _
        show (Real.sqrt (((c 0 : ℝ) + 1) * ((c 0 : ℝ) + 2))
            * x.1 (raiseConfig (raiseConfig c))) ^ 2 = _
        rw [mul_pow, Real.sq_sqrt (by positivity)]
    _ ≤ ∑' d, (d 0 : ℝ) * ((d 0 : ℝ) - 1) * (x.1 d) ^ 2 := by
        have hnn : ∀ d, 0 ≤ (d 0 : ℝ) * ((d 0 : ℝ) - 1)
            * (x.1 d) ^ 2 := by
          intro d
          have hn : (0 : ℝ) ≤ d 0 := Nat.cast_nonneg _
          by_cases hd : d 0 = 0
          · simp [hd]
          · have h1 : (1 : ℝ) ≤ d 0 := by
              exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
            positivity
        have h := tsum_comp_le_tsum_of_inj hsummH hnn
          (raiseConfig_injective.comp raiseConfig_injective)
        refine (tsum_congr fun c => ?_).le.trans h
        simp only [Function.comp_apply, raiseConfig_zero_apply]
        push_cast
        ring
    _ ≤ ∑' c, ((c 0 : ℝ) + 2) ^ 2 * (x.1 c) ^ 2 :=
        Summable.tsum_le_tsum
          (fun d => by
            have hn : (0 : ℝ) ≤ d 0 := Nat.cast_nonneg _
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            nlinarith) hsummH (summable_weighted_mode_sq x)
    _ = ‖weightedModeOperator ⟨x.1, mem_weightedModeOperator_domain x⟩‖ ^ 2 :=
        (weighted_mode_sq_tsum x).symm

/-- `φ²` is bounded by four times the mode-0 number
operator `n₀ + 2` on its weighted domain. -/
theorem fieldSquareOperator_norm_le (x : fieldSquareDomain) :
    ‖fieldSquareOperator x‖
      ≤ 4 * ‖weightedModeOperator ⟨x.1, mem_weightedModeOperator_domain x⟩‖ := by
  have hdecomp : fieldSquareOperator x
      = fieldSquareLowerTerm x + fieldSquareDiagTerm x
        + fieldSquareRaiseTerm x := by
    ext c
    simp only [fieldSquareOperator_apply_apply, lp.coeFn_add,
      Pi.add_apply, fieldSquareLowerTerm, fieldSquareDiagTerm,
      fieldSquareRaiseTerm]
    unfold fieldSquareFormula
    ring
  rw [hdecomp]
  calc ‖fieldSquareLowerTerm x + fieldSquareDiagTerm x
        + fieldSquareRaiseTerm x‖
      ≤ ‖fieldSquareLowerTerm x‖ + ‖fieldSquareDiagTerm x‖
          + ‖fieldSquareRaiseTerm x‖ := by
        refine (norm_add_le _ _).trans ?_
        have h := norm_add_le (fieldSquareLowerTerm x)
          (fieldSquareDiagTerm x)
        linarith
    _ ≤ ‖weightedModeOperator ⟨x.1, mem_weightedModeOperator_domain x⟩‖
          + 2 * ‖weightedModeOperator ⟨x.1, mem_weightedModeOperator_domain x⟩‖
          + ‖weightedModeOperator ⟨x.1, mem_weightedModeOperator_domain x⟩‖ := by
        linarith [fieldSquareLowerTerm_norm_le x,
          fieldSquareDiagTerm_norm_le x,
          fieldSquareRaiseTerm_norm_le x]
    _ = 4 * ‖weightedModeOperator ⟨x.1, mem_weightedModeOperator_domain x⟩‖ := by ring

/-- Pointwise domination of `n₀ + 2` by the interacting
energy, for repulsive coupling. -/
theorem mode_add_two_le_energy {ω : ℕ → ℝ} {lam : ℝ}
    (hω : ∀ i, 0 ≤ ω i) (hlam : 0 < lam)
    {ε : ℝ} (hε : 0 < ε) (c : ℕ →₀ ℕ) :
    (c 0 : ℝ) + 2
      ≤ ε * interactingHamiltonianEnergy ω lam c
        + (4 + 4 / (ε * lam)) := by
  have hE_nonneg : 0 ≤ interactingHamiltonianEnergy ω lam c :=
    interactingHamiltonianEnergy_nonneg hω hlam.le c
  have hE_ge : lam * ((c 0 : ℝ) * ((c 0 : ℝ) - 1) / 2)
      ≤ interactingHamiltonianEnergy ω lam c :=
    interactingHamiltonianEnergy_ge_mode_zero hω hlam.le c
  have hn : (0 : ℝ) ≤ c 0 := Nat.cast_nonneg _
  by_cases hsmall : (c 0 : ℝ) ≤ 4 / (ε * lam) + 2
  · have hεE : 0 ≤ ε * interactingHamiltonianEnergy ω lam c :=
      mul_nonneg hε.le hE_nonneg
    linarith
  · push_neg at hsmall
    have hprod : 4 < ((c 0 : ℝ) - 2) * (ε * lam) := by
      have h := (div_lt_iff₀ (mul_pos hε hlam)).mp
        (show 4 / (ε * lam) < (c 0 : ℝ) - 2 by linarith)
      linarith [h]
    have hcoef : 2 ≤ ε * lam * ((c 0 : ℝ) - 1) / 2 := by
      nlinarith [hprod, mul_pos hε hlam]
    have hn2 : (2 : ℝ) ≤ c 0 := by
      have hdiv : 0 < 4 / (ε * lam) :=
        div_pos (by norm_num) (mul_pos hε hlam)
      linarith
    have hterm : (c 0 : ℝ) + 2
        ≤ ε * (lam * ((c 0 : ℝ) * ((c 0 : ℝ) - 1) / 2)) := by
      have h1 : (c 0 : ℝ) * 2
          ≤ (c 0 : ℝ) * (ε * lam * ((c 0 : ℝ) - 1) / 2) :=
        mul_le_mul_of_nonneg_left hcoef hn
      nlinarith [h1]
    have hεE : ε * (lam * ((c 0 : ℝ) * ((c 0 : ℝ) - 1) / 2))
        ≤ ε * interactingHamiltonianEnergy ω lam c :=
      mul_le_mul_of_nonneg_left hE_ge hε.le
    have hdiv : 0 < 4 / (ε * lam) :=
      div_pos (by norm_num) (mul_pos hε hlam)
    linarith

theorem interactingHamiltonian_apply_apply (ω : ℕ → ℝ)
    (lam : ℝ) (x : (interactingHamiltonian ω lam).domain)
    (c : ℕ →₀ ℕ) :
    interactingHamiltonian ω lam x c
      = interactingHamiltonianEnergy ω lam c * x.1 c :=
  diagonalOperator_apply_apply _ _ c

/-- The weighted mode operator is `H_int`-bounded with
arbitrarily small relative bound, for repulsive coupling. -/
theorem weightedModeOperator_norm_le {ω : ℕ → ℝ} {lam : ℝ}
    (hω : ∀ i, 0 ≤ ω i) (hlam : 0 < lam)
    {ε : ℝ} (hε : 0 < ε)
    (x : (interactingHamiltonian ω lam).domain) :
    ‖weightedModeOperator
        ⟨x.1, mem_weightedModeOperator_domain
          ⟨x.1, interacting_domain_le_fieldSquareDomain
            hω hlam x.2⟩⟩‖
      ≤ Real.sqrt 2 * ε * ‖interactingHamiltonian ω lam x‖
        + Real.sqrt 2 * (4 + 4 / (ε * lam)) * ‖x.1‖ := by
  set C : ℝ := 4 + 4 / (ε * lam) with hC
  have hC_nonneg : 0 ≤ C := by
    rw [hC]
    have hdiv : 0 < 4 / (ε * lam) :=
      div_pos (by norm_num) (mul_pos hε hlam)
    linarith
  have hpoint : ∀ c, ((c 0 : ℝ) + 2) ^ 2 * (x.1 c) ^ 2
      ≤ 2 * ε ^ 2
          * (interactingHamiltonianEnergy ω lam c * x.1 c) ^ 2
        + 2 * C ^ 2 * (x.1 c) ^ 2 := by
    intro c
    have hn : (0 : ℝ) ≤ c 0 := Nat.cast_nonneg _
    have hdom := mode_add_two_le_energy hω hlam hε c
    have hE_nonneg : 0 ≤ interactingHamiltonianEnergy ω lam c :=
      interactingHamiltonianEnergy_nonneg hω hlam.le c
    have hsq : ((c 0 : ℝ) + 2) ^ 2
        ≤ (ε * interactingHamiltonianEnergy ω lam c + C) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hdom 2
    have hquad : (ε * interactingHamiltonianEnergy ω lam c
          + C) ^ 2
        ≤ 2 * (ε * interactingHamiltonianEnergy ω lam c) ^ 2
          + 2 * C ^ 2 := by
      nlinarith [sq_nonneg
        (ε * interactingHamiltonianEnergy ω lam c - C)]
    calc ((c 0 : ℝ) + 2) ^ 2 * (x.1 c) ^ 2
        ≤ (2 * (ε * interactingHamiltonianEnergy ω lam c) ^ 2
            + 2 * C ^ 2) * (x.1 c) ^ 2 :=
          mul_le_mul_of_nonneg_right (hsq.trans hquad)
            (sq_nonneg _)
      _ = 2 * ε ^ 2
            * (interactingHamiltonianEnergy ω lam c * x.1 c) ^ 2
          + 2 * C ^ 2 * (x.1 c) ^ 2 := by ring
  have hsummH : Summable fun c =>
      (interactingHamiltonianEnergy ω lam c * x.1 c) ^ 2 := by
    have h := diagHilbert_summable_sq
      (interactingHamiltonian ω lam x)
    refine h.congr fun c => ?_
    rw [interactingHamiltonian_apply_apply]
  have hsummX : Summable fun c => (x.1 c) ^ 2 :=
    diagHilbert_summable_sq x.1
  have hsummR : Summable fun c =>
      2 * ε ^ 2
          * (interactingHamiltonianEnergy ω lam c * x.1 c) ^ 2
        + 2 * C ^ 2 * (x.1 c) ^ 2 :=
    (hsummH.mul_left _).add (hsummX.mul_left _)
  have hnorm_sq : ‖weightedModeOperator
        ⟨x.1, mem_weightedModeOperator_domain
          ⟨x.1, interacting_domain_le_fieldSquareDomain
            hω hlam x.2⟩⟩‖ ^ 2
      ≤ 2 * ε ^ 2 * ‖interactingHamiltonian ω lam x‖ ^ 2
        + 2 * C ^ 2 * ‖x.1‖ ^ 2 := by
    calc ‖weightedModeOperator
          ⟨x.1, mem_weightedModeOperator_domain
            ⟨x.1, interacting_domain_le_fieldSquareDomain
              hω hlam x.2⟩⟩‖ ^ 2
        = ∑' c, ((c 0 : ℝ) + 2) ^ 2 * (x.1 c) ^ 2 :=
          weighted_mode_sq_tsum
            ⟨x.1, interacting_domain_le_fieldSquareDomain
              hω hlam x.2⟩
      _ ≤ ∑' c, (2 * ε ^ 2
            * (interactingHamiltonianEnergy ω lam c
                * x.1 c) ^ 2
          + 2 * C ^ 2 * (x.1 c) ^ 2) :=
          Summable.tsum_le_tsum hpoint
            (Summable.of_nonneg_of_le
              (fun c => by positivity) hpoint hsummR) hsummR
      _ = 2 * ε ^ 2 * ‖interactingHamiltonian ω lam x‖ ^ 2
            + 2 * C ^ 2 * ‖x.1‖ ^ 2 := by
          have hHtsum : ∑' c,
                (interactingHamiltonianEnergy ω lam c
                  * x.1 c) ^ 2
              = ‖interactingHamiltonian ω lam x‖ ^ 2 := by
            rw [diagHilbert_norm_sq_eq_tsum]
            apply tsum_congr
            intro c
            rw [interactingHamiltonian_apply_apply]
          have hXtsum : ∑' c, (x.1 c) ^ 2 = ‖x.1‖ ^ 2 :=
            (diagHilbert_norm_sq_eq_tsum x.1).symm
          rw [Summable.tsum_add (hsummH.mul_left _)
              (hsummX.mul_left _),
            tsum_mul_left, tsum_mul_left, hHtsum, hXtsum]
  refine norm_le_of_sq_le ?hsq (norm_nonneg _) ?hb
  case hsq =>
    have hsqrt : (Real.sqrt 2) ^ 2 = 2 :=
      Real.sq_sqrt (by norm_num)
    have hcross : 0 ≤ (Real.sqrt 2 * ε
          * ‖interactingHamiltonian ω lam x‖)
        * (Real.sqrt 2 * C * ‖x.1‖) := by
      positivity
    have h1 : (Real.sqrt 2 * ε
          * ‖interactingHamiltonian ω lam x‖) ^ 2
        = 2 * ε ^ 2 * ‖interactingHamiltonian ω lam x‖ ^ 2 := by
      rw [mul_pow, mul_pow, hsqrt]
    have h2 : (Real.sqrt 2 * C * ‖x.1‖) ^ 2
        = 2 * C ^ 2 * ‖x.1‖ ^ 2 := by
      rw [mul_pow, mul_pow, hsqrt]
    rw [add_pow_two, h1, h2]
    linarith [hnorm_sq, hcross]
  case hb =>
    have h1 : 0 ≤ Real.sqrt 2 * ε
        * ‖interactingHamiltonian ω lam x‖ := by positivity
    have h2 : 0 ≤ Real.sqrt 2 * C * ‖x.1‖ := by
      apply mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2)
        hC_nonneg) (norm_nonneg _)
    linarith

/-- Kato–Rellich relative bound: `φ²` is
`H_int`-bounded with arbitrarily small relative bound
for repulsive coupling. -/
theorem fieldSquareOperator_relative_bound {ω : ℕ → ℝ}
    {lam : ℝ} (hω : ∀ i, 0 ≤ ω i) (hlam : 0 < lam)
    {ε : ℝ} (hε : 0 < ε)
    (x : (interactingHamiltonian ω lam).domain) :
    ‖fieldSquareOperator
        ⟨x.1, interacting_domain_le_fieldSquareDomain
          hω hlam x.2⟩‖
      ≤ 4 * Real.sqrt 2 * ε
          * ‖interactingHamiltonian ω lam x‖
        + 4 * Real.sqrt 2 * (4 + 4 / (ε * lam)) * ‖x.1‖ := by
  calc ‖fieldSquareOperator
        ⟨x.1, interacting_domain_le_fieldSquareDomain
          hω hlam x.2⟩‖
      ≤ 4 * ‖weightedModeOperator
          ⟨x.1, mem_weightedModeOperator_domain
            ⟨x.1, interacting_domain_le_fieldSquareDomain
              hω hlam x.2⟩⟩‖ :=
        fieldSquareOperator_norm_le _
    _ ≤ 4 * (Real.sqrt 2 * ε
          * ‖interactingHamiltonian ω lam x‖
        + Real.sqrt 2 * (4 + 4 / (ε * lam)) * ‖x.1‖) :=
        mul_le_mul_of_nonneg_left
          (weightedModeOperator_norm_le hω hlam hε x)
          (by norm_num)
    _ = 4 * Real.sqrt 2 * ε
          * ‖interactingHamiltonian ω lam x‖
        + 4 * Real.sqrt 2 * (4 + 4 / (ε * lam)) * ‖x.1‖ := by
        ring

/-- The Kato–Rellich epsilon chosen for coupling `g`. -/
noncomputable def katoEpsilon (g : ℝ) : ℝ :=
  1 / (8 * Real.sqrt 2 * (|g| + 1))

/-- The Kato–Rellich constant for coupling `g`. -/
noncomputable def katoB (g lam : ℝ) : ℝ :=
  4 * Real.sqrt 2 * (4 + 4 / (katoEpsilon g * lam))

theorem katoEpsilon_pos (g : ℝ) : 0 < katoEpsilon g := by
  unfold katoEpsilon
  have hsqrt_pos : 0 < Real.sqrt 2 :=
    Real.sqrt_pos.mpr (by norm_num)
  have hg1 : 0 < |g| + 1 := by
    have := abs_nonneg g
    linarith
  positivity

theorem katoB_nonneg {lam : ℝ} (hlam : 0 < lam) (g : ℝ) :
    0 ≤ katoB g lam := by
  unfold katoB
  have hdiv : 0 < 4 / (katoEpsilon g * lam) :=
    div_pos (by norm_num) (mul_pos (katoEpsilon_pos g) hlam)
  have hsqrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  positivity

theorem abs_mul_katoEpsilon_le (g : ℝ) :
    |g| * (4 * Real.sqrt 2 * katoEpsilon g) ≤ 1 / 2 := by
  have hsqrt_pos : 0 < Real.sqrt 2 :=
    Real.sqrt_pos.mpr (by norm_num)
  have hg1 : 0 < |g| + 1 := by
    have := abs_nonneg g
    linarith
  have heq : 4 * Real.sqrt 2 * katoEpsilon g
      = 1 / (2 * (|g| + 1)) := by
    unfold katoEpsilon
    field_simp
    ring
  rw [heq, mul_one_div, div_le_iff₀ (by positivity)]
  have := abs_nonneg g
  linarith


theorem fieldHamiltonian_apply_interacting {ω : ℕ → ℝ}
    {lam : ℝ} (hω : ∀ i, 0 ≤ ω i) (hlam : 0 < lam) (g : ℝ)
    (x : (fieldHamiltonian ω lam g).domain) :
    fieldHamiltonian ω lam g x
      = interactingHamiltonian ω lam ⟨x.1, x.2.1⟩
        + g • fieldSquareOperator
            ⟨x.1, interacting_domain_le_fieldSquareDomain
              hω hlam (⟨x.1, x.2.1⟩ : (interactingHamiltonian ω lam).domain).2⟩ :=
  fieldHamiltonian_apply ω lam g x

set_option maxHeartbeats 800000 in
/-- Auxiliary difference estimate, parameterized by
interacting-domain elements. -/
theorem interacting_norm_le_aux {ω : ℕ → ℝ} {lam : ℝ}
    (hω : ∀ i, 0 ≤ ω i) (hlam : 0 < lam) (g : ℝ)
    (a b : (interactingHamiltonian ω lam).domain)
    (u v : OccupationHilbert)
    (hu : u = interactingHamiltonian ω lam a
      + g • fieldSquareOperator
          ⟨a.1, interacting_domain_le_fieldSquareDomain
            hω hlam a.2⟩)
    (hv : v = interactingHamiltonian ω lam b
      + g • fieldSquareOperator
          ⟨b.1, interacting_domain_le_fieldSquareDomain
            hω hlam b.2⟩) :
    ‖interactingHamiltonian ω lam a
        - interactingHamiltonian ω lam b‖
      ≤ 2 * ‖u - v‖
        + 2 * (|g| * katoB g lam) * ‖a.1 - b.1‖ := by
  have hrel := fieldSquareOperator_relative_bound hω hlam
    (katoEpsilon_pos g) (a - b)
  have hφdiff : fieldSquareOperator
        ⟨a.1, interacting_domain_le_fieldSquareDomain
          hω hlam a.2⟩
        - fieldSquareOperator
          ⟨b.1, interacting_domain_le_fieldSquareDomain
            hω hlam b.2⟩
      = fieldSquareOperator
          ⟨(a - b).1, interacting_domain_le_fieldSquareDomain
            hω hlam (a - b).2⟩ := by
    have hsubtype : (⟨a.1,
            interacting_domain_le_fieldSquareDomain
              hω hlam a.2⟩
          - ⟨b.1, interacting_domain_le_fieldSquareDomain
              hω hlam b.2⟩ : fieldSquareDomain)
        = ⟨(a - b).1, interacting_domain_le_fieldSquareDomain
            hω hlam (a - b).2⟩ := by
      ext c
      simp only [Submodule.coe_sub, lp.coeFn_sub, Pi.sub_apply]
    exact (LinearPMap.map_sub fieldSquareOperator _ _).symm.trans
      (congrArg fieldSquareOperator hsubtype)
  have hHintdiff : interactingHamiltonian ω lam a
        - interactingHamiltonian ω lam b
      = interactingHamiltonian ω lam (a - b) := by
    rw [LinearPMap.map_sub]
  have hrel2 : ‖fieldSquareOperator
        ⟨a.1, interacting_domain_le_fieldSquareDomain
          hω hlam a.2⟩
        - fieldSquareOperator
          ⟨b.1, interacting_domain_le_fieldSquareDomain
            hω hlam b.2⟩‖
      ≤ (4 * Real.sqrt 2 * katoEpsilon g)
          * ‖interactingHamiltonian ω lam a
              - interactingHamiltonian ω lam b‖
        + katoB g lam * ‖a.1 - b.1‖ := by
    rw [hφdiff, hHintdiff]
    exact hrel
  have hdecomp : interactingHamiltonian ω lam a
        - interactingHamiltonian ω lam b
      = (u - v)
        - g • (fieldSquareOperator
            ⟨a.1, interacting_domain_le_fieldSquareDomain
              hω hlam a.2⟩
          - fieldSquareOperator
            ⟨b.1, interacting_domain_le_fieldSquareDomain
              hω hlam b.2⟩) := by
    rw [hu, hv, smul_sub]
    module
  have hnorm1 : ‖interactingHamiltonian ω lam a
        - interactingHamiltonian ω lam b‖
      ≤ ‖u - v‖
        + |g| * ‖fieldSquareOperator
            ⟨a.1, interacting_domain_le_fieldSquareDomain
              hω hlam a.2⟩
          - fieldSquareOperator
            ⟨b.1, interacting_domain_le_fieldSquareDomain
              hω hlam b.2⟩‖ := by
    rw [hdecomp]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
  have habsorb : (|g| * (4 * Real.sqrt 2 * katoEpsilon g))
        * ‖interactingHamiltonian ω lam a
            - interactingHamiltonian ω lam b‖
      ≤ (1 / 2) * ‖interactingHamiltonian ω lam a
            - interactingHamiltonian ω lam b‖ :=
    mul_le_mul_of_nonneg_right (abs_mul_katoEpsilon_le g)
      (norm_nonneg _)
  have key : ∀ A B D P : ℝ, A ≤ B + |g| * P
      → P ≤ (4 * Real.sqrt 2 * katoEpsilon g) * A
          + katoB g lam * D
      → (|g| * (4 * Real.sqrt 2 * katoEpsilon g)) * A
          ≤ (1 / 2) * A
      → A ≤ 2 * B + 2 * (|g| * katoB g lam) * D := by
    intro A B D P h1 h2 h3
    have h4 := mul_le_mul_of_nonneg_left h2 (abs_nonneg g)
    have hexp : |g| * ((4 * Real.sqrt 2 * katoEpsilon g) * A
          + katoB g lam * D)
        = (|g| * (4 * Real.sqrt 2 * katoEpsilon g)) * A
          + (|g| * katoB g lam) * D := by ring
    linarith [h1, h3, h4, hexp.le]
  exact key _ _ _ _ hnorm1 hrel2 habsorb

/-- Difference estimate for the interacting part along
the total Hamiltonian graph (Kato–Rellich absorption). -/
theorem interacting_norm_le_of_fieldHamiltonian
    {ω : ℕ → ℝ} {lam : ℝ} (hω : ∀ i, 0 ≤ ω i)
    (hlam : 0 < lam) (g : ℝ)
    (x y : (fieldHamiltonian ω lam g).domain) :
    ‖interactingHamiltonian ω lam ⟨x.1, x.2.1⟩
        - interactingHamiltonian ω lam ⟨y.1, y.2.1⟩‖
      ≤ 2 * ‖fieldHamiltonian ω lam g x
            - fieldHamiltonian ω lam g y‖
        + 2 * (|g| * katoB g lam) * ‖x.1 - y.1‖ :=
  interacting_norm_le_aux hω hlam g ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩
    (fieldHamiltonian ω lam g x) (fieldHamiltonian ω lam g y)
    (fieldHamiltonian_apply_interacting hω hlam g x)
    (fieldHamiltonian_apply_interacting hω hlam g y)

/-- `φ²` is continuous along interacting-graph
convergence, for repulsive coupling. -/
theorem fieldSquare_tendsto_of_interacting {ω : ℕ → ℝ}
    {lam : ℝ} (hω : ∀ i, 0 ≤ ω i) (hlam : 0 < lam)
    (a : ℕ → (interactingHamiltonian ω lam).domain)
    (x' : (interactingHamiltonian ω lam).domain)
    (ha : Tendsto (fun n => (a n).1) atTop (𝓝 x'.1))
    (hv : Tendsto (fun n => interactingHamiltonian ω lam (a n))
      atTop (𝓝 (interactingHamiltonian ω lam x'))) :
    Tendsto (fun n => fieldSquareOperator
        ⟨(a n).1, interacting_domain_le_fieldSquareDomain
          hω hlam (a n).2⟩)
      atTop (𝓝 (fieldSquareOperator
        ⟨x'.1, interacting_domain_le_fieldSquareDomain
          hω hlam x'.2⟩)) := by
  have hbound : ∀ n, ‖fieldSquareOperator
        ⟨(a n).1, interacting_domain_le_fieldSquareDomain
          hω hlam (a n).2⟩
        - fieldSquareOperator
          ⟨x'.1, interacting_domain_le_fieldSquareDomain
            hω hlam x'.2⟩‖
      ≤ (4 * Real.sqrt 2)
          * ‖interactingHamiltonian ω lam (a n)
              - interactingHamiltonian ω lam x'‖
        + (4 * Real.sqrt 2 * (4 + 4 / lam))
          * ‖(a n).1 - x'.1‖ := by
    intro n
    have hrel := fieldSquareOperator_relative_bound hω hlam
      (show (0:ℝ) < 1 by norm_num) (a n - x')
    have hφdiff : fieldSquareOperator
          ⟨(a n).1, interacting_domain_le_fieldSquareDomain
            hω hlam (a n).2⟩
          - fieldSquareOperator
            ⟨x'.1, interacting_domain_le_fieldSquareDomain
              hω hlam x'.2⟩
        = fieldSquareOperator
            ⟨(a n - x').1,
              interacting_domain_le_fieldSquareDomain
                hω hlam (a n - x').2⟩ := by
      have hsubtype : (⟨(a n).1,
              interacting_domain_le_fieldSquareDomain
                hω hlam (a n).2⟩
            - ⟨x'.1, interacting_domain_le_fieldSquareDomain
                hω hlam x'.2⟩ : fieldSquareDomain)
          = ⟨(a n - x').1,
              interacting_domain_le_fieldSquareDomain
                hω hlam (a n - x').2⟩ := by
        ext c
        simp only [Submodule.coe_sub, lp.coeFn_sub, Pi.sub_apply]
      exact (LinearPMap.map_sub fieldSquareOperator _ _).symm.trans
        (congrArg fieldSquareOperator hsubtype)
    have hHintdiff : interactingHamiltonian ω lam (a n)
          - interactingHamiltonian ω lam x'
        = interactingHamiltonian ω lam (a n - x') := by
      rw [LinearPMap.map_sub]
    rw [hφdiff, hHintdiff]
    have hval : ‖(a n - x').1‖ = ‖(a n).1 - x'.1‖ := by
      rw [Submodule.coe_sub]
    rw [hval] at hrel
    refine hrel.trans_eq ?_
    ring_nf
  have hdiff_tendsto : Tendsto (fun n =>
        fieldSquareOperator
          ⟨(a n).1, interacting_domain_le_fieldSquareDomain
            hω hlam (a n).2⟩
        - fieldSquareOperator
          ⟨x'.1, interacting_domain_le_fieldSquareDomain
            hω hlam x'.2⟩)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm hbound ?_
    have h1 : Tendsto (fun n =>
          ‖interactingHamiltonian ω lam (a n)
            - interactingHamiltonian ω lam x'‖)
        atTop (𝓝 0) := by
      have h := (continuous_norm.tendsto _).comp
        (hv.sub_const (interactingHamiltonian ω lam x'))
      simpa [Function.comp_def] using h
    have h2 : Tendsto (fun n => ‖(a n).1 - x'.1‖)
        atTop (𝓝 0) := by
      have h := (continuous_norm.tendsto _).comp
        (ha.sub_const x'.1)
      simpa [Function.comp_def] using h
    have h3 := (h1.const_mul (4 * Real.sqrt 2)).add
      (h2.const_mul (4 * Real.sqrt 2 * (4 + 4 / lam)))
    simpa using h3
  have h := hdiff_tendsto.add_const (fieldSquareOperator
    ⟨x'.1, interacting_domain_le_fieldSquareDomain
      hω hlam x'.2⟩)
  simpa using h

set_option maxHeartbeats 800000 in
/-- For repulsive coupling the total Hamiltonian is
closed on its stated domain. -/
theorem fieldHamiltonian_isClosed_of_pos {ω : ℕ → ℝ}
    {lam : ℝ} (hω : ∀ i, 0 ≤ ω i) (hlam : 0 < lam)
    (g : ℝ) :
    (fieldHamiltonian ω lam g).IsClosed := by
  show IsClosed ((fieldHamiltonian ω lam g).graph :
    Set (OccupationHilbert × OccupationHilbert))
  refine IsSeqClosed.isClosed fun {u p} hu_mem hu_lim => ?_
  have hchoice : ∀ n, ∃ a : (fieldHamiltonian ω lam g).domain,
      a.1 = (u n).1 ∧ fieldHamiltonian ω lam g a = (u n).2 := by
    intro n
    have h : u n ∈ (fieldHamiltonian ω lam g).graph := hu_mem n
    rw [LinearPMap.mem_graph_iff] at h
    exact h
  choose a ha1 ha2 using hchoice
  have ha_lim : Tendsto (fun n => (a n).1) atTop (𝓝 p.1) := by
    have h := (continuous_fst.tendsto p).comp hu_lim
    simpa [ha1, Function.comp_def] using h
  have hHa_lim : Tendsto
      (fun n => fieldHamiltonian ω lam g (a n))
      atTop (𝓝 p.2) := by
    have h := (continuous_snd.tendsto p).comp hu_lim
    simpa [ha2, Function.comp_def] using h
  have hK_nonneg : 0 ≤ |g| * katoB g lam :=
    mul_nonneg (abs_nonneg g) (katoB_nonneg hlam g)
  have hCauchy : CauchySeq (fun n =>
      interactingHamiltonian ω lam ⟨(a n).1, (a n).2.1⟩) := by
    have hC1 := hHa_lim.cauchySeq
    have hC2 := ha_lim.cauchySeq
    rw [Metric.cauchySeq_iff'] at hC1 hC2 ⊢
    intro δ hδ
    obtain ⟨N1, hN1⟩ := hC1 (δ / 8) (by linarith)
    obtain ⟨N2, hN2⟩ := hC2
      (δ / (8 * (|g| * katoB g lam + 1)))
      (div_pos hδ (by positivity))
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have hest := interacting_norm_le_of_fieldHamiltonian
      hω hlam g (a n) (a (max N1 N2))
    have hd1 : dist (fieldHamiltonian ω lam g (a n))
        (fieldHamiltonian ω lam g (a (max N1 N2))) < δ / 4 := by
      refine (dist_triangle _
        (fieldHamiltonian ω lam g (a N1)) _).trans_lt ?_
      have h1 := hN1 n (le_trans (le_max_left N1 N2) hn)
      have h2 := hN1 (max N1 N2) (le_max_left N1 N2)
      rw [dist_comm (fieldHamiltonian ω lam g (a N1))]
      linarith [h1, h2]
    have hd2 : dist (a n).1 (a (max N1 N2)).1
        < δ / (4 * (|g| * katoB g lam + 1)) := by
      refine (dist_triangle _ (a N2).1 _).trans_lt ?_
      have h1 := hN2 n (le_trans (le_max_right N1 N2) hn)
      have h2 := hN2 (max N1 N2) (le_max_right N1 N2)
      rw [dist_comm (a N2).1]
      have hpos : (0:ℝ) < |g| * katoB g lam + 1 := by
        linarith [hK_nonneg]
      have heq : δ / (8 * (|g| * katoB g lam + 1))
          + δ / (8 * (|g| * katoB g lam + 1))
          = δ / (4 * (|g| * katoB g lam + 1)) := by
        field_simp
        ring
      linarith [h1, h2, heq.le]
    rw [dist_eq_norm] at hd1 hd2 ⊢
    have hterm : 2 * (|g| * katoB g lam)
          * ‖(a n).1 - (a (max N1 N2)).1‖
        < δ / 2 := by
      have hpos : (0:ℝ) < 4 * (|g| * katoB g lam + 1) := by
        positivity
      have hlt : ‖(a n).1 - (a (max N1 N2)).1‖
          * (4 * (|g| * katoB g lam + 1)) < δ :=
        (lt_div_iff₀ hpos).mp hd2
      nlinarith [hlt,
        norm_nonneg ((a n).1 - (a (max N1 N2)).1),
        hK_nonneg, hδ]
    linarith [hest, hd1, hterm]
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hmem : (p.1, v)
      ∈ (interactingHamiltonian ω lam).graph := by
    refine IsClosed.mem_of_tendsto
      (interactingHamiltonian_isClosed ω lam)
      (ha_lim.prodMk_nhds hv)
      (Filter.Eventually.of_forall fun n => ?_)
    exact LinearPMap.mem_graph _
      (⟨(a n).1, (a n).2.1⟩ :
        (interactingHamiltonian ω lam).domain)
  rw [LinearPMap.mem_graph_iff] at hmem
  obtain ⟨x', hx'1, hx'2⟩ := hmem
  have ha'_lim : Tendsto (fun n => (⟨(a n).1, (a n).2.1⟩ :
        (interactingHamiltonian ω lam).domain).1)
      atTop (𝓝 x'.1) := by
    rw [hx'1]
    exact ha_lim
  have hv' : Tendsto (fun n =>
        interactingHamiltonian ω lam ⟨(a n).1, (a n).2.1⟩)
      atTop (𝓝 (interactingHamiltonian ω lam x')) := by
    rw [hx'2]
    exact hv
  have hφ_lim := fieldSquare_tendsto_of_interacting hω hlam
    (fun n => (⟨(a n).1, (a n).2.1⟩ :
      (interactingHamiltonian ω lam).domain)) x' ha'_lim hv'
  have hH_lim : Tendsto
      (fun n => fieldHamiltonian ω lam g (a n))
      atTop (𝓝 (v + g • fieldSquareOperator
        ⟨x'.1, interacting_domain_le_fieldSquareDomain
          hω hlam x'.2⟩)) := by
    have hdecomp : ∀ n, fieldHamiltonian ω lam g (a n)
        = interactingHamiltonian ω lam ⟨(a n).1, (a n).2.1⟩
          + g • fieldSquareOperator
              ⟨(a n).1, interacting_domain_le_fieldSquareDomain
                hω hlam (⟨(a n).1, (a n).2.1⟩ :
                  (interactingHamiltonian ω lam).domain).2⟩ :=
      fun n => fieldHamiltonian_apply_interacting hω hlam g (a n)
    simp only [hdecomp]
    exact hv.add (hφ_lim.const_smul g)
  have hp2 : p.2 = v + g • fieldSquareOperator
        ⟨x'.1, interacting_domain_le_fieldSquareDomain
          hω hlam x'.2⟩ :=
    tendsto_nhds_unique hHa_lim hH_lim
  rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
  have hpmem : p.1 ∈ (fieldHamiltonian ω lam g).domain := by
    rw [fieldHamiltonian_domain_eq_interacting hω hlam g]
    rw [← hx'1]
    exact x'.2
  refine ⟨⟨p.1, hpmem⟩, rfl, ?_⟩
  rw [fieldHamiltonian_apply_interacting hω hlam g ⟨p.1, hpmem⟩,
    hp2]
  congr 1
  · have hsub : (⟨p.1, (⟨p.1, hpmem⟩ :
          (fieldHamiltonian ω lam g).domain).2.1⟩ :
        (interactingHamiltonian ω lam).domain) = x' :=
      Subtype.ext hx'1.symm
    rw [hsub, hx'2]
  · congr 1
    congr 1
    apply Subtype.ext
    exact hx'1.symm

/-- For repulsive coupling the total Hamiltonian is
self-adjoint outright on its stated domain, which equals
the interacting domain. -/
theorem fieldHamiltonian_isSelfAdjoint_of_pos {ω : ℕ → ℝ}
    {lam : ℝ} (hω : ∀ i, 0 ≤ ω i) (hlam : 0 < lam)
    (g : ℝ) :
    IsSelfAdjoint (fieldHamiltonian ω lam g) := by
  rw [LinearPMap.isSelfAdjoint_def]
  exact (fieldHamiltonian_closure_eq_adjoint ω lam g).symm.trans
    (closed_closure_eq
      (fieldHamiltonian_isClosed_of_pos hω hlam g))
