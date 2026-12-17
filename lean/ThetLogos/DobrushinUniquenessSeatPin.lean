import ThetLogos.LatticeKernelMinorizationSeatPin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# ThetLogos.DobrushinUniquenessSeatPin

Dobrushin interdependence contraction on a **finite** lattice:
uniqueness and clustering uniform in the volume, from a row-sum
condition on the interdependence matrix. This is the Dobrushin
route named as frontier in `LatticeKernelMinorizationSeatPin`,
where the Doeblin minorization constant derived for the heat-bath
sweep *decays* with the volume. Here the contraction constant is
instead the Dobrushin row sum `α`, and every bound below is
independent of the number of sites: uniformity is exactly the
shared `α < 1`, hypothesised on the face.

**Seat.** A finite nonempty site type `ι`, an interdependence
matrix `C : ι → ι → ℝ` (nonnegative, zero diagonal: a site does
not influence its own conditional), and `α` with every row sum
`∑ j, C i j ≤ α < 1` (`DobrushinSeat`). A profile `f : ι → ℝ` is
a magnetization-difference profile between two candidate Gibbs
states; the Dobrushin comparison inequality
`|f i| ≤ ∑ j, C i j * |f j| (+ forcing)` is the hypothesis form
in which a coupling argument would deliver the seat. That
comparison inequality for exact Gibbs measures is **not** derived
here (see Frontier); what is proved is everything it implies,
plus a concrete conditional-mean model in which the comparison
is derived, not assumed.

**Proved here (finite lattice only):**

* Contraction: `|(C f) i| ≤ α * M` when `|f| ≤ M`, iterating to
  `α ^ n * M` after `n` sweeps; affine (forced) iteration loses
  its initial condition at the same rate, eventually below any
  `ε > 0`.
* **Uniqueness:** a profile satisfying the comparison inequality
  with no forcing is `0` (maximizer argument); two solutions of
  the same forced equation `f = C f + b` are equal.
* **Uniform boundary response:** forcing bounded by `B` moves any
  solution by at most `B / (1 - α)` — no factor of the volume
  `|ι|` anywhere. Same for a family of lattices sharing one `α`
  (`UniformDobrushinFamily`): one response bound, one sweep
  threshold, for all volumes at once.
* **Spatial clustering:** with a site distance (triangle
  inequality, `C i j = 0` at distance `> 1`), forcing that
  vanishes within distance `R` of `i₀` influences `i₀` by at
  most `α ^ R * M`, `M` a bound on the profile; for
  magnetization profiles (`|·| ≤ 1`) two states whose boundary
  forcing agrees within distance `R` differ at `i₀` by at most
  `2 * α ^ R`, uniformly over a family sharing `α`.
* **Concrete conditional-mean model:** the mean map
  `m ↦ tanh (∑ j, J i j * m j + h i)` (`tanh` is `1`-Lipschitz,
  derivative `1 / cosh² ≤ 1`) satisfies the comparison with
  `C i j = |J i j|`; under the row-sum condition it has a
  **unique** fixed point (Banach), field perturbations move it
  by at most `B / (1 - α)`, iteration converges at rate `α ^ n`,
  and local field agreement gives the spatial bound above.
  Single-site conditional means `tanh (field of neighbour
  spins)` change by at most `2 * |J i k|` when site `k` flips,
  i.e. half the mean change — the total-variation influence —
  is at most `|J i k| = C i k`; with `J i i = 0` the conditional
  at `i` is independent of the spin at `i`. So `C = |J|` is the
  Dobrushin interdependence matrix of this specification, and
  the row-sum condition is a condition on the couplings, not on
  the volume.

**Kills (proved, not just named):** strong coupling breaks
uniqueness in this seat. The two-site coupling `J i j = 2` for
`i ≠ j` (zero diagonal, row sum `2`) inhabits no Dobrushin seat
with `α < 1`, and its mean map has **three** fixed points
`(a, a)`, `(-a, -a)`, `(0, 0)` with `a ∈ (1/2, 1)`,
`a = tanh (2a)` (intermediate value; `tanh 1 > 1/2`). Iteration
from `(a, a)` never approaches `(0, 0)`: no geometric clustering
bound `K * r ^ n`, `r < 1`. The boundary `α = 1` is also sharp:
the two-site swap matrix (row sum exactly `1`, zero diagonal)
fixes every constant profile. The row-sum hypothesis is
load-bearing, not decoration. A weak two-site coupling
(`J = 1/2` off-diagonal, `α = 1/2`) inhabits the seat, so it is
nonempty at genuinely coupled data.

**Honesty / frontier — not claimed:** the mean-map fixed points
are conditional-mean (mean-field) profiles, **not** exact
finite-volume Gibbs marginals; a finite-volume Gibbs law given a
Hamiltonian and boundary condition is unique for trivial reasons,
and nothing here reproves or contradicts that. Not derived: the
Dobrushin comparison inequality for exact Gibbs measures from a
DLR specification; existence/uniqueness of infinite-volume Gibbs
measures; a phase transition at strong coupling in infinite
volume (the two-site kill shows only that `α < 1` cannot be
dropped *in this seat*); that any concrete lattice model
satisfies the shared-`α` hypothesis uniformly in volume (for
summable per-site influence it is a coupling condition, but
verifying it model by model is frontier); thermodynamic or
continuum limit; a continuum mass gap; Yang–Mills; Clay.
Finite lattice, finite distance, row sum hypothesised — that is
the whole face.

**Grade: NO CLAIM · dials 1/4, move 0.**
-/

namespace ThetLogos

/-! ## The Dobrushin seat -/

/-- Dobrushin operator: `(C f) i = ∑ j, C i j * f j`, the
influence of the profile `f` at all sites on site `i`. -/
def dobrushinApply {ι : Type*} [Fintype ι]
    (C : ι → ι → ℝ) (f : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, C i j * f j

theorem dobrushinApply_eq {ι : Type*} [Fintype ι]
    (C : ι → ι → ℝ) (f : ι → ℝ) (i : ι) :
    dobrushinApply C f i = ∑ j, C i j * f j := rfl

/-- **Dobrushin seat.** Interdependence matrix `C`, nonnegative
with zero diagonal, every row sum at most `α < 1`. The row-sum
condition is the contraction hypothesis; it constrains the
per-site total influence, not the volume. -/
structure DobrushinSeat {ι : Type*} [Fintype ι]
    (C : ι → ι → ℝ) (α : ℝ) : Prop where
  alpha_nonneg : 0 ≤ α
  alpha_lt_one : α < 1
  inter_nonneg : ∀ i j, 0 ≤ C i j
  inter_diag : ∀ i, C i i = 0
  row_sum_le : ∀ i, ∑ j, C i j ≤ α

/-- Iterated Dobrushin sweeps: `dobrushinIter C n f = Cⁿ f`. -/
def dobrushinIter {ι : Type*} [Fintype ι]
    (C : ι → ι → ℝ) : ℕ → (ι → ℝ) → (ι → ℝ)
  | 0, f => f
  | n + 1, f => fun i => dobrushinApply C (dobrushinIter C n f) i

theorem dobrushinIter_zero {ι : Type*} [Fintype ι]
    (C : ι → ι → ℝ) (f : ι → ℝ) :
    dobrushinIter C 0 f = f := rfl

theorem dobrushinIter_succ {ι : Type*} [Fintype ι]
    (C : ι → ι → ℝ) (n : ℕ) (f : ι → ℝ) (i : ι) :
    dobrushinIter C (n + 1) f i
      = dobrushinApply C (dobrushinIter C n f) i := rfl

/-- Forced (affine) Dobrushin iteration with boundary forcing
`b`: each sweep applies `C` and re-adds `b`. -/
def dobrushinAffineIter {ι : Type*} [Fintype ι]
    (C : ι → ι → ℝ) (b : ι → ℝ) : ℕ → (ι → ℝ) → (ι → ℝ)
  | 0, g => g
  | n + 1, g =>
      fun i => dobrushinApply C (dobrushinAffineIter C b n g) i + b i

theorem dobrushinAffineIter_zero {ι : Type*} [Fintype ι]
    (C : ι → ι → ℝ) (b g : ι → ℝ) :
    dobrushinAffineIter C b 0 g = g := rfl

theorem dobrushinAffineIter_succ {ι : Type*} [Fintype ι]
    (C : ι → ι → ℝ) (b : ι → ℝ) (n : ℕ) (g : ι → ℝ) (i : ι) :
    dobrushinAffineIter C b (n + 1) g i
      = dobrushinApply C (dobrushinAffineIter C b n g) i + b i := rfl

section Core

variable {ι : Type*} [Fintype ι] [Nonempty ι]
  {C : ι → ι → ℝ} {α : ℝ}

/-- **One-sweep contraction:** a profile bounded by `M` has
Dobrushin image bounded by `α * M` at every site. -/
theorem dobrushinApply_abs_le (seat : DobrushinSeat C α)
    (f : ι → ℝ) (M : ℝ) (hf : ∀ j, |f j| ≤ M) (i : ι) :
    |dobrushinApply C f i| ≤ α * M := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hf j₀)
  calc |dobrushinApply C f i|
      ≤ ∑ j, |C i j * f j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, C i j * |f j| := by
        apply Finset.sum_congr rfl
        intro j _
        rw [abs_mul, abs_of_nonneg (seat.inter_nonneg i j)]
    _ ≤ ∑ j, C i j * M := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (hf j)
          (seat.inter_nonneg i j)
    _ = (∑ j, C i j) * M := by rw [Finset.sum_mul]
    _ ≤ α * M :=
        mul_le_mul_of_nonneg_right (seat.row_sum_le i) hM

/-- Comparison sum bound: `∑ j, C i j * |f j| ≤ α * M` when
`|f| ≤ M`. This is the form the comparison inequality feeds. -/
theorem dobrushin_sum_mul_abs_le (seat : DobrushinSeat C α)
    (f : ι → ℝ) (M : ℝ) (hf : ∀ j, |f j| ≤ M) (i : ι) :
    ∑ j, C i j * |f j| ≤ α * M :=
  le_trans (le_abs_self _)
    (dobrushinApply_abs_le seat (fun j => |f j|) M
      (fun j => by simpa using hf j) i)

omit [Nonempty ι] in
/-- Support-restricted comparison bound: only sites actually
influencing `i` need the bound `M`. Used for spatial decay,
where far sites carry no bound beyond the global one. -/
theorem dobrushin_sum_mul_abs_le_of_support
    (seat : DobrushinSeat C α) (f : ι → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (i : ι) (hf : ∀ j, C i j ≠ 0 → |f j| ≤ M) :
    ∑ j, C i j * |f j| ≤ α * M := by
  calc ∑ j, C i j * |f j|
      ≤ ∑ j, C i j * M := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : C i j = 0
        · rw [hj, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hf j hj)
            (seat.inter_nonneg i j)
    _ = (∑ j, C i j) * M := by rw [Finset.sum_mul]
    _ ≤ α * M :=
        mul_le_mul_of_nonneg_right (seat.row_sum_le i) hM

omit [Nonempty ι] in
/-- The Dobrushin operator is additive in the profile,
pointwise. -/
theorem dobrushinApply_sub (f g : ι → ℝ) (i : ι) :
    dobrushinApply C (fun j => f j - g j) i
      = dobrushinApply C f i - dobrushinApply C g i := by
  unfold dobrushinApply
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [Nonempty ι] in
/-- Difference comparison: the Dobrushin image of a difference
is bounded by the comparison sum of the difference. -/
theorem dobrushinApply_sub_abs_le (seat : DobrushinSeat C α)
    (f g : ι → ℝ) (i : ι) :
    |dobrushinApply C f i - dobrushinApply C g i|
      ≤ ∑ j, C i j * |f j - g j| := by
  rw [← dobrushinApply_sub]
  calc |dobrushinApply C (fun j => f j - g j) i|
      ≤ ∑ j, |C i j * (f j - g j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, C i j * |f j - g j| := by
        apply Finset.sum_congr rfl
        intro j _
        rw [abs_mul, abs_of_nonneg (seat.inter_nonneg i j)]

/-- **Sweep contraction:** after `n` sweeps a profile bounded by
`M` is bounded by `α ^ n * M`, at every site, whatever the
volume. -/
theorem dobrushinIter_abs_le_pow (seat : DobrushinSeat C α)
    (f : ι → ℝ) (M : ℝ) (hf : ∀ j, |f j| ≤ M) (n : ℕ) (i : ι) :
    |dobrushinIter C n f i| ≤ α ^ n * M := by
  induction n generalizing i with
  | zero => rw [dobrushinIter_zero]; simpa using hf i
  | succ n ih =>
      rw [dobrushinIter_succ]
      calc |dobrushinApply C (dobrushinIter C n f) i|
          ≤ α * (α ^ n * M) :=
            dobrushinApply_abs_le seat _ _ (fun j => ih j) i
        _ = α ^ (n + 1) * M := by rw [pow_succ']; ring

/-! ## Uniqueness and uniform boundary response -/

/-- **Forced comparison bound (uniform boundary response).**
If `|f i| ≤ ∑ j, C i j * |f j| + b i` with forcing `b i ≤ B`
at every site, then `|f i| ≤ B / (1 - α)` at every site. The
bound depends on `α` and `B` only — not on `|ι|`. Proof by the
maximizer: at the largest `|f i₀|`, `M ≤ α * M + B`. -/
theorem dobrushin_abs_le_of_forced (seat : DobrushinSeat C α)
    (f b : ι → ℝ) (B : ℝ)
    (hcomp : ∀ i, |f i| ≤ (∑ j, C i j * |f j|) + b i)
    (hb : ∀ i, b i ≤ B) (i : ι) :
    |f i| ≤ B / (1 - α) := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ
    (fun i => |f i|) ⟨j₀, Finset.mem_univ j₀⟩
  have hbound : ∀ j, |f j| ≤ |f i₀| :=
    fun j => hi₀ j (Finset.mem_univ j)
  have hmax : |f i₀| ≤ α * |f i₀| + B :=
    le_trans (hcomp i₀)
      (add_le_add (dobrushin_sum_mul_abs_le seat f _ hbound i₀)
        (hb i₀))
  have hM : |f i₀| ≤ B / (1 - α) := by
    rw [le_div_iff₀ (sub_pos.mpr seat.alpha_lt_one)]
    nlinarith [hmax]
  exact le_trans (hbound i) hM

/-- **Uniqueness from the comparison inequality.** A profile
with `|f i| ≤ ∑ j, C i j * |f j|` at every site — the
Dobrushin comparison between two Gibbs states with the same
boundary forcing — is identically zero. -/
theorem dobrushin_eq_zero_of_comparison (seat : DobrushinSeat C α)
    (f : ι → ℝ)
    (hcomp : ∀ i, |f i| ≤ ∑ j, C i j * |f j|) :
    f = fun _ => 0 := by
  funext i
  have h := dobrushin_abs_le_of_forced seat f (fun _ => 0) 0
    (fun i => by simpa using hcomp i) (fun _ => le_rfl) i
  have h' : |f i| ≤ 0 := by simpa using h
  exact abs_eq_zero.mp (le_antisymm h' (abs_nonneg _))

/-- **Gibbs uniqueness, comparison form:** two magnetization
profiles whose difference satisfies the Dobrushin comparison
inequality with no forcing term are equal. -/
theorem dobrushin_gibbs_unique_of_comparison
    (seat : DobrushinSeat C α) (m m' : ι → ℝ)
    (hcomp : ∀ i, |m i - m' i|
      ≤ ∑ j, C i j * |m j - m' j|) :
    m = m' := by
  have h := dobrushin_eq_zero_of_comparison seat
    (fun i => m i - m' i) hcomp
  funext i
  have hi := congrFun h i
  linarith [hi]

/-- **Gibbs boundary response, comparison form:** if the
difference of two magnetization profiles satisfies the
comparison inequality up to forcing `b i ≤ B` (different
boundary conditions), the profiles differ by at most
`B / (1 - α)` at every site, uniformly in the volume. -/
theorem dobrushin_gibbs_boundary_response
    (seat : DobrushinSeat C α) (m m' b : ι → ℝ) (B : ℝ)
    (hcomp : ∀ i, |m i - m' i|
      ≤ (∑ j, C i j * |m j - m' j|) + b i)
    (hb : ∀ i, b i ≤ B) (i : ι) :
    |m i - m' i| ≤ B / (1 - α) :=
  dobrushin_abs_le_of_forced seat (fun i => m i - m' i) b B
    hcomp hb i

/-- Two solutions of the same forced Dobrushin equation
`f = C f + b` are equal: their difference satisfies the
comparison inequality. -/
theorem dobrushin_eq_of_affine_eq (seat : DobrushinSeat C α)
    (f g b : ι → ℝ)
    (hf : ∀ i, f i = dobrushinApply C f i + b i)
    (hg : ∀ i, g i = dobrushinApply C g i + b i) :
    f = g := by
  apply dobrushin_gibbs_unique_of_comparison seat
  intro i
  calc |f i - g i|
      = |dobrushinApply C f i - dobrushinApply C g i| := by
        rw [hf i, hg i]; congr 1; ring
    _ ≤ ∑ j, C i j * |f j - g j| :=
        dobrushinApply_sub_abs_le seat f g i

/-- **Forced response:** solutions for forcings `b, b'` with
`|b i - b' i| ≤ B` differ by at most `B / (1 - α)` everywhere,
uniformly in the volume. -/
theorem dobrushin_affine_response (seat : DobrushinSeat C α)
    (f g b b' : ι → ℝ) (B : ℝ)
    (hf : ∀ i, f i = dobrushinApply C f i + b i)
    (hg : ∀ i, g i = dobrushinApply C g i + b' i)
    (hb : ∀ i, |b i - b' i| ≤ B) (i : ι) :
    |f i - g i| ≤ B / (1 - α) := by
  apply dobrushin_gibbs_boundary_response seat f g
    (fun i => |b i - b' i|) B _ hb i
  intro i
  calc |f i - g i|
      = |(dobrushinApply C f i - dobrushinApply C g i)
          + (b i - b' i)| := by
        rw [hf i, hg i]; congr 1; ring
    _ ≤ |dobrushinApply C f i - dobrushinApply C g i|
          + |b i - b' i| := abs_add_le _ _
    _ ≤ (∑ j, C i j * |f j - g j|) + |b i - b' i| :=
        add_le_add (dobrushinApply_sub_abs_le seat f g i) le_rfl

/-! ## Forced iteration loses its initial condition -/

omit [Nonempty ι] in
/-- The difference of two forced iterations is the unforced
iteration of the difference: forcing cancels. -/
theorem dobrushinAffineIter_sub_eq_iter (b g g' : ι → ℝ) (n : ℕ) :
    (fun i => dobrushinAffineIter C b n g i
        - dobrushinAffineIter C b n g' i)
      = dobrushinIter C n (fun i => g i - g' i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      funext i
      rw [dobrushinAffineIter_succ, dobrushinAffineIter_succ,
        dobrushinIter_succ, ← ih, dobrushinApply_sub]
      ring

/-- **Clustering in sweeps:** two forced iterations from starts
differing by at most `M` differ after `n` sweeps by at most
`α ^ n * M`, at every site, uniformly in the volume. -/
theorem dobrushinAffineIter_abs_sub_le_pow
    (seat : DobrushinSeat C α) (b g g' : ι → ℝ) (M : ℝ)
    (hM : ∀ j, |g j - g' j| ≤ M) (n : ℕ) (i : ι) :
    |dobrushinAffineIter C b n g i
        - dobrushinAffineIter C b n g' i|
      ≤ α ^ n * M := by
  have h := dobrushinIter_abs_le_pow seat (fun j => g j - g' j)
    M hM n i
  rw [← dobrushinAffineIter_sub_eq_iter] at h
  exact h

/-- Sweep clustering in `ε`-form: past some number of sweeps
(depending on `α, M, ε` only, not the volume) two forced
iterations agree to within `ε` everywhere. -/
theorem dobrushinAffineIter_eventually_abs_sub_lt
    (seat : DobrushinSeat C α) (b g g' : ι → ℝ) (M : ℝ)
    (hM : ∀ j, |g j - g' j| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i,
      |dobrushinAffineIter C b n g i
          - dobrushinAffineIter C b n g' i| < ε := by
  have htend : Filter.Tendsto (fun n : ℕ => α ^ n * M)
      Filter.atTop (nhds 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      seat.alpha_nonneg seat.alpha_lt_one
    simpa using hpow.mul_const M
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend ε hε
  refine ⟨N, fun n hn i => ?_⟩
  have hdist := hN n hn
  rw [dist_eq_norm, Real.norm_eq_abs, sub_zero] at hdist
  exact lt_of_le_of_lt
    (dobrushinAffineIter_abs_sub_le_pow seat b g g' M hM n i)
    (lt_of_le_of_lt (le_abs_self _) hdist)

/-! ## Spatial clustering -/

/-- **Spatial clustering (comparison form).** With a site
distance `dist` (zero on the diagonal, triangle inequality)
and `C` local (`C i j = 0` at distance `> 1`): if the profile
satisfies the forced comparison inequality with forcing `b`
vanishing within distance `R` of `i₀`, and `|f| ≤ M`
globally, then `|f i₀| ≤ α ^ R * M`. Boundary forcing at
distance at least `R` influences `i₀` only through `R` layers
of contraction. Induction on `R`: one layer of neighbours is
one factor of `α`. -/
theorem dobrushin_spatial_clustering (seat : DobrushinSeat C α)
    (dist : ι → ι → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_triangle : ∀ i j k,
      dist i k ≤ dist i j + dist j k)
    (hlocal : ∀ i j, 1 < dist i j → C i j = 0)
    (f b : ι → ℝ) (M : ℝ) (hfM : ∀ j, |f j| ≤ M)
    (i₀ : ι) (R : ℕ)
    (hcomp : ∀ i, |f i| ≤ (∑ j, C i j * |f j|) + b i)
    (hb : ∀ j, dist i₀ j < R → b j = 0) :
    |f i₀| ≤ α ^ R * M := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hfM j₀)
  induction R generalizing i₀ with
  | zero => simpa using hfM i₀
  | succ R ih =>
      have hb₀ : b i₀ = 0 := hb i₀ (by
        rw [hdist_self]; exact Nat.succ_pos R)
      have hneigh : ∀ j, C i₀ j ≠ 0 → |f j| ≤ α ^ R * M := by
        intro j hj
        have hdist_le : dist i₀ j ≤ 1 := by
          by_contra hgt
          exact hj (hlocal i₀ j (by omega))
        apply ih j
        intro k hk
        apply hb k
        have htri := hdist_triangle i₀ j k
        omega
      calc |f i₀|
          ≤ (∑ j, C i₀ j * |f j|) + b i₀ := hcomp i₀
        _ = ∑ j, C i₀ j * |f j| := by rw [hb₀, add_zero]
        _ ≤ α * (α ^ R * M) :=
            dobrushin_sum_mul_abs_le_of_support seat f
              (α ^ R * M)
              (mul_nonneg (pow_nonneg seat.alpha_nonneg R) hM)
              i₀ hneigh
        _ = α ^ (R + 1) * M := by rw [pow_succ']; ring

/-- **Spatial clustering for magnetization profiles:** two
profiles bounded by `1` whose comparison forcing agrees
(vanishes) within distance `R` of `i₀` differ at `i₀` by at
most `2 * α ^ R`. -/
theorem dobrushin_spatial_clustering_magnetization
    (seat : DobrushinSeat C α)
    (dist : ι → ι → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_triangle : ∀ i j k,
      dist i k ≤ dist i j + dist j k)
    (hlocal : ∀ i j, 1 < dist i j → C i j = 0)
    (m m' b : ι → ℝ)
    (hm : ∀ j, |m j| ≤ 1) (hm' : ∀ j, |m' j| ≤ 1)
    (i₀ : ι) (R : ℕ)
    (hcomp : ∀ i, |m i - m' i|
      ≤ (∑ j, C i j * |m j - m' j|) + b i)
    (hb : ∀ j, dist i₀ j < R → b j = 0) :
    |m i₀ - m' i₀| ≤ 2 * α ^ R := by
  have h := dobrushin_spatial_clustering seat dist hdist_self
    hdist_triangle hlocal (fun i => m i - m' i) b 2
    (fun j => le_trans (abs_sub _ _)
      (by linarith [hm j, hm' j])) i₀ R hcomp hb
  calc |m i₀ - m' i₀| ≤ α ^ R * 2 := h
    _ = 2 * α ^ R := by ring

end Core

/-! ## Uniformity over a family of volumes -/

section UniformFamily

variable {κ : Type*} {ι : κ → Type*}
  [∀ v, Fintype (ι v)] [∀ v, Nonempty (ι v)]
  {C : ∀ v, ι v → ι v → ℝ} {α : ℝ}

/-- **Uniform Dobrushin family:** finite lattices indexed by
`κ`, each with its own interdependence matrix, all satisfying
the Dobrushin seat at the *same* `α < 1`. The shared `α` is
the uniformity hypothesis; volumes may grow without bound. -/
structure UniformDobrushinFamily : Prop where
  seat : ∀ v, DobrushinSeat (C v) α

/-- Uniqueness at every volume of a uniform family, from the
comparison inequality. -/
theorem UniformDobrushinFamily.gibbs_unique
    (fam : UniformDobrushinFamily (C := C) (α := α)) (v : κ)
    (m m' : ι v → ℝ)
    (hcomp : ∀ i, |m i - m' i|
      ≤ ∑ j, C v i j * |m j - m' j|) :
    m = m' :=
  dobrushin_gibbs_unique_of_comparison (fam.seat v) m m' hcomp

/-- **Uniform boundary response:** the bound `B / (1 - α)`
holds at every volume of the family with the same `α` and
`B`; no volume enters. -/
theorem UniformDobrushinFamily.boundary_response
    (fam : UniformDobrushinFamily (C := C) (α := α)) (v : κ)
    (m m' b : ι v → ℝ) (B : ℝ)
    (hcomp : ∀ i, |m i - m' i|
      ≤ (∑ j, C v i j * |m j - m' j|) + b i)
    (hb : ∀ i, b i ≤ B) (i : ι v) :
    |m i - m' i| ≤ B / (1 - α) :=
  dobrushin_gibbs_boundary_response (fam.seat v) m m' b B
    hcomp hb i

/-- **Uniform spatial clustering:** with per-volume distances
and locality, magnetization profiles whose forcing agrees
within distance `R` differ by at most `2 * α ^ R` at every
volume — the decay rate in distance is volume-independent. -/
theorem UniformDobrushinFamily.spatial_clustering
    (fam : UniformDobrushinFamily (C := C) (α := α)) (v : κ)
    (dist : ι v → ι v → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_triangle : ∀ i j k,
      dist i k ≤ dist i j + dist j k)
    (hlocal : ∀ i j, 1 < dist i j → C v i j = 0)
    (m m' b : ι v → ℝ)
    (hm : ∀ j, |m j| ≤ 1) (hm' : ∀ j, |m' j| ≤ 1)
    (i₀ : ι v) (R : ℕ)
    (hcomp : ∀ i, |m i - m' i|
      ≤ (∑ j, C v i j * |m j - m' j|) + b i)
    (hb : ∀ j, dist i₀ j < R → b j = 0) :
    |m i₀ - m' i₀| ≤ 2 * α ^ R :=
  dobrushin_spatial_clustering_magnetization (fam.seat v) dist
    hdist_self hdist_triangle hlocal m m' b hm hm' i₀ R hcomp hb

/-- **Uniform sweep threshold:** one number of sweeps `N`
brings forced iterations within `ε` at *every* volume of the
family simultaneously (starts differing by at most the same
`M`). `N` depends on `α, M, ε` only. -/
theorem UniformDobrushinFamily.eventually_uniform
    (fam : UniformDobrushinFamily (C := C) (α := α))
    (hα0 : 0 ≤ α) (hα1 : α < 1) (M : ℝ)
    (b g g' : ∀ v, ι v → ℝ)
    (hM : ∀ v j, |g v j - g' v j| ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ v, ∀ n ≥ N, ∀ i,
      |dobrushinAffineIter (C v) (b v) n (g v) i
          - dobrushinAffineIter (C v) (b v) n (g' v) i| < ε := by
  have htend : Filter.Tendsto (fun n : ℕ => α ^ n * M)
      Filter.atTop (nhds 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1
    simpa using hpow.mul_const M
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend ε hε
  refine ⟨N, fun v n hn i => ?_⟩
  have hdist := hN n hn
  rw [dist_eq_norm, Real.norm_eq_abs, sub_zero] at hdist
  exact lt_of_le_of_lt
    (dobrushinAffineIter_abs_sub_le_pow (fam.seat v) (b v)
      (g v) (g' v) M (hM v) n i)
    (lt_of_le_of_lt (le_abs_self _) hdist)

end UniformFamily

/-! ## `tanh` is `1`-Lipschitz -/

theorem dobrushin_hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 / (Real.cosh x) ^ 2) x := by
  have h : Real.tanh = fun x => Real.sinh x / Real.cosh x := by
    funext x
    rw [Real.tanh_eq_sinh_div_cosh]
  rw [h]
  have hc : Real.cosh x ≠ 0 := ne_of_gt (Real.cosh_pos x)
  have hd := (Real.hasDerivAt_sinh x).div
    (Real.hasDerivAt_cosh x) hc
  convert hd using 1
  field_simp
  have h2 := Real.cosh_sq_sub_sinh_sq x
  nlinarith [h2]

theorem dobrushin_continuous_tanh : Continuous Real.tanh := by
  have h : Real.tanh = fun x => Real.sinh x / Real.cosh x := by
    funext x
    rw [Real.tanh_eq_sinh_div_cosh]
  rw [h]
  apply Continuous.div
  · exact (Real.contDiff_sinh (n := 1)).continuous
  · exact (Real.contDiff_cosh (n := 1)).continuous
  · intro x
    exact ne_of_gt (Real.cosh_pos x)

/-- `tanh` is `1`-Lipschitz: derivative `1 / cosh² ≤ 1`. This
is why the interdependence matrix of the conditional-mean
specification is `C i j = |J i j|` with no extra constant. -/
theorem dobrushin_abs_tanh_sub_le (a b : ℝ) :
    |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  have hbound : ∀ x : ℝ, ‖(1 : ℝ) / (Real.cosh x) ^ 2‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs, abs_div, abs_one]
    have hcosh : (1 : ℝ) ≤ (Real.cosh x) ^ 2 := by
      have h2 := Real.cosh_sq_sub_sinh_sq x
      nlinarith [sq_nonneg (Real.sinh x)]
    rw [abs_of_pos (by positivity : (0 : ℝ) < (Real.cosh x) ^ 2)]
    exact div_le_one_of_le₀ hcosh (by positivity)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.univ) (f := Real.tanh)
    (f' := fun x => 1 / (Real.cosh x) ^ 2) (C := 1)
    (fun x _ => (dobrushin_hasDerivAt_tanh x).hasDerivWithinAt)
    (fun x _ => hbound x) convex_univ (Set.mem_univ b)
    (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using h

theorem dobrushin_tanh_one_gt_half : (1 : ℝ) / 2 < Real.tanh 1 := by
  rw [Real.tanh_eq]
  have he : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
  have hpos : (0 : ℝ) < Real.exp 1 + Real.exp (-1) := by
    positivity
  rw [lt_div_iff₀ hpos]
  have h3 : 3 * Real.exp (-1) < Real.exp 1 := by
    rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos 1)]
    nlinarith [he, Real.exp_pos 1]
  linarith

/-! ## The conditional-mean model: comparison derived -/

section MeanMap

variable {ι : Type*} [Fintype ι] [Nonempty ι]
  {J : ι → ι → ℝ} {α : ℝ}

/-- Local field at site `i` for profile `m` and external field
`h`: `∑ j, J i j * m j + h i`. -/
def dobrushinField (J : ι → ι → ℝ) (h m : ι → ℝ) (i : ι) : ℝ :=
  (∑ j, J i j * m j) + h i

/-- Conditional-mean (mean-field) map: `m i ↦ tanh (field)`.
Fixed points are the self-consistent magnetization profiles of
the specification with couplings `J` and field `h`. -/
noncomputable def dobrushinMeanMap (J : ι → ι → ℝ) (h : ι → ℝ) :
    (ι → ℝ) → (ι → ℝ) :=
  fun m i => Real.tanh (dobrushinField J h m i)

omit [Nonempty ι] in
theorem dobrushinMeanMap_apply (h m : ι → ℝ) (i : ι) :
    dobrushinMeanMap J h m i
      = Real.tanh ((∑ j, J i j * m j) + h i) := rfl

omit [Nonempty ι] in
theorem dobrushinMeanMap_abs_lt_one (h m : ι → ℝ) (i : ι) :
    |dobrushinMeanMap J h m i| < 1 :=
  Real.abs_tanh_lt_one _

omit [Nonempty ι] in
/-- **Comparison derived for the mean map:** changing the
profile and the field changes the conditional mean at `i` by
at most `∑ j, |J i j| * |m j - m' j| + |h i - h' i|`. So
`C i j = |J i j|` is an interdependence matrix for this
specification. -/
theorem dobrushinMeanMap_sub_le (h h' m m' : ι → ℝ) (i : ι) :
    |dobrushinMeanMap J h m i - dobrushinMeanMap J h' m' i|
      ≤ (∑ j, |J i j| * |m j - m' j|) + |h i - h' i| := by
  calc |dobrushinMeanMap J h m i - dobrushinMeanMap J h' m' i|
      ≤ |dobrushinField J h m i - dobrushinField J h' m' i| :=
        dobrushin_abs_tanh_sub_le _ _
    _ = |(∑ j, J i j * (m j - m' j)) + (h i - h' i)| := by
        congr 1
        have hsum : (∑ j, J i j * (m j - m' j))
            = (∑ j, J i j * m j) - (∑ j, J i j * m' j) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          ring
        unfold dobrushinField
        linarith [hsum]
    _ ≤ |∑ j, J i j * (m j - m' j)| + |h i - h' i| :=
        abs_add_le _ _
    _ ≤ (∑ j, |J i j| * |m j - m' j|) + |h i - h' i| := by
        apply add_le_add _ le_rfl
        calc |∑ j, J i j * (m j - m' j)|
            ≤ ∑ j, |J i j * (m j - m' j)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j, |J i j| * |m j - m' j| := by
              apply Finset.sum_congr rfl
              intro j _
              rw [abs_mul]

omit [Nonempty ι] in
/-- Couplings with zero diagonal and row sums of `|J|` at most
`α < 1` inhabit the Dobrushin seat at `C i j = |J i j|`. -/
theorem dobrushinSeat_of_abs_row_sum
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hdiag : ∀ i, J i i = 0)
    (hrow : ∀ i, ∑ j, |J i j| ≤ α) :
    DobrushinSeat (fun i j => |J i j|) α where
  alpha_nonneg := hα0
  alpha_lt_one := hα1
  inter_nonneg i j := abs_nonneg _
  inter_diag i := by rw [hdiag i]; simp
  row_sum_le := hrow

/-- **Uniqueness of the self-consistent profile:** under the
Dobrushin row-sum condition the mean map has at most one
fixed point. -/
theorem dobrushinMeanMap_unique_fixed
    (seat : DobrushinSeat (fun i j => |J i j|) α) (h : ι → ℝ)
    (m m' : ι → ℝ)
    (hm : dobrushinMeanMap J h m = m)
    (hm' : dobrushinMeanMap J h m' = m') :
    m = m' := by
  apply dobrushin_gibbs_unique_of_comparison seat
  intro i
  have hle := dobrushinMeanMap_sub_le (J := J) h h m m' i
  rw [hm, hm'] at hle
  simpa using hle

/-- **Existence of the self-consistent profile** under the
row-sum condition: the mean map is a contraction in the sup
norm (pointwise bound `α * dist`), so Banach applies. -/
theorem dobrushinMeanMap_exists_fixed
    (seat : DobrushinSeat (fun i j => |J i j|) α) (h : ι → ℝ) :
    ∃ m, dobrushinMeanMap J h m = m := by
  have hcontr : ContractingWith (Real.toNNReal α)
      (dobrushinMeanMap J h) := by
    constructor
    · rw [Real.toNNReal_lt_one]
      exact seat.alpha_lt_one
    · apply LipschitzWith.of_dist_le_mul
      intro m m'
      rw [Real.coe_toNNReal α seat.alpha_nonneg]
      rw [dist_pi_le_iff
        (mul_nonneg seat.alpha_nonneg dist_nonneg)]
      intro i
      rw [Real.dist_eq]
      calc |dobrushinMeanMap J h m i
            - dobrushinMeanMap J h m' i|
          ≤ (∑ j, |J i j| * |m j - m' j|) + |h i - h i| :=
            dobrushinMeanMap_sub_le h h m m' i
        _ = ∑ j, |J i j| * |m j - m' j| := by simp
        _ ≤ α * dist m m' := by
            apply dobrushin_sum_mul_abs_le seat
              (fun j => m j - m' j) (dist m m') _ i
            intro j
            rw [← Real.dist_eq]
            exact dist_le_pi_dist m m' j
  obtain ⟨m, hm, -, -⟩ := hcontr.exists_fixedPoint
    (fun _ => 0) (by simp [edist_dist])
  exact ⟨m, hm.eq⟩

/-- **Exists-unique self-consistent profile** under the
Dobrushin row-sum condition: existence and uniqueness of the
conditional-mean Gibbs profile, on any finite lattice whose
couplings satisfy the row-sum bound. -/
theorem dobrushinMeanMap_existsUnique_fixed
    (seat : DobrushinSeat (fun i j => |J i j|) α) (h : ι → ℝ) :
    ∃! m, dobrushinMeanMap J h m = m := by
  obtain ⟨m, hm⟩ := dobrushinMeanMap_exists_fixed seat h
  exact ⟨m, hm, fun m' hm' =>
    dobrushinMeanMap_unique_fixed seat h m' m hm' hm⟩

/-- **Field response, uniform in volume:** fixed points for
fields differing by at most `B` differ by at most
`B / (1 - α)` at every site. -/
theorem dobrushinMeanMap_field_response
    (seat : DobrushinSeat (fun i j => |J i j|) α)
    (h h' m m' : ι → ℝ) (B : ℝ)
    (hm : dobrushinMeanMap J h m = m)
    (hm' : dobrushinMeanMap J h' m' = m')
    (hb : ∀ i, |h i - h' i| ≤ B) (i : ι) :
    |m i - m' i| ≤ B / (1 - α) := by
  apply dobrushin_gibbs_boundary_response seat m m'
    (fun i => |h i - h' i|) B _ hb i
  intro i
  have hle := dobrushinMeanMap_sub_le (J := J) h h' m m' i
  rw [hm, hm'] at hle
  exact hle

/-- **Spatial clustering for the mean map:** with local
couplings (`J i j = 0` at distance `> 1`), fixed points for
fields agreeing within distance `R` of `i₀` differ at `i₀` by
at most `2 * α ^ R` — boundary influence decays exponentially
in distance, uniformly in the volume. -/
theorem dobrushinMeanMap_spatial_clustering
    (seat : DobrushinSeat (fun i j => |J i j|) α)
    (dist : ι → ι → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_triangle : ∀ i j k,
      dist i k ≤ dist i j + dist j k)
    (hlocal : ∀ i j, 1 < dist i j → J i j = 0)
    (h h' m m' : ι → ℝ)
    (hm : dobrushinMeanMap J h m = m)
    (hm' : dobrushinMeanMap J h' m' = m')
    (i₀ : ι) (R : ℕ)
    (hagree : ∀ j, dist i₀ j < R → h j = h' j) :
    |m i₀ - m' i₀| ≤ 2 * α ^ R := by
  apply dobrushin_spatial_clustering_magnetization seat dist
    hdist_self hdist_triangle
    (fun i j hij => by rw [hlocal i j hij]; simp)
    m m' (fun i => |h i - h' i|)
    (fun j => by
      have := dobrushinMeanMap_abs_lt_one (J := J) h m j
      rw [hm] at this
      exact this.le)
    (fun j => by
      have := dobrushinMeanMap_abs_lt_one (J := J) h' m' j
      rw [hm'] at this
      exact this.le)
    i₀ R
  · intro i
    have hle := dobrushinMeanMap_sub_le (J := J) h h' m m' i
    rw [hm, hm'] at hle
    exact hle
  · intro j hj
    rw [hagree j hj]
    simp

/-- **Iteration converges at rate `α ^ n`:** mean-map iterates
from any start approach the fixed point geometrically,
uniformly in the volume. -/
theorem dobrushinMeanMap_iterate_abs_sub_le_pow
    (seat : DobrushinSeat (fun i j => |J i j|) α)
    (h m₀ m : ι → ℝ) (M : ℝ)
    (hm : dobrushinMeanMap J h m = m)
    (hM : ∀ j, |m₀ j - m j| ≤ M) (n : ℕ) (i : ι) :
    |(dobrushinMeanMap J h)^[n] m₀ i - m i| ≤ α ^ n * M := by
  induction n generalizing i with
  | zero => simpa using hM i
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hle := dobrushinMeanMap_sub_le (J := J) h h
        ((dobrushinMeanMap J h)^[n] m₀) m i
      rw [hm] at hle
      calc |dobrushinMeanMap J h
              ((dobrushinMeanMap J h)^[n] m₀) i - m i|
          ≤ (∑ j, |J i j|
              * |(dobrushinMeanMap J h)^[n] m₀ j - m j|)
            + |h i - h i| := hle
        _ = ∑ j, |J i j|
              * |(dobrushinMeanMap J h)^[n] m₀ j - m j| := by
            simp
        _ ≤ α * (α ^ n * M) :=
            dobrushin_sum_mul_abs_le seat _ _ (fun j => ih j) i
        _ = α ^ (n + 1) * M := by rw [pow_succ']; ring

/-! ## Single-site conditional means and influence -/

omit [Nonempty ι] in
/-- Single-site conditional mean given neighbour spins `σ`:
`tanh` of the local field. This is the conditional expectation
of the spin at `i` for the specification with couplings `J`. -/
noncomputable def dobrushinConditionalMean (J : ι → ι → ℝ) (h : ι → ℝ)
    (σ : ι → Bool) (i : ι) : ℝ :=
  Real.tanh ((∑ j, J i j * isingSpin (σ j)) + h i)

omit [Nonempty ι] in
theorem dobrushinConditionalMean_abs_lt_one
    (h : ι → ℝ) (σ : ι → Bool) (i : ι) :
    |dobrushinConditionalMean J h σ i| < 1 :=
  Real.abs_tanh_lt_one _

omit [Nonempty ι] in
/-- **Influence bound:** flipping the spin at site `k` (two
configurations agreeing off `k`) changes the conditional mean
at `i` by at most `2 * |J i k|`. Half of that — the
total-variation influence of `k` on the conditional law at
`i` — is at most `|J i k|`, the interdependence entry. -/
theorem dobrushinConditionalMean_flip_le
    (h : ι → ℝ) (σ τ : ι → Bool) (i k : ι)
    (hagree : ∀ j, j ≠ k → σ j = τ j) :
    |dobrushinConditionalMean J h σ i
        - dobrushinConditionalMean J h τ i|
      ≤ 2 * |J i k| := by
  have hfield : ((∑ j, J i j * isingSpin (σ j)) + h i)
        - ((∑ j, J i j * isingSpin (τ j)) + h i)
      = J i k * (isingSpin (σ k) - isingSpin (τ k)) := by
    have hsum : (∑ j, J i j * isingSpin (σ j))
          - (∑ j, J i j * isingSpin (τ j))
        = ∑ j, J i j * (isingSpin (σ j) - isingSpin (τ j)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hsingle : (∑ j, J i j
          * (isingSpin (σ j) - isingSpin (τ j)))
        = J i k * (isingSpin (σ k) - isingSpin (τ k)) := by
      apply Finset.sum_eq_single k
      · intro j _ hj
        rw [hagree j hj]
        simp
      · simp
    linarith [hsum, hsingle]
  calc |dobrushinConditionalMean J h σ i
        - dobrushinConditionalMean J h τ i|
      ≤ |((∑ j, J i j * isingSpin (σ j)) + h i)
          - ((∑ j, J i j * isingSpin (τ j)) + h i)| :=
        dobrushin_abs_tanh_sub_le _ _
    _ = |J i k| * |isingSpin (σ k) - isingSpin (τ k)| := by
        rw [hfield, abs_mul]
    _ ≤ |J i k| * 2 := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        calc |isingSpin (σ k) - isingSpin (τ k)|
            ≤ |isingSpin (σ k)| + |isingSpin (τ k)| :=
              abs_sub _ _
          _ = 2 := by rw [isingSpin_abs, isingSpin_abs]; norm_num
    _ = 2 * |J i k| := by ring

omit [Nonempty ι] in
/-- Total-variation form of the influence bound: half the
conditional-mean change under a flip at `k` is at most the
interdependence entry `|J i k|`. -/
theorem dobrushinConditionalMean_half_flip_le
    (h : ι → ℝ) (σ τ : ι → Bool) (i k : ι)
    (hagree : ∀ j, j ≠ k → σ j = τ j) :
    (1 / 2) * |dobrushinConditionalMean J h σ i
        - dobrushinConditionalMean J h τ i|
      ≤ |J i k| := by
  have h := dobrushinConditionalMean_flip_le (J := J) h σ τ i k
    hagree
  linarith

omit [Nonempty ι] in
/-- Properness: with `J i i = 0` the conditional mean at `i`
does not depend on the spin at `i` itself — the zero diagonal
of the interdependence matrix. -/
theorem dobrushinConditionalMean_self_independent
    (h : ι → ℝ) (σ τ : ι → Bool) (i : ι)
    (hdiag : J i i = 0)
    (hagree : ∀ j, j ≠ i → σ j = τ j) :
    dobrushinConditionalMean J h σ i
      = dobrushinConditionalMean J h τ i := by
  unfold dobrushinConditionalMean
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i
  · subst hj
    rw [hdiag, zero_mul, zero_mul]
  · rw [hagree j hj]

end MeanMap

/-! ## The seat is inhabited at weak coupling -/

/-- Weak two-site coupling: `1/2` off-diagonal. -/
noncomputable def dobrushinWeakJ (i j : Bool) : ℝ := if i = j then 0 else 1 / 2

theorem dobrushinWeakJ_row_sum (i : Bool) :
    ∑ j, |dobrushinWeakJ i j| = 1 / 2 := by
  cases i <;> simp [dobrushinWeakJ]

/-- The weak two-site coupling inhabits the Dobrushin seat at
`α = 1/2`: genuinely coupled, row sum below `1`. -/
theorem dobrushinWeakJ_seat :
    DobrushinSeat (fun i j => |dobrushinWeakJ i j|) (1 / 2) :=
  dobrushinSeat_of_abs_row_sum (by norm_num) (by norm_num)
    (fun i => by simp [dobrushinWeakJ])
    (fun i => le_of_eq (dobrushinWeakJ_row_sum i))

/-! ## Kill: strong coupling, and sharpness at `α = 1` -/

/-- Strong two-site coupling: `2` off-diagonal, zero diagonal. -/
def dobrushinStrongJ (i j : Bool) : ℝ := if i = j then 0 else 2

theorem dobrushinStrongJ_diag (i : Bool) :
    dobrushinStrongJ i i = 0 := by simp [dobrushinStrongJ]

theorem dobrushinStrongJ_row_sum (i : Bool) :
    ∑ j, |dobrushinStrongJ i j| = 2 := by
  cases i <;> simp [dobrushinStrongJ]

/-- **Kill: strong coupling inhabits no Dobrushin seat** with
`α < 1`; only the row-sum condition fails (nonnegative, zero
diagonal hold). -/
theorem dobrushinStrongJ_not_seat {α : ℝ} (hα : α < 1) :
    ¬ DobrushinSeat (fun i j => |dobrushinStrongJ i j|) α := by
  intro seat
  have h := seat.row_sum_le true
  rw [dobrushinStrongJ_row_sum] at h
  linarith

/-- A nonzero self-consistent magnetization at strong
coupling: `a ∈ (1/2, 1)` with `a = tanh (2a)`, by the
intermediate value theorem (`tanh 1 > 1/2`, `tanh 2 < 1`). -/
theorem dobrushin_exists_tanh_two_mul_eq :
    ∃ a : ℝ, 1 / 2 < a ∧ a < 1 ∧ a = Real.tanh (2 * a) := by
  set f : ℝ → ℝ := fun x => Real.tanh (2 * x) - x with hf
  have hcont : Continuous f := by
    apply Continuous.sub _ continuous_id
    exact dobrushin_continuous_tanh.comp
      (continuous_const.mul continuous_id)
  have hf_half : (0 : ℝ) < f (1 / 2) := by
    have h : f (1 / 2) = Real.tanh 1 - 1 / 2 := by
      simp [hf]
    rw [h]
    linarith [dobrushin_tanh_one_gt_half]
  have hf_one : f 1 < 0 := by
    have h : f 1 = Real.tanh 2 - 1 := by simp [hf]
    rw [h]
    have := Real.tanh_lt_one (2 : ℝ)
    linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f (1 / 2)) :=
    ⟨hf_one.le, hf_half.le⟩
  obtain ⟨a, ha, hfa⟩ := intermediate_value_Icc'
    (by norm_num : (1 : ℝ) / 2 ≤ 1) hcont.continuousOn hmem
  have hfa' : Real.tanh (2 * a) - a = 0 := hfa
  refine ⟨a, ?_, ?_, by linarith [hfa']⟩
  · rcases eq_or_lt_of_le ha.1 with h | h
    · exfalso
      rw [← h] at hfa'
      have : Real.tanh (2 * (1 / 2 : ℝ)) - 1 / 2 = 0 := hfa'
      simp at this
      linarith [dobrushin_tanh_one_gt_half, this]
    · exact h
  · rcases eq_or_lt_of_le ha.2 with h | h
    · exfalso
      rw [h] at hfa'
      have ht := Real.tanh_lt_one (2 : ℝ)
      simp at hfa'
      linarith
    · exact h

/-- Local field of a constant profile `a` at strong coupling
is `2 * a` at every site. -/
theorem dobrushinStrongJ_field_const (a : ℝ) (i : Bool) :
    (∑ j, dobrushinStrongJ i j * a) = 2 * a := by
  cases i <;> simp [dobrushinStrongJ]

/-- **Kill: three self-consistent profiles at strong
coupling.** With `a ∈ (1/2, 1)`, `a = tanh (2a)`, the constant
profiles `a`, `-a`, and `0` are three distinct fixed points of
the strong-coupling mean map at zero field. Uniqueness fails
exactly where the Dobrushin row sum `2` leaves the seat. -/
theorem dobrushinStrongJ_three_fixed :
    ∃ a : ℝ, 1 / 2 < a ∧ a < 1
      ∧ dobrushinMeanMap dobrushinStrongJ (fun _ => 0)
          (fun _ => a) = (fun _ => a)
      ∧ dobrushinMeanMap dobrushinStrongJ (fun _ => 0)
          (fun _ => -a) = (fun _ => -a)
      ∧ dobrushinMeanMap dobrushinStrongJ (fun _ => 0)
          (fun _ => 0) = (fun _ => 0)
      ∧ (fun _ : Bool => a) ≠ (fun _ => -a)
      ∧ (fun _ : Bool => a) ≠ (fun _ => 0) := by
  obtain ⟨a, ha_half, ha_one, ha⟩ :=
    dobrushin_exists_tanh_two_mul_eq
  have hplus : dobrushinMeanMap dobrushinStrongJ (fun _ => 0)
      (fun _ => a) = (fun _ => a) := by
    funext i
    rw [dobrushinMeanMap_apply, dobrushinStrongJ_field_const]
    simp only [add_zero]
    exact ha.symm
  have hminus : dobrushinMeanMap dobrushinStrongJ (fun _ => 0)
      (fun _ => -a) = (fun _ => -a) := by
    funext i
    rw [dobrushinMeanMap_apply, dobrushinStrongJ_field_const]
    simp only [add_zero]
    have h2 : (2 : ℝ) * -a = -(2 * a) := by ring
    rw [h2, Real.tanh_neg, ← ha]
  have hzero : dobrushinMeanMap dobrushinStrongJ (fun _ => 0)
      (fun _ => 0) = (fun _ => 0) := by
    funext i
    rw [dobrushinMeanMap_apply, dobrushinStrongJ_field_const]
    simp
  refine ⟨a, ha_half, ha_one, hplus, hminus, hzero, ?_, ?_⟩
  · intro hcon
    have := congrFun hcon true
    linarith
  · intro hcon
    have := congrFun hcon true
    linarith

/-- **Kill: uniqueness fails at strong coupling** — it is not
the case that any two fixed points of the strong-coupling mean
map are equal. The `α < 1` row-sum hypothesis cannot be
dropped. -/
theorem dobrushinStrongJ_not_unique :
    ¬ ∀ m m' : Bool → ℝ,
      dobrushinMeanMap dobrushinStrongJ (fun _ => 0) m = m →
      dobrushinMeanMap dobrushinStrongJ (fun _ => 0) m' = m' →
      m = m' := by
  intro huniq
  obtain ⟨a, ha_half, -, hplus, -, hzero, -, hne⟩ :=
    dobrushinStrongJ_three_fixed
  exact hne (huniq _ _ hplus hzero)

/-- **Kill: no clustering at strong coupling.** Iteration from
the `a` profile stays at `a`, so its distance to the `0`
profile is `a > 1/2` at every sweep; no geometric bound
`K * r ^ n` with `r < 1` holds. -/
theorem dobrushinStrongJ_no_geometric_bound
    (K r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ¬ ∃ a : ℝ, 1 / 2 < a
      ∧ dobrushinMeanMap dobrushinStrongJ (fun _ => 0)
          (fun _ => a) = (fun _ => a)
      ∧ ∀ n : ℕ,
        |(dobrushinMeanMap dobrushinStrongJ (fun _ => 0))^[n]
            (fun _ => a) true - 0| ≤ K * r ^ n := by
  rintro ⟨a, ha_half, hplus, hbound⟩
  have hiter : ∀ n : ℕ,
      (dobrushinMeanMap dobrushinStrongJ (fun _ => 0))^[n]
          (fun _ => a) = (fun _ => a) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply', ih, hplus]
  have htend : Filter.Tendsto (fun n : ℕ => K * r ^ n)
      Filter.atTop (nhds 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul K
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend a (by linarith)
  have hdist := hN N le_rfl
  rw [dist_eq_norm, Real.norm_eq_abs, sub_zero] at hdist
  have hb := hbound N
  rw [hiter N] at hb
  simp only [sub_zero] at hb
  rw [abs_of_pos (by linarith : (0 : ℝ) < a)] at hb
  linarith [hb, lt_of_le_of_lt (le_abs_self (K * r ^ N)) hdist]

/-- Two-site swap interdependence: row sum exactly `1`, zero
diagonal — the boundary of the Dobrushin seat. -/
def dobrushinSwapC (i j : Bool) : ℝ := if i = j then 0 else 1

theorem dobrushinSwapC_row_sum (i : Bool) :
    ∑ j, dobrushinSwapC i j = 1 := by
  cases i <;> simp [dobrushinSwapC]

theorem dobrushinSwapC_apply_const (t : ℝ) (i : Bool) :
    dobrushinApply dobrushinSwapC (fun _ => t) i = t := by
  cases i <;> simp [dobrushinApply, dobrushinSwapC]

/-- **Kill: `α = 1` is sharp.** The swap matrix (row sum
exactly `1`) fixes every constant profile, so forced-equation
uniqueness fails at `α = 1` even with zero diagonal: the strict
inequality `α < 1` is load-bearing. -/
theorem dobrushinSwapC_not_unique :
    ¬ ∀ f g : Bool → ℝ,
      (∀ i, f i = dobrushinApply dobrushinSwapC f i) →
      (∀ i, g i = dobrushinApply dobrushinSwapC g i) →
      f = g := by
  intro huniq
  have h := huniq (fun _ => 1) (fun _ => 0)
    (fun i => by rw [dobrushinSwapC_apply_const])
    (fun i => by rw [dobrushinSwapC_apply_const])
  have := congrFun h true
  norm_num at this

/-! ## The seat, assembled -/

section Assembled

variable {ι : Type*} [Fintype ι] [Nonempty ι]
  {J : ι → ι → ℝ} {α : ℝ}

/-- **Dobrushin uniqueness seat, assembled:** under the
row-sum condition `∑ j, |J i j| ≤ α < 1` (packaged as the
seat at `C i j = |J i j|`) — a unique self-consistent
conditional-mean profile exists for every field, field
perturbations move it by at most `B / (1 - α)` uniformly in
the volume, iteration converges at rate `α ^ n`, and local
field agreement within distance `R` gives spatial clustering
`2 * α ^ R`. Finite lattice only; no infinite-volume or
continuum claim. -/
theorem dobrushinUniquenessSeat_assembled
    (seat : DobrushinSeat (fun i j => |J i j|) α)
    (dist : ι → ι → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_triangle : ∀ i j k,
      dist i k ≤ dist i j + dist j k)
    (hlocal : ∀ i j, 1 < dist i j → J i j = 0) :
    (∀ h : ι → ℝ, ∃! m, dobrushinMeanMap J h m = m)
      ∧ (∀ (h h' m m' : ι → ℝ) (B : ℝ),
          dobrushinMeanMap J h m = m →
          dobrushinMeanMap J h' m' = m' →
          (∀ i, |h i - h' i| ≤ B) →
          ∀ i, |m i - m' i| ≤ B / (1 - α))
      ∧ (∀ (h m₀ m : ι → ℝ) (M : ℝ),
          dobrushinMeanMap J h m = m →
          (∀ j, |m₀ j - m j| ≤ M) →
          ∀ (n : ℕ) (i : ι),
            |(dobrushinMeanMap J h)^[n] m₀ i - m i|
              ≤ α ^ n * M)
      ∧ (∀ (h h' m m' : ι → ℝ),
          dobrushinMeanMap J h m = m →
          dobrushinMeanMap J h' m' = m' →
          ∀ (i₀ : ι) (R : ℕ),
            (∀ j, dist i₀ j < R → h j = h' j) →
            |m i₀ - m' i₀| ≤ 2 * α ^ R) :=
  ⟨fun h => dobrushinMeanMap_existsUnique_fixed seat h,
    fun h h' m m' B hm hm' hb i =>
      dobrushinMeanMap_field_response seat h h' m m' B hm hm'
        hb i,
    fun h m₀ m M hm hM n i =>
      dobrushinMeanMap_iterate_abs_sub_le_pow seat h m₀ m M hm
        hM n i,
    fun h h' m m' hm hm' i₀ R hagree =>
      dobrushinMeanMap_spatial_clustering seat dist hdist_self
        hdist_triangle hlocal h h' m m' hm hm' i₀ R hagree⟩

end Assembled

end ThetLogos
