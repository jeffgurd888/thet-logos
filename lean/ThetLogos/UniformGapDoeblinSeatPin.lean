import ThetLogos.FiniteVolumeClusteringSeatPin

/-!
# ThetLogos.UniformGapDoeblinSeatPin

Uniform-in-volume transfer contraction **derived** from a Doeblin
minorization, on a finite Markov seat, extending
`FiniteVolumeClusteringSeatPin`. That module *assumes* the
centered-observable contraction
`|(T F) ω| ≤ (1 - δ) · C` as its gap hypothesis and derives
exponential clustering from it, with `δ` allowed to depend on the
volume. Here the contraction is instead proved from a Markov
kernel, and the minorization constant is one fixed `ε` shared by a
whole family of volumes, so the clustering rate is uniform in the
volume parameter.

**Seat.** A finite nonempty configuration space `Ω` with the
predecessor Gibbs expectation `interactingScalarFVExpect S V g`
and Gibbs probability `fvGibbsProb S V g ω = weight / Z`. A Markov
kernel `P : Ω → Ω → ℝ` acts on observables by
`(markovTransfer P F) ω = ∑ y, P ω y * F y`. A
`DoeblinMinorizationSeat S V g P ε` packages: `0 < ε ≤ 1`; `P`
nonnegative with row sums `1`; Gibbs stationarity
`∑ ω, π ω * P ω y = π y`; and the Doeblin minorization against the
stationary Gibbs law itself, `ε * π y ≤ P ω y` for all `ω, y`.
Minorization against the stationary law is the load-bearing
choice: the minorized piece then contributes exactly
`ε * ⟨F⟩`, which vanishes on centered observables.

**Proved here (finite Markov seat only):** the Doeblin
decomposition `(T F) ω = ε * ⟨F⟩ + ∑ y, (P ω y - ε * π y) * F y`
with residual row mass exactly `1 - ε`; hence the transfer
contraction `|(T F) ω| ≤ (1 - ε) * C` for centered `F` bounded by
`C`, and `|(T F) ω - ⟨F⟩| ≤ (1 - ε) * C` when the fluctuation is
bounded by `C`. So a minorized kernel inhabits the predecessor's
`FiniteVolumeTransferGapSeat` at `δ = ε` — the gap hypothesis is
discharged, not assumed. The mixture kernel
`(1 - α) · identity + α · π` inhabits the seat at `ε = α`
(`α = 1` is pure resampling from `π`).

**Uniform in volume:** a `UniformDoeblinFamily` is a family of
finite volumes indexed by a parameter `ι` (each with its own
configuration space, action, interaction, coupling, and kernel)
all minorized at the *same* `ε`. Every volume then has the same
gap seat `δ = ε`, the same iterate contraction `(1 - ε)ⁿ`, and
the same clustering bound
`|connected correlation at separation n| ≤ 4 * C * D * exp (-(ε * n))`,
with an `ε`-form separation threshold `N` that works for all
volumes at once. Uniformity is exactly the shared `ε`; nothing
about the volumes' sizes enters the rate.

**Kills (proved, not just named):** no minorization, no
contraction. The identity kernel on the two-state seat is
stochastic and Gibbs-stationary but minorized for **no** `ε > 0`,
and its spin connected correlation is exactly `1` at every
separation (predecessor kill, transported). And per-volume
minorization does **not** uniformize: the mixture family with
`α_v = 1 / (v + 2)` is minorized at each volume, yet admits no
uniform `ε > 0` and no uniform one-step contraction factor
`q < 1` — the shared-`ε` hypothesis is load-bearing.

**Duplication check.** `DoeblinGap` is a different seat: the
lattice gauge transfer form/spectrum at general `(G, ρ)`, with
explicit modulus `δ₀(β, N) = exp (-6 * actionBound β)` that
*decays* in the lattice size `N`; it proves no uniform-in-volume
bound and no finite-Markov observable contraction or clustering.
`ThermalizationBridgePin` contracts the `L¹` distance of
*distributions* for a single channel; it has no volume family, no
Gibbs-expectation transfer seat, and no connected-correlation
clustering. `FiniteVolumeClusteringSeatPin` assumes the
contraction this module derives. The joint here — Gibbs
minorization ⇒ centered sup-norm contraction ⇒ gap seat, at one
`ε` uniform over a volume family, with clustering — is new.

**Frontier / not claimed:** deriving minorization (uniform or
otherwise) for any concrete interacting/lattice transfer kernel;
that a physical volume family satisfies the shared-`ε`
hypothesis; infinite-volume or thermodynamic limit; continuum
limit, continuum distance, or a continuum mass gap; Yang–Mills;
Clay. Finite Markov kernels, finite separation, minorization
hypothesised uniformly — that is the whole face. In particular
this is **not** a continuum mass gap: `ε` is a finite-seat
minorization constant, and whether any continuum theory inherits
a positive limit of such constants is exactly what is not shown.

**Grade: NO CLAIM · dials 1/4, move 0.**
-/

namespace ThetLogos

section DoeblinSeat

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] (S V : Ω → ℝ) (g : ℝ)

/-! ## The Gibbs probability and the Markov transfer operator -/

/-- Gibbs probability of a configuration: weight over partition
function. This is the stationary law the minorization is taken
against. -/
noncomputable def fvGibbsProb (ω : Ω) : ℝ :=
  interactingScalarFVWeight S V g ω
    / interactingScalarFVPartition S V g

theorem fvGibbsProb_pos (ω : Ω) : 0 < fvGibbsProb S V g ω :=
  div_pos (interactingScalarFVWeight_pos S V g ω)
    (interactingScalarFVPartition_pos S V g)

theorem fvGibbsProb_sum_one : ∑ ω, fvGibbsProb S V g ω = 1 := by
  unfold fvGibbsProb
  rw [← Finset.sum_div]
  exact div_self (interactingScalarFVPartition_ne_zero S V g)

omit [Nonempty Ω] in
/-- The Gibbs expectation is the `π`-weighted sum. -/
theorem fvExpect_eq_sum_gibbsProb (F : Ω → ℝ) :
    interactingScalarFVExpect S V g F
      = ∑ ω, fvGibbsProb S V g ω * F ω := by
  unfold interactingScalarFVExpect fvGibbsProb
    interactingScalarFVPartition
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ω _
  ring

/-- Markov transfer operator of a kernel `P` on observables:
`(T F) ω = ∑ y, P ω y * F y`. -/
noncomputable def markovTransfer (P : Ω → Ω → ℝ) :
    Module.End ℝ (Ω → ℝ) where
  toFun F ω := ∑ y, P ω y * F y
  map_add' F G := by
    funext ω
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c F := by
    funext ω
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring

omit [Nonempty Ω] in
theorem markovTransfer_apply (P : Ω → Ω → ℝ) (F : Ω → ℝ) (ω : Ω) :
    (markovTransfer P F) ω = ∑ y, P ω y * F y := rfl

/-! ## The Doeblin minorization seat -/

/-- **Doeblin minorization seat.** The kernel `P` is stochastic,
Gibbs-stationary, and minorized against the Gibbs law at level
`ε`: every transition resamples at least an `ε`-share of `π`,
from every starting configuration. The minorization and
stationarity are hypotheses on the face; the contraction below
is derived from them. -/
structure DoeblinMinorizationSeat (P : Ω → Ω → ℝ) (ε : ℝ) :
    Prop where
  eps_pos : 0 < ε
  eps_le_one : ε ≤ 1
  kernel_nonneg : ∀ ω y, 0 ≤ P ω y
  kernel_row_sum : ∀ ω, ∑ y, P ω y = 1
  stationary : ∀ y,
    ∑ ω, fvGibbsProb S V g ω * P ω y = fvGibbsProb S V g y
  minorization : ∀ ω y, ε * fvGibbsProb S V g y ≤ P ω y

variable {P : Ω → Ω → ℝ} {ε : ℝ}

omit [Nonempty Ω] in
/-- The transfer operator fixes constants (row sums are `1`). -/
theorem markovTransfer_preserves_const
    (seat : DoeblinMinorizationSeat S V g P ε) (c : ℝ) :
    markovTransfer P (fun _ => c) = fun _ => c := by
  funext ω
  rw [markovTransfer_apply, ← Finset.sum_mul,
    seat.kernel_row_sum ω, one_mul]

omit [Nonempty Ω] in
/-- The transfer operator preserves the Gibbs expectation
(stationarity of `π`). -/
theorem markovTransfer_preserves_expect
    (seat : DoeblinMinorizationSeat S V g P ε) (F : Ω → ℝ) :
    interactingScalarFVExpect S V g (markovTransfer P F)
      = interactingScalarFVExpect S V g F := by
  rw [fvExpect_eq_sum_gibbsProb, fvExpect_eq_sum_gibbsProb]
  calc ∑ ω, fvGibbsProb S V g ω * (markovTransfer P F) ω
      = ∑ ω, ∑ y, fvGibbsProb S V g ω * (P ω y * F y) := by
        apply Finset.sum_congr rfl
        intro ω _
        rw [markovTransfer_apply, Finset.mul_sum]
    _ = ∑ y, ∑ ω, fvGibbsProb S V g ω * (P ω y * F y) :=
        Finset.sum_comm
    _ = ∑ y, fvGibbsProb S V g y * F y := by
        apply Finset.sum_congr rfl
        intro y _
        have hfact : (∑ ω, fvGibbsProb S V g ω * (P ω y * F y))
            = (∑ ω, fvGibbsProb S V g ω * P ω y) * F y := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro ω _
          ring
        rw [hfact, seat.stationary y]

omit [Nonempty Ω] in
/-- The Doeblin residual kernel is nonnegative. -/
theorem doeblinResidual_nonneg
    (seat : DoeblinMinorizationSeat S V g P ε) (ω y : Ω) :
    0 ≤ P ω y - ε * fvGibbsProb S V g y :=
  sub_nonneg.mpr (seat.minorization ω y)

/-- The Doeblin residual kernel has row mass exactly `1 - ε`. -/
theorem doeblinResidual_row_sum
    (seat : DoeblinMinorizationSeat S V g P ε) (ω : Ω) :
    ∑ y, (P ω y - ε * fvGibbsProb S V g y) = 1 - ε := by
  rw [Finset.sum_sub_distrib, seat.kernel_row_sum ω,
    ← Finset.mul_sum, fvGibbsProb_sum_one, mul_one]

omit [Nonempty Ω] in
/-- **Doeblin decomposition:** the transfer splits into the
minorized piece `ε * ⟨F⟩` — the same from every starting
configuration — plus the residual kernel applied to `F`. -/
theorem markovTransfer_doeblin_decomp
    (F : Ω → ℝ) (ω : Ω) :
    (markovTransfer P F) ω
      = ε * interactingScalarFVExpect S V g F
        + ∑ y, (P ω y - ε * fvGibbsProb S V g y) * F y := by
  have hmin_piece :
      (∑ y, (ε * fvGibbsProb S V g y) * F y)
        = ε * interactingScalarFVExpect S V g F := by
    rw [fvExpect_eq_sum_gibbsProb, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [markovTransfer_apply]
  have hexp : (∑ y, (P ω y - ε * fvGibbsProb S V g y) * F y)
      = (∑ y, P ω y * F y)
        - ∑ y, (ε * fvGibbsProb S V g y) * F y := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [hexp, hmin_piece]
  ring

/-- **Transfer contraction derived from minorization.** A
centered observable bounded by `C` contracts in sup norm by
`1 - ε` in one transfer step: the minorized piece contributes
`ε * ⟨F⟩ = 0`, and the residual kernel has mass `1 - ε`. This is
the predecessor module's gap hypothesis, now proved. -/
theorem markovTransfer_contraction
    (seat : DoeblinMinorizationSeat S V g P ε)
    (F : Ω → ℝ) (C : ℝ)
    (hF0 : interactingScalarFVExpect S V g F = 0)
    (hF : ∀ ω, |F ω| ≤ C) (ω : Ω) :
    |(markovTransfer P F) ω| ≤ (1 - ε) * C := by
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hF ω₀)
  rw [markovTransfer_doeblin_decomp S V g F ω, hF0,
    mul_zero, zero_add]
  calc |∑ y, (P ω y - ε * fvGibbsProb S V g y) * F y|
      ≤ ∑ y, |(P ω y - ε * fvGibbsProb S V g y) * F y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, (P ω y - ε * fvGibbsProb S V g y) * |F y| := by
        apply Finset.sum_congr rfl
        intro y _
        rw [abs_mul,
          abs_of_nonneg (doeblinResidual_nonneg S V g seat ω y)]
    _ ≤ ∑ y, (P ω y - ε * fvGibbsProb S V g y) * C := by
        apply Finset.sum_le_sum
        intro y _
        exact mul_le_mul_of_nonneg_left (hF y)
          (doeblinResidual_nonneg S V g seat ω y)
    _ = (1 - ε) * C := by
        rw [← Finset.sum_mul, doeblinResidual_row_sum S V g seat ω]

/-- Deviation from the mean contracts: if the fluctuation
`F - ⟨F⟩` is bounded by `C`, then after one step the observable
is within `(1 - ε) * C` of its mean, from every starting
configuration. -/
theorem markovTransfer_deviation_le
    (seat : DoeblinMinorizationSeat S V g P ε)
    (F : Ω → ℝ) (C : ℝ)
    (hF : ∀ ω, |F ω - interactingScalarFVExpect S V g F| ≤ C)
    (ω : Ω) :
    |(markovTransfer P F) ω
        - interactingScalarFVExpect S V g F|
      ≤ (1 - ε) * C := by
  have hTG : (markovTransfer P (fvCentered S V g F)) ω
      = (markovTransfer P F) ω
        - interactingScalarFVExpect S V g F := by
    rw [markovTransfer_apply, markovTransfer_apply]
    have hexp : (∑ y, P ω y * fvCentered S V g F y)
        = (∑ y, P ω y * F y)
          - ∑ y, P ω y * interactingScalarFVExpect S V g F := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro y _
      rw [fvCentered_apply]
      ring
    rw [hexp, ← Finset.sum_mul, seat.kernel_row_sum ω, one_mul]
  rw [← hTG]
  exact markovTransfer_contraction S V g seat (fvCentered S V g F) C
    (fvExpect_centered S V g F)
    (fun y => by rw [fvCentered_apply]; exact hF y) ω

/-- Deviation form for a bounded observable: `|F| ≤ C` gives
fluctuation bound `2 * C`, hence deviation at most
`(1 - ε) * (2 * C)` after one step. -/
theorem markovTransfer_deviation_le_of_bounded
    (seat : DoeblinMinorizationSeat S V g P ε)
    (F : Ω → ℝ) (C : ℝ) (hF : ∀ ω, |F ω| ≤ C) (ω : Ω) :
    |(markovTransfer P F) ω
        - interactingScalarFVExpect S V g F|
      ≤ (1 - ε) * (2 * C) :=
  markovTransfer_deviation_le S V g seat F (2 * C)
    (fun y => fvCentered_abs_le S V g F C hF y) ω

/-- **The gap seat is inhabited by minorization.** A Doeblin
minorized kernel satisfies the predecessor's
`FiniteVolumeTransferGapSeat` at `δ = ε`: the contraction the
clustering module assumes is here derived. -/
theorem doeblinSeat_gapSeat
    (seat : DoeblinMinorizationSeat S V g P ε) :
    FiniteVolumeTransferGapSeat S V g (markovTransfer P) ε where
  delta_pos := seat.eps_pos
  delta_le_one := seat.eps_le_one
  preserves_expect := markovTransfer_preserves_expect S V g seat
  preserves_const := markovTransfer_preserves_const S V g seat
  gap_contraction F C hF0 hF ω :=
    markovTransfer_contraction S V g seat F C hF0 hF ω

/-- **Clustering corollary, one volume:** exponential decay of
the connected correlation at rate `ε`, from minorization alone. -/
theorem doeblinSeat_connectedCorr_abs_le_exp
    (seat : DoeblinMinorizationSeat S V g P ε)
    (F G : Ω → ℝ) (C D : ℝ)
    (hF : ∀ ω, |F ω| ≤ C) (hG : ∀ ω, |G ω| ≤ D) (n : ℕ) :
    |fvConnectedCorr S V g (markovTransfer P) F G n|
      ≤ 4 * C * D * Real.exp (-(ε * n)) :=
  fvConnectedCorr_abs_le_exp S V g (doeblinSeat_gapSeat S V g seat)
    F G C D hF hG n

end DoeblinSeat

/-! ## The mixture kernel inhabits the seat -/

section MixtureKernel

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
  (S V : Ω → ℝ) (g : ℝ)

/-- Mixture (heat-bath style) kernel: stay with weight `1 - α`,
resample from the Gibbs law with weight `α`. -/
noncomputable def doeblinMixtureKernel (α : ℝ) : Ω → Ω → ℝ :=
  fun ω y => (if y = ω then 1 - α else 0)
    + α * fvGibbsProb S V g y

omit [Nonempty Ω] in
theorem doeblinMixtureKernel_apply (α : ℝ) (ω y : Ω) :
    doeblinMixtureKernel S V g α ω y
      = (if y = ω then 1 - α else 0)
        + α * fvGibbsProb S V g y := rfl

omit [Nonempty Ω] in
/-- The mixture transfer is the convex combination of the
observable and its mean. -/
theorem markovTransfer_mixture_apply (α : ℝ) (F : Ω → ℝ) (ω : Ω) :
    (markovTransfer (doeblinMixtureKernel S V g α) F) ω
      = (1 - α) * F ω
        + α * interactingScalarFVExpect S V g F := by
  rw [markovTransfer_apply]
  have hexp : (∑ y, doeblinMixtureKernel S V g α ω y * F y)
      = (∑ y, (if y = ω then 1 - α else 0) * F y)
        + ∑ y, (α * fvGibbsProb S V g y) * F y := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    rw [doeblinMixtureKernel_apply]
    ring
  have hstay : (∑ y, (if y = ω then 1 - α else 0) * F y)
      = (1 - α) * F ω := by
    rw [Finset.sum_eq_single ω]
    · simp
    · intro y _ hy
      simp [hy]
    · simp
  have hresample : (∑ y, (α * fvGibbsProb S V g y) * F y)
      = α * interactingScalarFVExpect S V g F := by
    rw [fvExpect_eq_sum_gibbsProb, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [hexp, hstay, hresample]

/-- **The mixture kernel is minorized at `ε = α`** for
`0 < α ≤ 1`: stochastic, Gibbs-stationary, and every transition
carries the `α`-share of `π`. So the seat is inhabited by a
genuinely mixing kernel, not only by pure resampling. -/
theorem doeblinMixtureKernel_seat {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    DoeblinMinorizationSeat S V g
      (doeblinMixtureKernel S V g α) α where
  eps_pos := hα0
  eps_le_one := hα1
  kernel_nonneg ω y := by
    rw [doeblinMixtureKernel_apply]
    apply add_nonneg _ (mul_nonneg hα0.le
      (fvGibbsProb_pos S V g y).le)
    split_ifs <;> linarith
  kernel_row_sum ω := by
    have hexp : (∑ y, doeblinMixtureKernel S V g α ω y)
        = (∑ y, (if y = ω then 1 - α else 0))
          + ∑ y, α * fvGibbsProb S V g y := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      rw [doeblinMixtureKernel_apply]
    have hstay : (∑ y, (if y = ω then 1 - α else 0)) = 1 - α := by
      rw [Finset.sum_eq_single ω]
      · simp
      · intro y _ hy
        simp [hy]
      · simp
    rw [hexp, hstay, ← Finset.mul_sum, fvGibbsProb_sum_one,
      mul_one]
    ring
  stationary y := by
    have hexp : (∑ ω, fvGibbsProb S V g ω
          * doeblinMixtureKernel S V g α ω y)
        = (∑ ω, fvGibbsProb S V g ω
            * (if y = ω then 1 - α else 0))
          + ∑ ω, fvGibbsProb S V g ω
            * (α * fvGibbsProb S V g y) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro ω _
      rw [doeblinMixtureKernel_apply]
      ring
    have hstay : (∑ ω, fvGibbsProb S V g ω
          * (if y = ω then 1 - α else 0))
        = fvGibbsProb S V g y * (1 - α) := by
      rw [Finset.sum_eq_single y]
      · simp
      · intro ω _ hω
        have hyω : y ≠ ω := fun h => hω h.symm
        simp [hyω]
      · simp
    have hresample : (∑ ω, fvGibbsProb S V g ω
          * (α * fvGibbsProb S V g y))
        = α * fvGibbsProb S V g y := by
      have hfact : (∑ ω, fvGibbsProb S V g ω
            * (α * fvGibbsProb S V g y))
          = (∑ ω, fvGibbsProb S V g ω)
            * (α * fvGibbsProb S V g y) := by
        rw [Finset.sum_mul]
      rw [hfact, fvGibbsProb_sum_one, one_mul]
    rw [hexp, hstay, hresample]
    ring
  minorization ω y := by
    rw [doeblinMixtureKernel_apply]
    have hstay : 0 ≤ (if y = ω then 1 - α else 0) := by
      split_ifs <;> linarith
    linarith

omit [Nonempty Ω] in
/-- Pure resampling (`α = 1`) inhabits the seat at `ε = 1` and
sends every observable to its mean in one step. -/
theorem markovTransfer_mixture_one_apply (F : Ω → ℝ) (ω : Ω) :
    (markovTransfer (doeblinMixtureKernel S V g 1) F) ω
      = interactingScalarFVExpect S V g F := by
  rw [markovTransfer_mixture_apply]
  ring

end MixtureKernel

/-! ## Uniformity in the volume parameter -/

section UniformFamily

variable {ι : Type*} {Ω : ι → Type*}
  [∀ v, Fintype (Ω v)] [∀ v, Nonempty (Ω v)]
  (S V : ∀ v, Ω v → ℝ) (g : ι → ℝ)
  (P : ∀ v, Ω v → Ω v → ℝ) {ε : ℝ}

/-- **Uniform Doeblin family.** A family of finite volumes,
indexed by the volume parameter `ι`, each with its own
configuration space, action, interaction, coupling, and Markov
kernel, all minorized against their own Gibbs law at the *same*
constant `ε`. The shared `ε` is the uniformity hypothesis. -/
structure UniformDoeblinFamily : Prop where
  seat : ∀ v, DoeblinMinorizationSeat (S v) (V v) (g v) (P v) ε

/-- Every volume in a uniform family has the gap seat at the
same `δ = ε`, whatever its size. -/
theorem UniformDoeblinFamily.gapSeat
    (fam : UniformDoeblinFamily S V g P (ε := ε)) (v : ι) :
    FiniteVolumeTransferGapSeat (S v) (V v) (g v)
      (markovTransfer (P v)) ε :=
  doeblinSeat_gapSeat (S v) (V v) (g v) (fam.seat v)

/-- Uniform iterate contraction: centered observables contract
by `(1 - ε)ⁿ` after `n` steps, at every volume, with the same
`ε`. -/
theorem UniformDoeblinFamily.contraction_pow
    (fam : UniformDoeblinFamily S V g P (ε := ε)) (v : ι)
    (F : Ω v → ℝ) (C : ℝ)
    (hF0 : interactingScalarFVExpect (S v) (V v) (g v) F = 0)
    (hF : ∀ ω, |F ω| ≤ C) (n : ℕ) (ω : Ω v) :
    |(((markovTransfer (P v)) ^ n) F) ω| ≤ (1 - ε) ^ n * C :=
  fvTransfer_pow_abs_le (S v) (V v) (g v) (fam.gapSeat S V g P v)
    F C hF0 hF n ω

/-- **Uniform clustering.** The connected-correlation bound
`4 * C * D * exp (-(ε * n))` holds at every volume with the same
rate `ε`: the decay rate does not degrade with the volume
parameter. This is a finite-Markov statement at each volume; it
is not a continuum mass gap. -/
theorem UniformDoeblinFamily.clustering_exp
    (fam : UniformDoeblinFamily S V g P (ε := ε)) (v : ι)
    (F G : Ω v → ℝ) (C D : ℝ)
    (hF : ∀ ω, |F ω| ≤ C) (hG : ∀ ω, |G ω| ≤ D) (n : ℕ) :
    |fvConnectedCorr (S v) (V v) (g v) (markovTransfer (P v))
        F G n|
      ≤ 4 * C * D * Real.exp (-(ε * n)) :=
  doeblinSeat_connectedCorr_abs_le_exp (S v) (V v) (g v)
    (fam.seat v) F G C D hF hG n

/-- Uniform clustering, geometric form, same rate at every
volume. -/
theorem UniformDoeblinFamily.clustering_geom
    (fam : UniformDoeblinFamily S V g P (ε := ε)) (v : ι)
    (F G : Ω v → ℝ) (C D : ℝ)
    (hF : ∀ ω, |F ω| ≤ C) (hG : ∀ ω, |G ω| ≤ D) (n : ℕ) :
    |fvConnectedCorr (S v) (V v) (g v) (markovTransfer (P v))
        F G n|
      ≤ 4 * C * D * (1 - ε) ^ n :=
  fvConnectedCorr_abs_le (S v) (V v) (g v) (fam.gapSeat S V g P v)
    F G C D hF hG n

/-- **Uniform threshold:** one separation `N` makes the
connected correlation smaller than any prescribed `η > 0` at
*every* volume simultaneously (for observables bounded by the
same `C, D` across the family). The threshold depends on
`ε, C, D, η` only — not on the volume. -/
theorem UniformDoeblinFamily.clustering_eventually_uniform
    (fam : UniformDoeblinFamily S V g P (ε := ε)) (hε : 0 < ε)
    (F G : ∀ v, Ω v → ℝ) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hF : ∀ v ω, |F v ω| ≤ C) (hG : ∀ v ω, |G v ω| ≤ D)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ v, ∀ n ≥ N,
      |fvConnectedCorr (S v) (V v) (g v) (markovTransfer (P v))
          (F v) (G v) n| < η := by
  have hbound_tendsto : Filter.Tendsto
      (fun n : ℕ => 4 * C * D * Real.exp (-(ε * n)))
      Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun n : ℕ => (Real.exp (-ε)) ^ n)
        Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _)
        (by
          rw [← Real.exp_zero]
          exact Real.exp_lt_exp.mpr (by linarith))
    have heq : (fun n : ℕ => 4 * C * D * Real.exp (-(ε * n)))
        = fun n : ℕ => (4 * C * D) * (Real.exp (-ε)) ^ n := by
      funext n
      rw [← Real.exp_nat_mul]
      congr 2
      ring
    rw [heq]
    simpa using hpow.const_mul (4 * C * D)
  rw [Metric.tendsto_atTop] at hbound_tendsto
  obtain ⟨N, hN⟩ := hbound_tendsto η hη
  refine ⟨N, fun v n hn => ?_⟩
  have hdist := hN n hn
  have hbound_nonneg : 0 ≤ 4 * C * D * Real.exp (-(ε * n)) := by
    positivity
  rw [dist_eq_norm, Real.norm_eq_abs, sub_zero,
    abs_of_nonneg hbound_nonneg] at hdist
  exact lt_of_le_of_lt
    (fam.clustering_exp S V g P v (F v) (G v) C D
      (hF v) (hG v) n) hdist

end UniformFamily

/-! ## Kills: no minorization, and no uniformization for free -/

section Kills

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]

/-- Identity kernel: stay put with probability `1`. -/
def identityKernel : Ω → Ω → ℝ :=
  fun ω y => if y = ω then 1 else 0

omit [Fintype Ω] [Nonempty Ω] in
theorem identityKernel_apply (ω y : Ω) :
    identityKernel ω y = if y = ω then 1 else 0 := rfl

omit [Nonempty Ω] in
/-- The identity kernel's transfer operator is the identity. -/
theorem markovTransfer_identityKernel :
    markovTransfer (identityKernel (Ω := Ω))
      = (1 : Module.End ℝ (Ω → ℝ)) := by
  apply LinearMap.ext
  intro F
  funext ω
  rw [markovTransfer_apply]
  have hstay : (∑ y, identityKernel ω y * F y) = F ω := by
    rw [Finset.sum_eq_single ω]
    · simp [identityKernel_apply]
    · intro y _ hy
      simp [identityKernel_apply, hy]
    · simp
  rw [hstay]
  simp

/-- On the two-state seat with zero action, the Gibbs law is
uniform: `π b = 1 / 2`. -/
theorem fvGibbsProb_bool (g : ℝ) (b : Bool) :
    fvGibbsProb (fun _ : Bool => 0) (fun _ : Bool => 0) g b
      = 1 / 2 := by
  unfold fvGibbsProb interactingScalarFVPartition
    interactingScalarFVWeight
  simp

/-- **Kill: the identity kernel has no minorization.** It is
stochastic and stationary, but for every `ε > 0` the
minorization `ε * π y ≤ P ω y` fails off-diagonal. Minorization
is not a formality that stationarity supplies. -/
theorem identityKernel_no_minorization {g ε : ℝ} (hε : 0 < ε) :
    ¬ ∀ ω y, ε * fvGibbsProb (fun _ : Bool => 0)
          (fun _ : Bool => 0) g y
        ≤ identityKernel ω y := by
  intro hmin
  have h := hmin true false
  rw [fvGibbsProb_bool, identityKernel_apply] at h
  simp at h
  linarith

/-- **Kill: the identity kernel inhabits no Doeblin seat** at
any `ε > 0`, so the contraction route above is unavailable to
it — matching the predecessor's no-gap kill. -/
theorem identityKernel_not_doeblinSeat {g ε : ℝ} (hε : 0 < ε) :
    ¬ DoeblinMinorizationSeat (fun _ : Bool => 0)
        (fun _ : Bool => 0) g (identityKernel (Ω := Bool)) ε :=
  fun seat => identityKernel_no_minorization hε seat.minorization

/-- **Kill: no clustering without minorization.** The identity
kernel's spin connected correlation is exactly `1` at every
separation (predecessor kill, transported through
`markovTransfer_identityKernel`). -/
theorem identityKernel_connectedCorr_eq_one (g : ℝ) (n : ℕ) :
    fvConnectedCorr (fun _ : Bool => 0) (fun _ : Bool => 0) g
        (markovTransfer (identityKernel (Ω := Bool)))
        interactingScalarFVSpin interactingScalarFVSpin n = 1 := by
  rw [markovTransfer_identityKernel]
  exact fvIdentity_connectedCorr_eq_one g n

/-- Archimedean helper for the degenerating family:
`1 / (v + 2)` gets below any positive threshold. -/
theorem exists_inv_add_two_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : ℕ, 1 / ((v : ℝ) + 2) < δ := by
  obtain ⟨v, hv⟩ := exists_nat_gt (1 / δ)
  refine ⟨v, ?_⟩
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (v : ℝ) + 2)]
  have hv' : 1 / δ < (v : ℝ) + 2 :=
    lt_trans hv (by
      have : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
      linarith)
  have h := (div_lt_iff₀ hδ).mp hv'
  linarith [h]

/-- The degenerating mixture family: volume `v` is the two-state
seat with mixing weight `α_v = 1 / (v + 2)`. -/
noncomputable def degeneratingKernel (v : ℕ) : Bool → Bool → ℝ :=
  doeblinMixtureKernel (fun _ : Bool => 0) (fun _ : Bool => 0) 0
    (1 / ((v : ℝ) + 2))

/-- Each volume of the degenerating family *is* minorized, at
its own `ε_v = 1 / (v + 2)`. Per-volume minorization holds. -/
theorem degeneratingKernel_seat (v : ℕ) :
    DoeblinMinorizationSeat (fun _ : Bool => 0)
      (fun _ : Bool => 0) 0 (degeneratingKernel v)
      (1 / ((v : ℝ) + 2)) := by
  apply doeblinMixtureKernel_seat
  · positivity
  · rw [div_le_one (by positivity : (0 : ℝ) < (v : ℝ) + 2)]
    have : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
    linarith

/-- **Kill: per-volume minorization does not uniformize.** The
degenerating family admits no single `ε > 0` minorizing every
volume: off-diagonal, `ε / 2 ≤ α_v / 2` would force
`ε ≤ 1 / (v + 2)` for all `v`. The shared-`ε` hypothesis of
`UniformDoeblinFamily` cannot be dropped or derived from
per-volume seats. -/
theorem degeneratingKernel_no_uniform_minorization :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ v ω y,
      ε * fvGibbsProb (fun _ : Bool => 0) (fun _ : Bool => 0) 0 y
        ≤ degeneratingKernel v ω y := by
  rintro ⟨ε, hε, hmin⟩
  obtain ⟨v, hv⟩ := exists_inv_add_two_lt hε
  have h := hmin v true false
  rw [fvGibbsProb_bool] at h
  unfold degeneratingKernel at h
  rw [doeblinMixtureKernel_apply, fvGibbsProb_bool] at h
  simp at h
  rw [one_div] at hv
  linarith

/-- **Kill: no uniform contraction factor either.** The
degenerating family's one-step spin contraction factor is
`1 - 1 / (v + 2)`, so no single `q < 1` bounds every volume.
Uniform clustering rates really do need the uniform
minorization. -/
theorem degeneratingKernel_no_uniform_contraction :
    ¬ ∃ q : ℝ, q < 1 ∧ ∀ v : ℕ,
      |(markovTransfer (degeneratingKernel v)
          interactingScalarFVSpin) true| ≤ q := by
  rintro ⟨q, hq, hbound⟩
  obtain ⟨v, hv⟩ := exists_inv_add_two_lt (sub_pos.mpr hq)
  have hspin : (markovTransfer (degeneratingKernel v)
        interactingScalarFVSpin) true
      = 1 - 1 / ((v : ℝ) + 2) := by
    unfold degeneratingKernel
    rw [markovTransfer_mixture_apply, fvBool_expect_spin]
    simp [interactingScalarFVSpin]
  have h := hbound v
  rw [hspin] at h
  have hαle : 1 / ((v : ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < (v : ℝ) + 2)]
    have : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
    linarith
  rw [abs_of_nonneg (by linarith)] at h
  linarith

end Kills

/-! ## The seat, assembled -/

section Assembled

variable {ι : Type*} {Ω : ι → Type*}
  [∀ v, Fintype (Ω v)] [∀ v, Nonempty (Ω v)]
  (S V : ∀ v, Ω v → ℝ) (g : ι → ℝ)
  (P : ∀ v, Ω v → Ω v → ℝ) {ε : ℝ}

/-- **Uniform-gap Doeblin seat, assembled:** from one
minorization constant `ε` shared by a family of finite Markov
volumes — the gap seat at every volume, uniform exponential
clustering, and a uniform separation threshold. Finite Markov
seat only; no continuum mass gap is claimed. -/
theorem uniformGapDoeblinSeat_assembled
    (fam : UniformDoeblinFamily S V g P (ε := ε)) (hε : 0 < ε)
    (F G : ∀ v, Ω v → ℝ) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hF : ∀ v ω, |F v ω| ≤ C) (hG : ∀ v ω, |G v ω| ≤ D) :
    (∀ v, FiniteVolumeTransferGapSeat (S v) (V v) (g v)
        (markovTransfer (P v)) ε)
      ∧ (∀ v, ∀ n : ℕ,
          |fvConnectedCorr (S v) (V v) (g v)
              (markovTransfer (P v)) (F v) (G v) n|
            ≤ 4 * C * D * Real.exp (-(ε * n)))
      ∧ (∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ v, ∀ n ≥ N,
          |fvConnectedCorr (S v) (V v) (g v)
              (markovTransfer (P v)) (F v) (G v) n| < η) :=
  ⟨fun v => fam.gapSeat S V g P v,
    fun v n => fam.clustering_exp S V g P v (F v) (G v) C D
      (hF v) (hG v) n,
    fun _η hη => fam.clustering_eventually_uniform S V g P hε
      F G C D hC hD hF hG hη⟩

end Assembled

end ThetLogos
