import ThetLogos.InteractingFieldFiniteVolumeSeatPin
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# ThetLogos.FiniteVolumeClusteringSeatPin

Finite-volume correlation decay (clustering) from a transfer
spectral-gap seat, extending
`InteractingFieldFiniteVolumeSeatPin`. The finite volume is that
module's seat: a nonempty finite configuration space `Ω`, free
action `S`, interaction `V`, coupling `g`, Gibbs expectation
`interactingScalarFVExpect S V g`. Separation is a number `n` of
transfer steps. The connected correlation at separation `n` is

  `⟨(F - ⟨F⟩) · Tⁿ(G - ⟨G⟩)⟩`,

proved below to equal the raw form `⟨F · TⁿG⟩ - ⟨F⟩⟨G⟩`.

**The gap is a hypothesis, packaged on the face.** A
`FiniteVolumeTransferGapSeat` is a transfer operator `T` (a linear
endomorphism of the finite-volume observables `Ω → ℝ`) which
preserves the Gibbs expectation, fixes constants (the vacuum), and
contracts every centered observable in sup norm by a factor
`1 - δ`, `0 < δ ≤ 1`, in one step. That contraction on the
centered subspace is the finite-seat form of a transfer spectral
gap used here; it is **assumed**, not derived for any interacting
model, and `δ` may depend on the volume and the coupling.

**Proved here (finite volume only):** the contraction iterates,
`|(TⁿH) ω| ≤ (1 - δ)ⁿ · C` for centered `H` bounded by `C`;
hence, by the predecessor module's correlation bound, exponential
clustering `|connected correlation at separation n| ≤
4·C·D·(1 - δ)ⁿ ≤ 4·C·D·exp (-δ·n)` for `|F| ≤ C`, `|G| ≤ D`;
the correlation tends to `0` as the separation grows, in
`ε`-form as well. The mean (vacuum-projection) transfer operator
inhabits the seat at `δ = 1`, with correlation exactly `0` after
one step, so the seat is nonempty.

**Kills (proved, not just named):** no gap, no decay. On the
two-state seat the identity transfer preserves the expectation
and constants but satisfies the contraction for **no** `δ > 0`;
its spin connected correlation is exactly `1` at every
separation, does not tend to `0`, and obeys no geometric bound
`K·rⁿ` with `r < 1` and no exponential bound `K·exp (-m·n)` with
`m > 0`. The gap hypothesis is therefore load-bearing, not
decoration.

**Frontier / not claimed:** deriving the gap contraction from a
concrete interacting transfer matrix; uniformity of `δ` in the
volume; infinite-volume or thermodynamic limit; continuum limit
or continuum distance in place of transfer steps; a continuum
mass gap; Yang–Mills; Clay. Finite volume, finite separation,
hypothesised gap — that is the whole face.

**Grade: NO CLAIM · dials 1/4, move 0.**
-/

namespace ThetLogos

section FiniteVolumeClustering

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] (S V : Ω → ℝ) (g : ℝ)

/-! ## Expectation linearity and centering -/

omit [Nonempty Ω] in
theorem fvExpect_add (F G : Ω → ℝ) :
    interactingScalarFVExpect S V g (F + G)
      = interactingScalarFVExpect S V g F
        + interactingScalarFVExpect S V g G := by
  unfold interactingScalarFVExpect
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  simp only [Pi.add_apply]
  ring

omit [Nonempty Ω] in
theorem fvExpect_smul (c : ℝ) (F : Ω → ℝ) :
    interactingScalarFVExpect S V g (c • F)
      = c * interactingScalarFVExpect S V g F := by
  unfold interactingScalarFVExpect
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

omit [Nonempty Ω] in
theorem fvExpect_const_mul (c : ℝ) (F : Ω → ℝ) :
    interactingScalarFVExpect S V g (fun ω => c * F ω)
      = c * interactingScalarFVExpect S V g F := by
  have h : (fun ω => c * F ω) = c • F := by
    funext ω
    simp [Pi.smul_apply, smul_eq_mul]
  rw [h, fvExpect_smul]

omit [Nonempty Ω] in
theorem fvExpect_mul_const (F : Ω → ℝ) (c : ℝ) :
    interactingScalarFVExpect S V g (fun ω => F ω * c)
      = interactingScalarFVExpect S V g F * c := by
  have h : (fun ω => F ω * c) = fun ω => c * F ω := by
    funext ω
    ring
  rw [h, fvExpect_const_mul, mul_comm]

/-- Centered observable: `F - ⟨F⟩`, the fluctuation whose
correlation with a transferred fluctuation is the connected
correlation. -/
noncomputable def fvCentered (F : Ω → ℝ) : Ω → ℝ :=
  fun ω => F ω - interactingScalarFVExpect S V g F

omit [Nonempty Ω] in
theorem fvCentered_apply (F : Ω → ℝ) (ω : Ω) :
    fvCentered S V g F ω
      = F ω - interactingScalarFVExpect S V g F := rfl

theorem fvExpect_centered (F : Ω → ℝ) :
    interactingScalarFVExpect S V g (fvCentered S V g F) = 0 := by
  have h : fvCentered S V g F
      = F + fun _ => -interactingScalarFVExpect S V g F := by
    funext ω
    simp only [fvCentered_apply, Pi.add_apply]
    ring
  rw [h, fvExpect_add, interactingScalarFVExpect_const]
  ring

theorem fvCentered_const (c : ℝ) :
    fvCentered S V g (fun _ => c) = fun _ => 0 := by
  funext ω
  simp only [fvCentered_apply, interactingScalarFVExpect_const]
  ring

/-- A bounded observable has bounded fluctuation, at twice the
bound, by the predecessor module's expectation bound. -/
theorem fvCentered_abs_le (F : Ω → ℝ) (C : ℝ)
    (hF : ∀ ω, |F ω| ≤ C) (ω : Ω) :
    |fvCentered S V g F ω| ≤ 2 * C := by
  have hmean : |interactingScalarFVExpect S V g F| ≤ C :=
    interactingScalarFVExpect_abs_le S V g F C hF
  calc |fvCentered S V g F ω|
      = |F ω - interactingScalarFVExpect S V g F| := rfl
    _ ≤ |F ω| + |interactingScalarFVExpect S V g F| :=
        abs_sub _ _
    _ ≤ C + C := add_le_add (hF ω) hmean
    _ = 2 * C := by ring

/-! ## The transfer gap seat and the connected correlation -/

/-- **Finite-volume transfer spectral-gap seat.** The transfer
operator `T` preserves the Gibbs expectation, fixes constants
(the vacuum), and contracts centered observables in sup norm by
`1 - δ` per step. The contraction is the gap hypothesis; it is
assumed here, not derived. -/
structure FiniteVolumeTransferGapSeat
    (T : Module.End ℝ (Ω → ℝ)) (δ : ℝ) : Prop where
  delta_pos : 0 < δ
  delta_le_one : δ ≤ 1
  preserves_expect : ∀ F : Ω → ℝ,
    interactingScalarFVExpect S V g (T F)
      = interactingScalarFVExpect S V g F
  preserves_const : ∀ c : ℝ, T (fun _ => c) = fun _ => c
  gap_contraction : ∀ (F : Ω → ℝ) (C : ℝ),
    interactingScalarFVExpect S V g F = 0 →
    (∀ ω, |F ω| ≤ C) →
    ∀ ω, |(T F) ω| ≤ (1 - δ) * C

/-- Connected correlation at separation `n` transfer steps:
`⟨(F - ⟨F⟩) · Tⁿ(G - ⟨G⟩)⟩`. -/
noncomputable def fvConnectedCorr (T : Module.End ℝ (Ω → ℝ))
    (F G : Ω → ℝ) (n : ℕ) : ℝ :=
  interactingScalarFVExpect S V g
    (fun ω => fvCentered S V g F ω * ((T ^ n) (fvCentered S V g G)) ω)

variable {T : Module.End ℝ (Ω → ℝ)} {δ : ℝ}

omit [Nonempty Ω] in
theorem fvTransfer_pow_preserves_expect (seat : FiniteVolumeTransferGapSeat S V g T δ) (F : Ω → ℝ) (n : ℕ) :
    interactingScalarFVExpect S V g ((T ^ n) F)
      = interactingScalarFVExpect S V g F := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, seat.preserves_expect, ih]

omit [Nonempty Ω] in
theorem fvTransfer_pow_preserves_const (seat : FiniteVolumeTransferGapSeat S V g T δ) (c : ℝ) (n : ℕ) :
    (T ^ n) (fun _ => c) = fun _ => c := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, seat.preserves_const]

omit [Nonempty Ω] in
/-- The gap contraction iterates: a centered observable bounded
by `C` is bounded by `(1 - δ)ⁿ · C` after `n` transfer steps.
Expectation preservation keeps every iterate centered, so the
one-step contraction applies at each step. -/
theorem fvTransfer_pow_abs_le (seat : FiniteVolumeTransferGapSeat S V g T δ) (F : Ω → ℝ) (C : ℝ)
    (hF0 : interactingScalarFVExpect S V g F = 0)
    (hF : ∀ ω, |F ω| ≤ C) (n : ℕ) (ω : Ω) :
    |((T ^ n) F) ω| ≤ (1 - δ) ^ n * C := by
  induction n generalizing ω with
  | zero => simpa using hF ω
  | succ n ih =>
      have hcentered :
          interactingScalarFVExpect S V g ((T ^ n) F) = 0 := by
        rw [fvTransfer_pow_preserves_expect S V g seat, hF0]
      calc |((T ^ (n + 1)) F) ω|
          = |(T ((T ^ n) F)) ω| := by
            rw [pow_succ', Module.End.mul_apply]
        _ ≤ (1 - δ) * ((1 - δ) ^ n * C) :=
            seat.gap_contraction ((T ^ n) F) ((1 - δ) ^ n * C)
              hcentered (fun ω' => ih ω') ω
        _ = (1 - δ) ^ (n + 1) * C := by
            rw [pow_succ']
            ring

/-! ## Exponential clustering -/

/-- Clustering with centered bounds: if the fluctuations of `F`
and `G` are bounded by `A` and `B`, the connected correlation at
separation `n` is at most `A · (1 - δ)ⁿ · B`. The product bound
is the predecessor module's correlation bound. -/
theorem fvConnectedCorr_abs_le_of_centered (seat : FiniteVolumeTransferGapSeat S V g T δ) (F G : Ω → ℝ)
    (A B : ℝ) (hF : ∀ ω, |fvCentered S V g F ω| ≤ A)
    (hG : ∀ ω, |fvCentered S V g G ω| ≤ B) (n : ℕ) :
    |fvConnectedCorr S V g T F G n| ≤ A * ((1 - δ) ^ n * B) := by
  unfold fvConnectedCorr
  apply interactingScalarFVCorrelation_abs_le S V g _ _ A
    ((1 - δ) ^ n * B) hF
  intro ω
  exact fvTransfer_pow_abs_le S V g seat (fvCentered S V g G) B
    (fvExpect_centered S V g G) hG n ω

/-- **Exponential clustering, finite volume.** For observables
bounded by `C` and `D`, the connected correlation decays
geometrically in the separation, at rate `1 - δ` per transfer
step. -/
theorem fvConnectedCorr_abs_le (seat : FiniteVolumeTransferGapSeat S V g T δ) (F G : Ω → ℝ) (C D : ℝ)
    (hF : ∀ ω, |F ω| ≤ C) (hG : ∀ ω, |G ω| ≤ D) (n : ℕ) :
    |fvConnectedCorr S V g T F G n| ≤ 4 * C * D * (1 - δ) ^ n := by
  calc |fvConnectedCorr S V g T F G n|
      ≤ (2 * C) * ((1 - δ) ^ n * (2 * D)) :=
        fvConnectedCorr_abs_le_of_centered S V g seat F G
          (2 * C) (2 * D)
          (fun ω => fvCentered_abs_le S V g F C hF ω)
          (fun ω => fvCentered_abs_le S V g G D hG ω) n
    _ = 4 * C * D * (1 - δ) ^ n := by ring

theorem fvOneSubDelta_le_exp_neg : 1 - δ ≤ Real.exp (-δ) := by
  have h := Real.add_one_le_exp (-δ)
  linarith

omit [Nonempty Ω] in
/-- The geometric rate is an exponential rate: `(1 - δ)ⁿ` is at
most `exp (-δ·n)`. -/
theorem fvPow_oneSubDelta_le_exp (seat : FiniteVolumeTransferGapSeat S V g T δ) (n : ℕ) :
    (1 - δ) ^ n ≤ Real.exp (-(δ * n)) := by
  calc (1 - δ) ^ n ≤ (Real.exp (-δ)) ^ n :=
        pow_le_pow_left₀ (sub_nonneg.mpr seat.delta_le_one)
          (fvOneSubDelta_le_exp_neg (δ := δ)) n
    _ = Real.exp (-(δ * n)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring

/-- **Exponential clustering, exponential form:**
`|connected correlation at separation n| ≤ 4·C·D·exp (-δ·n)`. -/
theorem fvConnectedCorr_abs_le_exp (seat : FiniteVolumeTransferGapSeat S V g T δ) (F G : Ω → ℝ) (C D : ℝ)
    (hF : ∀ ω, |F ω| ≤ C) (hG : ∀ ω, |G ω| ≤ D) (n : ℕ) :
    |fvConnectedCorr S V g T F G n|
      ≤ 4 * C * D * Real.exp (-(δ * n)) := by
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hF ω₀)
  have hD : 0 ≤ D := le_trans (abs_nonneg _) (hG ω₀)
  calc |fvConnectedCorr S V g T F G n|
      ≤ 4 * C * D * (1 - δ) ^ n :=
        fvConnectedCorr_abs_le S V g seat F G C D hF hG n
    _ ≤ 4 * C * D * Real.exp (-(δ * n)) :=
        mul_le_mul_of_nonneg_left
          (fvPow_oneSubDelta_le_exp S V g seat n)
          (by positivity)

/-- Clustering as a limit: the connected correlation tends to
`0` as the separation grows. -/
theorem fvConnectedCorr_tendsto_zero (seat : FiniteVolumeTransferGapSeat S V g T δ) (F G : Ω → ℝ) (C D : ℝ)
    (hF : ∀ ω, |F ω| ≤ C) (hG : ∀ ω, |G ω| ≤ D) :
    Filter.Tendsto (fun n => fvConnectedCorr S V g T F G n)
      Filter.atTop (nhds 0) := by
  apply squeeze_zero_norm
    (a := fun n => 4 * C * D * (1 - δ) ^ n)
  · intro n
    rw [Real.norm_eq_abs]
    exact fvConnectedCorr_abs_le S V g seat F G C D hF hG n
  · have hpow : Filter.Tendsto (fun n : ℕ => (1 - δ) ^ n)
        Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one
        (sub_nonneg.mpr seat.delta_le_one)
        (by linarith [seat.delta_pos])
    simpa using hpow.const_mul (4 * C * D)

/-- Clustering in `ε`-form: past some separation, the connected
correlation is smaller than any prescribed `ε > 0`. -/
theorem fvConnectedCorr_eventually_abs_lt (seat : FiniteVolumeTransferGapSeat S V g T δ) (F G : Ω → ℝ) (C D : ℝ)
    (hF : ∀ ω, |F ω| ≤ C) (hG : ∀ ω, |G ω| ≤ D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, |fvConnectedCorr S V g T F G n| < ε := by
  have h := fvConnectedCorr_tendsto_zero S V g seat F G C D hF hG
  rw [Metric.tendsto_atTop] at h
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => by
    have := hN n hn
    simpa [dist_eq_norm, Real.norm_eq_abs] using this⟩

/-- Separation splits multiplicatively in the bound: the rate
over `m + n` steps is the product of the rates over `m` and `n`
steps. -/
theorem fvConnectedCorr_abs_le_add (seat : FiniteVolumeTransferGapSeat S V g T δ) (F G : Ω → ℝ) (C D : ℝ)
    (hF : ∀ ω, |F ω| ≤ C) (hG : ∀ ω, |G ω| ≤ D) (m n : ℕ) :
    |fvConnectedCorr S V g T F G (m + n)|
      ≤ 4 * C * D * ((1 - δ) ^ m * (1 - δ) ^ n) := by
  rw [← pow_add]
  exact fvConnectedCorr_abs_le S V g seat F G C D hF hG (m + n)

/-! ## The connected correlation is the raw correlation minus
the product of one-point functions -/

theorem fvConnectedCorr_eq_raw_sub (seat : FiniteVolumeTransferGapSeat S V g T δ) (F G : Ω → ℝ) (n : ℕ) :
    fvConnectedCorr S V g T F G n
      = interactingScalarFVExpect S V g
          (fun ω => F ω * ((T ^ n) G) ω)
        - interactingScalarFVExpect S V g F
          * interactingScalarFVExpect S V g G := by
  have hGdecomp : G = fvCentered S V g G
      + fun _ => interactingScalarFVExpect S V g G := by
    funext ω
    simp only [fvCentered_apply, Pi.add_apply]
    ring
  have hTG : (T ^ n) G = (T ^ n) (fvCentered S V g G)
      + fun _ => interactingScalarFVExpect S V g G := by
    conv_lhs => rw [hGdecomp]
    rw [map_add, fvTransfer_pow_preserves_const S V g seat]
  have hFdecomp : ∀ H : Ω → ℝ,
      (fun ω => F ω * H ω)
        = (fun ω => fvCentered S V g F ω * H ω)
          + fun ω => interactingScalarFVExpect S V g F * H ω := by
    intro H
    funext ω
    simp only [fvCentered_apply, Pi.add_apply]
    ring
  have hcenteredTG :
      interactingScalarFVExpect S V g
        ((T ^ n) (fvCentered S V g G)) = 0 := by
    rw [fvTransfer_pow_preserves_expect S V g seat,
      fvExpect_centered]
  have hraw : interactingScalarFVExpect S V g
        (fun ω => F ω * ((T ^ n) G) ω)
      = fvConnectedCorr S V g T F G n
        + interactingScalarFVExpect S V g F
          * interactingScalarFVExpect S V g G := by
    have hsplit : (fun ω => F ω * ((T ^ n) G) ω)
        = (fun ω => F ω * ((T ^ n) (fvCentered S V g G)) ω)
          + fun ω => F ω * interactingScalarFVExpect S V g G := by
      funext ω
      rw [hTG]
      simp only [Pi.add_apply]
      ring
    rw [hsplit, fvExpect_add, fvExpect_mul_const,
      hFdecomp ((T ^ n) (fvCentered S V g G)), fvExpect_add,
      fvExpect_const_mul, hcenteredTG]
    unfold fvConnectedCorr
    ring
  rw [hraw]
  ring

/-! ## The seat is inhabited: the mean transfer operator -/

/-- The mean (vacuum-projection) transfer operator: every
observable is sent to the constant observable given by its Gibbs
expectation. -/
noncomputable def fvMeanTransfer : Module.End ℝ (Ω → ℝ) where
  toFun F := fun _ => interactingScalarFVExpect S V g F
  map_add' F G := by
    funext ω
    simp only [Pi.add_apply, fvExpect_add]
  map_smul' c F := by
    funext ω
    simp only [Pi.smul_apply, smul_eq_mul, fvExpect_smul,
      RingHom.id_apply]

omit [Nonempty Ω] in
theorem fvMeanTransfer_apply (F : Ω → ℝ) :
    fvMeanTransfer S V g F
      = fun _ => interactingScalarFVExpect S V g F := rfl

/-- The mean transfer operator inhabits the gap seat at
`δ = 1`: centered observables are sent to `0` in one step. -/
theorem fvMeanTransfer_seat :
    FiniteVolumeTransferGapSeat S V g (fvMeanTransfer S V g) 1 where
  delta_pos := one_pos
  delta_le_one := le_rfl
  preserves_expect F := by
    rw [fvMeanTransfer_apply, interactingScalarFVExpect_const]
  preserves_const c := by
    rw [fvMeanTransfer_apply, interactingScalarFVExpect_const]
  gap_contraction F C hF0 _ ω := by
    rw [fvMeanTransfer_apply, hF0]
    simp

/-- At the mean seat the connected correlation is exactly `0`
after one or more steps: clustering in its sharpest finite
form. -/
theorem fvMeanTransfer_connectedCorr_succ (F G : Ω → ℝ) (n : ℕ) :
    fvConnectedCorr S V g (fvMeanTransfer S V g) F G (n + 1) = 0 := by
  have hT : ((fvMeanTransfer S V g) ^ (n + 1)) (fvCentered S V g G)
      = 0 := by
    rw [pow_succ, Module.End.mul_apply]
    have h1 : fvMeanTransfer S V g (fvCentered S V g G) = 0 := by
      funext ω
      rw [fvMeanTransfer_apply, fvExpect_centered]
      simp
    rw [h1, map_zero]
  unfold fvConnectedCorr
  rw [hT]
  have hfun : (fun ω => fvCentered S V g F ω * (0 : Ω → ℝ) ω)
      = fun _ => 0 := by
    funext ω
    simp
  rw [hfun, interactingScalarFVExpect_const]

end FiniteVolumeClustering

/-! ## Kill: no gap, no decay (two-state seat) -/

section NoGapKill

theorem fvSpin_abs_le_one (b : Bool) :
    |interactingScalarFVSpin b| ≤ 1 := by
  cases b <;> simp [interactingScalarFVSpin]

theorem fvSpin_mul_self (b : Bool) :
    interactingScalarFVSpin b * interactingScalarFVSpin b = 1 := by
  cases b <;> simp [interactingScalarFVSpin]

theorem fvBool_expect_spin (g : ℝ) :
    interactingScalarFVExpect (fun _ : Bool => 0)
      (fun _ : Bool => 0) g interactingScalarFVSpin = 0 := by
  unfold interactingScalarFVExpect interactingScalarFVPartition
    interactingScalarFVWeight interactingScalarFVSpin
  simp

theorem fvBool_centered_spin (g : ℝ) :
    fvCentered (fun _ : Bool => 0) (fun _ : Bool => 0) g
        interactingScalarFVSpin
      = interactingScalarFVSpin := by
  funext b
  simp only [fvCentered_apply, fvBool_expect_spin, sub_zero]

/-- **Kill: the identity transfer has no gap.** It preserves the
expectation and constants, but the contraction fails for every
`δ > 0`, witnessed by the centered spin observable. -/
theorem fvIdentity_not_gap {g δ : ℝ} (hδ : 0 < δ) :
    ¬ ∀ (F : Bool → ℝ) (C : ℝ),
      interactingScalarFVExpect (fun _ : Bool => 0)
          (fun _ : Bool => 0) g F = 0 →
      (∀ ω, |F ω| ≤ C) →
      ∀ ω, |((1 : Module.End ℝ (Bool → ℝ)) F) ω| ≤ (1 - δ) * C := by
  intro hcontr
  have h := hcontr interactingScalarFVSpin 1
    (fvBool_expect_spin g) fvSpin_abs_le_one true
  simp only [Module.End.one_apply, interactingScalarFVSpin,
    ite_true, abs_one, mul_one] at h
  linarith

/-- **Kill: no decay without a gap.** The identity transfer's
spin connected correlation is exactly `1` at every separation. -/
theorem fvIdentity_connectedCorr_eq_one (g : ℝ) (n : ℕ) :
    fvConnectedCorr (fun _ : Bool => 0) (fun _ : Bool => 0) g
        (1 : Module.End ℝ (Bool → ℝ)) interactingScalarFVSpin
        interactingScalarFVSpin n = 1 := by
  unfold fvConnectedCorr
  rw [fvBool_centered_spin]
  have hT : ((1 : Module.End ℝ (Bool → ℝ)) ^ n)
        interactingScalarFVSpin = interactingScalarFVSpin := by
    simp
  rw [hT]
  have hfun : (fun ω => interactingScalarFVSpin ω
        * interactingScalarFVSpin ω) = fun _ => 1 := by
    funext b
    exact fvSpin_mul_self b
  rw [hfun, interactingScalarFVExpect_const]

theorem fvIdentity_connectedCorr_not_tendsto_zero (g : ℝ) :
    ¬ Filter.Tendsto
      (fun n => fvConnectedCorr (fun _ : Bool => 0)
        (fun _ : Bool => 0) g (1 : Module.End ℝ (Bool → ℝ))
        interactingScalarFVSpin interactingScalarFVSpin n)
      Filter.atTop (nhds 0) := by
  intro h
  rw [Metric.tendsto_atTop] at h
  obtain ⟨N, hN⟩ := h 1 one_pos
  have hdist := hN N le_rfl
  rw [fvIdentity_connectedCorr_eq_one g N] at hdist
  simp at hdist

/-- **Kill: no geometric bound without a gap.** No `K·rⁿ` with
`r < 1` bounds the identity transfer's spin correlation. -/
theorem fvIdentity_no_geometric_bound (g : ℝ) (K r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ¬ ∀ n : ℕ, |fvConnectedCorr (fun _ : Bool => 0)
          (fun _ : Bool => 0) g (1 : Module.End ℝ (Bool → ℝ))
          interactingScalarFVSpin interactingScalarFVSpin n|
        ≤ K * r ^ n := by
  intro hbound
  apply fvIdentity_connectedCorr_not_tendsto_zero g
  apply squeeze_zero_norm (a := fun n => K * r ^ n)
  · intro n
    rw [Real.norm_eq_abs]
    exact hbound n
  · simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul K

/-- **Kill: no exponential bound without a gap.** No
`K·exp (-m·n)` with `m > 0` bounds the identity transfer's spin
correlation. -/
theorem fvIdentity_no_exp_bound (g : ℝ) (K m : ℝ) (hm : 0 < m) :
    ¬ ∀ n : ℕ, |fvConnectedCorr (fun _ : Bool => 0)
          (fun _ : Bool => 0) g (1 : Module.End ℝ (Bool → ℝ))
          interactingScalarFVSpin interactingScalarFVSpin n|
        ≤ K * Real.exp (-(m * n)) := by
  intro hbound
  apply fvIdentity_no_geometric_bound g K (Real.exp (-m))
    (Real.exp_nonneg _)
    (by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith))
  intro n
  calc |fvConnectedCorr (fun _ : Bool => 0) (fun _ : Bool => 0) g
          (1 : Module.End ℝ (Bool → ℝ)) interactingScalarFVSpin
          interactingScalarFVSpin n|
      ≤ K * Real.exp (-(m * n)) := hbound n
    _ = K * (Real.exp (-m)) ^ n := by
        rw [← Real.exp_nat_mul]
        congr 2
        ring

end NoGapKill

/-! ## The seat, assembled -/

section Assembled

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] (S V : Ω → ℝ) (g : ℝ)
  {T : Module.End ℝ (Ω → ℝ)} {δ : ℝ}

/-- **Finite-volume clustering seat, assembled:** exponential
decay of the connected correlation in the separation, the raw
correlation identity, and convergence to zero — finite volume,
hypothesised gap, no continuum claim. -/
theorem fvClusteringSeat_assembled
    (seat : FiniteVolumeTransferGapSeat S V g T δ)
    (F G : Ω → ℝ) (C D : ℝ)
    (hF : ∀ ω, |F ω| ≤ C) (hG : ∀ ω, |G ω| ≤ D) :
    (∀ n : ℕ, |fvConnectedCorr S V g T F G n|
        ≤ 4 * C * D * Real.exp (-(δ * n)))
      ∧ (∀ n : ℕ, fvConnectedCorr S V g T F G n
          = interactingScalarFVExpect S V g
              (fun ω => F ω * ((T ^ n) G) ω)
            - interactingScalarFVExpect S V g F
              * interactingScalarFVExpect S V g G)
      ∧ Filter.Tendsto (fun n => fvConnectedCorr S V g T F G n)
          Filter.atTop (nhds 0) :=
  ⟨fun n => fvConnectedCorr_abs_le_exp S V g seat F G C D hF hG n,
    fun n => fvConnectedCorr_eq_raw_sub S V g seat F G n,
    fvConnectedCorr_tendsto_zero S V g seat F G C D hF hG⟩

end Assembled

end ThetLogos
