import Mathlib.Tactic
import ThetLogos.GibbsChannelPin
import ThetLogos.WeightRelativeEntropyPin

/-!
# ThetLogos.PlanckCertificatePin — P-KHP-1 Field 5, the channel clause

**Ruling of record (Zero, 2026-12-11): Reading 2 adopted.**
Reading 1 struck: with the hypothesis `Tw = w`, the certificate
`D(w‖Tw) = D(w‖w) = 0` is a tautology — it cannot fail, so it
certifies nothing; the clause is ill-posed as stated. Reading 3
separate: factorization is a different clause and must be stated
as a factorization condition; it is not this clause and is neither
discharged nor refused here.

**Adopted construction:** `T` a CPTP trace-preserving thermalizing
channel (finite seat: `IsStochasticChannel`, S1) with a unique
fixed point `w_*` (the Planck/Gibbs state). For `w` in the domain
with finite entropy, the certificate reads
`C_T(w) = D(w ‖ Tw)`. Valid iff `C_T(w) ≥ 0` and
`C_T(w) = 0 ⟺ w = w_*`. `Tw = w` is NOT a hypothesis; it is the
zero set of the certificate. Equilibrium is the acceptance
condition, not an assumption.

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, dials
move 0.**

## Side conditions, stated plainly

- Full support of `Tw` (`∀ j, 0 < channelApply T w j`) is a
  hypothesis of every sign/zero theorem below. The boundary case
  (`Tw` with zero entries) is NOT claimed.
- Finite entropy: at the finite seat `entropyW` is total, so every
  probability weight has finite entropy by construction; no extra
  hypothesis is needed and none is smuggled.
- CPTP at the finite weight seat is `IsStochasticChannel`
  (nonnegative entries, column sums 1). Complete positivity has no
  separate finite weight-form content; carded, not asserted.
- Uniqueness of the fixed point and existence of `w_*` are
  hypotheses on the face. No concrete thermalizing channel is
  constructed here, and no claim is made that any concrete `T` has
  a Planck/Gibbs fixed point — that construction and pinning are
  downstream (cf. chair P-S4-1).

## Fences

- **CIRCULAR** — no clause assumes `C_T(w) ≥ 0`, the zero-iff, or
  `Tw = w`; all three are conclusions or zero-set characterizations.
- **CHOSEN** — uniqueness and full support are hypotheses, existence
  not claimed.
- **DUP** — S1 (`channelApply_isProbWeight`) and REL-1
  (`relEntropyW_nonneg`, `relEntropyW_self`) cited, never re-proved.
  The zero-iff for `relEntropyW` was carded as a name-bet in the S2
  flow pin and unbuilt until here.
- **CONTACT** — no `σ` appears and no sign condition on entropy
  production is stated or assumed; `secondLawLayerPrimitive`
  untouched; MT-ACME-1 FRONTIER. The certificate's sign is the
  Gibbs inequality's sign, derived, never assumed.
- **OFFICE-NAME** — `PlanckCertificatePin` checked against the ACME
  strong-form series names; no collision.
-/

namespace ThetLogos

/-- **The Planck certificate** (declaration 1, definition):
`C_T(w) = D(w ‖ Tw)`, the relative entropy of a weight against
its own thermalizing-step image. Zero's ruling 2026-12-11,
Reading 2: `w` is NOT assumed equilibrium; `Tw = w` is the zero
set, proved below, never a hypothesis. -/
noncomputable def planckCert {ι : Type*} [Fintype ι]
    (T : ι → ι → ℝ) (w : ι → ℝ) : ℝ :=
  relEntropyW w (channelApply T w)

/-- **Zero-iff for weight relative entropy** (declaration 2):
for probability weights `w, v` with `v` at full support,
`D(w‖v) = 0 ⟺ w = v`. Per-index, `w i − v i ≤ w i · log (w i / v i)`
with equality iff `w i = v i` (strict log inequality off equality;
at `w i = 0` the gap is `v i > 0`). Both sides sum to `0` when
`D(w‖v) = 0`, so every gap vanishes. The name-bet carded in the
S2 flow pin, built here at the certificate seat. -/
theorem relEntropyW_eq_zero_iff {ι : Type*} [Fintype ι] {w v : ι → ℝ}
    (hw : IsProbWeight w) (hv : IsProbWeight v) (hvs : ∀ i, 0 < v i) :
    relEntropyW w v = 0 ↔ w = v := by
  constructor
  · intro hD
    have hgap : ∀ i, 0 ≤ w i * Real.log (w i / v i) - (w i - v i) := by
      intro i
      rcases eq_or_lt_of_le (hw.1 i) with h0 | hpos
      · rw [← h0]
        simp only [zero_mul, zero_sub, sub_neg_eq_add, zero_add]
        exact le_of_lt (hvs i)
      · have hvi : (0 : ℝ) < v i := hvs i
        have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < v i / w i from
          div_pos hvi hpos)
        have hcancel : w i * (v i / w i) = v i := by
          rw [← mul_div_assoc]
          exact mul_div_cancel_left₀ _ (ne_of_gt hpos)
        have hmul : w i * Real.log (v i / w i) ≤ w i * (v i / w i - 1) :=
          mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
        rw [mul_sub, hcancel, mul_one] at hmul
        have hswap : Real.log (w i / v i) = - Real.log (v i / w i) := by
          rw [Real.log_div (ne_of_gt hpos) (ne_of_gt hvi),
            Real.log_div (ne_of_gt hvi) (ne_of_gt hpos)]
          ring
        rw [hswap, mul_neg]
        linarith
    have hsum : ∑ i, (w i * Real.log (w i / v i) - (w i - v i)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hw.2, hv.2, sub_self,
        sub_zero]
      exact hD
    have hterm : ∀ i ∈ Finset.univ,
        w i * Real.log (w i / v i) - (w i - v i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hgap i).mp hsum
    funext i
    have hi := hterm i (Finset.mem_univ i)
    rcases eq_or_lt_of_le (hw.1 i) with h0 | hpos
    · -- w i = 0 forces the gap to be v i > 0, contradiction.
      rw [← h0] at hi
      simp only [zero_mul, zero_sub, sub_neg_eq_add, zero_add] at hi
      exact absurd hi (ne_of_gt (hvs i))
    · -- Equality in the log inequality forces v i / w i = 1.
      have hvi : (0 : ℝ) < v i := hvs i
      by_contra hne
      have hratio : v i / w i ≠ 1 := by
        intro hr
        apply hne
        have : v i = w i := by
          have h := (div_eq_one_iff_eq (ne_of_gt hpos)).mp hr
          exact h
        exact this.symm
      have hlog := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < v i / w i from
        div_pos hvi hpos) hratio
      have hcancel : w i * (v i / w i) = v i := by
        rw [← mul_div_assoc]
        exact mul_div_cancel_left₀ _ (ne_of_gt hpos)
      have hmul : w i * Real.log (v i / w i) < w i * (v i / w i - 1) :=
        mul_lt_mul_of_pos_left hlog hpos
      rw [mul_sub, hcancel, mul_one] at hmul
      have hswap : Real.log (w i / v i) = - Real.log (v i / w i) := by
        rw [Real.log_div (ne_of_gt hpos) (ne_of_gt hvi),
          Real.log_div (ne_of_gt hvi) (ne_of_gt hpos)]
        ring
      rw [hswap, mul_neg] at hi
      linarith
  · intro h
    rw [h]
    exact relEntropyW_self hv

/-- **Certificate nonnegativity** (declaration 3): `0 ≤ C_T(w)`
for a stochastic channel `T`, probability weight `w`, and `Tw` at
full support. REL-1's Gibbs inequality cited; `Tw` is a probability
weight by S1. The sign is derived, never assumed; no `σ` appears. -/
theorem planckCert_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → ι → ℝ}
    {w : ι → ℝ} (hT : IsStochasticChannel T) (hw : IsProbWeight w)
    (hs : ∀ j, 0 < channelApply T w j) :
    0 ≤ planckCert T w :=
  relEntropyW_nonneg hw (channelApply_isProbWeight hT hw) hs

/-- **Zero set of the certificate** (declaration 4):
`C_T(w) = 0 ⟺ channelApply T w = w`. `Tw = w` is the acceptance
condition characterized here — under Reading 2 it is never a
hypothesis. Full support of `Tw` on the face; boundary not claimed. -/
theorem planckCert_eq_zero_iff_fixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → ι → ℝ} {w : ι → ℝ} (hT : IsStochasticChannel T)
    (hw : IsProbWeight w) (hs : ∀ j, 0 < channelApply T w j) :
    planckCert T w = 0 ↔ channelApply T w = w := by
  classical
  have h := relEntropyW_eq_zero_iff hw (channelApply_isProbWeight hT hw) hs
  constructor
  · intro hC
    exact (h.mp hC).symm
  · intro hfix
    exact h.mpr hfix.symm

/-- **Certificate validity at the unique fixed point**
(declaration 5): if `w_*` is a probability weight fixed by `T`
and the unique such fixed point, then
`C_T(w) = 0 ⟺ w = w_*` — Zero's ruling, Reading 2, verbatim in
shape. Existence and uniqueness of `w_*` are hypotheses; no claim
that any concrete `T` has a Planck/Gibbs fixed point. -/
theorem planckCert_eq_zero_iff_eq_fixedPoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → ι → ℝ} {w wstar : ι → ℝ} (hT : IsStochasticChannel T)
    (hw : IsProbWeight w) (hs : ∀ j, 0 < channelApply T w j)
    (hstar : IsProbWeight wstar) (hfix : channelApply T wstar = wstar)
    (huniq : ∀ u : ι → ℝ, IsProbWeight u → channelApply T u = u → u = wstar) :
    planckCert T w = 0 ↔ w = wstar := by
  classical
  rw [planckCert_eq_zero_iff_fixed hT hw hs]
  constructor
  · intro h
    exact huniq w hw h
  · intro h
    rw [h]
    exact hfix


/-- **The reset-to-Gibbs thermalizing channel** (declaration 6,
definition): `resetChannel v j i = v j` — every input is carried
to the reference weight `v` in one step. The concrete thermalizing
channel for which uniqueness is PROVED below, not assumed
(captain's-log constraint, Zero 2026-12-11: prove, not assume). -/
def resetChannel {ι : Type*} (v : ι → ℝ) : ι → ι → ℝ :=
  fun j _ => v j

/-- **Reset channel is CPTP at the finite seat** (declaration 7):
for a probability weight `v`, `resetChannel v` is a stochastic
channel — entries are `v j ≥ 0`, column sums are `∑ j, v j = 1`.
Trace-preserving proved, not assumed. -/
theorem resetChannel_isStochastic {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hv : IsProbWeight v) : IsStochasticChannel (resetChannel v) :=
  ⟨fun j _ => hv.1 j, fun _ => hv.2⟩

/-- **Reset channel action** (declaration 8):
`channelApply (resetChannel v) w = v` for every probability
weight `w` — one thermalizing step lands exactly on `v`. Hence
`v` is a fixed point, and any fixed point `u` satisfies
`u = channelApply (resetChannel v) u = v`: the fixed point is
UNIQUE, proved. No `Tw = w` hypothesis anywhere except at the
fixed point itself (tautology fence). -/
theorem channelApply_resetChannel {ι : Type*} [Fintype ι] {v w : ι → ℝ}
    (hw : IsProbWeight w) :
    channelApply (resetChannel v) w = v := by
  funext j
  show (∑ i, v j * w i) = v j
  rw [← Finset.mul_sum, hw.2, mul_one]

/-- **Field 5 closed at the Gibbs seat** (declaration 9): for the
reset-to-Gibbs channel at energy `E`, inverse temperature `β`, and
any probability weight `w` (finite entropy automatic at the finite
seat), the certificate `C(w) = D(w ‖ Tw)` satisfies BOTH validity
clauses with nothing assumed: `0 ≤ C(w)`, and
`C(w) = 0 ⟺ w = gibbsProb E β`; moreover `w ≠ gibbsProb E β`
implies `C(w) > 0` — the certificate can fail. `w_* = gibbsProb E β`
is the Planck/Gibbs state, full support by `gibbsProb_pos`,
unique fixed point by `channelApply_resetChannel`. P-S4-1 is NOT
opened: this pins the reference for THIS channel only, by
construction, and claims nothing about other channels. -/
theorem gibbsResetCert_valid {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (E : ι → ℝ) (β : ℝ) {w : ι → ℝ} (hw : IsProbWeight w) :
    0 ≤ planckCert (resetChannel (ModularVariance.gibbsProb E β)) w ∧
    (planckCert (resetChannel (ModularVariance.gibbsProb E β)) w = 0 ↔
      w = ModularVariance.gibbsProb E β) ∧
    (w ≠ ModularVariance.gibbsProb E β →
      0 < planckCert (resetChannel (ModularVariance.gibbsProb E β)) w) := by
  classical
  set v := ModularVariance.gibbsProb E β with hv_def
  have hv : IsProbWeight v :=
    ⟨fun i => le_of_lt (ModularVariance.gibbsProb_pos E β i),
     ModularVariance.sum_gibbsProb E β⟩
  have hT : IsStochasticChannel (resetChannel v) :=
    resetChannel_isStochastic hv
  have happly : channelApply (resetChannel v) w = v :=
    channelApply_resetChannel hw
  have hs : ∀ j, 0 < channelApply (resetChannel v) w j := by
    intro j
    rw [happly]
    exact ModularVariance.gibbsProb_pos E β j
  have huniq : ∀ u : ι → ℝ, IsProbWeight u →
      channelApply (resetChannel v) u = u → u = v := by
    intro u hu hfix
    rw [channelApply_resetChannel hu] at hfix
    exact hfix.symm
  have hfixv : channelApply (resetChannel v) v = v :=
    channelApply_resetChannel hv
  refine ⟨planckCert_nonneg hT hw hs,
    planckCert_eq_zero_iff_eq_fixedPoint hT hw hs hv hfixv huniq, ?_⟩
  intro hne
  rcases eq_or_lt_of_le (planckCert_nonneg hT hw hs) with h0 | hpos
  · exact absurd ((planckCert_eq_zero_iff_eq_fixedPoint hT hw hs hv
      hfixv huniq).mp h0.symm) hne
  · exact hpos

/-- **Ceiling card for P-KHP-1 Field 5** (declaration 10,
definition, no theorem): the channel clause is sustained ONLY
under the thermalizing-step construction (Reading 2). Reading 1
as written is struck — tautology. Reading 3 factorization is a
separate clause, neither discharged nor refused here. No concrete
thermalizing channel constructed; `w_*` not pinned to a Planck/Gibbs
weight for any concrete `T` (downstream, cf. P-S4-1); boundary
support case not claimed; no `σ`, no second-law content,
MT-ACME-1 FRONTIER. NO CLAIM; dials 1/4, move 0. -/
def PlanckCertificateCeiling : Prop := True

end ThetLogos
