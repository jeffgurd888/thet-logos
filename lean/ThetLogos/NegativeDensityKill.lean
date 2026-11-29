import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import ThetLogos.NegativeDensityFinOne

/-!
# ThetLogos.NegativeDensityKill — Brick 2b: K-NED FIRES

Working label only — naming is Zero's hand. Brick 2b of
the Negative Energy Density Pin (the second half of Brick
2, split at the small-brick cap); scope of record:
`~/workspace/your_files/negative-energy-density-pin-scope-DRAFT-2026-11-26.md`.
Brick 2a is `ThetLogos.NegativeDensityFinOne` (the
one-microstate seat's read-offs).

TIER: T5 as physics, NO CLAIM — under EVERY outcome of
this line. The finite core is T1-or-kill, and this brick
is the kill. Dials 0/4. No gravity object.

## The verdict, at the head

**K-NED FIRES. The identification is DEAD at the finite
level, on the registered seat class, by the scope's own
pre-registered wording.**

The pre-registered kill (Brick 0's face, the scope's
charge): if the density functional attains its negative
extreme at any configuration that is not maximal-entropy
or not zero-charge — or if no maximal-entropy zero-charge
configuration attains it — the identification is dead.

On the one-microstate seat (`Fin 1`, `q ≡ 1`), where
Brick 2a showed weight and charge are the same number:

1. The density `f(t) = t² + t * log t` ATTAINS its
   negative extreme: `f(1/4) = 1/16 - (log 2)/2 < 0`, the
   function is nonnegative off a compact band, and on the
   band it attains a minimum — a global minimiser `t₀`
   exists (`nedFinOneDensityFun_exists_min`).
2. NO configuration on this seat has maximal entropy
   (Brick 2a: entropy is unbounded above), so the
   minimiser at `t₀` is not maximal-entropy — and the
   characterisation's right-hand side is satisfied by
   nothing at all.

Hence `nedExtremalCharacterization (q ≡ 1)` on `Fin 1`
is FALSE (`ned_kNED_fires`): its left-hand side holds at
the minimiser while its right-hand side cannot. The
density's negative extreme is attained, and it is
attained at a configuration that is not a
maximal-entropy zero-charge configuration. That is the
kill's exact pre-registered shape, and it banks at the
same rank as a proof would have.

Where the line died, stated plainly: Brick 0 registered
the seat class as ALL weight functions, and over that
class the entropy functional has no maximum anywhere —
the "balanced state" the seeing names is a direction the
entropy runs in (Brick 1's exhibit), not a configuration;
and on the one seat where the density's extreme is a
configuration, it sits off the named locus. No re-aiming
of the functionals is attempted: per the scope, that
would take a new scope and Zero's word.
-/

namespace ThetLogos

/-- **The one-variable density on the Fin 1 seat.**
`f(t) = t² + t * log t` — Brick 2a's density formula, as
a named function of the single weight `t`, so the
attainment argument below speaks about one object. -/
noncomputable def nedFinOneDensityFun (t : ℝ) : ℝ :=
  t ^ 2 + t * Real.log t

/-- **The density of a configuration is `f` of its
weight.** The bridge from Brick 2a's formula to the named
one-variable function. -/
theorem nedFinOneDensity_eq (p : Fin 1 → ℝ) :
    nedDensity (fun _ => (1 : ℤ)) p = nedFinOneDensityFun (p 0) :=
  nedFinOneDensity p

/-- **`f(1/4) < 0`: the density goes negative.** At
`t = 1/4`, `f = 1/16 - (log 2)/2`, and `log 2 > 0.69`
makes that negative: the negative extreme, if attained,
is a genuinely negative value — not the zero
configuration's `0`. -/
theorem nedFinOneDensityFun_at_quarter :
    nedFinOneDensityFun (1 / 4) < 0 := by
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have h : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h, Real.log_pow]
    norm_num
  have h14 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
    rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv, h4]
  rw [nedFinOneDensityFun, h14]
  have h2 := Real.log_two_gt_d9
  nlinarith [h2]

/-- **`f` is nonnegative at nonpositive weights.** For
`t ≤ 0`: writing `u = -t ≥ 0`, `f(t) = u² - u * log u`
and `log u ≤ u` bounds the second term by the first. The
density's negative values live at positive weights only. -/
theorem nedFinOneDensityFun_nonneg_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    0 ≤ nedFinOneDensityFun t := by
  rcases eq_or_lt_of_le ht with rfl | ht'
  · rw [nedFinOneDensityFun]
    norm_num [Real.log_zero]
  · have hu : (0 : ℝ) < -t := by linarith
    have hlog : Real.log t = Real.log (-t) := by
      have h := Real.log_neg_eq_log (-t)
      rwa [neg_neg] at h
    have hle : Real.log (-t) ≤ -t := by
      have h := Real.log_le_sub_one_of_pos hu
      linarith
    have hmul : (-t) * Real.log (-t) ≤ (-t) * (-t) :=
      mul_le_mul_of_nonneg_left hle hu.le
    rw [nedFinOneDensityFun, hlog]
    nlinarith [hmul]

/-- **`f` is positive at weights of absolute value ≥ 2.**
For `t ≥ 2` the term `t * log t` is already positive. For
`t ≤ -2`, `log (-t) ≤ -t - 1` leaves `f(t) ≥ -t ≥ 2`.
Outside the band `[-2, 2]`, the density is strictly
positive — the negative extreme is a band phenomenon. -/
theorem nedFinOneDensityFun_pos_of_two_le_abs {t : ℝ} (ht : 2 ≤ |t|) :
    0 < nedFinOneDensityFun t := by
  by_cases ht0 : (0 : ℝ) ≤ t
  · have ht2 : (2 : ℝ) ≤ t := by
      rwa [abs_of_nonneg ht0] at ht
    have hlog : (0 : ℝ) < Real.log t := Real.log_pos (by linarith)
    rw [nedFinOneDensityFun]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < t) hlog, sq_pos_of_pos (by linarith : (0 : ℝ) < t)]
  · have ht0 : t < 0 := lt_of_not_ge ht0
    have ht2 : t ≤ -2 := by
      have h := abs_of_neg ht0
      rw [h] at ht
      linarith
    have hu : (0 : ℝ) < -t := by linarith
    have hlog : Real.log t = Real.log (-t) := by
      have h := Real.log_neg_eq_log (-t)
      rwa [neg_neg] at h
    have hle : Real.log (-t) ≤ -t - 1 := Real.log_le_sub_one_of_pos hu
    have hmul : (-t) * Real.log (-t) ≤ (-t) * (-t - 1) :=
      mul_le_mul_of_nonneg_left hle hu.le
    rw [nedFinOneDensityFun, hlog]
    nlinarith [hmul]

/-- **Inside the band's lower edge, `f` stays above
`f(1/4)`.** For `0 < t < 1/16`: `t * log (1/t) ≤
t * log 16 + 1/16 ≤ (log 2)/4 + 1/16` (splitting
`1/t = 16 * (1/(16t))` and bounding `log y ≤ y - 1`), so
`f(t) ≥ -((log 2)/4 + 1/16) > 1/16 - (log 2)/2 = f(1/4)`,
the last step being `log 2 > 1/2`. The minimum is not
hiding against the `0` edge either. -/
theorem nedFinOneDensityFun_gt_quarter_of_band {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1 / 16) :
    nedFinOneDensityFun (1 / 4) < nedFinOneDensityFun t := by
  have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    have h : (16 : ℝ) = 2 ^ 4 := by norm_num
    rw [h, Real.log_pow]
    norm_num
  have h2 := Real.log_two_gt_d9
  have hlog16 : (0 : ℝ) < Real.log 16 := Real.log_pos (by norm_num)
  -- split 1/t = 16 * (1 / (16 * t)) and bound the second factor's log
  have h16t : (0 : ℝ) < 16 * t := mul_pos (by norm_num) ht0
  have hsplit : (1 : ℝ) / t = 16 * (1 / (16 * t)) := by
    field_simp [ne_of_gt h16t]
  have hy : (0 : ℝ) < 1 / (16 * t) := one_div_pos.mpr h16t
  have hlogy : Real.log (1 / (16 * t)) ≤ 1 / (16 * t) - 1 :=
    Real.log_le_sub_one_of_pos hy
  have hty : t * (1 / (16 * t)) = 1 / 16 := by
    field_simp [ne_of_gt h16t]
  have hlog1t : Real.log (1 / t) = Real.log 16 + Real.log (1 / (16 * t)) := by
    rw [hsplit, Real.log_mul (by norm_num) (ne_of_gt hy)]
  have hbound : t * Real.log (1 / t) ≤ (Real.log 2) / 4 + 1 / 16 := by
    rw [hlog1t]
    have h1 : t * Real.log (1 / (16 * t)) ≤ 1 / 16 := by
      have h := mul_le_mul_of_nonneg_left hlogy ht0.le
      have h' : t * (1 / (16 * t) - 1) = 1 / 16 - t := by
        rw [mul_sub, hty]; ring
      rw [h'] at h
      linarith [ht0]
    have h2' : t * Real.log 16 ≤ (1 / 16) * Real.log 16 :=
      mul_le_mul_of_nonneg_right ht1.le hlog16.le
    have h3 : (1 / 16 : ℝ) * Real.log 16 = Real.log 2 / 4 := by
      rw [h16]; ring
    linarith [h1, h2', h3]
  have hlogt : Real.log (1 / t) = -Real.log t := by
    rw [one_div, Real.log_inv]
  have hft : nedFinOneDensityFun t ≥ -((Real.log 2) / 4 + 1 / 16) := by
    rw [nedFinOneDensityFun]
    have h4 : t * Real.log t = -(t * Real.log (1 / t)) := by
      rw [hlogt]; ring
    nlinarith [hbound, sq_nonneg t, h4]
  have hfq : nedFinOneDensityFun (1 / 4) = 1 / 16 - Real.log 2 / 2 := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have h : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h, Real.log_pow]
      norm_num
    have h14 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
      rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv, h4]
    rw [nedFinOneDensityFun, h14]
    ring
  rw [hfq]
  linarith [hft, h2]

/-- **The negative extreme IS attained on this seat.**
The density `f` attains a global minimum: it is
continuous on the compact band `[1/16, 2]` (extreme value
theorem), its value at `1/4` in the band is negative, and
outside the band — at nonpositive weights, past `2`, and
in `(0, 1/16)` — every value exceeds that negative one.
The minimiser `t₀` is a configuration whose density is
the seat's negative extreme. -/
theorem nedFinOneDensityFun_exists_min :
    ∃ t₀ : ℝ, ∀ t : ℝ, nedFinOneDensityFun t₀ ≤ nedFinOneDensityFun t := by
  have hcont : ContinuousOn nedFinOneDensityFun (Set.Icc (1 / 16) 2) := by
    unfold nedFinOneDensityFun
    apply ContinuousOn.add
    · exact continuousOn_id.pow 2
    · apply ContinuousOn.mul continuousOn_id
      apply Real.continuousOn_log.mono
      rintro s hs
      simp only [Set.mem_Icc] at hs
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith [hs.1]
  obtain ⟨t₀, ht₀mem, ht₀min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num)) hcont
  have hquarter : (1 / 4 : ℝ) ∈ Set.Icc (1 / 16) 2 := by
    constructor <;> norm_num
  have ht₀q : nedFinOneDensityFun t₀ ≤ nedFinOneDensityFun (1 / 4) :=
    ht₀min hquarter
  have hqneg : nedFinOneDensityFun (1 / 4) < 0 :=
    nedFinOneDensityFun_at_quarter
  refine ⟨t₀, fun t => ?_⟩
  by_cases htI : t ∈ Set.Icc (1 / 16) 2
  · exact ht₀min htI
  · simp only [Set.mem_Icc, not_and_or] at htI
    rcases htI with htI | htI
    · -- t < 1/16: split at 0
      have htI' : t < 1 / 16 := lt_of_not_ge htI
      by_cases ht0 : t ≤ 0
      · exact le_trans (le_trans ht₀q hqneg.le)
          (nedFinOneDensityFun_nonneg_of_nonpos ht0)
      · have ht0 : (0 : ℝ) < t := lt_of_not_ge ht0
        exact le_trans ht₀q
          (nedFinOneDensityFun_gt_quarter_of_band ht0 htI').le
    · -- t > 2
      have ht2' : (2 : ℝ) < t := lt_of_not_ge htI
      have habs : 2 ≤ |t| := by
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ t)]
        exact ht2'.le
      exact le_trans (le_trans ht₀q hqneg.le)
        (nedFinOneDensityFun_pos_of_two_le_abs habs).le

/-- **K-NED FIRES.** The pinned characterisation is FALSE
on the one-microstate seat at `q ≡ 1`: the density's
negative extreme is attained (at the minimiser of the
previous theorem, transported to configurations), while
no configuration on the seat has maximal entropy — so a
configuration attains the extreme without being a
maximal-entropy zero-charge configuration, the
pre-registered kill's exact shape. The identification
"negative energy density = maximal thermal entropy with
0 static charge" is DEAD at the finite level on the
registered seat class. -/
theorem ned_kNED_fires :
    ¬ nedExtremalCharacterization (Ω := Fin 1) (fun _ => (1 : ℤ)) := by
  intro h
  have h' := h
  unfold nedExtremalCharacterization at h'
  obtain ⟨t₀, ht₀⟩ := nedFinOneDensityFun_exists_min
  set p₀ : Fin 1 → ℝ := fun _ => t₀ with hp₀
  have hmin : ∀ r : Fin 1 → ℝ,
      nedDensity (fun _ => (1 : ℤ)) p₀ ≤ nedDensity (fun _ => (1 : ℤ)) r := by
    intro r
    rw [nedFinOneDensity_eq, nedFinOneDensity_eq]
    exact ht₀ (r 0)
  obtain ⟨hmaxent, -⟩ := (h' p₀).mp hmin
  obtain ⟨r, hr⟩ := nedFinOne_no_max_entropy p₀
  exact (not_lt.mpr (hmaxent r)) hr

/-- **The kill's witness, in positive form.** There is a
configuration on the Fin 1 seat that attains the density's
negative extreme and is NOT maximal-entropy: the
minimiser itself. Recorded so the kill stands in the
record as an exhibited object, not only as a negation. -/
theorem ned_K_NED_witness :
    ∃ p : Fin 1 → ℝ,
      (∀ r : Fin 1 → ℝ,
        nedDensity (fun _ => (1 : ℤ)) p ≤ nedDensity (fun _ => (1 : ℤ)) r) ∧
        ¬ (∀ r : Fin 1 → ℝ, nedEntropy r ≤ nedEntropy p) := by
  obtain ⟨t₀, ht₀⟩ := nedFinOneDensityFun_exists_min
  refine ⟨fun _ => t₀, fun r => ?_, fun hmax => ?_⟩
  · rw [nedFinOneDensity_eq, nedFinOneDensity_eq]
    exact ht₀ (r 0)
  · obtain ⟨r, hr⟩ := nedFinOne_no_max_entropy (fun _ => t₀)
    exact (not_lt.mpr (hmax r)) hr

end ThetLogos
