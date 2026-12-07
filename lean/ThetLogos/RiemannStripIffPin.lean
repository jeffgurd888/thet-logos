/-
# RiemannStripIffPin — the strip iff, completed (ζ-side statement fidelity)

**Working label only** (`RiemannStripIffPin` — final naming is Zero's hand).
Priced by the Riemann line scope of 2026-12-05
(~/workspace/your_files/riemann-line-scope-2026-12-05.md, §4.2), fired on
Zero's word ("All", 2026-12-05 00:38 EST).

**CHARTER: STATEMENT FIDELITY ONLY · PARTS OF RH CLOSED: 0 · THE RH DIAL
STAYS 0 · DIAL-INELIGIBLE · NO CLAIM.** This brick completes the equivalence
between the two *formulations of the target* frozen in `RiemannStatementPin`
(`RiemannHypothesisTarget` and `CriticalStripTarget`). The iff is a fact
about two formulations of the target, not about any zero: no zero is
located, excluded, or counted by this brick; it excludes no zero from the
line and proves no zero is on it. The classical zero-free region (a
different, stronger, unlanded theorem family) is untouched by it.

WHAT IT DOES. `RiemannStatementPin` proved the cheap direction
(`criticalStripTarget_of_target`) and flagged the converse on its face as
functional-equation bridge work: a nontrivial zero lies in the open strip.
This brick lands that converse — declarations 1–2 (strip containment of
nontrivial zeros), declaration 3 (the flagged converse), declaration 4
(the completed iff, folding declaration 3 with the banked cheap direction,
cited, never re-proved).

STRENGTH DISCLOSURE, on the face: declaration 1's input is the
PNT-strength nonvanishing theorem `riemannZeta_ne_zero_of_one_le_re`
(Mathlib, `NumberTheory/LSeries/Nonvanishing.lean`) — upstream's theorem,
cited, never re-proved and never called ours. It covers the line Re = 1
itself. Declaration 2's inputs are likewise upstream's: the functional
equation `completedRiemannZeta_one_sub` and the Γ-factor API. The analytic
content of this brick is Mathlib's; the house's content is the fidelity
completion and nothing more. All ζ ancestry in the proofs is Register-2 /
dependency material, reported as such, never merged into the strict census.

STRIKE-CHECK (2026-12-05, against the pinned Mathlib v4.35.0-rc3, rev
516d31250e96c4e8e76888c3d8e2e43a9642b9ee): PASS — every cited form read
firsthand and found exactly as the scope recorded:
`riemannZeta_ne_zero_of_one_le_re ⦃s : ℂ⦄ (hs : 1 ≤ s.re) :
riemannZeta s ≠ 0` (Nonvanishing.lean:413);
`completedRiemannZeta_one_sub (s : ℂ) : completedRiemannZeta (1 - s) =
completedRiemannZeta s` (RiemannZeta.lean:106);
`riemannZeta_one_sub {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) (hs' : s ≠ 1)`
(RiemannZeta.lean:178); `riemannZeta_def_of_ne_zero {s : ℂ} (hs : s ≠ 0) :
riemannZeta s = completedRiemannZeta s / Gammaℝ s` (RiemannZeta.lean:154);
`Gammaℝ_def (s : ℂ) : Gammaℝ s = π ^ (-s / 2) * Gamma (s / 2)`
(Gamma/Deligne.lean:47); `Complex.Gamma_ne_zero {s : ℂ}
(hs : ∀ m : ℕ, s ≠ -m) : Gamma s ≠ 0` (Gamma/Beta.lean:427);
`riemannZeta_zero : riemannZeta 0 = -1 / 2` (RiemannZeta.lean:151).
PROOF-ROUTE NOTE, disclosed: declaration 2 is proved through the
completed-ζ functional equation (with `riemannZeta_def_of_ne_zero` and the
Γ-factor API — the scope's named inputs for the left half), NOT through
`riemannZeta_one_sub`, whose hypothesis `∀ n : ℕ, s ≠ -n` quantifies over
every negative integer and is not discharged at odd `n` by the pin's
exclusions alone; the completed-ζ route needs only the exclusions
`IsNontrivialZetaZero` carries. The priced statements are untouched by
this choice.

KILLS, pre-registered on the face (scope §5):
- K-RH-ANALOG — fires on any text presenting a finite spectral object as
  a Hilbert–Pólya instance, an RH analog with evidentiary weight, or
  progress toward a spectral proof of RH. Nothing in this brick is a
  spectral object.
- K-RH-COINCIDE — fires on any presentation of a value agreement (a
  finite spectrum matching zero ordinates, a finite count matching N(T))
  as a derivation. Under the NO COINCIDENCE doctrine an agreement without
  a mechanism is unexplained, not evidence.
- K-RH-PRIMITIVE — fires on any billing of this brick (or any ζ-side
  board work) as content of the proto primitives, the thet chain, or the
  spectral-triple line. This brick's seat is Mathlib's ζ.
- K-RH-STRIP-CAP (this brick's grade cap) — fires on any statement of the
  strip iff beyond its landing grade: as zero-location progress, as a
  zero-free result (it is strip *containment of the target's own zeros*,
  a fidelity fact), as evidence for RH, or as closing any part of RH.
  Parts closed: 0, permanently, on this face.
- Standing board kills, unchanged and armed: K-RH3-NAME, K-RH3-COUNT,
  K-RH3-REGION-READ, K-RH3-NUMERICS.

GRADE IF LANDED: lane-grade T5 statement pin with T1-form theorems.
Census grade only via a parent integration. House dials untouched (1/4);
the RH dial is 0 before, during, and after.
-/

import Mathlib.Tactic
import ThetLogos.RiemannStatementPin
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace ThetLogos

/-- A nontrivial zero has real part `< 1`: on the closed half-plane
`re s ≥ 1` (the line `re s = 1` included) Mathlib's nonvanishing theorem
— upstream's, PNT-strength, cited — forbids zeros. This is strip
containment of the target's own zeros, a fidelity fact, NOT a zero-free
region and NOT progress on RH (K-RH-STRIP-CAP). -/
theorem nontrivialZero_re_lt_one {s : ℂ} (hs : IsNontrivialZetaZero s) :
    s.re < 1 := by
  by_contra h
  push_neg at h
  exact riemannZeta_ne_zero_of_one_le_re h hs.1

/-- A nontrivial zero has real part `> 0`: the functional-equation half.
Transported by `completedRiemannZeta_one_sub`, a zero with `re s ≤ 0`
would give a zero at `1 - s` with `re (1 - s) ≥ 1`, excluded by the
nonvanishing input — except exactly at the trivial zeros, which
`IsNontrivialZetaZero` excludes (they are eaten by the Γ factor of
`Gammaℝ`, which is why the transport runs through `completedRiemannZeta`
and `riemannZeta_def_of_ne_zero`). Statement fidelity only: this locates
the target's zeros inside the strip the target already speaks about
(K-RH-STRIP-CAP). -/
theorem nontrivialZero_re_pos {s : ℂ} (hs : IsNontrivialZetaZero s) :
    0 < s.re := by
  obtain ⟨hz, htriv, hs1⟩ := hs
  by_contra hle
  push_neg at hle
  -- `s ≠ 0`, since `ζ(0) = -1 / 2 ≠ 0`.
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hz
    norm_num at hz
  have h2 : s = 2 * (s / 2) := by ring
  -- `Γ (s / 2) ≠ 0`: `s / 2` is never a nonpositive integer — `s` is
  -- neither `0` nor one of the trivial zeros `-2 * (m + 1)`.
  have hGam : Complex.Gamma (s / 2) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro m hm
    rcases m with _ | m
    · simp only [Nat.cast_zero, neg_zero] at hm
      exact hs0 (by rw [h2, hm, mul_zero])
    · apply htriv
      refine ⟨m, ?_⟩
      rw [h2, hm]
      push_cast
      ring
  -- Hence the Γ factor `Gammaℝ s = π ^ (-s / 2) * Γ (s / 2)` is nonzero.
  have hGR : Complex.Gammaℝ s ≠ 0 := by
    rw [Complex.Gammaℝ_def]
    apply mul_ne_zero _ hGam
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast Real.pi_ne_zero :
      ((Real.pi : ℝ) : ℂ) ≠ 0)]
    exact Complex.exp_ne_zero _
  -- Hence `Λ s = 0`, from `ζ s = Λ s / Gammaℝ s` and `ζ s = 0`.
  have hΛ : completedRiemannZeta s = 0 := by
    have hdef := riemannZeta_def_of_ne_zero hs0
    rw [hz] at hdef
    rcases div_eq_zero_iff.mp hdef.symm with h | h
    · exact h
    · exact absurd h hGR
  -- Transport by the functional equation: `Λ (1 - s) = Λ s = 0`.
  have hΛ1 : completedRiemannZeta (1 - s) = 0 := by
    rw [completedRiemannZeta_one_sub]
    exact hΛ
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hz1 : riemannZeta (1 - s) = 0 := by
    rw [riemannZeta_def_of_ne_zero h1s, hΛ1, zero_div]
  have hge : (1 : ℝ) ≤ (1 - s).re := by
    rw [Complex.sub_re, Complex.one_re]
    linarith
  exact riemannZeta_ne_zero_of_one_le_re hge hz1

/-- The direction `RiemannStatementPin` flagged and left: the strip form
implies the pinned target, because a nontrivial zero lies in the open
strip (declarations 1–2), where the strip form seats it on the line.
A fact about two formulations of the target, not about any zero. -/
theorem target_of_criticalStripTarget (h : CriticalStripTarget) :
    RiemannHypothesisTarget := by
  intro s hs
  exact h s hs.1 (nontrivialZero_re_pos hs) (nontrivialZero_re_lt_one hs)

/-- THE COMPLETED IFF. The corpus's Riemann target and its critical-strip
form are the same proposition: the forward direction is the banked
`criticalStripTarget_of_target` (cited, never re-proved); the reverse is
declaration 3 of this brick. **Statement fidelity only — parts of RH
closed: 0, the RH dial stays 0** (K-RH-STRIP-CAP). -/
theorem riemannHypothesisTarget_iff_criticalStripTarget :
    RiemannHypothesisTarget ↔ CriticalStripTarget :=
  ⟨criticalStripTarget_of_target, target_of_criticalStripTarget⟩

end ThetLogos
