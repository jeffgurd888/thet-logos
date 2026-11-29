import Mathlib.Tactic
import Mathlib.NumberTheory.LSeries.ZetaZeros

/-!
# ThetLogos.RiemannZeroCountPin — RH3-1: the distinct-zero counting function

Working label only — naming is Zero's hand. Brick RH3-1 of
the RH-3 line; scope of record:
`~/workspace/your_files/rh3-scope-DRAFT-2026-11-24.md` (§1),
as gated by the RH3-0 obstruction audit
(`~/workspace/your_files/rh3-0-obstruction-audit-2026-11-24.md`:
RH3-1 SURVIVES as scoped). Fired under Zero's "run
everything" of 2026-11-27.

**TIER: T5 — statement pin / registration. NO CLAIM.**
Parts of the Riemann Hypothesis closed by this brick: **0.**
The RH dial stays **0**. No prize language.

## What this brick is

A definitional brick, per scope §1(iii): the DISTINCT-zero
counting function over `riemannZetaZeros` in the strip box,
with finiteness PROVED from the in-pin finiteness on
compacts (`IsCompact.inter_riemannZetaZeros_finite`), not
assumed.

## THE LABELLED HOLE (on the face, per scope §1)

The standard counting function N(T) counts zeros **with
multiplicity**. Multiplicity does not exist in-pin: there
is no order-of-vanishing machinery for ζ's zeros to count
with. The function registered here therefore counts
DISTINCT zeros, and is named accordingly
(`distinctZeroCount`) — it is NOT the standard N(T), and
nothing in this module states the Riemann–von Mangoldt
formula against it: stating that asymptotic here would be
a fidelity failure, since the formula's N(T) counts with
multiplicity. **K-RH3-NAME stands as this brick's fence.**
**K-RH3-COUNT stands beside it:** the count below is taken
over exactly `riemannZetaZeros` ∩ the strip box — the
standard zero set in the standard box — and the membership
receipt (`mem_zetaStripBox`) is the brick's proof that the
set counted is that set.

Zero's gates ride: explicit hypotheses on every statement;
no RH, GRH, or RH-equivalent input is consumed anywhere in
this brick (the counting function is built from the zero
SET, which Mathlib supplies unconditionally); numerical
evidence is Register-2 colour and appears nowhere here.
-/

namespace ThetLogos

/-- **The strip box of zeros.** The distinct nontrivial
zeros of ζ in the box `0 < Re s < 1`, `0 < Im s ≤ T`:
exactly `riemannZetaZeros` cut by the strip conditions.
This is the set the counting function counts — the
standard zero set in the standard box (K-RH3-COUNT's
receipt is `mem_zetaStripBox` below). -/
def zetaStripBox (T : ℝ) : Set ℂ :=
  {s ∈ riemannZetaZeros | 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T}

/-- **Membership in the strip box, unfolded.** A complex
number is in the box iff ζ vanishes at it and its real and
imaginary parts satisfy the strip conditions — the count
is over exactly the standard nontrivial zeros in the box,
no more, no fewer. -/
theorem mem_zetaStripBox {s : ℂ} {T : ℝ} :
    s ∈ zetaStripBox T ↔
      riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T := by
  constructor
  · rintro ⟨hz, h1, h2, h3, h4⟩
    exact ⟨mem_riemannZetaZeros.mp hz, h1, h2, h3, h4⟩
  · rintro ⟨hz, h1, h2, h3, h4⟩
    exact ⟨mem_riemannZetaZeros.mpr hz, h1, h2, h3, h4⟩

/-- **The strip box is finite.** For every height `T`, the
box contains only finitely many distinct zeros: the box
sits inside the closed ball of radius `1 + max T 0` (a
compact set), and a compact set meets `riemannZetaZeros`
in a finite set — Mathlib's in-pin finiteness on compacts,
consumed unconditionally. This finiteness is a theorem of
the brick, not an assumption (scope §1(iii)). -/
theorem zetaStripBox_finite (T : ℝ) : (zetaStripBox T).Finite := by
  have hC : IsCompact (Metric.closedBall (0 : ℂ) (1 + max T 0)) :=
    isCompact_closedBall (0 : ℂ) (1 + max T 0)
  have hfin := hC.inter_riemannZetaZeros_finite
  apply hfin.subset
  rintro s ⟨hz, hre0, hre1, him0, himT⟩
  refine ⟨?_, hz⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hre : s.re * s.re ≤ 1 := by nlinarith [hre0, hre1]
  have hM : (0:ℝ) ≤ max T 0 := le_max_right T 0
  have him : s.im * s.im ≤ (max T 0) * (max T 0) :=
    mul_le_mul (himT.trans (le_max_left T 0)) (himT.trans (le_max_left T 0))
      him0.le hM
  have hnorm : ‖s‖ = Real.sqrt (s.re * s.re + s.im * s.im) := by
    rw [Complex.norm_def, Complex.normSq_apply]
  rw [hnorm]
  calc Real.sqrt (s.re * s.re + s.im * s.im)
      ≤ Real.sqrt ((1 + max T 0) * (1 + max T 0)) :=
        Real.sqrt_le_sqrt (by nlinarith [hre, him, hM])
    _ = 1 + max T 0 := by
        rw [Real.sqrt_mul_self (by positivity)]

/-- **The distinct-zero counting function.** The number of
distinct nontrivial zeros of ζ in the strip box at height
`T` — the cardinality of `zetaStripBox T`, finite by the
theorem above. Registered under a name that does not
collide with the standard N(T): this count is over
DISTINCT zeros, and the multiplicity gap is this module's
labelled hole, stated on its face. -/
noncomputable def distinctZeroCount (T : ℝ) : ℕ :=
  (zetaStripBox T).ncard

/-- **No height, no zeros.** At nonpositive height the box
is empty — its imaginary-part conditions `0 < Im s ≤ T`
are already contradictory — so the distinct-zero count
vanishes. A receipt that the count reads the box it
claims to read. -/
theorem distinctZeroCount_eq_zero_of_nonpos {T : ℝ} (hT : T ≤ 0) :
    distinctZeroCount T = 0 := by
  have hempty : zetaStripBox T = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro s ⟨-, -, -, him0, himT⟩
    linarith
  rw [distinctZeroCount, hempty, Set.ncard_empty]

/-- **The count is monotone in the height.** A taller box
counts at least as many distinct zeros: the boxes nest,
and the count is a cardinality over a proved-finite set.
Monotonicity is a property of the counting function, not
a distribution statement — it locates no zero. -/
theorem distinctZeroCount_mono {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) :
    distinctZeroCount T₁ ≤ distinctZeroCount T₂ := by
  apply Set.ncard_le_ncard _ (zetaStripBox_finite T₂)
  rintro s ⟨hz, hre0, hre1, him0, himT⟩
  exact ⟨hz, hre0, hre1, him0, le_trans himT h⟩

end ThetLogos
