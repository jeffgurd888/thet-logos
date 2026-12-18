import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import ThetLogos.WhaleLaneRealExpPin

/-!
# WhaleLaneExpBridgePin — Whale Lane bite W-008: the bridge and
# convergence ground of W-002, re-founded in-tree

**NO CLAIM. Dials 1/4, moved 0. Lane file: not imported into the
root, no census change until a parent integration (WHALE-LANE.md
house rules). Zero sorry.**

## The bite

W-002 (`WhaleLaneRealExpPin`) founded our exponential seat
`whaleExp` and proved the correspondence bridge `whaleExp_eq_exp`
across Mathlib's `Real.exp`, naming on its face the still-external
ground the bridge and the Door-1 cluster stand on, queued as bite
**W-008**:

* `Real.summable_pow_div_factorial` — the series converges for
  every real `x` (the ground under `whaleExp_summable` and the
  Door-1 nonnegative cluster);
* `NormedSpace.exp_eq_tsum_div` — the `NormedSpace.exp` seat is
  the `x ^ n / n!` series;
* `Real.exp_eq_exp_ℝ` — Mathlib's `Real.exp` is its
  `NormedSpace.exp ℝ` seat.

This file re-founds all three, in the lane's Door-1 / honest
Door-2 pattern. No proof below cites any of the three target
lemmas.

## What this file does, exactly

* **Convergence, Door 1 (ratio test).**
  `summable_pow_div_factorial_door1` re-proves
  `Summable fun n => x ^ n / (n ! : ℝ)` from the ratio test: past
  any `N` with `2‖x‖ < N`, each term's norm is at most half the
  previous term's norm, since the successive ratio is
  `‖x‖ / (n + 1)`. The generic ratio-test lemma
  `summable_of_ratio_norm_eventually_le` is the named ground —
  a general summability test, not an `exp` fact.
  `whaleExp_summable_door1` restates the seat's summability on
  this in-tree ground.
* **The `NormedSpace.exp` seat, Door 1 from its series.**
  `whaleExpSeries_apply_div` evaluates the `expSeries` term from
  its definition: the `n`-th term at a constant input is
  `x ^ n / n!` (the multilinear product over `Fin n` of a
  constant is `x ^ n`; the rational scalar `(n ! : ℚ)⁻¹` agrees
  with the `𝔸`-scalar `(n ! : 𝔸)⁻¹` by `inv_natCast_smul_eq`).
  `whaleNormedExp_eq_tsum_div` then reads
  `NormedSpace.exp x = ∑' n, x ^ n / n!` off the series sum by
  `tsum_congr`. Its one named ground is
  `NormedSpace.exp_eq_expSeries_sum ℚ` — the definitional
  unfolding of the irreducible `exp` as the sum of its own
  defining series, one step above the definition; it is **not**
  one of the three target lemmas, and everything past it
  (term evaluation, division form, tsum congruence) is proved
  here. Corollary `whaleExp_eq_normedExp`: our seat **is**
  `NormedSpace.exp ℝ`, proved from our seat's definition
  directly — this is the agreement W-002's bridge crossed
  Mathlib's characterizations to reach.
* **`Real.exp_eq_exp_ℝ`, Door 2 re-founded.**
  `whaleComplex_summable_pow_div_factorial` lifts the Door-1
  convergence to `ℂ` by norm comparison against the real series
  at `‖z‖`. `whaleComplexExp_eq_tsum` proves
  `Complex.exp z = ∑' n, z ^ n / n!` from `Complex.exp`'s own
  definition: it is the CauSeq limit of its partial sums
  (`CauSeq.tendsto_limit`, the definitional property of the
  completion), the same partial sums converge to the tsum by
  the in-tree summability, and limits in a Hausdorff space are
  unique. `whaleRealExp_eq_normedExp` closes the bite:
  `Real.exp x = NormedSpace.exp x`, by casting to `ℂ` with
  `Complex.ofReal_exp` (a basic cast lemma, proved in Mathlib
  from `exp_conj`, independent of the targets) and
  `Complex.ofReal_tsum`, and applying the two in-tree series
  characterizations on each side.

## The fence, on its face — what this proof stands on

Named ground, none of it a target lemma: the generic ratio test
`summable_of_ratio_norm_eventually_le`; the definitional
unfolding `NormedSpace.exp_eq_expSeries_sum`; the cast lemmas
`Complex.ofReal_exp`, `Complex.ofReal_tsum`,
`Complex.ofReal_inj`; the definitional CauSeq limit property
`CauSeq.tendsto_limit`; generic sum API (`HasSum.tendsto_sum_nat`,
`tendsto_nhds_unique`, `Summable.of_norm_bounded`, `tsum_congr`);
finite combinatorics (`Nat.factorial_succ`,
`Nat.cast_commute`).

## What this file does NOT do — the partial, at full rank

The W-002 module's own proofs are untouched: `whaleExp_summable`
and the bridge `whaleExp_eq_exp` still cite the original Mathlib
lemmas in that file, exactly as its header declares. This bite
banks the in-tree Door-1 / re-founded replacements alongside
them, in the same pattern as W-006 (`whaleExp_add_door1`) and
W-007. The cited register is unchanged by this bite (491,190):
no closure decrement is claimed — the whale closure count is
unmeasured, and the lane does not smooth what it has not
measured. The rest of the `Real.exp` API surface (derivatives,
`Real.log`, bounds) stays cited-external, as W-002 recorded.
Nothing toward any official statement. NO CLAIM.
-/

open scoped Nat Topology
open Filter

namespace ThetLogos

/-- **W-008 (Door 1, ratio test).** `Summable fun n => x ^ n / n!`
for every real `x` — the in-tree replacement for
`Real.summable_pow_div_factorial`. Past any `N` with
`2‖x‖ < N` the successive ratio `‖x‖ / (n + 1)` is at most
`1 / 2`, so each term's norm is at most half the previous one.
Stands on the generic ratio test
`summable_of_ratio_norm_eventually_le`, not on any `exp` fact. -/
theorem summable_pow_div_factorial_door1 (x : ℝ) :
    Summable fun n : ℕ => x ^ n / (Nat.factorial n : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖x‖)
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  rw [eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hcast : (2 : ℝ) * ‖x‖ ≤ (n : ℝ) + 1 := by
    have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hratio : ‖x‖ / ((n : ℝ) + 1) ≤ 1 / 2 := by
    rw [div_le_iff₀ hn1]
    linarith
  calc ‖x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)‖
      = ‖x‖ / ((n : ℝ) + 1) * ‖x ^ n / (Nat.factorial n : ℝ)‖ := by
        rw [pow_succ', Nat.factorial_succ, Nat.cast_mul, ← div_mul_div_comm, norm_mul,
          norm_div, norm_natCast, Nat.cast_succ]
    _ ≤ (1 / 2) * ‖x ^ n / (Nat.factorial n : ℝ)‖ :=
        mul_le_mul_of_nonneg_right hratio (norm_nonneg _)

/-- **W-008 (Door 1).** The summability of our own exponential
series, on the in-tree ratio-test ground above — the Door-1
replacement for the ground `whaleExp_summable` (W-002) recorded
against Mathlib's lemma. -/
theorem whaleExp_summable_door1 (x : ℝ) :
    Summable fun n : ℕ => x ^ n / (Nat.factorial n : ℝ) :=
  summable_pow_div_factorial_door1 x

/-- **W-008 (Door 1, term evaluation).** The `n`-th term of the
`NormedSpace.expSeries` at a constant input `x` is
`x ^ n / n!`, evaluated from the definition of `expSeries`:
the multilinear product over `Fin n` of a constant is `x ^ n`,
and the rational scalar `(n ! : ℚ)⁻¹` agrees with the
`𝔸`-scalar `(n ! : 𝔸)⁻¹`. The factorial cast commutes with
`x ^ n` because natural casts are central
(`Nat.cast_commute`). -/
theorem whaleExpSeries_apply_div {𝔸 : Type*} [DivisionRing 𝔸] [Algebra ℚ 𝔸]
    [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] (x : 𝔸) (n : ℕ) :
    NormedSpace.expSeries ℚ 𝔸 n (fun _ => x) = x ^ n / (Nat.factorial n : 𝔸) := by
  calc NormedSpace.expSeries ℚ 𝔸 n (fun _ => x)
      = (n !⁻¹ : ℚ) • x ^ n := by simp [NormedSpace.expSeries]
    _ = (n !⁻¹ : 𝔸) • x ^ n := inv_natCast_smul_eq ℚ 𝔸 _ _
    _ = x ^ n / (Nat.factorial n : 𝔸) := by
        rw [smul_eq_mul, div_eq_mul_inv]
        exact (Nat.cast_commute (n !) (x ^ n)).inv_left₀.eq

/-- **W-008 (Door 1, re-founded).** `NormedSpace.exp x
= ∑' n, x ^ n / n!` in any division ring `𝔸` with a `ℚ`-algebra
structure — the in-tree replacement for
`NormedSpace.exp_eq_tsum_div`. The head step is the
definitional unfolding `NormedSpace.exp_eq_expSeries_sum ℚ`
(named ground in the header, not a target lemma); the series
terms are evaluated in-tree by `whaleExpSeries_apply_div`. -/
theorem whaleNormedExp_eq_tsum_div {𝔸 : Type*} [DivisionRing 𝔸] [Algebra ℚ 𝔸]
    [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] (x : 𝔸) :
    NormedSpace.exp x = ∑' n : ℕ, x ^ n / (Nat.factorial n : 𝔸) := by
  have h := congr_fun (NormedSpace.exp_eq_expSeries_sum (𝔸 := 𝔸) ℚ) x
  rw [h]
  exact tsum_congr fun n => whaleExpSeries_apply_div x n

/-- **W-008 (Door 1, our seat against the general seat).**
`whaleExp x = NormedSpace.exp x` for real `x`, proved from our
seat's own definition and the in-tree series characterization
above — no use of the W-002 bridge and no `Real.exp` lemma. -/
theorem whaleExp_eq_normedExp (x : ℝ) : whaleExp x = NormedSpace.exp x := by
  rw [whaleNormedExp_eq_tsum_div (𝔸 := ℝ) x]
  rfl

/-- **W-008 (Door 1, convergence at `ℂ`).** The complex
exponential series converges for every `z : ℂ`, by norm
comparison against the real series at `‖z‖` — whose
summability is the in-tree `summable_pow_div_factorial_door1`. -/
theorem whaleComplex_summable_pow_div_factorial (z : ℂ) :
    Summable fun n : ℕ => z ^ n / (Nat.factorial n : ℂ) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => ‖z‖ ^ n / (Nat.factorial n : ℝ))
    (summable_pow_div_factorial_door1 ‖z‖) fun n => ?_
  rw [norm_div, norm_pow, norm_natCast]

/-- **W-008 (Door 1, from the definition).** `Complex.exp z
= ∑' n, z ^ n / n!`, proved from `Complex.exp`'s own
definition as the CauSeq limit of its partial sums: the
partial sums converge to `Complex.exp z` by
`CauSeq.tendsto_limit` and to the tsum by the in-tree
summability, and Hausdorff limits are unique. No use of
`Complex.exp_eq_exp_ℂ` or of `NormedSpace.exp_eq_tsum_div`. -/
theorem whaleComplexExp_eq_tsum (z : ℂ) :
    Complex.exp z = ∑' n : ℕ, z ^ n / (Nat.factorial n : ℂ) := by
  have hlim : Tendsto (fun n => ∑ m ∈ Finset.range n, z ^ m / (m ! : ℂ)) atTop
      (nhds (∑' n : ℕ, z ^ n / (Nat.factorial n : ℂ))) :=
    (whaleComplex_summable_pow_div_factorial z).hasSum.tendsto_sum_nat
  have hlim2 : Tendsto (fun n => ∑ m ∈ Finset.range n, z ^ m / (m ! : ℂ)) atTop
      (nhds (CauSeq.lim (Complex.exp' z))) :=
    (Complex.exp' z).tendsto_limit
  have hEq : CauSeq.lim (Complex.exp' z)
      = ∑' n : ℕ, z ^ n / (Nat.factorial n : ℂ) :=
    tendsto_nhds_unique hlim2 hlim
  rw [Complex.exp]
  exact hEq

/-- **W-008 (Door 2, re-founded correspondence).**
`Real.exp x = NormedSpace.exp x` for real `x` — the in-tree
replacement for `Real.exp_eq_exp_ℝ`. Cast to `ℂ`:
`Complex.ofReal_exp` (a basic cast lemma, independent of the
targets) identifies the left side with `Complex.exp ↑x`, the
in-tree `whaleComplexExp_eq_tsum` and
`whaleNormedExp_eq_tsum_div` evaluate both sides as the same
series, and `Complex.ofReal_inj` brings the equality back to
`ℝ`. Neither target lemma is cited, here or transitively
through this proof's in-tree steps. -/
theorem whaleRealExp_eq_normedExp (x : ℝ) :
    Real.exp x = NormedSpace.exp x := by
  have h : ((Real.exp x : ℝ) : ℂ) = ((NormedSpace.exp (𝔸 := ℝ) x : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, whaleComplexExp_eq_tsum,
      whaleNormedExp_eq_tsum_div (𝔸 := ℝ) x, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    push_cast
    ring
  exact Complex.ofReal_inj.mp h

end ThetLogos
