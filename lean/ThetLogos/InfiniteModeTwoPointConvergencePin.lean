import Mathlib.Tactic
import ThetLogos.InfiniteModeUniformControlPin

/-!
# ThetLogos.InfiniteModeTwoPointConvergencePin — Q1 brick (bank lane-grade)

Scope `scope-post265-queue-2026-12-13.md`, Brick Q1. Census of record
17,129 strict / 891 modules, ledger 265 (public `fcaa0a6e`); this brick
is NOT imported into `ThetLogos.lean`, census unmoved, integration is a
separate parent step. One targeted build; fence staggered solo after.

Ledger 265's uniform-control brick left the question on its face:
bounded ℓ² mass gives a uniform bound, not a limit. This brick prices
both sides for seat-dependent families `v w : ∀ e : ℕ, Fin e → ℂ`,
diagonal/off-diagonal two-point
`TPₑ = ⟪fockVac e, finiteField (v e) (finiteField (w e) (fockVac e))⟫_ℂ`,
ℓ² mass `Mᵥ e = Σᵢ ‖v e i‖²`:

* any limit that exists inherits the uniform bound (declaration 1);
* bounded mass alone never earns convergence — an oscillating
  bounded-mass family whose diagonal two-point has no limit
  (**K-CONT-BOUNDED-NE-CONV**, declarations 2–4);
* under the compatibility (tower) hypothesis
  `∀ e (i : Fin e), v (e+1) i.castSucc = v e i` — a hypothesis on the
  family, on the face, NOT proved forced from base-set data — mass
  increments exactly by the new mode's mass, is monotone, and
  compatible + bounded mass ⇒ diagonal two-point converges to the
  supremum mass (declarations 5–6): the first convergence theorem for
  genuinely growing support in the leg (fixed-support constancy cited,
  not re-proved). Given compatibility, bounded mass is also necessary
  (declaration 7, iff).

Stretch declarations 7–8 of the scope (off-diagonal tail bound and
off-diagonal convergence) are dropped per the scope's own fallback and
become Q1b; the diagonal-only brick banks without them. The limit
value in declaration 6 is the supremum of the finite masses; no
continuum object is constructed.

**Fences:** infinite-mode limit leg only. NOT a continuum
distribution, NOT QFT, NOT Wightman, NOT Dirac, no test-function
space. Rung 3b PARK, not discharged. Dial 3 = 0. MT-CONT-1 proper
(forcedness of the tower family) stays open; MT-CONT-3 advances from
static bound to convergence criterion at instance grade, not
discharged in general. Individual evolved two-point control still not
claimed (phase seat unbuilt).

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0.**
−1/|V| is NOT G.
-/

namespace ThetLogos

open Filter Topology
open scoped InnerProductSpace

/-- **A limit inherits the uniform bound** (declaration 1): if the
two-point of seat-dependent families tends to `L` and the ℓ² masses
are bounded by `Bᵥ, B_w` at every seat, then `‖L‖ ≤ √Bᵥ · √B_w`
(ledger 265 uniform bound + `le_of_tendsto`, cited). Bounded mass
controls any limit that exists; it does not create one. -/
theorem finiteField_twoPoint_limit_norm_le
    (v w : ∀ e : ℕ, Fin e → ℂ) {Bv Bw : ℝ} {L : ℂ}
    (hv : ∀ e : ℕ, (∑ i, ‖v e i‖ ^ 2) ≤ Bv)
    (hw : ∀ e : ℕ, (∑ i, ‖w e i‖ ^ 2) ≤ Bw)
    (hL : Tendsto (fun e : ℕ =>
        ⟪fockVac e,
          finiteField (v e) (finiteField (w e) (fockVac e))⟫_ℂ)
      atTop (𝓝 L)) :
    ‖L‖ ≤ Real.sqrt Bv * Real.sqrt Bw :=
  le_of_tendsto ((continuous_norm.tendsto L).comp hL)
    (Filter.Eventually.of_forall
      (finiteField_twoPoint_uniform_norm_le v w hv hw))

/-- **Oscillating family** (declaration 2, definition): mode `0`
carries mass `1` at even seats and `0` at odd seats; support never
grows, mass alternates. The counterexample seat for
K-CONT-BOUNDED-NE-CONV. -/
def oscillatingFamily : ∀ e : ℕ, Fin e → ℂ :=
  fun e i => if i.val = 0 ∧ Even e then 1 else 0

/-- **Oscillating mass is exact and bounded** (declaration 3): the
ℓ² mass is `1` at positive even seats and `0` otherwise, hence
`≤ 1` at every seat — bounded mass, diagonal two-point in `{0, 1}`. -/
theorem oscillatingFamily_mass (e : ℕ) :
    (∑ i, ‖oscillatingFamily e i‖ ^ 2)
        = (if Even e ∧ 0 < e then 1 else 0)
      ∧ (∑ i, ‖oscillatingFamily e i‖ ^ 2) ≤ 1 := by
  have hexact : (∑ i, ‖oscillatingFamily e i‖ ^ 2)
      = (if Even e ∧ 0 < e then 1 else 0) := by
    by_cases he : 0 < e
    · by_cases hEven : Even e
      · simp only [hEven, he, and_true, ↓reduceIte]
        have hterm : ∀ i : Fin e,
            ‖oscillatingFamily e i‖ ^ 2
              = if i = ⟨0, he⟩ then 1 else 0 := by
          intro i
          by_cases hi : i.val = 0
          · have hieq : i = ⟨0, he⟩ := Fin.ext hi
            simp [oscillatingFamily, hEven, hieq]
          · have hine : i ≠ ⟨0, he⟩ :=
              fun h => hi (by rw [h])
            simp [oscillatingFamily, hi, hine]
        rw [Finset.sum_congr rfl (fun i _ => hterm i),
          Finset.sum_ite_eq' Finset.univ (⟨0, he⟩ : Fin e)
            (fun _ : Fin e => (1 : ℝ))]
        simp
      · simp only [hEven, false_and, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro i _
        simp [oscillatingFamily, hEven]
    · have he0 : e = 0 := by omega
      subst he0
      simp
  exact ⟨hexact, by rw [hexact]; split <;> norm_num⟩

/-- **K-CONT-BOUNDED-NE-CONV** (declaration 4, headline kill): the
diagonal two-point of the oscillating family has NO limit, although
its mass is bounded by `1` at every seat (declaration 3) — even
seats give two-point `1`, odd seats `0`, distance `1` apart forever.
Bounded mass alone never earns convergence; any future limit claim
must carry a compatibility/Cauchy hypothesis on its face. -/
theorem oscillatingFamily_twoPoint_no_limit :
    ¬ ∃ L : ℂ, Tendsto (fun e : ℕ =>
        ⟪fockVac e,
          finiteField (oscillatingFamily e)
            (finiteField (oscillatingFamily e) (fockVac e))⟫_ℂ)
      atTop (𝓝 L) := by
  have hTP : ∀ e : ℕ,
      ⟪fockVac e,
          finiteField (oscillatingFamily e)
            (finiteField (oscillatingFamily e) (fockVac e))⟫_ℂ
        = (if Even e ∧ 0 < e then 1 else 0) := by
    intro e
    rw [finiteField_twoPoint_self_eq_sum_norm_sq,
      (oscillatingFamily_mass e).1]
    split <;> simp
  rintro ⟨L, hL⟩
  have hEven : Tendsto (fun k : ℕ =>
        ⟪fockVac (2 * k + 2),
          finiteField (oscillatingFamily (2 * k + 2))
            (finiteField (oscillatingFamily (2 * k + 2))
              (fockVac (2 * k + 2)))⟫_ℂ)
      atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_mono
      (fun k => by simp only [id_eq]; omega) tendsto_id)
  have hEvenConst : (fun k : ℕ =>
        ⟪fockVac (2 * k + 2),
          finiteField (oscillatingFamily (2 * k + 2))
            (finiteField (oscillatingFamily (2 * k + 2))
              (fockVac (2 * k + 2)))⟫_ℂ)
      = fun _ => (1 : ℂ) := by
    funext k
    rw [hTP]
    simp [show Even (2 * k + 2) from ⟨k + 1, by ring⟩]
  rw [hEvenConst] at hEven
  have hL1 : L = 1 :=
    tendsto_nhds_unique hEven tendsto_const_nhds
  have hOdd : Tendsto (fun k : ℕ =>
        ⟪fockVac (2 * k + 1),
          finiteField (oscillatingFamily (2 * k + 1))
            (finiteField (oscillatingFamily (2 * k + 1))
              (fockVac (2 * k + 1)))⟫_ℂ)
      atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_mono
      (fun k => by simp only [id_eq]; omega) tendsto_id)
  have hOddConst : (fun k : ℕ =>
        ⟪fockVac (2 * k + 1),
          finiteField (oscillatingFamily (2 * k + 1))
            (finiteField (oscillatingFamily (2 * k + 1))
              (fockVac (2 * k + 1)))⟫_ℂ)
      = fun _ => (0 : ℂ) := by
    funext k
    rw [hTP]
    simp [Nat.not_even_iff_odd.mpr (⟨k, rfl⟩ : Odd (2 * k + 1))]
  rw [hOddConst] at hOdd
  have hL0 : L = 0 :=
    tendsto_nhds_unique hOdd tendsto_const_nhds
  rw [hL1] at hL0
  exact one_ne_zero hL0

/-- **Compatible mass increments exactly** (declaration 5): under
the tower compatibility `v (e+1) i.castSucc = v e i`, the mass at
seat `e + 1` is the mass at seat `e` plus exactly the new mode's
mass `‖v (e+1) (Fin.last e)‖²`, no remainder — mass is monotone
along a compatible tower. Compatibility is a hypothesis on the
family, not proved forced (MT-CONT-1 proper stays open). -/
theorem compatible_mass_succ (v : ∀ e : ℕ, Fin e → ℂ)
    (hcompat : ∀ e (i : Fin e), v (e + 1) i.castSucc = v e i)
    (e : ℕ) :
    (∑ i, ‖v (e + 1) i‖ ^ 2)
      = (∑ i, ‖v e i‖ ^ 2) + ‖v (e + 1) (Fin.last e)‖ ^ 2 := by
  rw [Fin.sum_univ_castSucc]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hcompat e i]

/-- **Compatible + bounded ⇒ diagonal convergence** (declaration 6,
headline): a compatible tower with ℓ² mass bounded at every seat
has diagonal two-point tending to the supremum mass
`((⨆ e, Mᵥ e : ℝ) : ℂ)` (diagonal = mass, ledger 265 cited;
monotone + bounded, `tendsto_atTop_ciSup`). First convergence
theorem for genuinely growing support in the leg. No continuum
object is constructed; the limit is the supremum of finite masses. -/
theorem compatible_twoPoint_tendsto_iSup (v : ∀ e : ℕ, Fin e → ℂ)
    (hcompat : ∀ e (i : Fin e), v (e + 1) i.castSucc = v e i)
    {B : ℝ} (hB : ∀ e : ℕ, (∑ i, ‖v e i‖ ^ 2) ≤ B) :
    Tendsto (fun e : ℕ =>
        ⟪fockVac e,
          finiteField (v e) (finiteField (v e) (fockVac e))⟫_ℂ)
      atTop (𝓝 (((⨆ e, ∑ i, ‖v e i‖ ^ 2 : ℝ)) : ℂ)) := by
  have hmono : Monotone (fun e : ℕ => ∑ i, ‖v e i‖ ^ 2) :=
    monotone_nat_of_le_succ (fun e => by
      rw [compatible_mass_succ v hcompat e]
      have hnn : 0 ≤ ‖v (e + 1) (Fin.last e)‖ ^ 2 := by positivity
      linarith)
  have hbdd : BddAbove (Set.range (fun e : ℕ => ∑ i, ‖v e i‖ ^ 2)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨e, rfl⟩
    exact hB e
  simp only [finiteField_twoPoint_self_eq_sum_norm_sq]
  exact (Complex.continuous_ofReal.tendsto _).comp
    (tendsto_atTop_ciSup hmono hbdd)

/-- **Bounded mass is exactly the right hypothesis given
compatibility** (declaration 7, necessity + iff): for a compatible
tower, the diagonal two-point converges (to some limit) iff the
ℓ² mass is bounded at every seat. Forward: mass is monotone
(declaration 5) and tends to the real part of any two-point limit,
so every mass is `≤` that real part. Backward: declaration 6.
No weaker hypothesis works, mirroring ledger 265's uniform iff. -/
theorem compatible_twoPoint_converges_iff_bounded_mass
    (v : ∀ e : ℕ, Fin e → ℂ)
    (hcompat : ∀ e (i : Fin e), v (e + 1) i.castSucc = v e i) :
    (∃ L : ℂ, Tendsto (fun e : ℕ =>
        ⟪fockVac e,
          finiteField (v e) (finiteField (v e) (fockVac e))⟫_ℂ)
      atTop (𝓝 L))
      ↔ (∃ B : ℝ, ∀ e : ℕ, (∑ i, ‖v e i‖ ^ 2) ≤ B) := by
  constructor
  · rintro ⟨L, hL⟩
    have hmono : Monotone (fun e : ℕ => ∑ i, ‖v e i‖ ^ 2) :=
      monotone_nat_of_le_succ (fun e => by
        rw [compatible_mass_succ v hcompat e]
        have hnn : 0 ≤ ‖v (e + 1) (Fin.last e)‖ ^ 2 := by positivity
        linarith)
    have hmass : Tendsto (fun e : ℕ => ∑ i, ‖v e i‖ ^ 2)
        atTop (𝓝 L.re) := by
      have hre := (Complex.continuous_re.tendsto L).comp hL
      simp only [finiteField_twoPoint_self_eq_sum_norm_sq] at hre
      exact hre
    refine ⟨L.re, fun e => ?_⟩
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hmass
      (by filter_upwards [eventually_ge_atTop e] with k hk
          exact hmono hk)
  · rintro ⟨B, hB⟩
    exact ⟨_, compatible_twoPoint_tendsto_iSup v hcompat hB⟩

/-- **Ceiling card** (declaration 8, definition, no theorem):
limit inherits uniform bound; oscillating bounded-mass family has
no two-point limit (K-CONT-BOUNDED-NE-CONV); compatible mass
increments exactly and, iff bounded, diagonal two-point converges
to supremum mass. Off-diagonal tail/convergence = Q1b, dropped per
scope fallback. Compatibility hypothesized, not forced; NOT
continuum, NOT QFT, NOT Wightman; Rung 3b PARK. NO CLAIM;
dials 1/4, move 0. -/
def InfiniteModeTwoPointConvergenceCeiling : Prop := True

end ThetLogos
