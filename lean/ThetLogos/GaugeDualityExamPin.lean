/-
# GaugeDualityExamPin — the duality exam of the gauge line (Seat G-5)

**Lane grade only — built in an isolated worktree, not integrated, not in
the census. NO CLAIM. Dials 1/4, moved 0.**

**Scope: ~/workspace/proactivity/gauge-data-seat-scope-DUALITY-2026-12-21.md
§3 (the thermal bridge) and §4, brick G-5 (B-47 as amended 2026-12-21:
gauge theory kept, built in duality, "the seat and the face with a thermal
bridge"; fired by Zero 2026-12-21 17:47 EST, "Fire the gauge line — G-1
through G-5"). Depends on G-4 `GaugeDualPairPin` (ledger 471), and through
it on G-3 `GaugeElectricFacePin` (470), G-2 `GaugeWilsonFacePin` (469),
G-1 `GaugeChainSeatPin` (468).**

THE EXAM: the word "duality" for the gauge pair is earned here or
withdrawn. The four conjuncts of scope §4 G-5 (B-5's shape), all stated
over G-4's bridge pairing, are proved at the exam seat, and every
pre-registered kill of the line is tested on this brick's face at full
strength.

## THE EXAM SEAT (chairs G-C6 / G-C1, defaults adopted, named here)

- **Chain:** the `Fin 2`-scale exam chain (`n = 2`, two links, three
  sites), per scope §4 G-5.
- **Group: `ZMod 3`, carried as `Multiplicative (ZMod 3)`** — the
  multiplicative group of the additive group of `ZMod 3`, the form in
  which `ZMod N` carries a `Group` instance for the G-1…G-4 machinery.
  **Why `N = 3` and not `N = 2` (the G-C1 degeneracy check, run as the
  task directs): at `N = 2` the group's only nontrivial character is
  the real sign character, so the electric face's exam character `ψ`
  and the Wilson face's exam readout character `χ` coincide as
  functions (`ψ = ↑χ`), the flux pairing of the constant flux is
  pointwise equal to the Wilson readout (`fluxPairing (fun _ => ψ) U =
  ↑(wilsonReadout χ U)`), and conjuncts 1–2 would be tested only where
  the two faces cannot be distinguished — a degenerate exam. At
  `N = 3` the exam character is genuinely complex (`ψ = ω`-valued,
  `ω = exp (2πi/3)`), the Wilson character is its real part
  (`χ = Re ψ`, a different function: `χ (ofAdd 1) = χ (ofAdd 2) = -1/2`,
  so `χ` does not even separate the group's points, while `ψ` does —
  `examChi_not_separating`, `examPsi_injective`), and every conjunct
  is a real computation in which the faces' data are distinct. `N = 3`
  is the smallest nondegenerate exam size; the choice is named here,
  per G-C1's instruction.**
- **Exam characters:** `examPsi g = ω ^ (toAdd g)` in if-form
  (`1, ω, ω²` at `toAdd g = 0, 1, 2`), a character of the exam group
  (G-3's `IsCharacter`: `examPsi_isCharacter`); `examChi g =
  (examPsi g).re`, a real class function (`examChi_class` — the exam
  group is abelian, so every function is a class function). The pair
  `(examChi, examFlux)` assembles into G-4's `GaugeDualPair` at the
  exam seat (final component of `gaugeDualityExam`).

## THE EXAM DATA IS DERIVED, NEVER HAND-BUILT (K-GAUGE-EXAM-SWAP)

Following H-D2's derived-exam-data discipline: the seed data are named
(a gauge seed `![ofAdd 0, ofAdd 0, ofAdd 1]` on the three sites, the
trivial flux, the exam character), and **the exam configuration and the
exam flux are the seat's own constructions applied to the seed**:
`examConfig := gaugeAct ![ofAdd 0, ofAdd 0, ofAdd 1] (fun _ => 1)`
(G-1's gauge action on the trivial configuration — its links and its
path product are COMPUTED from the gauge data:
`examConfig_zero/one`, `examConfig_pathProd`), and
`examFlux := fluxInsert (fluxInsert (fun _ _ => 1) 0 examPsi) 1 examPsi`
(G-3's flux insertion, applied at both links to the trivial flux).
Every statement below about the exam data is about these derived
objects; no hand-built configuration appears in any statement.
Seat-level quantified statements (recovery, the head-to-head) quantify
over the seat's data generally, and their proof witnesses are likewise
`gaugeAct`-derived configurations.

## THE FOUR CONJUNCTS — VERDICTS

1. **Wilson → electric through the bridge — PROVED**
   (`conjunct1`). The bridge pairing of the constant exam flux is
   computed from holonomy data alone: grouping the 9-element ensemble
   by `pathProd` (each holonomy value has exactly 3 preimages,
   `pathProd_fiber_sum_complex`), it is the Gibbs expectation of
   `examPsi` over the holonomy group
   (`conjunct1_holonomy`); evaluated directly from the electric side
   (G-3's `fluxPairing` summed linkwise over the ensemble) it is the
   closed form `((e^{-β} − e^{β/2}) / (e^{-β} + 2e^{β/2}) : ℂ)`
   (`bridgePairing_exam`). At the exam configuration itself, the
   flux-side readout is obtained from its holonomy:
   `fluxPairing (fun _ => examPsi) examConfig
     = examPsi (pathProd examConfig) = ω` (`constFlux_pairing`).
2. **Electric → Wilson through the bridge — PROVED**
   (`conjunct2`). The exam flux is built by insertion; its pairing is
   computed through G-3's insertion law (`examFlux_pairing`:
   `fluxPairing examFlux U = examPsi (pathProd U)`), so its bridge
   pairing is the constant flux's; the Wilson face's own readout is
   recovered from the reweighted ensemble as the real part: the
   pairing's real part is the Gibbs average of G-2's `wilsonReadout`
   over the ensemble, computed directly from the Wilson face
   (`gibbsAvg_wilson`), and at the exam configuration
   `(fluxPairing examFlux examConfig).re
     = wilsonReadout examChi examConfig = -1/2`.
3. **Bridge transport — PROVED in the exact convention; the naive
   forms are FALSE, named and proved false** (`conjunct3_transport`,
   `conjunct3_naive_false`, `conjunct3_naive_add_false`). G-4's
   bridge is a Gibbs family in `β`; its flow in `β` is reweighting:
   the weight at `β₁ + β₂` is the product of the weights
   (`gibbsWeight (β₁+β₂) = gibbsWeight β₁ * gibbsWeight β₂`, from
   `Real.exp_add`), and the pairing at `β₁ + β₂` is exactly the
   pairing of the ensemble reweighted by the second factor — that is
   the transport law, stated and proved for every flux `F`. **The
   same-β naive forms are FALSE at this seat and are NOT stated as
   theorems: the pairing is neither multiplicative in `β`
   (`bridgePairing (β₁+β₂) ≠ bridgePairing β₁ * bridgePairing β₂` in
   general — at `β₁ = β₂ = 2 log 2` the values are `-21/43` against
   `(-7/17)² = 49/289`) nor additive (`-21/43` against `-14/17`) —
   both falsities are theorems here (`pairing_values` supplies the
   evaluated counterexamples), on H-D2's conjunct-3 precedent.**
4. **Recovery / characterization in both directions — PROVED**
   (`conjunct4`, `flux_recovery_general`). A character-valued flux
   whose pairing table (against every configuration) agrees with the
   exam flux's **is** the exam flux: the proof reads the flux link by
   link off `gaugeAct`-derived single-link configurations
   (`flux_recovery_general`). A holonomy datum whose exam-character
   value agrees with the exam configuration's **is** its Wilson face:
   `examPsi` is injective (`examPsi_injective`), so
   `examPsi g = examPsi (pathProd examConfig)` forces
   `g = pathProd examConfig`. Note, named on the face: the recovery
   of the holonomy runs on the ELECTRIC character `examPsi`, not on
   the Wilson character `examChi` — at this seat `examChi` does not
   separate points (`examChi_not_separating`), so a `χ`-only recovery
   would be false; the exam uses the datum that actually
   characterizes.

## KILLS — ALL TESTED, VERDICTS AT FULL STRENGTH

- **K-GAUGE-DUAL — DOES NOT FIRE.** All four conjuncts are proved
  above, at full strength, none dropped, none weakened. The pair is
  not packaging: the correspondence is computed through the bridge in
  both directions, transported, and recovered in both directions.
  The word "duality" is earned at this seat, at lane grade.
- **K-GAUGE-BRIDGE-COSTUME — DOES NOT FIRE, tested in full here**
  (`bridge_costume_guard`). Horn (i), removal-invariance: the
  transported readouts at general `β` differ from their unweighted
  counterparts — the bridge pairing of the exam flux is `0` at
  `β = 0` (the unweighted average, G-4's `bridgePairing_zero` point)
  and `-7/17` at `β = 2 log 2` (`pairing_values`); the Wilson
  readout's Gibbs average is likewise `0` at `β = 0` and `-7/17` at
  `β = 2 log 2` (`gibbsAvg_wilson`). Horn (ii), `β`-constancy: the
  same two values differ, so the transported readouts are provably
  NOT constant in `β` — an explicit `β`-dependence witness at the
  exam seat. The bridge carries weight; "thermal" names the Gibbs
  mechanism, not a label. (G-4's `bridgePairing_zero` stands as the
  one-point fact it is: at the single point `β = 0` the pairing IS
  the unweighted average; the costume test is at general `β`, and
  there it fails to fire.)
- **K-GAUGE-EXAM-SWAP — DOES NOT FIRE.** Every statement about the
  exam data is about `examConfig` / `examFlux`, both derived from the
  seat's own constructions (`gaugeAct`, `fluxInsert`) applied to
  named seed data; no hand-built exam configuration appears in any
  statement. (Proof witnesses inside seat-level arguments are
  `gaugeAct`-derived configurations, as recorded above.)
- **K-GAUGE-FLUX-COSTUME — the deferred head-to-head CLOSES HERE:
  DOES NOT FIRE** (`head_to_head_not_costume`, with the weld
  `constFlux_pairing`). The flux face's data against the Wilson
  face's `pathProd`, head-to-head at the exam seat: on the constant
  sector the faces agree exactly — a constant flux's pairing is a
  function of the holonomy alone
  (`fluxPairing (fun _ => examPsi) U = examPsi (pathProd U)`). But
  the flux face carries link-local data the holonomy does not: the
  single-link inserted flux `fluxInsert (fun _ _ => 1) 0 examPsi`
  reads link `0` alone, and the two derived configurations
  `gaugeAct ![ofAdd 0, ofAdd 1, ofAdd 1] (fun _ => 1)` and
  `examConfig` have the SAME `pathProd` (`ofAdd 1`) but DIFFERENT
  single-link pairings (`ω` against `1`). So flux readouts are not,
  in general, functions of Wilson-face data: the second face has
  independent content. The deferral from G-3's face is discharged.
- **K-TST-STRING stays ARMED**, inherited, not discharged. Nothing
  here is a TST string or a physical gauge theory.

## CHAIRS / FENCES NAMED ON THE FACE

- G-C6 default (a): concrete exam, data derived from the seat (above).
- G-C1 default (a): exam level `ZMod N` with `N = 3`, the smallest
  nondegenerate size — the `N = 2` degeneracy is named above.
- G-C7 default: **the face assignment (identity / generation) is
  UNMADE.** The recovery conjuncts are symmetric in form — each face
  is recovered from the other's data through the bridge — and force
  no assignment; per the default, none is made.
- B-6: grammar only; this pair is not a seat of the root adjoint pair.
- B-45 in full: the pairing is a Gibbs average, NOT a Fourier
  transform; flux is link-dual data, not a momentum; no conjugacy, no
  conjugate pair, no uncertainty anywhere in this brick.
- B-15 / B-46 stand: the chain is open; the loop closes through the
  other face, as G-2/G-3 recorded.
- `β` is an input (G-C4 default (a)): no value and no units in any
  general statement. Exam computations evaluate at named exam `β`
  values (`0`, `2 log 2`) as DATA — the costume test's witnesses —
  distinguished here from the parameter.
- The only second-law language is Gibbs/KMS. "Yang–Mills", continuum,
  and physical language appear nowhere in this brick.

DECLARATION COUNT, NAMED NOT SMOOTHED: scope §4 priced G-5 at
22–32 theorems + 1–2 defs (H-D2's shape). This brick lands
**45 theorems + 5 definitions** (+ 1 abbrev for the exam group) —
outside the priced range on both counts, named here. The overage is
the bridge's computation infrastructure, which H-D2 did not have to
buy (its exam leaned on matrix machinery already in-tree): the
`ω`-algebra of a genuinely complex character (10 theorems), the
character theory of `examPsi`/`examChi` (7), the exam data and the
faces' pairing laws (8), the ensemble fiber sums over the 9-element
ensemble and the two holonomy sums (7), the four conjuncts and their
evaluated `β`-witnesses (10), the head-to-head, the costume guard,
and the verdict (3). No statement was weakened to fit the price.
-/

import Mathlib.Tactic
import ThetLogos.GaugeChainSeatPin
import ThetLogos.GaugeWilsonFacePin
import ThetLogos.GaugeElectricFacePin
import ThetLogos.GaugeDualPairPin

namespace ThetLogos.GaugeDualityExamPin

open ThetLogos.GaugeChainSeatPin
open ThetLogos.GaugeWilsonFacePin
open ThetLogos.GaugeElectricFacePin
open ThetLogos.GaugeDualPairPin

/-- The exam group: `ZMod 3` under its additive group structure,
carried multiplicatively so the G-1…G-4 machinery (which works over a
`Group`) applies. `N = 3` is the smallest nondegenerate exam size —
the `N = 2` degeneracy is named on the module face. -/
abbrev GE := Multiplicative (ZMod 3)

/-- The primitive cube root of unity `ω = exp (2πi/3)`, the values of
the exam character. -/
noncomputable def ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem omega_prim : IsPrimitiveRoot ω 3 :=
  Complex.isPrimitiveRoot_exp 3 (by norm_num)

theorem omega_cubed : ω ^ 3 = 1 := omega_prim.pow_eq_one

theorem omega_ne_one : ω ≠ 1 := omega_prim.ne_one (by norm_num)

/-- The geometric-sum relation `1 + ω + ω² = 0` of the primitive cube
root. -/
theorem omega_geom : 1 + ω + ω ^ 2 = 0 := by
  have h := omega_prim.geom_sum_eq_zero (show 1 < 3 by norm_num)
  simpa [Finset.sum_range_succ] using h

theorem omega_re : ω.re = -1 / 2 := by
  have harg : (2 * Real.pi * Complex.I / 3 : ℂ)
      = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hre : ω.re = Real.cos (2 * Real.pi / 3) := by
    rw [ω, harg, Complex.exp_ofReal_mul_I_re]
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have h1 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h1, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  rw [hre, hcos]

/-- The conjugate of `ω` is `ω²`: both `ω + ω̄ = 2 Re ω = -1` and
`ω + ω² = -1`. -/
theorem omega_conj : (starRingEnd ℂ) ω = ω ^ 2 := by
  have h1 : ω + (starRingEnd ℂ) ω = -1 := by
    calc ω + (starRingEnd ℂ) ω = ((2 * ω.re : ℝ) : ℂ) := Complex.add_conj ω
      _ = -1 := by rw [omega_re]; norm_num
  have h2 : ω + ω ^ 2 = -1 := by linear_combination omega_geom
  exact add_left_cancel (h1.trans h2.symm)

/-- `ω * ω² = ω³ = 1` (used in the character computations). -/
theorem omega_mul_sq : ω * ω ^ 2 = 1 := by linear_combination omega_cubed

/-- `ω² * ω = ω³ = 1` (used in the character computations). -/
theorem omega_sq_mul : ω ^ 2 * ω = 1 := by linear_combination omega_cubed

/-- `ω⁴ = ω³ * ω = ω` (used in the character computations). -/
theorem omega_pow_four : ω ^ 4 = ω := by
  calc ω ^ 4 = ω ^ 3 * ω := by ring
  _ = ω := by rw [omega_cubed, one_mul]

/-- `ω² * ω² = ω⁴ = ω` (used in the character computations). -/
theorem omega_sq_mul_sq : ω ^ 2 * ω ^ 2 = ω := by
  calc ω ^ 2 * ω ^ 2 = ω ^ 4 := by ring
  _ = ω := omega_pow_four

/-- **The exam character** of the exam group: `examPsi g` is `1, ω, ω²`
according as `Multiplicative.toAdd g` is `0, 1, 2` in `ZMod 3` — the
fundamental character of the cyclic exam group, in if-form so its
values are computable by finite case exhaustion. -/
noncomputable def examPsi (g : GE) : ℂ :=
  if Multiplicative.toAdd g = 0 then 1
  else if Multiplicative.toAdd g = 1 then ω else ω ^ 2

/-- The exam character is multiplicative. By finite case exhaustion
over `ZMod 3` (nine cases), closed by the `ω`-algebra above. -/
theorem examPsi_mul : ∀ g h : GE, examPsi (g * h) = examPsi g * examPsi h := by
  intro g h
  obtain ⟨a, rfl⟩ : ∃ a : ZMod 3, Multiplicative.ofAdd a = g := ⟨g.toAdd, by simp⟩
  obtain ⟨b, rfl⟩ : ∃ b : ZMod 3, Multiplicative.ofAdd b = h := ⟨h.toAdd, by simp⟩
  rw [show Multiplicative.ofAdd a * Multiplicative.ofAdd b
      = Multiplicative.ofAdd (a + b) from rfl]
  fin_cases a <;> fin_cases b <;>
    simp (decide := true) [examPsi, omega_mul_sq, omega_sq_mul, omega_sq_mul_sq] <;>
    first | rfl | (rw [pow_two])

/-- The exam character sends inverses to conjugates. By finite case
exhaustion over `ZMod 3`, with `omega_conj`. -/
theorem examPsi_inv : ∀ g : GE, examPsi g⁻¹ = (starRingEnd ℂ) (examPsi g) := by
  intro g
  obtain ⟨a, rfl⟩ : ∃ a : ZMod 3, Multiplicative.ofAdd a = g := ⟨g.toAdd, by simp⟩
  rw [show (Multiplicative.ofAdd a)⁻¹ = Multiplicative.ofAdd (-a) from rfl]
  fin_cases a <;> simp (decide := true) [examPsi] <;>
    first
      | rfl
      | exact omega_conj.symm
      | (rw [map_pow, omega_conj, show (ω ^ 2) ^ 2 = ω ^ 4 by ring, omega_pow_four])
      | (rw [omega_conj, show (ω ^ 2) ^ 2 = ω ^ 4 by ring, omega_pow_four])
      | (rw [show ω * ω * (ω * ω) = ω ^ 4 by ring, omega_pow_four])
      | simp [map_pow, omega_conj, pow_two, omega_sq_mul_sq]

/-- The exam character is a character in G-3's sense
(`IsCharacter`): it is `examPsi_mul` and `examPsi_inv` packaged with
`examPsi 1 = 1`. -/
theorem examPsi_isCharacter : IsCharacter examPsi :=
  ⟨by simp (decide := true) [examPsi], examPsi_mul, examPsi_inv⟩

/-- The exam character separates the exam group's points completely:
`examPsi` is injective. Its three values `1, ω, ω²` are pairwise
distinct. This is what the holonomy recovery of conjunct 4 runs on. -/
theorem examPsi_injective : Function.Injective examPsi := by
  have hsq1 : ω ^ 2 ≠ 1 := by
    intro h
    have hg := omega_geom
    rw [h] at hg
    have hω : ω = -2 := by linear_combination hg
    have hc := omega_cubed
    rw [hω] at hc
    norm_num at hc
  have hne : ω ≠ ω ^ 2 := by
    intro h
    have hg := omega_geom
    rw [← h] at hg
    have hω : ω = -1 / 2 := by linear_combination hg / 2
    have hc := omega_cubed
    rw [hω] at hc
    norm_num at hc
  have hneg : ω ≠ -1 := by
    intro h
    have hc := omega_cubed
    rw [h] at hc
    norm_num at hc
  intro g h heq
  obtain ⟨a, rfl⟩ : ∃ a : ZMod 3, Multiplicative.ofAdd a = g := ⟨g.toAdd, by simp⟩
  obtain ⟨b, rfl⟩ : ∃ b : ZMod 3, Multiplicative.ofAdd b = h := ⟨h.toAdd, by simp⟩
  fin_cases a <;> fin_cases b <;>
    simp (decide := true) [examPsi] at heq ⊢ <;>
    first
      | rfl
      | (exfalso; rcases heq with h | h; exact omega_ne_one h; exact hneg h)
      | (exfalso; rcases heq.symm with h | h; exact omega_ne_one h.symm;
          exact hneg h.symm)
      | (exfalso; exact omega_ne_one heq)
      | (exfalso; exact omega_ne_one heq.symm)
      | (exfalso; exact hsq1 heq)
      | (exfalso; exact hsq1 heq.symm)
      | (exfalso; exact hne heq)
      | (exfalso; exact hne heq.symm)

/-- **The Wilson face's exam character:** the real part of the exam
character. A genuinely different function from `examPsi` at this seat
(compare `examChi_not_separating`). -/
noncomputable def examChi (g : GE) : ℝ := (examPsi g).re

/-- `examChi` is a class function (G-2's `IsClassFunction`): the exam
group is abelian, so `a * x * a⁻¹ = x` and no function on it can see
conjugation. This is the law G-4's `GaugeDualPair` requires of the
Wilson readout. -/
theorem examChi_class : IsClassFunction examChi := by
  intro a x
  have h : a * x * a⁻¹ = x := by
    rw [mul_comm a x]
    exact mul_inv_cancel_right x a
  unfold examChi
  rw [h]

/-- The values of `examChi`: `1` at the identity, `-1/2` at both
nontrivial points (the real parts of `1, ω, ω²`). -/
theorem examChi_values (g : GE) :
    examChi g = if Multiplicative.toAdd g = 0 then 1 else -1 / 2 := by
  have hsqre : (ω ^ 2).re = -1 / 2 := by
    have hsq : ω ^ 2 = -1 - ω := by linear_combination omega_geom
    rw [hsq]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, omega_re]
    norm_num
  unfold examChi examPsi
  by_cases h0 : Multiplicative.toAdd g = 0
  · rw [if_pos h0, if_pos h0]
    simp
  · by_cases h1 : Multiplicative.toAdd g = 1
    · rw [if_neg h0, if_pos h1, if_neg h0]
      exact omega_re
    · rw [if_neg h0, if_neg h1, if_neg h0]
      exact hsqre

/-- **The Wilson character does NOT separate the exam group:**
`examChi` takes the same value `-1/2` at the two distinct points
`ofAdd 1` and `ofAdd 2`. Named on the face: this is why conjunct 4's
holonomy recovery runs on `examPsi`, and part of why `N = 2` (where
the two faces' characters coincide entirely) would degenerate the
exam. -/
theorem examChi_not_separating :
    examChi (Multiplicative.ofAdd 1) = examChi (Multiplicative.ofAdd 2)
      ∧ Multiplicative.ofAdd (1 : ZMod 3) ≠ Multiplicative.ofAdd (2 : ZMod 3) := by
  constructor
  · simp (decide := true) [examChi_values]
  · intro h
    exact (by decide : (1 : ZMod 3) ≠ 2) (congrArg Multiplicative.toAdd h)

/-- **The exam configuration — DERIVED, not hand-built:**
G-1's gauge action, applied to the trivial configuration, at the
named gauge seed `![ofAdd 0, ofAdd 0, ofAdd 1]` on the three sites of
the `Fin 2` chain. Its links are
`g (i+1) * 1 * (g i)⁻¹`: link `0` is `ofAdd 0`, link `1` is
`ofAdd 1` (computed in `examConfig_zero` / `examConfig_one`). -/
def examConfig : Fin 2 → GE :=
  gaugeAct ![Multiplicative.ofAdd 0, Multiplicative.ofAdd 0, Multiplicative.ofAdd 1]
    (fun _ => 1)

theorem examConfig_zero : examConfig 0 = Multiplicative.ofAdd 0 := by
  simp [examConfig, gaugeAct_apply]

theorem examConfig_one : examConfig 1 = Multiplicative.ofAdd 1 := by
  simp [examConfig, gaugeAct_apply]

/-- The exam configuration's holonomy, COMPUTED from its gauge data:
`pathProd examConfig = ofAdd 1` (the reversed product
`examConfig 1 * examConfig 0`). -/
theorem examConfig_pathProd :
    pathProd examConfig = Multiplicative.ofAdd 1 := by
  rw [pathProd_succ, pathProd_one, Fin.succ_zero_eq_one, examConfig_one,
    examConfig_zero]
  show Multiplicative.ofAdd 1 * Multiplicative.ofAdd 0 = Multiplicative.ofAdd 1
  exact mul_one _

/-- The exam configuration's Wilson readout, computed:
`wilsonReadout examChi examConfig = examChi (ofAdd 1) = -1/2`. -/
theorem examConfig_wilson : wilsonReadout examChi examConfig = -1 / 2 := by
  rw [wilsonReadout_apply, examConfig_pathProd]
  simp (decide := true) [examChi_values]

/-- The path product at the exam chain length, unfolded:
`pathProd U = U 1 * U 0` (the reversed product of G-2, repair (ii)). -/
theorem pathProd_two (U : Fin 2 → GE) : pathProd U = U 1 * U 0 := by
  rw [pathProd_succ, pathProd_one, Fin.succ_zero_eq_one]

/-- The constant exam flux's pairing is the exam character of the
holonomy — the weld of the two faces on the constant sector:
`fluxPairing (fun _ => examPsi) U = examPsi (pathProd U)`, from
`examPsi_mul` and the reversed product. -/
theorem constFlux_pairing (U : Fin 2 → GE) :
    fluxPairing (fun _ => examPsi) U = examPsi (pathProd U) := by
  have h : fluxPairing (fun _ => examPsi) U = examPsi (U 0) * examPsi (U 1) :=
    Fin.prod_univ_two _
  rw [h, ← examPsi_mul, pathProd_two, mul_comm (U 0) (U 1)]

/-- **The exam flux — DERIVED, not hand-built:** G-3's flux insertion
applied at both links to the trivial flux, inserting the exam
character at each link. -/
noncomputable def examFlux : Fin 2 → GE → ℂ :=
  fluxInsert (fluxInsert (fun _ _ => (1 : ℂ)) 0 examPsi) 1 examPsi

/-- Every link of the exam flux is a character (the law G-4's
`GaugeDualPair` requires of the electric face): each link's readout
is `fun x => 1 * examPsi x`, which is `examPsi` up to the unit
factor. -/
theorem examFlux_isCharacter : ∀ i, IsCharacter (examFlux i) := by
  have key : ∀ χ' : GE → ℂ, χ' = (fun x => 1 * examPsi x) → IsCharacter χ' := by
    intro χ' hχ'
    rw [hχ']
    refine ⟨?_, ?_, ?_⟩
    · simp [examPsi_isCharacter.1]
    · intro x y
      show 1 * examPsi (x * y) = (1 * examPsi x) * (1 * examPsi y)
      rw [examPsi_isCharacter.2.1]
      ring
    · intro x
      simp only [examPsi_isCharacter.2.2, map_mul, map_one, one_mul, mul_one]
  intro i
  fin_cases i
  · apply key
    funext x
    simp (decide := true) [examFlux, fluxInsert]
  · apply key
    funext x
    simp (decide := true) [examFlux, fluxInsert]

/-- The exam flux's pairing, computed through G-3's insertion law
(`fluxPairing_insert` twice, from the trivial flux):
`fluxPairing examFlux U = examPsi (pathProd U)`. -/
theorem examFlux_pairing (U : Fin 2 → GE) :
    fluxPairing examFlux U = examPsi (pathProd U) := by
  unfold examFlux
  rw [fluxPairing_insert, fluxPairing_insert]
  have hB : fluxPairing (fun _ _ => (1 : ℂ)) U = 1 := by simp [fluxPairing]
  rw [hB, one_mul, ← examPsi_mul, pathProd_two, mul_comm (U 0) (U 1)]

/-- Sum over the exam group, evaluated: the three points
`ofAdd 0, ofAdd 1, ofAdd 2`. -/
theorem sum_examGroup {α : Type*} [AddCommMonoid α] (F : GE → α) :
    ∑ s, F s = F (Multiplicative.ofAdd 0) + F (Multiplicative.ofAdd 1)
      + F (Multiplicative.ofAdd 2) := by
  rw [← Equiv.sum_comp Multiplicative.ofAdd F]
  rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} from by decide,
    Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3))),
    Finset.sum_insert (by decide : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3))),
    Finset.sum_singleton, add_assoc]

/-- **The fiber sum (real form):** summing a function of the holonomy
over the whole 9-element ensemble gives `3` times its sum over the
holonomy group — each holonomy value has exactly `3` preimages under
`pathProd` (the first link is free, the second is then forced). -/
theorem pathProd_fiber_sum_real (F : GE → ℝ) :
    ∑ U : Fin 2 → GE, F (pathProd U) = 3 * ∑ s, F s := by
  have h1 : ∀ U : Fin 2 → GE, F (pathProd U)
      = (fun p : GE × GE => F (p.2 * p.1)) ((piFinTwoEquiv (fun _ => GE)) U) := by
    intro U
    show F (pathProd U) = F ((piFinTwoEquiv (fun _ => GE) U).2
      * (piFinTwoEquiv (fun _ => GE) U).1)
    have hfun : (piFinTwoEquiv (fun _ => GE)) U = (U 0, U 1) := by
      simp [piFinTwoEquiv]
    rw [hfun]
    show F (pathProd U) = F (U 1 * U 0)
    congr 1
    exact pathProd_two U
  calc ∑ U : Fin 2 → GE, F (pathProd U)
      = ∑ U : Fin 2 → GE, (fun p : GE × GE => F (p.2 * p.1))
          ((piFinTwoEquiv (fun _ => GE)) U) :=
        Finset.sum_congr rfl (fun U _ => h1 U)
    _ = ∑ p : GE × GE, F (p.2 * p.1) :=
        Equiv.sum_comp (piFinTwoEquiv (fun _ => GE)) (fun p : GE × GE => F (p.2 * p.1))
    _ = ∑ a : GE, ∑ b : GE, F (b * a) := Fintype.sum_prod_type _
    _ = ∑ a : GE, ∑ s : GE, F s :=
        Finset.sum_congr rfl (fun a _ => Equiv.sum_comp (Equiv.mulRight a) F)
    _ = 3 * ∑ s, F s := by
        rw [Finset.sum_const, Finset.card_univ]
        have hcard : Fintype.card GE = 3 := by
          rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
        rw [hcard]
        simp [nsmul_eq_mul]

/-- **The fiber sum (complex form):** as `pathProd_fiber_sum_real`,
for complex-valued functions of the holonomy. -/
theorem pathProd_fiber_sum_complex (F : GE → ℂ) :
    ∑ U : Fin 2 → GE, F (pathProd U) = 3 * ∑ s, F s := by
  have h1 : ∀ U : Fin 2 → GE, F (pathProd U)
      = (fun p : GE × GE => F (p.2 * p.1)) ((piFinTwoEquiv (fun _ => GE)) U) := by
    intro U
    show F (pathProd U) = F ((piFinTwoEquiv (fun _ => GE) U).2
      * (piFinTwoEquiv (fun _ => GE) U).1)
    have hfun : (piFinTwoEquiv (fun _ => GE)) U = (U 0, U 1) := by
      simp [piFinTwoEquiv]
    rw [hfun]
    show F (pathProd U) = F (U 1 * U 0)
    congr 1
    exact pathProd_two U
  calc ∑ U : Fin 2 → GE, F (pathProd U)
      = ∑ U : Fin 2 → GE, (fun p : GE × GE => F (p.2 * p.1))
          ((piFinTwoEquiv (fun _ => GE)) U) :=
        Finset.sum_congr rfl (fun U _ => h1 U)
    _ = ∑ p : GE × GE, F (p.2 * p.1) :=
        Equiv.sum_comp (piFinTwoEquiv (fun _ => GE)) (fun p : GE × GE => F (p.2 * p.1))
    _ = ∑ a : GE, ∑ b : GE, F (b * a) := Fintype.sum_prod_type _
    _ = ∑ a : GE, ∑ s : GE, F s :=
        Finset.sum_congr rfl (fun a _ => Equiv.sum_comp (Equiv.mulRight a) F)
    _ = 3 * ∑ s, F s := by
        rw [Finset.sum_const, Finset.card_univ]
        have hcard : Fintype.card GE = 3 := by
          rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
        rw [hcard]
        simp [nsmul_eq_mul]

/-- The holonomy Gibbs sum, evaluated: over the three holonomy
values the weights are `e^{-β}` (at `examChi = 1`) and `e^{β/2}`
(at `examChi = -1/2`, twice). -/
theorem holonomySum_real (β : ℝ) :
    ∑ s : GE, Real.exp (-(β * examChi s))
      = Real.exp (-β) + 2 * Real.exp (β / 2) := by
  have h0 : examChi (Multiplicative.ofAdd 0) = 1 := by
    simp (decide := true) [examChi_values]
  have h1 : examChi (Multiplicative.ofAdd 1) = -1 / 2 := by
    simp (decide := true) [examChi_values]
  have h2 : examChi (Multiplicative.ofAdd 2) = -1 / 2 := by
    simp (decide := true) [examChi_values]
  have e1 : -(β * (1 : ℝ)) = -β := by ring
  have e2 : -(β * (-1 / 2 : ℝ)) = β / 2 := by ring
  rw [sum_examGroup, h0, h1, h2, e1, e2]
  ring

/-- The holonomy Gibbs sum weighted by the exam character,
evaluated: `e^{-β} + e^{β/2} (ω + ω²) = e^{-β} − e^{β/2}`, as a cast
of the real closed form (the sum is real because `ω + ω² = -1`). -/
theorem holonomySum_char (β : ℝ) :
    ∑ s : GE, (Real.exp (-(β * examChi s)) : ℂ) * examPsi s
      = ((Real.exp (-β) - Real.exp (β / 2) : ℝ) : ℂ) := by
  have h0 : examChi (Multiplicative.ofAdd 0) = 1 := by
    simp (decide := true) [examChi_values]
  have h1 : examChi (Multiplicative.ofAdd 1) = -1 / 2 := by
    simp (decide := true) [examChi_values]
  have h2 : examChi (Multiplicative.ofAdd 2) = -1 / 2 := by
    simp (decide := true) [examChi_values]
  have p0 : examPsi (Multiplicative.ofAdd 0) = 1 := by
    simp (decide := true) [examPsi]
  have p1 : examPsi (Multiplicative.ofAdd 1) = ω := by
    simp (decide := true) [examPsi]
  have p2 : examPsi (Multiplicative.ofAdd 2) = ω ^ 2 := by
    simp (decide := true) [examPsi]
  have e1 : -(β * (1 : ℝ)) = -β := by ring
  have e2 : -(β * (-1 / 2 : ℝ)) = β / 2 := by ring
  have hω : ω + ω ^ 2 = -1 := by linear_combination omega_geom
  rw [sum_examGroup, h0, h1, h2, p0, p1, p2, e1, e2]
  calc ((Real.exp (-β) : ℝ) : ℂ) * 1 + ((Real.exp (β / 2) : ℝ) : ℂ) * ω
        + ((Real.exp (β / 2) : ℝ) : ℂ) * ω ^ 2
      = ((Real.exp (-β) : ℝ) : ℂ)
        + ((Real.exp (β / 2) : ℝ) : ℂ) * (ω + ω ^ 2) := by ring
    _ = ((Real.exp (-β) : ℝ) : ℂ)
        + ((Real.exp (β / 2) : ℝ) : ℂ) * (-1) := by rw [hω]
    _ = ((Real.exp (-β) - Real.exp (β / 2) : ℝ) : ℂ) := by push_cast; ring

/-- The exam partition sum, evaluated (G-4's `partitionSum` at the
exam pair): `3 * (e^{-β} + 2 e^{β/2})`, by the fiber sum and
`holonomySum_real`. -/
theorem partitionSum_exam (β : ℝ) :
    partitionSum 2 β examChi
      = 3 * (Real.exp (-β) + 2 * Real.exp (β / 2)) := by
  have hterm : ∀ U : Fin 2 → GE, gibbsWeight β examChi U
      = Real.exp (-(β * examChi (pathProd U))) := fun U => rfl
  unfold partitionSum
  rw [Finset.sum_congr rfl (fun U _ => hterm U),
    pathProd_fiber_sum_real (fun s => Real.exp (-(β * examChi s)))]
  show 3 * (∑ s : GE, Real.exp (-(β * examChi s)))
    = 3 * (Real.exp (-β) + 2 * Real.exp (β / 2))
  rw [holonomySum_real]

/-- **The bridge pairing of the constant exam flux, evaluated in
closed form** — the electric side's direct evaluation of G-4's
`bridgePairing` at the exam seat: numerator by the fiber sum and
`holonomySum_char`, denominator by `partitionSum_exam`, the factor
`3` cancelling. -/
theorem bridgePairing_exam (β : ℝ) :
    bridgePairing 2 β examChi (fun _ => examPsi)
      = (((Real.exp (-β) - Real.exp (β / 2))
          / (Real.exp (-β) + 2 * Real.exp (β / 2)) : ℝ) : ℂ) := by
  have hnum : (∑ U : Fin 2 → GE, (gibbsWeight β examChi U : ℂ)
        * fluxPairing (fun _ => examPsi) U)
      = 3 * ((Real.exp (-β) - Real.exp (β / 2) : ℝ) : ℂ) := by
    have hterm : ∀ U : Fin 2 → GE, (gibbsWeight β examChi U : ℂ)
          * fluxPairing (fun _ => examPsi) U
        = (Real.exp (-(β * examChi (pathProd U))) : ℂ) * examPsi (pathProd U) := by
      intro U
      rw [constFlux_pairing]
      simp only [gibbsWeight, bridgeEnergy, wilsonReadout_apply]
    rw [Finset.sum_congr rfl (fun U _ => hterm U),
      pathProd_fiber_sum_complex
        (fun s => (Real.exp (-(β * examChi s)) : ℂ) * examPsi s)]
    show 3 * (∑ s : GE, (Real.exp (-(β * examChi s)) : ℂ) * examPsi s)
      = 3 * ((Real.exp (-β) - Real.exp (β / 2) : ℝ) : ℂ)
    rw [holonomySum_char]
  have hden : ((partitionSum 2 β examChi : ℝ) : ℂ)
      = 3 * ((Real.exp (-β) + 2 * Real.exp (β / 2) : ℝ) : ℂ) := by
    rw [partitionSum_exam]
    push_cast
    ring
  have hpos : (0 : ℝ) < Real.exp (-β) + 2 * Real.exp (β / 2) :=
    add_pos (Real.exp_pos _) (mul_pos (by norm_num) (Real.exp_pos _))
  unfold bridgePairing
  rw [hnum, hden,
    mul_div_mul_left _ _ (by norm_num : (3 : ℂ) ≠ 0),
    ← Complex.ofReal_div]

/-- **Conjunct 1, holonomy form:** the bridge pairing of the constant
exam flux is the Gibbs expectation of the exam character over the
holonomy group alone — the flux-side readout obtained from holonomy
data via the Gibbs pairing. -/
theorem conjunct1_holonomy (β : ℝ) :
    bridgePairing 2 β examChi (fun _ => examPsi)
      = (∑ s : GE, (Real.exp (-(β * examChi s)) : ℂ) * examPsi s)
        / (∑ s : GE, (Real.exp (-(β * examChi s)) : ℂ)) := by
  rw [bridgePairing_exam, holonomySum_char, ← Complex.ofReal_sum,
    holonomySum_real, ← Complex.ofReal_div]

/-- **CONJUNCT 1 — Wilson → electric through the bridge.** The bridge
pairing of the constant exam flux equals the Gibbs expectation over
holonomy data (`conjunct1_holonomy`) and equals the electric face's
own computed readout, the closed form (`bridgePairing_exam`); and at
the exam configuration the flux-side readout is obtained from its
holonomy: `fluxPairing (fun _ => examPsi) examConfig
= examPsi (pathProd examConfig) = ω`. -/
theorem conjunct1 (β : ℝ) :
    bridgePairing 2 β examChi (fun _ => examPsi)
        = (∑ s : GE, (Real.exp (-(β * examChi s)) : ℂ) * examPsi s)
          / (∑ s : GE, (Real.exp (-(β * examChi s)) : ℂ))
      ∧ bridgePairing 2 β examChi (fun _ => examPsi)
        = (((Real.exp (-β) - Real.exp (β / 2))
            / (Real.exp (-β) + 2 * Real.exp (β / 2)) : ℝ) : ℂ)
      ∧ fluxPairing (fun _ => examPsi) examConfig = examPsi (pathProd examConfig)
      ∧ fluxPairing (fun _ => examPsi) examConfig = ω :=
  ⟨conjunct1_holonomy β, bridgePairing_exam β, constFlux_pairing examConfig,
   by rw [constFlux_pairing, examConfig_pathProd]
      simp (decide := true) [examPsi]⟩

/-- The Gibbs average of the Wilson face's own readout, computed
directly from G-2's `wilsonReadout` and the Gibbs weight (no electric
data anywhere): the same closed form as the bridge pairing's real
value. This is the readout conjunct 2 recovers from the flux
insertion. -/
theorem gibbsAvg_wilson (β : ℝ) :
    (∑ U : Fin 2 → GE, gibbsWeight β examChi U * wilsonReadout examChi U)
        / partitionSum 2 β examChi
      = (Real.exp (-β) - Real.exp (β / 2))
        / (Real.exp (-β) + 2 * Real.exp (β / 2)) := by
  have h0 : examChi (Multiplicative.ofAdd 0) = 1 := by
    simp (decide := true) [examChi_values]
  have h1 : examChi (Multiplicative.ofAdd 1) = -1 / 2 := by
    simp (decide := true) [examChi_values]
  have h2 : examChi (Multiplicative.ofAdd 2) = -1 / 2 := by
    simp (decide := true) [examChi_values]
  have e1 : -(β * (1 : ℝ)) = -β := by ring
  have e2 : -(β * (-1 / 2 : ℝ)) = β / 2 := by ring
  have hnum : (∑ U : Fin 2 → GE, gibbsWeight β examChi U
        * wilsonReadout examChi U)
      = 3 * (Real.exp (-β) - Real.exp (β / 2)) := by
    have hterm : ∀ U : Fin 2 → GE, gibbsWeight β examChi U
          * wilsonReadout examChi U
        = Real.exp (-(β * examChi (pathProd U))) * examChi (pathProd U) :=
      fun U => rfl
    rw [Finset.sum_congr rfl (fun U _ => hterm U),
      pathProd_fiber_sum_real
        (fun s => Real.exp (-(β * examChi s)) * examChi s)]
    have hs : (∑ s : GE, Real.exp (-(β * examChi s)) * examChi s)
        = Real.exp (-β) - Real.exp (β / 2) := by
      rw [sum_examGroup, h0, h1, h2, e1, e2]
      ring
    show 3 * (∑ s : GE, Real.exp (-(β * examChi s)) * examChi s)
      = 3 * (Real.exp (-β) - Real.exp (β / 2))
    rw [hs]
  rw [hnum, partitionSum_exam,
    mul_div_mul_left _ _ (by norm_num : (3 : ℝ) ≠ 0)]

/-- **CONJUNCT 2 — Electric → Wilson through the bridge.** The exam
flux (built by insertion) has the same bridge pairing as the constant
exam flux, its pairing computed through the insertion law
(`examFlux_pairing`); the Wilson face's own readout is recovered from
the reweighted ensemble as the pairing's real part — it is the Gibbs
average of `wilsonReadout` (`gibbsAvg_wilson`); and at the exam
configuration the inserted flux's pairing has real part exactly the
configuration's Wilson readout. -/
theorem conjunct2 (β : ℝ) :
    (bridgePairing 2 β examChi examFlux).re
        = (∑ U : Fin 2 → GE, gibbsWeight β examChi U * wilsonReadout examChi U)
          / partitionSum 2 β examChi
      ∧ bridgePairing 2 β examChi examFlux
        = bridgePairing 2 β examChi (fun _ => examPsi)
      ∧ (fluxPairing examFlux examConfig).re
        = wilsonReadout examChi examConfig := by
  have hpair : bridgePairing 2 β examChi examFlux
      = bridgePairing 2 β examChi (fun _ => examPsi) := by
    unfold bridgePairing
    congr 1
    apply Finset.sum_congr rfl
    intro U _
    rw [examFlux_pairing, constFlux_pairing]
  refine ⟨?_, hpair, ?_⟩
  · rw [hpair, bridgePairing_exam, gibbsAvg_wilson]
    exact Complex.ofReal_re _
  · rw [examFlux_pairing, examConfig_pathProd]
    have e1 : examPsi (Multiplicative.ofAdd 1) = ω := by
      simp (decide := true) [examPsi]
    rw [e1, examConfig_wilson]
    exact omega_re

/-- **CONJUNCT 3 — bridge transport, in the exact convention.** The
Gibbs family's flow in `β` is reweighting by multiplication of
weights: the pairing at `β₁ + β₂` is the pairing of the ensemble
weighted by `gibbsWeight β₁ * gibbsWeight β₂` — for every flux `F`.
(The naive multiplicative and additive forms in `β` are FALSE at
this seat: `conjunct3_naive_false`, `conjunct3_naive_add_false`.) -/
theorem conjunct3_transport (β₁ β₂ : ℝ) (F : Fin 2 → GE → ℂ) :
    bridgePairing 2 (β₁ + β₂) examChi F
      = (∑ U : Fin 2 → GE,
          ((gibbsWeight β₁ examChi U * gibbsWeight β₂ examChi U : ℝ) : ℂ)
            * fluxPairing F U)
        / ((∑ U : Fin 2 → GE,
            gibbsWeight β₁ examChi U * gibbsWeight β₂ examChi U : ℝ) : ℂ) := by
  have hw : ∀ U : Fin 2 → GE, gibbsWeight (β₁ + β₂) examChi U
      = gibbsWeight β₁ examChi U * gibbsWeight β₂ examChi U := by
    intro U
    unfold gibbsWeight
    rw [← Real.exp_add]
    congr 1
    ring
  unfold bridgePairing partitionSum
  congr 1
  · apply Finset.sum_congr rfl
    intro U _
    rw [hw]
  · congr 1
    apply Finset.sum_congr rfl
    intro U _
    exact hw U

/-- The evaluated pairings at the costume test's witness points:
at `β = 2 log 2` the pairing is `-7/17`; at `β = 2 log 2 + 2 log 2`
it is `-21/43`. (Exam `β` values as DATA, per the module face.) -/
theorem pairing_values :
    bridgePairing 2 (2 * Real.log 2) examChi (fun _ => examPsi)
        = ((-7 / 17 : ℝ) : ℂ)
      ∧ bridgePairing 2 (2 * Real.log 2 + 2 * Real.log 2) examChi (fun _ => examPsi)
        = ((-21 / 43 : ℝ) : ℂ) := by
  constructor
  · rw [bridgePairing_exam]
    have e1 : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
      have h1 : Real.exp (2 * Real.log 2) = 4 := by
        rw [show (2 : ℝ) * Real.log 2 = ((2 : ℕ) : ℝ) * Real.log 2 by norm_num,
          Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_num
      rw [Real.exp_neg, h1]
      norm_num
    have e2 : Real.exp (2 * Real.log 2 / 2) = 2 := by
      rw [show (2 * Real.log 2) / 2 = Real.log 2 by ring,
        Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [e1, e2, Complex.ofReal_inj]
    norm_num
  · rw [bridgePairing_exam]
    have e1 : Real.exp (-(2 * Real.log 2 + 2 * Real.log 2)) = 1 / 16 := by
      have h1 : Real.exp (2 * Real.log 2 + 2 * Real.log 2) = 16 := by
        rw [show (2 * Real.log 2 + 2 * Real.log 2)
            = ((4 : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
          Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_num
      rw [Real.exp_neg, h1]
      norm_num
    have e2 : Real.exp ((2 * Real.log 2 + 2 * Real.log 2) / 2) = 4 := by
      rw [show (2 * Real.log 2 + 2 * Real.log 2) / 2
          = ((2 : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [e1, e2, Complex.ofReal_inj]
    norm_num

/-- **The multiplicative same-`β` naive form is FALSE** at the exam
seat (named false on the module face, per H-D2's conjunct-3
precedent): the pairing at `β₁ + β₂` is not the product of the
pairings. Counterexample `β₁ = β₂ = 2 log 2`:
`-21/43 ≠ (-7/17)² = 49/289`. -/
theorem conjunct3_naive_false :
    ¬ ∀ β₁ β₂ : ℝ, bridgePairing 2 (β₁ + β₂) examChi (fun _ => examPsi)
      = bridgePairing 2 β₁ examChi (fun _ => examPsi)
        * bridgePairing 2 β₂ examChi (fun _ => examPsi) := by
  intro h
  have h2 := h (2 * Real.log 2) (2 * Real.log 2)
  rw [pairing_values.2, pairing_values.1, ← Complex.ofReal_mul] at h2
  have h3 : (-21 / 43 : ℝ) = -7 / 17 * (-7 / 17) := Complex.ofReal_injective h2
  norm_num at h3

/-- **The additive same-`β` naive form is FALSE** at the exam seat:
the pairing at `β₁ + β₂` is not the sum of the pairings.
Counterexample `β₁ = β₂ = 2 log 2`: `-21/43 ≠ -14/17`. -/
theorem conjunct3_naive_add_false :
    ¬ ∀ β₁ β₂ : ℝ, bridgePairing 2 (β₁ + β₂) examChi (fun _ => examPsi)
      = bridgePairing 2 β₁ examChi (fun _ => examPsi)
        + bridgePairing 2 β₂ examChi (fun _ => examPsi) := by
  intro h
  have h2 := h (2 * Real.log 2) (2 * Real.log 2)
  rw [pairing_values.2, pairing_values.1, ← Complex.ofReal_add] at h2
  have h3 : (-21 / 43 : ℝ) = -7 / 17 + -7 / 17 := Complex.ofReal_injective h2
  norm_num at h3

/-- **Flux recovery, general form:** a character-valued flux is
determined by its pairing table. The proof reads the flux off link
by link against `gaugeAct`-derived single-link configurations:
`gaugeAct ![1, a, a] (fun _ => 1)` has links `(a, 1)` and
`gaugeAct ![1, 1, a] (fun _ => 1)` has links `(1, a)`, and a
character sends `1` to `1`, so the pairing against each is the
flux's value at the read link. -/
theorem flux_recovery_general (F F' : Fin 2 → GE → ℂ)
    (hF : ∀ i, IsCharacter (F i)) (hF' : ∀ i, IsCharacter (F' i))
    (h : ∀ U : Fin 2 → GE, fluxPairing F U = fluxPairing F' U) :
    F = F' := by
  have hpair : ∀ (F : Fin 2 → GE → ℂ) (U : Fin 2 → GE),
      fluxPairing F U = F 0 (U 0) * F 1 (U 1) := fun F U => Fin.prod_univ_two _
  have key0 : ∀ (F : Fin 2 → GE → ℂ), (∀ i, IsCharacter (F i)) → ∀ a : GE,
      fluxPairing F (gaugeAct ![1, a, a] (fun _ => 1)) = F 0 a := by
    intro F hF a
    rw [hpair]
    have h0 : gaugeAct ![1, a, a] (fun _ => (1 : GE)) 0 = a := by
      simp [gaugeAct_apply]
    have h1 : gaugeAct ![1, a, a] (fun _ => (1 : GE)) 1 = 1 := by
      simp [gaugeAct_apply]
    rw [h0, h1, (hF 1).1, mul_one]
  have key1 : ∀ (F : Fin 2 → GE → ℂ), (∀ i, IsCharacter (F i)) → ∀ a : GE,
      fluxPairing F (gaugeAct ![1, 1, a] (fun _ => 1)) = F 1 a := by
    intro F hF a
    rw [hpair]
    have h0 : gaugeAct ![1, 1, a] (fun _ => (1 : GE)) 0 = 1 := by
      simp [gaugeAct_apply]
    have h1 : gaugeAct ![1, 1, a] (fun _ => (1 : GE)) 1 = a := by
      simp [gaugeAct_apply]
    rw [h0, h1, (hF 0).1, one_mul]
  funext i
  fin_cases i
  · funext a
    have hU := h (gaugeAct ![1, a, a] (fun _ => 1))
    rwa [key0 F hF a, key0 F' hF' a] at hU
  · funext a
    have hU := h (gaugeAct ![1, 1, a] (fun _ => 1))
    rwa [key1 F hF a, key1 F' hF' a] at hU

/-- **CONJUNCT 4 — recovery / characterization in both directions.**
A character-valued flux whose pairing table agrees with the exam
flux's IS the exam flux; a holonomy datum whose exam-character value
agrees with the exam configuration's IS its Wilson face
(`pathProd examConfig`). -/
theorem conjunct4 :
    (∀ (F : Fin 2 → GE → ℂ), (∀ i, IsCharacter (F i))
        → (∀ U : Fin 2 → GE, fluxPairing F U = fluxPairing examFlux U)
        → F = examFlux)
      ∧ (∀ g : GE, examPsi g = examPsi (pathProd examConfig)
        → g = pathProd examConfig) :=
  ⟨fun F hF h => flux_recovery_general F examFlux hF examFlux_isCharacter h,
   fun g h => examPsi_injective h⟩

/-- **The K-GAUGE-FLUX-COSTUME head-to-head, closed:** the flux face
carries link-local data that is NOT a function of the Wilson face's
`pathProd`. The single-link inserted flux at link `0` separates two
derived configurations with the same holonomy: the
`gaugeAct`-derived configuration with links `(ofAdd 1, ofAdd 0)` and
`examConfig` (links `(ofAdd 0, ofAdd 1)`) both have
`pathProd = ofAdd 1`, but their single-link pairings are `ω` and `1`.
(Together with the weld `constFlux_pairing` — constant fluxes DO
read the holonomy alone — this is the exact head-to-head verdict:
the faces agree on the constant sector, and the flux face strictly
refines it.) -/
theorem head_to_head_not_costume :
    ∃ U U' : Fin 2 → GE, pathProd U = pathProd U' ∧
      fluxPairing (fluxInsert (fun _ _ => (1 : ℂ)) 0 examPsi) U
        ≠ fluxPairing (fluxInsert (fun _ _ => (1 : ℂ)) 0 examPsi) U' := by
  have hU0 : gaugeAct ![Multiplicative.ofAdd 0, Multiplicative.ofAdd 1,
        Multiplicative.ofAdd 1] (fun _ => (1 : GE)) 0
      = Multiplicative.ofAdd 1 := by
    simp [gaugeAct_apply]
  have hU1 : gaugeAct ![Multiplicative.ofAdd 0, Multiplicative.ofAdd 1,
        Multiplicative.ofAdd 1] (fun _ => (1 : GE)) 1
      = Multiplicative.ofAdd 0 := by
    simp [gaugeAct_apply]
  refine ⟨gaugeAct ![Multiplicative.ofAdd 0, Multiplicative.ofAdd 1,
      Multiplicative.ofAdd 1] (fun _ => 1), examConfig, ?_, ?_⟩
  · rw [pathProd_two, hU0, hU1, examConfig_pathProd]
    exact one_mul _
  · rw [fluxPairing_insert, fluxPairing_insert]
    have hB : ∀ U : Fin 2 → GE, fluxPairing (fun _ _ => (1 : ℂ)) U = 1 :=
      fun U => by simp [fluxPairing]
    have e1 : examPsi (Multiplicative.ofAdd 1) = ω := by
      simp (decide := true) [examPsi]
    have e0 : examPsi (Multiplicative.ofAdd 0) = 1 := by
      simp (decide := true) [examPsi]
    rw [hB, hB, one_mul, one_mul, hU0, examConfig_zero, e1, e0]
    exact omega_ne_one

/-- **K-GAUGE-BRIDGE-COSTUME, tested in full: the guard's explicit
`β`-dependence witness.** The bridge pairing of the constant exam
flux is `0` at `β = 0` (its unweighted counterpart, the
`bridgePairing_zero` point) and `-7/17 ≠ 0` at `β = 2 log 2`; and
the transported Wilson readout (conjunct 2's Gibbs average) is
likewise nonzero at `β = 2 log 2` where its unweighted value is `0`.
So removal of the bridge changes readouts at general `β` (horn (i)
fails) and the transported readouts are not constant in `β`
(horn (ii) fails): the kill does not fire. -/
theorem bridge_costume_guard :
    bridgePairing 2 0 examChi (fun _ => examPsi) = 0
      ∧ bridgePairing 2 (2 * Real.log 2) examChi (fun _ => examPsi) ≠ 0
      ∧ (∑ U : Fin 2 → GE, gibbsWeight (2 * Real.log 2) examChi U
            * wilsonReadout examChi U)
          / partitionSum 2 (2 * Real.log 2) examChi ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [bridgePairing_exam]
    simp
  · rw [pairing_values.1]
    exact Complex.ofReal_ne_zero.mpr (by norm_num)
  · rw [gibbsAvg_wilson]
    have e1 : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
      have h1 : Real.exp (2 * Real.log 2) = 4 := by
        rw [show (2 : ℝ) * Real.log 2 = ((2 : ℕ) : ℝ) * Real.log 2 by norm_num,
          Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_num
      rw [Real.exp_neg, h1]
      norm_num
    have e2 : Real.exp (2 * Real.log 2 / 2) = 2 := by
      rw [show (2 * Real.log 2) / 2 = Real.log 2 by ring,
        Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [e1, e2]
    norm_num

/-- **THE EXAM VERDICT (G-5): the gauge duality, earned through the
thermal bridge at the exam seat.** Conjuncts 1–4 (all `β`, transport
for all fluxes), the two false naive transport forms, the
head-to-head witness against K-GAUGE-FLUX-COSTUME, the costume
guard's `β`-dependence witnesses, and the exam pair's assembly into
G-4's `GaugeDualPair`. K-GAUGE-DUAL does not fire; the face
assignment (G-C7) is unmade, as the module face records. Exam seat
only; NO CLAIM; dials 1/4, moved 0. -/
theorem gaugeDualityExam :
    (∀ β : ℝ, bridgePairing 2 β examChi (fun _ => examPsi)
        = (∑ s : GE, (Real.exp (-(β * examChi s)) : ℂ) * examPsi s)
          / (∑ s : GE, (Real.exp (-(β * examChi s)) : ℂ))
      ∧ bridgePairing 2 β examChi (fun _ => examPsi)
        = (((Real.exp (-β) - Real.exp (β / 2))
            / (Real.exp (-β) + 2 * Real.exp (β / 2)) : ℝ) : ℂ)
      ∧ fluxPairing (fun _ => examPsi) examConfig = examPsi (pathProd examConfig))
    ∧ (∀ β : ℝ, (bridgePairing 2 β examChi examFlux).re
        = (∑ U : Fin 2 → GE, gibbsWeight β examChi U * wilsonReadout examChi U)
          / partitionSum 2 β examChi
      ∧ bridgePairing 2 β examChi examFlux
        = bridgePairing 2 β examChi (fun _ => examPsi)
      ∧ (fluxPairing examFlux examConfig).re = wilsonReadout examChi examConfig)
    ∧ (∀ (β₁ β₂ : ℝ) (F : Fin 2 → GE → ℂ),
        bridgePairing 2 (β₁ + β₂) examChi F
        = (∑ U : Fin 2 → GE,
            ((gibbsWeight β₁ examChi U * gibbsWeight β₂ examChi U : ℝ) : ℂ)
              * fluxPairing F U)
          / ((∑ U : Fin 2 → GE,
              gibbsWeight β₁ examChi U * gibbsWeight β₂ examChi U : ℝ) : ℂ))
    ∧ (¬ ∀ β₁ β₂ : ℝ, bridgePairing 2 (β₁ + β₂) examChi (fun _ => examPsi)
        = bridgePairing 2 β₁ examChi (fun _ => examPsi)
          * bridgePairing 2 β₂ examChi (fun _ => examPsi))
    ∧ (¬ ∀ β₁ β₂ : ℝ, bridgePairing 2 (β₁ + β₂) examChi (fun _ => examPsi)
        = bridgePairing 2 β₁ examChi (fun _ => examPsi)
          + bridgePairing 2 β₂ examChi (fun _ => examPsi))
    ∧ (∀ (F : Fin 2 → GE → ℂ), (∀ i, IsCharacter (F i))
        → (∀ U : Fin 2 → GE, fluxPairing F U = fluxPairing examFlux U)
        → F = examFlux)
    ∧ (∀ g : GE, examPsi g = examPsi (pathProd examConfig)
        → g = pathProd examConfig)
    ∧ (∃ U U' : Fin 2 → GE, pathProd U = pathProd U' ∧
        fluxPairing (fluxInsert (fun _ _ => (1 : ℂ)) 0 examPsi) U
          ≠ fluxPairing (fluxInsert (fun _ _ => (1 : ℂ)) 0 examPsi) U')
    ∧ bridgePairing 2 0 examChi (fun _ => examPsi) = 0
    ∧ bridgePairing 2 (2 * Real.log 2) examChi (fun _ => examPsi) ≠ 0
    ∧ (∃ P : GaugeDualPair GE 2, P.wilsonChi = examChi ∧ P.flux = examFlux) :=
  ⟨fun β => ⟨(conjunct1 β).1, (conjunct1 β).2.1, (conjunct1 β).2.2.1⟩,
   fun β => conjunct2 β,
   fun β₁ β₂ F => conjunct3_transport β₁ β₂ F,
   conjunct3_naive_false, conjunct3_naive_add_false,
   conjunct4.1, conjunct4.2,
   head_to_head_not_costume,
   bridge_costume_guard.1, bridge_costume_guard.2.1,
   ⟨⟨examChi, examChi_class, examFlux, examFlux_isCharacter⟩, rfl, rfl⟩⟩

end ThetLogos.GaugeDualityExamPin
