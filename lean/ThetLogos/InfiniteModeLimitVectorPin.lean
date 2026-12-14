import Mathlib.Tactic
import ThetLogos.InfiniteModeOffDiagonalConvergencePin

/-!
# ThetLogos.InfiniteModeLimitVectorPin — MT-CONT limit-vector brick

One-lane grind 2026-12-13. Census of record 17,171 strict /
898 modules, ledger 268. NO CLAIM · DIAL-INELIGIBLE ·
dials 1/4, move 0. −1/|V| is NOT G.

Q1/Q1b banked convergence of diagonal/off-diagonal two-points
for compatible bounded-mass towers, with the limit left as a
supremum / polarization combination of finite-seat masses.
This brick constructs the limit object those limits are about,
at infinite-mode grade only:

* every compatible tower has stabilized mode coefficients
  `towerCoeff v k` (decls 1–2);
* finite partial mass of the coefficients is exactly the
  seat mass (decl 3);
* bounded mass iff coefficient squares are summable, with
  `tsum ≤ B` (decls 4–5): the limit vector is an ℓ² sequence;
* off-diagonal two-point tends to the `tsum` inner product
  of the two limit vectors (decl 6);
* **K-CONT-UNBOUNDED-NO-L2**: the compatible constant-one
  tower has coefficient `1` at every mode and is NOT ℓ² —
  compatibility alone constructs no limit vector (decls 7–8).

**Yang–Mills fence, on the face:** this is infinite-mode
free-field smearing data. No gauge group, no Hamiltonian,
no spectrum, no gap is constructed or claimed; a finite /
infinite-mode two-point limit is NOT the Clay mass gap
(K-YM-WELD armed). MT-CONT-1 proper (forcedness of the
tower) and MT-CONT-3 in general remain open; compatibility
is hypothesized, not forced. NOT continuum distribution,
NOT QFT, NOT Wightman, NOT Dirac; Rung 3b PARK.
Duplicate check 2026-12-13: no towerCoeff / limit-vector /
tsum two-point lemma in tree.
Grade: T5 · NO CLAIM · dials 1/4, move 0.
-/

namespace ThetLogos

open Filter Topology
open scoped InnerProductSpace

/-- **Stabilized mode coefficient** (decl 1, definition):
mode `k` read at the first seat containing it, `k + 1`. -/
def towerCoeff (v : ∀ e : ℕ, Fin e → ℂ) (k : ℕ) : ℂ :=
  v (k + 1) ⟨k, Nat.lt_succ_self k⟩

/-- **Coefficients stabilize** (decl 2): in a compatible
tower, mode `k` carries `towerCoeff v k` at every seat
`e > k`. Compatibility is a hypothesis, not forced
(MT-CONT-1 proper open). -/
theorem towerCoeff_eq_of_compat (v : ∀ e : ℕ, Fin e → ℂ)
    (hcompat : ∀ e (i : Fin e), v (e + 1) i.castSucc = v e i)
    {e k : ℕ} (hk : k < e) :
    v e ⟨k, hk⟩ = towerCoeff v k := by
  obtain ⟨n, rfl⟩ : ∃ n, e = k + 1 + n := ⟨e - (k + 1), by omega⟩
  induction n with
  | zero => rfl
  | succ n ih =>
      have hk' : k < k + 1 + n := by omega
      revert hk
      rw [show k + 1 + (n + 1) = (k + 1 + n) + 1 from by ring]
      intro hk
      have hstep : v ((k + 1 + n) + 1) ⟨k, hk⟩
          = v (k + 1 + n) ⟨k, hk'⟩ := by
        simpa using hcompat (k + 1 + n) ⟨k, hk'⟩
      rw [hstep]
      exact ih hk'
/-- **Partial mass is seat mass** (decl 3): the first `e`
coefficient masses sum to exactly the seat-`e` ℓ² mass. -/
theorem sum_range_towerCoeff_mass (v : ∀ e : ℕ, Fin e → ℂ)
    (hcompat : ∀ e (i : Fin e), v (e + 1) i.castSucc = v e i)
    (e : ℕ) :
    (∑ k ∈ Finset.range e, ‖towerCoeff v k‖ ^ 2)
      = ∑ i, ‖v e i‖ ^ 2 := by
  rw [Finset.sum_fin_eq_sum_range (fun i => ‖v e i‖ ^ 2)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [dite_eq_left hk, ← towerCoeff_eq_of_compat v hcompat hk]

/-- **Bounded mass ⇒ ℓ² limit vector** (decl 4): coefficient
squares are summable and their `tsum` is `≤ B`. -/
theorem summable_towerCoeff_mass (v : ∀ e : ℕ, Fin e → ℂ)
    (hcompat : ∀ e (i : Fin e), v (e + 1) i.castSucc = v e i)
    {B : ℝ} (hB : ∀ e : ℕ, (∑ i, ‖v e i‖ ^ 2) ≤ B) :
    Summable (fun k => ‖towerCoeff v k‖ ^ 2)
      ∧ (∑' k, ‖towerCoeff v k‖ ^ 2) ≤ B := by
  have hrange : ∀ e : ℕ,
      (∑ k ∈ Finset.range e, ‖towerCoeff v k‖ ^ 2) ≤ B :=
    fun e => by rw [sum_range_towerCoeff_mass v hcompat e]; exact hB e
  exact ⟨summable_of_sum_range_le
      (fun k => by positivity) hrange,
    Summable.tsum_le_of_sum_range_le
      (summable_of_sum_range_le (fun k => by positivity) hrange)
      hrange⟩

/-- **ℓ² limit vector ⇒ bounded mass** (decl 5): summable
coefficient squares bound every seat mass by the `tsum`.
With decl 4: bounded mass is exactly ℓ², same content. -/
theorem mass_le_tsum_towerCoeff (v : ∀ e : ℕ, Fin e → ℂ)
    (hcompat : ∀ e (i : Fin e), v (e + 1) i.castSucc = v e i)
    (hs : Summable (fun k => ‖towerCoeff v k‖ ^ 2)) (e : ℕ) :
    (∑ i, ‖v e i‖ ^ 2) ≤ ∑' k, ‖towerCoeff v k‖ ^ 2 := by
  rw [← sum_range_towerCoeff_mass v hcompat e]
  exact hs.sum_le_tsum (Finset.range e)
    (fun k _ => by positivity)

/-- **Off-diagonal limit is the ℓ² inner product** (decl 6,
headline): two compatible bounded-mass towers have
two-point tending to `∑' k, conj (towerCoeff v k) *
towerCoeff w k` — the Q1b limit identified as the inner
product of the constructed limit vectors. No gauge /
Hamiltonian / gap content (K-YM-WELD fence). -/
theorem compatible_twoPoint_tendsto_tsum
    (v w : ∀ e : ℕ, Fin e → ℂ)
    (hvcompat : ∀ e (i : Fin e), v (e + 1) i.castSucc = v e i)
    (hwcompat : ∀ e (i : Fin e), w (e + 1) i.castSucc = w e i)
    {Bv Bw : ℝ}
    (hv : ∀ e : ℕ, (∑ i, ‖v e i‖ ^ 2) ≤ Bv)
    (hw : ∀ e : ℕ, (∑ i, ‖w e i‖ ^ 2) ≤ Bw) :
    Tendsto (fun e : ℕ =>
        ⟪fockVac e,
          finiteField (v e) (finiteField (w e) (fockVac e))⟫_ℂ)
      atTop (𝓝 (∑' k, (starRingEnd ℂ) (towerCoeff v k)
        * towerCoeff w k)) := by
  have hsv := (summable_towerCoeff_mass v hvcompat hv).1
  have hsw := (summable_towerCoeff_mass w hwcompat hw).1
  have hbound : Summable (fun k =>
      (‖towerCoeff v k‖ ^ 2 + ‖towerCoeff w k‖ ^ 2) / 2) :=
    (hsv.add hsw).div_const 2
  have hsumm : Summable (fun k =>
      (starRingEnd ℂ) (towerCoeff v k) * towerCoeff w k) := by
    apply Summable.of_norm_bounded hbound
    intro k
    rw [norm_mul, Complex.norm_conj]
    have h := sq_nonneg (‖towerCoeff v k‖ - ‖towerCoeff w k‖)
    nlinarith [norm_nonneg (towerCoeff v k),
      norm_nonneg (towerCoeff w k)]
  have hfun : (fun e : ℕ =>
        ⟪fockVac e,
          finiteField (v e) (finiteField (w e) (fockVac e))⟫_ℂ)
      = fun e : ℕ => ∑ k ∈ Finset.range e,
          (starRingEnd ℂ) (towerCoeff v k) * towerCoeff w k := by
    funext e
    rw [finiteField_twoPoint,
      Finset.sum_fin_eq_sum_range
        (fun i => (starRingEnd ℂ) (v e i) * w e i)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [dite_eq_left hk, towerCoeff_eq_of_compat v hvcompat hk,
      towerCoeff_eq_of_compat w hwcompat hk]
  rw [hfun]
  exact hsumm.hasSum.tendsto_sum_nat

/-- **Constant-one tower** (decl 7, definition): compatible,
coefficient `1` at every mode, mass `e` — the unbounded
witness for K-CONT-UNBOUNDED-NO-L2. -/
def constOneFamily : ∀ e : ℕ, Fin e → ℂ := fun _ _ => 1

/-- **K-CONT-UNBOUNDED-NO-L2** (decl 8, headline kill):
compatibility alone constructs no ℓ² limit vector — the
constant-one tower is compatible yet its coefficient
squares are not summable. Bounded mass in decls 4/6 is
load-bearing, exactly as Q1's iff priced it. -/
theorem constOneFamily_not_summable :
    (∀ e (i : Fin e),
      constOneFamily (e + 1) i.castSucc = constOneFamily e i)
      ∧ ¬ Summable
        (fun k => ‖towerCoeff constOneFamily k‖ ^ 2) := by
  refine ⟨fun e i => rfl, ?_⟩
  have hcoeff : (fun k => ‖towerCoeff constOneFamily k‖ ^ 2)
      = fun _ => (1 : ℝ) := by
    funext k
    simp [towerCoeff, constOneFamily]
  rw [hcoeff]
  intro hs
  have h0 := hs.tendsto_atTop_zero
  have h1 : (1 : ℝ) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds h0
  exact one_ne_zero h1

/-- **Ceiling card** (decl 9, definition, no theorem):
stabilized coefficients, partial mass = seat mass,
bounded mass ⇔ ℓ² limit vector, off-diagonal limit =
tsum inner product; unbounded compatible tower killed.
Compatibility hypothesized, not forced; NOT continuum /
QFT / Wightman / Yang–Mills gap; Rung 3b PARK.
NO CLAIM; dials 1/4, move 0. -/
def InfiniteModeLimitVectorCeiling : Prop := True

end ThetLogos
