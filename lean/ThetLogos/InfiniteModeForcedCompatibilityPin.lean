import Mathlib.Tactic
import ThetLogos.InfiniteModeContinuumSpectrumUniformPin

/-!
# InfiniteModeForcedCompatibilityPin — MT-CONT-1 next-no seat

Ledger 274 census 17,216/904. NO CLAIM, dials 1/4, move 0.
Replaces "compatibility hypothesized, not forced" with its exact
price at infinite-mode seat grade: compatibility is EQUIVALENT
to coefficient stability, to being the truncation tower of one
coefficient sequence (unique), and to directed coherence at
every pair of seats. Kills at same volume: bounded mass,
convergent diagonal two-point, monotone mass, and the exact
mass-increment equation together do NOT force compatibility
(phase-flip witness: mode 0 flips sign, mass never sees it).
Compatibility forces every old mode and leaves the new mode
completely free. What remains open, on the face: forcedness
of coefficient stability itself from base-set / dynamical data
(MT-CONT-1 proper) — this brick prices the hypothesis, it does
not derive it. NOT continuum QFT, NOT Wightman, NOT the Clay
Yang–Mills mass gap.
-/
namespace ThetLogos

open Filter Topology
open scoped InnerProductSpace

/-- Tower compatibility: old modes keep their values. -/
def TowerCompat (v : ∀ e : ℕ, Fin e → ℂ) : Prop :=
  ∀ e (i : Fin e), v (e + 1) i.castSucc = v e i

/-- Truncation tower of one coefficient sequence. -/
def coeffTower (a : ℕ → ℂ) : ∀ e : ℕ, Fin e → ℂ :=
  fun _ i => a i.val

/-- **Compatibility ⇔ coefficient stability**: compat holds iff
every mode carries its first-appearance coefficient at every
later seat. Stability is the exact forcing data. -/
theorem towerCompat_iff_coeff_stable (v : ∀ e : ℕ, Fin e → ℂ) :
    TowerCompat v ↔ ∀ e k (hk : k < e),
      v e ⟨k, hk⟩ = towerCoeff v k := by
  constructor
  · intro h e k hk
    exact towerCoeff_eq_of_compat v h hk
  · intro h e i
    have h1 := h (e + 1) i.val (by have := i.isLt; omega)
    have h2 := h e i.val i.isLt
    convert h1.trans h2.symm using 2
    exact Fin.ext rfl

/-- **Compatibility ⇔ truncation of one sequence**: a family is
compatible iff it is `coeffTower a` for some `a`. -/
theorem towerCompat_iff_exists_coeffTower
    (v : ∀ e : ℕ, Fin e → ℂ) :
    TowerCompat v ↔ ∃ a : ℕ → ℂ, v = coeffTower a := by
  constructor
  · intro h
    refine ⟨towerCoeff v, ?_⟩
    funext e i
    show v e i = towerCoeff v i.val
    simpa using (towerCompat_iff_coeff_stable v).mp h e i.val i.isLt
  · rintro ⟨a, rfl⟩ e i
    rfl

/-- **Coefficient sequence is unique**: if `v = coeffTower a`
then `a` is forced to be the stabilized coefficients. -/
theorem coeff_unique_of_eq_coeffTower (v : ∀ e : ℕ, Fin e → ℂ)
    (a : ℕ → ℂ) (h : v = coeffTower a) :
    a = towerCoeff v := by
  funext k
  show a k = towerCoeff v k
  rw [h]
  rfl

/-- **Compatibility ⇔ directed coherence**: one-step compat
holds iff restriction agrees at EVERY pair of seats `d ≤ e`,
not just successors — the directed-system form. -/
theorem towerCompat_iff_directed (v : ∀ e : ℕ, Fin e → ℂ) :
    TowerCompat v ↔ ∀ d e (h : d ≤ e) (i : Fin d),
      v e (Fin.castLE h i) = v d i := by
  constructor
  · intro h d e hde i
    obtain ⟨n, rfl⟩ : ∃ n, e = d + n := ⟨e - d, by omega⟩
    have key : ∀ n d (i : Fin d),
        v (d + n) ⟨i.val,
          Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right d n)⟩
          = v d i := by
      intro n
      induction n with
      | zero =>
          intro d i
          simp
      | succ n ih =>
          intro d i
          have hstep := h (d + n)
            ⟨i.val, Nat.lt_of_lt_of_le i.isLt
              (Nat.le_add_right d n)⟩
          convert hstep.trans (ih d i) using 2
          exact Fin.ext rfl
    convert key n d i using 2
    exact Fin.ext rfl
  · intro h e i
    have hstep := h e (e + 1) (by omega) i
    have hcast : Fin.castLE (by omega : e ≤ e + 1) i
        = i.castSucc := Fin.ext rfl
    rwa [hcast] at hstep

/-- **Phase-flip witness**: mode 0 is `+1` at even seats, `-1`
at odd seats; every other mode is `0`. Mass cannot see phase. -/
def phaseFlipFamily : ∀ e : ℕ, Fin e → ℂ :=
  fun e i => if i.val = 0 then (if Even e then 1 else -1) else 0

/-- **Phase-flip mass is exact and bounded**: mass `1` at every
positive seat, `0` at seat `0`, hence `≤ 1` everywhere. -/
theorem phaseFlipFamily_mass (e : ℕ) :
    (∑ i, ‖phaseFlipFamily e i‖ ^ 2)
        = (if 0 < e then 1 else 0)
      ∧ (∑ i, ‖phaseFlipFamily e i‖ ^ 2) ≤ 1 := by
  have hexact : (∑ i, ‖phaseFlipFamily e i‖ ^ 2)
      = (if 0 < e then 1 else 0) := by
    by_cases he : 0 < e
    · rw [ite_eq_left he]
      have hterm : ∀ i : Fin e,
          ‖phaseFlipFamily e i‖ ^ 2
            = if i = ⟨0, he⟩ then 1 else 0 := by
        intro i
        by_cases hi : i.val = 0
        · have hieq : i = ⟨0, he⟩ := Fin.ext hi
          by_cases hE : Even e <;> simp [phaseFlipFamily, hieq, hE]
        · have hine : i ≠ ⟨0, he⟩ := fun h => hi (by rw [h])
          simp [phaseFlipFamily, hi, hine]
      rw [Finset.sum_congr rfl (fun i _ => hterm i),
        Finset.sum_ite_eq' Finset.univ (⟨0, he⟩ : Fin e)
          (fun _ : Fin e => (1 : ℝ))]
      simp
    · have he0 : e = 0 := by omega
      subst he0
      simp
  exact ⟨hexact, by rw [hexact]; split <;> norm_num⟩

/-- **K-CONT-BOUNDED-CONV-NE-COMPAT** (headline kill): bounded
mass plus a convergent diagonal two-point (limit `1`) do NOT
force compatibility — the phase-flip family has both and is
not compatible. Diagonal data is phase-blind. -/
theorem phaseFlip_not_compat_bounded_converges :
    ¬ TowerCompat phaseFlipFamily
      ∧ (∀ e : ℕ, (∑ i, ‖phaseFlipFamily e i‖ ^ 2) ≤ 1)
      ∧ Tendsto (fun e : ℕ =>
          ⟪fockVac e, finiteField (phaseFlipFamily e)
            (finiteField (phaseFlipFamily e) (fockVac e))⟫_ℂ)
        atTop (𝓝 1) := by
  refine ⟨?_, fun e => (phaseFlipFamily_mass e).2, ?_⟩
  · intro h
    have hstep := h 1 ⟨0, by norm_num⟩
    simp [phaseFlipFamily] at hstep
    norm_num at hstep
  · refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop 1] with e he
    rw [finiteField_twoPoint_self_eq_sum_norm_sq,
      (phaseFlipFamily_mass e).1, ite_eq_left (by omega : 0 < e)]
    simp

/-- **K-CONT-MONOTONE-INCREMENT-NE-COMPAT** (kill): monotone
mass and the exact mass-increment equation
`M(e+1) = M(e) + ‖new mode‖²` also do NOT force compatibility
— the same phase-flip witness satisfies both. Every mass-only
criterion in the leg is phase-blind; coefficient stability is
genuinely extra data. -/
theorem phaseFlip_mass_monotone_increment :
    Monotone (fun e : ℕ => ∑ i, ‖phaseFlipFamily e i‖ ^ 2)
      ∧ (∀ e : ℕ, (∑ i, ‖phaseFlipFamily (e + 1) i‖ ^ 2)
          = (∑ i, ‖phaseFlipFamily e i‖ ^ 2)
            + ‖phaseFlipFamily (e + 1) (Fin.last e)‖ ^ 2)
      ∧ ¬ TowerCompat phaseFlipFamily := by
  refine ⟨?_, ?_, phaseFlip_not_compat_bounded_converges.1⟩
  · intro a b hab
    show (∑ i, ‖phaseFlipFamily a i‖ ^ 2)
      ≤ ∑ i, ‖phaseFlipFamily b i‖ ^ 2
    rw [(phaseFlipFamily_mass a).1, (phaseFlipFamily_mass b).1]
    by_cases ha : 0 < a
    · rw [ite_eq_left ha, ite_eq_left (lt_of_lt_of_le ha hab)]
    · rw [ite_eq_right ha]
      split <;> norm_num
  · intro e
    rw [(phaseFlipFamily_mass (e + 1)).1,
      (phaseFlipFamily_mass e).1, ite_eq_left (by omega : 0 < e + 1)]
    by_cases he : 0 < e
    · rw [ite_eq_left he]
      have hlast : phaseFlipFamily (e + 1) (Fin.last e) = 0 := by
        simp [phaseFlipFamily, he.ne']
      rw [hlast]
      simp
    · have he0 : e = 0 := by omega
      subst he0
      simp [phaseFlipFamily]

/-- **New mode is completely free**: given a compatible tower
and any prescribed value `c`, some compatible tower agrees
with it at every seat `≤ e` and takes value `c` at the new
mode of seat `e + 1`. Compatibility forces old modes exactly
and the new mode not at all — the boundary of MT-CONT-1. -/
theorem towerCompat_new_mode_free (v : ∀ e : ℕ, Fin e → ℂ)
    (h : TowerCompat v) (e : ℕ) (c : ℂ) :
    ∃ w : ∀ e : ℕ, Fin e → ℂ, TowerCompat w
      ∧ (∀ d, d ≤ e → ∀ i : Fin d, w d i = v d i)
      ∧ w (e + 1) (Fin.last e) = c := by
  refine ⟨coeffTower (Function.update (towerCoeff v) e c),
    (towerCompat_iff_exists_coeffTower _).mpr ⟨_, rfl⟩, ?_, ?_⟩
  · intro d hd i
    show Function.update (towerCoeff v) e c i.val = v d i
    rw [Function.update_of_ne
      (ne_of_lt (lt_of_lt_of_le i.isLt hd))]
    simpa using
      ((towerCompat_iff_coeff_stable v).mp h d i.val i.isLt).symm
  · show Function.update (towerCoeff v) e c (Fin.last e).val = c
    simp

/-- **Ceiling card** (definition, no theorem): compatibility
⇔ coefficient stability ⇔ unique truncation tower ⇔ directed
coherence; bounded + convergent + monotone + exact-increment
mass data do not force it (phase-flip kills); new mode free.
MT-CONT-1 proper — deriving stability from base/dynamical
data — remains open. NOT continuum QFT / Wightman / Clay gap.
NO CLAIM; dials 1/4, move 0. -/
def InfiniteModeForcedCompatibilityCeiling : Prop := True

end ThetLogos
