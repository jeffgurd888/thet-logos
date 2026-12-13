import Mathlib.Tactic
import ThetLogos.InfiniteModeNormalizedSmearingPin

/-!
# ThetLogos.InfiniteModeUniformControlPin — MT-CONT-1/3 brick (DRAFT)

Lane B scope 2026-12-13, per
`scope-mt-cont-1-3-uniform-control-2026-12-13.md`. Census of record
17,116 strict / 890 modules; this draft is NOT in tree, NOT imported,
census unmoved. Build gate: one targeted build only when <2 lean
processes and available ≥ 2,500 MB; fence staggered after, never
concurrent.

Bricks 3a-1/2/3 (cited, never re-proved) banked: ψ embedding
compatibility under forced zero-padding `padVec`; fixed-support
two-point seat-constant with uniform-family obstruction exactly `e`;
normalized uniform two-point exactly `1` with exponent `-1/2` forced
at that seat. Their faces leave MT-CONT-1 (forced refinement family)
and MT-CONT-3 (general uniform control) open. This brick takes one
instance of each:

**MT-CONT-1 instance:** `padVec` is the UNIQUE extension restricting
to `v` on embedded modes and vanishing off them, padding composes
along `d ≤ e ≤ f`, and padding at `d = d` is the identity — the
smearing tower is a coherent directed system with no chosen part
given the two seat conditions. Forcedness of the tower family itself
from base-set data is NOT proved; MT-CONT-1 proper remains open.

**MT-CONT-3 instance:** diagonal two-point is exactly the ℓ² mass
`Σᵢ ‖vᵢ‖²`; off-diagonal obeys Cauchy–Schwarz at every seat; uniform
ℓ² bounds therefore give a uniform-in-seat two-point bound, and
conversely a uniform diagonal bound holds iff ℓ² mass is uniformly
bounded, same constant — no weaker hypothesis can work. The
unnormalized uniform family has no uniform bound (obstruction =
unbounded ℓ² mass, exactly). Uniform boundedness is NOT convergence:
a Cauchy/compatibility condition on seat-dependent families beyond
bounded mass is the next question, not claimed here. Individual
(non-symmetrized) evolved two-point uniform control is NOT in this
brick (Rung 2b phase seat unbuilt; symmetrized evolved form exact,
cited in scope).

**Fences:** infinite-mode limit leg only. NOT a continuum
distribution, NOT QFT, NOT Wightman, NOT Dirac, no test-function
space. Rung 3b PARK, not discharged. Dial 3 = 0.

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0.**
-/

namespace ThetLogos

open scoped InnerProductSpace

variable {d e f : ℕ}

/-- **Padding is the unique supported extension** (declaration 1,
MT-CONT-1 instance): any `w` at seat `e` restricting to `v` on the
embedded modes `Fin.castLE h i` and vanishing off their image equals
`padVec h v` — given the two seat conditions the extension has no
chosen part (K-CONT-EMBED stays clear). -/
theorem padVec_unique (h : d ≤ e) (v : Fin d → ℂ) (w : Fin e → ℂ)
    (hrestrict : ∀ i : Fin d, w (Fin.castLE h i) = v i)
    (hzero : ∀ j : Fin e,
      j ∉ Finset.image (Fin.castLE h) Finset.univ → w j = 0) :
    w = padVec h v := by
  funext j
  by_cases hj : j.val < d
  · have hjeq : j = Fin.castLE h ⟨j.val, hj⟩ := Fin.ext rfl
    rw [hjeq, hrestrict, padVec_castLE]
  · have hnot : j ∉ Finset.image (Fin.castLE h) Finset.univ := by
      intro hmem
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      apply hj
      rw [← hi]
      exact i.isLt
    rw [hzero j hnot, padVec_eq_zero_of_not_mem h v j hnot]

/-- **Padding composes** (declaration 2, MT-CONT-1 coherence):
padding `d → f` in one step equals padding `d → e → f`, by the
uniqueness of declaration 1 — the smearing tower is a directed
system, matching `fermConfigEmb_trans` on configurations (cited). -/
theorem padVec_trans (h₁ : d ≤ e) (h₂ : e ≤ f) (v : Fin d → ℂ) :
    padVec (h₁.trans h₂) v = padVec h₂ (padVec h₁ v) := by
  symm
  apply padVec_unique
  · intro i
    have hcast : Fin.castLE (h₁.trans h₂) i
        = Fin.castLE h₂ (Fin.castLE h₁ i) := Fin.ext rfl
    rw [hcast, padVec_castLE, padVec_castLE]
  · intro j hj
    by_cases hj₂ : j ∈ Finset.image (Fin.castLE h₂) Finset.univ
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hj₂
      have hknot : k ∉ Finset.image (Fin.castLE h₁) Finset.univ := by
        intro hkmem
        apply hj
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hkmem
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
        rw [← hk, ← hi]
        exact Fin.ext rfl
      rw [← hk, padVec_castLE, padVec_eq_zero_of_not_mem h₁ v k hknot]
    · exact padVec_eq_zero_of_not_mem h₂ (padVec h₁ v) j hj₂

/-- **Padding at the same seat is the identity** (declaration 3,
MT-CONT-1 coherence): `padVec (le_refl d) v = v`, by uniqueness. -/
theorem padVec_self (v : Fin d → ℂ) :
    padVec (le_refl d) v = v := by
  symm
  apply padVec_unique
  · intro i
    have hcast : Fin.castLE (le_refl d) i = i := Fin.ext rfl
    rw [hcast]
  · intro j hj
    exfalso
    apply hj
    exact Finset.mem_image.mpr
      ⟨j, Finset.mem_univ j, Fin.ext rfl⟩

/-- **Diagonal two-point is exactly ℓ² mass** (declaration 4,
MT-CONT-3 input): `⟪vac, ψ(v) ψ(v) vac⟫ = ((Σᵢ ‖vᵢ‖² : ℝ) : ℂ)`
(Rung 1 exact form cited; term identity as in Brick 3a-2). -/
theorem finiteField_twoPoint_self_eq_sum_norm_sq (v : Fin d → ℂ) :
    ⟪fockVac d, finiteField v (finiteField v (fockVac d))⟫_ℂ
      = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  rw [finiteField_twoPoint]
  have hterm : ∀ j : Fin d,
      (starRingEnd ℂ) (v j) * v j = ((‖v j‖ ^ 2 : ℝ) : ℂ) := by
    intro j
    rw [mul_comm, Complex.mul_conj]
    simp [Complex.normSq_eq_norm_sq, sq]
  simp only [hterm, ← Complex.ofReal_sum]

/-- **Cauchy–Schwarz bound at every seat** (declaration 5,
MT-CONT-3): `‖⟪vac, ψ(v) ψ(w) vac⟫‖ ≤ √(Σ‖v‖²) · √(Σ‖w‖²)`
(Rung 1 exact form, triangle inequality, and Mathlib
`Real.sum_mul_le_sqrt_mul_sqrt`, all cited). -/
theorem finiteField_twoPoint_norm_le (v w : Fin d → ℂ) :
    ‖⟪fockVac d, finiteField v (finiteField w (fockVac d))⟫_ℂ‖
      ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2)
        * Real.sqrt (∑ i, ‖w i‖ ^ 2) := by
  rw [finiteField_twoPoint]
  calc ‖∑ i, (starRingEnd ℂ) (v i) * w i‖
      ≤ ∑ i, ‖(starRingEnd ℂ) (v i) * w i‖ := norm_sum_le _ _
    _ = ∑ i, ‖v i‖ * ‖w i‖ := by
        apply Finset.sum_congr rfl
        intro i _
        simp [norm_mul]
    _ ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2)
          * Real.sqrt (∑ i, ‖w i‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun i => ‖v i‖) (fun i => ‖w i‖)

/-- **Uniform ℓ² bounds give uniform two-point control**
(declaration 6, MT-CONT-3 sufficiency): seat-dependent families
`vₑ, wₑ` with ℓ² mass bounded by `Bᵥ, B_w` at every seat have
two-point norm `≤ √Bᵥ · √B_w` at every seat — the bound is uniform
in the seat, which is exactly the control a limit theorem needs
from this leg (convergence itself is not claimed). -/
theorem finiteField_twoPoint_uniform_norm_le
    (v w : ∀ e : ℕ, Fin e → ℂ) {Bv Bw : ℝ}
    (hv : ∀ e : ℕ, (∑ i, ‖v e i‖ ^ 2) ≤ Bv)
    (hw : ∀ e : ℕ, (∑ i, ‖w e i‖ ^ 2) ≤ Bw) :
    ∀ e : ℕ,
      ‖⟪fockVac e,
          finiteField (v e) (finiteField (w e) (fockVac e))⟫_ℂ‖
        ≤ Real.sqrt Bv * Real.sqrt Bw := by
  intro e
  exact le_trans (finiteField_twoPoint_norm_le (v e) (w e))
    (mul_le_mul (Real.sqrt_le_sqrt (hv e))
      (Real.sqrt_le_sqrt (hw e))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- **Uniform control iff uniform ℓ² mass** (declaration 7,
MT-CONT-3 necessity, headline): a seat-dependent family has a
uniform diagonal two-point bound iff its ℓ² mass is uniformly
bounded, with the same constant either way (declaration 4) — no
weaker hypothesis on the family can give uniform control. -/
theorem finiteField_twoPoint_uniform_bound_iff
    (v : ∀ e : ℕ, Fin e → ℂ) :
    (∃ B : ℝ, ∀ e : ℕ,
        ‖⟪fockVac e,
            finiteField (v e) (finiteField (v e) (fockVac e))⟫_ℂ‖
          ≤ B)
      ↔ (∃ B : ℝ, ∀ e : ℕ, (∑ i, ‖v e i‖ ^ 2) ≤ B) := by
  have hnorm : ∀ e : ℕ,
      ‖⟪fockVac e,
          finiteField (v e) (finiteField (v e) (fockVac e))⟫_ℂ‖
        = ∑ i, ‖v e i‖ ^ 2 := by
    intro e
    rw [finiteField_twoPoint_self_eq_sum_norm_sq, Complex.norm_real,
      Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg
        (fun i _ => by positivity))]
  simp only [hnorm]

/-- **Failed closure: unnormalized uniform family is not uniformly
controlled** (declaration 8, obstruction): no constant bounds the
uniform family's two-point norm at every seat — its norm is the
seat itself (Brick 3a-2 exact value, cited). By declaration 7 this
is exactly unbounded ℓ² mass; normalization (Brick 3a-3) is the
repair at that seat, not a cosmetic choice. -/
theorem finiteField_twoPoint_uniform_no_uniform_bound :
    ¬ ∃ B : ℝ, ∀ e : ℕ,
      ‖⟪fockVac e, finiteField (fun _ : Fin e => (1 : ℂ))
          (finiteField (fun _ : Fin e => (1 : ℂ))
            (fockVac e))⟫_ℂ‖ ≤ B := by
  rintro ⟨B, hB⟩
  obtain ⟨e, he⟩ := exists_nat_gt B
  have h := hB e
  rw [finiteField_twoPoint_uniform, Complex.norm_natCast] at h
  linarith

/-- **Ceiling card** (declaration 9, definition, no theorem):
padding unique/coherent/identity (MT-CONT-1 instance; tower
forcedness proper open), diagonal two-point = ℓ² mass,
Cauchy–Schwarz at every seat, uniform bound iff uniform ℓ² mass
(MT-CONT-3 static instance), unnormalized uniform family
uncontrolled. Boundedness ≠ convergence; individual evolved
two-point control not claimed. NOT continuum, NOT QFT, NOT
Wightman; Rung 3b PARK. NO CLAIM; dials 1/4, move 0. -/
def InfiniteModeUniformControlCeiling : Prop := True

end ThetLogos
