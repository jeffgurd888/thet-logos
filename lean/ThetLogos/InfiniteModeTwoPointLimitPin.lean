import Mathlib.Tactic
import ThetLogos.InfiniteModeFieldEmbeddingPin

/-!
# ThetLogos.InfiniteModeTwoPointLimitPin — Rung 3a Brick 2

Zero order 2026-12-12, per `scope-continuum-rung3-2026-12-12.md`
Brick 3a-2: vacuum two-point function over the finite-mode tower
family. Brick 3a-1 (`InfiniteModeFieldEmbeddingPin`, cited) gave
field embedding compatibility under the forced zero-padding
`padVec`; Rung 1 (`FiniteFieldPin`, cited) gave the exact
two-point form `⟪vac, ψ(v) ψ(w) vac⟫ = Σᵢ conj(vᵢ)·wᵢ`.

**Face, exactly:** at FIXED smearing support (vectors `v w` at
seat `d`, zero-padded up the tower), the vacuum two-point is
exactly constant in the seat — no rescaling is needed or applied
(scaling exponent 0, derived from the padding, not chosen) — so
the seat sequence converges to the seat-`d` value, and that limit
is nonzero when `v = w` has a nonzero component
(K-CONT-DEGEN clear at this seat). Real rescaling `ψ(c•v)` scales
the two-point by exactly `c²`, so any scaling `cₙ → 0` forces a
degenerate zero limit: the scaling is load-bearing, carded.

**Failed closure / obstruction (MT-CONT-2 not discharged):**
smearing that grows with the seat does NOT stabilize. The
uniform vector `vₑ = (1,…,1)` at seat `e` has two-point exactly
`e`, which has no finite limit. So "the two-point limit exists"
is false for arbitrary seat-dependent smearing; a scaling law
for growing support (MT-CONT-2) and uniform control (MT-CONT-3)
remain open. MT-CONT-1 forcedness of the tower family also
remains open (Brick 3a-1 fence, unchanged).

**Fences:** infinite-mode limit leg only. NOT a continuum
distribution, NOT QFT, NOT Dirac, no test-function space.
Rung 3b PARK, not discharged.

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0.**
-/

namespace ThetLogos

open scoped InnerProductSpace
open Filter Topology

variable {d e : ℕ} (h : d ≤ e)

/-- **Padded inner sum is seat-invariant** (declaration 1):
`Σⱼ conj(padVec h v j)·padVec h w j = Σᵢ conj(v i)·w i` — the
new modes contribute exactly zero (Brick 3a-1 padding lemmas
cited), so no scaling factor appears. -/
theorem padVec_inner_sum (v w : Fin d → ℂ) :
    (∑ j, (starRingEnd ℂ) (padVec h v j) * padVec h w j)
      = ∑ i, (starRingEnd ℂ) (v i) * w i := by
  rw [← Finset.sum_subset
    (Finset.subset_univ (Finset.image (Fin.castLE h) Finset.univ))
    (fun j _ hj => by
      rw [padVec_eq_zero_of_not_mem h v j hj,
        padVec_eq_zero_of_not_mem h w j hj]
      simp)]
  rw [Finset.sum_image (fun i _ k _ hik =>
    Fin.castLE_injective h hik)]
  apply Finset.sum_congr rfl
  intro i _
  rw [padVec_castLE h v i, padVec_castLE h w i]

/-- **Two-point stabilization** (declaration 2): the vacuum
two-point of the padded field at seat `e` equals the vacuum
two-point at seat `d`, exactly, for every `d ≤ e` (Rung 1 exact
form cited at both seats). -/
theorem finiteField_twoPoint_pad (v w : Fin d → ℂ) :
    ⟪fockVac e, finiteField (padVec h v)
        (finiteField (padVec h w) (fockVac e))⟫_ℂ
      = ⟪fockVac d, finiteField v
          (finiteField w (fockVac d))⟫_ℂ := by
  rw [finiteField_twoPoint, finiteField_twoPoint, padVec_inner_sum h v w]

/-- **Two-point limit along the tower** (declaration 3,
headline): the seat sequence `n ↦` two-point at seat `d + n`
of the padded field is constant, hence converges to the seat-`d`
value with scaling exponent 0 — no rescaling chosen or needed
at fixed support. -/
theorem finiteField_twoPoint_tendsto (v w : Fin d → ℂ) :
    Tendsto (fun n : ℕ =>
        ⟪fockVac (d + n),
          finiteField (padVec (Nat.le_add_right d n) v)
            (finiteField (padVec (Nat.le_add_right d n) w)
              (fockVac (d + n)))⟫_ℂ)
      atTop
      (𝓝 ⟪fockVac d, finiteField v
          (finiteField w (fockVac d))⟫_ℂ) := by
  have hconst : ∀ n : ℕ,
      ⟪fockVac (d + n),
          finiteField (padVec (Nat.le_add_right d n) v)
            (finiteField (padVec (Nat.le_add_right d n) w)
              (fockVac (d + n)))⟫_ℂ
        = ⟪fockVac d, finiteField v
            (finiteField w (fockVac d))⟫_ℂ :=
    fun n => finiteField_twoPoint_pad (Nat.le_add_right d n) v w
  simp only [hconst]
  exact tendsto_const_nhds

/-- **Limit is nondegenerate at fixed support** (declaration 4):
if some component of `v` is nonzero, the diagonal two-point
limit value is nonzero — K-CONT-DEGEN does not fire at this
seat; the unscaled limit is finite and nonzero. -/
theorem finiteField_twoPoint_self_ne_zero (v : Fin d → ℂ)
    (hv : ∃ i, v i ≠ 0) :
    ⟪fockVac d, finiteField v (finiteField v (fockVac d))⟫_ℂ ≠ 0 := by
  rw [finiteField_twoPoint]
  obtain ⟨i, hi⟩ := hv
  have hterm : ∀ j : Fin d,
      (starRingEnd ℂ) (v j) * v j = ((‖v j‖ ^ 2 : ℝ) : ℂ) := by
    intro j
    rw [mul_comm, Complex.mul_conj]
    simp [Complex.normSq_eq_norm_sq, sq]
  simp only [hterm, ← Complex.ofReal_sum]
  apply Complex.ofReal_ne_zero.mpr
  apply ne_of_gt
  apply Finset.sum_pos'
  · intro j _
    positivity
  · exact ⟨i, Finset.mem_univ i, by positivity⟩

/-- **Exact scaling law** (declaration 5): real rescaling of
both smearing vectors scales the two-point by exactly `c²`
(Rung 1 real homogeneity cited). The scaling exponent is 2 in
`c`; exponent 0 in the seat at fixed support (declaration 3)
is the derived, unchosen case `c = 1`. -/
theorem finiteField_twoPoint_real_smul (c : ℝ) (v w : Fin d → ℂ) :
    ⟪fockVac d, finiteField ((c : ℂ) • v)
        (finiteField ((c : ℂ) • w) (fockVac d))⟫_ℂ
      = (c : ℂ) ^ 2
        * ⟪fockVac d, finiteField v
            (finiteField w (fockVac d))⟫_ℂ := by
  rw [finiteField_real_smul, finiteField_real_smul]
  simp only [LinearMap.smul_apply, map_smul, inner_smul_right]
  ring

/-- **Degenerate scaling kill** (declaration 6): any real
scaling sequence `cₙ → 0` forces the scaled two-point to `0` —
a vanishing rescaling cannot manufacture a nonzero limit;
K-CONT-DEGEN fires for every such choice, so scaling choices
are carded, never free (MT-CONT-2 fence). -/
theorem finiteField_twoPoint_scaled_tendsto_zero
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0)) (v w : Fin d → ℂ) :
    Tendsto (fun n : ℕ =>
        ⟪fockVac d, finiteField ((c n : ℂ) • v)
            (finiteField ((c n : ℂ) • w) (fockVac d))⟫_ℂ)
      atTop (𝓝 0) := by
  simp only [finiteField_twoPoint_real_smul]
  have h1 : Tendsto (fun n : ℕ => (c n : ℂ) ^ 2) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp hc
    simpa using this.pow 2
  simpa using h1.mul_const _

/-- **Uniform smearing two-point grows with the seat**
(declaration 7, obstruction input): the seat-dependent uniform
vector `vₑ = (1,…,1)` has diagonal two-point exactly `e`. -/
theorem finiteField_twoPoint_uniform (e : ℕ) :
    ⟪fockVac e, finiteField (fun _ => (1 : ℂ))
        (finiteField (fun _ => (1 : ℂ)) (fockVac e))⟫_ℂ = (e : ℂ) := by
  rw [finiteField_twoPoint]
  simp

/-- **Failed closure: no finite limit for growing support**
(declaration 8, obstruction): the uniform-smearing two-point
sequence has no finite limit — stabilization (declaration 3)
is a fixed-support fact only, and a scaling law for
seat-growing smearing (MT-CONT-2) plus uniform control
(MT-CONT-3) remain genuinely open. -/
theorem finiteField_twoPoint_uniform_no_limit (L : ℂ) :
    ¬ Tendsto (fun e : ℕ =>
        ⟪fockVac e, finiteField (fun _ => (1 : ℂ))
            (finiteField (fun _ => (1 : ℂ)) (fockVac e))⟫_ℂ)
      atTop (𝓝 L) := by
  simp only [finiteField_twoPoint_uniform]
  intro hlim
  have hnorm : Tendsto (fun e : ℕ => ‖(e : ℂ)‖) atTop (𝓝 ‖L‖) :=
    hlim.norm
  simp only [Complex.norm_natCast] at hnorm
  have htop : Tendsto (fun e : ℕ => (e : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  exact not_tendsto_atTop_of_tendsto_nhds hnorm htop

/-- **Ceiling card for Brick 3a-2** (declaration 9, definition,
no theorem): fixed-support two-point stabilization, unscaled
nonzero limit, exact `c²` scaling law, degenerate-scaling kill,
and uniform-support divergence obstruction banked. MT-CONT-1
forcedness, MT-CONT-2 scaling for growing support, MT-CONT-3
uniform control all still open; Rung 3b parked. NOT continuum,
NOT QFT. NO CLAIM; dials 1/4, move 0. -/
def InfiniteModeTwoPointLimitCeiling : Prop := True

end ThetLogos
