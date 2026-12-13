import Mathlib.Tactic
import ThetLogos.ResponseLawProfilePin

/-!
# ThetLogos.ResponseLawBandPin — EV-B2 / MT-EV-5 Brick 3

Queue item 3 (bench-queue-2026-12-11): band extraction + DN-1
registry grading of the Brick 2 profile seat (Bricks 1–2 integrated
at census grade, ledger 260; K-EV5-CONSTSHIFT landed in Brick 1).
Brick 2 survived as non-blind — η-difference `(c₁ − c₂) · field` —
but under its background-alignment fence: the response factors
through the single scalar `(1 + c)` on the background field.

**Brick 3 verdict, at proof rank:** the band this seat prints is
exactly readback. (i) For every readout, the η-difference factors
through the two background rescalings `(1 + c₁)`, `(1 + c₂)` — no
other composition data enters. (ii) At an edge readout the
normalized band (η-difference divided by the background field,
where nonzero) is **exactly `c₁ − c₂`**, the composition input
difference itself: **K-EV5-BAND-READBACK landed**. A derived
number cannot be the input handed back; this seat therefore
prints no MT-EV-1 instance and no EV-B2 comparison band.
(iii) The seat is inhabited, not vacuous: at the concrete
two-site seat below the background field is exactly `1/2` and
the η-difference is exactly `(c₁ − c₂)/2` — the `1/2` is chosen
seat data (background `![0, 1]`, unit weights), disclosed, not a
derived constant.

**DN-1 grading (registry vocabulary, `ForcingRegistryPin`):**
empirical grade **(c) `noMeasurableCounterpart`** — no experiment
measures this seat's normalized band, and by (ii) there is
nothing to measure beyond the inputs. Ancestry: the band's cone
contains the chosen composition inputs `c₁, c₂`, the background,
and the readout; it is not `inputFree`. MT-EV-5 remains OPEN,
narrowed a third time: what is still missing is a derived
profile direction independent of `meanSub background`, or a
non-Poisson channel — neither is priced by this brick, and
Brick 4's comparison protocol stays statement-only until such a
seat exists. Duplicate check 2026-12-12: no in-tree band /
normalized-band extraction over the profile seat; OG composition
factorization is a different seat, cited nowhere here.

Grade: T1 band/readback over T5 vocabulary · NO CLAIM ·
DIAL-INELIGIBLE · dials 1/4, move 0. −1/|V| is NOT G; the band
below is a degeneracy verdict, NOT a prediction.
-/

namespace ThetLogos

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Profile η-difference** (decl 1): Brick 2's profile response
difference between two compositions — the quantity a band
extraction would judge. -/
noncomputable def ResponseLawPoissonSeat.profileEtaDiff
    (S : ResponseLawPoissonSeat V) (c₁ c₂ : ℝ) : ℝ :=
  S.profileResponse c₁ - S.profileResponse c₂

/-- **Band factorization** (decl 2, T1): for every readout, the
η-difference is the readout of the two background-field
rescalings and nothing else — composition enters the band only
through the scalars `(1 + c₁)`, `(1 + c₂)`. Cites Brick 2's
`profileResponse_factors`, never re-proved. -/
theorem ResponseLawPoissonSeat.profileEtaDiff_factors
    (S : ResponseLawPoissonSeat V) (c₁ c₂ : ℝ) :
    S.profileEtaDiff c₁ c₂
      = S.readout (fun i j => (1 + c₁)
            * poissonField S.w S.hw S.hw0 S.hpos S.background i j)
        - S.readout (fun i j => (1 + c₂)
            * poissonField S.w S.hw S.hw0 S.hpos S.background i j) := by
  unfold ResponseLawPoissonSeat.profileEtaDiff
  rw [S.profileResponse_factors c₁, S.profileResponse_factors c₂]

/-- **Edge band, exact** (decl 3, T1): at an edge-evaluation
readout the η-difference is exactly `(c₁ − c₂)` times the
background field at that edge — no remainder term, no other
seat data. -/
theorem ResponseLawPoissonSeat.profileEtaDiff_edge
    (S : ResponseLawPoissonSeat V) (i j : V)
    (hread : S.readout = fun F => F i j) (c₁ c₂ : ℝ) :
    S.profileEtaDiff c₁ c₂
      = (c₁ - c₂)
        * poissonField S.w S.hw S.hw0 S.hpos S.background i j := by
  unfold ResponseLawPoissonSeat.profileEtaDiff
  rw [S.profileResponse_factors c₁, S.profileResponse_factors c₂, hread]
  simp only []
  ring

/-- **Normalized band** (decl 4): the edge η-difference divided
by the background field — the dimensionless quantity an EV-B2
comparison would print. -/
noncomputable def ResponseLawPoissonSeat.normalizedProfileBand
    (S : ResponseLawPoissonSeat V) (i j : V) (c₁ c₂ : ℝ) : ℝ :=
  S.profileEtaDiff c₁ c₂
    / poissonField S.w S.hw S.hw0 S.hpos S.background i j

/-- **K-EV5-BAND-READBACK, landed** (decl 5, T1): wherever the
background field is nonzero, the normalized band is exactly
`c₁ − c₂` — the composition input difference handed back
unchanged. This seat prints no derived number, is not an
MT-EV-1 instance, and supplies no EV-B2 comparison band. -/
theorem ResponseLawPoissonSeat.normalizedProfileBand_eq_sub
    (S : ResponseLawPoissonSeat V) (i j : V)
    (hread : S.readout = fun F => F i j)
    (hfield : poissonField S.w S.hw S.hw0 S.hpos S.background i j ≠ 0)
    (c₁ c₂ : ℝ) :
    S.normalizedProfileBand i j c₁ c₂ = c₁ - c₂ := by
  unfold ResponseLawPoissonSeat.normalizedProfileBand
  rw [S.profileEtaDiff_edge i j hread c₁ c₂]
  field_simp

/-- **Band zero locus** (decl 6, T1): at an edge readout the
η-difference vanishes exactly when the compositions agree or
the background field at that edge is zero — the band sees
nothing else. -/
theorem ResponseLawPoissonSeat.profileEtaDiff_edge_eq_zero_iff
    (S : ResponseLawPoissonSeat V) (i j : V)
    (hread : S.readout = fun F => F i j) (c₁ c₂ : ℝ) :
    S.profileEtaDiff c₁ c₂ = 0
      ↔ c₁ = c₂
        ∨ poissonField S.w S.hw S.hw0 S.hpos S.background i j = 0 := by
  rw [S.profileEtaDiff_edge i j hread c₁ c₂, mul_eq_zero, sub_eq_zero]

/-- **Band width bound** (decl 7, T1): compositions within `δ`
of each other print an edge band of width at most
`δ · |field|` — the extracted band is controlled entirely by
the input spread and the background, with no seat-derived
scale. -/
theorem ResponseLawPoissonSeat.profileEtaDiff_edge_abs_le
    (S : ResponseLawPoissonSeat V) (i j : V)
    (hread : S.readout = fun F => F i j) {c₁ c₂ δ : ℝ}
    (hδ : |c₁ - c₂| ≤ δ) :
    |S.profileEtaDiff c₁ c₂|
      ≤ δ * |poissonField S.w S.hw S.hw0 S.hpos S.background i j| := by
  rw [S.profileEtaDiff_edge i j hread c₁ c₂, abs_mul]
  exact mul_le_mul_of_nonneg_right hδ (abs_nonneg _)

/-- **Concrete two-site seat** (decl 8, inhabitation): unit
off-diagonal weights, background `![0, 1]`, edge readout at
`(0, 1)`. All values are chosen seat data, disclosed as such —
this seat witnesses non-vacuity, it derives no constant. -/
noncomputable def profileBandSeat : ResponseLawPoissonSeat (Fin 2) where
  w := fun i j => if i = j then 0 else 1
  hw := by
    intro i j
    by_cases h : i = j <;> simp [h, eq_comm]
  hw0 := by
    intro i j
    by_cases h : i = j <;> simp [h]
  hpos := by
    intro i j h
    simp [h]
  background := ![0, 1]
  readout := fun F => F 0 1

/-- **Concrete background field** (decl 9, T1): at the two-site
seat the background field at `(0, 1)` is exactly `1/2`, read off
the Poisson equation `laplacianOp φ = meanSub ![0, 1]` at site
`0`. The `1/2` is arithmetic on chosen seat data. -/
theorem profileBandSeat_field :
    poissonField profileBandSeat.w profileBandSeat.hw
        profileBandSeat.hw0 profileBandSeat.hpos
        profileBandSeat.background 0 1
      = 1 / 2 := by
  have hw00 : profileBandSeat.w 0 0 = 0 := rfl
  have hw01 : profileBandSeat.w 0 1 = 1 := rfl
  have hmean : meanSub profileBandSeat.background 0 = -1 / 2 := by
    show meanSub ![0, 1] 0 = -1 / 2
    simp only [meanSub, meanVal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fintype.card_fin]
    norm_num
  have hlap := congrFun
    (laplacianOp_poissonPotential profileBandSeat.w profileBandSeat.hw
      profileBandSeat.hw0 profileBandSeat.hpos
      profileBandSeat.background) 0
  rw [hmean] at hlap
  simp only [laplacianOp, Fin.sum_univ_two, hw00, hw01] at hlap
  unfold poissonField dropVec
  linarith

/-- **Concrete band** (decl 10, T1): at the inhabited seat the
η-difference is exactly `(c₁ − c₂)/2` and the normalized band
is exactly `c₁ − c₂` — non-blind, and pure readback, in one
statement. DN-1 grade (c); not MT-EV-1; MT-EV-5 stays OPEN. -/
theorem profileBandSeat_etaDiff (c₁ c₂ : ℝ) :
    profileBandSeat.profileEtaDiff c₁ c₂ = (c₁ - c₂) / 2
      ∧ profileBandSeat.normalizedProfileBand 0 1 c₁ c₂ = c₁ - c₂ := by
  constructor
  · rw [profileBandSeat.profileEtaDiff_edge 0 1 rfl c₁ c₂,
      profileBandSeat_field]
    ring
  · exact profileBandSeat.normalizedProfileBand_eq_sub 0 1 rfl
      (by rw [profileBandSeat_field]; norm_num) c₁ c₂

end ThetLogos
