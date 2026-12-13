import Mathlib.Tactic
import ThetLogos.ResponseLawBandPin

/-!
# ThetLogos.ResponseLawNonPoissonSeatPin — EV-B2 / MT-EV-5 Brick 4

Banked lane-grade; census unmoved 17,089/886, ledger 263.
NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0. −1/|V| is NOT G.

**Brick 3 readback kill, cited:** in `ResponseLawBandPin` the
Poisson/profile seat's normalized band is exactly `c₁ − c₂`
(`ResponseLawPoissonSeat.normalizedProfileBand_eq_sub`) —
K-EV5-BAND-READBACK: the composition input difference handed
back unchanged, printing no derived number. Brick 3 named the
missing object: a profile direction independent of
`meanSub background`, or a non-Poisson channel.

**Brick 4 (this file):** the formal non-Poisson seat shape.
Composition response field
`(1 + c) • backgroundField + c^2 • direction`, where
`direction` is retained seat data carrying the independence
hypothesis `IndependentDirection` (not a scalar multiple of
`backgroundField`), with edge values disclosed wherever a
number is printed. Results: (i) η-difference is exactly
`(c₁ − c₂) · backgroundEdge + (c₁^2 − c₂^2) · directionEdge`;
(ii) normalized band (η-difference over background edge, where
nonzero) is exactly
`(c₁ − c₂) + (c₁^2 − c₂^2) · (directionEdge / backgroundEdge)`;
(iii) hence NOT pure readback when `directionEdge ≠ 0`,
`c₁ + c₂ ≠ 0`, and `c₁ ≠ c₂` (the last is necessary: at
`c₁ = c₂` both sides are `0`); (iv) inhabited concrete example
with exact numbers: background edge `1/2`, direction edge `1`,
`c₁ = 2`, `c₂ = 1` prints normalized band `7`, not the
readback `1`; (v) Poisson boundary case `direction = 0`
recovers Brick 3's readback `c₁ − c₂` exactly — note
`direction = 0` violates `IndependentDirection`
(`0 = 0 • backgroundField`), so the Poisson seat is the
boundary of this formula, outside the independent seat.

**Honest fences:** `direction` is CHOSEN seat data, NOT
derived, and the `c^2` coupling is chosen vocabulary on its
face. MT-EV-5 is narrowed, NOT closed: derivation of the
direction from base-set data is the open missing term.
DN-1 grade (c) `noMeasurableCounterpart`; no MT-EV-1
instance; no prediction; the `7` above is arithmetic on
disclosed chosen seat data, not a derived constant.
Duplicate check 2026-12-12: no in-tree non-Poisson response
seat, `backgroundField`, or `IndependentDirection`; Bricks
1–3 are the Poisson seat this brick extends, cited, not
re-proved.
-/

namespace ThetLogos

variable {V : Type*}

/-- **Non-Poisson response seat** (decl 1, vocabulary): a
background field and a retained direction field on the finite
seat's edges. Both are seat data; `direction` is chosen, not
derived — see the fences in the header. -/
structure ResponseLawNonPoissonSeat (V : Type*) where
  backgroundField : V → V → ℝ
  direction : V → V → ℝ

/-- **Independence hypothesis** (decl 2): the direction is not
a scalar multiple of the background field — the hypothesis
Brick 3's readback kill showed the Poisson seat cannot meet
with a derived direction. Assumed here, never derived. -/
def ResponseLawNonPoissonSeat.IndependentDirection
    (S : ResponseLawNonPoissonSeat V) : Prop :=
  ∀ a : ℝ, S.direction ≠ a • S.backgroundField

/-- **Composition response field** (decl 3): background
rescaled by `(1 + c)` plus the direction coupled at `c^2` —
the non-Poisson channel shape. The `c^2` coupling is chosen
vocabulary, disclosed. -/
noncomputable def ResponseLawNonPoissonSeat.responseField
    (S : ResponseLawNonPoissonSeat V) (c : ℝ) : V → V → ℝ :=
  (1 + c) • S.backgroundField + c ^ 2 • S.direction

/-- **η-difference at an edge** (decl 4): response difference
between two compositions at edge `(i, j)` — the quantity a
band extraction would judge. -/
noncomputable def ResponseLawNonPoissonSeat.etaDiff
    (S : ResponseLawNonPoissonSeat V) (i j : V) (c₁ c₂ : ℝ) : ℝ :=
  S.responseField c₁ i j - S.responseField c₂ i j

/-- **Normalized band at an edge** (decl 5): the η-difference
divided by the background field at that edge — the
dimensionless quantity an EV-B2 comparison would print, in
Brick 3's normalization. -/
noncomputable def ResponseLawNonPoissonSeat.normalizedBand
    (S : ResponseLawNonPoissonSeat V) (i j : V) (c₁ c₂ : ℝ) : ℝ :=
  S.etaDiff i j c₁ c₂ / S.backgroundField i j

/-- **η-difference, exact** (decl 6, T1): a background term
`(c₁ − c₂) · backgroundEdge` plus a direction term
`(c₁^2 − c₂^2) · directionEdge` — no remainder, no other seat
data. -/
theorem ResponseLawNonPoissonSeat.etaDiff_eq
    (S : ResponseLawNonPoissonSeat V) (i j : V) (c₁ c₂ : ℝ) :
    S.etaDiff i j c₁ c₂
      = (c₁ - c₂) * S.backgroundField i j
        + (c₁ ^ 2 - c₂ ^ 2) * S.direction i j := by
  simp only [ResponseLawNonPoissonSeat.etaDiff,
    ResponseLawNonPoissonSeat.responseField, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- **Normalized band, exact** (decl 7, T1): wherever the
background edge is nonzero, the normalized band is the
readback term `c₁ − c₂` plus the direction correction
`(c₁^2 − c₂^2) · (directionEdge / backgroundEdge)`. -/
theorem ResponseLawNonPoissonSeat.normalizedBand_eq
    (S : ResponseLawNonPoissonSeat V) (i j : V)
    (hbg : S.backgroundField i j ≠ 0) (c₁ c₂ : ℝ) :
    S.normalizedBand i j c₁ c₂
      = (c₁ - c₂)
        + (c₁ ^ 2 - c₂ ^ 2)
          * (S.direction i j / S.backgroundField i j) := by
  unfold ResponseLawNonPoissonSeat.normalizedBand
  rw [S.etaDiff_eq i j c₁ c₂]
  field_simp

/-- **Not pure readback** (decl 8, T1): when the direction
edge is nonzero, `c₁ + c₂ ≠ 0`, and `c₁ ≠ c₂`, the normalized
band differs from Brick 3's readback value `c₁ − c₂` — the
correction `(c₁ − c₂)(c₁ + c₂) · (directionEdge /
backgroundEdge)` is nonzero. This escapes the readback kill
in form only: the direction is chosen seat data, so this is
not an MT-EV-1 instance and not a prediction. -/
theorem ResponseLawNonPoissonSeat.normalizedBand_ne_sub
    (S : ResponseLawNonPoissonSeat V) (i j : V)
    (hbg : S.backgroundField i j ≠ 0)
    (hdir : S.direction i j ≠ 0)
    {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) (hsum : c₁ + c₂ ≠ 0) :
    S.normalizedBand i j c₁ c₂ ≠ c₁ - c₂ := by
  rw [S.normalizedBand_eq i j hbg c₁ c₂]
  intro h
  have hcorr : (c₁ ^ 2 - c₂ ^ 2)
      * (S.direction i j / S.backgroundField i j) = 0 := by
    linarith
  have hfactor : c₁ ^ 2 - c₂ ^ 2 = (c₁ - c₂) * (c₁ + c₂) := by ring
  rw [hfactor] at hcorr
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hc) hsum)
    (div_ne_zero hdir hbg) hcorr

/-- **Poisson boundary recovers readback** (decl 9, T1): at
`direction = 0` the normalized band is exactly `c₁ − c₂`,
agreeing with Brick 3's
`ResponseLawPoissonSeat.normalizedProfileBand_eq_sub` at any
Poisson seat with edge readout and nonzero background field.
`direction = 0` violates `IndependentDirection`, so this is
the boundary of the formula, not an independent seat. -/
theorem ResponseLawNonPoissonSeat.normalizedBand_direction_zero
    [Fintype V] [DecidableEq V]
    (S : ResponseLawNonPoissonSeat V) (i j : V)
    (hdir : S.direction = 0)
    (hbg : S.backgroundField i j ≠ 0) (c₁ c₂ : ℝ) :
    S.normalizedBand i j c₁ c₂ = c₁ - c₂
      ∧ ∀ (S₀ : ResponseLawPoissonSeat V),
          S₀.readout = (fun F => F i j)
          → poissonField S₀.w S₀.hw S₀.hw0 S₀.hpos
              S₀.background i j ≠ 0
          → S.normalizedBand i j c₁ c₂
            = S₀.normalizedProfileBand i j c₁ c₂ := by
  have hband : S.normalizedBand i j c₁ c₂ = c₁ - c₂ := by
    rw [S.normalizedBand_eq i j hbg c₁ c₂, hdir]
    simp
  refine ⟨hband, fun S₀ hread hfield => ?_⟩
  rw [hband, S₀.normalizedProfileBand_eq_sub i j hread hfield c₁ c₂]

/-- **Concrete inhabited example** (decl 10): a two-site seat
with disclosed chosen data — background edge `1/2` at
`(0, 1)` (zero on the diagonal), constant direction `1` —
satisfying `IndependentDirection`, whose normalized band at
`c₁ = 2`, `c₂ = 1` is exactly `7`, not the readback `1`;
η-difference exactly `7/2`. Arithmetic on chosen seat data:
DN-1 grade (c), not MT-EV-1, MT-EV-5 stays OPEN. -/
theorem exists_nonPoissonSeat_band_seven :
    ∃ S : ResponseLawNonPoissonSeat (Fin 2),
      S.IndependentDirection
        ∧ S.backgroundField 0 1 = 1 / 2
        ∧ S.direction 0 1 = 1
        ∧ S.etaDiff 0 1 2 1 = 7 / 2
        ∧ S.normalizedBand 0 1 2 1 = 7
        ∧ S.normalizedBand 0 1 2 1 ≠ 2 - 1 := by
  refine ⟨⟨fun i j => if i = j then 0 else 1 / 2,
    fun _ _ => 1⟩, ?_, by norm_num, rfl, ?_, ?_, ?_⟩
  · intro a h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00
  · rw [ResponseLawNonPoissonSeat.etaDiff_eq]
    norm_num
  · rw [ResponseLawNonPoissonSeat.normalizedBand_eq _ 0 1
      (by norm_num) 2 1]
    norm_num
  · rw [ResponseLawNonPoissonSeat.normalizedBand_eq _ 0 1
      (by norm_num) 2 1]
    norm_num

end ThetLogos
