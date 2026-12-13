import Mathlib.Tactic
import ThetLogos.ThermalizationBridgePin
import ThetLogos.KMSBridge
import ThetLogos.FiniteFieldPin

/-!
# ThetLogos.DiracGibbsBridgePin — BR-3 Dirac–Gibbs + Heisenberg clause test

BR-3 Dirac–Gibbs thermal bridge with the Heisenberg-uncertainty
clause test folded in, banked lane-grade 2026-12-12.
Scope: `thermal-bridges-program-2026-12-12.md` (BR-3),
`scope-bridge-lineup-completeness-2026-12-12.md` (fold-in:
Robertson clause inside BR-3, standalone only if it carries
content beyond Cauchy–Schwarz rename).
Depends on BR-0 (template, banked `fcd531f6e`), BR-T
(thermalization, banked `7b37b7c92`), BR-1 (`45c410304`),
BR-C (`daa51c997`), BR-2 (`4c8ff1266`) as program context.
**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0.
Census unmoved at bank (16,989/871, ledger 262, fence
3580/3580).**

Governing ruling: **no theorem inherits more certainty than
its primitives warrant.** Conditions retained on the face;
failed closure recorded; no primitive proved from itself.

## Duplicate check (firsthand, tree grep 2026-12-12)

`DiracGibbs`, `diracThermal`, and Robertson/uncertainty
content names have zero hits in-tree (every "uncertainty"
hit is measured-clock tolerance). Standing piers cited,
never re-proved:

- Finite Dirac seat: `smDirac` + `smDirac_grading_odd` /
  `smDirac_self_adjoint` (MartinettiRep) — the 32-dim SM
  Dirac is grading-odd and self-adjoint there; this brick
  works at the minimal 2-dim chiral seat `D = !![0,m;m,0]`,
  `Γ = !![1,0;0,-1]`, and does NOT re-derive or identify
  with `smDirac` (no Yukawa data, no SM claim).
- Rung 1 `ψ = a† + a`: `FiniteFieldPin.finiteField`,
  `finiteField_anticomm` (CAR) cited in decl 6.
- Rung 2 Heisenberg dynamics: `SchrodingerDynamics`
  (`heisenbergEvol`, `picture_equiv` family, ledgers
  258–259) cited by name only — the modular↔Dirac-time
  identification is a retained hypothesis in decl 7, never
  proved here (MT-DIRAC-TH open).
- KMS/modular: `KMSBridge.gibbs_kms` (finite Gibbs state
  `exp(-βK)/Z` satisfies KMS at its own `β`), cited decl 7.
- BR-0/BR-T: residual antitone, per-step `σ ≥ 0` from
  cited DPI, heat-bath mixture card, primitivity,
  cited in decl 8, never restated as new.
- `ModularVariance.gibbsProb` / `gibbsVar_nonneg` /
  `varEnergy_pos_iff`, cited decls 5, 9.

## What is proved (finite seat)

Seat: `Fin 2`, mass parameter `m : ℝ` (bare, no value),
finite Dirac operator `D(m) = !![0, m; m, 0]`, chirality
`Γ = !![1, 0; 0, -1]`, eigen-energies `E = ![m, -m]`,
Gibbs weight `w* = gibbsProb E β ∝ exp(-β·E)`, operator
Gibbs state `ρ = gibbsState (D m) β = exp(-β·D)/Z`
(KMSBridge definition).

1. **Chirality does work** (decl 2): `Γ² = 1`,
   `Γ·D + D·Γ = 0` (grading-odd, as `smDirac` is at its
   seat), `D² = m² • 1`, `D` self-adjoint. Chirality
   anticommutation is what forces the symmetric spectrum
   `±m` read in decls 3–5; without it this would be a
   generic two-level Gibbs template (rename kill, below).
2. **Ratio law + ordering** (decl 5): `w* 1 / w* 0 =
   exp(2βm)` — the exponent is the chirality-paired gap
   `2m`, not a generic level difference; at `β > 0`,
   `m > 0`, the negative-energy (chirality-partner) seat
   is strictly heavier, `w* 0 < w* 1`.
3. **CAR does work** (decl 6): Rung-1 field at one mode,
   `ψ = finiteField (fun _ : Fin 1 => 1)`, satisfies
   `ψ * ψ = 1` from cited `finiteField_anticomm` — the
   Clifford relation `γ² = 1` at the field seat, parallel
   to `D² = m² • 1` at the operator seat. CAR is spent,
   not decorative.
4. **KMS, identification conditional** (decl 7): the
   finite Gibbs state of `H_D = D m` satisfies
   `KMSCondition ρ (D m) β` (cited `gibbs_kms`), and ANY
   flow `σ` identified with the modular flow
   `modularFlowImag (D m) · β` (hypothesis retained)
   inherits the KMS identity. The identification of
   modular parameter with Dirac/Heisenberg time is NOT
   proved — MT-DIRAC-TH (`β`↔modular dictionary) remains
   open; Rung-2 `heisenbergEvol` is cited, not welded.
5. **Channel card, `σ ≥ 0`** (decl 8): BR-T heat-bath
   mixture at `w*` is stochastic, detailed-balanced,
   fixes `w*`, primitive `ε = α`, contracts `L¹` by
   `1 - α`, iterates converge to `w*` with unique fixed
   probability weight, residual antitone, per-step
   production `σ n ≥ 0` (BR-0/DPI cited).
6. **Heisenberg clause test — OBSTRUCTION / failed
   closure** (decl 9): for the natural Dirac pair
   `(Γ, D)`, the thermal commutator expectation vanishes
   identically, `Tr(ρ·(Γ·D - D·Γ)) = 0` at every `β, m`
   (ρ symmetric since `D` is, commutator antisymmetric —
   chirality symmetry kills the Robertson right-hand
   side), while thermal variances are strictly positive
   at `m ≠ 0`. So the Robertson inequality at this seat
   reads `0 ≤ Var·Var`: content-free beyond variance
   non-negativity (Cauchy–Schwarz rename). **Verdict:
   no standalone Heisenberg-uncertainty brick is earned
   at the Dirac–Gibbs seat; the clause is recorded as an
   obstruction, exactly the fold-in test's negative
   branch.** A nonzero Robertson bound would need a pair
   whose commutator has nonzero Gibbs expectation —
   not supplied by `(Γ, D)`, and not constructed here.

## Kills / fences, on the face

- **K-BR3-RENAME**: generic Gibbs/channel clauses (decl 8
  residual/`σ`/convergence parts) are BR-0/BR-T citations,
  not sold as Dirac content. The claimed joint is decls
  2 + 5 + 6 + 7 + 9: chirality-odd `D` with `D² = m²`,
  paired-gap ratio `exp(2βm)`, CAR Clifford square,
  KMS at `H_D` with conditional identification, and the
  Robertson obstruction. If chirality/CAR did no work
  this kill would fire; decls 2, 6, 9 are where they work.
- **K-BR3-CHOSEN**: `m`, `β`, `α`, `w` are seat data.
  No mass value, no `ℏ`/`c` value, no transition rate or
  timescale is derived or claimed. `m` is a bare real
  parameter, never a measured fermion mass.
- **K-BR3-CONTINUUM**: finite `Fin 2` seat only.
  Continuum Dirac is Rung 3b PARK/FRONTIER and is NOT
  discharged, implied, or approached here; no QFT, no
  Wightman, no operator-valued distribution, Rung 3a
  neither required nor implied. Dial 3 unmoved.
- **K-BR3-MODULAR**: no `β`↔time, `β`↔modular-parameter
  identification is proved (MT-DIRAC-TH open); decl 7's
  identification is a retained hypothesis on the face.
- **K-BR3-UNCERTAINTY**: no Heisenberg uncertainty
  principle is claimed. Decl 9 proves the natural pair's
  Robertson bound is vacuous at this seat; stating
  `ΔΓ·ΔD ≥ ½|⟨[Γ,D]⟩|` as content would be the
  Cauchy–Schwarz rename the fold-in test was priced to
  catch.
- `σ` is entropy *production* (Second-Law Layer Ruling),
  never a synonym; convergence is `L¹` under BR-T
  minorization only.
-/

namespace ThetLogos

/-- **Finite Dirac operator** (declaration 1, definition):
`D(m) = !![0, m; m, 0]` on `Fin 2`, `m : ℝ` a bare mass
parameter (no value, K-BR3-CHOSEN). Minimal chiral seat;
not `smDirac`, no SM/Yukawa identification. -/
def diracOp (m : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (m : ℂ); (m : ℂ), 0]

/-- **Chirality card** (declaration 2): with
`Γ = !![1, 0; 0, -1]`, `Γ² = 1`, `Γ·D + D·Γ = 0`
(grading-odd — chirality anticommutes with `D`, the
relation that forces the symmetric spectrum `±m`),
`D² = m² • 1`, and `D` is self-adjoint. This is where
chirality does work (K-BR3-RENAME): a generic two-level
Hamiltonian carries none of these. -/
theorem dirac_chirality_card (m : ℝ) :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)
        * !![1, 0; 0, -1] = 1 ∧
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) * diracOp m
        + diracOp m * !![1, 0; 0, -1] = 0 ∧
    diracOp m * diracOp m = ((m : ℂ) ^ 2) • 1 ∧
    (diracOp m).conjTranspose = diracOp m := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [diracOp, Matrix.mul_apply, Fin.sum_univ_two] <;>
        ring

/-- **Dirac eigen-energies** (declaration 3, definition):
`E = ![m, -m]` — the chirality-paired spectrum forced by
decl 2 (`D² = m² • 1`, grading-odd). Seat data read off
the operator, not a chosen ladder. -/
def diracEnergy (m : ℝ) : Fin 2 → ℝ := ![m, -m]

/-- **Dirac Gibbs weight** (declaration 4, definition):
`w* = gibbsProb (diracEnergy m) β ∝ exp(-β·E)` over the
two chirality-partner seats. A definition; content is
decls 5–9. -/
noncomputable def diracGibbsWeight (m β : ℝ) : Fin 2 → ℝ :=
  ModularVariance.gibbsProb (diracEnergy m) β

/-- **Paired-gap ratio law + ordering** (declaration 5):
`w* 1 / w* 0 = exp(2βm)` — exponent the chirality-paired
gap `2m` (decl 2's symmetric spectrum spent), and at
`β > 0`, `m > 0` the negative-energy partner seat is
strictly heavier: `w* 0 < w* 1`. -/
theorem diracGibbs_ratio_order (m β : ℝ) :
    diracGibbsWeight m β 1 / diracGibbsWeight m β 0
        = Real.exp (2 * β * m) ∧
    (0 < β → 0 < m →
      diracGibbsWeight m β 0 < diracGibbsWeight m β 1) := by
  have hZ : ModularVariance.partSum ![m, -m] β ≠ 0 :=
    ModularVariance.partSum_ne_zero _ _
  constructor
  · unfold diracGibbsWeight ModularVariance.gibbsProb diracEnergy
    simp only [Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_zero]
    rw [div_div_div_cancel_right₀ hZ, ← Real.exp_sub]
    congr 1
    ring
  · intro hβ hm
    unfold diracGibbsWeight ModularVariance.gibbsProb diracEnergy
    simp only [Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_zero]
    apply div_lt_div_of_pos_right _
      (ModularVariance.partSum_pos _ _)
    apply Real.exp_lt_exp.mpr
    have : β * (-m) < β * m := by
      apply mul_lt_mul_of_pos_left _ hβ
      linarith
    linarith

/-- **CAR Clifford square** (declaration 6): the Rung-1
field `ψ = finiteField (fun _ : Fin 1 => 1)` (`ψ = a† + a`,
`FiniteFieldPin` cited) satisfies `ψ * ψ = 1`, from cited
`finiteField_anticomm` — the Clifford relation at the
field seat, parallel to `D² = m² • 1` (decl 2). CAR spent,
not decorative (K-BR3-RENAME). Finite modes only; no
continuum field (K-BR3-CONTINUUM). -/
theorem dirac_car_field_sq :
    finiteField (fun _ : Fin 1 => (1 : ℂ))
        * finiteField (fun _ : Fin 1 => (1 : ℂ)) = 1 := by
  have h := finiteField_anticomm (d := 1)
    (fun _ : Fin 1 => (1 : ℂ)) (fun _ : Fin 1 => (1 : ℂ))
  simp only [Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton] at h
  norm_num at h
  -- h : ψ * ψ + ψ * ψ = 2 • 1
  have h2 : (2 : ℂ) • (finiteField (fun _ : Fin 1 => (1 : ℂ))
        * finiteField (fun _ : Fin 1 => (1 : ℂ)))
      = (2 : ℂ) • (1 : Module.End ℂ (FermionicFock 1)) := by
    rw [two_smul]
    convert h using 1
  exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h2

/-- **KMS at `H_D`, identification conditional**
(declaration 7): the finite Gibbs state
`ρ = gibbsState (diracOp m) β = exp(-β·D)/Z` satisfies
`KMSCondition ρ (diracOp m) β` (cited `gibbs_kms`), and
any flow `σ` IDENTIFIED with the modular flow
`modularFlowImag (diracOp m) · β` — hypothesis retained
on the face — inherits the KMS identity
`Tr(ρ·A·σ B) = Tr(ρ·B·A)`. The identification of modular
parameter with Dirac/Heisenberg time (Rung-2
`heisenbergEvol`, cited by name) is NOT proved:
MT-DIRAC-TH remains open (K-BR3-MODULAR). -/
theorem dirac_kms_conditional (m β : ℝ) :
    KMSCondition (gibbsState (diracOp m) β) (diracOp m) β ∧
    ∀ σ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ B, σ B = modularFlowImag (diracOp m) B β) →
      ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
        Matrix.trace (gibbsState (diracOp m) β * A * σ B)
          = Matrix.trace (gibbsState (diracOp m) β * B * A) := by
  refine ⟨gibbs_kms _ _, fun σ hσ A B => ?_⟩
  rw [hσ B]
  exact gibbs_kms (diracOp m) β A B

/-- **Heat-bath instance at the Dirac seat**
(declaration 8): BR-T's resampling mixture
`heatBathChannel α w*`, `0 < α < 1` chosen
(K-BR3-CHOSEN), is stochastic, detailed-balanced w.r.t.
`w*`, fixes `w*`, primitive with `ε = α`, contracts `L¹`
by `1 - α`, iterates converge in `L¹` to `w*` from every
probability `w` with unique fixed probability weight
(BR-T cited), residual antitone and per-step production
`σ n ≥ 0` (BR-0 / ledger-262 DPI cited). `L¹` only; no
dynamics of `D` itself is claimed. -/
theorem diracHeatBath_card {m β α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    {w : Fin 2 → ℝ} (hw : IsProbWeight w) :
    IsStochasticChannel
        (heatBathChannel α (diracGibbsWeight m β)) ∧
    DetailedBalance
        (heatBathChannel α (diracGibbsWeight m β))
        (diracGibbsWeight m β) ∧
    channelApply
        (heatBathChannel α (diracGibbsWeight m β))
        (diracGibbsWeight m β)
      = diracGibbsWeight m β ∧
    IsPrimitiveChannel
        (heatBathChannel α (diracGibbsWeight m β))
        (diracGibbsWeight m β) ∧
    (∑ j, |channelApply
          (heatBathChannel α (diracGibbsWeight m β)) w j
        - diracGibbsWeight m β j|)
      ≤ (1 - α) * ∑ i, |w i - diracGibbsWeight m β i| ∧
    Filter.Tendsto
      (fun n : ℕ => ∑ j,
        |((channelApply
            (heatBathChannel α (diracGibbsWeight m β)))^[n] w) j
          - diracGibbsWeight m β j|)
      Filter.atTop (nhds 0) ∧
    (∀ u : Fin 2 → ℝ, IsProbWeight u →
      channelApply (heatBathChannel α (diracGibbsWeight m β)) u
        = u → u = diracGibbsWeight m β) ∧
    Antitone (residualInfo
      (heatBathChannel α (diracGibbsWeight m β))
      (diracEnergy m) β w) ∧
    ∀ n : ℕ, 0 ≤ infoLayer
      (heatBathChannel α (diracGibbsWeight m β))
      (diracEnergy m) β w n := by
  have hv : IsProbWeight (diracGibbsWeight m β) :=
    ⟨fun i => (ModularVariance.gibbsProb_pos _ _ i).le,
      ModularVariance.sum_gibbsProb _ _⟩
  obtain ⟨hstoch, hDB, hfix, hprim, hcontract⟩ :=
    heatBathChannel_card hα0 hα1 hv
  obtain ⟨-, -, -, -, hconv, huniq⟩ :=
    primitive_iterates_converge hstoch hv hw hDB hprim
  have hfix' : channelApply
        (heatBathChannel α (diracGibbsWeight m β))
        (ModularVariance.gibbsProb (diracEnergy m) β)
      = ModularVariance.gibbsProb (diracEnergy m) β := hfix
  exact ⟨hstoch, hDB, hfix, hprim, hcontract w hw, hconv,
    huniq, thermalTemporal_residual_antitone hstoch hw hfix',
    fun n => infoLayer_nonneg hstoch hw hfix' n⟩

/-- **Heisenberg clause test — obstruction / failed
closure** (declaration 9): for the natural Dirac pair
`(Γ, D)`, `Γ = !![1,0;0,-1]`, the thermal commutator
expectation vanishes identically at every `β, m`:
`Tr(ρ·(Γ·D - D·Γ)) = 0` with `ρ = gibbsState (diracOp m) β`
(`ρ` symmetric since `D` is and `exp` preserves transpose;
the commutator is antisymmetric — chirality symmetry
kills the Robertson right-hand side). Hence the Robertson
bound at this seat is `(1/4)·|⟨[Γ,D]⟩|² = 0 ≤ Var·Var`,
while at `m ≠ 0` the thermal energy variance is strictly
positive (cited `varEnergy_pos_iff`) — the inequality is
vacuous, content-free beyond variance non-negativity
(cited `gibbsVar_nonneg`), i.e. Cauchy–Schwarz rename.
**No standalone Heisenberg-uncertainty brick is earned
here; no uncertainty principle is claimed**
(K-BR3-UNCERTAINTY). -/
theorem dirac_robertson_clause_obstruction (m β : ℝ) :
    Matrix.trace (gibbsState (diracOp m) β
        * ((!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)
            * diracOp m
          - diracOp m * !![1, 0; 0, -1])) = 0 ∧
    (1 / 4 : ℝ) * ‖Matrix.trace (gibbsState (diracOp m) β
        * ((!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)
            * diracOp m
          - diracOp m * !![1, 0; 0, -1]))‖ ^ 2
      ≤ ModularVariance.gibbsVar (diracEnergy m) β
          (diracEnergy m)
        * ModularVariance.gibbsVar (diracEnergy m) β ![1, -1] ∧
    (m ≠ 0 → 0 < ModularVariance.varEnergy
      (diracEnergy m) β) := by
  -- ρ is symmetric: D symmetric, exp preserves transpose.
  have hDsymm : (diracOp m).transpose = diracOp m := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diracOp]
  have hρsymm : (gibbsState (diracOp m) β).transpose
      = gibbsState (diracOp m) β := by
    unfold gibbsState gibbsWeight
    rw [Matrix.transpose_smul]
    congr 1
    have harg : ((-(β : ℂ)) • diracOp m).transpose
        = (-(β : ℂ)) • diracOp m := by
      rw [Matrix.transpose_smul, hDsymm]
    rw [← Matrix.exp_transpose, harg]
  have hρ01 : gibbsState (diracOp m) β 0 1
      = gibbsState (diracOp m) β 1 0 := by
    have h := congrFun (congrFun hρsymm 1) 0
    simpa [Matrix.transpose_apply] using h
  have hcomm : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)
        * diracOp m - diracOp m * !![1, 0; 0, -1]
      = !![0, 2 * (m : ℂ); -(2 * (m : ℂ)), 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diracOp, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring
  have htrace : Matrix.trace (gibbsState (diracOp m) β
        * ((!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)
            * diracOp m
          - diracOp m * !![1, 0; 0, -1])) = 0 := by
    rw [hcomm]
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag,
      Matrix.mul_apply]
    simp [Fin.sum_univ_two]
    rw [hρ01]
    ring
  refine ⟨htrace, ?_, fun hm => ?_⟩
  · rw [htrace]
    simp
    exact mul_nonneg (ModularVariance.gibbsVar_nonneg _ _ _)
      (ModularVariance.gibbsVar_nonneg _ _ _)
  · rw [ModularVariance.varEnergy_pos_iff]
    exact ⟨0, 1, by
      simp [diracEnergy]
      intro h
      apply hm
      linarith⟩

/-- **Ceiling card** (declaration 10, definition): T5 ·
NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0. Finite
chiral Dirac seat + Gibbs/KMS at `H_D` with conditional
modular identification + CAR square + BR-T heat-bath
instance + Robertson obstruction only; Rung 3b PARK not
discharged, no continuum/QFT, MT-DIRAC-TH open, no
uncertainty principle claimed, no valued constants. -/
def DiracGibbsBridgeCeiling : Prop := True

end ThetLogos
