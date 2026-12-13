import Mathlib.Tactic
import ThetLogos.OnsagerFDTBridgePin
import ThetLogos.BridgeLaplacian

/-!
# ThetLogos.TransportBridgePin — BR-X transport production

BR-X transport bridge, strengthened replacement banked
2026-12-12 after audit against
`scope-bridge-lineup-completeness-2026-12-12.md`: the
ledger-263 version defined two-node currents
`κ·(T₀ - T₁)` and proved `σ ≥ 0` by squaring the
definition, with Seebeck antisymmetry as algebra — no
graph seat, no cross-term coupling, no bath (K-BRX-RENAME,
the scope's named kill). This version puts Fourier/Ohm/
Joule/Seebeck on a finite graph seat: local production is
the edge sum of the coupled quadratic form in temperature
and voltage drops with Seebeck cross-coefficient `s`,
nonnegative exactly under the per-edge PSD condition
`s²·σ ≤ κ`; at `s = 0` it is twice the cited BridgeLaplacian
dissipation energies; the cross term is extracted by
polarization; and at the BR-T heat-bath seat the Onsager
transport matrix of two observables has nonnegative
production quadratic form with reciprocal cross-coefficients
(BR-R cited) — the bath-coupled clause the rename version
lacked.

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4,
move 0.** Governing ruling: no theorem inherits more
certainty than its primitives warrant. Conductances,
`s`, fields, `α, β` are seat data (K-BRX-CHOSEN — no
conductivity is derived); finite graph, no PDE or
continuum gradient (K-BRX-LIMIT); no valued constants.
-/

namespace ThetLogos

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Local transport production** (declaration 1,
definition): edge-summed entropy production of the coupled
thermal/electric seat,
`∑ i j, κ i j·(ΔT)² + 2·s·σ i j·ΔT·Δφ + σ i j·(Δφ)²`
with `ΔT = T i - T j`, `Δφ = φ i - φ j`. The cross term is
the Seebeck/Peltier coupling; `s` is retained seat data. -/
def edgeProduction (κ σ : V → V → ℝ) (s : ℝ)
    (T φ : V → ℝ) : ℝ :=
  ∑ i, ∑ j, (κ i j * (T i - T j) ^ 2
    + 2 * s * σ i j * (T i - T j) * (φ i - φ j)
    + σ i j * (φ i - φ j) ^ 2)

/-- **Production sign under the PSD condition**
(declaration 2): if `0 ≤ σ i j` and `s²·σ i j ≤ κ i j`
on every edge, total production is nonnegative, termwise:
each edge form is
`(κ - s²σ)·(ΔT)² + σ·(s·ΔT + Δφ)²`. The condition is
load-bearing (decl 9), so the sign is not squaring alone. -/
theorem edgeProduction_nonneg {κ σ : V → V → ℝ} {s : ℝ}
    {T φ : V → ℝ}
    (hσ : ∀ i j, 0 ≤ σ i j)
    (hpsd : ∀ i j, s ^ 2 * σ i j ≤ κ i j) :
    0 ≤ edgeProduction κ σ s T φ := by
  unfold edgeProduction
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  have h1 : 0 ≤ (κ i j - s ^ 2 * σ i j) * (T i - T j) ^ 2 :=
    mul_nonneg (by linarith [hpsd i j]) (sq_nonneg _)
  have h2 : 0 ≤ σ i j * (s * (T i - T j) + (φ i - φ j)) ^ 2 :=
    mul_nonneg (hσ i j) (sq_nonneg _)
  nlinarith [h1, h2]

/-- **Seebeck cross-term by polarization** (declaration 3):
reversing the voltage field flips exactly the cross term:
`P(T, φ) - P(T, -φ) = 4·s·∑ i j, σ i j·ΔT·Δφ`. The
cross-coefficient's sign and size are read off production
itself, not defined into a current. -/
theorem edgeProduction_seebeck_cross
    (κ σ : V → V → ℝ) (s : ℝ) (T φ : V → ℝ) :
    edgeProduction κ σ s T φ
        - edgeProduction κ σ s T (fun i => -φ i)
      = 4 * s * ∑ i, ∑ j, σ i j * (T i - T j) * (φ i - φ j) := by
  unfold edgeProduction
  rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only []
  ring

/-- **Fourier + Ohm/Joule at zero coupling**
(declaration 4): at `s = 0` with symmetric conductances,
production is twice the sum of the cited BridgeLaplacian
dissipation energies of the temperature and voltage
fields — Fourier heat dissipation and Joule heating as
graph energies, cited, never re-proved. -/
theorem edgeProduction_fourier_ohm {κ σ : V → V → ℝ}
    (hκ : ∀ i j, κ i j = κ j i)
    (hσ : ∀ i j, σ i j = σ j i) (T φ : V → ℝ) :
    edgeProduction κ σ 0 T φ
      = 2 * (∑ i, T i * laplacianOp κ T i)
        + 2 * (∑ i, φ i * laplacianOp σ φ i) := by
  have hκE := energy_identity κ hκ T
  have hσE := energy_identity σ hσ φ
  unfold edgeProduction
  have hterm : ∀ i : V,
      (∑ j, (κ i j * (T i - T j) ^ 2
          + 2 * (0 : ℝ) * σ i j * (T i - T j) * (φ i - φ j)
          + σ i j * (φ i - φ j) ^ 2))
        = (∑ j, κ i j * (T i - T j) ^ 2)
          + ∑ j, σ i j * (φ i - φ j) ^ 2 := by
    intro i
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i),
    Finset.sum_add_distrib]
  linarith [hκE, hσE]

/-- **Equilibrium characterization** (declaration 5): at
`s = 0`, symmetric nonnegative conductances, zero
production forces both fields constant across every
conducting edge — equilibrium is exactly the kernel of
transport, via cited `energy_nonneg`/`eq_of_energy_eq_zero`. -/
theorem edgeProduction_eq_zero_const {κ σ : V → V → ℝ}
    (hκ : ∀ i j, κ i j = κ j i)
    (hσ : ∀ i j, σ i j = σ j i)
    (hκ0 : ∀ i j, 0 ≤ κ i j) (hσ0 : ∀ i j, 0 ≤ σ i j)
    {T φ : V → ℝ}
    (hP : edgeProduction κ σ 0 T φ = 0) :
    (∀ i j, κ i j ≠ 0 → T i = T j)
      ∧ ∀ i j, σ i j ≠ 0 → φ i = φ j := by
  rw [edgeProduction_fourier_ohm hκ hσ] at hP
  have hTE := energy_nonneg κ hκ hκ0 T
  have hφE := energy_nonneg σ hσ hσ0 φ
  have hT0 : (∑ i, T i * laplacianOp κ T i) = 0 := by
    linarith
  have hφ0 : (∑ i, φ i * laplacianOp σ φ i) = 0 := by
    linarith
  exact ⟨fun i j hij =>
      eq_of_energy_eq_zero κ hκ hκ0 T hT0 hij,
    fun i j hij =>
      eq_of_energy_eq_zero σ hσ hσ0 φ hφ0 hij⟩

/-- **Bath-coupled transport production** (declaration 6):
at the BR-T heat-bath seat, the Onsager matrix of two
observables `A, B` (heat/charge readings) has reciprocal
cross-coefficients (BR-R cited) and nonnegative production
quadratic form for all forces `x, y` at `β ≥ 0`: the form
is `(1 - α)·β·Var_v(x·A + y·B)` by the cited decay
identity. Reciprocity and sign are earned from the bath
channel, not from the definition of the coefficients. -/
theorem heatBath_transport_production
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {α β : ℝ} {v A B : ι → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 ≤ β)
    (hv : IsProbWeight v) (x y : ℝ) :
    onsagerCoeff (heatBathChannel α v) v β A B
        = onsagerCoeff (heatBathChannel α v) v β B A
      ∧ 0 ≤ x * (onsagerCoeff (heatBathChannel α v) v β A A * x
            + onsagerCoeff (heatBathChannel α v) v β A B * y)
          + y * (onsagerCoeff (heatBathChannel α v) v β B A * x
            + onsagerCoeff (heatBathChannel α v) v β B B * y) := by
  have hL : ∀ P Q : ι → ℝ,
      onsagerCoeff (heatBathChannel α v) v β P Q
        = (1 - α) * (β * ((∑ i, v i * (P i * Q i))
            - eqMean v P * eqMean v Q)) :=
    fun P Q => (heatBath_onsager_decay hα0 hα1 hv).1
  refine ⟨(heatBath_onsager_decay hα0 hα1 hv).2.2, ?_⟩
  rw [hL A A, hL A B, hL B A, hL B B]
  have hvar : 0 ≤ ∑ i, v i
      * (x * (A i - eqMean v A) + y * (B i - eqMean v B)) ^ 2 :=
    Finset.sum_nonneg (fun i _ =>
      mul_nonneg (hv.1 i) (sq_nonneg _))
  have hexpand : (∑ i, v i
        * (x * (A i - eqMean v A) + y * (B i - eqMean v B)) ^ 2)
      = x ^ 2 * ((∑ i, v i * (A i * A i))
            - eqMean v A * eqMean v A)
        + 2 * x * y * ((∑ i, v i * (A i * B i))
            - eqMean v A * eqMean v B)
        + y ^ 2 * ((∑ i, v i * (B i * B i))
            - eqMean v B * eqMean v B) := by
    have hmean : ∀ P : ι → ℝ,
        (∑ i, v i * P i) = eqMean v P := fun P => rfl
    have hterm : ∀ i : ι, v i
          * (x * (A i - eqMean v A)
            + y * (B i - eqMean v B)) ^ 2
        = x ^ 2 * (v i * (A i * A i))
          + 2 * x * y * (v i * (A i * B i))
          + y ^ 2 * (v i * (B i * B i))
          - (2 * x ^ 2 * eqMean v A + 2 * x * y * eqMean v B)
              * (v i * A i)
          - (2 * x * y * eqMean v A + 2 * y ^ 2 * eqMean v B)
              * (v i * B i)
          + (x ^ 2 * (eqMean v A) ^ 2
              + 2 * x * y * eqMean v A * eqMean v B
              + y ^ 2 * (eqMean v B) ^ 2) * v i := by
      intro i; ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hmean A, hmean B, hv.2]
    unfold eqMean
    ring
  have hcoef : 0 ≤ (1 - α) * β :=
    mul_nonneg (by linarith) hβ
  have hcomm : (∑ i, v i * (B i * A i))
      = ∑ i, v i * (A i * B i) :=
    Finset.sum_congr rfl (fun i _ => by ring)
  have hprod := mul_nonneg hcoef hvar
  rw [hexpand] at hprod
  rw [hcomm]
  convert hprod using 1
  ring

/-- **Failed closure: negative conductance**
(declaration 7): on `Fin 2` with `κ ≡ -1`, `σ ≡ 0`,
`s = 0`, `T = ![1, 0]`, production is `-2 < 0` — the sign
in decl 2 is earned from conductance data, not from the
edge-sum shape. -/
theorem transport_negative_conductance_counterexample :
    edgeProduction (fun _ _ => -1) (fun _ _ => 0) 0
        ![1, 0] ![0, 0] = -2 := by
  unfold edgeProduction
  norm_num [Fin.sum_univ_two]

/-- **Seat inhabited with coupling** (declaration 8): on
`Fin 2` with `κ ≡ σ ≡ 1`, Seebeck `s = 1/2` (PSD condition
`s²σ = 1/4 ≤ 1 = κ` met), `T = ![1, 0]`, `φ = ![0, 1]`,
production is exactly `2` — the cross term `-1` per edge
visibly reduces the uncoupled value `4`. -/
theorem transport_seat_inhabited :
    edgeProduction (fun _ _ => 1) (fun _ _ => 1) (1 / 2)
        ![1, 0] ![0, 1] = 2 := by
  unfold edgeProduction
  norm_num [Fin.sum_univ_two]

/-- **Failed closure: PSD condition is necessary**
(declaration 9): on `Fin 2` with `κ ≡ 0`, `σ ≡ 1`,
`s = 1` (so `s²σ = 1 > 0 = κ`, decl 2's condition
violated), `T = ![1, 0]`, `φ = ![-1, 0]`, production is
`-2 < 0` — an over-strong Seebeck coupling breaks the
sign; cross-term content is constrained, not free. -/
theorem transport_psd_necessary_counterexample :
    edgeProduction (fun _ _ => 0) (fun _ _ => 1) 1
        ![1, 0] ![-1, 0] = -2 := by
  unfold edgeProduction
  norm_num [Fin.sum_univ_two]

/-- **Ceiling card for BR-X** (declaration 10, definition,
no theorem): T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4,
move 0. Graph-seat coupled production, PSD sign with
necessity counterexamples, Fourier/Joule as cited graph
energies, Seebeck cross-term by polarization, bath-coupled
Onsager production with reciprocity via BR-R cited.
Kills: K-BRX-RENAME (graph + cross-term + bath clauses,
decls 3/4/6), K-BRX-CHOSEN (conductances/`s` seat data,
never derived), K-BRX-LIMIT/VALUE (finite graph, no PDE,
no constants). -/
def TransportBridgeCeiling : Prop := True

end ThetLogos
