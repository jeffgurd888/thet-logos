import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# ThetLogos.SlackFieldPin — TST slack field, finite version (S1–S5)

Zero seeing 2026-12-12 17:25 EST: "the slack in thermal strings
creating a 5th + fields", formalized the same evening as: static
point charge = endpoint defect; quark jump = flux-tube tunneling to
least work; E/B = longitudinal/transverse (90° adjoint) responses of
the slack field. Three fences adopted before building:

1. **E/B:** compact + gapless slack phase is a chosen critical
   surface, not derived. Maxwell is the `mγ² = 0` slice; otherwise
   Proca. (Decl 6–7: shift invariance ⟺ `g = 0`; gap `= g`.)
2. **Tunneling:** thermal `Γ ~ exp (-β * ΔF)` is the honest rate
   today. Quantum `exp (-S_E / ħ)` waits for the conjugate seat
   and `ħ` — neither appears in this file. (Decl 2, 8, 9.)
3. **Point charge:** `ℓ = 0` endpoint is an idealization whose
   stability is a theorem under conditions, not a definition, and
   fails without them. (Decl 3, 4.)

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0.
Census unmoved at bank (16,989/871, ledger 262, fence
3580/3580).** Maxwell, `ħ`, and `ℓ = 0` are outputs/conditions in
this brick, never assumptions.

Governing ruling: **no theorem inherits more certainty than its
primitives warrant.** Conditions retained on the face; failed
closures recorded; no primitive proved from itself.

## Duplicate check (tree, 2026-12-12)

- `grep -ri "proca|slack"` over `lean/ThetLogos`: no Proca seat, no
  slack field (the one "slack" hit is prose in
  `TetSeatNonUniquenessPin`). Names `slackFreeEnergy`,
  `thermalHopRate` have zero hits before this file.
- `LatticeGauge` / `BridgeMagnetic*`: finite gauge/magnetic
  bookkeeping, each fenced "not Maxwell theory" on its own face;
  no slack displacement, no phase-gap parameter. Cited, not rebuilt.
- `MaxwellPlanckBridgePin` (BR-1, banked): Maxwell–Planck mode weld;
  no slack, no `mγ²` condition. Cited, not rebuilt.
- `TstStringLengthTensionCloudPin` (queued lane, untracked at
  writing): tension `= s`, Gibbs cloud variance; no slack field,
  no phase. Neighbor, not imported.
- `GravAtomPin`: `atomGap` explicitly never called a mass gap;
  different seat. Cited for the naming fence only.

New content: one finite seat carrying slack displacement + compact
phase together, with endpoint stability, slack curvature gap,
Maxwell/Proca condition, and thermal hop rate proved as outputs.
Not a rename of any of the above.

## Seat (finite, bare units, retained on face) — S1/S2

Slack displacement `ℓ : ℝ` (physical seat `ℓ ≥ 0`; theorems keep
the weakest hypothesis that carries them). Compact phase
`k : ZMod N`, a finite cycle of `N` phase sites — compactness is
finiteness here, no continuum `θ`, no radius `R_θ` derived.
Boundary separation enters as the linear coefficient `s`
(tension-side datum, bare, retained). Slack curvature parameter
`a` (read `m_ℓ²` at unit slack inertia `μ_ℓ = 1`, retained
normalization). Phase-gap parameter `g` (read `mγ²`, retained —
its value, and whether it vanishes, is exactly what decl 6–7
condition on). Free energy (decl 1):

`F s a g N ℓ k = s * ℓ + (a / 2) * ℓ ^ 2 + (if k = 0 then 0 else g)`

The phase term is the finite-cycle (Potts-shaped) shadow of
`V_θ(θ)`: flat iff `g = 0`, gapped by exactly `g` otherwise. No
worldsheet, no measure `𝒟ℓ 𝒟θ`, no `A_μ`, no coupling `e`, no
dualization is constructed — those are MT-SLACK-2, below.

## What is proved

1. **Endpoint stability (S4, decl 3):** if `0 ≤ s`, `0 ≤ a`,
   `0 ≤ ℓ`, then `F … 0 k ≤ F … ℓ k` at every phase `k`, strict
   when `0 < ℓ` and (`0 < s` or `0 < a`). The point-charge
   endpoint `ℓ = 0` is the minimizer *under those conditions* —
   an output, not a definition.
2. **Endpoint failed closure (S4, decl 4):** unconditional
   stability is false: at `s = -1, a = 0, ℓ = 1` slack strictly
   lowers `F`. If the pinning inequality fails, the endpoint
   grows slack and the point-charge idealization is not stable.
3. **Slack mass gap (S2, decl 5):** finite-difference curvature
   `F (ℓ+h) + F (ℓ-h) - 2 * F ℓ = a * h ^ 2` exactly, positive
   iff `0 < a` and `h ≠ 0`. The gap parameter `a` is carried,
   not derived; `a ≤ 0` is the gapless/inverted surface.
4. **Maxwell as output condition (S3, decl 6):** for `N ≥ 2`,
   phase-shift invariance
   `∀ k t, F … ℓ (k + t) = F … ℓ k` holds **iff** `g = 0`.
   Maxwell (`mγ² = 0`, gapless compact phase) is the critical
   surface, identified, not assumed.
5. **Proca gap (S3, decl 7):** the phase gap
   `F … ℓ 1 - F … ℓ 0 = g` exactly; `0 < g` gives a strictly
   positive gap (Proca side), `g < 0` inverts it. No value of
   `g` is derived or claimed.
6. **Thermal tunneling (S5, decl 8–9):**
   `Γ = exp (-β * ΔF)` satisfies `0 < Γ ≤ 1` for `0 ≤ β`,
   `0 ≤ ΔF`, with `Γ = 1` iff `β = 0` or `ΔF = 0`; `Γ` is
   antitone in the barrier `ΔF`, strictly when `β > 0`. Least
   work = largest rate. No `ħ`, no conjugate seat, no quantum
   rate claimed.
7. **Seat inhabited (decl 10):** concrete `N = 4, s = 1, a = 2,
   g = 3` evaluations, so the seat is not vacuous; the numbers
   are chosen seat data, disclosed, not derived constants.

## Kills on face

- K-SLACK-RENAME: endpoint/curvature/gap/rate statements are
  proved from the seat data, not relabels of BR-1 or lattice
  gauge bookkeeping.
- K-SLACK-CHOSEN: `s`, `a`, `g`, `N`, `β`, `μ_ℓ = 1`, and the
  quadratic/Potts-shaped forms are retained seat data, not
  derived. In particular `g = 0` (Maxwell) is a condition the
  brick identifies, never a value it produces.
- K-SLACK-MAXWELL: no Maxwell equations, no `A_μ`, no `F_μν`,
  no E/B fields, no duality rotation `F → *F` is constructed.
  Decl 6 is a finite shift-invariance condition only.
- K-SLACK-QUANTUM: no `ħ`, no `p_ℓ`/`p_θ`, no instanton action
  `S_E`; the hop rate is thermal only.
- K-SLACK-CONTINUUM: `ZMod N` phase, real `ℓ` at one site; no
  worldsheet, no continuum limit, no spectrum.
- K-SLACK-VALUE: no valued tension, mass, coupling, or rate.

## Open / frontier

MT-SLACK-1: conjugate seat `(p_ℓ, p_θ)` + `ħ`, only then quantum
tunneling `exp (-S_E / ħ)`. MT-SLACK-2: dualization of the compact
phase to `A_μ` (coupling `e`, E/B split, duality angle, monopole
obstruction) and continuum/worldsheet limit. MT-SLACK-3: derive
`s`, `a`, `g` (in particular whether `g = 0` is forced anywhere)
from separation data instead of carrying them.
-/

namespace ThetLogos

/-- **Slack free energy** (declaration 1, definition; S1/S2): one
finite seat — slack displacement `ℓ : ℝ`, compact phase
`k : ZMod N` (finite cycle), separation coefficient `s`, slack
curvature `a` (read `m_ℓ²` at retained unit inertia), phase-gap
parameter `g` (read `mγ²`). All parameters bare and retained;
no value claimed for any of them. -/
noncomputable def slackFreeEnergy (s a g : ℝ) (N : ℕ) (ℓ : ℝ) (k : ZMod N) : ℝ :=
  s * ℓ + a / 2 * ℓ ^ 2 + (if k = 0 then 0 else g)

/-- **Thermal hop rate** (declaration 2, definition; S5):
`Γ = exp (-β * ΔF)`, the thermal tunneling rate over a free-energy
barrier `ΔF` at inverse temperature `β`. No `ħ` appears; the
quantum form waits for MT-SLACK-1. -/
noncomputable def thermalHopRate (β ΔF : ℝ) : ℝ :=
  Real.exp (-β * ΔF)

/-- **Endpoint stability** (declaration 3; S4): under pinning
`0 ≤ s`, `0 ≤ a`, the endpoint `ℓ = 0` minimizes the slack free
energy over `ℓ ≥ 0` at every phase, strictly when `0 < ℓ` and
(`0 < s` or `0 < a`). Point charge as output, not definition. -/
theorem slackFreeEnergy_endpoint_stable {s a g : ℝ} {N : ℕ}
    {ℓ : ℝ} (k : ZMod N) (hs : 0 ≤ s) (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) :
    slackFreeEnergy s a g N 0 k ≤ slackFreeEnergy s a g N ℓ k
      ∧ (0 < ℓ → (0 < s ∨ 0 < a) →
        slackFreeEnergy s a g N 0 k < slackFreeEnergy s a g N ℓ k) := by
  have hdiff : slackFreeEnergy s a g N ℓ k
      - slackFreeEnergy s a g N 0 k = s * ℓ + a / 2 * ℓ ^ 2 := by
    unfold slackFreeEnergy; ring
  constructor
  · have h1 : 0 ≤ s * ℓ := mul_nonneg hs hℓ
    have h2 : 0 ≤ a / 2 * ℓ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg ℓ)
    linarith
  · intro hℓ' hpos
    have h1 : 0 ≤ s * ℓ := mul_nonneg hs hℓ
    have h2 : 0 ≤ a / 2 * ℓ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg ℓ)
    have hstrict : 0 < s * ℓ + a / 2 * ℓ ^ 2 := by
      rcases hpos with hs' | ha'
      · have : 0 < s * ℓ := mul_pos hs' hℓ'
        linarith
      · have : 0 < a / 2 * ℓ ^ 2 :=
          mul_pos (by linarith) (sq_pos_of_pos hℓ')
        linarith
    linarith

/-- **Endpoint failed closure** (declaration 4; S4): unconditional
endpoint stability is false. At `s = -1, a = 0` slack `ℓ = 1`
strictly lowers the free energy at every phase — the endpoint
grows slack when pinning fails. -/
theorem slackFreeEnergy_endpoint_not_unconditional {g : ℝ} {N : ℕ}
    (k : ZMod N) :
    slackFreeEnergy (-1) 0 g N 1 k
      < slackFreeEnergy (-1) 0 g N 0 k := by
  simp [slackFreeEnergy]

/-- **Slack mass gap** (declaration 5; S2): exact finite-difference
curvature in the slack displacement,
`F (ℓ+h) + F (ℓ-h) - 2 * F ℓ = a * h ^ 2`, positive iff the gap
parameter `a` is positive and `h ≠ 0`. `a` is carried, not
derived (K-SLACK-CHOSEN). -/
theorem slackFreeEnergy_curvature {s a g : ℝ} {N : ℕ}
    (ℓ h : ℝ) (k : ZMod N) :
    slackFreeEnergy s a g N (ℓ + h) k
        + slackFreeEnergy s a g N (ℓ - h) k
        - 2 * slackFreeEnergy s a g N ℓ k = a * h ^ 2
      ∧ (0 < a * h ^ 2 ↔ 0 < a ∧ h ≠ 0) := by
  constructor
  · simp [slackFreeEnergy]; ring
  · constructor
    · intro hpos
      constructor
      · by_contra ha
        rw [not_lt] at ha
        have : a * h ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg h)
        linarith
      · intro hh
        simp [hh] at hpos
    · rintro ⟨ha, hh⟩
      exact mul_pos ha (sq_pos_of_ne_zero hh)

/-- **Maxwell as output condition** (declaration 6; S3): for a
phase cycle with `N ≥ 2`, full phase-shift invariance of the free
energy holds **iff** the gap parameter `g = 0`. The gapless
(Maxwell) surface is identified as a condition, never assumed
(K-SLACK-MAXWELL: no `A_μ`, no E/B, no duality constructed). -/
theorem slackFreeEnergy_shift_invariant_iff {s a g : ℝ} {N : ℕ}
    [Fact (1 < N)] (ℓ : ℝ) :
    (∀ k t : ZMod N,
      slackFreeEnergy s a g N ℓ (k + t)
        = slackFreeEnergy s a g N ℓ k) ↔ g = 0 := by
  constructor
  · intro hinv
    have h := hinv 0 1
    simp only [zero_add] at h
    have h1 : (1 : ZMod N) ≠ 0 := one_ne_zero
    simp [slackFreeEnergy, h1] at h
    linarith
  · intro hg k t
    simp [slackFreeEnergy, hg]

/-- **Proca gap** (declaration 7; S3): the phase gap between the
first excited phase site and the ground site is exactly the
parameter `g`; positive `g` is the strictly gapped (Proca) side.
No value of `g` is derived (K-SLACK-CHOSEN / K-SLACK-VALUE). -/
theorem slackFreeEnergy_phase_gap {s a g : ℝ} {N : ℕ}
    [Fact (1 < N)] (ℓ : ℝ) :
    slackFreeEnergy s a g N ℓ 1 - slackFreeEnergy s a g N ℓ 0 = g
      ∧ (0 < g →
        slackFreeEnergy s a g N ℓ 0 < slackFreeEnergy s a g N ℓ 1) := by
  have h1 : (1 : ZMod N) ≠ 0 := one_ne_zero
  have hgap : slackFreeEnergy s a g N ℓ 1
      - slackFreeEnergy s a g N ℓ 0 = g := by
    simp [slackFreeEnergy, h1]
  exact ⟨hgap, fun hg => by linarith⟩

/-- **Thermal rate bounds** (declaration 8; S5): for `0 ≤ β` and
barrier `0 ≤ ΔF`, the thermal hop rate lies in `(0, 1]`, and
equals `1` iff `β = 0` or `ΔF = 0`. Thermal only — no `ħ`
(K-SLACK-QUANTUM). -/
theorem thermalHopRate_mem {β ΔF : ℝ} (hβ : 0 ≤ β) (hΔ : 0 ≤ ΔF) :
    0 < thermalHopRate β ΔF ∧ thermalHopRate β ΔF ≤ 1
      ∧ (thermalHopRate β ΔF = 1 ↔ β = 0 ∨ ΔF = 0) := by
  refine ⟨Real.exp_pos _, ?_, ?_⟩
  · rw [thermalHopRate, Real.exp_le_one_iff]
    have : 0 ≤ β * ΔF := mul_nonneg hβ hΔ
    linarith
  · rw [thermalHopRate, Real.exp_eq_one_iff]
    constructor
    · intro h
      have : β * ΔF = 0 := by linarith
      exact mul_eq_zero.mp this
    · rintro (rfl | rfl) <;> simp

/-- **Least work, largest rate** (declaration 9; S5): the thermal
hop rate is antitone in the barrier, strictly when `β > 0` — the
finite shadow of tunneling to the path of least work. -/
theorem thermalHopRate_antitone {β ΔF₁ ΔF₂ : ℝ} (hβ : 0 ≤ β)
    (hΔ : ΔF₁ ≤ ΔF₂) :
    thermalHopRate β ΔF₂ ≤ thermalHopRate β ΔF₁
      ∧ (0 < β → ΔF₁ < ΔF₂ →
        thermalHopRate β ΔF₂ < thermalHopRate β ΔF₁) := by
  constructor
  · apply Real.exp_le_exp.mpr
    have : β * ΔF₁ ≤ β * ΔF₂ :=
      mul_le_mul_of_nonneg_left hΔ hβ
    linarith
  · intro hβ' hΔ'
    apply Real.exp_lt_exp.mpr
    have : β * ΔF₁ < β * ΔF₂ :=
      mul_lt_mul_of_pos_left hΔ' hβ'
    linarith

/-- **Seat inhabited** (declaration 10): concrete evaluations at
`N = 4, s = 1, a = 2, g = 3` — endpoint value `0`, slack+phase
value `5`, phase gap `3`. Chosen seat data, disclosed; no derived
constant claimed (K-SLACK-VALUE). -/
theorem slackFreeEnergy_seat_inhabited :
    slackFreeEnergy 1 2 3 4 0 0 = 0
      ∧ slackFreeEnergy 1 2 3 4 1 1 = 5
      ∧ slackFreeEnergy 1 2 3 4 1 1
          - slackFreeEnergy 1 2 3 4 1 0 = 3 := by
  have h1 : (1 : ZMod 4) ≠ 0 := by decide
  refine ⟨by simp [slackFreeEnergy], ?_, ?_⟩
  · simp [slackFreeEnergy, h1]; norm_num
  · simp [slackFreeEnergy, h1]

end ThetLogos
