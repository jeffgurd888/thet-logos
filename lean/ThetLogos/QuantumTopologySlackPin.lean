import Mathlib.Tactic
import ThetLogos.SlackFieldPin

/-!
# ThetLogos.QuantumTopologySlackPin — quantum topologies of the TST slack phase

Scope: `scope-quantum-topologies-tst-slack-phase-2026-12-13.md`
(Zero, 2026-12-13: "Quantum topologies string theory").
**NO CLAIM · dials 1/4, move 0.** Integrated at census
grade 2026-12-13, ledger 267.

Adjoint pair is the author; entropy is bookkeeper (2026-12-13
ruling held). Topology here is a construction beneath the
root, never a replacement for it (K-QTOP-ROOT).

## Gauntlet on the face

- Finite compact phase alone has NO integer winding: `w` and
  `w + N` share a phase residue (decl 6). Winding lives in the
  ℤ lift; the phase sees only `w mod N`. Any "phase determines
  topology" reading is killed in-tree.
- Compactness is CHOSEN seat data, not derived (decl 9 shows
  the noncompact seat has no quantization at all). Topology is
  exactly what compactness buys; price shown. MT-QTOP-1 open.
- Maxwell ≠ winding-free, Proca ≠ winding-killed (decl 8):
  `g = 0` makes phase offsets degenerate, sectors remain and
  are priced by stiffness; `g > 0` prices pinned phase, does
  not forbid winding.
- `N, M, κ, g, ω` and the quadratic gradient form are retained
  data, never derived (K-QTOP-CHOSEN). No `S¹`, `π₁`, vortex,
  worldsheet, or continuum limit (K-QTOP-CONTINUUM). No `A_μ`,
  Maxwell equations, or Aharonov–Bohm claim — decl 7 is
  periodicity arithmetic only (K-QTOP-MAXWELL / K-QTOP-AB).
  No valued mass/coupling/charge (K-QTOP-VALUE).
- Falsifiers F1–F6 pre-registered in scope. Frontier after
  this brick: MT-QTOP-1 derive compactness (with MT-SLACK-3),
  MT-QTOP-2 dualization (with MT-SLACK-2), MT-QTOP-3 2D
  vortex seat; MT-SLACK-1 (`ħ`) unchanged.

Duplicate check (tree, 2026-12-13): `windingEnergy`,
`QuantumTopologySlack` zero hits before this file;
`slackFreeEnergy_shift_invariant_iff`,
`slackFreeEnergy_phase_gap` cited, not rebuilt
(K-QTOP-RENAME).
-/

namespace ThetLogos

/-- **Winding sector energy** (decl 1, definition):
uniform-gradient sector energy `κ·w²/M` on a ring of `M`
sites, stiffness `κ` retained bare data, winding `w : ℤ`
living in the lift. Chosen quadratic form, disclosed. -/
noncomputable def windingEnergy (κ : ℝ) (M : ℕ) (w : ℤ) : ℝ :=
  κ * (w : ℝ) ^ 2 / M

/-- **Unique ground sector** (decl 2): at `κ > 0`, `M ≥ 1`,
sector energy vanishes iff `w = 0`. -/
theorem windingEnergy_zero_iff {κ : ℝ} {M : ℕ} {w : ℤ}
    (hκ : 0 < κ) (hM : 1 ≤ M) :
    windingEnergy κ M w = 0 ↔ w = 0 := by
  unfold windingEnergy
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  constructor
  · intro h
    have h2 : κ * (w : ℝ) ^ 2 = 0 := by
      exact (div_eq_zero_iff.mp h).resolve_right hM'
    have hw : (w : ℝ) ^ 2 = 0 :=
      (mul_eq_zero.mp h2).resolve_left (ne_of_gt hκ)
    have : (w : ℝ) = 0 := by simpa using hw
    exact_mod_cast this
  · intro h
    simp [h]

/-- **Charge-conjugation symmetry** (decl 3):
`E (-w) = E w`, proved, not asserted. -/
theorem windingEnergy_even (κ : ℝ) (M : ℕ) (w : ℤ) :
    windingEnergy κ M (-w) = windingEnergy κ M w := by
  unfold windingEnergy
  push_cast
  ring

/-- **Sector ordering** (decl 4): `|w₁| < |w₂|` implies
`E w₁ < E w₂` at `κ > 0`, `M ≥ 1` — no degeneracy beyond
`±w` (decl 3). -/
theorem windingEnergy_strictMono_abs {κ : ℝ} {M : ℕ}
    {w₁ w₂ : ℤ} (hκ : 0 < κ) (hM : 1 ≤ M)
    (h : |w₁| < |w₂|) :
    windingEnergy κ M w₁ < windingEnergy κ M w₂ := by
  unfold windingEnergy
  have hsq : (w₁ : ℝ) ^ 2 < (w₂ : ℝ) ^ 2 := by
    rw [sq_lt_sq]
    have h' : |(w₁ : ℝ)| < |(w₂ : ℝ)| := by
      rw [← Int.cast_abs, ← Int.cast_abs]
      exact_mod_cast h
    exact h'
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  apply div_lt_div_of_pos_right _ hM'
  exact mul_lt_mul_of_pos_left hsq hκ

/-- **Winding adds under superposition of lifts** (decl 5):
two lift configurations on one ring, each closing on the
compact phase with windings `w₁, w₂` (quantization
`∑ d = N·w`), superpose to a lift closing with winding
`w₁ + w₂`. -/
theorem winding_lift_add {M : ℕ} {N w₁ w₂ : ℤ}
    {d e : Fin M → ℤ}
    (hd : ∑ i, d i = N * w₁) (he : ∑ i, e i = N * w₂) :
    ∑ i, (d i + e i) = N * (w₁ + w₂) := by
  rw [Finset.sum_add_distrib, hd, he]
  ring

/-- **Lift obstruction — failed closure on the face**
(decl 6): `w` and `w + N` share the same phase residue
mod `N`, yet their sector energies differ (`0 ≤ w`,
`1 ≤ N`, `κ > 0`, `M ≥ 1`). The phase seat does not
determine winding or sector energy; winding lives in the
lift. Kills any "phase determines topology" reading. -/
theorem winding_lift_obstruction {κ : ℝ} {M N : ℕ} {w : ℤ}
    (hκ : 0 < κ) (hM : 1 ≤ M) (hN : 1 ≤ N) (hw : 0 ≤ w) :
    (w + N) % N = w % N
      ∧ windingEnergy κ M w ≠ windingEnergy κ M (w + N) := by
  constructor
  · simp
  · have hlt : |w| < |w + (N : ℤ)| := by
      rw [abs_of_nonneg hw,
        abs_of_nonneg (by
          have hN' : (0 : ℤ) ≤ N := by exact_mod_cast Nat.zero_le N
          linarith)]
      have : (0 : ℤ) < N := by exact_mod_cast hN
      linarith
    exact ne_of_lt (windingEnergy_strictMono_abs hκ hM hlt)

/-- **Quantum periodicity** (decl 7): under the retained
Weyl-seat datum `ω^N = 1` (`N ≥ 1`), the finite quantum
phase sees winding only mod `N`: `ω^(w+N) = ω^w`.
Periodicity arithmetic only — no `A_μ`, no flux, no
Aharonov–Bohm claim (K-QTOP-AB). -/
theorem quantumPhase_periodic {ω : ℂ} {N : ℕ} {w : ℤ}
    (hN : 1 ≤ N) (hω : ω ^ N = 1) :
    ω ^ (w + (N : ℤ)) = ω ^ w := by
  have hω0 : ω ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : N ≠ 0)] at hω
    exact zero_ne_one hω
  rw [zpow_add₀ hω0, zpow_natCast, hω, mul_one]

/-- **Maxwell/Proca sector card** (decl 8): citing
`SlackFieldPin` decls 6–7, not restating them — at
`g = 0` every absolute phase offset is degenerate with
the ground phase (sectors remain, priced by decl 4, not
absent); at `g > 0` the first pinned phase costs exactly
`g` more (winding priced, not forbidden). -/
theorem maxwell_proca_sector_card {s a g : ℝ} {N : ℕ}
    [Fact (1 < N)] (ℓ : ℝ) :
    (g = 0 → ∀ k : ZMod N,
        slackFreeEnergy s a g N ℓ k
          = slackFreeEnergy s a g N ℓ 0)
      ∧ (0 < g →
        slackFreeEnergy s a g N ℓ 1
          = slackFreeEnergy s a g N ℓ 0 + g) := by
  constructor
  · intro hg k
    have hinv := (slackFreeEnergy_shift_invariant_iff (s := s) (a := a) (g := g) (N := N) ℓ).mpr hg
    have h := hinv 0 k
    simpa using h
  · intro hg
    have hgap := (slackFreeEnergy_phase_gap (s := s) (a := a) (g := g) (N := N) ℓ).1
    linarith

/-- **Noncompact failed closure** (decl 9): with no period
`N`, every integer total is realized by a lift — the
quantization condition `∑ d = N·w` has nothing to bite
on, and there are no winding sectors. Sectors require
the compact quotient; compactness is the price, retained
not derived (MT-QTOP-1). -/
theorem noncompact_no_quantization (T : ℤ) :
    ∃ d : Fin 1 → ℤ, ∑ i, d i = T :=
  ⟨fun _ => T, Fin.sum_univ_one _⟩

/-- **Seat inhabited** (decl 10): concrete evaluations at
`N = 4, M = 4, κ = 1` — `E 0 = 0`, `E 1 = E (-1) = 1/4`,
residues of `1` and `1 + 4` agree mod `4` while energies
differ. Chosen numbers disclosed, not derived constants
(K-QTOP-VALUE). -/
theorem quantumTopology_seat_inhabited :
    windingEnergy 1 4 0 = 0
      ∧ windingEnergy 1 4 1 = 1 / 4
      ∧ windingEnergy 1 4 (-1) = 1 / 4
      ∧ (1 + 4 : ℤ) % 4 = (1 : ℤ) % 4
      ∧ windingEnergy 1 4 1 ≠ windingEnergy 1 4 ((1 + 4 : ℤ)) := by
  refine ⟨by norm_num [windingEnergy], by norm_num [windingEnergy],
    by norm_num [windingEnergy], by norm_num, ?_⟩
  norm_num [windingEnergy]

end ThetLogos
