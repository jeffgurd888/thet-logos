import Mathlib.Tactic
import ThetLogos.ClayStatement

/-!
# YangMillsObligationsSeatPin — Campaign F audit seat

**NO CLAIM. Dials 1/4, moved 0. Separate lane file: not integrated,
not pushed. Zero sorry target.**

Campaign F (YM-01 onward) obligation audit against the existing pins
`ClayStatement`, `YangMillsStatementPin`, `MassGapDossier`,
`UniformMassGapPin`, `ClassicalYangMills`.

## Audit findings (load-bearing)

1. `ClayYangMills G := ∃ T, T.nontrivial ∧ HasMassGap T` does **not**
   require `T.satisfiesAxioms frame` for any frame. The axiom content
   is present as a field but is not demanded by the prize predicate.
   Proved below: `ymObligations_clay_without_axioms` exhibits a
   theory satisfying `ClayYangMills` whose every axiom frame is
   `False`. So the existing pin, read literally, is weaker than the
   Jaffe–Witten statement (axioms at least as strong as
   Wightman / Osterwalder–Schrader).
2. `YangMillsStatement` (separate pin) carries `os_axioms : Prop` as
   an unconstrained existential component; `os_axioms := True`
   inhabits that component. Its own docstring already discloses
   this; the audit confirms it remains open.
3. Neither pin couples the Hamiltonian/theory to the gauge group
   `G` beyond a type parameter, and neither constructs a continuum
   theory, a Hamiltonian as an unbounded operator, locality,
   covariance, reflection positivity, or nontriviality in any
   concrete sense. Those are FRONTIER obligations, listed in the
   companion audit note, not discharged here.
4. Gap alone does not give nontriviality, and nontriviality alone
   does not give a gap (proved below with explicit spectra).
   A finite/seat gap therefore cannot be promoted.

## What this seat adds

`YMExistenceObligations G`: the strengthened bundle — a theory, a
named axiom frame it satisfies, nontriviality, and a mass gap.
Theorem: obligations imply the existing `ClayYangMills G`
(assembly only; the converse is false, proved by counterexample).
This is a checklist with teeth, not a construction. No Yang–Mills
theory is constructed, no continuum limit is taken, no mass gap
for any actual theory is proved. NOT continuum QFT, NOT Clay.
-/

namespace ThetLogos

/-- Campaign F obligations, strengthened: theory + satisfied axiom
    frame + nontriviality + mass gap. Each component is an explicit
    obligation; none is assumed away. -/
structure YMExistenceObligations (G : CompactSimpleGroup) where
  theory : QuantumYangMillsTheory G
  frame : AxiomFrame
  satisfies : theory.satisfiesAxioms frame
  nontrivial : theory.nontrivial
  gap : HasMassGap theory

/-- Assembly: discharged obligations give the existing prize
    predicate. Conditional only — no obligation is discharged here. -/
theorem ymObligations_to_clayYangMills {G : CompactSimpleGroup}
    (o : YMExistenceObligations G) : ClayYangMills G :=
  ⟨o.theory, o.nontrivial, o.gap⟩

/-- The gap component carries a strictly positive width. -/
theorem ymObligations_gap_pos {G : CompactSimpleGroup}
    (o : YMExistenceObligations G) : ∃ Δ : ℝ, 0 < Δ :=
  ⟨o.gap.choose, o.gap.choose_spec.1⟩

/-- No excitation sits strictly between vacuum and the gap width. -/
theorem ymObligations_no_excitation_in_gap {G : CompactSimpleGroup}
    (o : YMExistenceObligations G) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ E ∈ o.theory.hamiltonianSpectrum,
      E ∉ Set.Ioo 0 Δ := by
  obtain ⟨Δ, hΔ, h⟩ := o.gap
  exact ⟨Δ, hΔ, fun E hE hIoo => by
    rcases h E hE with rfl | hge
    · exact lt_irrefl 0 hIoo.1
    · exact absurd hIoo.2 (not_lt.mpr hge)⟩

/-- A concrete spectrum `{0, 1}` has gap width `1`, for the
    counterexamples below. Spectrum shape only; no theory. -/
theorem ymObligations_spectrum01_gap {G : CompactSimpleGroup}
    (T : QuantumYangMillsTheory G)
    (hσ : T.hamiltonianSpectrum = {0, 1}) : HasMassGap T := by
  refine ⟨1, one_pos, fun E hE => ?_⟩
  rw [hσ] at hE
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hE
  rcases hE with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr le_rfl

/-- AUDIT KILL: the existing `ClayYangMills` predicate does not
    require any axiom frame. A theory with every frame `False`,
    spectrum `{0, 1}`, and `nontrivial := True` satisfies it.
    Hence obligations (with a satisfied frame) are strictly
    stronger than the pin as stated; the pin must be strengthened
    before any future claim is graded against it. -/
theorem ymObligations_clay_without_axioms (G : CompactSimpleGroup) :
    ClayYangMills G ∧
      ∃ T : QuantumYangMillsTheory G,
        (∀ f : AxiomFrame, ¬ T.satisfiesAxioms f) ∧
        T.nontrivial ∧ HasMassGap T := by
  let T : QuantumYangMillsTheory G :=
    { satisfiesAxioms := fun _ => False
      hamiltonianSpectrum := {0, 1}
      vacuumInSpectrum := by simp
      nontrivial := True }
  have hgap : HasMassGap T :=
    ymObligations_spectrum01_gap T rfl
  exact ⟨⟨T, trivial, hgap⟩, T, fun _ h => h, trivial, hgap⟩

/-- AUDIT KILL: no obligations bundle exists for the
    axiom-free theory above — the converse of assembly fails
    for that witness, so frame satisfaction is a real obligation,
    not decoration. -/
theorem ymObligations_no_obligations_for_axiomFree
    (G : CompactSimpleGroup) :
    ¬ ∃ o : YMExistenceObligations G,
      ∀ f : AxiomFrame, ¬ o.theory.satisfiesAxioms f := by
  rintro ⟨o, h⟩
  exact h o.frame o.satisfies

/-- Gap does not imply nontriviality: spectrum `{0,1}` with
    `nontrivial := False` is gapped and trivial. -/
theorem ymObligations_gap_not_nontrivial (G : CompactSimpleGroup) :
    ∃ T : QuantumYangMillsTheory G, HasMassGap T ∧ ¬ T.nontrivial := by
  let T : QuantumYangMillsTheory G :=
    { satisfiesAxioms := fun _ => True
      hamiltonianSpectrum := {0, 1}
      vacuumInSpectrum := by simp
      nontrivial := False }
  exact ⟨T, ymObligations_spectrum01_gap T rfl, fun h => h⟩

/-- Nontriviality does not imply a gap: spectrum `[0,1]` with
    `nontrivial := True` accumulates at the vacuum. -/
theorem ymObligations_nontrivial_not_gap (G : CompactSimpleGroup) :
    ∃ T : QuantumYangMillsTheory G, T.nontrivial ∧ ¬ HasMassGap T := by
  let T : QuantumYangMillsTheory G :=
    { satisfiesAxioms := fun _ => True
      hamiltonianSpectrum := Set.Icc 0 1
      vacuumInSpectrum := by simp
      nontrivial := True }
  refine ⟨T, trivial, ?_⟩
  rintro ⟨Δ, hΔ, h⟩
  -- excitation at min (Δ/2) (1/2) lies in the spectrum, positive, < Δ
  set E := min (Δ / 2) (1 / 2) with hE
  have hEpos : 0 < E := lt_min (by linarith) (by norm_num)
  have hEmem : E ∈ T.hamiltonianSpectrum :=
    ⟨le_of_lt hEpos, le_trans (min_le_right _ _) (by norm_num)⟩
  rcases h E hEmem with h0 | hge
  · exact absurd h0 (ne_of_gt hEpos)
  · have : E ≤ Δ / 2 := min_le_left _ _
    linarith

/-- Vacuum presence is already an obligation of the theory bundle:
    every obligations witness has `0` in its spectrum. Recorded so
    a future construction cannot silently drop the vacuum. -/
theorem ymObligations_vacuum_present {G : CompactSimpleGroup}
    (o : YMExistenceObligations G) :
    (0 : ℝ) ∈ o.theory.hamiltonianSpectrum :=
  o.theory.vacuumInSpectrum

/-- Shrinking the gap width keeps the obligations bundle valid:
    the same theory with a smaller positive width still assembles.
    (Width is a lower bound, not the physical mass itself.) -/
theorem ymObligations_gap_shrink {G : CompactSimpleGroup}
    (o : YMExistenceObligations G) {Δ' : ℝ} (hΔ' : 0 < Δ')
    (hle : Δ' ≤ o.gap.choose) :
    ∃ Δ : ℝ, 0 < Δ ∧ Δ ≤ o.gap.choose ∧
      ∀ E ∈ o.theory.hamiltonianSpectrum, E = 0 ∨ Δ ≤ E :=
  ⟨Δ', hΔ', hle,
    gap_shrink hle o.gap.choose_spec.2⟩

/-- The full Clay problem (all compact simple `G`) would follow
    from obligations for every such `G` — assembly at the
    quantified level. Conditional only; no `G` is discharged. -/
theorem ymObligations_all_to_clayProblem
    (h : ∀ G : CompactSimpleGroup, G.isCompact → G.isSimple →
      YMExistenceObligations G) : ClayProblem :=
  fun G hc hs => ymObligations_to_clayYangMills (h G hc hs)

/-- One group does not give all groups, at the level of the
    existing pin: `ClayProblem` implies each named case
    (already `clayProblem_to_named`), and this seat adds no
    converse. Recorded as the quantified obligation shape. -/
theorem ymObligations_clayProblem_quantifier_shape :
    ClayProblem ↔ ∀ G : CompactSimpleGroup,
      G.isCompact → G.isSimple → ClayYangMills G :=
  Iff.rfl

end ThetLogos
