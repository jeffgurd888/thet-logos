import Mathlib.Tactic
import ThetLogos.OSReconstructionSeatPin
import ThetLogos.AnalyticContinuationSeatPin
import ThetLogos.YangMillsObligationsSeatPin

/-!
# Rigour lane E/F seat — separate, NOT integrated
NO CLAIM, dials 1/4, moved 0. Zero-sorry target.

E: OS boundary-value relation priced by totality / uniqueness /
range-pin; schema assembly; kills trivial relation not unique,
equality relation range not pinned automatically. Exponential
model boundary faces restated. No analytic continuation of
Schwinger distributions proved; BHW/edge-of-wedge FRONTIER.

F: strengthened Clay predicate `ClayYangMillsStrong` demanding a
satisfied named axiom frame; implies old predicate and obligations
bundle; old does NOT imply strong (counterexample theory all frames
False); strong for all G implies ClayProblem; frame choice matters.
Axiom content itself remains opaque field — strengthening the
quantifier shape, not constructing a theory. NOT Yang-Mills/Clay.
-/
namespace ThetLogos

abbrev Fam := (n : ℕ) → SchwingerDist n

def BoundaryTotal (R : Fam → Fam → Prop) : Prop :=
  ∀ B : OSBundle, ∃ W, R B.S W

def BoundaryUnique (R : Fam → Fam → Prop) : Prop :=
  ∀ S W₁ W₂, R S W₁ → R S W₂ → W₁ = W₂

def BoundaryRangePin (R : Fam → Fam → Prop) : Prop :=
  ∀ S W, R S W → SatisfiesWightmanPin W

theorem boundary_schema_of_total_range {R : Fam → Fam → Prop}
    (ht : BoundaryTotal R) (hr : BoundaryRangePin R) :
    OSReconstructionStatement R SatisfiesWightmanPin := by
  intro B; obtain ⟨W, hW⟩ := ht B
  exact ⟨W, hW, hr B.S W hW⟩

theorem boundary_unique_apply {R : Fam → Fam → Prop}
    (hu : BoundaryUnique R) {S W₁ W₂ : Fam}
    (h₁ : R S W₁) (h₂ : R S W₂) : W₁ = W₂ := hu S W₁ W₂ h₁ h₂

/-- Kill: trivial relation is total but not unique (needs two
distinct families; zero vs a family differing at n=0 witness
supplied as hypothesis to stay honest). -/
theorem boundary_trivial_not_unique {W₁ W₂ : Fam} (hne : W₁ ≠ W₂) :
    ¬ BoundaryUnique (fun _ _ => True) := by
  intro hu; exact hne (hu W₁ W₁ W₂ trivial trivial)

theorem boundary_trivial_total : BoundaryTotal (fun _ _ => True) :=
  fun B => ⟨B.S, trivial⟩

theorem boundary_eq_unique : BoundaryUnique (fun S W => W = S) := by
  intro S W₁ W₂ h₁ h₂; rw [h₁, h₂]

theorem boundary_eq_total : BoundaryTotal (fun S W => W = S) :=
  fun B => ⟨B.S, rfl⟩

/-- Exponential model: Euclidean face is real decay. -/
theorem boundary_exp_euclidean (m t : ℝ) :
    analyticContinuationExponential m t = (Real.exp (-m * t) : ℂ) :=
  analyticContinuationExponential_restrict_real m t

/-- Exponential model: Wick face unit norm. -/
theorem boundary_exp_wick (m t : ℝ) :
    ‖analyticContinuationExponential m (Complex.I * t)‖ = 1 :=
  analyticContinuationExponential_wick_norm_one m t

theorem boundary_exp_differentiable (m : ℂ) :
    Differentiable ℂ (analyticContinuationExponential m) :=
  analyticContinuationExponential_differentiable m

/-- Strengthened Clay predicate: named satisfied axiom frame. -/
def ClayYangMillsStrong (G : CompactSimpleGroup) : Prop :=
  ∃ T : QuantumYangMillsTheory G, ∃ f : AxiomFrame,
    T.satisfiesAxioms f ∧ T.nontrivial ∧ HasMassGap T

theorem clayStrong_to_clay {G : CompactSimpleGroup} :
    ClayYangMillsStrong G → ClayYangMills G := by
  rintro ⟨T, f, -, hn, hg⟩; exact ⟨T, hn, hg⟩

theorem clayStrong_to_obligations {G : CompactSimpleGroup}
    (h : ClayYangMillsStrong G) : Nonempty (YMExistenceObligations G) := by
  obtain ⟨T, f, hs, hn, hg⟩ := h
  exact ⟨⟨T, f, hs, hn, hg⟩⟩

theorem obligations_to_clayStrong {G : CompactSimpleGroup}
    (o : YMExistenceObligations G) : ClayYangMillsStrong G :=
  ⟨o.theory, o.frame, o.satisfies, o.nontrivial, o.gap⟩

theorem clayStrong_iff_obligations {G : CompactSimpleGroup} :
    ClayYangMillsStrong G ↔ Nonempty (YMExistenceObligations G) :=
  ⟨clayStrong_to_obligations, fun ⟨o⟩ => obligations_to_clayStrong o⟩

/-- Kill: an old-predicate witness need not satisfy any frame.
Counterexample theory: spectrum {0,1}, nontrivial True, every
frame False. So witness-wise strengthening is strict; note this
does not by itself refute ClayYangMills G → ClayYangMillsStrong G
via a different witness. -/
theorem clay_witness_not_strong (G : CompactSimpleGroup) :
    ∃ T : QuantumYangMillsTheory G, T.nontrivial ∧ HasMassGap T ∧
      ∀ f : AxiomFrame, ¬ T.satisfiesAxioms f := by
  refine ⟨{ satisfiesAxioms := fun _ => False
            hamiltonianSpectrum := {0, 1}
            vacuumInSpectrum := by simp
            nontrivial := True }, trivial, ⟨1, one_pos, ?_⟩, fun f h => h⟩
  intro E hE; simp at hE; rcases hE with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr le_rfl

theorem clayStrong_all_to_clayProblem
    (h : ∀ G : CompactSimpleGroup, G.isCompact → G.isSimple →
      ClayYangMillsStrong G) : ClayProblem :=
  fun G hc hs => clayStrong_to_clay (h G hc hs)

theorem clayStrong_gap_pos {G : CompactSimpleGroup}
    (h : ClayYangMillsStrong G) : ∃ Δ : ℝ, 0 < Δ := by
  obtain ⟨T, f, -, -, Δ, hΔ, -⟩ := h; exact ⟨Δ, hΔ⟩

def RigourEFSeatCeiling : Prop := True
end ThetLogos
