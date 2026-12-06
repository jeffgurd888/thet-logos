import Mathlib
import ThetLogos.TRO
import ThetLogos.XYZTripotents
import ThetLogos.FiniteSpectralTriple
import ThetLogos.MassGibbsPin
import ThetLogos.DialTwoRatioSeatPin

/-!
# TroMassDistinctionPin — the TRO-of-mass distinction pin

Working label (final naming is Zero's hand). Priced in
`tro-of-mass-scope-2026-12-04.md` §5.1 (Zero ordered "scope and
build", 2026-12-04 11:56 EST). This pin is the failure map of the
"TRO of mass / gravity's TRO saddle" line, made citable in the
corpus's card genre. **It constructs no TRO of mass and exhibits
no saddle; it says so on its face.**

The one contentful pose — the mass-bearing operator `DF_oneGen`
is tripotent at every value of its mass inputs — is frozen
(declaration 1), refuted at one generic point (declaration 2:
at Yukawa value 2 the `(0,0)`-block diagonal entry of
`⟨D, D, D⟩` is `2·2·2 = 8 ≠ 2`), and thereby refuted outright
(declaration 3). Declaration 4 pins the fence from the other
side: tripotency of `DF_oneGen` would force every Yukawa into
the balanced-ternary digits `{−1, 0, 1}` (the tripotent spectrum,
TER-3) — a §7(b)-shape parameter-fixing constraint, not a
structure mass wears. Declaration 5 folds the card with the
landed citations: the Gibbs state sees mass only through `β·m`
(MassGibbsPin MG-1/MG-5), and the gravity seat's forcing is the
two-term `κ₁·|V| + κ₂ = 0` (DialTwoRatioSeatPin) — two-term
throughout, no middle slot, no sandwich, for a "TRO saddle" to
name.

## Kills pre-registered (verbatim from the scope)

- **K-TROMASS-PARAM** — any citation of the pin (or of
  `Matrix.isTRO`) as evidence that mass, generations, or any
  cardinality-3 subject carries ternary structure: the
  product's arity-3 is n-generic and selects nothing
  (K-DIAL1-PARAM's standing shape, re-armed here).
- **K-TROMASS-COINCIDE** — any `3 = 3` value match offered as
  content: the `{−1, 0, 1}` of declaration (4) is the
  tripotent spectrum (TER-3), not a generation count, not a
  mass triple; the ancestry card's three components are a
  table's rows, not slots.
- **K-TROMASS-SADDLE** — the word "saddle" naming any
  structure this pin, the gravity seat, or the TRO does not
  exhibit. In-tree the word is taken: it names the rigid
  body's intermediate-axis equilibria (`sep_saddle`). Any use
  of "TRO saddle" for the gravity seat fires this kill on the
  using work.

Expected T1 at lane grade. Dial-ineligible under every outcome.
NO CLAIM. Dials move 0.
-/

namespace ThetLogos

/-- Declaration 1 — the frozen pose, in its strongest statable
form: the mass-bearing operator is tripotent at every value of
its mass inputs. A `Prop`, stated to be refuted (declaration 3).
Tier T2 (definition). -/
def massTernaryForm : Prop :=
  ∀ (a b c d : ℝ), Tripotent (DF_oneGen a b c d)

/-- Declaration 2 — the pose's refutation at one generic point:
at Yukawa value `2`, `DF_oneGen 2 2 2 2` is not tripotent. The
`(0,0)`-block diagonal entry of `⟨D, D, D⟩` there is
`2·2·2 = 8`, while `D`'s own entry is `2`. Tier T1. -/
theorem dfOneGen_not_tripotent_at_two :
    ¬ Tripotent (DF_oneGen 2 2 2 2) := by
  intro h
  have hsa : (DF_oneGen 2 2 2 2).conjTranspose = DF_oneGen 2 2 2 2 :=
    buildDirac_self_adjoint _ _ _ _
  -- The two nonzero entries on the (0, 8) path.
  have hA : DF_oneGen 2 2 2 2 (0 : Fin 32) (8 : Fin 32) = 2 := by
    simp [DF_oneGen, buildDirac]
  have hA' : DF_oneGen 2 2 2 2 (8 : Fin 32) (0 : Fin 32) = 2 := by
    rw [← hsa, Matrix.conjTranspose_apply, hA, RCLike.star_def]
    exact RCLike.conj_ofNat _
  -- Row 0 vanishes off the (0, 8) entry.
  have hrow : ∀ l : Fin 32, l ≠ (8 : Fin 32) →
      DF_oneGen 2 2 2 2 (0 : Fin 32) l = 0 := by
    intro l hl
    have hlv : l.val ≠ 8 := fun hh => hl (Fin.ext hh)
    by_cases h1 : l.val < 8
    · simp [DF_oneGen, buildDirac, h1]
    · by_cases h2 : l.val < 16
      · have hne : (0 : Fin 8) ≠ ⟨l.val - 8, by omega⟩ := by
          intro hh
          have hv : (0 : ℕ) = l.val - 8 := Fin.ext_iff.mp hh
          omega
        simp [DF_oneGen, buildDirac, h1, h2, Matrix.diagonal_apply_ne _ hne]
      · by_cases h3 : l.val < 24
        · simp [DF_oneGen, buildDirac, h1, h2, h3]
        · simp [DF_oneGen, buildDirac, h1, h2, h3]
  -- Column 8 vanishes off the (0, 8) entry.
  have hcol : ∀ k : Fin 32, k ≠ (0 : Fin 32) →
      DF_oneGen 2 2 2 2 k (8 : Fin 32) = 0 := by
    intro k hk
    have hkv : k.val ≠ 0 := fun hh => hk (Fin.ext hh)
    by_cases h1 : k.val < 8
    · have hne : (⟨k.val, by omega⟩ : Fin 8) ≠ (0 : Fin 8) := by
        intro hh
        have hv : k.val = 0 := Fin.ext_iff.mp hh
        exact hkv hv
      simp [DF_oneGen, buildDirac, h1, Matrix.diagonal_apply_ne _ hne]
    · by_cases h2 : k.val < 16
      · simp [DF_oneGen, buildDirac, h1, h2]
      · by_cases h3 : k.val < 24
        · simp [DF_oneGen, buildDirac, h1, h2, h3]
        · simp [DF_oneGen, buildDirac, h1, h2, h3]
  -- `(D * D) 0 0 = 4` by the single surviving path.
  have hDD : (DF_oneGen 2 2 2 2 * DF_oneGen 2 2 2 2) (0 : Fin 32) (0 : Fin 32)
      = 4 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (8 : Fin 32)]
    · rw [hA, hA']; norm_num
    · intro l _ hl
      rw [hrow l hl]; exact zero_mul _
    · intro hcon
      exact absurd (Finset.mem_univ (8 : Fin 32)) hcon
  -- `(D * D * D) 0 8 = 8` by the single surviving path.
  have hDDD : ((DF_oneGen 2 2 2 2 * DF_oneGen 2 2 2 2) * DF_oneGen 2 2 2 2)
      (0 : Fin 32) (8 : Fin 32) = 8 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin 32)]
    · rw [hDD, hA]; norm_num
    · intro k _ hk
      rw [hcol k hk]; exact mul_zero _
    · intro hcon
      exact absurd (Finset.mem_univ (0 : Fin 32)) hcon
  -- The entry of the tripotency equation at (0, 8): `8 = 2`, false.
  have h' : ternaryMat (DF_oneGen 2 2 2 2) (DF_oneGen 2 2 2 2)
      (DF_oneGen 2 2 2 2) = DF_oneGen 2 2 2 2 := h
  have hentry := congrFun (congrFun h' (0 : Fin 32)) (8 : Fin 32)
  simp only [ternaryMat, hsa] at hentry
  rw [hDDD, hA] at hentry
  norm_num at hentry

/-- Declaration 3 — the pose is false. Tier T1. -/
theorem massTernaryForm_false : ¬ massTernaryForm :=
  fun h => dfOneGen_not_tripotent_at_two (h 2 2 2 2)

/-- Declaration 4 — the fence from the other side: if
`DF_oneGen a b c d` were tripotent, every Yukawa would lie in
the balanced-ternary digits `{−1, 0, 1}`. Route: the operator
is self-adjoint (`buildDirac_self_adjoint` at its blocks), so
the tripotent spectrum theorem puts its spectrum in
`{−1, 0, 1}`; each diagonal entry of the Yukawa block is an
eigenvalue, witnessed by the two-support vector on the entry's
row pair. Tier T1. -/
theorem dfOneGen_tripotent_spectrum (a b c d : ℝ)
    (h : Tripotent (DF_oneGen a b c d)) :
    a ∈ ({-1, 0, 1} : Set ℝ) ∧ b ∈ ({-1, 0, 1} : Set ℝ) ∧
      c ∈ ({-1, 0, 1} : Set ℝ) ∧ d ∈ ({-1, 0, 1} : Set ℝ) := by
  have hsa : (DF_oneGen a b c d).conjTranspose = DF_oneGen a b c d :=
    buildDirac_self_adjoint _ _ _ _
  have hspec : spectrum ℂ (DF_oneGen a b c d) ⊆ {-1, 0, 1} :=
    tripotent_selfadjoint_spectrum _ hsa h
  -- Generic step: a value `y` sitting at the (u, w) block entry
  -- pair, with both columns vanishing elsewhere, is an eigenvalue.
  have eig_of_entries : ∀ (u w : Fin 32) (y : ℂ), u ≠ w →
      DF_oneGen a b c d u w = y →
      DF_oneGen a b c d w u = y →
      DF_oneGen a b c d u u = 0 →
      DF_oneGen a b c d w w = 0 →
      (∀ i : Fin 32, i ≠ u → i ≠ w → DF_oneGen a b c d i u = 0) →
      (∀ i : Fin 32, i ≠ u → i ≠ w → DF_oneGen a b c d i w = 0) →
      y ∈ spectrum ℂ (DF_oneGen a b c d) := by
    intro u w y hne huw hwu huu hww hcolu hcolw
    set v : Fin 32 → ℂ := Pi.single u (1 : ℂ) + Pi.single w (1 : ℂ) with hv_def
    have hv : v ≠ 0 := by
      intro hz
      have hcon := congrFun hz u
      rw [hv_def] at hcon
      simp [Pi.add_apply, Pi.single_apply, Pi.zero_apply, hne] at hcon
    have hmul : Matrix.mulVec (DF_oneGen a b c d) v = y • v := by
      rw [hv_def, Matrix.mulVec_add, Matrix.mulVec_single_one,
        Matrix.mulVec_single_one]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      by_cases hiu : i = u
      · subst hiu
        simp [huu, huw, hne]
      · by_cases hiw : i = w
        · subst hiw
          simp [hwu, hww, Ne.symm hne]
        · simp [hcolu i hiu hiw, hcolw i hiu hiw, hiu, hiw]
    have heig : Module.End.HasEigenvalue (Matrix.toLin' (DF_oneGen a b c d)) y := by
      rw [Module.End.hasEigenvalue_iff]
      intro hbot
      have hmem : v ∈ Module.End.eigenspace (Matrix.toLin' (DF_oneGen a b c d)) y := by
        rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
        exact hmul
      rw [hbot] at hmem
      simp only [Submodule.mem_bot] at hmem
      exact hv hmem
    rwa [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin'] at heig
  -- Column vanishing at a block column (index `q`, partner `q + 8`).
  have colU : ∀ (q : Fin 8) (i : Fin 32),
      i ≠ (⟨q.val, by omega⟩ : Fin 32) → i ≠ (⟨q.val + 8, by omega⟩ : Fin 32) →
      DF_oneGen a b c d i (⟨q.val, by omega⟩ : Fin 32) = 0 := by
    intro q i hi1 hi2
    have hiv1 : i.val ≠ q.val := fun hh => hi1 (Fin.ext hh)
    have hiv2 : i.val ≠ q.val + 8 := fun hh => hi2 (Fin.ext hh)
    by_cases h1 : i.val < 8
    · simp [DF_oneGen, buildDirac, h1]
    · by_cases h2 : i.val < 16
      · have hne : (⟨i.val - 8, by omega⟩ : Fin 8) ≠ q := by
          intro hh
          have hv : i.val - 8 = q.val := Fin.ext_iff.mp hh
          omega
        simp [DF_oneGen, buildDirac, h1, h2, Matrix.conjTranspose,
          Matrix.diagonal_apply_ne _ hne]
      · by_cases h3 : i.val < 24
        · simp [DF_oneGen, buildDirac, h1, h2, h3, Matrix.conjTranspose]
        · simp [DF_oneGen, buildDirac, h1, h2, h3]
  -- Column vanishing at a block column + 8 (index `q + 8`, partner `q`).
  have colW : ∀ (q : Fin 8) (i : Fin 32),
      i ≠ (⟨q.val, by omega⟩ : Fin 32) → i ≠ (⟨q.val + 8, by omega⟩ : Fin 32) →
      DF_oneGen a b c d i (⟨q.val + 8, by omega⟩ : Fin 32) = 0 := by
    intro q i hi1 hi2
    have hiv1 : i.val ≠ q.val := fun hh => hi1 (Fin.ext hh)
    have hiv2 : i.val ≠ q.val + 8 := fun hh => hi2 (Fin.ext hh)
    by_cases h1 : i.val < 8
    · have hne : (⟨i.val, by omega⟩ : Fin 8) ≠ q := by
        intro hh
        have hv : i.val = q.val := Fin.ext_iff.mp hh
        exact hiv1 hv
      simp [DF_oneGen, buildDirac, h1, Matrix.diagonal_apply_ne _ hne]
    · by_cases h2 : i.val < 16
      · simp [DF_oneGen, buildDirac, h1, h2]
      · by_cases h3 : i.val < 24
        · simp [DF_oneGen, buildDirac, h1, h2, h3]
        · simp [DF_oneGen, buildDirac, h1, h2, h3]
  -- The four eigenvalues, read off the spectrum bound.
  have finish : ∀ y : ℝ, (y : ℂ) ∈ spectrum ℂ (DF_oneGen a b c d) →
      y ∈ ({-1, 0, 1} : Set ℝ) := by
    intro y hy
    have hy' := hspec hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hy' with hh | hh | hh
    · left; exact_mod_cast hh
    · right; left; exact_mod_cast hh
    · right; right; exact_mod_cast hh
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply finish
    apply eig_of_entries (0 : Fin 32) (8 : Fin 32) (a : ℂ) (by norm_num)
    · simp [DF_oneGen, buildDirac]
    · have e1 : DF_oneGen a b c d (0 : Fin 32) (8 : Fin 32) = (a : ℂ) := by
        simp [DF_oneGen, buildDirac]
      rw [← hsa, Matrix.conjTranspose_apply, e1, RCLike.star_def]
      exact RCLike.conj_ofReal _
    · simp [DF_oneGen, buildDirac]
    · simp [DF_oneGen, buildDirac]
    · intro i hi1 hi2
      exact colU (0 : Fin 8) i (by simpa using hi1) (by simpa using hi2)
    · intro i hi1 hi2
      exact colW (0 : Fin 8) i (by simpa using hi1) (by simpa using hi2)
  · apply finish
    apply eig_of_entries (1 : Fin 32) (9 : Fin 32) (b : ℂ) (by norm_num)
    · simp [DF_oneGen, buildDirac]
    · have e1 : DF_oneGen a b c d (1 : Fin 32) (9 : Fin 32) = (b : ℂ) := by
        simp [DF_oneGen, buildDirac]
      rw [← hsa, Matrix.conjTranspose_apply, e1, RCLike.star_def]
      exact RCLike.conj_ofReal _
    · simp [DF_oneGen, buildDirac]
    · simp [DF_oneGen, buildDirac]
    · intro i hi1 hi2
      exact colU (1 : Fin 8) i (by simpa using hi1) (by simpa using hi2)
    · intro i hi1 hi2
      exact colW (1 : Fin 8) i (by simpa using hi1) (by simpa using hi2)
  · apply finish
    apply eig_of_entries (2 : Fin 32) (10 : Fin 32) (c : ℂ) (by norm_num)
    · simp [DF_oneGen, buildDirac]
    · have e1 : DF_oneGen a b c d (2 : Fin 32) (10 : Fin 32) = (c : ℂ) := by
        simp [DF_oneGen, buildDirac]
      rw [← hsa, Matrix.conjTranspose_apply, e1, RCLike.star_def]
      exact RCLike.conj_ofReal _
    · simp [DF_oneGen, buildDirac]
    · simp [DF_oneGen, buildDirac]
    · intro i hi1 hi2
      exact colU (2 : Fin 8) i (by simpa using hi1) (by simpa using hi2)
    · intro i hi1 hi2
      exact colW (2 : Fin 8) i (by simpa using hi1) (by simpa using hi2)
  · apply finish
    apply eig_of_entries (3 : Fin 32) (11 : Fin 32) (d : ℂ) (by norm_num)
    · simp [DF_oneGen, buildDirac]
    · have e1 : DF_oneGen a b c d (3 : Fin 32) (11 : Fin 32) = (d : ℂ) := by
        simp [DF_oneGen, buildDirac]
      rw [← hsa, Matrix.conjTranspose_apply, e1, RCLike.star_def]
      exact RCLike.conj_ofReal _
    · simp [DF_oneGen, buildDirac]
    · simp [DF_oneGen, buildDirac]
    · intro i hi1 hi2
      exact colU (3 : Fin 8) i (by simpa using hi1) (by simpa using hi2)
    · intro i hi1 hi2
      exact colW (3 : Fin 8) i (by simpa using hi1) (by simpa using hi2)

/-- Declaration 5 — the folded distinction card: the pose is
false; tripotency would collapse the mass inputs to the
balanced-ternary digits; the Gibbs state sees mass only
through `β·m` (MassGibbsPin MG-1/MG-5, cited at matching
generality); the gravity seat's forcing is the two-term
`κ₁·|V| + κ₂ = 0` (DialTwoRatioSeatPin, cited at matching
generality). The mass data in-tree carries no ternary product;
the product touches the mass operator only at the degenerate
spectrum; the gravity seat the product would saddle is
two-term. Tier T1. -/
theorem tro_mass_distinction_card :
    ¬ massTernaryForm ∧
    (∀ (a b c d : ℝ), Tripotent (DF_oneGen a b c d) →
      a ∈ ({-1, 0, 1} : Set ℝ) ∧ b ∈ ({-1, 0, 1} : Set ℝ) ∧
        c ∈ ({-1, 0, 1} : Set ℝ) ∧ d ∈ ({-1, 0, 1} : Set ℝ)) ∧
    (∀ {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℝ) (m β : ℝ) (i : ι),
      ModularVariance.gibbsProb (massEnergy u m) β i =
        ModularVariance.gibbsProb u (β * m) i) ∧
    (∀ {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℝ) (m₁ m₂ β : ℝ),
      β ≠ 0 →
      (∀ i, ModularVariance.gibbsProb (massEnergy u m₁) β i =
        ModularVariance.gibbsProb (massEnergy u m₂) β i) →
      ∀ (i j : ι), u i ≠ u j → m₁ = m₂) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (s : V) (κ₁ κ₂ : ℝ)
      (φ : V → ℝ), ratioSeatSolves s κ₁ κ₂ φ →
      κ₁ * (Fintype.card V : ℝ) + κ₂ = 0) := by
  refine ⟨massTernaryForm_false,
    fun a b c d h => dfOneGen_tripotent_spectrum a b c d h, ?_, ?_, ?_⟩
  · intro ι _ _ u m β i
    exact gibbsProb_massEnergy u m β i
  · intro ι _ _ u m₁ m₂ β hβ h i j hij
    exact mass_eq_of_gibbsProb_eq hβ h hij
  · intro V _ _ s κ₁ κ₂ φ h
    exact ratioSeat_solvable_imp_ratio s κ₁ κ₂ φ h

end ThetLogos
