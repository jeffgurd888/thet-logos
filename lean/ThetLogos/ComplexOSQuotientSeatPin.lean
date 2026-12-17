import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import ThetLogos.OSReconstructionPiecesSeatPin

/-!
# ComplexOSQuotientSeatPin — complex finite OS quotient pieces

Census at lane start: 20,982 strict / 1,013 modules.
NO CLAIM, dials 1/4, moved 0. Zero sorry.
Parent integration owns any census/root update.

`OSReconstructionPiecesSeatPin` built the finite OS
reconstruction mechanism for a *real* symmetric RP form and
named the complex sesquilinear form and completion as
FRONTIER. This brick takes exactly that finite step:

* Complex RP data: a Hermitian sesquilinear form
  (conjugate-linear in the left argument, linear in the
  right, `form x y = star (form y x)`) whose diagonal has
  nonnegative real part — the finite shadow of E2 for
  complex Schwinger pairings. The diagonal is then
  automatically real. This extends the real brick's
  mechanism to the sesquilinear case.
* Cauchy--Schwarz `‖form x y‖² ≤ re(form x x)·re(form y y)`
  for the possibly degenerate form, by phase rotation
  (`x + t•y`, `t` complex): the quadratic
  `re(form x x) + 2 re(t·form x y) + ‖t‖² re(form y y) ≥ 0`
  for every complex `t` is where Hermiticity and RP meet.
  Hence the radical is detected by the diagonal alone,
  every finite complex Gram sum
  `∑ i, ∑ j, star (c i) * c j * form (v i) (v j)` is a
  nonnegative real (PSD Gram, complex form), and the form
  descends to the quotient by the radical, where it is
  Hermitian sesquilinear and positive *definite*.
* Completion, finite-dimensional piece: on `Fin n → ℂ`
  the quotient has complex finrank at most `n` and is
  linearly isomorphic to `Fin k → ℂ` for some `k ≤ n`,
  a complete space — at finite level the quotient is
  already complete and completion adds nothing. This is
  a linear model only; no isometric completion of an
  infinite-dimensional pre-Hilbert space is constructed.
* Transfer contraction: a complex-linear `T`, self-adjoint
  for the form, positive (`0 ≤ re (form x (T x))`), and
  contracting on the diagonal, preserves the radical,
  descends to the quotient still self-adjoint, positive,
  and contracting, and iterates as a semigroup with
  seminorm nonincreasing — finite shadow of `e^{-tH}`.
* Diagonal model: weights `w i ≥ 0` give
  `form x y = ∑ i, w i * star (x i) * y i`, null exactly
  on zero-weight modes; real multipliers `0 ≤ r i ≤ 1`
  give a positive self-adjoint contraction semigroup
  converging coordinatewise to the zero-energy projection.

Kills at full volume: RP cannot drop (negated form on `ℂ`
has diagonal real part `-1` at `1`); Hermitian symmetry
cannot drop (`(1+i)·star x·y` is sesquilinear with
nonnegative diagonal real part but not Hermitian, so no
Hermitian quotient inner product); contraction cannot
drop (multiplier `2` quadruples the form); transfer
positivity cannot drop (multiplier `-1` has
`re (form x (T x)) = -1`).

FENCE ON ITS FACE: complex finite-dimensional forms only.
This is NOT the Osterwalder--Schrader reconstruction
theorem and claims no continuum reconstruction: no
Schwinger distributions on `ℝ⁴ⁿ`, no E0 temperedness, no
E1 Euclidean covariance or E3 symmetry or E4 clustering
at spacetime level (only the finite E2 mechanism is used),
no positive-time algebra, no infinite-dimensional
completion (the finite quotient is already complete, and
that shortcut is exactly what does not survive to the
continuum), no analytic continuation, no Wightman
functions, no reconstructed Hamiltonian or spectral
condition beyond the finite contraction/positivity shadow,
no interacting/non-Gaussian inhabitant, NOT continuum
QFT/Yang--Mills/Clay.
FRONTIER: infinite-dimensional pre-Hilbert completion and
its isometry to the OS Hilbert space, spacetime E0--E4 for
an actual Schwinger family, analytic continuation
(Bargmann--Hall--Wightman / edge-of-the-wedge), the
Wightman pin, Stone generator of the reconstructed
translation group, an interacting inhabitant.
-/

open Filter Topology

namespace ThetLogos

/-- Finite complex reflection-positivity data: a Hermitian
sesquilinear form (conjugate-linear left, linear right)
whose diagonal has nonnegative real part. The diagonal
clause is the finite shadow of OS axiom E2; Hermiticity
and sesquilinearity are the finite shadows of what the
continuum form inherits from the Schwinger functions. -/
structure OSComplexRPForm (E : Type*) [AddCommGroup E]
    [Module ℂ E] where
  form : E → E → ℂ
  conj_symm : ∀ x y, form x y = star (form y x)
  add_left : ∀ x y z, form (x + y) z = form x z + form y z
  smul_left : ∀ (r : ℂ) x y, form (r • x) y
    = star r * form x y
  /-- Reflection positivity, finite E2: the diagonal (the
  reflected pairing of a state with itself) has
  nonnegative real part. -/
  rp : ∀ x, 0 ≤ (form x x).re

namespace OSComplexRPForm

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  (F : OSComplexRPForm E)

/-- The diagonal of a Hermitian form is real. -/
theorem form_self_im (x : E) : (F.form x x).im = 0 := by
  have h := congrArg Complex.im (F.conj_symm x x)
  simp [Complex.conj_im] at h
  linarith

theorem form_self_eq_ofReal (x : E) :
    F.form x x = ((F.form x x).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [F.form_self_im x]

theorem form_zero_left (y : E) : F.form 0 y = 0 := by
  have h := F.smul_left 0 y y
  simpa using h

theorem form_zero_right (x : E) : F.form x 0 = 0 := by
  rw [F.conj_symm, F.form_zero_left]
  simp

theorem form_add_right (x y z : E) :
    F.form x (y + z) = F.form x y + F.form x z := by
  rw [F.conj_symm x (y + z), F.add_left, star_add,
    ← F.conj_symm x y, ← F.conj_symm x z]

theorem form_smul_right (r : ℂ) (x y : E) :
    F.form x (r • y) = r * F.form x y := by
  rw [F.conj_symm x (r • y), F.smul_left, star_mul,
    star_star, ← F.conj_symm x y, mul_comm]

theorem form_sub_left (x y z : E) :
    F.form (x - y) z = F.form x z - F.form y z := by
  have h : x - y = x + (-1 : ℂ) • y := by
    simp [sub_eq_add_neg]
  rw [h, F.add_left, F.smul_left]
  simp [sub_eq_add_neg]

theorem form_sub_right (x y z : E) :
    F.form x (y - z) = F.form x y - F.form x z := by
  rw [F.conj_symm x (y - z), F.form_sub_left,
    star_sub, ← F.conj_symm x y, ← F.conj_symm x z]

/-- The complex quadratic expansion behind Cauchy--Schwarz:
`form (x + t•y) (x + t•y)` for a complex phase/scale `t`. -/
theorem form_add_smul_self (x y : E) (t : ℂ) :
    F.form (x + t • y) (x + t • y)
      = F.form x x + t * F.form x y
        + star t * star (F.form x y)
        + star t * t * F.form y y := by
  simp only [F.add_left, F.form_add_right, F.smul_left,
    F.form_smul_right, F.conj_symm y x]
  ring

/-- The real quadratic inequality RP gives for every
complex `t`: phase rotation is available only because
the form is sesquilinear over `ℂ`, not merely real. -/
theorem quad_re_nonneg (x y : E) (t : ℂ) :
    0 ≤ (F.form x x).re + 2 * (t * F.form x y).re
      + ‖t‖ ^ 2 * (F.form y y).re := by
  have h := F.rp (x + t • y)
  have hstar : star t * star (F.form x y)
      = star (t * F.form x y) := by
    rw [star_mul, mul_comm]
  have hnorm : star t * t * F.form y y
      = ((‖t‖ ^ 2 * (F.form y y).re : ℝ) : ℂ) := by
    rw [F.form_self_eq_ofReal y]
    have ht : star t * t = ((‖t‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def]
      rw [Complex.conj_mul']; simp only [Complex.ofReal_pow]
    rw [ht]
    exact (Complex.ofReal_mul _ _).symm
  have hre : (F.form (x + t • y) (x + t • y)).re
      = (F.form x x).re + 2 * (t * F.form x y).re
        + ‖t‖ ^ 2 * (F.form y y).re := by
    rw [F.form_add_smul_self, hstar, hnorm]
    simp only [Complex.add_re, Complex.star_def,
      Complex.conj_re, Complex.ofReal_re]
    ring
  rwa [hre] at h

/-- A null vector pairs to zero against everything: the
radical is detected by the diagonal alone. Phase rotation
`t = -c·star (form x y)` forces the pairing to vanish;
this is where reflection positivity does its work. -/
theorem eq_zero_of_form_self_re_eq_zero {x : E}
    (hx : (F.form x x).re = 0) (y : E) : F.form x y = 0 := by
  by_contra ha
  set a := F.form x y with ha_def
  set B := (F.form y y).re with hB_def
  have hB : 0 ≤ B := F.rp y
  have hN : 0 < ‖a‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr ha) 2
  set c : ℝ := 1 / (B + 1) with hc_def
  have hcpos : 0 < c := by positivity
  have hc_eq : c * (B + 1) = 1 := by
    rw [hc_def]
    field_simp
  have hquad := F.quad_re_nonneg x y (-((c : ℂ) * star a))
  rw [hx] at hquad
  have hta : (-((c : ℂ) * star a) * a).re
      = -(c * ‖a‖ ^ 2) := by
    have heq : -((c : ℂ) * star a) * a
        = -(((c * ‖a‖ ^ 2 : ℝ)) : ℂ) := by
      have hsa : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def]
        rw [Complex.conj_mul']; simp only [Complex.ofReal_pow]
      calc -((c : ℂ) * star a) * a
          = -((c : ℂ) * (star a * a)) := by ring
        _ = -(((c * ‖a‖ ^ 2 : ℝ)) : ℂ) := by
            rw [hsa]
            push_cast
            ring
    rw [heq]
    simp only [Complex.neg_re, Complex.ofReal_re]
  have hnormt : ‖-((c : ℂ) * star a)‖ ^ 2
      = c ^ 2 * ‖a‖ ^ 2 := by
    rw [norm_neg, norm_mul, norm_star, Complex.norm_real,
      Real.norm_of_nonneg hcpos.le, mul_pow]
  rw [hta, hnormt] at hquad
  have hcB : c * B < 1 := by
    have h : c * B = 1 - c := by linarith [hc_eq]
    linarith
  have hlt : c ^ 2 * ‖a‖ ^ 2 * B < 2 * (c * ‖a‖ ^ 2) := by
    have hpos : 0 < c * ‖a‖ ^ 2 := mul_pos hcpos hN
    calc c ^ 2 * ‖a‖ ^ 2 * B = (c * ‖a‖ ^ 2) * (c * B) := by
          ring
      _ < (c * ‖a‖ ^ 2) * 2 :=
          mul_lt_mul_of_pos_left (by linarith) hpos
      _ = 2 * (c * ‖a‖ ^ 2) := by ring
  linarith

/-- Cauchy--Schwarz for a possibly degenerate complex RP
form. This is the estimate that makes the reconstruction
quotient inner product well-defined. -/
theorem cauchy_schwarz_sq (x y : E) :
    ‖F.form x y‖ ^ 2
      ≤ (F.form x x).re * (F.form y y).re := by
  by_cases hB : (F.form y y).re = 0
  · have hyx : F.form y x = 0 :=
      F.eq_zero_of_form_self_re_eq_zero hB x
    have hxy : F.form x y = 0 := by
      rw [F.conj_symm, hyx]
      simp
    rw [hxy, hB]
    simp
  · have hBpos : 0 < (F.form y y).re :=
      (F.rp y).lt_of_ne (fun h => hB h.symm)
    set a := F.form x y with ha_def
    set B := (F.form y y).re with hB_def
    have hquad := F.quad_re_nonneg x y (-(star a) / (B : ℂ))
    have hta : (-(star a) / (B : ℂ) * a).re
        = -(‖a‖ ^ 2 / B) := by
      have heq : -(star a) / (B : ℂ) * a
          = -(((‖a‖ ^ 2 / B : ℝ)) : ℂ) := by
        have hsa : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def]
          rw [Complex.conj_mul']; simp only [Complex.ofReal_pow]
        calc -(star a) / (B : ℂ) * a
            = -((star a * a) / (B : ℂ)) := by ring
          _ = -(((‖a‖ ^ 2 / B : ℝ)) : ℂ) := by
              rw [hsa, ← Complex.ofReal_div]
      rw [heq]
      simp only [Complex.neg_re, Complex.ofReal_re]
    have hnormt : ‖-(star a) / (B : ℂ)‖ ^ 2
        = ‖a‖ ^ 2 / B ^ 2 := by
      rw [norm_div, norm_neg, norm_star, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hBpos, div_pow]
    rw [hta, hnormt] at hquad
    have hterm : ‖a‖ ^ 2 / B ^ 2 * B = ‖a‖ ^ 2 / B := by
      field_simp
    rw [hterm] at hquad
    have hle : ‖a‖ ^ 2 / B ≤ (F.form x x).re := by linarith
    exact (div_le_iff₀ hBpos).mp hle

/-- The null space of the complex RP form: vectors pairing
to zero against everything. The reconstruction quotient
divides by exactly this. -/
def radical : Submodule ℂ E where
  carrier := {x | ∀ y, F.form x y = 0}
  add_mem' := by
    intro a b ha hb z
    rw [F.add_left, ha z, hb z, add_zero]
  zero_mem' := fun y => F.form_zero_left y
  smul_mem' := by
    intro r a ha z
    rw [F.smul_left, ha z, mul_zero]

theorem mem_radical_iff {x : E} :
    x ∈ F.radical ↔ (F.form x x).re = 0 := by
  constructor
  · intro hx
    rw [hx x]
    simp
  · intro hx y
    exact F.eq_zero_of_form_self_re_eq_zero hx y

theorem mem_radical_iff_form_self_eq_zero {x : E} :
    x ∈ F.radical ↔ F.form x x = 0 := by
  rw [F.mem_radical_iff, F.form_self_eq_ofReal]
  simp

/-- The form only sees quotient classes: changing either
argument by a radical vector does not change the value. -/
theorem form_eq_of_sub_mem_radical {x x' y y' : E}
    (hx : x - x' ∈ F.radical) (hy : y - y' ∈ F.radical) :
    F.form x y = F.form x' y' := by
  have h1 : F.form x y = F.form x' y := by
    have h := hx y
    rw [F.form_sub_left] at h
    exact sub_eq_zero.mp h
  have h2 : F.form x' y = F.form x' y' := by
    have h : F.form x' (y - y') = 0 := by
      rw [F.conj_symm]
      simp [hy x']
    rw [F.form_sub_right] at h
    exact sub_eq_zero.mp h
  rw [h1, h2]

/-- A chosen representative of a quotient class. The
quotient form below is proved independent of this choice
(`quotientForm_mk`), so the choice carries no content. -/
noncomputable def quotientRep (a : E ⧸ F.radical) : E :=
  Classical.choose
    (Submodule.Quotient.mk_surjective F.radical a)

theorem mk_quotientRep (a : E ⧸ F.radical) :
    Submodule.Quotient.mk (F.quotientRep a) = a :=
  Classical.choose_spec
    (Submodule.Quotient.mk_surjective F.radical a)

/-- The reconstructed inner product on the quotient by the
radical, defined via representatives and proved below to
agree with the original form on classes. -/
noncomputable def quotientForm (a b : E ⧸ F.radical) : ℂ :=
  F.form (F.quotientRep a) (F.quotientRep b)

theorem quotientForm_mk (x y : E) :
    F.quotientForm (Submodule.Quotient.mk x)
        (Submodule.Quotient.mk y)
      = F.form x y := by
  apply F.form_eq_of_sub_mem_radical
  · exact (Submodule.Quotient.eq F.radical).mp
      (F.mk_quotientRep _)
  · exact (Submodule.Quotient.eq F.radical).mp
      (F.mk_quotientRep _)

theorem quotientForm_conj_symm (a b : E ⧸ F.radical) :
    F.quotientForm a b = star (F.quotientForm b a) :=
  F.conj_symm _ _

theorem quotientForm_add_left (a b c : E ⧸ F.radical) :
    F.quotientForm (a + b) c
      = F.quotientForm a c + F.quotientForm b c := by
  obtain ⟨x, rfl⟩ :=
    Submodule.Quotient.mk_surjective F.radical a
  obtain ⟨y, rfl⟩ :=
    Submodule.Quotient.mk_surjective F.radical b
  obtain ⟨z, rfl⟩ :=
    Submodule.Quotient.mk_surjective F.radical c
  rw [← Submodule.Quotient.mk_add, F.quotientForm_mk,
    F.quotientForm_mk, F.quotientForm_mk, F.add_left]

theorem quotientForm_smul_left (r : ℂ) (a b : E ⧸ F.radical) :
    F.quotientForm (r • a) b
      = star r * F.quotientForm a b := by
  obtain ⟨x, rfl⟩ :=
    Submodule.Quotient.mk_surjective F.radical a
  obtain ⟨y, rfl⟩ :=
    Submodule.Quotient.mk_surjective F.radical b
  rw [← Submodule.Quotient.mk_smul, F.quotientForm_mk,
    F.quotientForm_mk, F.smul_left]

theorem quotientForm_add_right (a b c : E ⧸ F.radical) :
    F.quotientForm a (b + c)
      = F.quotientForm a b + F.quotientForm a c := by
  obtain ⟨x, rfl⟩ :=
    Submodule.Quotient.mk_surjective F.radical a
  obtain ⟨y, rfl⟩ :=
    Submodule.Quotient.mk_surjective F.radical b
  obtain ⟨z, rfl⟩ :=
    Submodule.Quotient.mk_surjective F.radical c
  rw [← Submodule.Quotient.mk_add, F.quotientForm_mk,
    F.quotientForm_mk, F.quotientForm_mk, F.form_add_right]

theorem quotientForm_smul_right (r : ℂ) (a b : E ⧸ F.radical) :
    F.quotientForm a (r • b)
      = r * F.quotientForm a b := by
  obtain ⟨x, rfl⟩ :=
    Submodule.Quotient.mk_surjective F.radical a
  obtain ⟨y, rfl⟩ :=
    Submodule.Quotient.mk_surjective F.radical b
  rw [← Submodule.Quotient.mk_smul, F.quotientForm_mk,
    F.quotientForm_mk, F.form_smul_right]

theorem quotientForm_self_re_nonneg (a : E ⧸ F.radical) :
    0 ≤ (F.quotientForm a a).re :=
  F.rp _

/-- Positive definiteness on the quotient: the quotient
form is a genuine complex inner product (finite-dimensional
in the `Fin n` case below), not merely a seminorm. The
quotient by the radical is exactly what buys this. -/
theorem quotientForm_self_eq_zero_iff (a : E ⧸ F.radical) :
    F.quotientForm a a = 0 ↔ a = 0 := by
  obtain ⟨x, rfl⟩ :=
    Submodule.Quotient.mk_surjective F.radical a
  rw [F.quotientForm_mk, Submodule.Quotient.mk_eq_zero,
    F.mem_radical_iff_form_self_eq_zero]

/-- Finite-dimensionality of the reconstructed space:
on `Fin n → ℂ` the quotient has complex finrank at most
`n`. No completion is needed at finite level — and that
shortcut is precisely what the continuum cannot take. -/
theorem quotient_finrank_le {n : ℕ}
    (G : OSComplexRPForm (Fin n → ℂ)) :
    Module.finrank ℂ ((Fin n → ℂ) ⧸ G.radical) ≤ n := by
  calc Module.finrank ℂ ((Fin n → ℂ) ⧸ G.radical)
      ≤ Module.finrank ℂ (Fin n → ℂ) :=
        Submodule.finrank_quotient_le _
    _ = n := by
        rw [Module.finrank_fintype_fun_eq_card]
        simp

/-- Completion, finite-dimensional piece: the quotient is
linearly isomorphic to `Fin k → ℂ` for some `k ≤ n`, and
that model is complete — completion adds nothing at
finite level. Linear model only: no isometry between the
quotient form and the standard inner product is claimed,
and no infinite-dimensional completion is constructed. -/
theorem quotient_complete_model {n : ℕ}
    (G : OSComplexRPForm (Fin n → ℂ)) :
    ∃ k ≤ n, Nonempty (((Fin n → ℂ) ⧸ G.radical)
        ≃ₗ[ℂ] (Fin k → ℂ))
      ∧ CompleteSpace (Fin k → ℂ) := by
  refine ⟨Module.finrank ℂ ((Fin n → ℂ) ⧸ G.radical),
    G.quotient_finrank_le, ⟨?_⟩, inferInstance⟩
  exact (Module.finBasis ℂ ((Fin n → ℂ) ⧸ G.radical)).repr.trans
    (Finsupp.linearEquivFunOnFinite ℂ ℂ _)

theorem form_sum_left {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (c : ι → ℂ) (v : ι → E) (y : E) :
    F.form (∑ i ∈ s, c i • v i) y
      = ∑ i ∈ s, star (c i) * F.form (v i) y := by
  induction s using Finset.induction with
  | empty => simp [F.form_zero_left]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        F.add_left, F.smul_left, ih]

theorem form_sum_right {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (c : ι → ℂ) (v : ι → E) (x : E) :
    F.form x (∑ i ∈ s, c i • v i)
      = ∑ i ∈ s, c i * F.form x (v i) := by
  induction s using Finset.induction with
  | empty => simp [F.form_zero_right]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        F.form_add_right, F.form_smul_right, ih]

/-- The complex Gram sum is the diagonal value on the
corresponding combination. -/
theorem gram_eq_form {m : ℕ} (c : Fin m → ℂ) (v : Fin m → E) :
    (∑ i, ∑ j, star (c i) * c j * F.form (v i) (v j))
      = F.form (∑ i, c i • v i) (∑ i, c i • v i) := by
  rw [F.form_sum_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [F.form_sum_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Reflection positivity `⇒` every finite complex Gram
matrix is positive semidefinite: the Gram quadratic form
is a nonnegative real. -/
theorem gram_psd {m : ℕ} (c : Fin m → ℂ) (v : Fin m → E) :
    0 ≤ (∑ i, ∑ j,
      star (c i) * c j * F.form (v i) (v j)).re := by
  rw [F.gram_eq_form]
  exact F.rp _

theorem gram_im_eq_zero {m : ℕ} (c : Fin m → ℂ)
    (v : Fin m → E) :
    (∑ i, ∑ j,
      star (c i) * c j * F.form (v i) (v j)).im = 0 := by
  rw [F.gram_eq_form]
  exact F.form_self_im _

/-! ## Transfer: Euclidean time-translation shadow -/

/-- A self-adjoint transfer preserves the radical, so it
can descend to the reconstructed quotient. -/
theorem transfer_mem_radical (T : E →ₗ[ℂ] E)
    (hT : ∀ x y, F.form (T x) y = F.form x (T y))
    {x : E} (hx : x ∈ F.radical) : T x ∈ F.radical := by
  intro y
  rw [hT]
  exact hx (T y)

/-- The descended transfer on the quotient, via
representatives; `quotientTransfer_mk` shows it is the
class-level map `[x] ↦ [T x]`. -/
noncomputable def quotientTransfer (T : E →ₗ[ℂ] E)
    (a : E ⧸ F.radical) : E ⧸ F.radical :=
  Submodule.Quotient.mk (T (F.quotientRep a))

theorem quotientTransfer_mk (T : E →ₗ[ℂ] E)
    (hT : ∀ x y, F.form (T x) y = F.form x (T y)) (x : E) :
    F.quotientTransfer T (Submodule.Quotient.mk x)
      = Submodule.Quotient.mk (T x) := by
  rw [quotientTransfer, Submodule.Quotient.eq]
  have hsub : F.quotientRep (Submodule.Quotient.mk x) - x
      ∈ F.radical :=
    (Submodule.Quotient.eq F.radical).mp
      (F.mk_quotientRep _)
  have h := F.transfer_mem_radical T hT hsub
  rwa [map_sub] at h

theorem quotientTransfer_add (T : E →ₗ[ℂ] E)
    (hT : ∀ x y, F.form (T x) y = F.form x (T y))
    (a b : E ⧸ F.radical) :
    F.quotientTransfer T (a + b)
      = F.quotientTransfer T a + F.quotientTransfer T b := by
  obtain ⟨x, rfl⟩ :=
    Submodule.Quotient.mk_surjective F.radical a
  obtain ⟨y, rfl⟩ :=
    Submodule.Quotient.mk_surjective F.radical b
  rw [← Submodule.Quotient.mk_add, F.quotientTransfer_mk T hT,
    F.quotientTransfer_mk T hT, F.quotientTransfer_mk T hT,
    map_add, Submodule.Quotient.mk_add]

theorem quotientTransfer_smul (T : E →ₗ[ℂ] E)
    (hT : ∀ x y, F.form (T x) y = F.form x (T y))
    (r : ℂ) (a : E ⧸ F.radical) :
    F.quotientTransfer T (r • a)
      = r • F.quotientTransfer T a := by
  obtain ⟨x, rfl⟩ :=
    Submodule.Quotient.mk_surjective F.radical a
  rw [← Submodule.Quotient.mk_smul,
    F.quotientTransfer_mk T hT, F.quotientTransfer_mk T hT,
    map_smul, Submodule.Quotient.mk_smul]

/-- Contraction at every iterate: the transfer semigroup
never increases the RP seminorm. Finite shadow of
`‖e^{-tH}‖ ≤ 1` for `H ≥ 0`. -/
theorem transfer_iterate_contraction (T : E →ₗ[ℂ] E)
    (hcontr : ∀ x, (F.form (T x) (T x)).re
      ≤ (F.form x x).re)
    (k : ℕ) (x : E) :
    (F.form (T^[k] x) (T^[k] x)).re ≤ (F.form x x).re := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans (hcontr _) ih

theorem transfer_iterate_step_le (T : E →ₗ[ℂ] E)
    (hcontr : ∀ x, (F.form (T x) (T x)).re
      ≤ (F.form x x).re)
    (k : ℕ) (x : E) :
    (F.form (T^[k + 1] x) (T^[k + 1] x)).re
      ≤ (F.form (T^[k] x) (T^[k] x)).re := by
  rw [Function.iterate_succ_apply']
  exact hcontr _

/-- Semigroup law: translating by `m + n` steps is
translating by `n` then by `m`. -/
theorem transfer_semigroup (T : E →ₗ[ℂ] E) (m n : ℕ)
    (x : E) : T^[m + n] x = T^[m] (T^[n] x) :=
  Function.iterate_add_apply T m n x

theorem quotientTransfer_iterate_mk (T : E →ₗ[ℂ] E)
    (hT : ∀ x y, F.form (T x) y = F.form x (T y))
    (k : ℕ) (x : E) :
    (F.quotientTransfer T)^[k]
        (Submodule.Quotient.mk x)
      = Submodule.Quotient.mk (T^[k] x) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih,
        F.quotientTransfer_mk T hT,
        ← Function.iterate_succ_apply' (⇑T) k x]

theorem quotientTransfer_contraction (T : E →ₗ[ℂ] E)
    (hT : ∀ x y, F.form (T x) y = F.form x (T y))
    (hcontr : ∀ x, (F.form (T x) (T x)).re
      ≤ (F.form x x).re)
    (a : E ⧸ F.radical) :
    (F.quotientForm (F.quotientTransfer T a)
        (F.quotientTransfer T a)).re
      ≤ (F.quotientForm a a).re := by
  obtain ⟨x, rfl⟩ :=
    Submodule.Quotient.mk_surjective F.radical a
  rw [F.quotientTransfer_mk T hT, F.quotientForm_mk,
    F.quotientForm_mk]
  exact hcontr x

/-- Positivity descends: `0 ≤ re ⟨a, T a⟩` on the
quotient, the finite spectral condition `H ≥ 0` in
transfer form. -/
theorem quotientTransfer_pos (T : E →ₗ[ℂ] E)
    (hT : ∀ x y, F.form (T x) y = F.form x (T y))
    (hpos : ∀ x, 0 ≤ (F.form x (T x)).re)
    (a : E ⧸ F.radical) :
    0 ≤ (F.quotientForm a (F.quotientTransfer T a)).re := by
  obtain ⟨x, rfl⟩ :=
    Submodule.Quotient.mk_surjective F.radical a
  rw [F.quotientTransfer_mk T hT, F.quotientForm_mk]
  exact hpos x

theorem quotientTransfer_self_adjoint (T : E →ₗ[ℂ] E)
    (hT : ∀ x y, F.form (T x) y = F.form x (T y))
    (a b : E ⧸ F.radical) :
    F.quotientForm (F.quotientTransfer T a) b
      = F.quotientForm a (F.quotientTransfer T b) := by
  obtain ⟨x, rfl⟩ :=
    Submodule.Quotient.mk_surjective F.radical a
  obtain ⟨y, rfl⟩ :=
    Submodule.Quotient.mk_surjective F.radical b
  rw [F.quotientTransfer_mk T hT,
    F.quotientTransfer_mk T hT, F.quotientForm_mk,
    F.quotientForm_mk]
  exact hT x y

end OSComplexRPForm

/-! ## Diagonal model: weights and transfer multipliers -/

/-- Diagonal complex RP form from nonnegative real
weights — the finite Gram form of modes with weights
`w i`. -/
def osComplexDiagForm {n : ℕ} (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) : OSComplexRPForm (Fin n → ℂ) where
  form x y := ∑ i, (w i : ℂ) * star (x i) * y i
  conj_symm x y := by
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [star_mul, Complex.star_def,
      Complex.conj_conj, Complex.conj_ofReal]
    ring
  add_left x y z := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [Pi.add_apply, star_add]
    ring
  smul_left r x y := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Pi.smul_apply, smul_eq_mul, star_mul]
    ring
  rp x := by
    have heq : (∑ i, (w i : ℂ) * star (x i) * x i)
        = ((∑ i, w i * ‖x i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hsa : star (x i) * x i
          = ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def]
        rw [Complex.conj_mul']; simp only [Complex.ofReal_pow]
      calc (w i : ℂ) * star (x i) * x i
          = (w i : ℂ) * (star (x i) * x i) := by ring
        _ = ((w i * ‖x i‖ ^ 2 : ℝ) : ℂ) := by
            rw [hsa]
            push_cast
            ring
    rw [heq]
    simp only [Complex.ofReal_re]
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (hw i) (sq_nonneg _)

theorem osComplexDiagForm_apply {n : ℕ} (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (x y : Fin n → ℂ) :
    (osComplexDiagForm w hw).form x y
      = ∑ i, (w i : ℂ) * star (x i) * y i :=
  rfl

theorem osComplexDiagForm_self_re {n : ℕ}
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (x : Fin n → ℂ) :
    ((osComplexDiagForm w hw).form x x).re
      = ∑ i, w i * ‖x i‖ ^ 2 := by
  have heq : (osComplexDiagForm w hw).form x x
      = ((∑ i, w i * ‖x i‖ ^ 2 : ℝ) : ℂ) := by
    rw [osComplexDiagForm_apply, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hsa : star (x i) * x i
        = ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def]
      rw [Complex.conj_mul']; simp only [Complex.ofReal_pow]
    calc (w i : ℂ) * star (x i) * x i
        = (w i : ℂ) * (star (x i) * x i) := by ring
      _ = ((w i * ‖x i‖ ^ 2 : ℝ) : ℂ) := by
          rw [hsa]
          push_cast
          ring
  rw [heq]
  simp only [Complex.ofReal_re]

/-- The diagonal null space, exactly: a mode contributes
to the radical iff its weight or its component vanishes.
The quotient therefore keeps precisely the
positive-weight modes. -/
theorem osComplexDiagForm_self_re_eq_zero_iff {n : ℕ}
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (x : Fin n → ℂ) :
    ((osComplexDiagForm w hw).form x x).re = 0
      ↔ ∀ i, w i = 0 ∨ x i = 0 := by
  rw [osComplexDiagForm_self_re,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      mul_nonneg (hw i) (sq_nonneg _))]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with hw0 | hx0
    · exact Or.inl hw0
    · right
      have : ‖x i‖ = 0 := by
        simpa using hx0
      exact norm_eq_zero.mp this
  · intro h i _
    rcases h i with hw0 | hx0
    · simp [hw0]
    · simp [hx0]

/-- Diagonal transfer semigroup: mode `i` is damped by
`(r i)^k` after `k` Euclidean time steps — finite
`e^{-k a E i}` with `r i = e^{-a E i}`. -/
def osComplexDiagTransfer {n : ℕ} (r : Fin n → ℝ) (k : ℕ)
    (x : Fin n → ℂ) : Fin n → ℂ :=
  fun i => Complex.ofReal ((r i) ^ k) * x i

theorem osComplexDiagTransfer_zero {n : ℕ} (r : Fin n → ℝ)
    (x : Fin n → ℂ) : osComplexDiagTransfer r 0 x = x := by
  funext i
  simp [osComplexDiagTransfer]

theorem osComplexDiagTransfer_add {n : ℕ} (r : Fin n → ℝ)
    (m k : ℕ) (x : Fin n → ℂ) :
    osComplexDiagTransfer r (m + k) x
      = osComplexDiagTransfer r m
        (osComplexDiagTransfer r k x) := by
  funext i
  simp only [osComplexDiagTransfer, pow_add, Complex.ofReal_mul]
  ring

/-- The diagonal transfer is self-adjoint for the diagonal
form (real multipliers), so it descends to the quotient. -/
theorem osComplexDiagTransfer_self_adjoint {n : ℕ}
    (w r : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x y : Fin n → ℂ) :
    (osComplexDiagForm w hw).form
        (osComplexDiagTransfer r 1 x) y
      = (osComplexDiagForm w hw).form x
        (osComplexDiagTransfer r 1 y) := by
  rw [osComplexDiagForm_apply, osComplexDiagForm_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [osComplexDiagTransfer, pow_one, star_mul,
    Complex.star_def, Complex.conj_ofReal]
  ring

/-- Diagonal contraction: multipliers in `[0, 1]` never
increase the weighted form, at any number of steps. -/
theorem osComplexDiagTransfer_contraction {n : ℕ}
    (w r : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (k : ℕ)
    (x : Fin n → ℂ) :
    ((osComplexDiagForm w hw).form
        (osComplexDiagTransfer r k x)
        (osComplexDiagTransfer r k x)).re
      ≤ ((osComplexDiagForm w hw).form x x).re := by
  rw [osComplexDiagForm_self_re, osComplexDiagForm_self_re]
  apply Finset.sum_le_sum
  intro i _
  have hrk0 : 0 ≤ (r i) ^ k := pow_nonneg (hr i).1 k
  have hrk1 : (r i) ^ k ≤ 1 :=
    pow_le_one₀ (hr i).1 (hr i).2
  have hnorm : ‖osComplexDiagTransfer r k x i‖ ^ 2
      = ((r i) ^ k) ^ 2 * ‖x i‖ ^ 2 := by
    simp only [osComplexDiagTransfer, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hrk0, mul_pow]
  rw [hnorm]
  have hsq : ((r i) ^ k) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hrk1)
      (show (0 : ℝ) ≤ 1 + (r i) ^ k by positivity)]
  calc w i * (((r i) ^ k) ^ 2 * ‖x i‖ ^ 2)
      = ((r i) ^ k) ^ 2 * (w i * ‖x i‖ ^ 2) := by ring
    _ ≤ 1 * (w i * ‖x i‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hsq
          (mul_nonneg (hw i) (sq_nonneg _))
    _ = w i * ‖x i‖ ^ 2 := by ring

theorem osComplexDiagTransfer_pos {n : ℕ}
    (w r : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (x : Fin n → ℂ) :
    0 ≤ ((osComplexDiagForm w hw).form x
      (osComplexDiagTransfer r 1 x)).re := by
  have heq : (osComplexDiagForm w hw).form x
        (osComplexDiagTransfer r 1 x)
      = ((∑ i, w i * (r i * ‖x i‖ ^ 2) : ℝ) : ℂ) := by
    rw [osComplexDiagForm_apply, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hsa : star (x i) * x i
        = ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def]
      rw [Complex.conj_mul']; simp only [Complex.ofReal_pow]
    simp only [osComplexDiagTransfer, pow_one]
    calc (w i : ℂ) * star (x i) * ((r i : ℂ) * x i)
        = ((w i * r i : ℝ) : ℂ) * (star (x i) * x i) := by
          push_cast
          ring
      _ = ((w i * (r i * ‖x i‖ ^ 2) : ℝ) : ℂ) := by
          rw [hsa]
          push_cast
          ring
  rw [heq]
  simp only [Complex.ofReal_re]
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (hw i)
    (mul_nonneg (hr i).1 (sq_nonneg _))

/-- Long Euclidean time: the transfer semigroup converges
coordinatewise to the projection onto zero-energy modes
(`r i = 1`); every positive-energy mode (`r i < 1`) is
damped to zero. Finite shadow of vacuum projection. -/
theorem osComplexDiagTransfer_tendsto {n : ℕ}
    (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (x : Fin n → ℂ) (i : Fin n) :
    Tendsto (fun k => osComplexDiagTransfer r k x i) atTop
      (𝓝 (if r i = 1 then x i else 0)) := by
  by_cases h1 : r i = 1
  · simp [osComplexDiagTransfer, h1]
  · have hrlt : r i < 1 := lt_of_le_of_ne (hr i).2 h1
    have hreal : Tendsto (fun k => (r i) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (hr i).1 hrlt
    have hcomplex : Tendsto (fun k => Complex.ofReal ((r i) ^ k))
        atTop (𝓝 0) := by
      have h := (Complex.continuous_ofReal.tendsto 0).comp
        hreal
      exact h
    have h := hcomplex.mul_const (x i)
    simpa [osComplexDiagTransfer, h1] using h

/-! ## Kills: no hypothesis can drop -/

/-- Kill: reflection positivity cannot drop. The negated
form on `ℂ` is Hermitian sesquilinear but its diagonal
real part is negative at `1`, so it is not RP data and no
PSD Gram or quotient inner product comes from it. -/
theorem not_complex_rp_neg :
    ¬ ∀ z : ℂ, 0 ≤ (-(star z * z)).re := by
  intro h
  have h1 := h 1
  norm_num at h1

/-- Non-Hermitian perturbation of the standard form on
`ℂ`: sesquilinear, nonnegative diagonal real part, but
not Hermitian. -/
def osComplexNonHermitianForm (x y : ℂ) : ℂ :=
  (1 + Complex.I) * star x * y

theorem osComplexNonHermitianForm_self_re_nonneg (x : ℂ) :
    0 ≤ (osComplexNonHermitianForm x x).re := by
  have hsa : star x * x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def]
    rw [Complex.conj_mul']; simp only [Complex.ofReal_pow]
  have heq : osComplexNonHermitianForm x x
      = (1 + Complex.I) * ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [osComplexNonHermitianForm]
    calc (1 + Complex.I) * star x * x
        = (1 + Complex.I) * (star x * x) := by ring
      _ = (1 + Complex.I) * ((‖x‖ ^ 2 : ℝ) : ℂ) := by
          rw [hsa]
  rw [heq]
  have hre : ((1 + Complex.I)
      * ((‖x‖ ^ 2 : ℝ) : ℂ)).re = ‖x‖ ^ 2 := by
    simp only [Complex.mul_re, Complex.add_re,
      Complex.one_re, Complex.I_re, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [hre]
  positivity

/-- Kill: Hermitian symmetry cannot drop. Nonnegative
diagonal real part alone does not give a Hermitian
quotient form: the value at `(1, 1)` is `1 + i`, whose
conjugate is `1 - i`. -/
theorem osComplexNonHermitianForm_not_hermitian :
    ¬ ∀ x y : ℂ, osComplexNonHermitianForm x y
      = star (osComplexNonHermitianForm y x) := by
  intro h
  have h11 := h 1 1
  simp only [osComplexNonHermitianForm, star_one, mul_one,
    Complex.star_def] at h11
  have him := congrArg Complex.im h11
  norm_num [Complex.conj_im, Complex.add_im] at him

/-- Kill: contraction cannot drop. Multiplier `2` is a
positive self-adjoint transfer but quadruples the form,
so it is not a Euclidean time-translation contraction. -/
theorem osComplexDiagTransfer_two_not_contraction :
    ¬ ((osComplexDiagForm (fun _ : Fin 1 => 1)
          (fun _ => zero_le_one)).form
        (osComplexDiagTransfer (fun _ => 2) 1 (fun _ => 1))
        (osComplexDiagTransfer (fun _ => 2) 1
          (fun _ => 1))).re
      ≤ ((osComplexDiagForm (fun _ : Fin 1 => 1)
          (fun _ => zero_le_one)).form
        (fun _ => 1) (fun _ => 1)).re := by
  rw [osComplexDiagForm_self_re, osComplexDiagForm_self_re]
  norm_num [osComplexDiagTransfer, Finset.sum]

/-- Kill: transfer positivity cannot drop. Multiplier
`-1` preserves the form (an isometry) but
`re (form x (T x)) = -1 < 0`: it is a reflection, not a
positive Euclidean transfer, and has no vacuum-projection
limit. -/
theorem osComplexDiagTransfer_neg_one_not_pos :
    ¬ 0 ≤ ((osComplexDiagForm (fun _ : Fin 1 => 1)
          (fun _ => zero_le_one)).form
        (fun _ => 1)
        (osComplexDiagTransfer (fun _ => -1) 1
          (fun _ => 1))).re := by
  rw [osComplexDiagForm_apply]
  norm_num [osComplexDiagTransfer, Finset.sum]

/-! ## Headline pin -/

/-- Headline pin, scoped fence on its face: complex finite
OS quotient pieces — Hermitian sesquilinear RP form gives
PSD complex Gram sums and a positive-definite quotient
inner product of complex finrank at most `n`, linearly
modeled on a complete `Fin k → ℂ` (`k ≤ n`, completion
adds nothing at finite level); a positive self-adjoint
contracting transfer descends to the quotient and iterates
as a contraction semigroup; the diagonal model is explicit
with vacuum-projection limit; RP, Hermitian symmetry,
contraction, and transfer positivity each cannot drop.
NO CLAIM, dials 1/4: this is not the OS reconstruction
theorem, not continuum reconstruction, not E0/E1/E3/E4 at
spacetime level, not infinite-dimensional completion, not
analytic continuation or Wightman functions, not continuum
QFT/Yang--Mills/Clay. -/
theorem complex_os_quotient_seat_pin {n m : ℕ}
    (F : OSComplexRPForm (Fin n → ℂ))
    (T : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (hT : ∀ x y, F.form (T x) y = F.form x (T y))
    (hpos : ∀ x, 0 ≤ (F.form x (T x)).re)
    (hcontr : ∀ x, (F.form (T x) (T x)).re
      ≤ (F.form x x).re)
    (c : Fin m → ℂ) (v : Fin m → (Fin n → ℂ))
    (w r : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (x : Fin n → ℂ)
    (i : Fin n) :
    (0 ≤ (∑ a, ∑ b,
        star (c a) * c b * F.form (v a) (v b)).re)
      ∧ (∑ a, ∑ b,
          star (c a) * c b * F.form (v a) (v b)).im = 0
      ∧ (∀ a : (Fin n → ℂ) ⧸ F.radical,
          F.quotientForm a a = 0 ↔ a = 0)
      ∧ Module.finrank ℂ ((Fin n → ℂ) ⧸ F.radical) ≤ n
      ∧ (∃ k ≤ n, Nonempty (((Fin n → ℂ) ⧸ F.radical)
            ≃ₗ[ℂ] (Fin k → ℂ))
          ∧ CompleteSpace (Fin k → ℂ))
      ∧ (∀ k, (F.form (T^[k] x) (T^[k] x)).re
          ≤ (F.form x x).re)
      ∧ (∀ a : (Fin n → ℂ) ⧸ F.radical,
          (F.quotientForm (F.quotientTransfer T a)
              (F.quotientTransfer T a)).re
            ≤ (F.quotientForm a a).re
          ∧ 0 ≤ (F.quotientForm a
              (F.quotientTransfer T a)).re)
      ∧ (∀ k, ((osComplexDiagForm w hw).form
            (osComplexDiagTransfer r k x)
            (osComplexDiagTransfer r k x)).re
          ≤ ((osComplexDiagForm w hw).form x x).re)
      ∧ Tendsto (fun k => osComplexDiagTransfer r k x i)
          atTop (𝓝 (if r i = 1 then x i else 0))
      ∧ (¬ ∀ z : ℂ, 0 ≤ (-(star z * z)).re)
      ∧ (¬ ∀ a b : ℂ, osComplexNonHermitianForm a b
          = star (osComplexNonHermitianForm b a)) := by
  refine ⟨F.gram_psd c v, F.gram_im_eq_zero c v,
    fun a => F.quotientForm_self_eq_zero_iff a,
    F.quotient_finrank_le, F.quotient_complete_model,
    fun k => F.transfer_iterate_contraction T hcontr k x,
    fun a => ⟨F.quotientTransfer_contraction T hT hcontr a,
      F.quotientTransfer_pos T hT hpos a⟩,
    fun k => osComplexDiagTransfer_contraction w r hw hr k x,
    osComplexDiagTransfer_tendsto r hr x i,
    not_complex_rp_neg,
    osComplexNonHermitianForm_not_hermitian⟩

end ThetLogos
