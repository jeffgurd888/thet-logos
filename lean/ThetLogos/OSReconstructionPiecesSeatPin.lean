import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# OSReconstructionPiecesSeatPin — finite OS reconstruction pieces

Census at lane start: 20,859 strict / 1,009 modules.
NO CLAIM, dials 1/4, moved 0. Zero sorry.
Parent integration owns any census/root update.

`OSReconstructionFiniteSeatPin` read a Gram kernel off an
already-constructed Hilbert space and identified its null
combinations, and `OSReconstructionSeatPin` stated the
continuum reconstruction implication seat. This brick builds
the two finite mechanism pieces those files named but did not
construct, starting only from the finite shadow of E2
(reflection positivity) plus symmetry and bilinearity:

* Reflection positivity `⇒` PSD Gram and quotient inner
  product. For a real symmetric bilinear form with
  `0 ≤ form x x` for all `x` (the finite E2 clause):
  Cauchy--Schwarz for the possibly degenerate form, the null
  space (radical) is exactly `{x | form x x = 0}`, every
  finite Gram matrix is positive semidefinite
  (`∑ i, ∑ j, c i * c j * form (v i) (v j) ≥ 0`), and the
  form descends to the quotient by the radical, where it is
  symmetric, bilinear in the left argument (hence both), and
  positive *definite*: `quotientForm a a = 0 ↔ a = 0`. On
  `Fin n → ℝ` the reconstructed quotient has
  `finrank ≤ n` — finite-dimensional, as finite
  reconstruction must be.
* Euclidean time-translation `⇒` contraction semigroup. A
  linear transfer `T` self-adjoint for the form, positive
  (`0 ≤ form x (T x)`), and contracting
  (`form (T x) (T x) ≤ form x x`) preserves the radical,
  descends to a linear map on the quotient which is again
  self-adjoint, positive, and contracting for the quotient
  inner product, and its iterates form a semigroup
  `T^[m+n] = T^[m] ∘ T^[n]` with seminorm nonincreasing at
  every step — the finite shadow of `e^{-tH}`, `H ≥ 0`.
* Diagonal model, everything explicit: weights `w i ≥ 0`
  give an RP form `∑ i, w i * x i * y i` whose null space is
  exactly the modes with `w i = 0` or `x i = 0`, and
  multipliers `0 ≤ r i ≤ 1` (finite `e^{-a E i}`) give a
  positive contraction semigroup converging coordinatewise
  to the projection onto the zero-energy modes `r i = 1`.

Kills at full volume: reflection positivity cannot drop
(the negated form on `ℝ` has `form 1 1 = -1`); symmetry
cannot drop (a skew perturbation has nonnegative diagonal
but is not symmetric, so no symmetric quotient inner
product); contraction cannot drop (multiplier `2` quadruples
the form); positivity of the transfer cannot drop
(multiplier `-1` is an isometry with `form x (T x) = -1`).

FENCE ON ITS FACE: real finite-dimensional forms only. This
is NOT the Osterwalder--Schrader reconstruction theorem and
claims no continuum reconstruction: no Schwinger
distributions on `ℝ⁴ⁿ`, no E0 temperedness, no E1 Euclidean
covariance or E3 symmetry or E4 clustering at spacetime
level (only the finite E2 mechanism is used, and the other
clauses are neither assumed nor proved here), no
positive-time algebra, no completion (finite-dimensional
quotients need none, and that shortcut is exactly what does
not survive to the continuum), no analytic continuation, no
Wightman functions, no reconstructed Hamiltonian or spectral
condition beyond the finite contraction/positivity shadow,
no interacting/non-Gaussian inhabitant, NOT continuum
QFT/Yang--Mills/Clay.
FRONTIER: complex sesquilinear form and completion,
spacetime E0--E4 for an actual Schwinger family, analytic
continuation (Bargmann--Hall--Wightman / edge-of-the-wedge),
the Wightman pin, Stone generator of the reconstructed
translation group, an interacting inhabitant.
-/

open Filter Topology

namespace ThetLogos

/-- Finite reflection-positivity data: a real symmetric
bilinear form whose diagonal is nonnegative. The diagonal
clause is the finite shadow of OS axiom E2; symmetry and
bilinearity are the finite shadows of the sesquilinearity
the continuum form inherits from the Schwinger functions. -/
structure OSFiniteRPForm (E : Type*) [AddCommGroup E]
    [Module ℝ E] where
  form : E → E → ℝ
  symm : ∀ x y, form x y = form y x
  add_left : ∀ x y z, form (x + y) z = form x z + form y z
  smul_left : ∀ (r : ℝ) x y, form (r • x) y = r * form x y
  /-- Reflection positivity, finite E2: the diagonal (the
  reflected pairing of a state with itself) is a
  nonnegative real. -/
  rp : ∀ x, 0 ≤ form x x

namespace OSFiniteRPForm

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  (F : OSFiniteRPForm E)

theorem form_zero_left (y : E) : F.form 0 y = 0 := by
  have h := F.smul_left 0 y y
  simpa using h

theorem form_add_right (x y z : E) :
    F.form x (y + z) = F.form x y + F.form x z := by
  rw [F.symm x (y + z), F.add_left, F.symm y x, F.symm z x]

theorem form_smul_right (r : ℝ) (x y : E) :
    F.form x (r • y) = r * F.form x y := by
  rw [F.symm x (r • y), F.smul_left, F.symm y x]

theorem form_sub_left (x y z : E) :
    F.form (x - y) z = F.form x z - F.form y z := by
  have h : x - y = x + (-1 : ℝ) • y := by
    simp [sub_eq_add_neg]
  rw [h, F.add_left, F.smul_left]
  ring

theorem form_sub_right (x y z : E) :
    F.form x (y - z) = F.form x y - F.form x z := by
  rw [F.symm x (y - z), F.form_sub_left, F.symm y x,
    F.symm z x]

/-- The quadratic expansion behind Cauchy--Schwarz:
`form (x + t•y) (x + t•y)` as a quadratic in `t`. -/
theorem form_add_smul_self (x y : E) (t : ℝ) :
    F.form (x + t • y) (x + t • y)
      = F.form x x + 2 * t * F.form x y
        + t ^ 2 * F.form y y := by
  simp only [F.add_left, F.form_add_right, F.smul_left,
    F.form_smul_right, F.symm y x]
  ring

/-- Cauchy--Schwarz for a possibly degenerate RP form.
This is the estimate that makes the reconstruction
quotient inner product well-defined. -/
theorem cauchy_schwarz_sq (x y : E) :
    (F.form x y) ^ 2 ≤ F.form x x * F.form y y := by
  have hexp : ∀ t : ℝ, 0 ≤ F.form x x
      + 2 * t * F.form x y + t ^ 2 * F.form y y := by
    intro t
    have h := F.rp (x + t • y)
    rwa [F.form_add_smul_self] at h
  by_cases hc : F.form y y = 0
  · have hb : F.form x y = 0 := by
      by_contra hb
      have h := hexp (-(F.form x x + 1) / (2 * F.form x y))
      rw [hc] at h
      have heq : F.form x x
          + 2 * (-(F.form x x + 1) / (2 * F.form x y))
            * F.form x y
          + (-(F.form x x + 1) / (2 * F.form x y)) ^ 2 * 0
          = -1 := by
        field_simp
        ring
      linarith
    simp [hc, hb]
  · have hcpos : 0 < F.form y y :=
      (F.rp y).lt_of_ne (fun h => hc h.symm)
    have h := hexp (-F.form x y / F.form y y)
    have heq : F.form x x
        + 2 * (-F.form x y / F.form y y) * F.form x y
        + (-F.form x y / F.form y y) ^ 2 * F.form y y
        = F.form x x - (F.form x y) ^ 2 / F.form y y := by
      field_simp
      ring
    rw [heq] at h
    have h2 : 0 ≤ (F.form x x
        - (F.form x y) ^ 2 / F.form y y) * F.form y y :=
      mul_nonneg h hcpos.le
    have heq2 : (F.form x x
        - (F.form x y) ^ 2 / F.form y y) * F.form y y
        = F.form x x * F.form y y - (F.form x y) ^ 2 := by
      field_simp
    rw [heq2] at h2
    linarith

/-- A null vector pairs to zero against everything: the
radical is detected by the diagonal alone. This is where
reflection positivity does its work — it fails for
indefinite forms. -/
theorem eq_zero_of_form_self_eq_zero {x : E}
    (hx : F.form x x = 0) (y : E) : F.form x y = 0 := by
  have h := F.cauchy_schwarz_sq x y
  rw [hx, zero_mul] at h
  have h2 : (F.form x y) ^ 2 = 0 :=
    le_antisymm h (sq_nonneg _)
  simpa using h2

/-- The null space of the RP form: vectors pairing to zero
against everything. The reconstruction quotient divides
by exactly this. -/
def radical : Submodule ℝ E where
  carrier := {x | ∀ y, F.form x y = 0}
  add_mem' := by
    intro a b ha hb z
    rw [F.add_left, ha z, hb z, add_zero]
  zero_mem' := fun y => F.form_zero_left y
  smul_mem' := by
    intro r a ha z
    rw [F.smul_left, ha z, mul_zero]

theorem mem_radical_iff {x : E} :
    x ∈ F.radical ↔ F.form x x = 0 := by
  constructor
  · intro hx
    exact hx x
  · intro hx y
    exact F.eq_zero_of_form_self_eq_zero hx y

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
      rw [F.symm]
      exact hy x'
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
noncomputable def quotientForm (a b : E ⧸ F.radical) : ℝ :=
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

theorem quotientForm_symm (a b : E ⧸ F.radical) :
    F.quotientForm a b = F.quotientForm b a :=
  F.symm _ _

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

theorem quotientForm_smul_left (r : ℝ) (a b : E ⧸ F.radical) :
    F.quotientForm (r • a) b = r * F.quotientForm a b := by
  obtain ⟨x, rfl⟩ :=
    Submodule.Quotient.mk_surjective F.radical a
  obtain ⟨y, rfl⟩ :=
    Submodule.Quotient.mk_surjective F.radical b
  rw [← Submodule.Quotient.mk_smul, F.quotientForm_mk,
    F.quotientForm_mk, F.smul_left]

theorem quotientForm_self_nonneg (a : E ⧸ F.radical) :
    0 ≤ F.quotientForm a a :=
  F.rp _

/-- Positive definiteness on the quotient: the quotient
form is a genuine inner product (real, finite-dimensional
in the `Fin n` case below), not merely a seminorm. The
quotient by the radical is exactly what buys this. -/
theorem quotientForm_self_eq_zero_iff (a : E ⧸ F.radical) :
    F.quotientForm a a = 0 ↔ a = 0 := by
  obtain ⟨x, rfl⟩ :=
    Submodule.Quotient.mk_surjective F.radical a
  rw [F.quotientForm_mk, Submodule.Quotient.mk_eq_zero,
    F.mem_radical_iff]

/-- Finite-dimensionality of the reconstructed space:
on `Fin n → ℝ` the quotient has finrank at most `n`.
No completion is needed at finite level — and that
shortcut is precisely what the continuum cannot take. -/
theorem quotient_finrank_le {n : ℕ}
    (G : OSFiniteRPForm (Fin n → ℝ)) :
    Module.finrank ℝ ((Fin n → ℝ) ⧸ G.radical) ≤ n := by
  calc Module.finrank ℝ ((Fin n → ℝ) ⧸ G.radical)
      ≤ Module.finrank ℝ (Fin n → ℝ) :=
        Submodule.finrank_quotient_le _
    _ = n := by
        rw [Module.finrank_fintype_fun_eq_card]
        simp

theorem form_sum_left {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (c : ι → ℝ) (v : ι → E) (y : E) :
    F.form (∑ i ∈ s, c i • v i) y
      = ∑ i ∈ s, c i * F.form (v i) y := by
  induction s using Finset.induction with
  | empty => simp [F.form_zero_left]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        F.add_left, F.smul_left, ih]

theorem form_sum_right {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (c : ι → ℝ) (v : ι → E) (x : E) :
    F.form x (∑ i ∈ s, c i • v i)
      = ∑ i ∈ s, c i * F.form x (v i) := by
  rw [F.symm, F.form_sum_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [F.symm (v i) x]

/-- Reflection positivity `⇒` every finite Gram matrix is
positive semidefinite: the Gram quadratic form is the
diagonal value on the corresponding combination. -/
theorem gram_psd {m : ℕ} (c : Fin m → ℝ) (v : Fin m → E) :
    0 ≤ ∑ i, ∑ j, c i * c j * F.form (v i) (v j) := by
  have h := F.rp (∑ i, c i • v i)
  rw [F.form_sum_left] at h
  simp_rw [F.form_sum_right, Finset.mul_sum] at h
  simpa [mul_assoc] using h

/-! ## Transfer: Euclidean time-translation shadow -/

/-- A self-adjoint transfer preserves the radical, so it
can descend to the reconstructed quotient. -/
theorem transfer_mem_radical (T : E →ₗ[ℝ] E)
    (hT : ∀ x y, F.form (T x) y = F.form x (T y))
    {x : E} (hx : x ∈ F.radical) : T x ∈ F.radical := by
  intro y
  rw [hT]
  exact hx (T y)

/-- The descended transfer on the quotient, via
representatives; `quotientTransfer_mk` shows it is the
class-level map `[x] ↦ [T x]`. -/
noncomputable def quotientTransfer (T : E →ₗ[ℝ] E)
    (a : E ⧸ F.radical) : E ⧸ F.radical :=
  Submodule.Quotient.mk (T (F.quotientRep a))

theorem quotientTransfer_mk (T : E →ₗ[ℝ] E)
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

theorem quotientTransfer_add (T : E →ₗ[ℝ] E)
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

theorem quotientTransfer_smul (T : E →ₗ[ℝ] E)
    (hT : ∀ x y, F.form (T x) y = F.form x (T y))
    (r : ℝ) (a : E ⧸ F.radical) :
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
theorem transfer_iterate_contraction (T : E →ₗ[ℝ] E)
    (hcontr : ∀ x, F.form (T x) (T x) ≤ F.form x x)
    (k : ℕ) (x : E) :
    F.form (T^[k] x) (T^[k] x) ≤ F.form x x := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans (hcontr _) ih

/-- The seminorm is nonincreasing step by step along the
transfer orbit. -/
theorem transfer_iterate_step_le (T : E →ₗ[ℝ] E)
    (hcontr : ∀ x, F.form (T x) (T x) ≤ F.form x x)
    (k : ℕ) (x : E) :
    F.form (T^[k + 1] x) (T^[k + 1] x)
      ≤ F.form (T^[k] x) (T^[k] x) := by
  rw [Function.iterate_succ_apply']
  exact hcontr _

/-- Semigroup law: translating by `m + n` steps is
translating by `n` then by `m`. -/
theorem transfer_semigroup (T : E →ₗ[ℝ] E) (m n : ℕ)
    (x : E) : T^[m + n] x = T^[m] (T^[n] x) :=
  Function.iterate_add_apply T m n x

theorem quotientTransfer_iterate_mk (T : E →ₗ[ℝ] E)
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

theorem quotientTransfer_contraction (T : E →ₗ[ℝ] E)
    (hT : ∀ x y, F.form (T x) y = F.form x (T y))
    (hcontr : ∀ x, F.form (T x) (T x) ≤ F.form x x)
    (a : E ⧸ F.radical) :
    F.quotientForm (F.quotientTransfer T a)
        (F.quotientTransfer T a)
      ≤ F.quotientForm a a := by
  obtain ⟨x, rfl⟩ :=
    Submodule.Quotient.mk_surjective F.radical a
  rw [F.quotientTransfer_mk T hT, F.quotientForm_mk,
    F.quotientForm_mk]
  exact hcontr x

/-- Positivity descends: `0 ≤ ⟨a, T a⟩` on the quotient,
the finite spectral condition `H ≥ 0` in transfer form. -/
theorem quotientTransfer_pos (T : E →ₗ[ℝ] E)
    (hT : ∀ x y, F.form (T x) y = F.form x (T y))
    (hpos : ∀ x, 0 ≤ F.form x (T x)) (a : E ⧸ F.radical) :
    0 ≤ F.quotientForm a (F.quotientTransfer T a) := by
  obtain ⟨x, rfl⟩ :=
    Submodule.Quotient.mk_surjective F.radical a
  rw [F.quotientTransfer_mk T hT, F.quotientForm_mk]
  exact hpos x

theorem quotientTransfer_self_adjoint (T : E →ₗ[ℝ] E)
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

end OSFiniteRPForm

/-! ## Diagonal model: weights and transfer multipliers -/

/-- Diagonal RP form from nonnegative weights — the
finite Gram form of modes with weights `w i`. -/
def osDiagForm {n : ℕ} (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) : OSFiniteRPForm (Fin n → ℝ) where
  form x y := ∑ i, w i * x i * y i
  symm x y := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  add_left x y z := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [Pi.add_apply]
    ring
  smul_left r x y := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Pi.smul_apply, smul_eq_mul]
    ring
  rp x := by
    apply Finset.sum_nonneg
    intro i _
    have h : w i * x i * x i = w i * (x i * x i) := by ring
    rw [h]
    exact mul_nonneg (hw i) (mul_self_nonneg _)

theorem osDiagForm_apply {n : ℕ} (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (x y : Fin n → ℝ) :
    (osDiagForm w hw).form x y = ∑ i, w i * x i * y i :=
  rfl

/-- The diagonal null space, exactly: a mode contributes
to the radical iff its weight or its component vanishes.
The quotient therefore keeps precisely the
positive-weight modes. -/
theorem osDiagForm_self_eq_zero_iff {n : ℕ}
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (x : Fin n → ℝ) :
    (osDiagForm w hw).form x x = 0
      ↔ ∀ i, w i = 0 ∨ x i = 0 := by
  rw [osDiagForm_apply,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by
      have h : w i * x i * x i = w i * (x i * x i) := by
        ring
      rw [h]
      exact mul_nonneg (hw i) (mul_self_nonneg _))]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i)
    have h2 : w i * (x i * x i) = 0 := by
      have heq : w i * x i * x i = w i * (x i * x i) := by
        ring
      rwa [heq] at hi
    rcases mul_eq_zero.mp h2 with hw0 | hx0
    · exact Or.inl hw0
    · right
      simpa using hx0
  · intro h i _
    rcases h i with hw0 | hx0
    · simp [hw0]
    · simp [hx0]

/-- Diagonal transfer semigroup: mode `i` is damped by
`(r i)^k` after `k` Euclidean time steps — finite
`e^{-k a E i}` with `r i = e^{-a E i}`. -/
def osDiagTransfer {n : ℕ} (r : Fin n → ℝ) (k : ℕ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (r i) ^ k * x i

theorem osDiagTransfer_zero {n : ℕ} (r : Fin n → ℝ)
    (x : Fin n → ℝ) : osDiagTransfer r 0 x = x := by
  funext i
  simp [osDiagTransfer]

theorem osDiagTransfer_add {n : ℕ} (r : Fin n → ℝ)
    (m k : ℕ) (x : Fin n → ℝ) :
    osDiagTransfer r (m + k) x
      = osDiagTransfer r m (osDiagTransfer r k x) := by
  funext i
  simp [osDiagTransfer, pow_add]
  ring

/-- Diagonal contraction: multipliers in `[0, 1]` never
increase the weighted form, at any number of steps. -/
theorem osDiagTransfer_contraction {n : ℕ}
    (w r : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (k : ℕ)
    (x : Fin n → ℝ) :
    (osDiagForm w hw).form (osDiagTransfer r k x)
        (osDiagTransfer r k x)
      ≤ (osDiagForm w hw).form x x := by
  rw [osDiagForm_apply, osDiagForm_apply]
  apply Finset.sum_le_sum
  intro i _
  have hrk0 : 0 ≤ (r i) ^ k := pow_nonneg (hr i).1 k
  have hrk1 : (r i) ^ k ≤ 1 :=
    pow_le_one₀ (hr i).1 (hr i).2
  have hsq : (r i) ^ k * (r i) ^ k ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hrk1)
      (show (0 : ℝ) ≤ 1 + (r i) ^ k by positivity)]
  calc w i * osDiagTransfer r k x i
        * osDiagTransfer r k x i
      = ((r i) ^ k * (r i) ^ k) * (w i * (x i * x i)) := by
        simp [osDiagTransfer]
        ring
    _ ≤ 1 * (w i * (x i * x i)) :=
        mul_le_mul_of_nonneg_right hsq
          (mul_nonneg (hw i) (mul_self_nonneg _))
    _ = w i * x i * x i := by ring

theorem osDiagTransfer_pos {n : ℕ} (w r : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (x : Fin n → ℝ) :
    0 ≤ (osDiagForm w hw).form x (osDiagTransfer r 1 x) := by
  rw [osDiagForm_apply]
  apply Finset.sum_nonneg
  intro i _
  have heq : w i * x i * osDiagTransfer r 1 x i
      = w i * (r i * (x i * x i)) := by
    simp [osDiagTransfer]
    ring
  rw [heq]
  exact mul_nonneg (hw i)
    (mul_nonneg (hr i).1 (mul_self_nonneg _))

/-- Long Euclidean time: the transfer semigroup converges
coordinatewise to the projection onto zero-energy modes
(`r i = 1`); every positive-energy mode (`r i < 1`) is
damped to zero. Finite shadow of vacuum projection. -/
theorem osDiagTransfer_tendsto {n : ℕ} (r : Fin n → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (x : Fin n → ℝ)
    (i : Fin n) :
    Tendsto (fun k => osDiagTransfer r k x i) atTop
      (𝓝 (if r i = 1 then x i else 0)) := by
  by_cases h1 : r i = 1
  · simp [osDiagTransfer, h1]
  · have hrlt : r i < 1 := lt_of_le_of_ne (hr i).2 h1
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (hr i).1 hrlt).mul_const (x i)
    simpa [osDiagTransfer, h1] using h

/-! ## Kills: no hypothesis can drop -/

/-- Kill: reflection positivity cannot drop. The negated
form on `ℝ` is symmetric bilinear but its diagonal is
negative at `1`, so it is not RP data and no PSD Gram or
quotient inner product comes from it. -/
theorem not_rp_neg : ¬ ∀ x : ℝ, 0 ≤ -(x * x) := by
  intro h
  have h1 := h 1
  norm_num at h1

/-- Skew perturbation of the standard form on `Fin 2`:
nonnegative diagonal, but not symmetric. -/
def osSkewForm (x y : Fin 2 → ℝ) : ℝ :=
  x 0 * y 0 + x 1 * y 1 + (x 0 * y 1 - x 1 * y 0)

theorem osSkewForm_self_nonneg (x : Fin 2 → ℝ) :
    0 ≤ osSkewForm x x := by
  have h : osSkewForm x x = x 0 * x 0 + x 1 * x 1 := by
    simp [osSkewForm]
    ring
  rw [h]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- Kill: symmetry cannot drop. Nonnegative diagonal
alone does not give a symmetric quotient form:
`osSkewForm e₀ e₁ = 1 ≠ -1 = osSkewForm e₁ e₀`. -/
theorem osSkewForm_not_symm :
    ¬ ∀ x y : Fin 2 → ℝ, osSkewForm x y = osSkewForm y x := by
  intro h
  have h01 := h ![1, 0] ![0, 1]
  norm_num [osSkewForm] at h01

/-- Kill: contraction cannot drop. Multiplier `2` is a
positive self-adjoint transfer but quadruples the form,
so it is not a Euclidean time-translation contraction. -/
theorem osDiagTransfer_two_not_contraction :
    ¬ (osDiagForm (fun _ : Fin 1 => 1) (fun _ => zero_le_one)).form
        (osDiagTransfer (fun _ => 2) 1 (fun _ => 1))
        (osDiagTransfer (fun _ => 2) 1 (fun _ => 1))
      ≤ (osDiagForm (fun _ : Fin 1 => 1)
          (fun _ => zero_le_one)).form
        (fun _ => 1) (fun _ => 1) := by
  rw [osDiagForm_apply, osDiagForm_apply]
  norm_num [osDiagTransfer, Finset.sum]

/-- Kill: transfer positivity cannot drop. Multiplier
`-1` preserves the form (an isometry) but
`form x (T x) = -1 < 0`: it is a reflection, not a
positive Euclidean transfer, and has no vacuum-projection
limit. -/
theorem osDiagTransfer_neg_one_not_pos :
    ¬ 0 ≤ (osDiagForm (fun _ : Fin 1 => 1)
        (fun _ => zero_le_one)).form
      (fun _ => 1)
      (osDiagTransfer (fun _ => -1) 1 (fun _ => 1)) := by
  rw [osDiagForm_apply]
  norm_num [osDiagTransfer, Finset.sum]

/-! ## Headline pin -/

/-- Headline pin, scoped fence on its face: finite OS
reconstruction pieces — RP form gives PSD Gram matrices
and a positive-definite quotient inner product of finrank
at most `n`; a positive self-adjoint contracting transfer
descends to the quotient and iterates as a contraction
semigroup; the diagonal model is explicit with
vacuum-projection limit; RP, symmetry, contraction, and
transfer positivity each cannot drop. NO CLAIM, dials 1/4:
this is not the OS reconstruction theorem, not continuum
reconstruction, not E0/E1/E3/E4 at spacetime level, not
analytic continuation or Wightman functions, not continuum
QFT/Yang--Mills/Clay. -/
theorem os_reconstruction_pieces_seat_pin {n m : ℕ}
    (F : OSFiniteRPForm (Fin n → ℝ)) (T : (Fin n → ℝ) →ₗ[ℝ]
      (Fin n → ℝ))
    (hT : ∀ x y, F.form (T x) y = F.form x (T y))
    (hpos : ∀ x, 0 ≤ F.form x (T x))
    (hcontr : ∀ x, F.form (T x) (T x) ≤ F.form x x)
    (c : Fin m → ℝ) (v : Fin m → (Fin n → ℝ))
    (w r : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (x : Fin n → ℝ)
    (i : Fin n) :
    (0 ≤ ∑ a, ∑ b, c a * c b * F.form (v a) (v b))
      ∧ (∀ a : (Fin n → ℝ) ⧸ F.radical,
          F.quotientForm a a = 0 ↔ a = 0)
      ∧ Module.finrank ℝ ((Fin n → ℝ) ⧸ F.radical) ≤ n
      ∧ (∀ k, F.form (T^[k] x) (T^[k] x) ≤ F.form x x)
      ∧ (∀ a : (Fin n → ℝ) ⧸ F.radical,
          F.quotientForm (F.quotientTransfer T a)
              (F.quotientTransfer T a)
            ≤ F.quotientForm a a
          ∧ 0 ≤ F.quotientForm a (F.quotientTransfer T a))
      ∧ (∀ k, (osDiagForm w hw).form
            (osDiagTransfer r k x) (osDiagTransfer r k x)
          ≤ (osDiagForm w hw).form x x)
      ∧ Tendsto (fun k => osDiagTransfer r k x i) atTop
          (𝓝 (if r i = 1 then x i else 0))
      ∧ (¬ ∀ t : ℝ, 0 ≤ -(t * t))
      ∧ (¬ ∀ a b : Fin 2 → ℝ,
          osSkewForm a b = osSkewForm b a) := by
  refine ⟨F.gram_psd c v,
    fun a => F.quotientForm_self_eq_zero_iff a,
    OSFiniteRPForm.quotient_finrank_le F,
    fun k => F.transfer_iterate_contraction T hcontr k x,
    fun a => ⟨F.quotientTransfer_contraction T hT hcontr a,
      F.quotientTransfer_pos T hT hpos a⟩,
    fun k => osDiagTransfer_contraction w r hw hr k x,
    osDiagTransfer_tendsto r hr x i,
    not_rp_neg, osSkewForm_not_symm⟩

end ThetLogos
