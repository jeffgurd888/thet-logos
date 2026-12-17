import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# ThetLogos.InteractingFieldFiniteVolumeSeatPin

Finite-volume interacting scalar field seat, finite-configuration
form: a finite lattice/volume has a finite configuration space `Ω`
(nonempty `Fintype`), a free action `S : Ω → ℝ`, an interaction
`V : Ω → ℝ`, and coupling `g : ℝ`. The Gibbs weight is
`exp (-(S ω + g * V ω))`, the partition function is its finite sum,
and expectations are normalized finite sums. This is the finite
product-measure seat in discrete form: no integral, no continuum
field, and no limit is taken anywhere in this module.

**Proved here (finite volume only):** weight and partition-function
positivity; expectation of a constant; a uniform bound
`|⟨F⟩| ≤ C` from a pointwise bound `|F| ≤ C`, hence a correlation
bound `|⟨F·G⟩| ≤ C·D`; coupling dependence three ways — partition
function antitone in `g` when `V ≥ 0` (strict when some `V ω > 0`),
a ratio bound `Z(g) ≤ exp (|g|·M) · Z(0)` when `|V| ≤ M`, and the
exact derivative `d/dg log Z(g) = -⟨V⟩_g`; factorization of the
partition function and of product-observable expectations when the
action and interaction are additive over a product of two finite
volumes.

**Kills (proved, not just named):** factorization FAILS once a
genuine two-site interaction is switched on. For two ±1 sites with
interaction `V = -(σ₁σ₂)` and any `g ≠ 0`: the two-site partition
function is not the product of the single-site partition functions,
and the correlation does not factorize,
`⟨σ₁σ₂⟩ ≠ ⟨σ₁⟩·⟨σ₂⟩` (both one-point functions vanish while the
two-point function does not).

**Frontier / not claimed:** infinite-volume limit, thermodynamic
limit, continuum limit, reflection positivity, clustering / mass
gap, and any identification with a continuum interacting QFT are
NOT proved and NOT claimed here. Finite volume is the whole face.

**Grade: NO CLAIM · dials 1/4, move 0.**
-/

namespace ThetLogos

section FiniteVolume

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] (S V : Ω → ℝ)

/-- Gibbs weight of a configuration at coupling `g`. -/
noncomputable def interactingScalarFVWeight (g : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-(S ω + g * V ω))

/-- Finite-volume partition function: finite sum of Gibbs weights. -/
noncomputable def interactingScalarFVPartition (g : ℝ) : ℝ :=
  ∑ ω, interactingScalarFVWeight S V g ω

/-- Finite-volume expectation of an observable `F` at coupling `g`. -/
noncomputable def interactingScalarFVExpect (g : ℝ) (F : Ω → ℝ) : ℝ :=
  (∑ ω, F ω * interactingScalarFVWeight S V g ω)
    / interactingScalarFVPartition S V g

omit [Fintype Ω] [Nonempty Ω] in
theorem interactingScalarFVWeight_pos (g : ℝ) (ω : Ω) :
    0 < interactingScalarFVWeight S V g ω :=
  Real.exp_pos _

theorem interactingScalarFVPartition_pos (g : ℝ) :
    0 < interactingScalarFVPartition S V g := by
  unfold interactingScalarFVPartition
  exact Finset.sum_pos (fun ω _ => interactingScalarFVWeight_pos S V g ω)
    Finset.univ_nonempty

theorem interactingScalarFVPartition_ne_zero (g : ℝ) :
    interactingScalarFVPartition S V g ≠ 0 :=
  ne_of_gt (interactingScalarFVPartition_pos S V g)

theorem interactingScalarFVExpect_const (g : ℝ) (c : ℝ) :
    interactingScalarFVExpect S V g (fun _ => c) = c := by
  have hZ : (∑ ω, interactingScalarFVWeight S V g ω) ≠ 0 :=
    interactingScalarFVPartition_ne_zero S V g
  unfold interactingScalarFVExpect interactingScalarFVPartition
  rw [← Finset.mul_sum]
  exact mul_div_cancel_right₀ c hZ

/-- Uniform expectation bound from a pointwise bound on the
observable; the finite-volume correlation estimates below are
corollaries. -/
theorem interactingScalarFVExpect_abs_le (g : ℝ) (F : Ω → ℝ) (C : ℝ)
    (hF : ∀ ω, |F ω| ≤ C) :
    |interactingScalarFVExpect S V g F| ≤ C := by
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hF ω₀)
  have hZ := interactingScalarFVPartition_pos S V g
  unfold interactingScalarFVExpect
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  calc |∑ ω, F ω * interactingScalarFVWeight S V g ω|
      ≤ ∑ ω, |F ω * interactingScalarFVWeight S V g ω| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω, C * interactingScalarFVWeight S V g ω := by
        apply Finset.sum_le_sum
        intro ω _
        rw [abs_mul, abs_of_pos (interactingScalarFVWeight_pos S V g ω)]
        exact mul_le_mul_of_nonneg_right (hF ω)
          (interactingScalarFVWeight_pos S V g ω).le
    _ = C * interactingScalarFVPartition S V g := by
        rw [interactingScalarFVPartition, Finset.mul_sum]

/-- Correlation bound: a product observable of bounded factors has
bounded expectation, with the product bound. -/
theorem interactingScalarFVCorrelation_abs_le (g : ℝ) (F G : Ω → ℝ)
    (C D : ℝ) (hF : ∀ ω, |F ω| ≤ C) (hG : ∀ ω, |G ω| ≤ D) :
    |interactingScalarFVExpect S V g (fun ω => F ω * G ω)| ≤ C * D := by
  apply interactingScalarFVExpect_abs_le S V g _ (C * D)
  intro ω
  rw [abs_mul]
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hF ω₀)
  have hD : 0 ≤ D := le_trans (abs_nonneg _) (hG ω₀)
  exact mul_le_mul (hF ω) (hG ω) (abs_nonneg _) hC

omit [Nonempty Ω] in
/-- Coupling dependence, monotonicity: a nonnegative interaction
makes the partition function antitone in the coupling. -/
theorem interactingScalarFVPartition_antitone_of_nonneg
    (hV : ∀ ω, 0 ≤ V ω) {g₁ g₂ : ℝ} (hg : g₁ ≤ g₂) :
    interactingScalarFVPartition S V g₂
      ≤ interactingScalarFVPartition S V g₁ := by
  unfold interactingScalarFVPartition interactingScalarFVWeight
  apply Finset.sum_le_sum
  intro ω _
  apply Real.exp_le_exp.mpr
  have : g₁ * V ω ≤ g₂ * V ω :=
    mul_le_mul_of_nonneg_right hg (hV ω)
  linarith

omit [Nonempty Ω] in
/-- Coupling dependence, strict form: if some configuration carries
strictly positive interaction, the partition function strictly
decreases as the coupling increases. -/
theorem interactingScalarFVPartition_strictAnti_of_pos
    (hV : ∀ ω, 0 ≤ V ω) (ω₀ : Ω) (hω₀ : 0 < V ω₀)
    {g₁ g₂ : ℝ} (hg : g₁ < g₂) :
    interactingScalarFVPartition S V g₂
      < interactingScalarFVPartition S V g₁ := by
  unfold interactingScalarFVPartition interactingScalarFVWeight
  apply Finset.sum_lt_sum
  · intro ω _
    apply Real.exp_le_exp.mpr
    have : g₁ * V ω ≤ g₂ * V ω :=
      mul_le_mul_of_nonneg_right hg.le (hV ω)
    linarith
  · refine ⟨ω₀, Finset.mem_univ ω₀, ?_⟩
    apply Real.exp_lt_exp.mpr
    have : g₁ * V ω₀ < g₂ * V ω₀ :=
      mul_lt_mul_of_pos_right hg hω₀
    linarith

/-- Coupling dependence, ratio bound: a bounded interaction changes
the partition function from its free (`g = 0`) value by at most the
explicit exponential factor `exp (|g| * M)`. -/
theorem interactingScalarFVPartition_le_exp_mul_zero
    (g M : ℝ) (hV : ∀ ω, |V ω| ≤ M) :
    interactingScalarFVPartition S V g
      ≤ Real.exp (|g| * M) * interactingScalarFVPartition S V 0 := by
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hV ω₀)
  unfold interactingScalarFVPartition
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ω _
  unfold interactingScalarFVWeight
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : -(g * V ω) ≤ |g| * M := by
    calc -(g * V ω) ≤ |g * V ω| := neg_le_abs _
      _ = |g| * |V ω| := abs_mul g (V ω)
      _ ≤ |g| * M :=
          mul_le_mul_of_nonneg_left (hV ω) (abs_nonneg g)
  simp only [zero_mul, add_zero]
  linarith

/-- Coupling dependence, exact derivative:
`d/dg log Z(g) = -⟨V⟩_g`. The interaction expectation is the
logarithmic derivative of the finite-volume partition function. -/
theorem interactingScalarFV_hasDerivAt_log_partition (g : ℝ) :
    HasDerivAt (fun x => Real.log (interactingScalarFVPartition S V x))
      (-interactingScalarFVExpect S V g V) g := by
  have hterm : ∀ ω, HasDerivAt
      (fun x => interactingScalarFVWeight S V x ω)
      (interactingScalarFVWeight S V g ω * (-(V ω))) g := by
    intro ω
    unfold interactingScalarFVWeight
    have hinner : HasDerivAt (fun x : ℝ => -(S ω + x * V ω))
        (-(V ω)) g := by
      have h1 : HasDerivAt (fun x : ℝ => S ω + x * V ω) (V ω) g := by
        simpa only [one_mul, id_eq] using
          ((hasDerivAt_id g).mul_const (V ω)).const_add (S ω)
      exact h1.fun_neg
    exact hinner.exp
  have hZ : HasDerivAt (fun x => interactingScalarFVPartition S V x)
      (∑ ω, interactingScalarFVWeight S V g ω * (-(V ω))) g := by
    unfold interactingScalarFVPartition
    exact HasDerivAt.fun_sum (fun ω _ => hterm ω)
  have hlog := hZ.log (interactingScalarFVPartition_ne_zero S V g)
  refine hlog.congr_deriv ?_
  unfold interactingScalarFVExpect
  rw [← neg_div, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  ring

end FiniteVolume


section ProductVolume

variable {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Nonempty Ω₁] [Fintype Ω₂]
  [Nonempty Ω₂] (S₁ V₁ : Ω₁ → ℝ) (S₂ V₂ : Ω₂ → ℝ)

omit [Nonempty Ω₁] [Nonempty Ω₂] in
/-- Factorization, partition function: additive action and additive
interaction over a product of two finite volumes give a product
partition function, at every coupling. -/
theorem interactingScalarFVPartition_prod (g : ℝ) :
    interactingScalarFVPartition
        (fun p : Ω₁ × Ω₂ => S₁ p.1 + S₂ p.2)
        (fun p : Ω₁ × Ω₂ => V₁ p.1 + V₂ p.2) g
      = interactingScalarFVPartition S₁ V₁ g
        * interactingScalarFVPartition S₂ V₂ g := by
  unfold interactingScalarFVPartition interactingScalarFVWeight
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [← Real.exp_add]
  congr 1
  ring

omit [Nonempty Ω₁] [Nonempty Ω₂] in
/-- Factorization, expectations: under additive action/interaction,
the expectation of a product observable factorizes. This is the
statement the two-site kill below shows fails for a genuine
cross-site interaction. -/
theorem interactingScalarFVExpect_prod (g : ℝ) (F₁ : Ω₁ → ℝ)
    (F₂ : Ω₂ → ℝ) :
    interactingScalarFVExpect
        (fun p : Ω₁ × Ω₂ => S₁ p.1 + S₂ p.2)
        (fun p : Ω₁ × Ω₂ => V₁ p.1 + V₂ p.2) g
        (fun p : Ω₁ × Ω₂ => F₁ p.1 * F₂ p.2)
      = interactingScalarFVExpect S₁ V₁ g F₁
        * interactingScalarFVExpect S₂ V₂ g F₂ := by
  have hnum : (∑ p : Ω₁ × Ω₂, (F₁ p.1 * F₂ p.2)
        * interactingScalarFVWeight
            (fun p : Ω₁ × Ω₂ => S₁ p.1 + S₂ p.2)
            (fun p : Ω₁ × Ω₂ => V₁ p.1 + V₂ p.2) g p)
      = (∑ a, F₁ a * interactingScalarFVWeight S₁ V₁ g a)
        * (∑ b, F₂ b * interactingScalarFVWeight S₂ V₂ g b) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    unfold interactingScalarFVWeight
    have hexp : Real.exp (-((S₁ a + S₂ b) + g * (V₁ a + V₂ b)))
        = Real.exp (-(S₁ a + g * V₁ a))
          * Real.exp (-(S₂ b + g * V₂ b)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  unfold interactingScalarFVExpect
  rw [interactingScalarFVPartition_prod S₁ V₁ S₂ V₂ g, hnum,
    ← div_mul_div_comm]

end ProductVolume

section TwoSiteKill

/-- Spin value of one ±1 site. -/
def interactingScalarFVSpin (b : Bool) : ℝ := if b then 1 else -1

theorem interactingScalarFV_exp_add_exp_neg_gt_two {g : ℝ}
    (hg : g ≠ 0) : 2 < Real.exp g + Real.exp (-g) := by
  have hx : 0 < Real.exp g := Real.exp_pos g
  have hx0 : Real.exp g ≠ 0 := ne_of_gt hx
  have hx1 : Real.exp g ≠ 1 := by
    intro h
    apply hg
    have h2 : Real.exp g = Real.exp 0 := by rw [h, Real.exp_zero]
    exact Real.exp_injective h2
  have hsq : 0 < (Real.exp g - 1) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hx1)
  have hlt : 2 * Real.exp g < (Real.exp g) ^ 2 + 1 := by
    nlinarith [hsq]
  rw [Real.exp_neg]
  calc (2 : ℝ) = (2 * Real.exp g) / Real.exp g := by field_simp
    _ < ((Real.exp g) ^ 2 + 1) / Real.exp g :=
        div_lt_div_of_pos_right hlt hx
    _ = Real.exp g + (Real.exp g)⁻¹ := by
        field_simp

/-- Two-site partition function with interaction `V = -(σ₁σ₂)`,
computed exactly. -/
theorem interactingScalarFV_twoSite_partition (g : ℝ) :
    interactingScalarFVPartition (fun _ : Bool × Bool => 0)
        (fun p : Bool × Bool =>
          -(interactingScalarFVSpin p.1 * interactingScalarFVSpin p.2)) g
      = 2 * Real.exp g + 2 * Real.exp (-g) := by
  unfold interactingScalarFVPartition interactingScalarFVWeight
    interactingScalarFVSpin
  rw [Fintype.sum_prod_type]
  simp
  ring

/-- Single free site partition function. -/
theorem interactingScalarFV_singleSite_partition (g : ℝ) :
    interactingScalarFVPartition (fun _ : Bool => 0)
        (fun _ : Bool => 0) g = 2 := by
  unfold interactingScalarFVPartition interactingScalarFVWeight
  simp

/-- **Kill: partition-function factorization fails with
interaction.** For `g ≠ 0` the interacting two-site partition
function is not the product of the single-site ones. -/
theorem interactingScalarFV_twoSite_partition_ne_prod {g : ℝ}
    (hg : g ≠ 0) :
    interactingScalarFVPartition (fun _ : Bool × Bool => 0)
        (fun p : Bool × Bool =>
          -(interactingScalarFVSpin p.1 * interactingScalarFVSpin p.2)) g
      ≠ interactingScalarFVPartition (fun _ : Bool => 0)
          (fun _ : Bool => 0) g
        * interactingScalarFVPartition (fun _ : Bool => 0)
            (fun _ : Bool => 0) g := by
  rw [interactingScalarFV_twoSite_partition,
    interactingScalarFV_singleSite_partition]
  intro h
  have hgt := interactingScalarFV_exp_add_exp_neg_gt_two hg
  linarith

theorem interactingScalarFV_twoSite_expect_fst (g : ℝ) :
    interactingScalarFVExpect (fun _ : Bool × Bool => 0)
        (fun p : Bool × Bool =>
          -(interactingScalarFVSpin p.1 * interactingScalarFVSpin p.2)) g
        (fun p : Bool × Bool => interactingScalarFVSpin p.1) = 0 := by
  unfold interactingScalarFVExpect
  have hnum : (∑ p : Bool × Bool, interactingScalarFVSpin p.1
        * interactingScalarFVWeight (fun _ : Bool × Bool => 0)
            (fun p : Bool × Bool =>
              -(interactingScalarFVSpin p.1
                * interactingScalarFVSpin p.2)) g p) = 0 := by
    unfold interactingScalarFVWeight interactingScalarFVSpin
    rw [Fintype.sum_prod_type]
    simp
    ring
  rw [hnum, zero_div]

theorem interactingScalarFV_twoSite_expect_snd (g : ℝ) :
    interactingScalarFVExpect (fun _ : Bool × Bool => 0)
        (fun p : Bool × Bool =>
          -(interactingScalarFVSpin p.1 * interactingScalarFVSpin p.2)) g
        (fun p : Bool × Bool => interactingScalarFVSpin p.2) = 0 := by
  unfold interactingScalarFVExpect
  have hnum : (∑ p : Bool × Bool, interactingScalarFVSpin p.2
        * interactingScalarFVWeight (fun _ : Bool × Bool => 0)
            (fun p : Bool × Bool =>
              -(interactingScalarFVSpin p.1
                * interactingScalarFVSpin p.2)) g p) = 0 := by
    unfold interactingScalarFVWeight interactingScalarFVSpin
    rw [Fintype.sum_prod_type]
    simp
  rw [hnum, zero_div]

/-- Two-point function of the interacting two sites, exactly. -/
theorem interactingScalarFV_twoSite_expect_prod (g : ℝ) :
    interactingScalarFVExpect (fun _ : Bool × Bool => 0)
        (fun p : Bool × Bool =>
          -(interactingScalarFVSpin p.1 * interactingScalarFVSpin p.2)) g
        (fun p : Bool × Bool =>
          interactingScalarFVSpin p.1 * interactingScalarFVSpin p.2)
      = (2 * Real.exp g - 2 * Real.exp (-g))
        / (2 * Real.exp g + 2 * Real.exp (-g)) := by
  unfold interactingScalarFVExpect
  rw [interactingScalarFV_twoSite_partition]
  congr 1
  unfold interactingScalarFVWeight interactingScalarFVSpin
  rw [Fintype.sum_prod_type]
  simp
  ring

/-- **Kill: correlation factorization fails with interaction.**
For `g ≠ 0`, `⟨σ₁σ₂⟩ ≠ ⟨σ₁⟩·⟨σ₂⟩`: both one-point functions
vanish, the two-point function does not. -/
theorem interactingScalarFV_twoSite_correlation_ne_factorized
    {g : ℝ} (hg : g ≠ 0) :
    interactingScalarFVExpect (fun _ : Bool × Bool => 0)
        (fun p : Bool × Bool =>
          -(interactingScalarFVSpin p.1 * interactingScalarFVSpin p.2)) g
        (fun p : Bool × Bool =>
          interactingScalarFVSpin p.1 * interactingScalarFVSpin p.2)
      ≠ interactingScalarFVExpect (fun _ : Bool × Bool => 0)
          (fun p : Bool × Bool =>
            -(interactingScalarFVSpin p.1
              * interactingScalarFVSpin p.2)) g
          (fun p : Bool × Bool => interactingScalarFVSpin p.1)
        * interactingScalarFVExpect (fun _ : Bool × Bool => 0)
            (fun p : Bool × Bool =>
              -(interactingScalarFVSpin p.1
                * interactingScalarFVSpin p.2)) g
            (fun p : Bool × Bool => interactingScalarFVSpin p.2) := by
  rw [interactingScalarFV_twoSite_expect_fst,
    interactingScalarFV_twoSite_expect_snd, mul_zero,
    interactingScalarFV_twoSite_expect_prod]
  intro h
  rcases div_eq_zero_iff.mp h with hnum | hden
  · have hne : Real.exp g ≠ Real.exp (-g) := by
      intro he
      apply hg
      have := Real.exp_injective he
      linarith
    apply hne
    linarith
  · have h1 : 0 < Real.exp g := Real.exp_pos g
    have h2 : 0 < Real.exp (-g) := Real.exp_pos (-g)
    linarith

end TwoSiteKill

end ThetLogos
