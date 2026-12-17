import ThetLogos.UnboundedStoneSeatPin

/-!
# Borel functional calculus at the diagonal spectral seat

NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

## Where this sits (checked first, not duplicated)

* `UnboundedStoneSeatPin.lean` builds, for a real sequence
  `a : ℕ → ℝ` (possibly unbounded), the diagonal operator
  `A eₙ = aₙ eₙ` on `ℓ²(ℕ; ℂ)` as a self-adjoint
  `LinearPMap` on its maximal domain, its spectral
  projections `P(S)` for arbitrary `S ⊆ ℝ`, resolvent,
  Cayley and bounded transforms, truncations, and the Stone
  group `U(t) = exp (i t A)` in multiplier form, with kills
  for unbounded `a`. Its named frontier includes: no
  spectral measure / Borel functional calculus for a general
  unbounded self-adjoint `LinearPMap` in Mathlib at this pin.
* `SpectralStoneFiniteSeatPin.lean` is the bounded
  self-adjoint seat (`cfc` form); it does not treat bounded
  Borel functions of an unbounded operator.

This brick extends the diagonal seat by exactly the missing
bounded Borel calculus, in the one model where it is
explicit. For a bounded Borel function `f : ℝ → ℂ`
(`Measurable f`, `‖f u‖ ≤ C` for all `u`), `diagBorel a f`
is the bounded operator with symbol `f (a n)`, i.e.
`f(A) eₙ = f(aₙ) eₙ`. Proved from the multiplier calculus,
not quoted:

* `f ↦ f(A)` is a unital `*`-algebra homomorphism on
  bounded Borel functions: `0`, `1`, constants, addition,
  subtraction, scalar multiples, **multiplicativity**
  `(f g)(A) = f(A) g(A)`, adjoint `(conj f)(A) = f(A)†`,
  and commutativity of the whole calculus;
* **norm bound by the sup norm, sharply**:
  `‖f(A)‖ ≤ ⨆ u, ‖f u‖`, and in fact
  `‖f(A)‖ = ⨆ n, ‖f (a n)‖` — the sup over the spectrum
  seat `range a`, attained as a sup already on basis
  vectors (`‖f (a n)‖ ≤ ‖f(A)‖` for every `n`);
* **spectral projections are indicators**:
  `(1_S)(A) = P(S)` for Borel `S`, with
  `P(Sᶜ) = 1 - P(S)` and `P(S) P(T) = P(S)` for `S ⊆ T`
  (joining `P(∅) = 0`, `P(univ) = 1`, `P(S ∩ T) = P(S)P(T)`
  from the Stone seat);
* real-valued `f` gives self-adjoint `f(A)`; unit-modulus
  `f` gives unitary `f(A)`; the calculus commutes with the
  Stone group, preserves `D(A)`, and commutes with `A` on
  `D(A)`;
* **composition**: for Borel `f : ℝ → ℝ` (no boundedness
  needed on `f`) and bounded Borel `g : ℝ → ℂ`,
  `g(f(A)) = (g ∘ f)(A)` in diagonal-seat form
  `diagBorel (f ∘ a) g = diagBorel a (g ∘ f)`;
* the Stone group and resolvent are recovered inside the
  calculus: `(u ↦ exp (i t u))(A) = U(t)` and
  `(u ↦ (u - z)⁻¹)(A) = (A - z)⁻¹` for `z ∉ ℝ`;
* **bounded pointwise convergence is strong convergence**
  (dominated convergence for the calculus, contractive
  form): `fₖ → f` pointwise with `‖fₖ‖, ‖f‖ ≤ 1` gives
  `fₖ(A) x → f(A) x` for every `x`.

Kills at full volume: boundedness **on the seat** is
necessary, not a proof artifact — if `f ∘ a` is unbounded
there is **no bounded everywhere-defined operator** agreeing
with `f(A)` even just on basis vectors; in particular for
unbounded `a` the identity function `u ↦ u` (Borel, but
unbounded) has no bounded operator, matching `A` itself
having no bounded extension. And the calculus sees only the
seat: for `u₀ ∉ range a` the Borel indicator `1_{u₀}` is a
nonzero function with sup norm `1`, yet `1_{u₀}(A) = 0` and
`‖1_{u₀}(A)‖ = 0` — no recovery of `f` off `range a`, and
the operator norm is the sup over the seat, not over `ℝ`.

FENCE ON ITS FACE: the diagonal spectral seat only —
`ℓ²(ℕ; ℂ)` with a real eigenvalue sequence, where the
spectral theorem is explicit. This is **not** a general
spectral theorem and **not** a Borel functional calculus
for a general unbounded self-adjoint `LinearPMap`.
FRONTIER, named not claimed: Mathlib at this pin has no
spectral measure / projection-valued measure, no Borel
functional calculus, and no Stone theorem for general
unbounded self-adjoint operators, so identifying the
field/momentum unitaries of the earlier seats with
`∫ f(u) dP(u)` for a general `A` remains frontier as a
form; unbounded Borel `f` as an unbounded operator
`f(A)` with domain `{x | (f(aₙ) xₙ) ∈ ℓ²}` in general,
countable additivity of `P` as a projection-valued
measure, and the passage from this seat to continuum
spacetime fields are likewise not claimed here. No
continuum spacetime field, no OS bundle inhabited, no
represented-theory mass gap, NOT continuum
QFT/Yang--Mills/Clay. Euclidean covariance (E1) stands.
-/

open Filter Topology

namespace ThetLogos

/-! ## The bounded Borel calculus at the diagonal seat -/

/-- The Borel functional calculus of the diagonal operator
with eigenvalue sequence `a`, applied to a bounded Borel
function `f : ℝ → ℂ`: the multiplier by `f (a n)`, so
`diagBorel a f eₙ = f (a n) • eₙ`. The bound `C` and the
measurability proof are data of the proof, not of the
operator (`diagBorel_ext_of_eqOn_range`). -/
noncomputable def diagBorel (a : ℕ → ℝ) (f : ℝ → ℂ)
    {C : ℝ} (_hf : Measurable f)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C) :
    DiagStoneH →L[ℂ] DiagStoneH :=
  diagMul (fun n => f (a n)) (fun n => hb (a n))

@[simp]
theorem diagBorel_apply_coord (a : ℕ → ℝ) (f : ℝ → ℂ)
    {C : ℝ} (hf : Measurable f)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ C)
    (x : DiagStoneH) (n : ℕ) :
    diagBorel a f hf hb x n = f (a n) * x n := rfl

/-- The calculus sees only the seat: functions agreeing on
`range a` give the same operator, whatever their bounds or
values off the seat. -/
theorem diagBorel_ext_of_eqOn_range (a : ℕ → ℝ)
    {f g : ℝ → ℂ} {C D : ℝ}
    {hf : Measurable f} {hg : Measurable g}
    {hbf : ∀ u : ℝ, ‖f u‖ ≤ C}
    {hbg : ∀ u : ℝ, ‖g u‖ ≤ D}
    (h : ∀ n : ℕ, f (a n) = g (a n)) :
    diagBorel a f hf hbf = diagBorel a g hg hbg :=
  diagMul_ext h

theorem diagBorel_zero (a : ℕ → ℝ) :
    diagBorel a (fun _ => (0 : ℂ)) measurable_const
        (C := 0) (fun _ => by simp) = 0 :=
  (diagMul_ext fun _ => rfl).trans diagMul_zero

theorem diagBorel_one (a : ℕ → ℝ) :
    diagBorel a (fun _ => (1 : ℂ)) measurable_const
        (C := 1) (fun _ => by simp) = 1 :=
  (diagMul_ext fun _ => rfl).trans diagMul_one

theorem diagBorel_const (a : ℕ → ℝ) (c : ℂ) :
    diagBorel a (fun _ => c) measurable_const
        (fun _ => le_rfl) = c • 1 := by
  ext x n
  simp

/-! ## The `*`-algebra homomorphism laws -/

theorem diagBorel_add (a : ℕ → ℝ) {f g : ℝ → ℂ}
    {C D : ℝ} (hf : Measurable f) (hg : Measurable g)
    (hbf : ∀ u : ℝ, ‖f u‖ ≤ C)
    (hbg : ∀ u : ℝ, ‖g u‖ ≤ D) :
    diagBorel a (fun u => f u + g u) (hf.add hg)
        (C := max C 0 + max D 0) (fun u => by
          calc ‖f u + g u‖ ≤ ‖f u‖ + ‖g u‖ :=
                norm_add_le _ _
            _ ≤ max C 0 + max D 0 :=
                add_le_add
                  (le_trans (hbf u) (le_max_left C 0))
                  (le_trans (hbg u) (le_max_left D 0)))
      = diagBorel a f hf hbf + diagBorel a g hg hbg := by
  show diagMul _ _ = diagMul _ _ + diagMul _ _
  rw [diagMul_add]

theorem diagBorel_sub (a : ℕ → ℝ) {f g : ℝ → ℂ}
    {C D : ℝ} (hf : Measurable f) (hg : Measurable g)
    (hbf : ∀ u : ℝ, ‖f u‖ ≤ C)
    (hbg : ∀ u : ℝ, ‖g u‖ ≤ D) :
    diagBorel a (fun u => f u - g u) (hf.sub hg)
        (C := max C 0 + max D 0) (fun u => by
          calc ‖f u - g u‖ ≤ ‖f u‖ + ‖g u‖ :=
                norm_sub_le _ _
            _ ≤ max C 0 + max D 0 :=
                add_le_add
                  (le_trans (hbf u) (le_max_left C 0))
                  (le_trans (hbg u) (le_max_left D 0)))
      = diagBorel a f hf hbf - diagBorel a g hg hbg := by
  show diagMul _ _ = diagMul _ _ - diagMul _ _
  rw [diagMul_sub]

/-- Multiplicativity of the Borel calculus:
`(f g)(A) = f(A) g(A)`. -/
theorem diagBorel_mul (a : ℕ → ℝ) {f g : ℝ → ℂ}
    {C D : ℝ} (hf : Measurable f) (hg : Measurable g)
    (hbf : ∀ u : ℝ, ‖f u‖ ≤ C)
    (hbg : ∀ u : ℝ, ‖g u‖ ≤ D) :
    diagBorel a (fun u => f u * g u) (hf.mul hg)
        (C := max C 0 * max D 0) (fun u => by
          rw [norm_mul]
          exact mul_le_mul
            (le_trans (hbf u) (le_max_left C 0))
            (le_trans (hbg u) (le_max_left D 0))
            (norm_nonneg _)
            (le_max_right C 0))
      = diagBorel a f hf hbf * diagBorel a g hg hbg := by
  show diagMul _ _ = diagMul _ _ * diagMul _ _
  rw [diagMul_mul]

theorem diagBorel_smul (a : ℕ → ℝ) (c : ℂ) {f : ℝ → ℂ}
    {C : ℝ} (hf : Measurable f)
    (hbf : ∀ u : ℝ, ‖f u‖ ≤ C) :
    diagBorel a (fun u => c * f u)
        (measurable_const.mul hf)
        (C := ‖c‖ * max C 0) (fun u => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            (le_trans (hbf u) (le_max_left C 0))
            (norm_nonneg c))
      = c • diagBorel a f hf hbf := by
  show diagMul _ _ = c • diagMul _ _
  rw [diagMul_smul]

/-- The adjoint law: `(conj f)(A) = f(A)†`. -/
theorem diagBorel_star (a : ℕ → ℝ) {f : ℝ → ℂ}
    {C : ℝ} (hf : Measurable f)
    (hbf : ∀ u : ℝ, ‖f u‖ ≤ C) :
    star (diagBorel a f hf hbf)
      = diagBorel a (fun u => star (f u)) (continuous_star.measurable.comp hf)
          (fun u => by
            rw [norm_star]; exact hbf u) := by
  show star (diagMul _ _) = diagMul _ _
  rw [diagMul_star]
  exact diagMul_ext fun _ => rfl

/-- The whole bounded Borel calculus is commutative. -/
theorem diagBorel_comm (a : ℕ → ℝ) {f g : ℝ → ℂ}
    {C D : ℝ} (hf : Measurable f) (hg : Measurable g)
    (hbf : ∀ u : ℝ, ‖f u‖ ≤ C)
    (hbg : ∀ u : ℝ, ‖g u‖ ≤ D) :
    diagBorel a f hf hbf * diagBorel a g hg hbg
      = diagBorel a g hg hbg * diagBorel a f hf hbf :=
  diagMul_comm _ _

/-! ## Norm bound by the sup norm, sharply -/

theorem diagBorel_norm_apply_le (a : ℕ → ℝ) {f : ℝ → ℂ}
    {C : ℝ} (hf : Measurable f)
    (hbf : ∀ u : ℝ, ‖f u‖ ≤ C) (x : DiagStoneH) :
    ‖diagBorel a f hf hbf x‖ ≤ max C 0 * ‖x‖ :=
  diagMul_norm_le _ _ x

/-- Operator-norm bound by any sup bound on `f`. -/
theorem diagBorel_opNorm_le_of_bound (a : ℕ → ℝ)
    {f : ℝ → ℂ} {C : ℝ} (hf : Measurable f)
    (hbf : ∀ u : ℝ, ‖f u‖ ≤ C) (hC : 0 ≤ C) :
    ‖diagBorel a f hf hbf‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC
    fun x => ?_
  refine (diagBorel_norm_apply_le a hf hbf x).trans ?_
  rw [max_eq_left hC]

/-- Basis vectors are eigenvectors of the calculus:
`f(A) eₙ = f (a n) • eₙ`. -/
theorem diagBorel_basis (a : ℕ → ℝ) {f : ℝ → ℂ}
    {C : ℝ} (hf : Measurable f)
    (hbf : ∀ u : ℝ, ‖f u‖ ≤ C) (n : ℕ) :
    diagBorel a f hf hbf (diagStoneBasis n)
      = f (a n) • diagStoneBasis n := by
  ext k
  simp only [diagBorel_apply_coord, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, diagStoneBasis_apply]
  by_cases hk : k = n
  · subst hk
    simp
  · simp [hk]

/-- Sharpness on the seat: every symbol value is dominated
by the operator norm. -/
theorem diagBorel_symbol_norm_le_opNorm (a : ℕ → ℝ)
    {f : ℝ → ℂ} {C : ℝ} (hf : Measurable f)
    (hbf : ∀ u : ℝ, ‖f u‖ ≤ C) (n : ℕ) :
    ‖f (a n)‖ ≤ ‖diagBorel a f hf hbf‖ := by
  have hle := (diagBorel a f hf hbf).le_opNorm
    (diagStoneBasis n)
  rw [diagBorel_basis, norm_smul, diagStone_norm_basis,
    mul_one, mul_one] at hle
  exact hle

/-- The exact operator norm: the sup over the seat
`range a`, not over all of `ℝ`. -/
theorem diagBorel_opNorm_eq_iSup (a : ℕ → ℝ)
    {f : ℝ → ℂ} {C : ℝ} (hf : Measurable f)
    (hbf : ∀ u : ℝ, ‖f u‖ ≤ C) :
    ‖diagBorel a f hf hbf‖
      = ⨆ n : ℕ, ‖f (a n)‖ := by
  have hbdd : BddAbove (Set.range fun n : ℕ => ‖f (a n)‖) :=
    ⟨max C 0, by
      rintro _ ⟨n, rfl⟩
      exact le_trans (hbf (a n)) (le_max_left C 0)⟩
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ ?_
      fun x => ?_
    · exact le_trans (norm_nonneg (f (a 0)))
        (le_ciSup hbdd 0)
    · calc ‖diagBorel a f hf hbf x‖
          ≤ ‖((⨆ n : ℕ, ‖f (a n)‖ : ℝ)) • x‖ := by
            apply diagStone_norm_le_of_coord_le
            intro n
            rw [diagBorel_apply_coord]
            have hcoord :
                (((⨆ n : ℕ, ‖f (a n)‖ : ℝ)) • x) n
                  = ((⨆ n : ℕ, ‖f (a n)‖ : ℝ) : ℂ)
                    * x n := by
              simp [Complex.real_smul]
            rw [hcoord, norm_mul, norm_mul,
              Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg
                (le_trans (norm_nonneg (f (a 0)))
                  (le_ciSup hbdd 0))]
            exact mul_le_mul_of_nonneg_right
              (le_ciSup hbdd n) (norm_nonneg _)
        _ = (⨆ n : ℕ, ‖f (a n)‖) * ‖x‖ := by
            rw [norm_smul, Real.norm_eq_abs,
              abs_of_nonneg
                (le_trans (norm_nonneg (f (a 0)))
                  (le_ciSup hbdd 0))]
  · exact ciSup_le fun n =>
      diagBorel_symbol_norm_le_opNorm a hf hbf n

/-- Norm bound by the sup norm over all of `ℝ`:
`‖f(A)‖ ≤ ⨆ u, ‖f u‖`. -/
theorem diagBorel_opNorm_le_iSup (a : ℕ → ℝ)
    {f : ℝ → ℂ} {C : ℝ} (hf : Measurable f)
    (hbf : ∀ u : ℝ, ‖f u‖ ≤ C) :
    ‖diagBorel a f hf hbf‖ ≤ ⨆ u : ℝ, ‖f u‖ := by
  have hbdd : BddAbove (Set.range fun u : ℝ => ‖f u‖) :=
    ⟨max C 0, by
      rintro _ ⟨u, rfl⟩
      exact le_trans (hbf u) (le_max_left C 0)⟩
  rw [diagBorel_opNorm_eq_iSup a hf hbf]
  exact ciSup_le fun n => le_ciSup hbdd (a n)

/-! ## Spectral projections as indicators -/

/-- The spectral projection is the indicator in the
calculus: `(1_S)(A) = P(S)` for Borel `S`. -/
theorem diagBorel_indicator_eq_proj (a : ℕ → ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    diagBorel a (S.indicator fun _ => (1 : ℂ))
        (measurable_const.indicator hS)
        (C := 1) (fun u => by
          by_cases hu : u ∈ S <;>
            simp [Set.indicator_of_mem,
              Set.indicator_of_notMem, hu])
      = diagStoneProj a S := by
  refine diagMul_ext fun n => ?_
  by_cases hn : a n ∈ S <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, hn]

theorem diagStoneProj_compl (a : ℕ → ℝ) (S : Set ℝ) :
    diagStoneProj a Sᶜ = 1 - diagStoneProj a S := by
  ext x n
  simp only [sub_apply, one_apply_eq_self,
    diagStoneProj_apply_coord]
  by_cases hn : a n ∈ S <;> simp [hn]

theorem diagStoneProj_mono_mul (a : ℕ → ℝ)
    {S T : Set ℝ} (h : S ⊆ T) :
    diagStoneProj a S * diagStoneProj a T
      = diagStoneProj a S := by
  rw [← diagStoneProj_inter_mul, Set.inter_eq_left.mpr h]

/-! ## Self-adjointness, unitarity, commutation with `A` -/

theorem diagBorel_isSelfAdjoint_of_real (a : ℕ → ℝ)
    {f : ℝ → ℂ} {C : ℝ} (hf : Measurable f)
    (hbf : ∀ u : ℝ, ‖f u‖ ≤ C)
    (hreal : ∀ u : ℝ, star (f u) = f u) :
    IsSelfAdjoint (diagBorel a f hf hbf) := by
  rw [IsSelfAdjoint, diagBorel_star]
  exact diagBorel_ext_of_eqOn_range a
    fun n => hreal (a n)

theorem diagBorel_mem_unitary_of_norm_one (a : ℕ → ℝ)
    {f : ℝ → ℂ} {C : ℝ} (hf : Measurable f)
    (hbf : ∀ u : ℝ, ‖f u‖ ≤ C)
    (hunit : ∀ u : ℝ, ‖f u‖ = 1) :
    diagBorel a f hf hbf
      ∈ unitary (DiagStoneH →L[ℂ] DiagStoneH) :=
  diagMul_mem_unitary _ fun n => hunit (a n)

theorem diagBorel_commute_U (a : ℕ → ℝ) (t : ℝ)
    {f : ℝ → ℂ} {C : ℝ} (hf : Measurable f)
    (hbf : ∀ u : ℝ, ‖f u‖ ≤ C) :
    diagBorel a f hf hbf * diagStoneU a t
      = diagStoneU a t * diagBorel a f hf hbf :=
  diagMul_comm _ _

/-- The calculus preserves the domain of `A`. -/
theorem diagBorel_mem_dom (a : ℕ → ℝ) {f : ℝ → ℂ}
    {C : ℝ} (hf : Measurable f)
    (hbf : ∀ u : ℝ, ‖f u‖ ≤ C)
    {x : DiagStoneH} (hx : x ∈ (diagStoneOp a).domain) :
    diagBorel a f hf hbf x ∈ (diagStoneOp a).domain :=
  ⟨diagBorel a f hf hbf (diagStoneOp a ⟨x, hx⟩),
    fun n => by
      rw [diagBorel_apply_coord, diagBorel_apply_coord,
        diagStoneOp_apply_coord]
      ring⟩

/-- The calculus commutes with `A` on `D(A)`:
`A (f(A) x) = f(A) (A x)`. -/
theorem diagBorel_op_commute (a : ℕ → ℝ) {f : ℝ → ℂ}
    {C : ℝ} (hf : Measurable f)
    (hbf : ∀ u : ℝ, ‖f u‖ ≤ C)
    {x : DiagStoneH} (hx : x ∈ (diagStoneOp a).domain) :
    diagStoneOp a
        ⟨diagBorel a f hf hbf x,
          diagBorel_mem_dom a hf hbf hx⟩
      = diagBorel a f hf hbf (diagStoneOp a ⟨x, hx⟩) := by
  ext n
  rw [diagStoneOp_apply_coord, diagBorel_apply_coord,
    diagBorel_apply_coord, diagStoneOp_apply_coord]
  ring

/-! ## Composition, and recovery of `U(t)` and the resolvent -/

/-- Composition law: `g(f(A)) = (g ∘ f)(A)`, in
diagonal-seat form. Only `g` needs to be bounded; `f`
needs only to be Borel. -/
theorem diagBorel_comp (a : ℕ → ℝ) {f : ℝ → ℝ}
    {g : ℝ → ℂ} {C : ℝ} (hf : Measurable f)
    (hg : Measurable g)
    (hbg : ∀ u : ℝ, ‖g u‖ ≤ C) :
    diagBorel (fun n => f (a n)) g hg hbg
      = diagBorel a (g ∘ f) (hg.comp hf)
          (fun u => hbg (f u)) :=
  diagMul_ext fun _ => rfl

/-- The Stone group inside the calculus:
`(u ↦ exp (i t u))(A) = U(t)`. -/
theorem diagBorel_exp_eq_U (a : ℕ → ℝ) (t : ℝ) :
    diagBorel a
        (fun u : ℝ => Complex.exp (Complex.I * t * u))
        (by measurability)
        (fun u => by
          have h : Complex.I * (t : ℂ) * (u : ℂ)
              = ((t * u : ℝ) : ℂ) * Complex.I := by
            push_cast
            ring
          rw [h, Complex.norm_exp_ofReal_mul_I])
      = diagStoneU a t :=
  diagMul_ext fun _ => rfl

/-- The resolvent inside the calculus:
`(u ↦ (u - z)⁻¹)(A) = (A - z)⁻¹` for `z ∉ ℝ`. -/
theorem diagBorel_resolvent_eq (a : ℕ → ℝ)
    {z : ℂ} (hz : z.im ≠ 0) :
    diagBorel a (fun u : ℝ => ((u : ℂ) - z)⁻¹)
        (by measurability)
        (C := |z.im|⁻¹) (fun u => by
          rw [norm_inv]
          refine inv_anti₀ (abs_pos.mpr hz) ?_
          have him : ((u : ℂ) - z).im = -z.im := by simp
          calc |z.im| = |((u : ℂ) - z).im| := by
                rw [him, abs_neg]
            _ ≤ ‖(u : ℂ) - z‖ :=
                Complex.abs_im_le_norm _)
      = diagStoneResolvent a hz :=
  diagMul_ext fun _ => rfl

/-! ## Bounded pointwise convergence is strong convergence -/

/-- Dominated convergence for the calculus, contractive
form: bounded Borel `fₖ → f` pointwise with sup bounds
`1` gives `fₖ(A) x → f(A) x` for every `x`. -/
theorem diagBorel_tendsto_of_pointwise (a : ℕ → ℝ)
    {f : ℕ → ℝ → ℂ} {g : ℝ → ℂ}
    (hf : ∀ k, Measurable (f k)) (hg : Measurable g)
    (hbf : ∀ k u, ‖f k u‖ ≤ 1)
    (hbg : ∀ u, ‖g u‖ ≤ 1)
    (hlim : ∀ u : ℝ,
      Tendsto (fun k => f k u) atTop (𝓝 (g u)))
    (x : DiagStoneH) :
    Tendsto
      (fun k => diagBorel a (f k) (hf k) (hbf k) x)
      atTop
      (𝓝 (diagBorel a g hg hbg x)) := by
  refine diagStone_tendsto_of_finite_approx
    (F := fun k => diagBorel a (f k) (hf k) (hbf k))
    (G := diagBorel a g hg hbg) ?_ ?_ ?_ x
  · intro k y
    refine (diagBorel_norm_apply_le a (hf k) (hbf k) y).trans ?_
    simp
  · intro y
    refine (diagBorel_norm_apply_le a hg hbg y).trans ?_
    simp
  · rintro y ⟨s, hs⟩
    refine diagStone_tendsto_of_finite_support_coord
      (s := s) ?_ ?_ ?_
    · intro k n hn
      rw [diagBorel_apply_coord, hs n hn, mul_zero]
    · intro n hn
      rw [diagBorel_apply_coord, hs n hn, mul_zero]
    · intro n _
      rw [diagBorel_apply_coord]
      exact (hlim (a n)).mul_const (y n)

/-! ## Kills: boundedness on the seat is necessary -/

/-- Kill: if `f ∘ a` is unbounded on the seat, no bounded
everywhere-defined operator agrees with `f(A)` even on
basis vectors. Boundedness of the Borel function on the
spectrum seat is necessary, not a proof artifact. -/
theorem diagBorel_no_bounded_of_unbounded_on_range
    (a : ℕ → ℝ) (f : ℝ → ℂ)
    (hf : ∀ C : ℝ, ∃ n : ℕ, C < ‖f (a n)‖) :
    ¬ ∃ B : DiagStoneH →L[ℂ] DiagStoneH,
      ∀ n : ℕ, B (diagStoneBasis n)
        = f (a n) • diagStoneBasis n := by
  rintro ⟨B, hB⟩
  obtain ⟨n, hn⟩ := hf ‖B‖
  have hle := B.le_opNorm (diagStoneBasis n)
  rw [hB n, norm_smul, diagStone_norm_basis, mul_one,
    mul_one] at hle
  linarith

/-- Kill: the identity function is Borel but unbounded, so
for unbounded `a` it has no bounded operator — `A` itself
is not in the bounded Borel calculus. -/
theorem diagBorel_id_no_bounded (a : ℕ → ℝ)
    (ha : ∀ C : ℝ, ∃ n : ℕ, C < |a n|) :
    ¬ ∃ B : DiagStoneH →L[ℂ] DiagStoneH,
      ∀ n : ℕ, B (diagStoneBasis n)
        = (a n : ℂ) • diagStoneBasis n :=
  diagBorel_no_bounded_of_unbounded_on_range a
    (fun u : ℝ => (u : ℂ)) (fun C => by
      obtain ⟨n, hn⟩ := ha C
      exact ⟨n, by
        rwa [Complex.norm_real, Real.norm_eq_abs]⟩)

theorem diagBorel_id_not_bounded :
    ¬ ∃ C : ℝ, ∀ u : ℝ, ‖(u : ℂ)‖ ≤ C := by
  rintro ⟨C, hC⟩
  have h := hC (|C| + 1)
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ |C| + 1)] at h
  have := le_abs_self C
  linarith

/-- Kill: the calculus sees only the seat. Off `range a`,
the Borel indicator of a point is a nonzero function whose
operator is `0`: no recovery of `f` off the seat. -/
theorem diagBorel_indicator_off_range (a : ℕ → ℝ)
    {u₀ : ℝ} (hu₀ : u₀ ∉ Set.range a) :
    diagBorel a (({u₀} : Set ℝ).indicator fun _ => (1 : ℂ))
        (measurable_const.indicator
          (measurableSet_singleton u₀))
        (C := 1) (fun u => by
          by_cases hu : u ∈ ({u₀} : Set ℝ) <;>
            simp [Set.indicator_of_mem,
              Set.indicator_of_notMem, hu])
      = 0
    ∧ (({u₀} : Set ℝ).indicator fun _ => (1 : ℂ)) u₀ = 1 := by
  constructor
  · refine (diagMul_ext fun n => ?_).trans diagMul_zero
    have hn : a n ∉ ({u₀} : Set ℝ) := by
      simp only [Set.mem_singleton_iff]
      exact fun h => hu₀ ⟨n, h⟩
    simp [Set.indicator_of_notMem, hn]
  · simp [Set.indicator_of_mem]

/-- Kill, norm form: that off-seat indicator has sup norm
`1` over `ℝ` but operator norm `0` — the norm is the sup
over the seat, not over `ℝ`. -/
theorem diagBorel_indicator_off_range_norm (a : ℕ → ℝ)
    {u₀ : ℝ} (hu₀ : u₀ ∉ Set.range a) :
    ‖diagBorel a (({u₀} : Set ℝ).indicator fun _ => (1 : ℂ))
        (measurable_const.indicator
          (measurableSet_singleton u₀))
        (C := 1) (fun u => by
          by_cases hu : u ∈ ({u₀} : Set ℝ) <;>
            simp [Set.indicator_of_mem,
              Set.indicator_of_notMem, hu])‖ = 0
    ∧ (⨆ u : ℝ,
        ‖(({u₀} : Set ℝ).indicator fun _ => (1 : ℂ)) u‖) = 1 := by
  constructor
  · rw [(diagBorel_indicator_off_range a hu₀).1]
    simp
  · apply le_antisymm
    · refine ciSup_le fun u => ?_
      by_cases hu : u ∈ ({u₀} : Set ℝ) <;>
        simp [Set.indicator_of_mem,
          Set.indicator_of_notMem, hu]
    · have hbdd : BddAbove
          (Set.range fun u : ℝ =>
            ‖(({u₀} : Set ℝ).indicator fun _ => (1 : ℂ)) u‖) :=
        ⟨1, by
          rintro _ ⟨u, rfl⟩
          by_cases hu : u ∈ ({u₀} : Set ℝ) <;>
            simp [Set.indicator_of_mem,
              Set.indicator_of_notMem, hu]⟩
      refine (le_ciSup hbdd u₀).trans_eq' ?_
      simp [Set.indicator_of_mem]

/-! ## The pin -/

/-- The bounded Borel calculus at the diagonal seat,
assembled: `*`-algebra homomorphism laws, sharp norm,
indicators as spectral projections, composition, Stone
group and resolvent recovered, and the unbounded kill.
NO CLAIM, dials 1/4: diagonal seat only, no general
spectral theorem claimed. -/
theorem diagBorel_calculus_pin (a : ℕ → ℝ)
    (ha : ∀ C : ℝ, ∃ n : ℕ, C < |a n|) :
    (∀ {f g : ℝ → ℂ} {C D : ℝ}
        (hf : Measurable f) (hg : Measurable g)
        (hbf : ∀ u : ℝ, ‖f u‖ ≤ C)
        (hbg : ∀ u : ℝ, ‖g u‖ ≤ D),
      diagBorel a (fun u => f u * g u) (hf.mul hg)
          (C := max C 0 * max D 0) (fun u => by
            rw [norm_mul]
            exact mul_le_mul
              (le_trans (hbf u) (le_max_left C 0))
              (le_trans (hbg u) (le_max_left D 0))
              (norm_nonneg _)
              (le_max_right C 0))
        = diagBorel a f hf hbf * diagBorel a g hg hbg)
    ∧ (∀ {f : ℝ → ℂ} {C : ℝ}
        (hf : Measurable f)
        (hbf : ∀ u : ℝ, ‖f u‖ ≤ C),
      ‖diagBorel a f hf hbf‖
        = ⨆ n : ℕ, ‖f (a n)‖)
    ∧ (∀ {S : Set ℝ} (hS : MeasurableSet S),
      diagBorel a (S.indicator fun _ => (1 : ℂ))
          (measurable_const.indicator hS)
          (C := 1) (fun u => by
            by_cases hu : u ∈ S <;>
              simp [Set.indicator_of_mem,
                Set.indicator_of_notMem, hu])
        = diagStoneProj a S)
    ∧ (∀ t : ℝ,
      diagBorel a
          (fun u : ℝ => Complex.exp (Complex.I * t * u))
          (by measurability)
          (fun u => by
            have h : Complex.I * (t : ℂ) * (u : ℂ)
                = ((t * u : ℝ) : ℂ) * Complex.I := by
              push_cast
              ring
            rw [h, Complex.norm_exp_ofReal_mul_I])
        = diagStoneU a t)
    ∧ ¬ ∃ B : DiagStoneH →L[ℂ] DiagStoneH,
        ∀ n : ℕ, B (diagStoneBasis n)
          = (a n : ℂ) • diagStoneBasis n :=
  ⟨fun hf hg hbf hbg => diagBorel_mul a hf hg hbf hbg,
    fun hf hbf => diagBorel_opNorm_eq_iSup a hf hbf,
    fun hS => diagBorel_indicator_eq_proj a hS,
    fun t => diagBorel_exp_eq_U a t,
    diagBorel_id_no_bounded a ha⟩

end ThetLogos
