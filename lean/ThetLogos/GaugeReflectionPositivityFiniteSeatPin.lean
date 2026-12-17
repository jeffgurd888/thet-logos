import Mathlib.Tactic

/-!
# GaugeReflectionPositivityFiniteSeatPin — finite lattice gauge RP seat

**NO CLAIM. Dials 1/4, moved 0. Separate lane file: not imported
into the root, not committed, not pushed, no census change.
Zero sorry target.**

A finite, factorized seat for reflection positivity (RP) with
gauge-invariant observables. A full finite configuration is a
triple `(z, x₊, x₋)`: `z` is the reflection-plane (boundary)
configuration, `x₊` the positive-half configuration and `x₋` its
mirror. Reflection swaps the two halves and fixes the plane.

The Boltzmann weight is *assumed in factorized seat form*
`a z * b z x₊ * b z x₋` with `a ≥ 0` (plane weight times a
half-weight and its mirror). Under that hypothesis the RP
quadratic form for a positive-half observable `F` is exactly a
sum of squares over the plane, hence nonnegative. The associated
finite transfer kernel is the Gram kernel of the half-weight,
hence symmetric with nonnegative quadratic form (transfer-matrix
positivity at this finite seat), and it preserves gauge-invariant
boundary functions when the half-weight is gauge covariant.

## Kills, on the face

* Positivity does **not** require gauge invariance, and this file
  does not pretend otherwise: the sum-of-squares identity holds
  for every observable. Gauge invariance is what an observable
  needs to *descend* through gauge-invariant data, and a concrete
  non-invariant observable is exhibited that cannot so descend.
* Transfer preservation of the gauge-invariant subspace **fails**
  without gauge covariance of the half-weight: concrete finite
  counterexample below.
* The sign hypothesis on the plane weight is essential: with
  `a = -1` the RP form is `-1` on a one-point seat.
* RP / transfer positivity alone gives **no mass gap**: the zero
  half-weight satisfies every positivity statement here and admits
  no positive coercivity constant. No spectral gap, no continuum
  Yang–Mills, no Osterwalder–Schrader reconstruction is proved.

FRONTIER: derive the factorized weight (with the sign of `a`)
from an actual Wilson plaquette action across a reflection plane
(the existing `LatticeReflection` / `LatticePositivity` modules
carry that programme), assemble the physical Hilbert space as the
gauge-invariant quotient, then continuum limit and gap — none of
that is in this file.
-/

namespace ThetLogos

section GaugeRPFinite

variable {Z X G : Type*} [Group G] [MulAction G Z] [MulAction G X]

/-! ## Reflection involution on finite configurations -/

/-- Reflection of a finite configuration `(z, x₊, x₋)`: the plane
configuration `z` is fixed, the two halves are swapped. -/
def gaugeRPReflect (c : Z × X × X) : Z × X × X :=
  (c.1, c.2.2, c.2.1)

/-- Reflection is an involution. -/
theorem gaugeRPReflect_involutive :
    Function.Involutive (gaugeRPReflect (Z := Z) (X := X)) := by
  intro c
  obtain ⟨z, x, y⟩ := c
  rfl

/-- The fixed configurations of reflection are exactly the
diagonal ones, where the two halves agree. -/
theorem gaugeRPReflect_fixed_iff (z : Z) (x y : X) :
    gaugeRPReflect (z, x, y) = (z, x, y) ↔ x = y := by
  constructor
  · intro h
    have h2 := congrArg (fun c : Z × X × X => c.2.1) h
    exact h2.symm
  · intro h
    subst h
    rfl

/-- Positive-half observable, read off a full configuration. -/
def gaugeRPPosObs (F : Z → X → ℝ) (c : Z × X × X) : ℝ :=
  F c.1 c.2.1

/-- Negative-half (reflected) observable, read off a full
configuration. -/
def gaugeRPNegObs (F : Z → X → ℝ) (c : Z × X × X) : ℝ :=
  F c.1 c.2.2

/-- The reflected observable is the positive observable composed
with reflection. -/
theorem gaugeRPNegObs_eq_posObs_comp_reflect (F : Z → X → ℝ) :
    gaugeRPNegObs F = gaugeRPPosObs F ∘ gaugeRPReflect := by
  funext ⟨z, x, y⟩
  rfl

/-! ## Gauge invariance -/

/-- A positive-half observable is gauge invariant when it is
unchanged by the diagonal gauge action on plane and half. -/
def GaugeInvariantObs (F : Z → X → ℝ) : Prop :=
  ∀ (g : G) (z : Z) (x : X), F (g • z) (g • x) = F z x

/-- A boundary function is gauge invariant when it is unchanged
by the gauge action on the plane configuration. -/
def GaugeInvariantFun (f : Z → ℝ) : Prop :=
  ∀ (g : G) (z : Z), f (g • z) = f z

/-- Unnormalized gauge-orbit sum of an observable (finite gauge
group). -/
def gaugeOrbitSum [Fintype G] (F : Z → X → ℝ) : Z → X → ℝ :=
  fun z x => ∑ g : G, F (g • z) (g • x)

/-- The orbit sum of any observable is gauge invariant. -/
theorem gaugeOrbitSum_invariant [Fintype G] (F : Z → X → ℝ) :
    GaugeInvariantObs (G := G) (gaugeOrbitSum (G := G) F) := by
  intro g z x
  unfold gaugeOrbitSum
  rw [← Equiv.sum_comp (Equiv.mulRight g)
    (fun h : G => F (h • z) (h • x))]
  apply Finset.sum_congr rfl
  intro h _
  simp only [Equiv.coe_mulRight]
  rw [mul_smul, mul_smul]

/-- The orbit sum of an already invariant observable is the group
cardinality times the observable. -/
theorem gaugeOrbitSum_of_invariant [Fintype G] {F : Z → X → ℝ}
    (hF : GaugeInvariantObs (G := G) F) (z : Z) (x : X) :
    gaugeOrbitSum (G := G) F z x = (Fintype.card G : ℝ) * F z x := by
  unfold gaugeOrbitSum
  rw [Finset.sum_congr rfl (fun g _ => hF g z x)]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- An observable factoring through gauge-invariant plane and
half data is gauge invariant. Contrapositive (used in the kill
below): a non-invariant observable admits no such descent. -/
theorem gaugeInvariantObs_of_factor {Q R : Type*}
    {q : Z → Q} {r : X → R} {H : Q → R → ℝ} {F : Z → X → ℝ}
    (hq : ∀ (g : G) (z : Z), q (g • z) = q z)
    (hr : ∀ (g : G) (x : X), r (g • x) = r x)
    (hF : ∀ z x, F z x = H (q z) (r x)) :
    GaugeInvariantObs (G := G) F := by
  intro g z x
  rw [hF, hF, hq, hr]

/-! ## The RP quadratic form -/

/-- Finite RP quadratic form for the factorized weight
`a z * b z x₊ * b z x₋` and positive-half observable `F`:
the reflected pairing `∑ a z * b z x * b z y * F z x * F z y`. -/
def gaugeRPForm [Fintype Z] [Fintype X] (a : Z → ℝ) (b F : Z → X → ℝ) : ℝ :=
  ∑ z, ∑ x, ∑ y, a z * b z x * b z y * F z x * F z y

/-- The RP form is exactly a sum of squares over the plane:
the factorization identity, no sign hypothesis needed. -/
theorem gaugeRPForm_eq_sum_sq [Fintype Z] [Fintype X] (a : Z → ℝ) (b F : Z → X → ℝ) :
    gaugeRPForm a b F
      = ∑ z, a z * (∑ x, b z x * F z x) ^ 2 := by
  unfold gaugeRPForm
  apply Finset.sum_congr rfl
  intro z _
  rw [sq, Finset.sum_mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- RP positivity at the finite seat: nonnegative plane weight
gives a nonnegative RP form, for every observable. -/
theorem gaugeRPForm_nonneg [Fintype Z] [Fintype X] {a : Z → ℝ} (ha : ∀ z, 0 ≤ a z)
    (b F : Z → X → ℝ) :
    0 ≤ gaugeRPForm a b F := by
  rw [gaugeRPForm_eq_sum_sq]
  apply Finset.sum_nonneg
  intro z _
  exact mul_nonneg (ha z) (sq_nonneg _)

/-- RP positivity for gauge-invariant observables, as a named
corollary. Honest fence: invariance is not used — positivity
holds for all observables at this seat; invariance is the
descent / physical-subspace condition, priced in the kills. -/
theorem gaugeRPForm_nonneg_of_gaugeInvariant [Fintype Z] [Fintype X] {a : Z → ℝ}
    (ha : ∀ z, 0 ≤ a z) (b : Z → X → ℝ) {F : Z → X → ℝ}
    (_hF : GaugeInvariantObs (G := G) F) :
    0 ≤ gaugeRPForm a b F :=
  gaugeRPForm_nonneg ha b F

/-- The RP form vanishes on the zero observable. -/
theorem gaugeRPForm_zero_obs [Fintype Z] [Fintype X] (a : Z → ℝ) (b : Z → X → ℝ) :
    gaugeRPForm a b (fun _ _ => 0) = 0 := by
  simp [gaugeRPForm]

/-- The RP form is homogeneous of degree two in the observable. -/
theorem gaugeRPForm_smul_obs [Fintype Z] [Fintype X] (a : Z → ℝ) (b F : Z → X → ℝ)
    (c : ℝ) :
    gaugeRPForm a b (fun z x => c * F z x)
      = c ^ 2 * gaugeRPForm a b F := by
  rw [gaugeRPForm_eq_sum_sq, gaugeRPForm_eq_sum_sq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  have hsum : (∑ x, b z x * (c * F z x))
      = c * ∑ x, b z x * F z x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hsum]
  ring

/-- With gauge-invariant plane weight, gauge-covariant half-weight
and gauge-invariant observable, every summand of the RP form is
gauge invariant. -/
theorem gaugeRPForm_summand_invariant {a : Z → ℝ} {b F : Z → X → ℝ}
    (ha : GaugeInvariantFun (G := G) a)
    (hb : GaugeInvariantObs (G := G) b)
    (hF : GaugeInvariantObs (G := G) F)
    (g : G) (z : Z) (x y : X) :
    a (g • z) * b (g • z) (g • x) * b (g • z) (g • y)
        * F (g • z) (g • x) * F (g • z) (g • y)
      = a z * b z x * b z y * F z x * F z y := by
  rw [ha g z, hb g z x, hb g z y, hF g z x, hF g z y]

/-! ## Finite transfer matrix -/

/-- Finite transfer kernel: the Gram kernel of the half-weight
over the half configuration. -/
def gaugeRPTransferKernel [Fintype X] (b : Z → X → ℝ) (z z' : Z) : ℝ :=
  ∑ x, b z x * b z' x

/-- Finite transfer operator on boundary functions. -/
def gaugeRPTransfer [Fintype Z] [Fintype X] (b : Z → X → ℝ) (f : Z → ℝ) (z : Z) : ℝ :=
  ∑ z', gaugeRPTransferKernel b z z' * f z'

/-- The transfer kernel is symmetric. -/
theorem gaugeRPTransferKernel_symm [Fintype X] (b : Z → X → ℝ) (z z' : Z) :
    gaugeRPTransferKernel b z z' = gaugeRPTransferKernel b z' z := by
  unfold gaugeRPTransferKernel
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- The transfer quadratic form is exactly a sum of squares over
the half configuration. -/
theorem gaugeRPTransfer_quad_eq_sum_sq [Fintype Z] [Fintype X] (b : Z → X → ℝ)
    (f : Z → ℝ) :
    (∑ z, ∑ z', f z * gaugeRPTransferKernel b z z' * f z')
      = ∑ x, (∑ z, f z * b z x) ^ 2 := by
  have step : ∀ z : Z,
      (∑ z', f z * (∑ x, b z x * b z' x) * f z')
        = ∑ x, ∑ z', f z * (b z x * b z' x) * f z' := by
    intro z
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z' _
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  calc (∑ z, ∑ z', f z * gaugeRPTransferKernel b z z' * f z')
      = ∑ z, ∑ x, ∑ z', f z * (b z x * b z' x) * f z' := by
        apply Finset.sum_congr rfl
        intro z _
        exact step z
    _ = ∑ x, ∑ z, ∑ z', f z * (b z x * b z' x) * f z' :=
        Finset.sum_comm
    _ = ∑ x, (∑ z, f z * b z x) ^ 2 := by
        apply Finset.sum_congr rfl
        intro x _
        rw [sq, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        apply Finset.sum_congr rfl
        intro z' _
        ring

/-- Transfer-matrix positivity at the finite seat: the transfer
quadratic form is nonnegative for every boundary function, in
particular for gauge-invariant ones. -/
theorem gaugeRPTransfer_quad_nonneg [Fintype Z] [Fintype X] (b : Z → X → ℝ) (f : Z → ℝ) :
    0 ≤ ∑ z, ∑ z', f z * gaugeRPTransferKernel b z z' * f z' := by
  rw [gaugeRPTransfer_quad_eq_sum_sq]
  exact Finset.sum_nonneg (fun x _ => sq_nonneg _)

/-- The transfer operator is self-adjoint for the finite counting
pairing. -/
theorem gaugeRPTransfer_self_adjoint [Fintype Z] [Fintype X] (b : Z → X → ℝ)
    (f h : Z → ℝ) :
    (∑ z, f z * gaugeRPTransfer b h z)
      = ∑ z, h z * gaugeRPTransfer b f z := by
  unfold gaugeRPTransfer
  calc (∑ z, f z * ∑ z', gaugeRPTransferKernel b z z' * h z')
      = ∑ z, ∑ z', f z * (gaugeRPTransferKernel b z z' * h z') := by
        apply Finset.sum_congr rfl
        intro z _
        rw [Finset.mul_sum]
    _ = ∑ z', ∑ z, f z * (gaugeRPTransferKernel b z z' * h z') :=
        Finset.sum_comm
    _ = ∑ z, h z * ∑ z', gaugeRPTransferKernel b z z' * f z' := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        rw [gaugeRPTransferKernel_symm b z a]
        ring

/-- A gauge-covariant half-weight gives a gauge-invariant
transfer kernel. -/
theorem gaugeRPTransferKernel_invariant [Fintype X] {b : Z → X → ℝ}
    (hb : GaugeInvariantObs (G := G) b) (g : G) (z z' : Z) :
    gaugeRPTransferKernel b (g • z) (g • z')
      = gaugeRPTransferKernel b z z' := by
  unfold gaugeRPTransferKernel
  rw [← Equiv.sum_comp (MulAction.toPerm g)
    (fun x : X => b (g • z) x * b (g • z') x)]
  apply Finset.sum_congr rfl
  intro x _
  simp only [MulAction.toPerm_apply]
  rw [hb g z x, hb g z' x]

/-- With a gauge-covariant half-weight, the transfer operator
preserves gauge-invariant boundary functions: it restricts to
the physical (gauge-invariant) subspace at this finite seat. -/
theorem gaugeRPTransfer_preserves_invariant [Fintype Z] [Fintype X] {b : Z → X → ℝ}
    (hb : GaugeInvariantObs (G := G) b) {f : Z → ℝ}
    (hf : GaugeInvariantFun (G := G) f) :
    GaugeInvariantFun (G := G) (gaugeRPTransfer b f) := by
  intro g z
  unfold gaugeRPTransfer
  rw [← Equiv.sum_comp (MulAction.toPerm g)
    (fun z' : Z => gaugeRPTransferKernel b (g • z) z' * f z')]
  apply Finset.sum_congr rfl
  intro z' _
  simp only [MulAction.toPerm_apply]
  rw [gaugeRPTransferKernel_invariant hb g z z', hf g z']

end GaugeRPFinite

/-! ## Kills: concrete finite counterexamples -/

/-- KILL: a concrete non-gauge-invariant observable on the
two-point seat (gauge group = permutations of `Fin 2`). -/
theorem gaugeRP_kill_noninvariant_obs :
    ¬ GaugeInvariantObs (G := Equiv.Perm (Fin 2))
      ((fun z _ => if z = 0 then (1 : ℝ) else 0) :
        Fin 2 → Fin 2 → ℝ) := by
  intro h
  have h01 := h (Equiv.swap 0 1) 0 0
  simp at h01

/-- KILL: that non-invariant observable cannot descend through
any gauge-invariant plane/half data. Non-invariance is exactly
the obstruction to descent; positivity was never the issue. -/
theorem gaugeRP_kill_noninvariant_no_descent {Q R : Type*}
    (q : Fin 2 → Q) (r : Fin 2 → R) (H : Q → R → ℝ)
    (hq : ∀ (g : Equiv.Perm (Fin 2)) (z : Fin 2), q (g • z) = q z)
    (hr : ∀ (g : Equiv.Perm (Fin 2)) (x : Fin 2), r (g • x) = r x) :
    ¬ (∀ z x, (if z = 0 then (1 : ℝ) else 0) = H (q z) (r x)) := by
  intro hF
  exact gaugeRP_kill_noninvariant_obs
    (gaugeInvariantObs_of_factor hq hr hF)

/-- KILL: without gauge covariance of the half-weight, the
transfer operator need not preserve gauge-invariant boundary
functions — even starting from the constant function. -/
theorem gaugeRP_kill_transfer_not_preserve :
    ¬ GaugeInvariantFun (G := Equiv.Perm (Fin 2))
      (gaugeRPTransfer
        ((fun z _ => if z = 0 then (1 : ℝ) else 0) :
          Fin 2 → Unit → ℝ)
        ((fun _ => (1 : ℝ)) : Fin 2 → ℝ)) := by
  intro h
  have h01 := h (Equiv.swap 0 1) 0
  simp [gaugeRPTransfer, gaugeRPTransferKernel]
    at h01

/-- KILL: the sign hypothesis on the plane weight is essential.
On the one-point seat with `a = -1`, the RP form is `-1`. -/
theorem gaugeRP_kill_negative_plane_weight :
    gaugeRPForm (Z := Unit) (X := Unit)
        (fun _ => -1) (fun _ _ => 1) (fun _ _ => 1) = -1 := by
  simp [gaugeRPForm]

/-- KILL: RP / transfer positivity alone implies no mass gap and
no coercivity. The zero half-weight is reflection positive at
this seat yet admits no positive constant `Δ` bounding its
transfer form below by `Δ * ∑ f²`. A gap is extra structure,
not a corollary of positivity. -/
theorem gaugeRP_kill_positivity_no_gap :
    ¬ ∃ Δ : ℝ, 0 < Δ ∧ ∀ f : Fin 2 → ℝ,
      Δ * (∑ z, f z ^ 2)
        ≤ ∑ z, ∑ z', f z
            * gaugeRPTransferKernel ((fun _ _ => (0 : ℝ)) : Fin 2 → Fin 2 → ℝ) z z'
            * f z' := by
  rintro ⟨Δ, hΔ, hle⟩
  have h := hle (fun _ => 1)
  simp [gaugeRPTransferKernel] at h
  linarith

end ThetLogos
