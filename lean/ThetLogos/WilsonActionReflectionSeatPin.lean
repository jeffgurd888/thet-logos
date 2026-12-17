import ThetLogos.GaugeReflectionPositivityFiniteSeatPin

/-!
# WilsonActionReflectionSeatPin — factorized RP weight from a finite
Wilson-type plaquette action across a reflection plane

**NO CLAIM. Dials 1/4, moved 0. Separate lane file: not imported
into the root, not committed, not pushed, no census change.
Zero sorry target.**

This closes, at a finite seat, the frontier named in
`GaugeReflectionPositivityFiniteSeatPin`: there the factorized
weight `a z * b z x₊ * b z x₋` was *assumed*. Here it is *derived*
from a Wilson-type plaquette action.

## The seat, stated exactly

A configuration is `(z, x₊, x₋)`: `z` is the reflection-plane
configuration (all data shared by the two halves), `x₊` the
positive-half configuration, `x₋` its mirror. Plaquettes come in
the trichotomy familiar from `LatticeReflection`'s action split
`S = S₊ + S₋ + S₀`, here classified by *dependence*:

* plane plaquettes `i : I`, normalized trace `t₀ i z` depending
  only on the plane;
* half plaquettes `j : J`, normalized trace `t j z x` depending
  on the plane and one half, with the *same* `t` on the mirror
  half (reflection symmetry of the action);
* **no plaquette depending on both halves except through `z`.**

The Wilson-type action is the `LatticeGauge` density
`1 − t` (i.e. `1 − (1/d) Re tr ρ(U_p)`) summed with coupling
`β`, exactly as in `wilsonAction`:
`S_β(z,x₊,x₋) = β·Σᵢ(1−t₀ i z) + β·Σⱼ(1−t j z x₊)
  + β·Σⱼ(1−t j z x₋)`.

## What is proved

* Exact factorization of the Boltzmann weight:
  `exp(−S_β) = a z * b z x₊ * b z x₋` with
  `a z = exp(−β·Σᵢ(1−t₀ i z))`, `b z x = exp(−β·Σⱼ(1−t j z x))`.
* The sign is derived, not assumed: `a z > 0` and `b z x > 0`
  for **every** real `β` and every trace data, because both are
  exponentials of real numbers.
* The RP pairing `∑_{z,x,y} exp(−S_β z x y) F z x F z y` equals
  `gaugeRPForm a b F`, hence is exactly the sum of squares
  `∑_z a z (∑_x b z x F z x)²`, hence nonnegative; the
  normalized pairing (divided by the positive partition sum)
  is nonnegative too. Transfer-kernel positivity for `b` is
  inherited from the previous seat.
* Gauge invariance of `a`, `b`, and the weight when the traces
  are gauge invariant; reflection invariance of action and
  weight; `β = 0` and trivial-trace (`t = 1`) normalizations;
  `β ↦ −β` reciprocates the weight.
* Coupling sign controls suppression vs enhancement, not RP:
  with the normalized-trace bound `t ≤ 1`, `β ≥ 0` gives
  `S_β ≥ 0` and weight `≤ 1`.

## Kills, on the face

* **Sign kill:** negating the Boltzmann prefactor (the one sign
  the exponential cannot produce) makes the RP pairing `-1`
  on the one-point seat. The derived `a > 0` is load-bearing.
* **Crossing kill (factorization):** a single plaquette coupling
  the two halves directly, `t(x,y) = 1` if `x = y` else `0` on
  `Fin 2`, at the *positive* coupling `β = log 2`, has weight
  `1` on the diagonal and `1/2` off it, which admits **no**
  factorization `a * b x * b y` (rank-one identity
  `w₀₀w₁₁ = w₀₁w₁₀` fails: `1 ≠ 1/4`). The
  no-direct-half–half-plaquette hypothesis is essential for
  exact factorization, not a convenience.
* **Crossing + coupling-sign kill (RP itself):** the same
  crossing plaquette at `β = −log 2` has weight `1`/`2` and RP
  pairing `-2 < 0` for `F = (1,−1)`. Reflection positivity
  genuinely fails once halves couple directly at the wrong
  coupling sign.
* **Coupling-sign kill (necessity):** `β ≥ 0` is *not* necessary
  for RP at this seat — `β = −1` is reflection positive for
  every observable, since `a` stays positive. What `β < 0`
  breaks is suppression: the weight exceeds `1` (concrete
  value `exp 3` below). Anyone claiming "RP forces `β ≥ 0`
  here" is refuted; anyone claiming "`β < 0` is harmless
  physics" is refuted by the enhancement and the crossing kill.
* **Trace-bound kill:** without `t ≤ 1` the action at `β > 0`
  can be negative (concrete `t = 2` below); the bound is what
  the unitary trace estimate in `LatticeGauge` supplies, and
  it is needed for `S_β ≥ 0`, though not for RP.

## Fence / frontier

This is a finite seat with plaquettes classified by dependence.
It does **not** identify the torus crossing action `S₀` of
`LatticeReflection` with plane-only dependence, and it does not
touch the Peter–Weyl / character-expansion input that
`LatticePositivity` names as missing for general-`β` positivity
on the torus (where the fixed-stratum kernel alone is not
positive — the crossing kill above is the finite shadow of
exactly that phenomenon). No continuum Yang–Mills, no
Osterwalder–Schrader reconstruction, no Hilbert-space quotient,
no mass gap: FRONTIER, none claimed.
-/

namespace ThetLogos

section WilsonSeat

variable {Z X I J : Type*} [Fintype Z] [Fintype X] [Fintype I] [Fintype J]

/-! ## The Wilson-type action on the reflection seat -/

/-- Plane part of the action: `β` times the sum of Wilson
densities `1 − t₀` over plane plaquettes. -/
def wilsonSeatPlaneAction (β : ℝ) (t₀ : I → Z → ℝ) (z : Z) : ℝ :=
  β * ∑ i, (1 - t₀ i z)

/-- Half part of the action: `β` times the sum of Wilson
densities `1 − t` over half plaquettes. The same `t` is used on
both halves — this is reflection symmetry of the action. -/
def wilsonSeatHalfAction (β : ℝ) (t : J → Z → X → ℝ) (z : Z) (x : X) : ℝ :=
  β * ∑ j, (1 - t j z x)

/-- The full Wilson-type action across the reflection plane:
plane term plus positive-half term plus mirror term. No term
couples the two halves except through the plane `z`. -/
def wilsonSeatAction (β : ℝ) (t₀ : I → Z → ℝ) (t : J → Z → X → ℝ)
    (z : Z) (x y : X) : ℝ :=
  wilsonSeatPlaneAction β t₀ z
    + wilsonSeatHalfAction β t z x
    + wilsonSeatHalfAction β t z y

/-- Plane weight `a z = exp(−S₀(z))`. -/
noncomputable def wilsonSeatPlaneWeight (β : ℝ) (t₀ : I → Z → ℝ) (z : Z) : ℝ :=
  Real.exp (-wilsonSeatPlaneAction β t₀ z)

/-- Half weight `b z x = exp(−S₊(z,x))`, same on the mirror. -/
noncomputable def wilsonSeatHalfWeight (β : ℝ) (t : J → Z → X → ℝ) (z : Z) (x : X) : ℝ :=
  Real.exp (-wilsonSeatHalfAction β t z x)

/-- Boltzmann weight of the full configuration. -/
noncomputable def wilsonSeatWeight (β : ℝ) (t₀ : I → Z → ℝ) (t : J → Z → X → ℝ)
    (z : Z) (x y : X) : ℝ :=
  Real.exp (-wilsonSeatAction β t₀ t z x y)

/-- RP pairing for a general weight `w` and positive-half
observable `F`: `∑ w z x y * F z x * F z y`. -/
def wilsonSeatPairing (w : Z → X → X → ℝ) (F : Z → X → ℝ) : ℝ :=
  ∑ z, ∑ x, ∑ y, w z x y * F z x * F z y

/-- The RP form of the Wilson seat, in the factorized form of
`GaugeReflectionPositivityFiniteSeatPin`. -/
noncomputable def wilsonSeatRPForm (β : ℝ) (t₀ : I → Z → ℝ) (t : J → Z → X → ℝ)
    (F : Z → X → ℝ) : ℝ :=
  gaugeRPForm (wilsonSeatPlaneWeight β t₀) (wilsonSeatHalfWeight β t) F

/-- Finite partition sum of the seat. -/
noncomputable def wilsonSeatPartition (β : ℝ) (t₀ : I → Z → ℝ) (t : J → Z → X → ℝ) : ℝ :=
  ∑ z, ∑ x, ∑ y, wilsonSeatWeight β t₀ t z x y

/-! ## Action symmetries and normalizations -/

omit [Fintype Z] [Fintype X] in
/-- The action is reflection invariant: swapping the halves
changes nothing, because both halves carry the same `t`. -/
theorem wilsonSeatAction_reflect (β : ℝ) (t₀ : I → Z → ℝ)
    (t : J → Z → X → ℝ) (z : Z) (x y : X) :
    wilsonSeatAction β t₀ t z y x = wilsonSeatAction β t₀ t z x y := by
  unfold wilsonSeatAction
  ring

omit [Fintype Z] [Fintype X] in
/-- At zero coupling the action vanishes identically. -/
theorem wilsonSeatAction_zero_beta (t₀ : I → Z → ℝ) (t : J → Z → X → ℝ)
    (z : Z) (x y : X) :
    wilsonSeatAction 0 t₀ t z x y = 0 := by
  simp [wilsonSeatAction, wilsonSeatPlaneAction, wilsonSeatHalfAction]

omit [Fintype Z] in
/-- Flipping the coupling sign negates the plane action. -/
theorem wilsonSeatPlaneAction_neg_beta (β : ℝ) (t₀ : I → Z → ℝ) (z : Z) :
    wilsonSeatPlaneAction (-β) t₀ z = -wilsonSeatPlaneAction β t₀ z := by
  simp [wilsonSeatPlaneAction, neg_mul]

omit [Fintype Z] [Fintype X] in
/-- Flipping the coupling sign negates the half action. -/
theorem wilsonSeatHalfAction_neg_beta (β : ℝ) (t : J → Z → X → ℝ)
    (z : Z) (x : X) :
    wilsonSeatHalfAction (-β) t z x = -wilsonSeatHalfAction β t z x := by
  simp [wilsonSeatHalfAction, neg_mul]

omit [Fintype Z] [Fintype X] in
/-- Flipping the coupling sign negates the full action. -/
theorem wilsonSeatAction_neg_beta (β : ℝ) (t₀ : I → Z → ℝ)
    (t : J → Z → X → ℝ) (z : Z) (x y : X) :
    wilsonSeatAction (-β) t₀ t z x y = -wilsonSeatAction β t₀ t z x y := by
  unfold wilsonSeatAction
  rw [wilsonSeatPlaneAction_neg_beta, wilsonSeatHalfAction_neg_beta,
    wilsonSeatHalfAction_neg_beta]
  ring

omit [Fintype Z] [Fintype X] in
/-- Trivial plaquettes (`t₀ = 1`, `t = 1`, the identity
configuration) have zero action at every coupling: the Wilson
normalization `S_β(1) = 0` at this seat. -/
theorem wilsonSeatAction_trivial (β : ℝ) {t₀ : I → Z → ℝ}
    {t : J → Z → X → ℝ} (ht₀ : ∀ i z, t₀ i z = 1)
    (ht : ∀ j z x, t j z x = 1) (z : Z) (x y : X) :
    wilsonSeatAction β t₀ t z x y = 0 := by
  simp [wilsonSeatAction, wilsonSeatPlaneAction, wilsonSeatHalfAction,
    ht₀, ht]

/-! ## Exact factorization and the derived sign -/

omit [Fintype Z] [Fintype X] in
/-- **Exact factorization.** The Boltzmann weight of the
Wilson-type action is `a z * b z x * b z y`: plane weight times
half weight times its mirror. This is the derivation the
previous seat assumed. -/
theorem wilsonSeatWeight_factor (β : ℝ) (t₀ : I → Z → ℝ)
    (t : J → Z → X → ℝ) (z : Z) (x y : X) :
    wilsonSeatWeight β t₀ t z x y
      = wilsonSeatPlaneWeight β t₀ z
        * wilsonSeatHalfWeight β t z x
        * wilsonSeatHalfWeight β t z y := by
  unfold wilsonSeatWeight wilsonSeatPlaneWeight wilsonSeatHalfWeight
    wilsonSeatAction
  have h : -(wilsonSeatPlaneAction β t₀ z
        + wilsonSeatHalfAction β t z x
        + wilsonSeatHalfAction β t z y)
      = -wilsonSeatPlaneAction β t₀ z
        + -wilsonSeatHalfAction β t z x
        + -wilsonSeatHalfAction β t z y := by ring
  rw [h, Real.exp_add, Real.exp_add]

omit [Fintype Z] in
/-- **The derived sign.** The plane weight is strictly positive
for every real coupling and all trace data — it is an
exponential. The hypothesis `a ≥ 0` of the previous seat is
here a theorem, with room to spare. -/
theorem wilsonSeatPlaneWeight_pos (β : ℝ) (t₀ : I → Z → ℝ) (z : Z) :
    0 < wilsonSeatPlaneWeight β t₀ z :=
  Real.exp_pos _

omit [Fintype Z] [Fintype X] in
/-- The half weight is strictly positive for every real
coupling and all trace data. -/
theorem wilsonSeatHalfWeight_pos (β : ℝ) (t : J → Z → X → ℝ)
    (z : Z) (x : X) :
    0 < wilsonSeatHalfWeight β t z x :=
  Real.exp_pos _

omit [Fintype Z] [Fintype X] in
/-- The full Boltzmann weight is strictly positive. -/
theorem wilsonSeatWeight_pos (β : ℝ) (t₀ : I → Z → ℝ)
    (t : J → Z → X → ℝ) (z : Z) (x y : X) :
    0 < wilsonSeatWeight β t₀ t z x y :=
  Real.exp_pos _

omit [Fintype Z] [Fintype X] in
/-- The weight is reflection invariant. -/
theorem wilsonSeatWeight_reflect (β : ℝ) (t₀ : I → Z → ℝ)
    (t : J → Z → X → ℝ) (z : Z) (x y : X) :
    wilsonSeatWeight β t₀ t z y x = wilsonSeatWeight β t₀ t z x y := by
  unfold wilsonSeatWeight
  rw [wilsonSeatAction_reflect]

omit [Fintype Z] [Fintype X] in
/-- At zero coupling the weight is identically `1`. -/
theorem wilsonSeatWeight_zero_beta (t₀ : I → Z → ℝ) (t : J → Z → X → ℝ)
    (z : Z) (x y : X) :
    wilsonSeatWeight 0 t₀ t z x y = 1 := by
  simp [wilsonSeatWeight, wilsonSeatAction_zero_beta]

omit [Fintype Z] [Fintype X] in
/-- Flipping the coupling sign reciprocates the weight. -/
theorem wilsonSeatWeight_neg_beta (β : ℝ) (t₀ : I → Z → ℝ)
    (t : J → Z → X → ℝ) (z : Z) (x y : X) :
    wilsonSeatWeight (-β) t₀ t z x y
      = (wilsonSeatWeight β t₀ t z x y)⁻¹ := by
  unfold wilsonSeatWeight
  rw [wilsonSeatAction_neg_beta]
  simp [Real.exp_neg]

/-! ## Reflection positivity: pairing = sum of squares -/

/-- The RP pairing of the Wilson weight is exactly the
factorized RP form of the previous seat, with the derived
`a` and `b`. -/
theorem wilsonSeatPairing_eq_gaugeRPForm (β : ℝ) (t₀ : I → Z → ℝ)
    (t : J → Z → X → ℝ) (F : Z → X → ℝ) :
    wilsonSeatPairing (wilsonSeatWeight β t₀ t) F
      = wilsonSeatRPForm β t₀ t F := by
  unfold wilsonSeatPairing wilsonSeatRPForm gaugeRPForm
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [wilsonSeatWeight_factor]

/-- The RP pairing is exactly a sum of squares over the plane,
with the derived positive plane weight as coefficient. -/
theorem wilsonSeatPairing_eq_sum_sq (β : ℝ) (t₀ : I → Z → ℝ)
    (t : J → Z → X → ℝ) (F : Z → X → ℝ) :
    wilsonSeatPairing (wilsonSeatWeight β t₀ t) F
      = ∑ z, wilsonSeatPlaneWeight β t₀ z
          * (∑ x, wilsonSeatHalfWeight β t z x * F z x) ^ 2 := by
  rw [wilsonSeatPairing_eq_gaugeRPForm]
  unfold wilsonSeatRPForm
  exact gaugeRPForm_eq_sum_sq _ _ _

/-- **Reflection positivity at the Wilson seat**, for every
real coupling, all trace data, and every positive-half
observable. No sign hypothesis is assumed: it was derived. -/
theorem wilsonSeatPairing_nonneg (β : ℝ) (t₀ : I → Z → ℝ)
    (t : J → Z → X → ℝ) (F : Z → X → ℝ) :
    0 ≤ wilsonSeatPairing (wilsonSeatWeight β t₀ t) F := by
  rw [wilsonSeatPairing_eq_sum_sq]
  apply Finset.sum_nonneg
  intro z _
  exact mul_nonneg (wilsonSeatPlaneWeight_pos β t₀ z).le (sq_nonneg _)

/-- The factorized RP form is nonnegative at every coupling. -/
theorem wilsonSeatRPForm_nonneg (β : ℝ) (t₀ : I → Z → ℝ)
    (t : J → Z → X → ℝ) (F : Z → X → ℝ) :
    0 ≤ wilsonSeatRPForm β t₀ t F := by
  rw [← wilsonSeatPairing_eq_gaugeRPForm]
  exact wilsonSeatPairing_nonneg β t₀ t F

/-- The partition sum is strictly positive on a nonempty seat. -/
theorem wilsonSeatPartition_pos [Nonempty Z] [Nonempty X]
    (β : ℝ) (t₀ : I → Z → ℝ) (t : J → Z → X → ℝ) :
    0 < wilsonSeatPartition β t₀ t := by
  unfold wilsonSeatPartition
  apply Finset.sum_pos
  · intro z _
    apply Finset.sum_pos
    · intro x _
      apply Finset.sum_pos
      · intro y _
        exact wilsonSeatWeight_pos β t₀ t z x y
      · exact ⟨Classical.arbitrary X, Finset.mem_univ _⟩
    · exact ⟨Classical.arbitrary X, Finset.mem_univ _⟩
  · exact ⟨Classical.arbitrary Z, Finset.mem_univ _⟩

/-- Normalized RP expectation `⟨(θF)·F⟩` at the seat is
nonnegative: pairing divided by the partition sum. -/
theorem wilsonSeatPairing_div_partition_nonneg [Nonempty Z] [Nonempty X]
    (β : ℝ) (t₀ : I → Z → ℝ) (t : J → Z → X → ℝ) (F : Z → X → ℝ) :
    0 ≤ wilsonSeatPairing (wilsonSeatWeight β t₀ t) F
        / wilsonSeatPartition β t₀ t :=
  div_nonneg (wilsonSeatPairing_nonneg β t₀ t F)
    (wilsonSeatPartition_pos β t₀ t).le

/-- Transfer-kernel positivity for the derived half weight,
inherited from the previous seat's Gram kernel. -/
theorem wilsonSeatTransfer_quad_nonneg (β : ℝ) (t : J → Z → X → ℝ)
    (f : Z → ℝ) :
    0 ≤ ∑ z, ∑ z', f z
        * gaugeRPTransferKernel (wilsonSeatHalfWeight β t) z z' * f z' :=
  gaugeRPTransfer_quad_nonneg _ f

/-! ## Coupling sign: suppression, not positivity -/

omit [Fintype Z] in
/-- With the normalized-trace bound `t₀ ≤ 1` and `β ≥ 0`, the
plane action is nonnegative. -/
theorem wilsonSeatPlaneAction_nonneg {β : ℝ} (hβ : 0 ≤ β)
    {t₀ : I → Z → ℝ} (ht₀ : ∀ i z, t₀ i z ≤ 1) (z : Z) :
    0 ≤ wilsonSeatPlaneAction β t₀ z :=
  mul_nonneg hβ (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (ht₀ i z))

omit [Fintype Z] [Fintype X] in
/-- With the normalized-trace bound `t ≤ 1` and `β ≥ 0`, the
half action is nonnegative. -/
theorem wilsonSeatHalfAction_nonneg {β : ℝ} (hβ : 0 ≤ β)
    {t : J → Z → X → ℝ} (ht : ∀ j z x, t j z x ≤ 1) (z : Z) (x : X) :
    0 ≤ wilsonSeatHalfAction β t z x :=
  mul_nonneg hβ (Finset.sum_nonneg fun j _ => sub_nonneg.mpr (ht j z x))

omit [Fintype Z] [Fintype X] in
/-- With trace bounds and `β ≥ 0`, the full action is
nonnegative. -/
theorem wilsonSeatAction_nonneg {β : ℝ} (hβ : 0 ≤ β)
    {t₀ : I → Z → ℝ} {t : J → Z → X → ℝ}
    (ht₀ : ∀ i z, t₀ i z ≤ 1) (ht : ∀ j z x, t j z x ≤ 1)
    (z : Z) (x y : X) :
    0 ≤ wilsonSeatAction β t₀ t z x y :=
  add_nonneg
    (add_nonneg (wilsonSeatPlaneAction_nonneg hβ ht₀ z)
      (wilsonSeatHalfAction_nonneg hβ ht z x))
    (wilsonSeatHalfAction_nonneg hβ ht z y)

omit [Fintype Z] [Fintype X] in
/-- With trace bounds and `β ≥ 0`, the Boltzmann weight is at
most `1`: positive coupling suppresses. -/
theorem wilsonSeatWeight_le_one {β : ℝ} (hβ : 0 ≤ β)
    {t₀ : I → Z → ℝ} {t : J → Z → X → ℝ}
    (ht₀ : ∀ i z, t₀ i z ≤ 1) (ht : ∀ j z x, t j z x ≤ 1)
    (z : Z) (x y : X) :
    wilsonSeatWeight β t₀ t z x y ≤ 1 := by
  unfold wilsonSeatWeight
  calc Real.exp (-wilsonSeatAction β t₀ t z x y)
      ≤ Real.exp 0 :=
        Real.exp_le_exp.mpr
          (neg_nonpos.mpr (wilsonSeatAction_nonneg hβ ht₀ ht z x y))
    _ = 1 := Real.exp_zero

/-! ## Gauge invariance from invariant traces -/

section Gauge

variable {G : Type*} [Group G] [MulAction G Z] [MulAction G X]

omit [Fintype Z] in
/-- Gauge-invariant plane traces give a gauge-invariant plane
weight. -/
theorem wilsonSeatPlaneWeight_invariant (β : ℝ) {t₀ : I → Z → ℝ}
    (ht₀ : ∀ (g : G) (i : I) (z : Z), t₀ i (g • z) = t₀ i z) :
    GaugeInvariantFun (G := G) (wilsonSeatPlaneWeight β t₀) := by
  intro g z
  have hsum : (∑ i, (1 - t₀ i (g • z))) = ∑ i, (1 - t₀ i z) :=
    Finset.sum_congr rfl fun i _ => by rw [ht₀ g i z]
  unfold wilsonSeatPlaneWeight wilsonSeatPlaneAction
  rw [hsum]

omit [Fintype Z] [Fintype X] in
/-- Gauge-invariant half traces give a gauge-covariant half
weight, in the previous seat's sense. -/
theorem wilsonSeatHalfWeight_invariant (β : ℝ) {t : J → Z → X → ℝ}
    (ht : ∀ (g : G) (j : J) (z : Z) (x : X),
      t j (g • z) (g • x) = t j z x) :
    GaugeInvariantObs (G := G) (wilsonSeatHalfWeight β t) := by
  intro g z x
  have hsum : (∑ j, (1 - t j (g • z) (g • x)))
      = ∑ j, (1 - t j z x) :=
    Finset.sum_congr rfl fun j _ => by rw [ht g j z x]
  unfold wilsonSeatHalfWeight wilsonSeatHalfAction
  rw [hsum]

omit [Fintype Z] [Fintype X] in
/-- The full weight is invariant under the diagonal gauge
action when both trace families are. -/
theorem wilsonSeatWeight_invariant (β : ℝ) {t₀ : I → Z → ℝ}
    {t : J → Z → X → ℝ}
    (ht₀ : ∀ (g : G) (i : I) (z : Z), t₀ i (g • z) = t₀ i z)
    (ht : ∀ (g : G) (j : J) (z : Z) (x : X),
      t j (g • z) (g • x) = t j z x)
    (g : G) (z : Z) (x y : X) :
    wilsonSeatWeight β t₀ t (g • z) (g • x) (g • y)
      = wilsonSeatWeight β t₀ t z x y := by
  rw [wilsonSeatWeight_factor, wilsonSeatWeight_factor,
    wilsonSeatPlaneWeight_invariant β ht₀ g z,
    wilsonSeatHalfWeight_invariant β ht g z x,
    wilsonSeatHalfWeight_invariant β ht g z y]

end Gauge

end WilsonSeat

/-! ## Kills: concrete finite counterexamples -/

/-- KILL (sign): negating the Boltzmann prefactor — the one
sign the exponential derivation cannot produce — destroys RP:
on the one-point seat with trivial traces the pairing is `-1`.
The derived `a > 0` is load-bearing. -/
theorem wilsonSeat_kill_sign_prefactor :
    wilsonSeatPairing (Z := Unit) (X := Unit)
        (fun z x y => -wilsonSeatWeight (Z := Unit) (X := Unit)
          (I := Unit) (J := Unit) (1 : ℝ)
          (fun _ _ => (1 : ℝ)) (fun _ _ _ => (1 : ℝ)) z x y)
        (fun _ _ => (1 : ℝ)) = -1 := by
  simp [wilsonSeatPairing, wilsonSeatWeight, wilsonSeatAction,
    wilsonSeatPlaneAction, wilsonSeatHalfAction]

/-- A single plaquette coupling the two halves directly:
normalized trace `1` when the halves agree, `0` when they do
not. This is precisely what the seat hypothesis excludes. -/
def wilsonSeatCrossTrace (x y : Fin 2) : ℝ :=
  if x = y then 1 else 0

/-- Boltzmann weight of the crossing plaquette alone. -/
noncomputable def wilsonSeatCrossWeight (β : ℝ) (x y : Fin 2) : ℝ :=
  Real.exp (-β * (1 - wilsonSeatCrossTrace x y))

/-- Crossing weight at positive coupling `β = log 2`:
`1` on the diagonal, `1/2` off it. -/
theorem wilsonSeatCrossWeight_log_two (x y : Fin 2) :
    wilsonSeatCrossWeight (Real.log 2) x y
      = if x = y then 1 else 1 / 2 := by
  by_cases h : x = y <;>
    simp [wilsonSeatCrossWeight, wilsonSeatCrossTrace, h,
      Real.exp_neg, Real.exp_log (show (0 : ℝ) < 2 by norm_num)]

/-- Crossing weight at negative coupling `β = −log 2`:
`1` on the diagonal, `2` off it. -/
theorem wilsonSeatCrossWeight_neg_log_two (x y : Fin 2) :
    wilsonSeatCrossWeight (-Real.log 2) x y
      = if x = y then 1 else 2 := by
  by_cases h : x = y <;>
    simp [wilsonSeatCrossWeight, wilsonSeatCrossTrace, h,
      Real.exp_log (show (0 : ℝ) < 2 by norm_num)]

/-- KILL (crossing, factorization): even at the *positive*
coupling `β = log 2`, a plaquette coupling the halves directly
admits no factorization `a * b x * b y` whatsoever. The
no-direct-half–half hypothesis is essential for exact
factorization. -/
theorem wilsonSeat_kill_cross_not_factorized :
    ¬ ∃ (a : ℝ) (b : Fin 2 → ℝ), ∀ x y,
      wilsonSeatCrossWeight (Real.log 2) x y = a * b x * b y := by
  rintro ⟨a, b, h⟩
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  norm_num [wilsonSeatCrossWeight_log_two] at h00 h01 h10 h11
  have key : (a * b 0 * b 0) * (a * b 1 * b 1)
      = (a * b 0 * b 1) * (a * b 1 * b 0) := by ring
  rw [← h00, ← h11, ← h01, ← h10] at key
  norm_num at key

/-- KILL (crossing + coupling sign, RP itself): the crossing
plaquette at `β = −log 2` is not reflection positive — the
pairing for `F = (1, −1)` is `-2`. Direct half–half coupling
at the wrong sign breaks RP, not just factorization. -/
theorem wilsonSeat_kill_cross_neg_coupling_rp :
    wilsonSeatPairing (Z := Fin 1) (X := Fin 2)
        (fun _ x y => wilsonSeatCrossWeight (-Real.log 2) x y)
        (fun _ x => if x = 0 then (1 : ℝ) else -1) = -2 := by
  simp only [wilsonSeatPairing, Fin.sum_univ_one, Fin.sum_univ_two,
    wilsonSeatCrossWeight_neg_log_two]
  norm_num

/-- KILL (coupling-sign necessity): `β ≥ 0` is not necessary
for reflection positivity at this seat. At `β = −1` every
observable has nonnegative RP form, because the derived plane
weight stays positive. -/
theorem wilsonSeat_kill_coupling_sign_not_necessary :
    ∃ β : ℝ, β < 0 ∧ ∀ (t₀ : Unit → Unit → ℝ)
      (t : Unit → Unit → Unit → ℝ) (F : Unit → Unit → ℝ),
      0 ≤ wilsonSeatRPForm (Z := Unit) (X := Unit) (I := Unit) (J := Unit) β t₀ t F :=
  ⟨-1, by norm_num, fun t₀ t F => wilsonSeatRPForm_nonneg (Z := Unit) (X := Unit) (I := Unit) (J := Unit) (-1) t₀ t F⟩

/-- KILL (negative coupling enhances): what `β < 0` does break
is suppression. With zero traces at `β = −1` the weight is
`exp 3 > 1`. -/
theorem wilsonSeat_kill_neg_coupling_enhances :
    1 < wilsonSeatWeight (Z := Unit) (X := Unit) (I := Unit) (J := Unit)
      (-1 : ℝ) (fun _ _ => (0 : ℝ))
      (fun _ _ _ => (0 : ℝ)) Unit.unit Unit.unit Unit.unit := by
  have h : wilsonSeatWeight (Z := Unit) (X := Unit) (I := Unit) (J := Unit)
        (-1 : ℝ) (fun _ _ => (0 : ℝ))
        (fun _ _ _ => (0 : ℝ)) Unit.unit Unit.unit Unit.unit
      = Real.exp 3 := by
    simp [wilsonSeatWeight, wilsonSeatAction, wilsonSeatPlaneAction,
      wilsonSeatHalfAction]
    norm_num
  rw [h]
  calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
    _ < Real.exp 3 := Real.exp_lt_exp.mpr (by norm_num)

/-- KILL (trace bound): without the normalized-trace bound
`t ≤ 1`, positive coupling does not give a nonnegative action:
`t₀ = 2` at `β = 1` has plane action `-1`. The bound is needed
for suppression (though not for RP). -/
theorem wilsonSeat_kill_trace_bound :
    wilsonSeatPlaneAction (Z := Unit) (I := Unit) (1 : ℝ)
      (fun _ _ => (2 : ℝ)) Unit.unit
      = -1 := by
  norm_num [wilsonSeatPlaneAction]

end ThetLogos
