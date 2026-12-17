import ThetLogos.LatticeRPAssemblySeatPin
import ThetLogos.OSReconstructionPiecesSeatPin

/-!
# PhysicalHilbertAssemblySeatPin — assembled physical Hilbert
space at the finite lattice seat

**NO CLAIM. Dials 1/4, moved 0. Separate lane file: not imported
into the root, not committed, not pushed, no census change.
Zero sorry target.**

Census at lane start (parent-supplied): 22,191 strict / 1,037
modules.

`LatticeRPAssemblySeatPin` assembled Wilson RP, the gauge
quotient of configurations, and the Gram transfer, but left
the three pieces side by side: the RP radical quotient (the
OS reconstruction quotient of `OSReconstructionPiecesSeatPin`)
was never taken on the *gauge-invariant* boundary functions,
and the transfer was never descended to that double quotient.
This file performs exactly that assembly, at the finite seat:

1. **RP form from the transfer kernel.** For a half-weight
   `b : Z → X → ℝ` on finite plane/half types, the form
   `⟨f, h⟩ = ∑ z z', f z * K z z' * h z'` with
   `K = gaugeRPTransferKernel b` is a genuine
   `OSFiniteRPForm` on boundary functions `Z → ℝ`: symmetric
   bilinear, and RP is exactly transfer positivity (its
   diagonal is the sum of squares of the assembled assembly).
2. **Gauge restriction.** Gauge-invariant boundary functions
   form a submodule; restricting the form to it is again an
   RP form. The **physical Hilbert space** at this seat is
   the RP radical quotient of that restricted form: gauge
   quotient (restriction to invariant functions) composed
   with RP quotient (division by the radical). Its quotient
   form is a positive-definite inner product, of real
   finrank at most `card Z`, linearly modelled on a complete
   `Fin k → ℝ` — at finite level it is already complete.
3. **Transfer descent.** The Gram transfer is a linear map,
   self-adjoint for the RP form. Under **gauge covariance of
   the half-weight** (`GaugeInvariantObs b`) it preserves
   the gauge-invariant submodule, restricts to it, and —
   being form-self-adjoint — descends to the physical
   Hilbert space, still form-self-adjoint there.
4. **Wilson specialisation.** For the derived Wilson
   half-weight `wilsonSeatHalfWeight β t`, covariance is not
   assumed: it is *proved* from gauge invariance of the half
   traces (`wilsonSeatHalfWeight_invariant`), so the whole
   package — RP quotient, gauge quotient, descended
   transfer, and the Wilson action descending to the gauge
   quotient of configurations — holds for the assembled
   Wilson seat.

## Kills, on the face

* **Missing gauge covariance of the half-weight:** the
  transfer need not preserve gauge-invariant functions, even
  of the constant function — so without covariance there is
  *no* restricted, hence no descended, transfer on the
  physical Hilbert space (concrete `Fin 2` kill, re-exported
  and restated as non-restriction below). This was the named
  missing input of the assembly lane.
* **Missing gauge invariance of an observable:** the concrete
  non-invariant observable on `Fin 2` does not descend to any
  gauge quotient (assembly kill, re-exported).
* **Missing positive plane sign:** `a = -1` gives RP form
  `-1`; RP is not a formality (assembly kill, re-exported).
* **Zero half-weight collapses the space:** with `b = 0` the
  RP form is identically zero, every boundary function is
  radical, and every class in the RP quotient is zero — the
  physical Hilbert space is trivial. Positivity gives no
  nonzero state and no gap.
* **Positivity is not a gap:** the zero half-weight admits
  no positive coercivity constant (assembly kill,
  re-exported). The assembled physical Hilbert space carries
  no mass-gap conclusion.

## Fence / frontier

Finite lattice, finite plane/half types, finite gauge
actions only. The physical Hilbert space here is a
finite-dimensional real vector space with a
positive-definite form, complete for trivial finite reasons.
No infinite-dimensional completion, no continuum limit, no
Osterwalder–Schrader reconstruction, no interacting
continuum theory, no mass gap, no Yang–Mills claim:
FRONTIER, none claimed. NO CLAIM, dials 1/4.
-/

namespace ThetLogos

section PhysicalHilbert

variable {Z X Γ : Type*} [Fintype Z] [Fintype X] [Group Γ]
  [MulAction Γ Z] [MulAction Γ X]

/-! ## 1. The RP form of the assembled transfer kernel -/

/-- The RP form on boundary functions induced by a
half-weight: the reflected pairing through the Gram transfer
kernel. -/
def physicalRPForm (b : Z → X → ℝ) : OSFiniteRPForm (Z → ℝ) where
  form f h := ∑ z, ∑ z', f z * gaugeRPTransferKernel b z z' * h z'
  symm f h := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro z' _
    rw [gaugeRPTransferKernel_symm]
    ring
  add_left f g h := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z' _
    simp only [Pi.add_apply]
    ring
  smul_left r f h := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z' _
    ring
  rp f := gaugeRPTransfer_quad_nonneg b f

theorem physicalRPForm_apply (b : Z → X → ℝ) (f h : Z → ℝ) :
    (physicalRPForm b).form f h
      = ∑ z, ∑ z', f z * gaugeRPTransferKernel b z z' * h z' :=
  rfl

/-- The RP form is the counting pairing of `f` against the
transferred `h`: `⟨f, h⟩ = ⟨f, T h⟩₀`. -/
theorem physicalRPForm_eq_counting_transfer (b : Z → X → ℝ)
    (f h : Z → ℝ) :
    (physicalRPForm b).form f h
      = ∑ z, f z * gaugeRPTransfer b h z := by
  rw [physicalRPForm_apply]
  apply Finset.sum_congr rfl
  intro z _
  rw [gaugeRPTransfer, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z' _
  ring

/-! ## 2. Gauge-invariant submodule and its restricted form -/

/-- Gauge-invariant boundary functions form a submodule of
all boundary functions: the pre-physical space, i.e. the
function space of the gauge quotient at this seat. -/
def gaugeInvariantSubmodule : Submodule ℝ (Z → ℝ) where
  carrier := {f | GaugeInvariantFun (G := Γ) f}
  add_mem' := by
    intro f g hf hg g' z
    simp only [Pi.add_apply, hf g' z, hg g' z]
  zero_mem' := by
    intro g' z
    rfl
  smul_mem' := by
    intro r f hf g' z
    simp only [Pi.smul_apply, smul_eq_mul, hf g' z]

theorem mem_gaugeInvariantSubmodule {f : Z → ℝ} :
    f ∈ gaugeInvariantSubmodule (Γ := Γ) (Z := Z)
      ↔ GaugeInvariantFun (G := Γ) f :=
  Iff.rfl

/-- The RP form restricted to gauge-invariant boundary
functions: still symmetric bilinear and reflection positive,
since every clause is inherited pointwise from the full
form. -/
def physicalRestrictedForm (b : Z → X → ℝ) :
    OSFiniteRPForm (gaugeInvariantSubmodule (Γ := Γ) (Z := Z)) where
  form f h := (physicalRPForm b).form f.1 h.1
  symm f h := (physicalRPForm b).symm f.1 h.1
  add_left f g h := (physicalRPForm b).add_left f.1 g.1 h.1
  smul_left r f h := (physicalRPForm b).smul_left r f.1 h.1
  rp f := (physicalRPForm b).rp f.1

theorem physicalRestrictedForm_apply (b : Z → X → ℝ)
    (f h : gaugeInvariantSubmodule (Γ := Γ) (Z := Z)) :
    (physicalRestrictedForm b).form f h
      = (physicalRPForm b).form f.1 h.1 :=
  rfl

/-! ## 3. The physical Hilbert space: gauge restriction, then
RP radical quotient -/

/-- **The assembled physical Hilbert space** at the finite
lattice seat: gauge-invariant boundary functions modulo the
radical of the RP (transfer-kernel) form. Finite-dimensional
and already complete; no continuum Hilbert space is claimed. -/
abbrev PhysicalHilbert (b : Z → X → ℝ) : Type _ :=
  (gaugeInvariantSubmodule (Γ := Γ) (Z := Z))
    ⧸ (physicalRestrictedForm b).radical

/-- The class of a gauge-invariant boundary function in the
physical Hilbert space. -/
def physicalClass (b : Z → X → ℝ)
    (f : gaugeInvariantSubmodule (Γ := Γ) (Z := Z)) :
    PhysicalHilbert (Γ := Γ) b :=
  Submodule.Quotient.mk f

/-- The physical inner product of two classes is the RP form
of any representatives. -/
theorem physicalInner_mk (b : Z → X → ℝ)
    (f h : gaugeInvariantSubmodule (Γ := Γ) (Z := Z)) :
    (physicalRestrictedForm b).quotientForm
        (physicalClass b f) (physicalClass b h)
      = (physicalRPForm b).form f.1 h.1 :=
  (physicalRestrictedForm b).quotientForm_mk f h

/-- The physical inner product is positive definite: a class
with zero self-pairing is the zero class. This is what the
RP radical quotient buys, and it is false before quotienting
whenever the half-weight has a kernel. -/
theorem physicalInner_self_eq_zero_iff (b : Z → X → ℝ)
    (a : PhysicalHilbert (Γ := Γ) b) :
    (physicalRestrictedForm b).quotientForm a a = 0 ↔ a = 0 :=
  (physicalRestrictedForm b).quotientForm_self_eq_zero_iff a

theorem physicalInner_self_nonneg (b : Z → X → ℝ)
    (a : PhysicalHilbert (Γ := Γ) b) :
    0 ≤ (physicalRestrictedForm b).quotientForm a a :=
  (physicalRestrictedForm b).quotientForm_self_nonneg a

theorem physicalInner_symm (b : Z → X → ℝ)
    (a c : PhysicalHilbert (Γ := Γ) b) :
    (physicalRestrictedForm b).quotientForm a c
      = (physicalRestrictedForm b).quotientForm c a :=
  (physicalRestrictedForm b).quotientForm_symm a c

/-- Finite-dimensionality: the physical Hilbert space has
real finrank at most the number of plane configurations. -/
theorem physicalHilbert_finrank_le (b : Z → X → ℝ) :
    Module.finrank ℝ (PhysicalHilbert (Γ := Γ) b)
      ≤ Fintype.card Z := by
  calc Module.finrank ℝ (PhysicalHilbert (Γ := Γ) b)
      ≤ Module.finrank ℝ
          (gaugeInvariantSubmodule (Γ := Γ) (Z := Z)) :=
        Submodule.finrank_quotient_le _
    _ ≤ Module.finrank ℝ (Z → ℝ) :=
        Submodule.finrank_le _
    _ = Fintype.card Z := by
        rw [Module.finrank_fintype_fun_eq_card]

/-- Completion, finite piece: the physical Hilbert space is
linearly isomorphic to `Fin k → ℝ` for some `k ≤ card Z`,
a complete space — completion adds nothing at finite level,
and that shortcut is exactly what the continuum cannot
take. -/
theorem physicalHilbert_complete_model (b : Z → X → ℝ) :
    ∃ k ≤ Fintype.card Z,
      Nonempty (PhysicalHilbert (Γ := Γ) b ≃ₗ[ℝ] (Fin k → ℝ))
        ∧ CompleteSpace (Fin k → ℝ) := by
  refine ⟨Module.finrank ℝ (PhysicalHilbert (Γ := Γ) b),
    physicalHilbert_finrank_le b, ⟨?_⟩, inferInstance⟩
  exact (Module.finBasis ℝ (PhysicalHilbert (Γ := Γ) b)).repr.trans
    (Finsupp.linearEquivFunOnFinite ℝ ℝ _)

/-- The constant boundary function is gauge invariant, hence
defines a physical class — the finite vacuum candidate. Its
self-pairing is the transfer quadratic form of the assembly,
a sum of squares, in particular nonnegative; it is zero iff
the class vanishes, with no positivity-of-the-state claim
beyond that. -/
def gaugeInvariantConstOne :
    gaugeInvariantSubmodule (Γ := Γ) (Z := Z) :=
  ⟨fun _ => 1, by
    show GaugeInvariantFun (G := Γ) (fun _ : Z => (1 : ℝ))
    intro _g _z
    rfl⟩

theorem physicalClass_const_one (b : Z → X → ℝ) :
    (physicalRestrictedForm b).quotientForm
        (physicalClass b (gaugeInvariantConstOne (Γ := Γ) (Z := Z)))
        (physicalClass b (gaugeInvariantConstOne (Γ := Γ) (Z := Z)))
      = ∑ x, (∑ z, b z x) ^ 2 := by
  calc (physicalRestrictedForm b).quotientForm
        (physicalClass b (gaugeInvariantConstOne (Γ := Γ) (Z := Z)))
        (physicalClass b (gaugeInvariantConstOne (Γ := Γ) (Z := Z)))
      = (physicalRPForm b).form (fun _ => (1 : ℝ))
          (fun _ => (1 : ℝ)) :=
        physicalInner_mk b _ _
    _ = ∑ z, ∑ z', (fun _ => (1 : ℝ)) z
          * gaugeRPTransferKernel b z z'
          * (fun _ => (1 : ℝ)) z' :=
        physicalRPForm_apply b _ _
    _ = ∑ x, (∑ z, (fun _ => (1 : ℝ)) z * b z x) ^ 2 :=
        gaugeRPTransfer_quad_eq_sum_sq b (fun _ => (1 : ℝ))
    _ = ∑ x, (∑ z, b z x) ^ 2 := by
        simp

/-! ## 4. Transfer: linear, form-self-adjoint, and — under
covariance — descended to the physical Hilbert space -/

/-- The assembled Gram transfer as a linear map on boundary
functions. -/
def physicalTransferLinear (b : Z → X → ℝ) :
    (Z → ℝ) →ₗ[ℝ] (Z → ℝ) where
  toFun := gaugeRPTransfer b
  map_add' f g := by
    funext z
    unfold gaugeRPTransfer
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z' _
    ring
  map_smul' r f := by
    funext z
    unfold gaugeRPTransfer
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z' _
    ring

theorem physicalTransferLinear_apply (b : Z → X → ℝ)
    (f : Z → ℝ) (z : Z) :
    physicalTransferLinear b f z = gaugeRPTransfer b f z :=
  rfl

/-- The transfer is self-adjoint for the RP form (not merely
for the counting pairing): `⟨T f, h⟩ = ⟨f, T h⟩`, both sides
being the counting pairing of the two transferred functions.
This is the hypothesis the OS quotient machinery needs for
descent, proved here rather than assumed. -/
theorem physicalTransfer_form_self_adjoint (b : Z → X → ℝ)
    (f h : Z → ℝ) :
    (physicalRPForm b).form (physicalTransferLinear b f) h
      = (physicalRPForm b).form f (physicalTransferLinear b h) := by
  calc (physicalRPForm b).form (physicalTransferLinear b f) h
      = ∑ z, physicalTransferLinear b f z
          * gaugeRPTransfer b h z :=
        physicalRPForm_eq_counting_transfer b _ h
    _ = ∑ z, physicalTransferLinear b h z
          * gaugeRPTransfer b f z := by
        apply Finset.sum_congr rfl
        intro z _
        rw [physicalTransferLinear_apply, physicalTransferLinear_apply]
        ring
    _ = ∑ z, f z * gaugeRPTransfer b
          (physicalTransferLinear b h) z :=
        (gaugeRPTransfer_self_adjoint b f
          (physicalTransferLinear b h)).symm
    _ = (physicalRPForm b).form f (physicalTransferLinear b h) :=
        (physicalRPForm_eq_counting_transfer b f _).symm

/-- Under gauge covariance of the half-weight, the transfer
preserves the gauge-invariant submodule: it restricts to the
pre-physical space. Covariance is the load-bearing
hypothesis — see the kill below. -/
theorem physicalTransfer_preserves_gaugeInvariant
    {b : Z → X → ℝ} (hb : GaugeInvariantObs (G := Γ) b)
    {f : Z → ℝ} (hf : GaugeInvariantFun (G := Γ) f) :
    GaugeInvariantFun (G := Γ) (physicalTransferLinear b f) :=
  gaugeRPTransfer_preserves_invariant hb hf

/-- The transfer restricted to gauge-invariant boundary
functions, as a linear endomorphism of the pre-physical
space. -/
noncomputable def physicalRestrictedTransfer {b : Z → X → ℝ}
    (hb : GaugeInvariantObs (G := Γ) b) :
    (gaugeInvariantSubmodule (Γ := Γ) (Z := Z))
      →ₗ[ℝ] (gaugeInvariantSubmodule (Γ := Γ) (Z := Z)) :=
  (physicalTransferLinear b).restrict
    (fun f hf => physicalTransfer_preserves_gaugeInvariant hb hf)

theorem physicalRestrictedTransfer_apply {b : Z → X → ℝ}
    (hb : GaugeInvariantObs (G := Γ) b)
    (f : gaugeInvariantSubmodule (Γ := Γ) (Z := Z)) (z : Z) :
    (physicalRestrictedTransfer hb f).1 z
      = gaugeRPTransfer b f.1 z :=
  rfl

/-- The restricted transfer is self-adjoint for the
restricted RP form, inherited pointwise from the full
form-self-adjointness. -/
theorem physicalRestrictedTransfer_form_self_adjoint
    {b : Z → X → ℝ} (hb : GaugeInvariantObs (G := Γ) b)
    (f h : gaugeInvariantSubmodule (Γ := Γ) (Z := Z)) :
    (physicalRestrictedForm b).form
        (physicalRestrictedTransfer hb f) h
      = (physicalRestrictedForm b).form f
        (physicalRestrictedTransfer hb h) := by
  have hval : ∀ u : gaugeInvariantSubmodule (Γ := Γ) (Z := Z),
      (physicalRestrictedTransfer hb u).1
        = physicalTransferLinear b u.1 := by
    intro u
    funext z
    exact physicalRestrictedTransfer_apply hb u z
  show (physicalRPForm b).form
      (physicalRestrictedTransfer hb f).1 h.1
    = (physicalRPForm b).form f.1
      (physicalRestrictedTransfer hb h).1
  rw [hval f, hval h]
  exact physicalTransfer_form_self_adjoint b f.1 h.1

/-- **Descended physical transfer:** under covariance, the
transfer descends through the RP radical quotient to a
well-defined operator on the physical Hilbert space, acting
on classes by acting on representatives. -/
theorem physicalTransfer_descends {b : Z → X → ℝ}
    (hb : GaugeInvariantObs (G := Γ) b)
    (f : gaugeInvariantSubmodule (Γ := Γ) (Z := Z)) :
    (physicalRestrictedForm b).quotientTransfer
        (physicalRestrictedTransfer hb) (physicalClass b f)
      = physicalClass b (physicalRestrictedTransfer hb f) :=
  (physicalRestrictedForm b).quotientTransfer_mk _
    (physicalRestrictedTransfer_form_self_adjoint hb) f

/-- The descended physical transfer is self-adjoint for the
physical inner product. -/
theorem physicalTransfer_quotient_self_adjoint {b : Z → X → ℝ}
    (hb : GaugeInvariantObs (G := Γ) b)
    (a c : PhysicalHilbert (Γ := Γ) b) :
    (physicalRestrictedForm b).quotientForm
        ((physicalRestrictedForm b).quotientTransfer
          (physicalRestrictedTransfer hb) a) c
      = (physicalRestrictedForm b).quotientForm a
        ((physicalRestrictedForm b).quotientTransfer
          (physicalRestrictedTransfer hb) c) :=
  (physicalRestrictedForm b).quotientTransfer_self_adjoint _
    (physicalRestrictedTransfer_form_self_adjoint hb) a c

/-! ## 5. Wilson specialisation and the assembled headline -/

/-- Wilson covariance, proved not assumed: gauge-invariant
half traces make the derived Wilson half-weight gauge
covariant, so the Wilson transfer preserves the
gauge-invariant submodule and descends to the physical
Hilbert space of the Wilson seat. -/
theorem wilsonPhysicalTransfer_descends
    {J : Type*} [Fintype J] (β : ℝ) {t : J → Z → X → ℝ}
    (ht : ∀ (g : Γ) (j : J) (z : Z) (x : X),
      t j (g • z) (g • x) = t j z x)
    (f : gaugeInvariantSubmodule (Γ := Γ) (Z := Z)) :
    (physicalRestrictedForm (wilsonSeatHalfWeight β t)).quotientTransfer
        (physicalRestrictedTransfer
          (wilsonSeatHalfWeight_invariant β ht))
        (physicalClass (wilsonSeatHalfWeight β t) f)
      = physicalClass (wilsonSeatHalfWeight β t)
        (physicalRestrictedTransfer
          (wilsonSeatHalfWeight_invariant β ht) f) :=
  physicalTransfer_descends (wilsonSeatHalfWeight_invariant β ht) f

/-- **Assembled physical-Hilbert headline.** At the finite
Wilson seat with gauge-invariant half traces: the physical
inner product is positive definite with finrank at most
`card Z` and a complete finite model; the Wilson transfer
descends to the physical Hilbert space self-adjointly; the
RP pairing of the assembly is nonnegative; and the Wilson
action descends to the gauge quotient of finite lattice
configurations. -/
theorem physicalHilbertAssembly_headline
    {J : Type*} [Fintype J] (β : ℝ) {t : J → Z → X → ℝ}
    (ht : ∀ (g : Γ) (j : J) (z : Z) (x : X),
      t j (g • z) (g • x) = t j z x)
    {Λ : Type*} [Fintype Λ] {G : Type*} [Group G]
    (σ : Fin 4 → Equiv.Perm Λ)
    {d : ℕ} (ρ : G →* ↥(Matrix.unitaryGroup (Fin d) ℂ))
    (hσ : ∀ μ ν x, σ μ (σ ν x) = σ ν (σ μ x)) (β' : ℝ)
    (U : Config Λ G)
    (f : gaugeInvariantSubmodule (Γ := Γ) (Z := Z)) :
    (∀ a : PhysicalHilbert (Γ := Γ) (wilsonSeatHalfWeight β t),
        (physicalRestrictedForm (wilsonSeatHalfWeight β t)).quotientForm
            a a = 0 ↔ a = 0)
      ∧ Module.finrank ℝ
          (PhysicalHilbert (Γ := Γ) (wilsonSeatHalfWeight β t))
          ≤ Fintype.card Z
      ∧ (physicalRestrictedForm (wilsonSeatHalfWeight β t)).quotientTransfer
            (physicalRestrictedTransfer
              (wilsonSeatHalfWeight_invariant β ht))
            (physicalClass (wilsonSeatHalfWeight β t) f)
          = physicalClass (wilsonSeatHalfWeight β t)
            (physicalRestrictedTransfer
              (wilsonSeatHalfWeight_invariant β ht) f)
      ∧ wilsonActionQuotient σ ρ hσ β' (latticeGaugeClass σ U)
          = wilsonAction σ ρ β' U :=
  ⟨fun a => physicalInner_self_eq_zero_iff _ a,
    physicalHilbert_finrank_le _,
    wilsonPhysicalTransfer_descends β ht f,
    wilsonActionQuotient_class σ ρ hσ β' U⟩

end PhysicalHilbert

/-! ## Kills -/

/-- KILL (missing gauge covariance, restated as
non-restriction): the concrete half-weight on `Fin 2` does
*not* preserve gauge-invariant boundary functions — not even
the constant function — so no restricted or descended
transfer on the physical Hilbert space exists for it.
Covariance in `physicalRestrictedTransfer` cannot drop. -/
theorem physicalHilbert_kill_missing_covariance_no_restriction :
    ¬ ∀ f : Fin 2 → ℝ, GaugeInvariantFun (G := Equiv.Perm (Fin 2)) f
        → GaugeInvariantFun (G := Equiv.Perm (Fin 2))
          (gaugeRPTransfer
            ((fun z _ => if z = 0 then (1 : ℝ) else 0) :
              Fin 2 → Unit → ℝ) f) := by
  intro h
  exact latticeRPAssembly_kill_missing_transfer_covariance
    (h (fun _ => 1) (fun g' z => rfl))

/-- KILL (missing gauge covariance, assembly form): re-export
of the assembly lane's concrete counterexample. -/
theorem physicalHilbert_kill_missing_covariance :
    ¬ GaugeInvariantFun (G := Equiv.Perm (Fin 2))
      (gaugeRPTransfer
        ((fun z _ => if z = 0 then (1 : ℝ) else 0) :
          Fin 2 → Unit → ℝ)
        ((fun _ => (1 : ℝ)) : Fin 2 → ℝ)) :=
  latticeRPAssembly_kill_missing_transfer_covariance

/-- KILL (missing gauge invariance of the observable): a
non-invariant observable does not descend to the gauge
quotient, hence contributes no physical observable. -/
theorem physicalHilbert_kill_missing_invariance_descent :
    ¬ GaugeInvariantObs (G := Equiv.Perm (Fin 2))
      ((fun z _ => if z = 0 then (1 : ℝ) else 0) :
        Fin 2 → Fin 2 → ℝ) :=
  latticeRPAssembly_kill_missing_invariance_descent

/-- KILL (missing positive plane sign): with `a = -1` the RP
form is `-1`; an assembled package without the derived sign
proves nothing. -/
theorem physicalHilbert_kill_missing_plane_sign :
    gaugeRPForm (Z := Unit) (X := Unit)
        (fun _ => -1) (fun _ _ => 1) (fun _ _ => 1) = -1 :=
  latticeRPAssembly_kill_missing_plane_sign

/-- KILL (zero half-weight collapses the physical space):
with `b = 0` every gauge-invariant boundary function is
radical, so every physical class is zero — the assembled
physical Hilbert space is trivial and contains no nonzero
state. -/
theorem physicalHilbert_kill_zero_weight_trivial
    {Z X Γ : Type*} [Fintype Z] [Fintype X] [Group Γ]
    [MulAction Γ Z] [MulAction Γ X]
    (f : gaugeInvariantSubmodule (Γ := Γ) (Z := Z)) :
    physicalClass ((fun _ _ => (0 : ℝ)) : Z → X → ℝ) f = 0 := by
  rw [physicalClass, Submodule.Quotient.mk_eq_zero]
  rw [(physicalRestrictedForm _).mem_radical_iff]
  rw [physicalRestrictedForm_apply, physicalRPForm_apply]
  simp [gaugeRPTransferKernel]

/-- KILL (positivity is not a gap): the zero half-weight is
reflection positive at this seat yet admits no positive
coercivity constant; the assembled physical Hilbert space
implies no mass gap. -/
theorem physicalHilbert_kill_positivity_no_gap :
    ¬ ∃ Δ : ℝ, 0 < Δ ∧ ∀ f : Fin 2 → ℝ,
      Δ * (∑ z, f z ^ 2)
        ≤ ∑ z, ∑ z', f z
            * gaugeRPTransferKernel
                ((fun _ _ => (0 : ℝ)) : Fin 2 → Fin 2 → ℝ) z z'
            * f z' :=
  latticeRPAssembly_kill_positivity_no_gap

end ThetLogos
