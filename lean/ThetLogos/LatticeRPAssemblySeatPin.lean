import ThetLogos.WilsonActionReflectionSeatPin
import ThetLogos.GaugeFiniteSeatPin

/-!
# LatticeRPAssemblySeatPin — Wilson RP + gauge quotient + transfer,
assembled at the finite lattice seat

**NO CLAIM. Dials 1/4, moved 0. Separate lane file: not imported
into the root, not committed, not pushed, no census change.
Zero sorry target.**

Census at lane start (parent-supplied): 22,079 strict / 1,033
modules.

This file does no new primitive work. It *assembles* three prior
finite seats, which until now lived apart, into one package:

1. **Wilson RP** (`WilsonActionReflectionSeatPin`, itself on
   `GaugeReflectionPositivityFiniteSeatPin`): a Wilson-type
   plaquette action on a reflection seat `(z, x₊, x₋)` whose
   Boltzmann weight factors *exactly* as `a z * b z x₊ * b z x₋`
   with `a, b` derived exponentials, hence strictly positive;
   the RP pairing is exactly `∑ z, a z (∑ x, b z x F z x)² ≥ 0`,
   and the normalised pairing (divided by the positive
   partition sum) is nonnegative.
2. **Gauge quotient** (`GaugeFiniteSeatPin`, on `LatticeGauge`):
   gauge equivalence of finite lattice configurations
   `U : Config Λ G` is an equivalence relation; here it is made
   into an actual quotient type, gauge-invariant observables
   descend to it, and the genuine Wilson action
   `wilsonAction σ ρ β` of `LatticeGauge` descends to it.
3. **Transfer** (`GaugeReflectionPositivityFiniteSeatPin`):
   the Gram transfer kernel of the *derived Wilson half-weight*
   `b` is symmetric, has nonnegative quadratic form (exactly a
   sum of squares), is self-adjoint for the counting pairing,
   and — when the half traces are gauge invariant, so `b` is
   gauge covariant by the Wilson seat — preserves
   gauge-invariant boundary functions, i.e. it restricts to
   the gauge quotient's function space at this finite seat.

## Kills, on the face (each missing input is priced)

* **Missing positive plane sign:** `a = -1` gives RP form `-1`
  on the one-point seat (re-exported below). The Wilson seat's
  derived `a = exp (−S₀) > 0` is load-bearing.
* **Missing no-direct-half–half-plaquette hypothesis:** a single
  crossing plaquette admits no factorisation `a * b x * b y`
  at `β = log 2`, and at `β = −log 2` its RP pairing is `-2`.
  Exact factorisation and RP both die without it.
* **Missing gauge covariance of the half-weight:** the transfer
  operator need not preserve gauge-invariant boundary
  functions, even starting from the constant function.
* **Missing gauge invariance of an observable:** a concrete
  non-invariant observable on `Fin 2` cannot descend through
  any gauge-invariant plane/half data — descent to the gauge
  quotient is exactly invariance, not a formality.
* **Missing closedness:** an open Wilson line / open Wilson
  trace is not gauge invariant (`GaugeFiniteSeatPin` kills);
  only closed loops descend to the gauge quotient.
* **Missing trace bound `t ≤ 1`:** at `β = 1`, `t₀ = 2` gives
  plane action `-1`; suppression (`S ≥ 0`, weight `≤ 1`) dies,
  though RP survives.
* **Positivity is not a gap:** the zero half-weight satisfies
  every positivity statement here and admits no positive
  coercivity constant. RP + quotient + transfer give no mass
  gap at this seat.
* **The quotient really identifies:** gauge-equivalent
  configurations can be distinct, so the quotient is a genuine
  identification, not equality in disguise; and an invariant
  observable need not be constant, so the quotient retains
  physical information (Circle plaquette density takes both
  values `0` and `2`).

## Fence / frontier

Finite lattice, finite reflection seat, finite gauge group
actions only. No continuum limit, no Osterwalder–Schrader
reconstruction, no infinite-dimensional Hilbert-space
completion (the RP radical quotient of the complex OS seat is
a different, separate construction, not used here), no
interacting continuum theory, no mass gap, no Yang–Mills
claim: FRONTIER, none claimed. NO CLAIM, dials 1/4.
-/

namespace ThetLogos

/-! ## 1+3. Wilson RP with its transfer operator -/

section RPAssembly

variable {Z X I J Γ : Type*} [Fintype Z] [Fintype X] [Fintype I]
  [Fintype J] [Group Γ] [MulAction Γ Z] [MulAction Γ X]

/-- The assembled transfer operator: the finite transfer of
`GaugeReflectionPositivityFiniteSeatPin` run on the *derived*
Wilson half-weight `b z x = exp (−S₊(z,x))`, not on an assumed
half-weight. -/
noncomputable def latticeRPTransfer (β : ℝ) (t : J → Z → X → ℝ) (f : Z → ℝ)
    (z : Z) : ℝ :=
  gaugeRPTransfer (wilsonSeatHalfWeight β t) f z

/-- The assembled transfer kernel is the Gram kernel of the
Wilson half-weight. -/
theorem latticeRPTransferKernel_eq (β : ℝ) (t : J → Z → X → ℝ)
    (z z' : Z) :
    gaugeRPTransferKernel (wilsonSeatHalfWeight β t) z z'
      = ∑ x, wilsonSeatHalfWeight β t z x
          * wilsonSeatHalfWeight β t z' x :=
  rfl

/-- The assembled transfer kernel is symmetric. -/
theorem latticeRPTransferKernel_symm (β : ℝ)
    (t : J → Z → X → ℝ) (z z' : Z) :
    gaugeRPTransferKernel (wilsonSeatHalfWeight β t) z z'
      = gaugeRPTransferKernel (wilsonSeatHalfWeight β t) z' z :=
  gaugeRPTransferKernel_symm _ z z'

/-- The assembled transfer quadratic form is exactly a sum of
squares over the half configuration. -/
theorem latticeRPTransfer_quad_eq_sum_sq (β : ℝ)
    (t : J → Z → X → ℝ) (f : Z → ℝ) :
    (∑ z, ∑ z', f z
        * gaugeRPTransferKernel (wilsonSeatHalfWeight β t) z z'
        * f z')
      = ∑ x, (∑ z, f z * wilsonSeatHalfWeight β t z x) ^ 2 :=
  gaugeRPTransfer_quad_eq_sum_sq _ f

/-- Transfer positivity at the assembled seat, for every
boundary function and every real coupling. -/
theorem latticeRPTransfer_quad_nonneg (β : ℝ)
    (t : J → Z → X → ℝ) (f : Z → ℝ) :
    0 ≤ ∑ z, ∑ z', f z
        * gaugeRPTransferKernel (wilsonSeatHalfWeight β t) z z'
        * f z' :=
  wilsonSeatTransfer_quad_nonneg β t f

/-- The assembled transfer operator is self-adjoint for the
finite counting pairing. -/
theorem latticeRPTransfer_self_adjoint (β : ℝ)
    (t : J → Z → X → ℝ) (f h : Z → ℝ) :
    (∑ z, f z * latticeRPTransfer β t h z)
      = ∑ z, h z * latticeRPTransfer β t f z :=
  gaugeRPTransfer_self_adjoint _ f h

/-- With gauge-invariant half traces, the Wilson half-weight
is gauge covariant (Wilson seat) and the assembled transfer
kernel is gauge invariant. -/
theorem latticeRPTransferKernel_invariant (β : ℝ)
    {t : J → Z → X → ℝ}
    (ht : ∀ (g : Γ) (j : J) (z : Z) (x : X),
      t j (g • z) (g • x) = t j z x) (g : Γ) (z z' : Z) :
    gaugeRPTransferKernel (wilsonSeatHalfWeight β t) (g • z) (g • z')
      = gaugeRPTransferKernel (wilsonSeatHalfWeight β t) z z' :=
  gaugeRPTransferKernel_invariant
    (wilsonSeatHalfWeight_invariant β ht) g z z'

/-- With gauge-invariant half traces, the assembled transfer
operator preserves gauge-invariant boundary functions: it
restricts to the physical (gauge-invariant) subspace, the
function space of the gauge quotient at this finite seat. -/
theorem latticeRPTransfer_preserves_invariant (β : ℝ)
    {t : J → Z → X → ℝ}
    (ht : ∀ (g : Γ) (j : J) (z : Z) (x : X),
      t j (g • z) (g • x) = t j z x) {f : Z → ℝ}
    (hf : GaugeInvariantFun (G := Γ) f) :
    GaugeInvariantFun (G := Γ) (latticeRPTransfer β t f) :=
  gaugeRPTransfer_preserves_invariant
    (wilsonSeatHalfWeight_invariant β ht) hf

/-- **Assembled Wilson RP + transfer headline.** Exact
factorisation of the Wilson Boltzmann weight, RP pairing as a
sum of squares and nonnegative (also after normalisation by
the positive partition sum), and the derived-half-weight
transfer kernel symmetric, positive, and self-adjoint. -/
theorem latticeRPAssembly_rp_transfer (β : ℝ) (t₀ : I → Z → ℝ)
    (t : J → Z → X → ℝ) (F : Z → X → ℝ) (f h : Z → ℝ) :
    (∀ z x y, wilsonSeatWeight β t₀ t z x y
        = wilsonSeatPlaneWeight β t₀ z
          * wilsonSeatHalfWeight β t z x
          * wilsonSeatHalfWeight β t z y)
      ∧ wilsonSeatPairing (wilsonSeatWeight β t₀ t) F
          = ∑ z, wilsonSeatPlaneWeight β t₀ z
              * (∑ x, wilsonSeatHalfWeight β t z x * F z x) ^ 2
      ∧ 0 ≤ wilsonSeatPairing (wilsonSeatWeight β t₀ t) F
      ∧ (∀ z z', gaugeRPTransferKernel (wilsonSeatHalfWeight β t) z z'
          = gaugeRPTransferKernel (wilsonSeatHalfWeight β t) z' z)
      ∧ 0 ≤ ∑ z, ∑ z', f z
          * gaugeRPTransferKernel (wilsonSeatHalfWeight β t) z z'
          * f z'
      ∧ (∑ z, f z * latticeRPTransfer β t h z)
          = ∑ z, h z * latticeRPTransfer β t f z :=
  ⟨fun z x y => wilsonSeatWeight_factor β t₀ t z x y,
    wilsonSeatPairing_eq_sum_sq β t₀ t F,
    wilsonSeatPairing_nonneg β t₀ t F,
    fun z z' => latticeRPTransferKernel_symm β t z z',
    latticeRPTransfer_quad_nonneg β t f,
    latticeRPTransfer_self_adjoint β t f h⟩

/-- Normalised form of the assembled headline on a nonempty
seat: the partition sum is strictly positive and the
normalised RP pairing is nonnegative. -/
theorem latticeRPAssembly_normalised [Nonempty Z] [Nonempty X]
    (β : ℝ) (t₀ : I → Z → ℝ) (t : J → Z → X → ℝ)
    (F : Z → X → ℝ) :
    0 < wilsonSeatPartition β t₀ t
      ∧ 0 ≤ wilsonSeatPairing (wilsonSeatWeight β t₀ t) F
          / wilsonSeatPartition β t₀ t :=
  ⟨wilsonSeatPartition_pos β t₀ t,
    wilsonSeatPairing_div_partition_nonneg β t₀ t F⟩

end RPAssembly

/-! ## 2. The gauge quotient of finite lattice configurations -/

section LatticeQuotient

variable {Λ : Type*} [Fintype Λ] {G : Type*} [Group G]
  (σ : Fin 4 → Equiv.Perm Λ)

/-- The gauge setoid on finite lattice configurations: two
configurations are related iff they lie in one gauge orbit
(`GaugeFiniteEquivalent` of `GaugeFiniteSeatPin`). -/
def latticeGaugeSetoid : Setoid (Config Λ G) where
  r := GaugeFiniteEquivalent σ
  iseqv := gaugeFiniteEquivalent_equivalence σ

/-- The gauge quotient of the finite lattice configuration
space: configurations modulo gauge equivalence. This is the
physical configuration space at this finite seat. -/
abbrev LatticeGaugeQuotient : Type _ :=
  Quotient (latticeGaugeSetoid σ (G := G))

/-- The class of a configuration in the gauge quotient. -/
def latticeGaugeClass (U : Config Λ G) : LatticeGaugeQuotient (G := G) σ :=
  Quotient.mk'' U

/-- Two configurations have the same gauge class iff they are
gauge equivalent. The quotient identifies exactly the gauge
orbits, no more and no less. -/
theorem latticeGaugeClass_eq_iff {U V : Config Λ G} :
    latticeGaugeClass σ U = latticeGaugeClass σ V
      ↔ GaugeFiniteEquivalent σ U V :=
  Quotient.eq''

/-- A gauge-invariant observable descends to the gauge
quotient. Invariance is exactly the descent condition. -/
def gaugeQuotientObs {α : Type*} {F : Config Λ G → α}
    (hF : GaugeFiniteInvariant σ F) : LatticeGaugeQuotient (G := G) σ → α :=
  fun q => Quotient.liftOn' q F
    (fun _U _V h =>
      (gaugeFiniteInvariant_apply_of_equivalent σ hF h).symm)

theorem gaugeQuotientObs_class {α : Type*}
    {F : Config Λ G → α} (hF : GaugeFiniteInvariant σ F)
    (U : Config Λ G) :
    gaugeQuotientObs σ hF (latticeGaugeClass σ U) = F U :=
  Quotient.liftOn'_mk'' _ _ _

/-- The genuine Wilson action of `LatticeGauge` is a
gauge-invariant observable (under the plaquette commutation
hypothesis on the shifts), hence descends to the gauge
quotient. -/
theorem wilsonAction_gaugeFiniteInvariant {d : ℕ}
    (ρ : G →* ↥(Matrix.unitaryGroup (Fin d) ℂ))
    (hσ : ∀ μ ν x, σ μ (σ ν x) = σ ν (σ μ x)) (β : ℝ) :
    GaugeFiniteInvariant σ (fun U => wilsonAction σ ρ β U) :=
  fun g U => wilsonAction_gauge_invariant σ ρ hσ g β U

/-- The Wilson action read on the gauge quotient. -/
noncomputable def wilsonActionQuotient {d : ℕ}
    (ρ : G →* ↥(Matrix.unitaryGroup (Fin d) ℂ))
    (hσ : ∀ μ ν x, σ μ (σ ν x) = σ ν (σ μ x)) (β : ℝ) :
    LatticeGaugeQuotient (G := G) σ → ℝ :=
  gaugeQuotientObs σ (wilsonAction_gaugeFiniteInvariant σ ρ hσ β)

theorem wilsonActionQuotient_class {d : ℕ}
    (ρ : G →* ↥(Matrix.unitaryGroup (Fin d) ℂ))
    (hσ : ∀ μ ν x, σ μ (σ ν x) = σ ν (σ μ x)) (β : ℝ)
    (U : Config Λ G) :
    wilsonActionQuotient σ ρ hσ β (latticeGaugeClass σ U)
      = wilsonAction σ ρ β U :=
  gaugeQuotientObs_class σ
    (wilsonAction_gaugeFiniteInvariant σ ρ hσ β) U

/-- A closed Wilson loop descends to the gauge quotient;
closedness is the hypothesis, and the open-loop kills below
show it cannot be dropped. -/
theorem wilsonLoopQuotient_class {d : ℕ}
    (ρ : G →* ↥(Matrix.unitaryGroup (Fin d) ℂ)) (s : Λ)
    (steps : List Step) (hclosed : loopEnd σ s steps = s)
    (U : Config Λ G) :
    gaugeQuotientObs σ (wilsonLoop_gaugeFiniteInvariant σ ρ s steps hclosed)
        (latticeGaugeClass σ U)
      = wilsonLoop σ ρ U s steps :=
  gaugeQuotientObs_class σ
    (wilsonLoop_gaugeFiniteInvariant σ ρ s steps hclosed) U

/-- **Assembled gauge-quotient headline.** The quotient
identifies exactly the gauge orbits; every gauge-invariant
observable, in particular the Wilson action and every closed
Wilson loop, descends to it with its value on a class given by
any representative. -/
theorem latticeRPAssembly_gauge_quotient {d : ℕ}
    (ρ : G →* ↥(Matrix.unitaryGroup (Fin d) ℂ))
    (hσ : ∀ μ ν x, σ μ (σ ν x) = σ ν (σ μ x)) (β : ℝ)
    {α : Type*} {F : Config Λ G → α}
    (hF : GaugeFiniteInvariant σ F) (U : Config Λ G) :
    (∀ U V : Config Λ G,
        latticeGaugeClass σ U = latticeGaugeClass σ V
          ↔ GaugeFiniteEquivalent σ U V)
      ∧ gaugeQuotientObs σ hF (latticeGaugeClass σ U) = F U
      ∧ wilsonActionQuotient σ ρ hσ β (latticeGaugeClass σ U)
          = wilsonAction σ ρ β U :=
  ⟨fun _ _ => latticeGaugeClass_eq_iff σ,
    gaugeQuotientObs_class σ hF U,
    wilsonActionQuotient_class σ ρ hσ β U⟩

end LatticeQuotient

/-! ## Kills: every missing input, re-exported at this seat -/

/-- KILL (missing positive plane sign): with `a = -1` the RP
form is `-1` on the one-point seat. An assembled RP package
that does not derive or assume `a ≥ 0` proves nothing. -/
theorem latticeRPAssembly_kill_missing_plane_sign :
    gaugeRPForm (Z := Unit) (X := Unit)
        (fun _ => -1) (fun _ _ => 1) (fun _ _ => 1) = -1 :=
  gaugeRP_kill_negative_plane_weight

/-- KILL (missing derived sign, Wilson form): negating the
Boltzmann prefactor — the one sign the exponential derivation
cannot produce — makes the Wilson RP pairing `-1`. -/
theorem latticeRPAssembly_kill_negated_prefactor :
    wilsonSeatPairing (Z := Unit) (X := Unit)
        (fun z x y => -wilsonSeatWeight (Z := Unit) (X := Unit)
          (I := Unit) (J := Unit) (1 : ℝ)
          (fun _ _ => (1 : ℝ)) (fun _ _ _ => (1 : ℝ)) z x y)
        (fun _ _ => (1 : ℝ)) = -1 :=
  wilsonSeat_kill_sign_prefactor

/-- KILL (missing no-crossing hypothesis, factorisation): a
plaquette coupling the two halves directly admits no
factorisation `a * b x * b y`, even at positive coupling. -/
theorem latticeRPAssembly_kill_missing_no_cross_factor :
    ¬ ∃ (a : ℝ) (b : Fin 2 → ℝ), ∀ x y,
      wilsonSeatCrossWeight (Real.log 2) x y = a * b x * b y :=
  wilsonSeat_kill_cross_not_factorized

/-- KILL (missing no-crossing hypothesis, RP itself): the
crossing plaquette at `β = −log 2` has RP pairing `-2`. -/
theorem latticeRPAssembly_kill_missing_no_cross_rp :
    wilsonSeatPairing (Z := Fin 1) (X := Fin 2)
        (fun _ x y => wilsonSeatCrossWeight (-Real.log 2) x y)
        (fun _ x => if x = 0 then (1 : ℝ) else -1) = -2 :=
  wilsonSeat_kill_cross_neg_coupling_rp

/-- KILL (missing gauge covariance of the half-weight): the
transfer operator need not preserve gauge-invariant boundary
functions. Transfer restriction to the quotient is not free. -/
theorem latticeRPAssembly_kill_missing_transfer_covariance :
    ¬ GaugeInvariantFun (G := Equiv.Perm (Fin 2))
      (gaugeRPTransfer
        ((fun z _ => if z = 0 then (1 : ℝ) else 0) :
          Fin 2 → Unit → ℝ)
        ((fun _ => (1 : ℝ)) : Fin 2 → ℝ)) :=
  gaugeRP_kill_transfer_not_preserve

/-- KILL (missing gauge invariance of the observable): the
concrete non-invariant observable on `Fin 2` does not descend
through any gauge-invariant data, hence not to any gauge
quotient. -/
theorem latticeRPAssembly_kill_missing_invariance_descent :
    ¬ GaugeInvariantObs (G := Equiv.Perm (Fin 2))
      ((fun z _ => if z = 0 then (1 : ℝ) else 0) :
        Fin 2 → Fin 2 → ℝ) :=
  gaugeRP_kill_noninvariant_obs

/-- KILL (missing closedness): an open Wilson line is not
gauge invariant at group level, so open lines do not descend
to the gauge quotient; closedness in
`wilsonLoop_gaugeFiniteInvariant` cannot be dropped. -/
theorem latticeRPAssembly_kill_missing_closedness :
    ∃ (σ : Fin 4 → Equiv.Perm (Fin 2))
      (g : Fin 2 → Equiv.Perm (Fin 3))
      (U : Config (Fin 2) (Equiv.Perm (Fin 3))) (s : Fin 2)
      (steps : List Step),
      loopEnd σ s steps ≠ s ∧
        loopProd σ (gaugeAction σ g U) s steps
          ≠ loopProd σ U s steps :=
  exists_open_loopProd_not_gauge_invariant

/-- KILL (missing trace bound): without `t ≤ 1`, positive
coupling does not give a nonnegative action. Suppression
needs the bound; RP does not. -/
theorem latticeRPAssembly_kill_missing_trace_bound :
    wilsonSeatPlaneAction (Z := Unit) (I := Unit) (1 : ℝ)
      (fun _ _ => (2 : ℝ)) Unit.unit = -1 :=
  wilsonSeat_kill_trace_bound

/-- KILL (positivity is not a gap): the zero half-weight is
reflection positive at this seat yet admits no positive
coercivity constant. The assembled RP + quotient + transfer
package implies no mass gap. -/
theorem latticeRPAssembly_kill_positivity_no_gap :
    ¬ ∃ Δ : ℝ, 0 < Δ ∧ ∀ f : Fin 2 → ℝ,
      Δ * (∑ z, f z ^ 2)
        ≤ ∑ z, ∑ z', f z
            * gaugeRPTransferKernel
                ((fun _ _ => (0 : ℝ)) : Fin 2 → Fin 2 → ℝ) z z'
            * f z' :=
  gaugeRP_kill_positivity_no_gap

/-- KILL (the quotient really identifies): gauge equivalence
does not imply equality of configurations — an orbit can have
more than one point, so passing to the gauge quotient is a
genuine identification, and any "assembly" that silently
treats gauge-equivalent configurations as equal is false. -/
theorem latticeRPAssembly_kill_equivalence_not_equality :
    ∃ (σ : Fin 4 → Equiv.Perm (Fin 2))
      (U V : Config (Fin 2) (Equiv.Perm (Fin 3))),
      GaugeFiniteEquivalent σ U V ∧ U ≠ V :=
  exists_gaugeEquivalent_ne

/-- KILL (the quotient is not trivial): a gauge-invariant
observable need not be constant — the Circle plaquette
density is invariant and takes two distinct values, so the
gauge quotient retains physical information. -/
theorem latticeRPAssembly_kill_invariant_not_constant :
    ∃ (σ : Fin 4 → Equiv.Perm (Fin 2))
      (F : Config (Fin 2) Circle → ℝ),
      GaugeFiniteInvariant σ F ∧
        ∃ U V : Config (Fin 2) Circle, F U ≠ F V :=
  exists_gaugeInvariant_observable_not_constant

end ThetLogos
