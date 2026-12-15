import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Group
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# PrincipalBundleInterfaceSeatPin — ledger 303

Next "no" after 302: no principal-bundle interface.
Mathlib (audited DG-01) has smooth manifolds, Lie groups,
vector bundles, but no principal-bundle interface. This seat
is the algebraic interface any smooth construction must
realize: charts `ι`, base points `M`, structure group `G`,
transition functions `g i j x : G` satisfying the cocycle
law `g i k = g j k * g i j` (order matching ledger 297)
and `g i i = 1`. Proved: inverse transitions, gauge
transformation of transitions preserving cocycle and
identity, gauge composition, associated-fiber sections
determined and transitive, trivial bundle inhabits.
Kills: cocycle is not automatic; gauge-equivalent
transitions need not be equal; a section on one chart
does not determine transitions.

FRONTIER, not assumed: smooth manifold / Lie group
structure on `M`/`G`, open-cover trivializations,
smoothness of transitions, local sections, connection
one-form. This is an interface seat, NOT a smooth
principal bundle, NOT Yang–Mills, NOT Clay.
NO CLAIM, dials 1/4.
-/

namespace PrincipalBundleInterface

variable {ι M G : Type*} [Group G]

/-- Transition functions satisfying the cocycle law and
identity on self-overlap: the algebraic principal-bundle
interface. -/
structure Interface (ι M G : Type*) [Group G] where
  transition : ι → ι → M → G
  cocycle : ∀ i j k x,
    transition i k x = transition j k x * transition i j x
  self_eq_one : ∀ i x, transition i i x = 1

/-- Reverse transition is a left inverse. -/
theorem principalBundle_transition_mul_reverse
    (P : Interface ι M G) (i j : ι) (x : M) :
    P.transition j i x * P.transition i j x = 1 := by
  have h := P.cocycle i j i x
  rw [P.self_eq_one i x] at h
  exact h.symm

/-- Reverse transition is a right inverse. -/
theorem principalBundle_reverse_mul_transition
    (P : Interface ι M G) (i j : ι) (x : M) :
    P.transition i j x * P.transition j i x = 1 :=
  principalBundle_transition_mul_reverse P j i x

/-- The reverse transition is the group inverse. -/
theorem principalBundle_transition_inverse
    (P : Interface ι M G) (i j : ι) (x : M) :
    (P.transition i j x)⁻¹ = P.transition j i x :=
  (eq_inv_of_mul_eq_one_left
    (principalBundle_transition_mul_reverse P i j x)).symm

/-- Transitions are determined by a two-step route:
any factorization through an intermediate chart agrees. -/
theorem principalBundle_transition_route_independent
    (P : Interface ι M G) (i j k l : ι) (x : M) :
    P.transition j l x * P.transition i j x =
      P.transition k l x * P.transition i k x := by
  rw [← P.cocycle i j l x, ← P.cocycle i k l x]

/-- Gauge-transformed transitions:
`g' i j = h j * g i j * (h i)⁻¹` for local gauge
choices `h i x : G`. -/
def gaugeTransition (P : Interface ι M G)
    (h : ι → M → G) : ι → ι → M → G :=
  fun i j x => h j x * P.transition i j x * (h i x)⁻¹

/-- Gauge transformation preserves the cocycle law. -/
theorem principalBundle_gauge_cocycle
    (P : Interface ι M G) (h : ι → M → G) (i j k : ι) (x : M) :
    gaugeTransition P h i k x =
      gaugeTransition P h j k x * gaugeTransition P h i j x := by
  simp only [gaugeTransition, P.cocycle i j k x]
  group

/-- Gauge transformation preserves identity on self-overlap. -/
theorem principalBundle_gauge_self
    (P : Interface ι M G) (h : ι → M → G) (i : ι) (x : M) :
    gaugeTransition P h i i x = 1 := by
  simp [gaugeTransition, P.self_eq_one i x]

/-- Gauge-transformed transitions again form an interface:
the gauge orbit stays inside principal-bundle interfaces. -/
def gaugeInterface (P : Interface ι M G) (h : ι → M → G) :
    Interface ι M G where
  transition := gaugeTransition P h
  cocycle := principalBundle_gauge_cocycle P h
  self_eq_one := principalBundle_gauge_self P h

/-- Identity gauge choice changes nothing. -/
theorem principalBundle_gauge_one
    (P : Interface ι M G) (i j : ι) (x : M) :
    gaugeTransition P (fun _ _ => 1) i j x = P.transition i j x := by
  simp [gaugeTransition]

/-- Gauge transformations compose: transforming by `h`
then by `k` is transforming by pointwise `k * h`. -/
theorem principalBundle_gauge_compose
    (P : Interface ι M G) (h k : ι → M → G) (i j : ι) (x : M) :
    gaugeTransition (gaugeInterface P h) k i j x =
      gaugeTransition P (fun i x => k i x * h i x) i j x := by
  simp only [gaugeTransition, gaugeInterface]
  group

/-- Trivial bundle: identity transitions inhabit the
interface over any base and chart index. -/
def trivialInterface : Interface ι M G where
  transition := fun _ _ _ => 1
  cocycle := fun _ _ _ _ => by simp
  self_eq_one := fun _ _ => rfl

/-- Associated-fiber local sections: `s j x` is the
transition acting on `s i x`. -/
def SectionCompatible {F : Type*} [MulAction G F]
    (P : Interface ι M G) (s : ι → M → F) : Prop :=
  ∀ i j x, s j x = P.transition i j x • s i x

/-- A compatible section is determined by one chart. -/
theorem principalBundle_section_determined {F : Type*}
    [MulAction G F] (P : Interface ι M G)
    {s t : ι → M → F}
    (hs : SectionCompatible P s) (ht : SectionCompatible P t)
    (i : ι) (h : ∀ x, s i x = t i x) (j : ι) (x : M) :
    s j x = t j x := by
  rw [hs i j x, ht i j x, h x]

/-- Section compatibility is transitive across charts,
by the cocycle law and action composition. -/
theorem principalBundle_section_trans {F : Type*}
    [MulAction G F] (P : Interface ι M G)
    {s : ι → M → F} (hs : SectionCompatible P s)
    (i j k : ι) (x : M) :
    s k x = P.transition i k x • s i x := by
  rw [hs j k x, hs i j x, ← mul_smul, ← P.cocycle i j k x]

/-- Kill: the cocycle law is not automatic. Constant
nonidentity transitions fail it — the interface axioms
are real obligations, not decoration. -/
theorem principalBundle_cocycle_not_automatic :
    ¬ ∀ g : Fin 2 → Fin 2 → Unit → Multiplicative ℤ,
      ∀ i j k x, g i k x = g j k x * g i j x := by
  intro h
  have := h (fun _ _ _ => Multiplicative.ofAdd 1) 0 0 0 ()
  simp at this

/-- Kill: gauge-equivalent transitions need not be equal.
Gauge freedom genuinely moves the representative;
only the interface class is invariant. -/
theorem principalBundle_gauge_not_equal :
    ∃ (P : Interface (Fin 2) Unit (Multiplicative ℤ))
      (h : Fin 2 → Unit → Multiplicative ℤ),
      gaugeTransition P h 0 1 () ≠ P.transition 0 1 () := by
  refine ⟨trivialInterface,
    fun i _ => if i = 0 then 1 else Multiplicative.ofAdd 1, ?_⟩
  simp [gaugeTransition, trivialInterface]

end PrincipalBundleInterface
