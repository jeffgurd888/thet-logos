import Mathlib.Tactic
import ThetLogos.PrincipalBundleConnectionSeat

/-!
# Ledger 307 — Smooth trivialization / transition smoothness seat
NO CLAIM, dials 1/4, moved 0. Zero sorry.

Discharges the algebraic obligations a smooth trivialization must
satisfy once a smoothness class (to be instantiated by `ContMDiff`
on manifolds) is supplied: smoothness is closed under constants,
multiplication and inversion; transition functions of a smooth
trivialization are then smooth, inverse transitions are smooth,
cocycle composites are smooth, and local sections determine their
transition uniquely with self/cocycle/inverse laws. Kills: smoothness
is not automatic for arbitrary transition data, and transition data
does not determine the local section. FRONTIER: instantiating the
smoothness class with manifold `ContMDiff`, local trivializations as
manifold equivalences, θ = -(dg)g⁻¹ via MFDeriv, Lie-algebra-valued
forms. NOT continuum QFT / Yang–Mills / Clay.
-/
namespace ThetLogos

/-- A smoothness class for `G`-valued maps on `M`: the closure laws
`ContMDiff` satisfies, carried as data so no smoothness is manufactured. -/
structure SmoothnessClass (M G : Type*) [Group G] where
  Smooth : (M → G) → Prop
  smooth_const : ∀ c : G, Smooth (fun _ => c)
  smooth_mul : ∀ {f g : M → G}, Smooth f → Smooth g →
    Smooth (fun x => f x * g x)
  smooth_inv : ∀ {f : M → G}, Smooth f → Smooth (fun x => (f x)⁻¹)

variable {M G P ι : Type*} [Group G]

/-- Smooth transition data: a cocycle whose transitions are smooth. -/
structure SmoothTransitionData (S : SmoothnessClass M G) (ι : Type*) where
  toCocycle : RigourAB.TransitionCocycle ι M G
  smooth_trans : ∀ i j, S.Smooth (toCocycle.trans i j)

theorem smoothTriv_trans_smooth (S : SmoothnessClass M G)
    (T : SmoothTransitionData S ι) (i j : ι) :
    S.Smooth (T.toCocycle.trans i j) :=
  T.smooth_trans i j

theorem smoothTriv_trans_self_smooth (S : SmoothnessClass M G)
    (T : SmoothTransitionData S ι) (i : ι) :
    S.Smooth (T.toCocycle.trans i i) :=
  T.smooth_trans i i

theorem smoothTriv_const_smooth (S : SmoothnessClass M G) (c : G) :
    S.Smooth (fun _ : M => c) :=
  S.smooth_const c

theorem smoothTriv_trans_inv_smooth (S : SmoothnessClass M G)
    (T : SmoothTransitionData S ι) (i j : ι) :
    S.Smooth (fun x => (T.toCocycle.trans i j x)⁻¹) :=
  S.smooth_inv (T.smooth_trans i j)

theorem smoothTriv_trans_reverse_smooth (S : SmoothnessClass M G)
    (T : SmoothTransitionData S ι) (i j : ι) :
    S.Smooth (T.toCocycle.trans j i) :=
  T.smooth_trans j i

theorem smoothTriv_cocycle_composite_smooth (S : SmoothnessClass M G)
    (T : SmoothTransitionData S ι) (i j k : ι) :
    S.Smooth (fun x => T.toCocycle.trans j k x * T.toCocycle.trans i j x) :=
  S.smooth_mul (T.smooth_trans j k) (T.smooth_trans i j)

theorem smoothTriv_smooth_of_pointwise_eq (S : SmoothnessClass M G)
    {f g : M → G} (h : ∀ x, f x = g x) (hg : S.Smooth g) : S.Smooth f := by
  have : f = g := funext h
  rwa [this]

theorem smoothTriv_cocycle_eq_composite (S : SmoothnessClass M G)
    (T : SmoothTransitionData S ι) (i j k : ι) (x : M) :
    T.toCocycle.trans i k x
      = T.toCocycle.trans j k x * T.toCocycle.trans i j x :=
  T.toCocycle.cocycle i j k x

/-- Local sections determine the transition between trivializations
uniquely: freeness of the bundle action. -/
theorem smoothTriv_transition_unique
    (B : RigourAB.PrincipalBundleData M G P) (s : ι → M → P)
    (i j : ι) (x : M) (g h : G)
    (hg : B.act (s i x) g = s j x) (hh : B.act (s i x) h = s j x) :
    g = h :=
  B.act_injective _ (by rw [hg, hh])

theorem smoothTriv_transition_self_eq_one
    (B : RigourAB.PrincipalBundleData M G P) (s : ι → M → P)
    (i : ι) (x : M) (g : G) (hg : B.act (s i x) g = s i x) : g = 1 :=
  B.free _ _ hg

theorem smoothTriv_transition_comp
    (B : RigourAB.PrincipalBundleData M G P) (s : ι → M → P)
    (i j k : ι) (x : M) (gij gjk : G)
    (hij : B.act (s i x) gij = s j x) (hjk : B.act (s j x) gjk = s k x) :
    B.act (s i x) (gij * gjk) = s k x := by
  rw [B.act_mul, hij, hjk]

theorem smoothTriv_transition_inv
    (B : RigourAB.PrincipalBundleData M G P) (s : ι → M → P)
    (i j : ι) (x : M) (g : G) (hg : B.act (s i x) g = s j x) :
    B.act (s j x) g⁻¹ = s i x := by
  rw [← hg, ← B.act_mul, mul_inv_cancel, B.act_one]

/-- Changing a local section by a gauge map conjugates the transition:
the trivialization-change law a smooth construction must satisfy. -/
theorem smoothTriv_section_change_transition
    (B : RigourAB.PrincipalBundleData M G P) (s : ι → M → P)
    (i j : ι) (x : M) (g hi hj : G)
    (hg : B.act (s i x) g = s j x) :
    B.act (B.act (s i x) hi) (hi⁻¹ * g * hj) = B.act (s j x) hj := by
  rw [← B.act_mul, show hi * (hi⁻¹ * g * hj) = g * hj by group,
    B.act_mul, hg]

/-- Kill: smoothness is not automatic. For the smoothness class of
constant maps, a nonconstant transition candidate is not smooth. -/
theorem smoothTriv_smoothness_not_automatic :
    ∃ (S : SmoothnessClass Bool (Multiplicative ℤ))
      (f : Bool → Multiplicative ℤ), ¬ S.Smooth f := by
  refine ⟨⟨fun f => ∀ x y, f x = f y, fun _ _ _ => rfl,
    fun hf hg x y => by show _ * _ = _ * _; rw [hf x y, hg x y],
    fun hf x y => by show (_ : Multiplicative ℤ)⁻¹ = _⁻¹; rw [hf x y]⟩,
    fun b => if b then Multiplicative.ofAdd 1 else 1, ?_⟩
  intro h
  have := h true false
  simp at this

/-- Kill: transition data does not determine the local section —
acting by a constant gauge element gives a different section over
the same base point whenever the element is nontrivial. -/
theorem smoothTriv_section_not_determined
    (B : RigourAB.PrincipalBundleData M G P) (s : M → P)
    (x : M) (g : G) (hg : g ≠ 1) :
    B.act (s x) g ≠ s x := by
  intro h
  exact hg (B.free _ _ h)

end ThetLogos
