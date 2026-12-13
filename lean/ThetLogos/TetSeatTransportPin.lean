/-
# TetSeatTransportPin — TET-J1: seat transport along the Fock embedding

**Priced in scope-tet-2026-12-12.md §4 (MT-NEXUS-6, first pier),
~6–8 declarations. Lane-grade pin. NO CLAIM. Dials 1/4, moved 0.**

GOVERNING RULING (Zero, 2026-12-12): no theorem may inherit more
certainty than its primitives warrant. Definitions are not proofs;
field names are not relations; chosen conventions are not derived
necessities; conditional theorems retain their conditions; failed
closure attempts remain recorded; no circular proof of a primitive
using a consequence that already depends on that primitive.

CEILING CARD: this brick gives the Tet seat its first downstream
consumer — a transport construction — and proves that the finite
level's seat data embeds compatibly into the limit seat already
banked (`TetLimitSeatPin`). It does NOT discharge MT-NEXUS-6
whole (first pier only: the bosonic tower's limit embedding, at
the seat data below), does NOT establish uniqueness (MT-NEXUS-4
successor determination untouched; Dial 3 Gate 2 unmet), states
nothing about Tet itself (K-TETE-IDENTITY stands; Tet is the name
of the equality, never the value — K-TET-VALUE), and is not a
junction/bridge/Nexus proved (K-TET-J-COSTUME armed on this
face). The finite-level meet/interaction below are the SAME
chosen per-instance definitions as the limit seat's (pointwise
product of coefficient sequences; nonzero overlap), disclosed as
chosen, not derived — the content is that the carrier's own
embedding `fockEmbBosLim` intertwines them for ALL vectors
(declaration 4, proved coefficientwise: embedded coefficients
restrict to finite ones, off-image coefficients vanish by
orthogonality to the embedded basis span), not merely at the
seat's basis vector. K-TET-J-DEGEN does not fire: compatibility
is not vacuous — the card (declaration 8) exhibits a nonzero
element the finite meet fixes and an orthogonal pair that does
not interact, and declaration 4 quantifies over all vectors of
the finite carrier, where the embedding is the pre-existing
`onbEmb` machine, not an operation defined here to force the
result. The generic transport (declaration 6) is conditional by
construction: its meet/interaction hypotheses are retained on
its face and discharged only at the Fock instantiation, by
declarations 4–5.
-/

import ThetLogos.TetLimitSeatPin

namespace ThetLogos

open scoped InnerProductSpace ENNReal

/-- **Declaration 1 — the finite-level meet.** Pointwise product
of coefficient sequences on `BosonicFock d`, the same chosen
per-instance definition as the limit seat's `fockLimMeet`,
disclosed as chosen. Closure in `ℓ²` by the same coefficient
bound (`lp.norm_apply_le_norm`). -/
noncomputable def fockMeet (d : ℕ) (x y : BosonicFock d) :
    BosonicFock d :=
  ⟨fun c => x c * y c, by
    have e2 : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by simp
    have hy : Summable fun c => ‖y c‖ ^ (2 : ℕ) := by
      have h : Memℓp (⇑y) 2 := y.property
      unfold Memℓp at h
      rw [if_neg (by norm_num), if_neg (by norm_num)] at h
      simpa only [e2, Real.rpow_natCast] using h
    have key : Summable fun c => ‖x c * y c‖ ^ (2 : ℕ) := by
      refine Summable.of_norm_bounded (g := fun c => ‖x‖ ^ 2 * ‖y c‖ ^ 2)
        (hy.mul_left _) ?_
      intro c
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 2),
        norm_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right
          (lp.norm_apply_le_norm (by norm_num) x c) (norm_nonneg _)) _
    show Memℓp (fun c => x c * y c) 2
    unfold Memℓp
    rw [if_neg (by norm_num), if_neg (by norm_num)]
    simpa only [e2, Real.rpow_natCast] using key⟩

/-- **Declaration 2 — the finite-level interaction.** Nonzero
overlap, the carrier's own inner product — the same chosen
definition as `fockLimInteraction`, not trivially true
(orthogonal basis pairs do not interact; card, declaration 8). -/
noncomputable def fockInteraction (d : ℕ) (x y : BosonicFock d) :
    Prop :=
  ⟪x, y⟫_ℂ ≠ 0

/-- **Declaration 3 — the finite-level thet-domain**, assembling
declarations 1–2. The finite seat data whose transport this
brick proves; before this brick the seat existed only at Bool,
the TRO carrier, and the limit carrier, with no consumer. -/
noncomputable instance (d : ℕ) : ThetDomain (BosonicFock d) where
  meet := fockMeet d
  interaction := fockInteraction d

/-- **Declaration 4 — meet compatibility along the embedding,
for all finite vectors.** `fockEmbBosLim d` intertwines the
finite meet with the limit meet. Proved coefficientwise: at an
embedded configuration the coefficient restricts to the finite
coefficient (basis action + isometry inner preservation); off
the embedded configurations the embedded vector's coefficient
vanishes, because the limit basis vector there is orthogonal to
the embedded basis span and the embedded vector lies in that
span's closure (finite-particle domain dense, embedding
continuous). The embedding is the pre-existing `onbEmb`
machine — nothing here is defined to force this
(K-TET-J-DEGEN does not fire). -/
theorem fockEmbBosLim_meet (d : ℕ) (x y : BosonicFock d) :
    fockEmbBosLim d (fockMeet d x y)
      = fockLimMeet (fockEmbBosLim d x) (fockEmbBosLim d y) := by
  classical
  have coeff_inner : ∀ (z : BosonicFockLim) (C : ConfigLim),
      z C = ⟪boseELim C, z⟫_ℂ := by
    intro z C
    unfold boseELim
    rw [lp.inner_single_left]
    simp [RCLike.inner_apply]
  have coeff_inner_fin : ∀ (z : BosonicFock d) (c : BosonicConfig d),
      z c = ⟪boseE d c, z⟫_ℂ := by
    intro z c
    unfold boseE
    rw [lp.inner_single_left]
    simp [RCLike.inner_apply]
  -- The embedded basis span and where embedded vectors live.
  set K : Submodule ℂ BosonicFockLim :=
    Submodule.span ℂ (Set.range (boseELim ∘ ⇑(configEmbLim d))) with hK
  have hDom : ∀ u ∈ Dom d, fockEmbBosLim d u ∈ K := by
    have hle : Dom d ≤ Submodule.comap (fockEmbBosLim d).toLinearMap K := by
      unfold Dom
      rw [Submodule.span_le]
      rintro u ⟨c, rfl⟩
      show fockEmbBosLim d (boseE d c) ∈ K
      rw [fockEmbBosLim_basis]
      exact Submodule.subset_span ⟨c, rfl⟩
    intro u hu
    exact hle hu
  have hemb_mem : ∀ z : BosonicFock d,
      fockEmbBosLim d z ∈ K.topologicalClosure := by
    intro z
    have hz : z ∈ closure (↑(Dom d) : Set (BosonicFock d)) := by
      rw [← Submodule.topologicalClosure_coe, Dom_topologicalClosure]
      exact Submodule.mem_top
    have himg : fockEmbBosLim d z
        ∈ closure (fockEmbBosLim d '' ↑(Dom d)) :=
      image_closure_subset_closure_image
        (fockEmbBosLim d).continuous ⟨z, hz, rfl⟩
    have hsub : fockEmbBosLim d '' ↑(Dom d) ⊆ ↑K := by
      rintro w ⟨u, hu, rfl⟩
      exact hDom u hu
    have hcl := closure_mono hsub himg
    rwa [← Submodule.topologicalClosure_coe] at hcl
  have coeff_zero : ∀ (z : BosonicFock d) (C : ConfigLim),
      (∀ c, configEmbLim d c ≠ C) → (fockEmbBosLim d z) C = 0 := by
    intro z C hC
    rw [coeff_inner]
    have horth : boseELim C ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal']
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨c, rfl⟩ := hu
        show ⟪boseELim C, boseELim (configEmbLim d c)⟫_ℂ = 0
        rw [boseELim_inner]
        exact if_neg (fun h => hC c h.symm)
      | zero => simp
      | add u v _ _ ihu ihv => rw [inner_add_right, ihu, ihv, add_zero]
      | smul a u _ ih => simp [inner_smul_right, ih]
    have horth' : boseELim C ∈ K.topologicalClosureᗮ := by
      rw [Submodule.orthogonal_closure]
      exact horth
    exact Submodule.inner_left_of_mem_orthogonal (hemb_mem z) horth'
  have coeff_emb : ∀ (z : BosonicFock d) (c : BosonicConfig d),
      (fockEmbBosLim d z) (configEmbLim d c) = z c := by
    intro z c
    rw [coeff_inner, ← fockEmbBosLim_basis,
      LinearIsometry.inner_map_map, ← coeff_inner_fin]
  ext C
  show (fockEmbBosLim d (fockMeet d x y)) C
    = (fockEmbBosLim d x) C * (fockEmbBosLim d y) C
  by_cases hC : ∃ c, configEmbLim d c = C
  · obtain ⟨c, rfl⟩ := hC
    rw [coeff_emb, coeff_emb, coeff_emb]
    rfl
  · push_neg at hC
    rw [coeff_zero _ C hC, coeff_zero _ C hC, zero_mul]

/-- **Declaration 5 — interaction compatibility along the
embedding.** Finite interaction holds iff limit interaction of
the embedded vectors holds: the embedding is a linear isometry,
so the overlap is preserved exactly, in both directions. -/
theorem fockEmbBosLim_interaction (d : ℕ) (x y : BosonicFock d) :
    fockInteraction d x y
      ↔ fockLimInteraction (fockEmbBosLim d x) (fockEmbBosLim d y) := by
  unfold fockInteraction fockLimInteraction
  rw [LinearIsometry.inner_map_map]

/-- **Declaration 6 — generic seat transport, conditional.**
Given a map between thet-domains that intertwines meet and
preserves interaction, a seat transports along it. The
hypotheses are retained on the face (governing ruling:
conditional theorems retain their conditions) — this
construction asserts no compatibility for any particular map;
declarations 4–5 discharge the hypotheses at the Fock
embedding. First downstream consumer of `TetSeat`. -/
noncomputable def TetSeat.transportAlong {Ω Ω' : Type*}
    [ThetDomain Ω] [ThetDomain Ω'] (f : Ω → Ω')
    (hmeet : ∀ a b, f (ThetDomain.meet a b)
      = ThetDomain.meet (f a) (f b))
    (hint : ∀ a b, ThetDomain.interaction a b
      → ThetDomain.interaction (f a) (f b))
    (s : TetSeat Ω) : TetSeat Ω' where
  bracket := ⟨f s.bracket.left, f s.bracket.right,
    hint _ _ s.bracket.valid_interaction⟩
  core := ⟨f s.core.core_state, by
    rw [← hmeet, s.core.is_fixed_point]⟩
  equation := by
    rw [← hmeet, s.equation]

/-- **Declaration 7 — the finite-level basis seat.** At level
`d`, configuration `c`: bracket and core are the basis vector
`boseE d c`, interaction by unit self-overlap, equation and
fixed-point fields by proof (pointwise product of the basis
sequence with itself). The level-1 instance at
`Finsupp.single 0 1` is the finite datum whose transport is
the banked limit seat (card, declaration 8). -/
noncomputable def fockTetSeatBasis (d : ℕ) (c : BosonicConfig d) :
    TetSeat (BosonicFock d) where
  bracket := ⟨boseE d c, boseE d c, by
    show ⟪boseE d c, boseE d c⟫_ℂ ≠ 0
    rw [boseE_inner]
    simp⟩
  core := ⟨boseE d c, by
    show fockMeet d (boseE d c) (boseE d c) = boseE d c
    ext c'
    by_cases hc : c' = c
    · subst hc
      simp [fockMeet, boseE, lp.single_apply]
    · simp [fockMeet, boseE, lp.single_apply, hc]⟩
  equation := by
    show fockMeet d (boseE d c) (boseE d c) = boseE d c
    ext c'
    by_cases hc : c' = c
    · subst hc
      simp [fockMeet, boseE, lp.single_apply]
    · simp [fockMeet, boseE, lp.single_apply, hc]

/-- **Declaration 8 — the folded card.** Exactly what
declarations 1–7 do, as one citable conjunction: (i) meet
compatibility for all finite vectors at every level;
(ii) interaction compatibility, both directions;
(iii) the banked limit seat's bracket and core ARE the
transport of the level-1 finite seat along the embedding —
the limit seat data is the image of finite data, not an
unconnected inhabitation; (iv) non-degeneracy at the finite
level: a named nonzero element the finite meet fixes, and an
orthogonal pair that does not interact (K-TET-J-DEGEN does
not fire). What this does NOT establish is the ceiling card
on this module's face: MT-NEXUS-6 first pier only, no
uniqueness, no successor determination (MT-NEXUS-4, Dial 3
Gate 2 untouched), nothing about Tet itself, no junction
proved (K-TET-J-COSTUME); dials move 0; NO CLAIM. -/
theorem tetSeatTransport_card :
    (∀ (d : ℕ) (x y : BosonicFock d),
      fockEmbBosLim d (fockMeet d x y)
        = fockLimMeet (fockEmbBosLim d x) (fockEmbBosLim d y))
    ∧ (∀ (d : ℕ) (x y : BosonicFock d),
      fockInteraction d x y
        ↔ fockLimInteraction (fockEmbBosLim d x)
            (fockEmbBosLim d y))
    ∧ (TetSeat.transportAlong (fockEmbBosLim 1)
        (fun a b => fockEmbBosLim_meet 1 a b)
        (fun a b h => (fockEmbBosLim_interaction 1 a b).mp h)
        (fockTetSeatBasis 1 (Finsupp.single 0 1))).bracket.left
        = fockLimTetSeat.bracket.left
    ∧ (TetSeat.transportAlong (fockEmbBosLim 1)
        (fun a b => fockEmbBosLim_meet 1 a b)
        (fun a b h => (fockEmbBosLim_interaction 1 a b).mp h)
        (fockTetSeatBasis 1 (Finsupp.single 0 1))).core.core_state
        = fockLimTetSeat.core.core_state
    ∧ (∃ x : BosonicFock 1, x ≠ 0 ∧ fockMeet 1 x x = x)
    ∧ ¬ fockInteraction 1 (boseE 1 0)
        (boseE 1 (Finsupp.single 0 1)) :=
  ⟨fockEmbBosLim_meet, fockEmbBosLim_interaction,
    by
      show fockEmbBosLim 1 (boseE 1 (Finsupp.single 0 1))
        = boseELim (configEmbLim 1 (Finsupp.single 0 1))
      exact fockEmbBosLim_basis 1 _,
    by
      show fockEmbBosLim 1 (boseE 1 (Finsupp.single 0 1))
        = boseELim (configEmbLim 1 (Finsupp.single 0 1))
      exact fockEmbBosLim_basis 1 _,
    ⟨boseE 1 (Finsupp.single 0 1), by
      intro h
      have hi := boseE_inner 1 (Finsupp.single 0 1)
        (Finsupp.single 0 1)
      rw [if_pos rfl, h, inner_zero_left] at hi
      exact one_ne_zero hi.symm,
      (fockTetSeatBasis 1 (Finsupp.single 0 1)).core.is_fixed_point⟩,
    by
      show ¬ ⟪boseE 1 0, boseE 1 (Finsupp.single 0 1)⟫_ℂ ≠ 0
      rw [boseE_inner, if_neg]
      · simp
      · intro h
        have h0 := Finsupp.ext_iff.mp h 0
        simp at h0⟩

end ThetLogos
