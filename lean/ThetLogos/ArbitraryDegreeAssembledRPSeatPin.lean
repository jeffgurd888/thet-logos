import ThetLogos.FullAssembledRPBesselSeatPin

/-!
# Ledger 336 — arbitrary-degree assembled reflection positivity
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledger 333 proved assembled reflection positivity in degrees
`≤ 2` for the ledger-331 Gaussian Wick family and named
arbitrary-degree assembled reflection positivity as frontier.
This brick closes that frontier at the finite-monomial level,
outright:

* The Wick kernel is generalized from `Fin n` to any finite
  index type, with the partner recurrence: grouping pairings
  by the partner of a distinguished point.
* The assembled reflected kernel over two finite index types
  satisfies the matching recurrence in a reflected point:
  internal partners contribute the unreflected covariance,
  cross partners the reflected covariance.
* A monomial of any degree has a Fock feature: sum over
  ordered selections of uncontracted points, weighted by the
  Wick value of the complementary points, of tensor products
  of the ledger-333 reflected spatial feature. The algebraic
  Fock kernel built from these features satisfies the same
  recurrence, hence equals the assembled kernel outright, and
  is the sum over components `m` of `m !` times the feature
  inner product.
* Therefore the reflected Gram form of any finite family of
  monomials of arbitrary degrees, all points at positive
  time, is a sum of squared norms — a nonnegative real.
  Arbitrary-degree assembled reflection positivity for the
  ledger-331 Wick family, outright.
* Kills at full volume: the assembled kernel of an odd total
  number of points vanishes; the Fock feature vanishes above
  the degree of the monomial (finite Fock support); the
  covariance still breaks `O(4)` (ledger 331), so this is
  not a rotation-covariant seat.

FENCE ON ITS FACE: finite monomials only — test-function /
Schwartz-space Osterwalder–Schrader reflection positivity is
NOT proved here; free Gaussian family only, no interacting
field; covariance breaks `O(4)`; no mass gap, no continuum
limit, NOT continuum QFT/Yang–Mills/Clay. FRONTIER:
test-function RP assembly, general-position
rotation-covariant reflection-positive covariance with a
bounded diagonal, uniform clustering continuum limit,
mass-gap seat non-degenerate.
-/
open MeasureTheory Filter Topology
namespace ThetLogos
/-- A pairing: a fixed-point-free involution. -/
def IsPairing {α : Type*} (σ : Equiv.Perm α) : Prop :=
  ∀ i, σ i ≠ i ∧ σ (σ i) = i

instance {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    Decidable (IsPairing σ) :=
  inferInstanceAs (Decidable (∀ i, σ i ≠ i ∧ σ (σ i) = i))

/-- The Wick kernel over an arbitrary finite index type: sum over
pairings of the product of square roots of pairwise covariances. -/
noncomputable def wickKernelOver {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Fin 4 → ℝ) : ℝ :=
  ∑ σ, if IsPairing σ then
    ∏ i, Real.sqrt (pairwiseCovKernel (p i) (p (σ i)))
  else 0

/-- Pairings transport along an equivalence of index types. -/
theorem isPairing_permCongr {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) :
    IsPairing (e.permCongr σ) ↔ IsPairing σ := by
  constructor
  · intro h x
    obtain ⟨hne, hinv⟩ := h (e x)
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hne hinv
    refine ⟨fun heq => hne (by rw [heq]), ?_⟩
    have h2 := congrArg e.symm hinv
    simpa using h2
  · intro h x
    obtain ⟨hne, hinv⟩ := h (e.symm x)
    refine ⟨?_, ?_⟩
    · simp only [Equiv.permCongr_apply]
      intro heq
      apply hne
      have h2 := congrArg e.symm heq
      simpa using h2
    · simp [Equiv.permCongr_apply, hinv]

/-- The Wick kernel is invariant under reindexing the points. -/
theorem wickKernelOver_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (p : β → Fin 4 → ℝ) :
    wickKernelOver (p ∘ e) = wickKernelOver p := by
  simp only [wickKernelOver]
  rw [← Equiv.sum_comp e.permCongr
    (fun τ => if IsPairing τ then
      ∏ j, Real.sqrt (pairwiseCovKernel (p j) (p (τ j))) else 0)]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : IsPairing σ
  · rw [if_pos h, if_pos ((isPairing_permCongr e σ).mpr h)]
    rw [← Equiv.prod_comp e
      (fun j => Real.sqrt (pairwiseCovKernel (p j) (p (e.permCongr σ j))))]
    apply Finset.prod_congr rfl
    intro i _
    simp [Equiv.permCongr_apply]
  · rw [if_neg h,
      if_neg (fun h' => h ((isPairing_permCongr e σ).mp h'))]

/-- The ledger-331 Gaussian Wick kernel is the Wick kernel over
`Fin n` of the tuple's points. -/
theorem gaussianWickKernel_eq_wickKernelOver (n : ℕ)
    (z : Fin n × Fin 4 → ℝ) :
    gaussianWickKernel n z = wickKernelOver (pointOf z) := by
  simp only [gaussianWickKernel, wickKernelOver]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : IsPairing σ
  · have h' : ∀ i, σ i ≠ i ∧ σ (σ i) = i := h
    rw [if_pos h', if_pos h]
  · have h' : ¬ ∀ i, σ i ≠ i ∧ σ (σ i) = i := h
    rw [if_neg h', if_neg h]

/-- The Wick kernel over the empty index type is `1`. -/
theorem wickKernelOver_empty {α : Type*} [Fintype α] [DecidableEq α]
    [IsEmpty α] (p : α → Fin 4 → ℝ) :
    wickKernelOver p = 1 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm α)) = {1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Equiv.ext fun i => isEmptyElim i
  simp only [wickKernelOver]
  rw [huniv, Finset.sum_singleton,
    if_pos (show IsPairing (1 : Equiv.Perm α) from fun i => isEmptyElim i)]
  exact Fintype.prod_empty _

/-- The Wick kernel over a singleton index type is `0`: there is
no pairing. -/
theorem wickKernelOver_singleton {α : Type*} [Fintype α] [DecidableEq α]
    [Unique α] (p : α → Fin 4 → ℝ) :
    wickKernelOver p = 0 := by
  simp only [wickKernelOver]
  apply Finset.sum_eq_zero
  intro σ _
  rw [if_neg]
  intro h
  exact (h default).1 (Subsingleton.elim _ _)

/-- In a pairing, an element outside a pair maps outside the pair. -/
theorem IsPairing.apply_ne_of_ne {α : Type*} {σ : Equiv.Perm α}
    (hσ : IsPairing σ) {a b z : α} (hσa : σ a = b)
    (hz : z ≠ a ∧ z ≠ b) :
    σ z ≠ a ∧ σ z ≠ b := by
  obtain ⟨hz1, hz2⟩ := hz
  constructor
  · intro h
    apply hz2
    have h2 := congrArg σ h
    rw [(hσ z).2, hσa] at h2
    exact h2
  · intro h
    apply hz1
    apply Equiv.injective σ
    rw [h, hσa]

/-- Restrict a pairing to the complement of one of its pairs. -/
def pairingRestrict {α : Type*} {a b : α} (σ : Equiv.Perm α)
    (hσ : IsPairing σ) (hσa : σ a = b) :
    Equiv.Perm {z // z ≠ a ∧ z ≠ b} where
  toFun z := ⟨σ z.1, hσ.apply_ne_of_ne hσa z.2⟩
  invFun z := ⟨σ z.1, hσ.apply_ne_of_ne hσa z.2⟩
  left_inv z := by
    apply Subtype.ext
    show σ (σ z.1) = z.1
    exact (hσ z.1).2
  right_inv z := by
    apply Subtype.ext
    show σ (σ z.1) = z.1
    exact (hσ z.1).2

theorem pairingRestrict_apply_val {α : Type*} {a b : α}
    (σ : Equiv.Perm α) (hσ : IsPairing σ) (hσa : σ a = b)
    (z : {z // z ≠ a ∧ z ≠ b}) :
    ((pairingRestrict σ hσ hσa) z).val = σ z.val :=
  rfl

/-- The restriction of a pairing to the complement of a pair is
again a pairing. -/
theorem isPairing_pairingRestrict {α : Type*} {a b : α}
    (σ : Equiv.Perm α) (hσ : IsPairing σ) (hσa : σ a = b) :
    IsPairing (pairingRestrict σ hσ hσa) := by
  intro z
  refine ⟨fun h => (hσ z.1).1 (by
    rw [← pairingRestrict_apply_val σ hσ hσa z]
    exact congrArg Subtype.val h), ?_⟩
  apply Subtype.ext
  rw [pairingRestrict_apply_val, pairingRestrict_apply_val]
  exact (hσ z.1).2

/-- Extend a permutation of the complement of `{a, b}` to a
permutation of the whole type, swapping `a` and `b`. -/
def pairingExtend {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (τ : Equiv.Perm {z // z ≠ a ∧ z ≠ b}) : Equiv.Perm α where
  toFun x :=
    if h : x = a then b
    else if h2 : x = b then a
    else (τ ⟨x, h, h2⟩).1
  invFun x :=
    if h : x = a then b
    else if h2 : x = b then a
    else (τ.symm ⟨x, h, h2⟩).1
  left_inv := by
    intro x
    dsimp only
    by_cases hxa : x = a
    · subst hxa
      simp [hab, Ne.symm hab]
    · by_cases hxb : x = b
      · subst hxb
        simp [hab, Ne.symm hab]
      · have h1 : (τ ⟨x, hxa, hxb⟩).1 ≠ a := (τ ⟨x, hxa, hxb⟩).2.1
        have h2 : (τ ⟨x, hxa, hxb⟩).1 ≠ b := (τ ⟨x, hxa, hxb⟩).2.2
        have heta : (⟨(τ ⟨x, hxa, hxb⟩).1, h1, h2⟩ :
            {z // z ≠ a ∧ z ≠ b}) = τ ⟨x, hxa, hxb⟩ := rfl
        rw [dif_neg hxa, dif_neg hxb, dif_neg h1, dif_neg h2]
        simp [heta]
  right_inv := by
    intro x
    dsimp only
    by_cases hxa : x = a
    · subst hxa
      simp [hab, Ne.symm hab]
    · by_cases hxb : x = b
      · subst hxb
        simp [hab, Ne.symm hab]
      · have h1 : (τ.symm ⟨x, hxa, hxb⟩).1 ≠ a :=
          (τ.symm ⟨x, hxa, hxb⟩).2.1
        have h2 : (τ.symm ⟨x, hxa, hxb⟩).1 ≠ b :=
          (τ.symm ⟨x, hxa, hxb⟩).2.2
        have heta : (⟨(τ.symm ⟨x, hxa, hxb⟩).1, h1, h2⟩ :
            {z // z ≠ a ∧ z ≠ b}) = τ.symm ⟨x, hxa, hxb⟩ := rfl
        rw [dif_neg hxa, dif_neg hxb, dif_neg h1, dif_neg h2]
        simp [heta]

theorem pairingExtend_apply_a {α : Type*} [DecidableEq α] {a b : α}
    (hab : a ≠ b) (τ : Equiv.Perm {z // z ≠ a ∧ z ≠ b}) :
    pairingExtend hab τ a = b := by
  show (if h : a = a then b
    else if h2 : a = b then a
    else (τ ⟨a, h, h2⟩).1) = b
  rw [dif_pos rfl]

theorem pairingExtend_apply_b {α : Type*} [DecidableEq α] {a b : α}
    (hab : a ≠ b) (τ : Equiv.Perm {z // z ≠ a ∧ z ≠ b}) :
    pairingExtend hab τ b = a := by
  show (if h : b = a then b
    else if h2 : b = b then a
    else (τ ⟨b, h, h2⟩).1) = a
  rw [dif_neg (Ne.symm hab), dif_pos rfl]

theorem pairingExtend_apply_of_ne {α : Type*} [DecidableEq α] {a b : α}
    (hab : a ≠ b) (τ : Equiv.Perm {z // z ≠ a ∧ z ≠ b}) {z : α}
    (hz : z ≠ a ∧ z ≠ b) :
    pairingExtend hab τ z = (τ ⟨z, hz⟩).val := by
  show (if h : z = a then b
    else if h2 : z = b then a
    else (τ ⟨z, h, h2⟩).1) = (τ ⟨z, hz⟩).val
  have heta : (⟨z, hz.1, hz.2⟩ : {w // w ≠ a ∧ w ≠ b}) = ⟨z, hz⟩ := rfl
  rw [dif_neg hz.1, dif_neg hz.2, heta]

/-- Extending a pairing of the complement by the swap `a ↔ b`
gives a pairing of the whole type. -/
theorem isPairing_pairingExtend {α : Type*} [DecidableEq α] {a b : α}
    (hab : a ≠ b) {τ : Equiv.Perm {z // z ≠ a ∧ z ≠ b}}
    (hτ : IsPairing τ) :
    IsPairing (pairingExtend hab τ) := by
  intro x
  by_cases hxa : x = a
  · subst hxa
    rw [pairingExtend_apply_a]
    exact ⟨Ne.symm hab, pairingExtend_apply_b hab τ⟩
  · by_cases hxb : x = b
    · subst hxb
      rw [pairingExtend_apply_b]
      exact ⟨hab, pairingExtend_apply_a hab τ⟩
    · have hz : x ≠ a ∧ x ≠ b := ⟨hxa, hxb⟩
      rw [pairingExtend_apply_of_ne hab τ hz]
      refine ⟨fun h => (hτ ⟨x, hz⟩).1 (Subtype.ext h), ?_⟩
      rw [pairingExtend_apply_of_ne hab τ (τ ⟨x, hz⟩).2]
      exact congrArg Subtype.val (hτ ⟨x, hz⟩).2

/-- Extending the restriction of a pairing recovers the pairing. -/
theorem pairingExtend_pairingRestrict {α : Type*} [DecidableEq α]
    {a b : α} (hab : a ≠ b) (σ : Equiv.Perm α) (hσ : IsPairing σ)
    (hσa : σ a = b) :
    pairingExtend hab (pairingRestrict σ hσ hσa) = σ := by
  apply Equiv.ext
  intro x
  by_cases hxa : x = a
  · subst hxa
    rw [pairingExtend_apply_a, hσa]
  · by_cases hxb : x = b
    · subst hxb
      rw [pairingExtend_apply_b]
      have hσb : σ x = a := by
        rw [← hσa]
        exact (hσ a).2
      exact hσb.symm
    · have hz : x ≠ a ∧ x ≠ b := ⟨hxa, hxb⟩
      rw [pairingExtend_apply_of_ne hab _ hz, pairingRestrict_apply_val]

/-- Restricting the extension of a pairing recovers the pairing. -/
theorem pairingRestrict_pairingExtend {α : Type*} [DecidableEq α]
    {a b : α} (hab : a ≠ b) (τ : Equiv.Perm {z // z ≠ a ∧ z ≠ b})
    (hτ : IsPairing τ) :
    pairingRestrict (pairingExtend hab τ)
        (isPairing_pairingExtend hab hτ)
        (pairingExtend_apply_a hab τ) = τ := by
  apply Equiv.ext
  intro z
  apply Subtype.ext
  rw [pairingRestrict_apply_val, pairingExtend_apply_of_ne hab τ z.2]

/-- The product over a pairing splits off the pair `{a, b}`: the
two square-root factors combine into the covariance itself. -/
theorem pairing_prod_eq {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Fin 4 → ℝ) {a b : α} (hab : a ≠ b) (σ : Equiv.Perm α)
    (hσ : IsPairing σ) (hσa : σ a = b) :
    (∏ i, Real.sqrt (pairwiseCovKernel (p i) (p (σ i))))
      = pairwiseCovKernel (p a) (p b)
        * ∏ z : {z // z ≠ a ∧ z ≠ b},
            Real.sqrt (pairwiseCovKernel (p z.val) (p (σ z.val))) := by
  have hσb : σ b = a := by
    rw [← hσa]
    exact (hσ a).2
  have hbmem : b ∈ Finset.univ \ {a} :=
    Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ b, by simpa using Ne.symm hab⟩
  calc (∏ i, Real.sqrt (pairwiseCovKernel (p i) (p (σ i))))
      = Real.sqrt (pairwiseCovKernel (p a) (p b))
          * (Real.sqrt (pairwiseCovKernel (p a) (p b))
            * ∏ i ∈ (Finset.univ \ {a}) \ {b},
                Real.sqrt (pairwiseCovKernel (p i) (p (σ i)))) := by
        rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem
              (Finset.mem_univ a),
            Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hbmem,
            hσa, hσb, pairwiseCovKernel_symm (p b) (p a)]
    _ = pairwiseCovKernel (p a) (p b)
          * ∏ z : {z // z ≠ a ∧ z ≠ b},
              Real.sqrt (pairwiseCovKernel (p z.val) (p (σ z.val))) := by
        rw [← mul_assoc,
          Real.mul_self_sqrt (pairwiseCovKernel_nonneg _ _)]
        congr 1
        exact Finset.prod_subtype ((Finset.univ \ {a}) \ {b})
          (fun x => by
            simp only [Finset.mem_sdiff, Finset.mem_univ,
              Finset.mem_singleton, true_and]) _

/-- Partner recursion for the Wick kernel: group pairings by the
partner of `a`. -/
theorem wickKernelOver_partner {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Fin 4 → ℝ) (a : α) :
    wickKernelOver p
      = ∑ b ∈ Finset.univ \ {a}, pairwiseCovKernel (p a) (p b)
          * wickKernelOver (fun z : {z // z ≠ a ∧ z ≠ b} => p z.val) := by
  simp only [wickKernelOver]
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Equiv.Perm α)))
    (t := (Finset.univ : Finset α))
    (g := fun σ : Equiv.Perm α => σ a)
    (fun σ _ => Finset.mem_univ (σ a))
    (f := fun σ => if IsPairing σ then
      ∏ i, Real.sqrt (pairwiseCovKernel (p i) (p (σ i))) else 0)]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
  rw [Finset.sdiff_singleton_eq_erase]
  have hdiag : (∑ σ ∈ Finset.univ.filter
        (fun σ : Equiv.Perm α => σ a = a),
        if IsPairing σ then
          ∏ i, Real.sqrt (pairwiseCovKernel (p i) (p (σ i)))
        else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro σ hσmem
    obtain ⟨-, hσa⟩ := Finset.mem_filter.mp hσmem
    rw [if_neg]
    intro hpair
    exact (hpair a).1 hσa
  rw [hdiag, zero_add]
  apply Finset.sum_congr rfl
  intro b hb
  have hab : a ≠ b := Ne.symm (Finset.mem_erase.mp hb).1
  rw [← Finset.sum_filter
    (s := Finset.univ.filter (fun σ : Equiv.Perm α => σ a = b))
    (p := IsPairing)
    (f := fun σ => ∏ i, Real.sqrt (pairwiseCovKernel (p i) (p (σ i))))]
  rw [← Finset.sum_filter
    (s := (Finset.univ :
      Finset (Equiv.Perm {z // z ≠ a ∧ z ≠ b})))
    (p := IsPairing)
    (f := fun τ => ∏ z, Real.sqrt
      (pairwiseCovKernel (p z.val) (p ((τ z).val))))]
  rw [Finset.mul_sum]
  refine Finset.sum_nbij'
    (i := fun σ => if h : IsPairing σ ∧ σ a = b then
      pairingRestrict σ h.1 h.2 else 1)
    (j := fun τ => pairingExtend hab τ) ?_ ?_ ?_ ?_ ?_
  · -- hi
    intro σ hσmem
    obtain ⟨h1, hσ⟩ := Finset.mem_filter.mp hσmem
    obtain ⟨-, hσa⟩ := Finset.mem_filter.mp h1
    rw [dif_pos ⟨hσ, hσa⟩]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, isPairing_pairingRestrict σ hσ hσa⟩
  · -- hj
    intro τ hτmem
    obtain ⟨-, hτ⟩ := Finset.mem_filter.mp hτmem
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, pairingExtend_apply_a hab τ⟩,
       isPairing_pairingExtend hab hτ⟩
  · -- left_inv
    intro σ hσmem
    obtain ⟨h1, hσ⟩ := Finset.mem_filter.mp hσmem
    obtain ⟨-, hσa⟩ := Finset.mem_filter.mp h1
    rw [dif_pos ⟨hσ, hσa⟩]
    exact pairingExtend_pairingRestrict hab σ hσ hσa
  · -- right_inv
    intro τ hτmem
    obtain ⟨-, hτ⟩ := Finset.mem_filter.mp hτmem
    rw [dif_pos ⟨isPairing_pairingExtend hab hτ,
      pairingExtend_apply_a hab τ⟩]
    exact pairingRestrict_pairingExtend hab τ hτ
  · -- term equality
    intro σ hσmem
    obtain ⟨h1, hσ⟩ := Finset.mem_filter.mp hσmem
    obtain ⟨-, hσa⟩ := Finset.mem_filter.mp h1
    rw [dif_pos ⟨hσ, hσa⟩, pairing_prod_eq p hab σ hσ hσa]
    congr 1

/-- Partner recursion, summed over all `b` with the diagonal
term zero. -/
theorem wickKernelOver_partner' {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Fin 4 → ℝ) (a : α) :
    wickKernelOver p
      = ∑ b, if b = a then 0
          else pairwiseCovKernel (p a) (p b)
            * wickKernelOver (fun z : {z // z ≠ a ∧ z ≠ b} => p z.val) := by
  rw [wickKernelOver_partner p a]
  symm
  rw [← Finset.sum_subset Finset.sdiff_subset]
  · apply Finset.sum_congr rfl
    intro b hb
    have hba : b ≠ a := by
      have h2 := (Finset.mem_sdiff.mp hb).2
      simpa using h2
    rw [if_neg hba]
  · intro b _ hb
    have hba : b = a := by
      by_contra h
      exact hb (Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ b, by simpa using h⟩)
    rw [if_pos hba]
/-- Assembled Wick kernel: reflected `X` points paired against `Y`. -/
noncomputable def assembledWickKernelOver {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : α → Fin 4 → ℝ) (Y : β → Fin 4 → ℝ) : ℝ :=
  wickKernelOver (Sum.elim (fun i => reflPoint (X i)) Y)

theorem assembledWickKernelOver_equiv {α α' β β' : Type*}
    [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α']
    [Fintype β] [DecidableEq β] [Fintype β'] [DecidableEq β']
    (eα : α ≃ α') (eβ : β ≃ β')
    (X : α' → Fin 4 → ℝ) (Y : β' → Fin 4 → ℝ) :
    assembledWickKernelOver (X ∘ eα) (Y ∘ eβ)
      = assembledWickKernelOver X Y := by
  unfold assembledWickKernelOver
  have hcomp :
      Sum.elim (fun i => reflPoint ((X ∘ eα) i)) (Y ∘ eβ)
        = (Sum.elim (fun i => reflPoint (X i)) Y)
          ∘ (Equiv.sumCongr eα eβ) := by
    funext z
    cases z with
    | inl i => rfl
    | inr j => rfl
  rw [hcomp]
  exact wickKernelOver_equiv (Equiv.sumCongr eα eβ) _

/-- Deleting two left points from a sum, as a sum with the
corresponding left subtype. -/
noncomputable def sumDeleteInlEquiv {α β : Type*} [DecidableEq α]
    {a b : α} :
    ({z : α // z ≠ a ∧ z ≠ b} ⊕ β)
      ≃ {z : α ⊕ β // z ≠ Sum.inl a ∧ z ≠ Sum.inl b} :=
  Equiv.ofBijective
    (fun z => match z with
      | Sum.inl z =>
          ⟨Sum.inl z.val, by
            constructor
            · simp [z.property.1]
            · simp [z.property.2]⟩
      | Sum.inr y =>
          ⟨Sum.inr y, by simp⟩)
    (by
      constructor
      · intro x y h
        cases x with
        | inl x =>
          cases y with
          | inl y =>
            simp only [Subtype.mk.injEq, Sum.inl.injEq] at h
            congr 1
            exact Subtype.ext h
          | inr y => simp at h
        | inr x =>
          cases y with
          | inl y => simp at h
          | inr y =>
            simp only [Subtype.mk.injEq, Sum.inr.injEq] at h
            rw [h]
      · intro z
        obtain ⟨z, hz⟩ := z
        cases z with
        | inl z =>
          refine ⟨Sum.inl ⟨z, ?_, ?_⟩, ?_⟩
          · intro h
            exact hz.1 (by rw [h])
          · intro h
            exact hz.2 (by rw [h])
          · rfl
        | inr y =>
          exact ⟨Sum.inr y, rfl⟩)

/-- Deleting one left and one right point from a sum, as a sum
of the corresponding subtypes. -/
noncomputable def sumDeleteCrossEquiv {α β : Type*}
    [DecidableEq α] [DecidableEq β] {a : α} {j : β} :
    ({z : α // z ≠ a} ⊕ {z : β // z ≠ j})
      ≃ {z : α ⊕ β // z ≠ Sum.inl a ∧ z ≠ Sum.inr j} :=
  Equiv.ofBijective
    (fun z => match z with
      | Sum.inl z =>
          ⟨Sum.inl z.val, by
            constructor
            · simp [z.property]
            · simp⟩
      | Sum.inr y =>
          ⟨Sum.inr y.val, by
            constructor
            · simp
            · simp [y.property]⟩)
    (by
      constructor
      · intro x y h
        cases x with
        | inl x =>
          cases y with
          | inl y =>
            simp only [Subtype.mk.injEq, Sum.inl.injEq] at h
            congr 1
            exact Subtype.ext h
          | inr y => simp at h
        | inr x =>
          cases y with
          | inl y => simp at h
          | inr y =>
            simp only [Subtype.mk.injEq, Sum.inr.injEq] at h
            congr 1
            exact Subtype.ext h
      · intro z
        obtain ⟨z, hz⟩ := z
        cases z with
        | inl z =>
          refine ⟨Sum.inl ⟨z, ?_⟩, ?_⟩
          · intro h
            exact hz.1 (by rw [h])
          · rfl
        | inr y =>
          refine ⟨Sum.inr ⟨y, ?_⟩, ?_⟩
          · intro h
            exact hz.2 (by rw [h])
          · rfl)

theorem assembledWickKernelOver_recurrence {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : α → Fin 4 → ℝ) (Y : β → Fin 4 → ℝ) (a : α) :
    assembledWickKernelOver X Y
      = (∑ b, if b = a then 0
          else pairwiseCovKernel (X a) (X b)
            * assembledWickKernelOver
                (fun z : {z // z ≠ a ∧ z ≠ b} => X z.val) Y)
        + ∑ j, pairwiseCovKernel (reflPoint (X a)) (Y j)
            * assembledWickKernelOver
                (fun z : {z // z ≠ a} => X z.val)
                (fun z : {z // z ≠ j} => Y z.val) := by
  unfold assembledWickKernelOver
  rw [wickKernelOver_partner' _ (Sum.inl a), Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro b _
    by_cases hb : b = a
    · subst hb
      simp
    · have hwick :
          wickKernelOver
              (fun z : {z : α ⊕ β //
                  z ≠ Sum.inl a ∧ z ≠ Sum.inl b} =>
                Sum.elim (fun i => reflPoint (X i)) Y z.val)
            = wickKernelOver
                (Sum.elim
                  (fun z : {z // z ≠ a ∧ z ≠ b} =>
                    reflPoint (X z.val)) Y) := by
        rw [← wickKernelOver_equiv (sumDeleteInlEquiv (a := a) (b := b))
          (fun z : {z : α ⊕ β // z ≠ Sum.inl a ∧ z ≠ Sum.inl b} =>
            Sum.elim (fun i => reflPoint (X i)) Y z.val)]
        congr 1
        funext z
        cases z with
        | inl z => rfl
        | inr y => rfl
      simp only [Sum.inl.injEq, hb, if_false]
      show pairwiseCovKernel (reflPoint (X a)) (reflPoint (X b)) * _
        = pairwiseCovKernel (X a) (X b) * _
      rw [pairwiseCovKernel_reflPoint_reflPoint, hwick]
  · apply Finset.sum_congr rfl
    intro j _
    have hwick :
        wickKernelOver
            (fun z : {z : α ⊕ β //
                z ≠ Sum.inl a ∧ z ≠ Sum.inr j} =>
              Sum.elim (fun i => reflPoint (X i)) Y z.val)
          = wickKernelOver
              (Sum.elim
                (fun z : {z // z ≠ a} => reflPoint (X z.val))
                (fun z : {z // z ≠ j} => Y z.val)) := by
        rw [← wickKernelOver_equiv (sumDeleteCrossEquiv (a := a) (j := j))
          (fun z : {z : α ⊕ β // z ≠ Sum.inl a ∧ z ≠ Sum.inr j} =>
            Sum.elim (fun i => reflPoint (X i)) Y z.val)]
        congr 1
        funext z
        cases z with
        | inl z => rfl
        | inr y => rfl
    simp only [Sum.inr.injEq, reduceCtorEq, if_false]
    show pairwiseCovKernel (reflPoint (X a)) (Y j) * _
      = pairwiseCovKernel (reflPoint (X a)) (Y j) * _
    rw [hwick]

/-- Wick kernel of the points of `X` outside the range of `f`. -/
noncomputable def wickComplement {α : Type*}
    [Fintype α] [DecidableEq α] {m : ℕ}
    (X : α → Fin 4 → ℝ) (f : Fin m → α) : ℝ :=
  wickKernelOver (fun z : {z // z ∉ Set.range f} => X z.val)

/-- Degree-`m` feature of `X` at spatial centers `a`. -/
noncomputable def xiFeature {α : Type*}
    [Fintype α] [DecidableEq α]
    (X : α → Fin 4 → ℝ) (m : ℕ) (a : Fin m → Fin 3 → ℝ) : ℂ :=
  ((m.factorial : ℝ) : ℂ)⁻¹
    * ∑ f : Fin m → α,
        if Function.Injective f
        then (wickComplement X f : ℂ)
          * ∏ t, (reflFeature (X (f t)) (a t) : ℂ)
        else 0

/-- The assembled kernel expanded over matched injective
indexings of degree `m`. -/
noncomputable def xiKernel {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : α → Fin 4 → ℝ) (Y : β → Fin 4 → ℝ) : ℝ :=
  ∑ m ∈ Finset.range (min (Fintype.card α) (Fintype.card β) + 1),
    (m.factorial : ℝ)⁻¹
      * ∑ f : Fin m → α, ∑ g : Fin m → β,
          if Function.Injective f ∧ Function.Injective g
          then wickComplement X f * wickComplement Y g
            * ∏ t, pairwiseCovKernel (reflPoint (X (f t))) (Y (g t))
          else 0

theorem xiFeature_eq_zero_of_card_lt {α : Type*}
    [Fintype α] [DecidableEq α]
    (X : α → Fin 4 → ℝ) {m : ℕ} (hm : Fintype.card α < m)
    (a : Fin m → Fin 3 → ℝ) :
    xiFeature X m a = 0 := by
  unfold xiFeature
  rw [Finset.sum_eq_zero]
  · simp
  · intro f _
    have hnot : ¬ Function.Injective f := by
      intro hf
      have hle := Fintype.card_le_of_injective f hf
      rw [Fintype.card_fin] at hle
      omega
    simp [hnot]

theorem integrable_xiFeature_term {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {m : ℕ} (X : α → Fin 4 → ℝ) (Y : β → Fin 4 → ℝ)
    (f : Fin m → α) (g : Fin m → β) :
    Integrable (fun a : Fin m → Fin 3 → ℝ =>
      if Function.Injective f ∧ Function.Injective g
      then ((wickComplement X f * wickComplement Y g : ℝ) : ℂ)
        * ∏ t, ((reflFeature (X (f t)) (a t)
            * reflFeature (Y (g t)) (a t) : ℝ) : ℂ)
      else 0) := by
  by_cases h : Function.Injective f ∧ Function.Injective g
  · simp only [h, if_true]
    have hprod : Integrable (fun a : Fin m → Fin 3 → ℝ =>
        ∏ t, ((reflFeature (X (f t)) (a t)
            * reflFeature (Y (g t)) (a t) : ℝ) : ℂ))
        (Measure.pi fun _ : Fin m => volume) :=
      Integrable.fintype_prod fun t =>
        (integrable_reflFeature_mul (X (f t)) (Y (g t))).ofReal
    rw [MeasureTheory.volume_pi]
    exact hprod.const_mul _
  · simp [h]

theorem conj_xiFeature_mul {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : α → Fin 4 → ℝ) (Y : β → Fin 4 → ℝ) (m : ℕ)
    (a : Fin m → Fin 3 → ℝ) :
    (starRingEnd ℂ) (xiFeature X m a) * xiFeature Y m a
      = (((m.factorial : ℝ) : ℂ)⁻¹ * ((m.factorial : ℝ) : ℂ)⁻¹)
        * ∑ f : Fin m → α, ∑ g : Fin m → β,
            if Function.Injective f ∧ Function.Injective g
            then ((wickComplement X f * wickComplement Y g : ℝ) : ℂ)
              * ∏ t, ((reflFeature (X (f t)) (a t)
                  * reflFeature (Y (g t)) (a t) : ℝ) : ℂ)
            else 0 := by
  unfold xiFeature
  have hconj :
      (starRingEnd ℂ)
          (((m.factorial : ℝ) : ℂ)⁻¹
            * ∑ f : Fin m → α,
                if Function.Injective f
                then (wickComplement X f : ℂ)
                  * ∏ t, (reflFeature (X (f t)) (a t) : ℂ)
                else 0)
        = ((m.factorial : ℝ) : ℂ)⁻¹
          * ∑ f : Fin m → α,
              (starRingEnd ℂ)
                (if Function.Injective f
                then (wickComplement X f : ℂ)
                  * ∏ t, (reflFeature (X (f t)) (a t) : ℂ)
                else 0) := by
    simp [map_mul, map_sum]
  rw [hconj, mul_mul_mul_comm, Finset.sum_mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro g _
  by_cases hf : Function.Injective f
  · by_cases hg : Function.Injective g
    · simp only [hf, hg, true_and, if_true, map_mul, map_prod,
        Complex.conj_ofReal]
      push_cast
      simp only [Finset.prod_mul_distrib]
      ring
    · have hnot : ¬ (Function.Injective f ∧ Function.Injective g) := by
        intro h
        exact hg h.2
      simp [hf, hg, hnot]
  · have hnot : ¬ (Function.Injective f ∧ Function.Injective g) := by
      intro h
      exact hf h.1
    simp [hf, hnot]

theorem integral_conj_xiFeature_mul {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : α → Fin 4 → ℝ) (Y : β → Fin 4 → ℝ)
    (hX : ∀ i, 0 < X i 0) (hY : ∀ j, 0 < Y j 0) (m : ℕ) :
    (∫ a : Fin m → Fin 3 → ℝ,
        (starRingEnd ℂ) (xiFeature X m a) * xiFeature Y m a)
      = (((m.factorial : ℝ)⁻¹ * (m.factorial : ℝ)⁻¹
          * ∑ f : Fin m → α, ∑ g : Fin m → β,
              if Function.Injective f ∧ Function.Injective g
              then wickComplement X f * wickComplement Y g
                * ∏ t, pairwiseCovKernel
                    (reflPoint (X (f t))) (Y (g t))
              else 0 : ℝ) : ℂ) := by
  have hfun :
      (fun a : Fin m → Fin 3 → ℝ =>
          (starRingEnd ℂ) (xiFeature X m a) * xiFeature Y m a)
        = fun a => (((m.factorial : ℝ) : ℂ)⁻¹
              * ((m.factorial : ℝ) : ℂ)⁻¹)
            * ∑ f : Fin m → α, ∑ g : Fin m → β,
                if Function.Injective f ∧ Function.Injective g
                then ((wickComplement X f * wickComplement Y g : ℝ) : ℂ)
                  * ∏ t, ((reflFeature (X (f t)) (a t)
                      * reflFeature (Y (g t)) (a t) : ℝ) : ℂ)
                else 0 :=
    funext fun a => conj_xiFeature_mul X Y m a
  have hterm : ∀ f : Fin m → α, ∀ g : Fin m → β,
      (∫ a : Fin m → Fin 3 → ℝ,
          if Function.Injective f ∧ Function.Injective g
          then ((wickComplement X f * wickComplement Y g : ℝ) : ℂ)
            * ∏ t, ((reflFeature (X (f t)) (a t)
                * reflFeature (Y (g t)) (a t) : ℝ) : ℂ)
          else 0)
        = if Function.Injective f ∧ Function.Injective g
          then ((wickComplement X f * wickComplement Y g
              * ∏ t, pairwiseCovKernel
                  (reflPoint (X (f t))) (Y (g t)) : ℝ) : ℂ)
          else 0 := by
    intro f g
    by_cases h : Function.Injective f ∧ Function.Injective g
    · rw [integral_congr_ae (Eventually.of_forall fun a => if_pos h),
        if_pos h, integral_const_mul,
        integral_fintype_prod_volume_eq_prod
          (fun t (a : Fin 3 → ℝ) =>
            ((reflFeature (X (f t)) a
              * reflFeature (Y (g t)) a : ℝ) : ℂ))]
      have hcast : ∀ t : Fin m,
          (∫ a : Fin 3 → ℝ,
              ((reflFeature (X (f t)) a
                * reflFeature (Y (g t)) a : ℝ) : ℂ))
            = ((pairwiseCovKernel
                (reflPoint (X (f t))) (Y (g t)) : ℝ) : ℂ) := by
        intro t
        rw [pairwiseCovKernel_reflPoint_eq_integral_feature
          (hX (f t)) (hY (g t))]
        exact integral_ofReal (𝕜 := ℂ)
      rw [Finset.prod_congr rfl fun t _ => hcast t]
      push_cast
      ring
    · simp [h]
  rw [hfun, integral_const_mul,
    integral_finsetSum _ (fun f _ =>
      integrable_finsetSum _ fun g _ =>
        integrable_xiFeature_term X Y f g)]
  have hsumcast :
      (∑ f : Fin m → α, ∑ g : Fin m → β,
          if Function.Injective f ∧ Function.Injective g
          then ((wickComplement X f * wickComplement Y g
              * ∏ t, pairwiseCovKernel
                  (reflPoint (X (f t))) (Y (g t)) : ℝ) : ℂ)
          else 0)
        = ((∑ f : Fin m → α, ∑ g : Fin m → β,
              if Function.Injective f ∧ Function.Injective g
              then wickComplement X f * wickComplement Y g
                * ∏ t, pairwiseCovKernel
                    (reflPoint (X (f t))) (Y (g t))
              else 0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro f _
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro g _
    by_cases h : Function.Injective f ∧ Function.Injective g
    · simp [h]
    · simp [h]
  calc ((((m.factorial : ℝ) : ℂ)⁻¹ * ((m.factorial : ℝ) : ℂ)⁻¹)
        * ∑ f : Fin m → α,
            ∫ a : Fin m → Fin 3 → ℝ,
              ∑ g : Fin m → β,
                if Function.Injective f ∧ Function.Injective g
                then ((wickComplement X f * wickComplement Y g : ℝ) : ℂ)
                  * ∏ t, ((reflFeature (X (f t)) (a t)
                      * reflFeature (Y (g t)) (a t) : ℝ) : ℂ)
                else 0)
      = (((m.factorial : ℝ) : ℂ)⁻¹ * ((m.factorial : ℝ) : ℂ)⁻¹)
          * ∑ f : Fin m → α, ∑ g : Fin m → β,
              if Function.Injective f ∧ Function.Injective g
              then ((wickComplement X f * wickComplement Y g
                  * ∏ t, pairwiseCovKernel
                      (reflPoint (X (f t))) (Y (g t)) : ℝ) : ℂ)
              else 0 := by
        congr 1
        apply Finset.sum_congr rfl
        intro f _
        rw [integral_finsetSum _ (fun g _ =>
          integrable_xiFeature_term X Y f g)]
        exact Finset.sum_congr rfl fun g _ => hterm f g
    _ = (((m.factorial : ℝ)⁻¹ * (m.factorial : ℝ)⁻¹
          * ∑ f : Fin m → α, ∑ g : Fin m → β,
              if Function.Injective f ∧ Function.Injective g
              then wickComplement X f * wickComplement Y g
                * ∏ t, pairwiseCovKernel
                    (reflPoint (X (f t))) (Y (g t))
              else 0 : ℝ) : ℂ) := by
        rw [hsumcast]
        push_cast
        ring

theorem integrable_conj_xiFeature_mul {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : α → Fin 4 → ℝ) (Y : β → Fin 4 → ℝ) (m : ℕ) :
    Integrable (fun a : Fin m → Fin 3 → ℝ =>
      (starRingEnd ℂ) (xiFeature X m a) * xiFeature Y m a) := by
  have hfun :
      (fun a : Fin m → Fin 3 → ℝ =>
          (starRingEnd ℂ) (xiFeature X m a) * xiFeature Y m a)
        = fun a => (((m.factorial : ℝ) : ℂ)⁻¹
              * ((m.factorial : ℝ) : ℂ)⁻¹)
            * ∑ f : Fin m → α, ∑ g : Fin m → β,
                if Function.Injective f ∧ Function.Injective g
                then ((wickComplement X f * wickComplement Y g : ℝ) : ℂ)
                  * ∏ t, ((reflFeature (X (f t)) (a t)
                      * reflFeature (Y (g t)) (a t) : ℝ) : ℂ)
                else 0 :=
    funext fun a => conj_xiFeature_mul X Y m a
  rw [hfun]
  exact (integrable_finsetSum _ fun f _ =>
    integrable_finsetSum _ fun g _ =>
      integrable_xiFeature_term X Y f g).const_mul _

theorem xiKernel_eq_sum_inner {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : α → Fin 4 → ℝ) (Y : β → Fin 4 → ℝ)
    (hX : ∀ i, 0 < X i 0) (hY : ∀ j, 0 < Y j 0) :
    ((xiKernel X Y : ℝ) : ℂ)
      = ∑ m ∈ Finset.range (min (Fintype.card α) (Fintype.card β) + 1),
          (m.factorial : ℂ)
            * ∫ a : Fin m → Fin 3 → ℝ,
                (starRingEnd ℂ) (xiFeature X m a) * xiFeature Y m a := by
  unfold xiKernel
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [integral_conj_xiFeature_mul X Y hX hY m]
  have hfact : (m.factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero m
  push_cast
  field_simp

/-! ## Complement Wick values: deletion and partner recurrence -/

/-- Subtypes with pointwise equivalent predicates are equivalent. -/
def subtypeEquivOfIff {α : Type*} {p q : α → Prop}
    (h : ∀ z, p z ↔ q z) : {z // p z} ≃ {z // q z} where
  toFun z := ⟨z.val, (h z.val).mp z.2⟩
  invFun z := ⟨z.val, (h z.val).mpr z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A nested subtype is the subtype of the conjunction. -/
def nestedSubtypeEquivOfIff {α : Type*} {p q : α → Prop}
    {r : {z // p z} → Prop}
    (h : ∀ z (hz : p z), r ⟨z, hz⟩ ↔ q z) :
    {z : {z // p z} // r z} ≃ {z // p z ∧ q z} where
  toFun z := ⟨z.val.val, z.val.2, (h z.val.val z.val.2).mp z.2⟩
  invFun z := ⟨⟨z.val, z.2.1⟩, (h z.val z.2.1).mpr z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The Wick kernel only depends on the index type up to
equivalence and the point assignment. -/
theorem wickKernelOver_congr_equiv {α β : Type*} [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] (e : α ≃ β)
    (p : α → Fin 4 → ℝ) (q : β → Fin 4 → ℝ)
    (h : ∀ z, p z = q (e z)) :
    wickKernelOver p = wickKernelOver q := by
  have hp : p = q ∘ e := funext h
  rw [hp]
  exact wickKernelOver_equiv e q

/-- Deleting the inserted point from a selection: the complement
Wick value of an inserted selection is the complement Wick value
of the remaining selection over the deleted index type. -/
theorem wickComplement_insertNth {α : Type*} [Fintype α]
    [DecidableEq α] {m : ℕ} (X : α → Fin 4 → ℝ) (a : α)
    (t0 : Fin (m + 1)) (f' : Fin m → {z // z ≠ a}) :
    wickComplement X
        (Fin.insertNth t0 a (fun s => (f' s).val))
      = wickComplement (fun z : {z // z ≠ a} => X z.val) f' := by
  unfold wickComplement
  apply wickKernelOver_congr_equiv
    ((subtypeEquivOfIff (p := fun z =>
        z ∉ Set.range
          (Fin.insertNth t0 a (fun s => (f' s).val)))
      (q := fun z => z ≠ a
        ∧ z ∉ Set.range (fun s => (f' s).val)) (fun z => by
        rw [Fin.range_insertNth]
        constructor
        · intro h
          constructor
          · intro hza
            apply h
            rw [hza]
            exact Set.mem_insert a _
          · intro hmem
            apply h
            exact Set.mem_insert_of_mem a hmem
        · intro h hmem
          rcases Set.mem_insert_iff.mp hmem with hza | hmem
          · exact h.1 hza
          · exact h.2 hmem)).trans
      (nestedSubtypeEquivOfIff
        (p := fun z => z ≠ a)
        (q := fun z => z ∉ Set.range (fun s => (f' s).val))
        (r := fun w => w ∉ Set.range f')
        (fun z hz => by
          constructor
          · intro h hmem
            apply h
            obtain ⟨s, hs⟩ := hmem
            exact ⟨s, Subtype.ext hs⟩
          · intro h hmem
            apply h
            obtain ⟨s, hs⟩ := hmem
            exact ⟨s, congrArg Subtype.val hs⟩)).symm)
  intro z
  rfl

/-- The complement Wick value over a doubly deleted index type,
as a Wick kernel over the triple-complement subtype of the
original index type. -/
theorem wickComplement_delete2_coe {α : Type*} [Fintype α]
    [DecidableEq α] {m : ℕ} (X : α → Fin 4 → ℝ) (a b : α)
    (f' : Fin m → {z // z ≠ a ∧ z ≠ b}) :
    wickComplement (fun z : {z // z ≠ a ∧ z ≠ b} => X z.val) f'
      = wickKernelOver
          (fun z : {z // z ∉ Set.range (fun t => (f' t).val)
              ∧ z ≠ a ∧ z ≠ b} => X z.val) := by
  unfold wickComplement
  apply wickKernelOver_congr_equiv
    ((nestedSubtypeEquivOfIff
      (p := fun z => z ≠ a ∧ z ≠ b)
      (q := fun z => z ∉ Set.range (fun t => (f' t).val))
      (r := fun w => w ∉ Set.range f')
      (fun z _ => by
        constructor
        · intro h hmem
          apply h
          obtain ⟨t, ht⟩ := hmem
          exact ⟨t, Subtype.ext ht⟩
        · intro h hmem
          apply h
          obtain ⟨t, ht⟩ := hmem
          exact ⟨t, congrArg Subtype.val ht⟩)).trans
      (subtypeEquivOfIff
        (p := fun z => (z ≠ a ∧ z ≠ b)
          ∧ z ∉ Set.range (fun t => (f' t).val))
        (q := fun z => z ∉ Set.range (fun t => (f' t).val)
          ∧ z ≠ a ∧ z ≠ b)
        (fun z => by tauto)))
  intro z
  rfl

/-- Partner recurrence for a complement Wick value at a point
outside the selected range. -/
theorem wickComplement_partner {α : Type*} [Fintype α]
    [DecidableEq α] {m : ℕ} (X : α → Fin 4 → ℝ)
    (f : Fin m → α) {a : α} (ha : a ∉ Set.range f) :
    wickComplement X f
      = ∑ b, if b = a ∨ b ∈ Set.range f then 0
          else pairwiseCovKernel (X a) (X b)
            * wickKernelOver
                (fun z : {z // z ∉ Set.range f
                    ∧ z ≠ a ∧ z ≠ b} => X z.val) := by
  classical
  unfold wickComplement
  rw [wickKernelOver_partner'
    (fun z : {z // z ∉ Set.range f} => X z.val) ⟨a, ha⟩]
  trans ∑ b' : {z // z ∉ Set.range f},
      if b'.val = a ∨ b'.val ∈ Set.range f then 0
      else pairwiseCovKernel (X a) (X b'.val)
        * wickKernelOver
            (fun z : {z // z ∉ Set.range f
                ∧ z ≠ a ∧ z ≠ b'.val} => X z.val)
  · apply Finset.sum_congr rfl
    intro b' _
    by_cases hba : b'.val = a
    · have hb' : b' = ⟨a, ha⟩ := Subtype.ext hba
      rw [if_pos hb', if_pos (Or.inl hba)]
    · rw [if_neg (fun h => hba (congrArg Subtype.val h)),
        if_neg (by push_neg; exact ⟨hba, b'.2⟩)]
      congr 1
      apply wickKernelOver_congr_equiv
        (nestedSubtypeEquivOfIff
          (p := fun z => z ∉ Set.range f)
          (q := fun z => z ≠ a ∧ z ≠ b'.val)
          (r := fun w => w ≠ ⟨a, ha⟩ ∧ w ≠ b')
          (fun z _ => by
            constructor
            · intro h
              constructor
              · intro hza
                apply h.1
                exact Subtype.ext hza
              · intro hzb
                apply h.2
                exact Subtype.ext hzb
            · intro h
              constructor
              · intro heq
                apply h.1
                exact congrArg Subtype.val heq
              · intro heq
                apply h.2
                exact congrArg Subtype.val heq))
      intro z
      rfl
  · rw [← Finset.sum_subtype
      (s := Finset.univ.filter (fun b => b ∉ Set.range f))
      (p := fun b => b ∉ Set.range f)
      (by intro b; simp)
      (fun b => if b = a ∨ b ∈ Set.range f then 0
        else pairwiseCovKernel (X a) (X b)
          * wickKernelOver
              (fun z : {z // z ∉ Set.range f
                  ∧ z ≠ a ∧ z ≠ b} => X z.val)),
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : b ∉ Set.range f
    · rw [if_pos hb]
    · rw [if_neg hb, if_pos (Or.inr (not_not.mp hb))]

/-! ## The Fock kernel term and selection bijections -/

/-- One ordered-selection term of the algebraic Fock kernel. -/
noncomputable def xiTerm {α β : Type*} [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] {m : ℕ}
    (X : α → Fin 4 → ℝ) (Y : β → Fin 4 → ℝ)
    (f : Fin m → α) (g : Fin m → β) : ℝ :=
  if Function.Injective f ∧ Function.Injective g then
    wickComplement X f * wickComplement Y g
      * ∏ t, pairwiseCovKernel (reflPoint (X (f t))) (Y (g t))
  else 0

theorem xiTerm_of_injective {α β : Type*} [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] {m : ℕ}
    (X : α → Fin 4 → ℝ) (Y : β → Fin 4 → ℝ)
    {f : Fin m → α} {g : Fin m → β}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    xiTerm X Y f g
      = wickComplement X f * wickComplement Y g
        * ∏ t, pairwiseCovKernel (reflPoint (X (f t)))
            (Y (g t)) :=
  if_pos ⟨hf, hg⟩

theorem xiTerm_eq_zero_of_card_lt_left {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {m : ℕ} (X : α → Fin 4 → ℝ) (Y : β → Fin 4 → ℝ)
    (hm : Fintype.card α < m) (f : Fin m → α) (g : Fin m → β) :
    xiTerm X Y f g = 0 := by
  unfold xiTerm
  rw [if_neg]
  rintro ⟨hf, -⟩
  have hle := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hle
  omega

theorem xiTerm_eq_zero_of_card_lt_right {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {m : ℕ} (X : α → Fin 4 → ℝ) (Y : β → Fin 4 → ℝ)
    (hm : Fintype.card β < m) (f : Fin m → α) (g : Fin m → β) :
    xiTerm X Y f g = 0 := by
  unfold xiTerm
  rw [if_neg]
  rintro ⟨-, hg⟩
  have hle := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_fin] at hle
  omega

/-- The Fock kernel summed to any bound beyond the smaller
index cardinality; higher components vanish. -/
theorem xiKernel_eq_sum_xiTerm_range {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : α → Fin 4 → ℝ) (Y : β → Fin 4 → ℝ) {N : ℕ}
    (hN : min (Fintype.card α) (Fintype.card β) < N) :
    xiKernel X Y
      = ∑ m ∈ Finset.range N, (m.factorial : ℝ)⁻¹
          * ∑ f : Fin m → α, ∑ g : Fin m → β,
              xiTerm X Y f g := by
  unfold xiKernel xiTerm
  apply Finset.sum_subset
  · apply Finset.range_subset_range.mpr
    exact Nat.succ_le_of_lt hN
  · intro m hm hmnot
    rw [Finset.mem_range] at hm
    have hmmin : min (Fintype.card α) (Fintype.card β) < m := by
      by_contra h
      apply hmnot
      rw [Finset.mem_range]
      omega
    rw [Finset.sum_eq_zero, mul_zero]
    intro f _
    rw [Finset.sum_eq_zero]
    intro g _
    by_cases hα : Fintype.card α < m
    · have hni : ¬ Function.Injective f := by
        intro hf
        have hle := Fintype.card_le_of_injective f hf
        simp only [Fintype.card_fin] at hle
        omega
      rw [if_neg (fun h => hni h.1)]
    · have hβ : Fintype.card β < m := by
        rcases min_choice (Fintype.card α)
            (Fintype.card β) with h | h <;> omega
      have hni : ¬ Function.Injective g := by
        intro hg
        have hle := Fintype.card_le_of_injective g hg
        simp only [Fintype.card_fin] at hle
        omega
      rw [if_neg (fun h => hni h.2)]

/-- Inserting a point outside the range of an injective
selection keeps it injective. -/
theorem injective_insertNth_of_not_mem_range {α : Type*}
    {m : ℕ} {a : α} {t0 : Fin (m + 1)} {f : Fin m → α}
    (hf : Function.Injective f) (ha : a ∉ Set.range f) :
    Function.Injective (Fin.insertNth t0 a f) := by
  intro x y h
  by_cases hx : x = t0 <;> by_cases hy : y = t0
  · rw [hx, hy]
  · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hy
    rw [hx, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove] at h
    exact absurd ⟨s, h.symm⟩ ha
  · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hx
    rw [hy, Fin.insertNth_apply_succAbove,
      Fin.insertNth_apply_same] at h
    exact absurd ⟨s, h⟩ ha
  · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hx
    obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hy
    rw [Fin.insertNth_apply_succAbove,
      Fin.insertNth_apply_succAbove] at h
    rw [hf h]

/-- Selections avoiding two points are selections into the
doubly deleted index type. -/
theorem sum_injective_delete2 {α : Type*} [Fintype α]
    [DecidableEq α] {m : ℕ} (a b : α)
    (H : (Fin m → α) → ℝ) :
    (∑ f ∈ Finset.univ.filter (fun f =>
        Function.Injective f ∧ a ∉ Set.range f
          ∧ b ∉ Set.range f), H f)
      = ∑ f' ∈ (Finset.univ.filter Function.Injective :
            Finset (Fin m → {z // z ≠ a ∧ z ≠ b})),
          H (fun t => (f' t).val) := by
  classical
  apply Finset.sum_bij'
    (i := fun f hf => fun t => ⟨f t,
      ⟨fun h => (Finset.mem_filter.mp hf).2.2.1 ⟨t, h⟩,
        fun h => (Finset.mem_filter.mp hf).2.2.2 ⟨t, h⟩⟩⟩)
    (j := fun f' _ => fun t => (f' t).val)
  · intro f _
    rfl
  · intro f' _
    funext t
    exact Subtype.ext rfl
  · intro f _
    rfl
  · intro f hf
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro s t h
    apply (Finset.mem_filter.mp hf).2.1
    exact congrArg Subtype.val h
  · intro f' hf'
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · exact Subtype.val_injective.comp
        (Finset.mem_filter.mp hf').2
    · rintro ⟨t, ht⟩
      exact (f' t).2.1 ht
    · rintro ⟨t, ht⟩
      exact (f' t).2.2 ht

/-- Injective selections with a fixed value at `t0` are
injective selections into the deleted index type. -/
theorem sum_injective_insertNth_fixed {α : Type*} [Fintype α]
    [DecidableEq α] {m : ℕ} (t0 : Fin (m + 1)) (a : α)
    (H : (Fin (m + 1) → α) → ℝ) :
    (∑ f ∈ Finset.univ.filter (fun f =>
        Function.Injective f ∧ f t0 = a), H f)
      = ∑ f' ∈ (Finset.univ.filter Function.Injective :
            Finset (Fin m → {z // z ≠ a})),
          H (Fin.insertNth t0 a (fun s => (f' s).val)) := by
  classical
  apply Finset.sum_bij'
    (i := fun f hf => fun s => ⟨f (t0.succAbove s),
      fun h => Fin.succAbove_ne t0 s
        ((Finset.mem_filter.mp hf).2.1 (by
          rw [h, (Finset.mem_filter.mp hf).2.2]))⟩)
    (j := fun f' _ =>
      Fin.insertNth t0 a (fun s => (f' s).val))
  · intro f hf
    apply Fin.insertNth_eq_iff.mpr
    exact ⟨(Finset.mem_filter.mp hf).2.2.symm, rfl⟩
  · intro f' _
    funext s
    exact Subtype.ext
      (Fin.insertNth_apply_succAbove (α := fun _ => α) t0 a
        (fun s => (f' s).val) s)
  · intro f hf
    congr 1
    apply Fin.eq_insertNth_iff.mpr
    exact ⟨(Finset.mem_filter.mp hf).2.2, rfl⟩
  · intro f hf
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro s t h
    apply Fin.succAbove_right_injective
    apply (Finset.mem_filter.mp hf).2.1
    exact congrArg Subtype.val h
  · intro f' hf'
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · apply injective_insertNth_of_not_mem_range
      · exact Subtype.val_injective.comp
          (Finset.mem_filter.mp hf').2
      · rintro ⟨s, hs⟩
        exact (f' s).2 hs
    · exact Fin.insertNth_apply_same (α := fun _ => α) t0 a _

/-- Injective selections, grouped by their value at `t0`, are
injective selections into the corresponding deleted type. -/
theorem sum_injective_insertNth_free {β : Type*} [Fintype β]
    [DecidableEq β] {m : ℕ} (t0 : Fin (m + 1))
    (H : (Fin (m + 1) → β) → ℝ) :
    (∑ g ∈ Finset.univ.filter Function.Injective, H g)
      = ∑ j, ∑ g' ∈ (Finset.univ.filter Function.Injective :
            Finset (Fin m → {z // z ≠ j})),
          H (Fin.insertNth t0 j (fun s => (g' s).val)) := by
  classical
  rw [Finset.sum_sigma']
  apply Finset.sum_bij'
    (i := fun g hg => ⟨g t0, fun s => ⟨g (t0.succAbove s),
      fun h => Fin.succAbove_ne t0 s
        ((Finset.mem_filter.mp hg).2 h)⟩⟩)
    (j := fun x _ =>
      Fin.insertNth t0 x.1 (fun s => (x.2 s).val))
  · intro g _
    apply Fin.insertNth_eq_iff.mpr
    exact ⟨rfl, rfl⟩
  · intro x _
    obtain ⟨j, g'⟩ := x
    dsimp only
    congr 1
    · exact Fin.insertNth_apply_same (α := fun _ => β) t0 j _
    · have key : ∀ {j1 j2 : β} (_ : j1 = j2)
            (F : Fin m → {z // z ≠ j1})
            (G : Fin m → {z // z ≠ j2}),
            (∀ s, (F s).val = (G s).val) → HEq F G := by
          intro j1 j2 h F G hval
          subst h
          exact heq_of_eq
            (funext fun s => Subtype.ext (hval s))
      exact key
        (Fin.insertNth_apply_same (α := fun _ => β) t0 j _)
        _ g'
        (fun s => Fin.insertNth_apply_succAbove
          (α := fun _ => β) t0 j (fun s => (g' s).val) s)
  · intro g _
    congr 1
    apply Fin.eq_insertNth_iff.mpr
    exact ⟨rfl, rfl⟩
  · intro g hg
    refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro s t h
    apply Fin.succAbove_right_injective
    apply (Finset.mem_filter.mp hg).2
    exact congrArg Subtype.val h
  · intro x hx
    obtain ⟨j, g'⟩ := x
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    apply injective_insertNth_of_not_mem_range
    · exact Subtype.val_injective.comp
        (Finset.mem_filter.mp
          (Finset.mem_sigma.mp hx).2).2
    · rintro ⟨s, hs⟩
      exact (g' s).2 hs

/-- A double sum with a separable indicator is a double
filtered sum. -/
theorem sum_ite_and_eq_sum_filter {ι κ : Type*} [Fintype ι]
    [Fintype κ] {P : ι → Prop} {Q : κ → Prop}
    [DecidablePred P] [DecidablePred Q] (T : ι → κ → ℝ) :
    (∑ f, ∑ g, if P f ∧ Q g then T f g else 0)
      = ∑ f ∈ Finset.univ.filter P,
          ∑ g ∈ Finset.univ.filter Q, T f g := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hf : P f
  · rw [if_pos hf, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro g _
    by_cases hg : Q g <;> simp [hf, hg]
  · rw [if_neg hf]
    apply Finset.sum_eq_zero
    intro g _
    rw [if_neg (fun h => hf h.1)]

/-- The Fock term sum as a filtered expanded sum. -/
theorem sum_xiTerm_eq_sum_filter {α β : Type*} [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] {m : ℕ}
    (X : α → Fin 4 → ℝ) (Y : β → Fin 4 → ℝ) :
    (∑ f : Fin m → α, ∑ g : Fin m → β, xiTerm X Y f g)
      = ∑ f ∈ (Finset.univ.filter Function.Injective :
            Finset (Fin m → α)),
          ∑ g ∈ (Finset.univ.filter Function.Injective :
              Finset (Fin m → β)),
            wickComplement X f * wickComplement Y g
              * ∏ t, pairwiseCovKernel (reflPoint (X (f t)))
                  (Y (g t)) := by
  classical
  rw [← sum_ite_and_eq_sum_filter]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro g _
  unfold xiTerm
  by_cases hf : Function.Injective f <;>
    by_cases hg : Function.Injective g <;> simp [hf, hg]

/-- **Internal part of the Fock kernel recurrence.** Selections
not containing `a` contract `a` internally with a partner `b`. -/
theorem xiTerm_sum_internal {α β : Type*} [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] {m : ℕ}
    (X : α → Fin 4 → ℝ) (Y : β → Fin 4 → ℝ) (a : α) :
    (∑ f : Fin m → α, ∑ g : Fin m → β,
        if a ∉ Set.range f then xiTerm X Y f g else 0)
      = ∑ b, if b = a then 0
          else pairwiseCovKernel (X a) (X b)
            * ∑ f' : Fin m → {z // z ≠ a ∧ z ≠ b},
                ∑ g : Fin m → β,
                  xiTerm (fun z : {z // z ≠ a ∧ z ≠ b} =>
                    X z.val) Y f' g := by
  classical
  have hterm : ∀ (f : Fin m → α) (g : Fin m → β),
      (if a ∉ Set.range f then xiTerm X Y f g else 0)
        = ∑ b, if b = a then 0
            else pairwiseCovKernel (X a) (X b)
              * (if (Function.Injective f
                    ∧ a ∉ Set.range f ∧ b ∉ Set.range f)
                    ∧ Function.Injective g then
                  wickKernelOver
                      (fun z : {z // z ∉ Set.range f
                          ∧ z ≠ a ∧ z ≠ b} => X z.val)
                    * wickComplement Y g
                    * ∏ t, pairwiseCovKernel
                        (reflPoint (X (f t))) (Y (g t))
                else 0) := by
    intro f g
    by_cases ha : a ∉ Set.range f
    · by_cases hf : Function.Injective f
      · by_cases hg : Function.Injective g
        · rw [if_pos ha, xiTerm_of_injective X Y hf hg,
            wickComplement_partner X f ha, Finset.sum_mul,
            Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro b _
          by_cases hb : b = a ∨ b ∈ Set.range f
          · rw [if_pos hb]
            by_cases hba : b = a
            · rw [if_pos hba]
              simp
            · have hbmem : b ∈ Set.range f :=
                hb.resolve_left hba
              rw [if_neg hba,
                if_neg (fun h => h.1.2.2 hbmem)]
              simp
          · rw [if_neg hb, if_neg (fun h => hb (Or.inl h)),
              if_pos ⟨⟨hf, ha,
                fun hmem => hb (Or.inr hmem)⟩, hg⟩]
            ring
        · rw [if_pos ha]
          unfold xiTerm
          rw [if_neg (fun h => hg h.2)]
          symm
          apply Finset.sum_eq_zero
          intro b _
          by_cases hba : b = a
          · rw [if_pos hba]
          · rw [if_neg hba,
              if_neg (fun h => hg h.2)]
            simp
      · rw [if_pos ha]
        unfold xiTerm
        rw [if_neg (fun h => hf h.1)]
        symm
        apply Finset.sum_eq_zero
        intro b _
        by_cases hba : b = a
        · rw [if_pos hba]
        · rw [if_neg hba,
            if_neg (fun h => hf h.1.1)]
          simp
    · rw [if_neg ha]
      symm
      apply Finset.sum_eq_zero
      intro b _
      by_cases hba : b = a
      · rw [if_pos hba]
      · rw [if_neg hba,
          if_neg (fun h => ha h.1.2.1)]
        simp
  calc (∑ f : Fin m → α, ∑ g : Fin m → β,
          if a ∉ Set.range f then xiTerm X Y f g else 0)
      = ∑ f : Fin m → α, ∑ g : Fin m → β, ∑ b,
          if b = a then 0
          else pairwiseCovKernel (X a) (X b)
            * (if (Function.Injective f
                  ∧ a ∉ Set.range f ∧ b ∉ Set.range f)
                  ∧ Function.Injective g then
                wickKernelOver
                    (fun z : {z // z ∉ Set.range f
                        ∧ z ≠ a ∧ z ≠ b} => X z.val)
                  * wickComplement Y g
                  * ∏ t, pairwiseCovKernel
                      (reflPoint (X (f t))) (Y (g t))
              else 0) := by
        apply Finset.sum_congr rfl
        intro f _
        apply Finset.sum_congr rfl
        intro g _
        exact hterm f g
    _ = ∑ f : Fin m → α, ∑ b, ∑ g : Fin m → β,
          if b = a then 0
          else pairwiseCovKernel (X a) (X b)
            * (if (Function.Injective f
                  ∧ a ∉ Set.range f ∧ b ∉ Set.range f)
                  ∧ Function.Injective g then
                wickKernelOver
                    (fun z : {z // z ∉ Set.range f
                        ∧ z ≠ a ∧ z ≠ b} => X z.val)
                  * wickComplement Y g
                  * ∏ t, pairwiseCovKernel
                      (reflPoint (X (f t))) (Y (g t))
              else 0) := by
        apply Finset.sum_congr rfl
        intro f _
        exact Finset.sum_comm
    _ = ∑ b, ∑ f : Fin m → α, ∑ g : Fin m → β,
          if b = a then 0
          else pairwiseCovKernel (X a) (X b)
            * (if (Function.Injective f
                  ∧ a ∉ Set.range f ∧ b ∉ Set.range f)
                  ∧ Function.Injective g then
                wickKernelOver
                    (fun z : {z // z ∉ Set.range f
                        ∧ z ≠ a ∧ z ≠ b} => X z.val)
                  * wickComplement Y g
                  * ∏ t, pairwiseCovKernel
                      (reflPoint (X (f t))) (Y (g t))
              else 0) :=
        Finset.sum_comm
    _ = ∑ b, if b = a then 0
          else pairwiseCovKernel (X a) (X b)
            * ∑ f' : Fin m → {z // z ≠ a ∧ z ≠ b},
                ∑ g : Fin m → β,
                  xiTerm (fun z : {z // z ≠ a ∧ z ≠ b} =>
                    X z.val) Y f' g := by
        apply Finset.sum_congr rfl
        intro b _
        by_cases hba : b = a
        · rw [if_pos hba]
          apply Finset.sum_eq_zero
          intro f _
          apply Finset.sum_eq_zero
          intro g _
          rw [if_pos hba]
        · rw [if_neg hba]
          trans pairwiseCovKernel (X a) (X b)
              * ∑ f : Fin m → α, ∑ g : Fin m → β,
                  if (Function.Injective f
                      ∧ a ∉ Set.range f ∧ b ∉ Set.range f)
                      ∧ Function.Injective g then
                    wickKernelOver
                        (fun z : {z // z ∉ Set.range f
                            ∧ z ≠ a ∧ z ≠ b} => X z.val)
                      * wickComplement Y g
                      * ∏ t, pairwiseCovKernel
                          (reflPoint (X (f t))) (Y (g t))
                  else 0
          · rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro f _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro g _
            rw [if_neg hba]
          · congr 1
            rw [sum_ite_and_eq_sum_filter,
              sum_xiTerm_eq_sum_filter,
              sum_injective_delete2 a b
                (fun f => ∑ g ∈ Finset.univ.filter
                    Function.Injective,
                  wickKernelOver
                      (fun z : {z // z ∉ Set.range f
                          ∧ z ≠ a ∧ z ≠ b} => X z.val)
                    * wickComplement Y g
                    * ∏ t, pairwiseCovKernel
                        (reflPoint (X (f t))) (Y (g t)))]
            apply Finset.sum_congr rfl
            intro f' _
            apply Finset.sum_congr rfl
            intro g _
            rw [← wickComplement_delete2_coe X a b f']

/-- **Cross part of the Fock kernel recurrence.** Selections
containing `a` pair `a` across with a point `j` on the other
side; there are `m + 1` insertion positions. -/
theorem xiTerm_sum_cross {α β : Type*} [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] {m : ℕ}
    (X : α → Fin 4 → ℝ) (Y : β → Fin 4 → ℝ) (a : α) :
    (∑ f : Fin (m + 1) → α, ∑ g : Fin (m + 1) → β,
        if a ∈ Set.range f then xiTerm X Y f g else 0)
      = ∑ j, pairwiseCovKernel (reflPoint (X a)) (Y j)
          * ((m + 1 : ℕ) : ℝ)
          * ∑ f' : Fin m → {z // z ≠ a},
              ∑ g' : Fin m → {z // z ≠ j},
                xiTerm (fun z : {z // z ≠ a} => X z.val)
                  (fun z : {z // z ≠ j} => Y z.val) f' g' := by
  classical
  set expandedDel : ∀ (j : β),
      (Fin m → {z // z ≠ a}) → (Fin m → {z // z ≠ j}) → ℝ :=
    fun j f' g' =>
      wickComplement (fun z : {z // z ≠ a} => X z.val) f'
        * wickComplement (fun z : {z // z ≠ j} => Y z.val) g'
        * ∏ s, pairwiseCovKernel
            (reflPoint (X (f' s).val)) (Y (g' s).val) with hexp
  have hterm_insert : ∀ (t0 : Fin (m + 1)) (j : β)
      (f' : Fin m → {z // z ≠ a})
      (g' : Fin m → {z // z ≠ j}),
      wickComplement X
            (Fin.insertNth t0 a (fun s => (f' s).val))
          * wickComplement Y
            (Fin.insertNth t0 j (fun s => (g' s).val))
          * ∏ t, pairwiseCovKernel
              (reflPoint (X (Fin.insertNth (α := fun _ => α)
                t0 a (fun s => (f' s).val) t)))
              (Y (Fin.insertNth (α := fun _ => β) t0 j
                (fun s => (g' s).val) t))
        = pairwiseCovKernel (reflPoint (X a)) (Y j)
          * expandedDel j f' g' := by
    intro t0 j f' g'
    rw [wickComplement_insertNth X a t0 f',
      wickComplement_insertNth Y j t0 g',
      Fin.prod_univ_succAbove
        (fun t => pairwiseCovKernel
          (reflPoint (X (Fin.insertNth (α := fun _ => α)
            t0 a (fun s => (f' s).val) t)))
          (Y (Fin.insertNth (α := fun _ => β) t0 j
            (fun s => (g' s).val) t))) t0,
      Fin.insertNth_apply_same (α := fun _ => α),
      Fin.insertNth_apply_same (α := fun _ => β)]
    have hprod : (∏ s, pairwiseCovKernel
          (reflPoint (X (Fin.insertNth (α := fun _ => α)
            t0 a (fun s => (f' s).val) (t0.succAbove s))))
          (Y (Fin.insertNth (α := fun _ => β) t0 j
            (fun s => (g' s).val) (t0.succAbove s))))
        = ∏ s, pairwiseCovKernel
            (reflPoint (X (f' s).val)) (Y (g' s).val) := by
      apply Finset.prod_congr rfl
      intro s _
      rw [Fin.insertNth_apply_succAbove (α := fun _ => α),
        Fin.insertNth_apply_succAbove (α := fun _ => β)]
    rw [hprod]
    simp only [hexp]
    ring
  have hleft : (∑ f : Fin (m + 1) → α,
        ∑ g : Fin (m + 1) → β,
          if a ∈ Set.range f then xiTerm X Y f g else 0)
      = ∑ f ∈ (Finset.univ.filter (fun f =>
            Function.Injective f ∧ a ∈ Set.range f) :
            Finset (Fin (m + 1) → α)),
          ∑ g ∈ (Finset.univ.filter Function.Injective :
              Finset (Fin (m + 1) → β)),
            wickComplement X f * wickComplement Y g
              * ∏ t, pairwiseCovKernel
                  (reflPoint (X (f t))) (Y (g t)) := by
    rw [← sum_ite_and_eq_sum_filter]
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.sum_congr rfl
    intro g _
    by_cases ha : a ∈ Set.range f <;>
      by_cases hf : Function.Injective f <;>
      by_cases hg : Function.Injective g <;>
      simp [xiTerm, ha, hf, hg]
  set tOf : (Fin (m + 1) → α) → Fin (m + 1) :=
    fun f => if h : a ∈ Set.range f then Classical.choose h
      else 0 with htOf
  have htOf_spec : ∀ (f : Fin (m + 1) → α)
      (h : a ∈ Set.range f), f (tOf f) = a := by
    intro f h
    rw [htOf]
    simp only [dif_pos h]
    exact Classical.choose_spec h
  have hgroup : (∑ f ∈ (Finset.univ.filter (fun f =>
          Function.Injective f ∧ a ∈ Set.range f) :
              Finset (Fin (m + 1) → α)),
        ∑ g ∈ (Finset.univ.filter Function.Injective :
              Finset (Fin (m + 1) → β)),
          wickComplement X f * wickComplement Y g
            * ∏ t, pairwiseCovKernel
                (reflPoint (X (f t))) (Y (g t)))
      = ∑ t0 : Fin (m + 1),
          ∑ f ∈ (Finset.univ.filter (fun f =>
              Function.Injective f ∧ f t0 = a) :
              Finset (Fin (m + 1) → α)),
            ∑ g ∈ (Finset.univ.filter Function.Injective :
              Finset (Fin (m + 1) → β)),
              wickComplement X f * wickComplement Y g
                * ∏ t, pairwiseCovKernel
                    (reflPoint (X (f t))) (Y (g t)) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := tOf)
      (s := Finset.univ.filter (fun f =>
        Function.Injective f ∧ a ∈ Set.range f))
      (t := Finset.univ)
      (fun f _ => Finset.mem_univ (tOf f))]
    apply Finset.sum_congr rfl
    intro t0 _
    have hfilter :
        (Finset.univ.filter (fun f =>
            Function.Injective f ∧ a ∈ Set.range f)).filter
            (fun f => tOf f = t0)
          = Finset.univ.filter (fun f =>
              Function.Injective f ∧ f t0 = a) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hf, ha⟩, ht⟩
        exact ⟨hf, by rw [← ht]; exact htOf_spec f ha⟩
      · rintro ⟨hf, hft⟩
        refine ⟨⟨hf, ⟨t0, hft⟩⟩, ?_⟩
        apply hf
        rw [htOf_spec f ⟨t0, hft⟩, hft]
    rw [hfilter]
  have hper : ∀ t0 : Fin (m + 1),
      (∑ f ∈ (Finset.univ.filter (fun f =>
            Function.Injective f ∧ f t0 = a) :
              Finset (Fin (m + 1) → α)),
          ∑ g ∈ (Finset.univ.filter Function.Injective :
              Finset (Fin (m + 1) → β)),
            wickComplement X f * wickComplement Y g
              * ∏ t, pairwiseCovKernel
                  (reflPoint (X (f t))) (Y (g t)))
        = ∑ j, ∑ f' ∈ (Finset.univ.filter
              Function.Injective :
              Finset (Fin m → {z // z ≠ a})),
            ∑ g' ∈ (Finset.univ.filter
                Function.Injective :
                Finset (Fin m → {z // z ≠ j})),
              pairwiseCovKernel (reflPoint (X a)) (Y j)
                * expandedDel j f' g' := by
    intro t0
    calc (∑ f ∈ (Finset.univ.filter (fun f =>
              Function.Injective f ∧ f t0 = a) :
              Finset (Fin (m + 1) → α)),
            ∑ g ∈ (Finset.univ.filter Function.Injective :
              Finset (Fin (m + 1) → β)),
              wickComplement X f * wickComplement Y g
                * ∏ t, pairwiseCovKernel
                    (reflPoint (X (f t))) (Y (g t)))
        = ∑ f' ∈ (Finset.univ.filter
              Function.Injective :
              Finset (Fin m → {z // z ≠ a})),
            ∑ g ∈ (Finset.univ.filter Function.Injective :
              Finset (Fin (m + 1) → β)),
              wickComplement X
                  (Fin.insertNth t0 a (fun s => (f' s).val))
                * wickComplement Y g
                * ∏ t, pairwiseCovKernel
                    (reflPoint (X (Fin.insertNth
                      (α := fun _ => α) t0 a
                      (fun s => (f' s).val) t)))
                    (Y (g t)) :=
          sum_injective_insertNth_fixed t0 a _
      _ = ∑ f' ∈ (Finset.univ.filter
              Function.Injective :
              Finset (Fin m → {z // z ≠ a})),
            ∑ j, ∑ g' ∈ (Finset.univ.filter
                Function.Injective :
                Finset (Fin m → {z // z ≠ j})),
              wickComplement X
                  (Fin.insertNth t0 a (fun s => (f' s).val))
                * wickComplement Y
                  (Fin.insertNth t0 j (fun s => (g' s).val))
                * ∏ t, pairwiseCovKernel
                    (reflPoint (X (Fin.insertNth
                      (α := fun _ => α) t0 a
                      (fun s => (f' s).val) t)))
                    (Y (Fin.insertNth (α := fun _ => β) t0 j
                      (fun s => (g' s).val) t)) := by
          apply Finset.sum_congr rfl
          intro f' _
          exact sum_injective_insertNth_free t0 _
      _ = ∑ j, ∑ f' ∈ (Finset.univ.filter
              Function.Injective :
              Finset (Fin m → {z // z ≠ a})),
            ∑ g' ∈ (Finset.univ.filter
                Function.Injective :
                Finset (Fin m → {z // z ≠ j})),
              pairwiseCovKernel (reflPoint (X a)) (Y j)
                * expandedDel j f' g' := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro f' _
          apply Finset.sum_congr rfl
          intro g' _
          exact hterm_insert t0 j f' g'
  have hright : (∑ j, pairwiseCovKernel (reflPoint (X a)) (Y j)
          * ((m + 1 : ℕ) : ℝ)
          * ∑ f' : Fin m → {z // z ≠ a},
              ∑ g' : Fin m → {z // z ≠ j},
                xiTerm (fun z : {z // z ≠ a} => X z.val)
                  (fun z : {z // z ≠ j} => Y z.val) f' g')
      = ∑ j, ∑ t0 : Fin (m + 1),
          ∑ f' ∈ (Finset.univ.filter
              Function.Injective :
              Finset (Fin m → {z // z ≠ a})),
            ∑ g' ∈ (Finset.univ.filter
                Function.Injective :
                Finset (Fin m → {z // z ≠ j})),
              pairwiseCovKernel (reflPoint (X a)) (Y j)
                * expandedDel j f' g' := by
    apply Finset.sum_congr rfl
    intro j _
    rw [sum_xiTerm_eq_sum_filter]
    have hconst : pairwiseCovKernel (reflPoint (X a)) (Y j)
          * ((m + 1 : ℕ) : ℝ)
          * (∑ f' ∈ (Finset.univ.filter
                Function.Injective :
                Finset (Fin m → {z // z ≠ a})),
              ∑ g' ∈ (Finset.univ.filter
                  Function.Injective :
                  Finset (Fin m → {z // z ≠ j})),
                wickComplement (fun z : {z // z ≠ a} =>
                    X z.val) f'
                  * wickComplement (fun z : {z // z ≠ j} =>
                      Y z.val) g'
                  * ∏ s, pairwiseCovKernel
                      (reflPoint ((fun z : {z // z ≠ a} =>
                        X z.val) (f' s)))
                      ((fun z : {z // z ≠ j} =>
                        Y z.val) (g' s)))
        = ∑ t0 : Fin (m + 1),
            pairwiseCovKernel (reflPoint (X a)) (Y j)
              * ∑ f' ∈ (Finset.univ.filter
                  Function.Injective :
                  Finset (Fin m → {z // z ≠ a})),
                ∑ g' ∈ (Finset.univ.filter
                    Function.Injective :
                    Finset (Fin m → {z // z ≠ j})),
                  expandedDel j f' g' := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      simp only [hexp]
      ring
    rw [hconst]
    apply Finset.sum_congr rfl
    intro t0 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f' _
    rw [Finset.mul_sum]
  calc (∑ f : Fin (m + 1) → α, ∑ g : Fin (m + 1) → β,
          if a ∈ Set.range f then xiTerm X Y f g else 0)
      = ∑ t0 : Fin (m + 1),
          ∑ f ∈ (Finset.univ.filter (fun f =>
              Function.Injective f ∧ f t0 = a) :
              Finset (Fin (m + 1) → α)),
            ∑ g ∈ (Finset.univ.filter Function.Injective :
              Finset (Fin (m + 1) → β)),
              wickComplement X f * wickComplement Y g
                * ∏ t, pairwiseCovKernel
                    (reflPoint (X (f t))) (Y (g t)) :=
        hleft.trans hgroup
    _ = ∑ t0 : Fin (m + 1), ∑ j,
          ∑ f' ∈ (Finset.univ.filter
              Function.Injective :
              Finset (Fin m → {z // z ≠ a})),
            ∑ g' ∈ (Finset.univ.filter
                Function.Injective :
                Finset (Fin m → {z // z ≠ j})),
              pairwiseCovKernel (reflPoint (X a)) (Y j)
                * expandedDel j f' g' := by
        apply Finset.sum_congr rfl
        intro t0 _
        exact hper t0
    _ = ∑ j, ∑ t0 : Fin (m + 1),
          ∑ f' ∈ (Finset.univ.filter
              Function.Injective :
              Finset (Fin m → {z // z ≠ a})),
            ∑ g' ∈ (Finset.univ.filter
                Function.Injective :
                Finset (Fin m → {z // z ≠ j})),
              pairwiseCovKernel (reflPoint (X a)) (Y j)
                * expandedDel j f' g' :=
        Finset.sum_comm
    _ = ∑ j, pairwiseCovKernel (reflPoint (X a)) (Y j)
          * ((m + 1 : ℕ) : ℝ)
          * ∑ f' : Fin m → {z // z ≠ a},
              ∑ g' : Fin m → {z // z ≠ j},
                xiTerm (fun z : {z // z ≠ a} => X z.val)
                  (fun z : {z // z ≠ j} => Y z.val) f' g' :=
        hright.symm

/-- Cardinality of a singly deleted index type. -/
theorem card_delete_one {α : Type*} [Fintype α]
    [DecidableEq α] (a : α) :
    Fintype.card {z // z ≠ a} = Fintype.card α - 1 := by
  classical
  calc Fintype.card {z // z ≠ a}
      = Fintype.card α - Fintype.card {z // z = a} :=
        Fintype.card_subtype_compl (fun z => z = a)
    _ = Fintype.card α - 1 := by
        congr 1

/-- Cardinality of a doubly deleted index type. -/
theorem card_delete_two {α : Type*} [Fintype α]
    [DecidableEq α] {a b : α} (hba : b ≠ a) :
    Fintype.card {z // z ≠ a ∧ z ≠ b}
      = Fintype.card α - 2 := by
  classical
  have h1 : Fintype.card {z // z ≠ a ∧ z ≠ b}
      = Fintype.card {z : {z // z ≠ a} // z.val ≠ b} :=
    Fintype.card_congr
      (nestedSubtypeEquivOfIff
        (p := fun z => z ≠ a) (q := fun z => z ≠ b)
        (r := fun w => w.val ≠ b)
        (fun z _ => Iff.rfl)).symm
  have h2 : Fintype.card {z : {z // z ≠ a} // z.val ≠ b}
      = Fintype.card {z : {z // z ≠ a} // z ≠ ⟨b, hba⟩} :=
    Fintype.card_congr
      (subtypeEquivOfIff (fun w => by
        constructor
        · intro h heq
          apply h
          exact congrArg Subtype.val heq
        · intro h heq
          apply h
          exact Subtype.ext heq))
  rw [h1, h2, card_delete_one, card_delete_one,
    Nat.sub_sub]

/-- **Fock kernel recurrence in a reflected index**, matching
the assembled recurrence term for term. -/
theorem xiKernel_recurrence {α β : Type*} [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : α → Fin 4 → ℝ) (Y : β → Fin 4 → ℝ) (a : α) :
    xiKernel X Y
      = (∑ b, if b = a then 0
          else pairwiseCovKernel (X a) (X b)
            * xiKernel
                (fun z : {z // z ≠ a ∧ z ≠ b} => X z.val) Y)
        + ∑ j, pairwiseCovKernel (reflPoint (X a)) (Y j)
            * xiKernel (fun z : {z // z ≠ a} => X z.val)
                (fun z : {z // z ≠ j} => Y z.val) := by
  classical
  set N : ℕ := min (Fintype.card α) (Fintype.card β) + 1
    with hN
  have hper : ∀ m : ℕ,
      (m.factorial : ℝ)⁻¹
          * ∑ f : Fin m → α, ∑ g : Fin m → β,
              xiTerm X Y f g
        = (∑ b, if b = a then 0
            else pairwiseCovKernel (X a) (X b)
              * ((m.factorial : ℝ)⁻¹
                * ∑ f' : Fin m → {z // z ≠ a ∧ z ≠ b},
                    ∑ g : Fin m → β,
                      xiTerm (fun z : {z // z ≠ a ∧ z ≠ b} =>
                        X z.val) Y f' g))
          + ∑ j, pairwiseCovKernel (reflPoint (X a)) (Y j)
              * (((m : ℝ) * (m.factorial : ℝ)⁻¹)
                * ∑ f' : Fin (m - 1) → {z // z ≠ a},
                    ∑ g' : Fin (m - 1) → {z // z ≠ j},
                      xiTerm (fun z : {z // z ≠ a} => X z.val)
                        (fun z : {z // z ≠ j} => Y z.val)
                        f' g') := by
    intro m
    have hsplit : (∑ f : Fin m → α, ∑ g : Fin m → β,
            xiTerm X Y f g)
        = (∑ f : Fin m → α, ∑ g : Fin m → β,
            if a ∉ Set.range f then xiTerm X Y f g else 0)
          + ∑ f : Fin m → α, ∑ g : Fin m → β,
              if a ∈ Set.range f then xiTerm X Y f g else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro f _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro g _
      by_cases ha : a ∈ Set.range f <;> simp [ha]
    rw [hsplit, xiTerm_sum_internal, mul_add]
    congr 1
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hba : b = a
      · rw [if_pos hba, if_pos hba]
        simp
      · rw [if_neg hba, if_neg hba]
        ring
    · cases m with
      | zero =>
        have hempty : ∀ f : Fin 0 → α, a ∉ Set.range f := by
          intro f hmem
          obtain ⟨t, -⟩ := hmem
          exact t.elim0
        simp [hempty]
      | succ m =>
        rw [xiTerm_sum_cross, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [Nat.succ_sub_one]
        push_cast
        ring
  have hInt : (∑ m ∈ Finset.range N, ∑ b,
        if b = a then 0
        else pairwiseCovKernel (X a) (X b)
          * ((m.factorial : ℝ)⁻¹
            * ∑ f' : Fin m → {z // z ≠ a ∧ z ≠ b},
                ∑ g : Fin m → β,
                  xiTerm (fun z : {z // z ≠ a ∧ z ≠ b} =>
                    X z.val) Y f' g))
      = ∑ b, if b = a then 0
          else pairwiseCovKernel (X a) (X b)
            * xiKernel
                (fun z : {z // z ≠ a ∧ z ≠ b} => X z.val) Y := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hba : b = a
    · rw [if_pos hba]
      apply Finset.sum_eq_zero
      intro m _
      rw [if_pos hba]
    · rw [if_neg hba]
      trans pairwiseCovKernel (X a) (X b)
          * ∑ m ∈ Finset.range N, (m.factorial : ℝ)⁻¹
              * ∑ f' : Fin m → {z // z ≠ a ∧ z ≠ b},
                  ∑ g : Fin m → β,
                    xiTerm (fun z : {z // z ≠ a ∧ z ≠ b} =>
                      X z.val) Y f' g
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        rw [if_neg hba]
      · congr 1
        have hbound : min
              (Fintype.card {z // z ≠ a ∧ z ≠ b})
              (Fintype.card β) < N := by
          rw [hN]
          exact lt_of_le_of_lt
            (min_le_min (Fintype.card_subtype_le _) le_rfl)
            (Nat.lt_succ_self _)
        exact (xiKernel_eq_sum_xiTerm_range _ Y hbound).symm
  have hCross : (∑ m ∈ Finset.range N, ∑ j,
        pairwiseCovKernel (reflPoint (X a)) (Y j)
          * (((m : ℝ) * (m.factorial : ℝ)⁻¹)
            * ∑ f' : Fin (m - 1) → {z // z ≠ a},
                ∑ g' : Fin (m - 1) → {z // z ≠ j},
                  xiTerm (fun z : {z // z ≠ a} => X z.val)
                    (fun z : {z // z ≠ j} => Y z.val)
                    f' g'))
      = ∑ j, pairwiseCovKernel (reflPoint (X a)) (Y j)
          * xiKernel (fun z : {z // z ≠ a} => X z.val)
              (fun z : {z // z ≠ j} => Y z.val) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have hbound : min (Fintype.card {z // z ≠ a})
          (Fintype.card {z // z ≠ j}) < N - 1 := by
      rw [card_delete_one a, card_delete_one j, hN,
        Nat.add_sub_cancel]
      have hα : 0 < Fintype.card α :=
        Fintype.card_pos_iff.mpr ⟨a⟩
      have hβ : 0 < Fintype.card β :=
        Fintype.card_pos_iff.mpr ⟨j⟩
      apply lt_min
      · exact lt_of_le_of_lt (min_le_left _ _)
          (Nat.sub_lt hα one_pos)
      · exact lt_of_le_of_lt (min_le_right _ _)
          (Nat.sub_lt hβ one_pos)
    rw [xiKernel_eq_sum_xiTerm_range _ _ hbound,
      Finset.mul_sum]
    have hN' : N = (N - 1) + 1 := by
      rw [hN]
      omega
    conv_lhs => rw [hN', Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro m' _
    congr 1
    have hfact : ((m' + 1 : ℕ) : ℝ)
          * (((m' + 1).factorial : ℕ) : ℝ)⁻¹
        = ((m'.factorial : ℕ) : ℝ)⁻¹ := by
      rw [Nat.factorial_succ]
      push_cast
      rw [mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul]
    have hcoeff : (((m' + 1 : ℕ) : ℝ)
          * (((m' + 1).factorial : ℕ) : ℝ)⁻¹)
          * (∑ f' : Fin m' → {z // z ≠ a},
              ∑ g' : Fin m' → {z // z ≠ j},
                xiTerm (fun z : {z // z ≠ a} => X z.val)
                  (fun z : {z // z ≠ j} => Y z.val) f' g')
        = ((m'.factorial : ℕ) : ℝ)⁻¹
          * ∑ f' : Fin m' → {z // z ≠ a},
              ∑ g' : Fin m' → {z // z ≠ j},
                xiTerm (fun z : {z // z ≠ a} => X z.val)
                  (fun z : {z // z ≠ j} => Y z.val) f' g' := by
      rw [hfact]
    exact hcoeff
  calc xiKernel X Y
      = ∑ m ∈ Finset.range N, (m.factorial : ℝ)⁻¹
          * ∑ f : Fin m → α, ∑ g : Fin m → β,
              xiTerm X Y f g :=
        xiKernel_eq_sum_xiTerm_range X Y (by
          rw [hN]
          exact Nat.lt_succ_self _)
    _ = ∑ m ∈ Finset.range N,
          ((∑ b, if b = a then 0
              else pairwiseCovKernel (X a) (X b)
                * ((m.factorial : ℝ)⁻¹
                  * ∑ f' : Fin m → {z // z ≠ a ∧ z ≠ b},
                      ∑ g : Fin m → β,
                        xiTerm (fun z : {z // z ≠ a ∧ z ≠ b} =>
                          X z.val) Y f' g))
            + ∑ j, pairwiseCovKernel (reflPoint (X a)) (Y j)
                * (((m : ℝ) * (m.factorial : ℝ)⁻¹)
                  * ∑ f' : Fin (m - 1) → {z // z ≠ a},
                      ∑ g' : Fin (m - 1) → {z // z ≠ j},
                        xiTerm (fun z : {z // z ≠ a} =>
                            X z.val)
                          (fun z : {z // z ≠ j} => Y z.val)
                          f' g')) := by
        apply Finset.sum_congr rfl
        intro m _
        exact hper m
    _ = (∑ m ∈ Finset.range N, ∑ b,
            if b = a then 0
            else pairwiseCovKernel (X a) (X b)
              * ((m.factorial : ℝ)⁻¹
                * ∑ f' : Fin m → {z // z ≠ a ∧ z ≠ b},
                    ∑ g : Fin m → β,
                      xiTerm (fun z : {z // z ≠ a ∧ z ≠ b} =>
                        X z.val) Y f' g))
          + ∑ m ∈ Finset.range N, ∑ j,
              pairwiseCovKernel (reflPoint (X a)) (Y j)
                * (((m : ℝ) * (m.factorial : ℝ)⁻¹)
                  * ∑ f' : Fin (m - 1) → {z // z ≠ a},
                      ∑ g' : Fin (m - 1) → {z // z ≠ j},
                        xiTerm (fun z : {z // z ≠ a} =>
                            X z.val)
                          (fun z : {z // z ≠ j} => Y z.val)
                          f' g') :=
        Finset.sum_add_distrib
    _ = (∑ b, if b = a then 0
            else pairwiseCovKernel (X a) (X b)
              * xiKernel
                  (fun z : {z // z ≠ a ∧ z ≠ b} => X z.val) Y)
          + ∑ j, pairwiseCovKernel (reflPoint (X a)) (Y j)
              * xiKernel (fun z : {z // z ≠ a} => X z.val)
                  (fun z : {z // z ≠ j} => Y z.val) := by
        rw [hInt, hCross]

/-- With no reflected points, the assembled kernel is the
plain Wick kernel. -/
theorem assembledWickKernelOver_of_isEmpty_left {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [IsEmpty α] (X : α → Fin 4 → ℝ) (Y : β → Fin 4 → ℝ) :
    assembledWickKernelOver X Y = wickKernelOver Y := by
  unfold assembledWickKernelOver
  apply wickKernelOver_congr_equiv
    { toFun := fun z => match z with
        | Sum.inl a => (IsEmpty.false a).elim
        | Sum.inr j => j
      invFun := Sum.inr
      left_inv := fun z => match z with
        | Sum.inl a => (IsEmpty.false a).elim
        | Sum.inr _ => rfl
      right_inv := fun _ => rfl }
  intro z
  cases z with
  | inl a => exact (IsEmpty.false a).elim
  | inr j => rfl

/-- With no reflected points, the Fock kernel is the plain
Wick kernel. -/
theorem xiKernel_of_isEmpty_left {α β : Type*} [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] [IsEmpty α]
    (X : α → Fin 4 → ℝ) (Y : β → Fin 4 → ℝ) :
    xiKernel X Y = wickKernelOver Y := by
  classical
  have hcard : Fintype.card α = 0 := (Fintype.card_of_isEmpty (α := α))
  rw [xiKernel_eq_sum_xiTerm_range X Y (N := 1) (by
    rw [hcard]
    simp)]
  simp only [Finset.sum_range_one, Nat.factorial_zero,
    Nat.cast_one, inv_one, one_mul, Fintype.sum_unique]
  have hXcomp : wickComplement X (default : Fin 0 → α) = 1 := by
    unfold wickComplement
    haveI : IsEmpty {z : α // z ∉ Set.range
        (default : Fin 0 → α)} :=
      ⟨fun z => (IsEmpty.false z.val).elim⟩
    exact wickKernelOver_empty _
  have hYcomp : wickComplement Y (default : Fin 0 → β)
      = wickKernelOver Y := by
    unfold wickComplement
    apply wickKernelOver_congr_equiv
      { toFun := fun z => z.val
        invFun := fun z => ⟨z, fun hmem => by
          obtain ⟨t, -⟩ := hmem
          exact t.elim0⟩
        left_inv := fun z => Subtype.ext rfl
        right_inv := fun z => rfl }
    intro z
    rfl
  rw [xiTerm_of_injective X Y
    (fun x => x.elim0) (fun x => x.elim0), hXcomp, hYcomp]
  simp

/-- The Fock kernel equals the assembled kernel, by strong
induction on the total number of points: both satisfy the
same partner recurrence. -/
theorem xiKernel_eq_assembled_aux : ∀ N : ℕ,
    ∀ {α β : Type*} [Fintype α] [DecidableEq α]
      [Fintype β] [DecidableEq β]
      (X : α → Fin 4 → ℝ) (Y : β → Fin 4 → ℝ),
      Fintype.card α + Fintype.card β = N →
      xiKernel X Y = assembledWickKernelOver X Y := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro α β _ _ _ _ X Y hN
    by_cases hα : Nonempty α
    · obtain ⟨a⟩ := hα
      rw [xiKernel_recurrence X Y a,
        assembledWickKernelOver_recurrence X Y a]
      congr 1
      · apply Finset.sum_congr rfl
        intro b _
        by_cases hba : b = a
        · rw [if_pos hba, if_pos hba]
        · rw [if_neg hba, if_neg hba]
          congr 1
          apply ih (Fintype.card {z // z ≠ a ∧ z ≠ b}
            + Fintype.card β) _ _ _ rfl
          rw [← hN, card_delete_two hba]
          have hcard : 2 ≤ Fintype.card α := by
            have h := Fintype.one_lt_card_iff.mpr
              ⟨a, b, fun h => hba h.symm⟩
            omega
          omega
      · apply Finset.sum_congr rfl
        intro j _
        congr 1
        apply ih (Fintype.card {z // z ≠ a}
          + Fintype.card {z // z ≠ j}) _ _ _ rfl
        rw [← hN, card_delete_one a, card_delete_one j]
        have hα' : 0 < Fintype.card α :=
          Fintype.card_pos_iff.mpr ⟨a⟩
        have hβ' : 0 < Fintype.card β :=
          Fintype.card_pos_iff.mpr ⟨j⟩
        omega
    · haveI : IsEmpty α := ⟨fun a => hα ⟨a⟩⟩
      rw [xiKernel_of_isEmpty_left,
        assembledWickKernelOver_of_isEmpty_left]

/-- **The algebraic Fock kernel is the assembled Gram
kernel.** -/
theorem xiKernel_eq_assembled {α β : Type*} [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : α → Fin 4 → ℝ) (Y : β → Fin 4 → ℝ) :
    xiKernel X Y = assembledWickKernelOver X Y :=
  xiKernel_eq_assembled_aux _ X Y rfl

/-- Cardinality of the complement of an injective selection. -/
theorem card_complement_range {α : Type*} [Fintype α]
    [DecidableEq α] {m : ℕ} {f : Fin m → α}
    (hf : Function.Injective f) :
    Fintype.card {z // z ∉ Set.range f}
      = Fintype.card α - m := by
  classical
  have hrange : Fintype.card {z // z ∈ Set.range f} = m := by
    have h := Fintype.card_congr
      { toFun := fun t => ⟨f t, ⟨t, rfl⟩⟩
        invFun := fun z => Classical.choose z.2
        left_inv := fun t => hf (Classical.choose_spec
          (⟨t, rfl⟩ : f t ∈ Set.range f))
        right_inv := fun z => Subtype.ext
          (Classical.choose_spec z.2) :
        Fin m ≃ {z // z ∈ Set.range f} }
    rw [Fintype.card_fin] at h
    exact h.symm
  calc Fintype.card {z // z ∉ Set.range f}
      = Fintype.card α
          - Fintype.card {z // z ∈ Set.range f} :=
        Fintype.card_subtype_compl (fun z => z ∈ Set.range f)
    _ = Fintype.card α - m := by rw [hrange]

/-- The Wick kernel of an odd number of points vanishes:
pairings do not exist. -/
theorem wickKernelOver_eq_zero_of_odd_card_aux : ∀ N : ℕ,
    ∀ {α : Type*} [Fintype α] [DecidableEq α]
      (p : α → Fin 4 → ℝ),
      Fintype.card α = N → Odd N → wickKernelOver p = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro α _ _ p hN hodd
    by_cases hα : Nonempty α
    · obtain ⟨a⟩ := hα
      rw [wickKernelOver_partner' p a]
      apply Finset.sum_eq_zero
      intro b _
      by_cases hba : b = a
      · rw [if_pos hba]
      · rw [if_neg hba]
        have hcard : 2 ≤ Fintype.card α := by
          have h := Fintype.one_lt_card_iff.mpr
            ⟨a, b, fun h => hba h.symm⟩
          omega
        have hlt : Fintype.card {z // z ≠ a ∧ z ≠ b} < N := by
          rw [card_delete_two hba, ← hN]
          omega
        have hodd' : Odd (Fintype.card {z // z ≠ a ∧ z ≠ b}) := by
          rw [card_delete_two hba, hN]
          obtain ⟨k, hk⟩ := hodd
          refine ⟨k - 1, ?_⟩
          omega
        rw [ih _ hlt _ rfl hodd']
        simp
    · haveI : IsEmpty α := ⟨fun a => hα ⟨a⟩⟩
      have hcard : Fintype.card α = 0 :=
        (Fintype.card_of_isEmpty (α := α))
      rw [hcard] at hN
      rw [← hN] at hodd
      exact absurd hodd (by decide)

/-- The Wick kernel of an odd number of points vanishes. -/
theorem wickKernelOver_eq_zero_of_odd_card {α : Type*}
    [Fintype α] [DecidableEq α] (p : α → Fin 4 → ℝ)
    (hodd : Odd (Fintype.card α)) :
    wickKernelOver p = 0 :=
  wickKernelOver_eq_zero_of_odd_card_aux _ p rfl hodd

/-- **Kill: odd total degree.** The assembled kernel of an
odd total number of points vanishes. -/
theorem assembledWickKernelOver_eq_zero_of_odd_card
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (X : α → Fin 4 → ℝ) (Y : β → Fin 4 → ℝ)
    (hodd : Odd (Fintype.card α + Fintype.card β)) :
    assembledWickKernelOver X Y = 0 := by
  classical
  rw [← xiKernel_eq_assembled]
  unfold xiKernel
  apply Finset.sum_eq_zero
  intro m _
  rw [Finset.sum_eq_zero, mul_zero]
  intro f _
  rw [Finset.sum_eq_zero]
  intro g _
  by_cases hf : Function.Injective f
  · by_cases hg : Function.Injective g
    · rw [if_pos ⟨hf, hg⟩]
      have hmα : m ≤ Fintype.card α := by
        have h := Fintype.card_le_of_injective f hf
        simpa using h
      have hmβ : m ≤ Fintype.card β := by
        have h := Fintype.card_le_of_injective g hg
        simpa using h
      have hpar : Odd (Fintype.card α - m)
          ∨ Odd (Fintype.card β - m) := by
        by_contra hcon
        push_neg at hcon
        have hevα : Even (Fintype.card α - m) :=
          Nat.not_odd_iff_even.mp hcon.1
        have hevβ : Even (Fintype.card β - m) :=
          Nat.not_odd_iff_even.mp hcon.2
        have hev : Even (Fintype.card α + Fintype.card β) := by
          have hsum := hevα.add hevβ
          have heq : (Fintype.card α - m)
                + (Fintype.card β - m) + 2 * m
              = Fintype.card α + Fintype.card β := by omega
          rw [← heq]
          exact hsum.add (even_two_mul m)
        exact Nat.not_even_iff_odd.mpr hodd hev
      rcases hpar with hpar | hpar
      · have hzero : wickComplement X f = 0 := by
          unfold wickComplement
          apply wickKernelOver_eq_zero_of_odd_card
          rw [card_complement_range hf]
          exact hpar
        rw [hzero]
        simp
      · have hzero : wickComplement Y g = 0 := by
          unfold wickComplement
          apply wickKernelOver_eq_zero_of_odd_card
          rw [card_complement_range hg]
          exact hpar
        rw [hzero]
        simp
    · rw [if_neg (fun h => hg h.2)]
  · rw [if_neg (fun h => hf h.1)]

/-- **Arbitrary-degree assembled reflection positivity.**
For any finite family of monomials of arbitrary degrees in
the ledger-331 Gaussian Wick family, with all points at
positive time, the reflected Gram form is a nonnegative real
number: it is the sum over Fock components `m` of `m !` times
the squared norm of the degree-`m` feature of the linear
combination. -/
theorem assembledWickKernelOver_gram_nonneg {ι : Type*}
    [Fintype ι] {n : ι → ℕ}
    (X : ∀ i, Fin (n i) → Fin 4 → ℝ)
    (hX : ∀ i t, 0 < X i t 0) (c : ι → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
          * ((assembledWickKernelOver (X i) (X j) : ℝ) : ℂ))
        = (r : ℂ) := by
  classical
  set M : ℕ := Finset.univ.sup n + 1 with hM
  have hcast : ∀ i j,
      ((assembledWickKernelOver (X i) (X j) : ℝ) : ℂ)
        = ∑ m ∈ Finset.range M, (m.factorial : ℂ)
            * ∫ a : Fin m → Fin 3 → ℝ,
                (starRingEnd ℂ) (xiFeature (X i) m a)
                  * xiFeature (X j) m a := by
    intro i j
    rw [← xiKernel_eq_assembled,
      xiKernel_eq_sum_inner (X i) (X j) (hX i) (hX j)]
    apply Finset.sum_subset
    · apply Finset.range_subset_range.mpr
      rw [hM, Fintype.card_fin, Fintype.card_fin]
      have hi : n i ≤ Finset.univ.sup n :=
        Finset.le_sup (Finset.mem_univ i)
      omega
    · intro m _ hmnot
      rw [Finset.mem_range, Fintype.card_fin,
        Fintype.card_fin] at hmnot
      have hmmin : min (n i) (n j) < m := by
        by_contra h
        apply hmnot
        omega
      by_cases hi : n i < m
      · have hfeat : xiFeature (X i) m = fun _ => 0 := by
          funext a
          apply xiFeature_eq_zero_of_card_lt
          rw [Fintype.card_fin]
          exact hi
        simp [hfeat]
      · have hj : n j < m := by
          rcases min_choice (n i) (n j) with h | h <;> omega
        have hfeat : xiFeature (X j) m = fun _ => 0 := by
          funext a
          apply xiFeature_eq_zero_of_card_lt
          rw [Fintype.card_fin]
          exact hj
        simp [hfeat]
  have hgram_m : ∀ m : ℕ,
      (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
          * ((m.factorial : ℂ)
            * ∫ a : Fin m → Fin 3 → ℝ,
                (starRingEnd ℂ) (xiFeature (X i) m a)
                  * xiFeature (X j) m a))
        = (m.factorial : ℂ)
          * ∫ a : Fin m → Fin 3 → ℝ,
              ((‖∑ i, c i * xiFeature (X i) m a‖ ^ 2 : ℝ) : ℂ) := by
    intro m
    have hexpand :
        (∫ a : Fin m → Fin 3 → ℝ,
            (starRingEnd ℂ) (∑ i, c i * xiFeature (X i) m a)
              * ∑ j, c j * xiFeature (X j) m a)
          = ∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
              * ∫ a : Fin m → Fin 3 → ℝ,
                  (starRingEnd ℂ) (xiFeature (X i) m a)
                    * xiFeature (X j) m a := by
      calc (∫ a : Fin m → Fin 3 → ℝ,
              (starRingEnd ℂ) (∑ i, c i * xiFeature (X i) m a)
                * ∑ j, c j * xiFeature (X j) m a)
          = ∫ a : Fin m → Fin 3 → ℝ, ∑ i, ∑ j,
              (starRingEnd ℂ) (c i) * c j
                * ((starRingEnd ℂ) (xiFeature (X i) m a)
                  * xiFeature (X j) m a) := by
            apply integral_congr_ae
            filter_upwards with a
            rw [map_sum, Finset.sum_mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            rw [map_mul]
            ring
        _ = ∑ i, ∑ j, ∫ a : Fin m → Fin 3 → ℝ,
              (starRingEnd ℂ) (c i) * c j
                * ((starRingEnd ℂ) (xiFeature (X i) m a)
                  * xiFeature (X j) m a) := by
            rw [integral_finsetSum _ (fun i _ =>
              integrable_finsetSum _ fun j _ =>
                (integrable_conj_xiFeature_mul
                  (X i) (X j) m).const_mul _)]
            apply Finset.sum_congr rfl
            intro i _
            rw [integral_finsetSum _ (fun j _ =>
              (integrable_conj_xiFeature_mul
                (X i) (X j) m).const_mul _)]
        _ = ∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
              * ∫ a : Fin m → Fin 3 → ℝ,
                  (starRingEnd ℂ) (xiFeature (X i) m a)
                    * xiFeature (X j) m a := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            exact integral_const_mul _ _
    have hnorm :
        (∫ a : Fin m → Fin 3 → ℝ,
            ((‖∑ i, c i * xiFeature (X i) m a‖ ^ 2 : ℝ) : ℂ))
          = ∫ a : Fin m → Fin 3 → ℝ,
              (starRingEnd ℂ) (∑ i, c i * xiFeature (X i) m a)
                * ∑ j, c j * xiFeature (X j) m a := by
      apply integral_congr_ae
      filter_upwards with a
      rw [Complex.ofReal_pow]
      exact (Complex.conj_mul' _).symm
    rw [hnorm, hexpand, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  refine ⟨∑ m ∈ Finset.range M, (m.factorial : ℝ)
      * ∫ a : Fin m → Fin 3 → ℝ,
          ‖∑ i, c i * xiFeature (X i) m a‖ ^ 2,
    Finset.sum_nonneg fun m _ => mul_nonneg
      (Nat.cast_nonneg _)
      (integral_nonneg fun a =>
        pow_nonneg (norm_nonneg _) _), ?_⟩
  calc (∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j
          * ((assembledWickKernelOver (X i) (X j) : ℝ) : ℂ))
      = ∑ i, ∑ j, ∑ m ∈ Finset.range M,
          (starRingEnd ℂ) (c i) * c j
            * ((m.factorial : ℂ)
              * ∫ a : Fin m → Fin 3 → ℝ,
                  (starRingEnd ℂ) (xiFeature (X i) m a)
                    * xiFeature (X j) m a) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hcast i j, Finset.mul_sum]
    _ = ∑ i, ∑ m ∈ Finset.range M, ∑ j,
          (starRingEnd ℂ) (c i) * c j
            * ((m.factorial : ℂ)
              * ∫ a : Fin m → Fin 3 → ℝ,
                  (starRingEnd ℂ) (xiFeature (X i) m a)
                    * xiFeature (X j) m a) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
    _ = ∑ m ∈ Finset.range M, ∑ i, ∑ j,
          (starRingEnd ℂ) (c i) * c j
            * ((m.factorial : ℂ)
              * ∫ a : Fin m → Fin 3 → ℝ,
                  (starRingEnd ℂ) (xiFeature (X i) m a)
                    * xiFeature (X j) m a) :=
        Finset.sum_comm
    _ = ∑ m ∈ Finset.range M, (m.factorial : ℂ)
          * ∫ a : Fin m → Fin 3 → ℝ,
              ((‖∑ i, c i * xiFeature (X i) m a‖ ^ 2 : ℝ) : ℂ) := by
        apply Finset.sum_congr rfl
        intro m _
        exact hgram_m m
    _ = ((∑ m ∈ Finset.range M, (m.factorial : ℝ)
          * ∫ a : Fin m → Fin 3 → ℝ,
              ‖∑ i, c i * xiFeature (X i) m a‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        apply Finset.sum_congr rfl
        intro m _
        congr 1
        simp only [← Complex.ofReal_pow]
        exact integral_ofReal

/-- A single monomial of arbitrary degree has nonnegative
assembled self-kernel. -/
theorem assembledWickKernelOver_self_nonneg {n : ℕ}
    (X : Fin n → Fin 4 → ℝ) (hX : ∀ t, 0 < X t 0) :
    0 ≤ assembledWickKernelOver X X := by
  obtain ⟨r, hr, hgram⟩ :=
    assembledWickKernelOver_gram_nonneg
      (ι := Fin 1) (n := fun _ => n) (fun _ => X)
      (fun _ t => hX t) (fun _ => 1)
  simp only [Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, map_one, one_mul] at hgram
  have h : assembledWickKernelOver X X = r := by
    exact_mod_cast hgram
  rw [h]
  exact hr

end ThetLogos
