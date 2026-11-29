import ThetLogos.BridgeCompletion
import ThetLogos.VortexAdjointPin
import ThetLogos.GravityShadowPin

/-!
# ShadowHelmholtzCompletion — P-B: the Helmholtz verdict on the weld

Lane: P-B of the Next-Level Predictions board (Zero's commission
2026-11-26, board fired on his "open the lanes"). Working module
name only — final naming is Zero's hand.

TIER: T5 design study made finite. NO CLAIM. Dial-ineligible: Dial 2
(derived gravity object) stays 0 under EVERY outcome of this lane,
including total success. No gravity object, no `G`, no continuum
field is constructed or fed by anything below.

## The gap this lane closes or kills

`ShadowRingWeldPin` (lane grade, commit 8257722, tree
thet-logos-shadow1) proved the weld in the connection dialect —
potential sector ring-blind, ring data factoring through the
fundamental-cycle holonomy table — and stated its gap on its own
face, verbatim in substance: the full real-valued Helmholtz form of
the weld, "an edge field's shadow data modulo its gradient part
equals its circulation data, with the orthogonality of the two
parts as a theorem," was NOT proved there, because its
orthogonality half (V-1, `VortexAdjointPin`) did not exist in that
tree. Since T11, V-1 and S-4 (`GravityShadowPin`) are in the main
tree. This lane, cut from main HEAD d62fd28b (post-T11), forces the
verdict: the form closes here, or **K-SHADOW-RING** fires at full
rank with the obstruction named. The weld's five lane-grade
theorems stand as proved in their tree and are NOT re-proved here;
this lane is the Helmholtz completion only.

## THE FULL FORM, pinned precisely (the statement under verdict)

At a general finite seat — `V` a `Fintype` with `DecidableEq`, any
face family `bd : F → GraphFace V` — for every ANTISYMMETRIC edge
field `X : V → V → ℝ` (a current: `X j i = - X i j`):

1. **The split.** There exist a potential `φ : V → ℝ` and an edge
   field `Z` with `X = dropVec φ + Z`, `Z` antisymmetric and
   divergence-free — the gradient (potential) part and the
   circulation part. (S-3's `gravShadowHelmholtz` is this split at
   the single `Fin 3` seat in Ohm-flow dress; here it is proved at
   every finite seat in drop dress, via the unit conductance.)
2. **Orthogonality.** `vortexPairing (dropVec φ) Z = 0` — V-1's
   finite 90° (`vortexOrthogonal`), so the decomposition is an
   orthogonal direct sum in the edge pairing.
3. **Uniqueness of the parts as fields.** Any two such splits have
   equal gradient fields and equal circulation parts (the potential
   itself is unique only up to constants — S-4's kernel fact,
   inherited, not re-proved).
4. **The weld reading.** For every face `f`, the circulation data
   of `X` equals the circulation data of its circulation part:
   `vortexComponent bd f X = vortexComponent bd f Z` — an edge
   field's shadow data modulo its gradient part IS its circulation
   data, because the gradient part's circulation vanishes for every
   potential (S-4 universality, in-tree as
   `BridgeCompletion.circulation_eq_zero`).

**The domain is stated honestly, as the main-tree record states
it.** The split is for antisymmetric fields — the seat's currents —
because `diverge` gathers transposed entries: an antisymmetric
field's total divergence vanishes (the Poisson hypothesis), and a
general field's need not. This is not a hidden restriction: Brick 2
proves the companion obstruction — ANY decomposition of ANY edge
field as a drop field plus a divergence-free field forces the
field's total divergence to vanish — so the antisymmetric class is
exactly where a Helmholtz form in this dialect can live, and the
obstruction outside it is named as a theorem, not a shrug.

## Fences

- No gravity object, no `G`, no Einstein slot, no continuum limit.
- The corrected pairing only; the naive adjoint pairing is false
  under this tree's conventions and is never stated.
- K-SHADOW-RING stays armed against the Ring Residue hypothesis
  exactly as pre-registered (one potential-sector quantity that
  distinguishes two configurations with identical ring data kills
  it); this lane's verdict is on the Helmholtz form above.
- Dial 2 stays 0; this is fence/bookkeeping about the shadow,
  not an object.
-/

namespace ThetLogos

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Registration — the unit conductance seat

The split at a general seat runs the seat's Poisson theory at the
unit conductance: `1` off the diagonal, `0` on it — the conductance
under which the Ohm flow of a potential IS its drop field, so S-3's
split reads in drop dress at every finite seat. -/

/-- The unit conductance on a finite seat: `0` on the diagonal,
`1` off it — the complete graph's conductance, generalizing the
`Fin 3` exhibit seat's `gravShadowWeight` to every finite type. -/
def helmUnitWeight : V → V → ℝ := fun i j => if i = j then 0 else 1

/-- The unit conductance is symmetric. -/
theorem helmUnitWeight_symm : ∀ i j : V, helmUnitWeight i j
    = helmUnitWeight j i := by
  intro i j
  by_cases h : i = j
  · simp [helmUnitWeight, h]
  · simp [helmUnitWeight, h, Ne.symm h]

/-- The unit conductance is nonnegative. -/
theorem helmUnitWeight_nonneg : ∀ i j : V, 0 ≤ helmUnitWeight i j := by
  intro i j
  by_cases h : i = j <;> simp [helmUnitWeight, h]

/-- The unit conductance is strictly positive off the diagonal. -/
theorem helmUnitWeight_pos : ∀ i j : V, i ≠ j → 0 < helmUnitWeight i j := by
  intro i j h
  simp [helmUnitWeight, h]

/-- At the unit conductance, the Ohm flow of a potential is its
drop field on the nose: off the diagonal the conductance is `1`,
and on the diagonal both sides vanish. This is the dress-change
that carries S-3's Ohm-flow split into the drop dress V-1's
orthogonality is stated in. -/
theorem flowVec_helmUnitWeight (φ : V → ℝ) :
    flowVec helmUnitWeight φ = dropVec φ := by
  funext i j
  by_cases h : i = j
  · subst h
    simp [flowVec, ohm, dropVec, helmUnitWeight]
  · simp [flowVec, ohm, dropVec, helmUnitWeight, h]

/-! ## Brick 1 — the split at a general seat

S-3's argument, generalized: an antisymmetric field's total
divergence vanishes (interior cancellation read at the whole
seat), so the census Poisson existence theorem at the unit
conductance hands back a potential whose Laplacian is the field's
divergence; the remainder is antisymmetric and divergence-free by
construction. Proved here at every finite seat, in drop dress. -/

/-- **The finite Helmholtz split at a general seat (drop dress).**
Every antisymmetric edge field — every current — at every finite
seat decomposes as the drop field of a potential (the gradient
part) plus an antisymmetric divergence-free remainder (the
circulation part). The `Fin 3` seat form is S-3's
`gravShadowHelmholtz`; the proof is that brick's argument with the
unit conductance in place of the exhibit seat's weights, and the
dress changed by `flowVec_helmUnitWeight`. -/
theorem helmholtz_split_drop (X : V → V → ℝ)
    (hX : ∀ i j, X j i = - X i j) :
    ∃ φ : V → ℝ, ∃ Z : V → V → ℝ,
      (∀ i j, Z j i = - Z i j) ∧ (∀ i, diverge Z i = 0) ∧
      X = dropVec φ + Z := by
  have hsum : ∑ i, diverge X i = 0 := by
    have htot : (∑ i, diverge X i) = ∑ i, ∑ j, X j i :=
      Finset.sum_congr rfl fun i _ => diverge_apply X i
    have hswap : (∑ i, ∑ j, X j i) = ∑ i, ∑ j, X i j := Finset.sum_comm
    have hneg : (∑ i, ∑ j, X i j) = -∑ i, ∑ j, X j i := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      exact hX j i
    linarith
  obtain ⟨φ, hφ⟩ := exists_potential_of_sum_eq_zero helmUnitWeight
    helmUnitWeight_symm helmUnitWeight_nonneg helmUnitWeight_pos
    (diverge X) hsum
  refine ⟨φ, X - flowVec helmUnitWeight φ, ?_, ?_, ?_⟩
  · intro i j
    have hflow : flowVec helmUnitWeight φ j i
        = - flowVec helmUnitWeight φ i j :=
      flowVec_antisymm helmUnitWeight helmUnitWeight_symm φ j i
    simp only [Pi.sub_apply]
    rw [hX i j, hflow]
    ring
  · intro i
    have hdiv : diverge (X - flowVec helmUnitWeight φ) i
        = diverge X i - diverge (flowVec helmUnitWeight φ) i := by
      rw [diverge_apply, diverge_apply, diverge_apply,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp only [Pi.sub_apply]
    rw [hdiv,
      ← congrFun (laplacianOp_eq_diverge_flow helmUnitWeight
        helmUnitWeight_symm φ) i,
      ← congrFun hφ i]
    exact sub_self _
  · rw [flowVec_helmUnitWeight]
    ext i j
    simp only [Pi.add_apply, Pi.sub_apply]
    abel

/-! ## Brick 2 — uniqueness of the parts, and the obstruction

Orthogonality (V-1) makes the split an orthogonal direct sum:
the difference of two circulation parts is simultaneously a drop
field and a circulation part, hence orthogonal to itself, hence
zero. And the domain fence is proved, not asserted: any
drop-plus-divergence-free decomposition of any field forces the
field's total divergence to vanish. -/

/-- The edge pairing is positive definite: a field paired with
itself vanishes only if the field is zero — the pairing is a sum
of squares, and a sum of nonnegative terms vanishes only term by
term. -/
theorem helmholtz_pairing_self_eq_zero (X : V → V → ℝ)
    (h : vortexPairing X X = 0) : X = 0 := by
  have hsum : (∑ i, ∑ j, X i j * X i j) = 0 := h
  have hi : ∀ i, (∑ j, X i j * X i j) = 0 := by
    intro i
    refine (Finset.sum_eq_zero_iff_of_nonneg ?_).mp hsum i
      (Finset.mem_univ i)
    intro k _
    exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
  funext i j
  have hij : X i j * X i j = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonneg ?_).mp (hi i) j
      (Finset.mem_univ j)
    intro k _
    exact mul_self_nonneg _
  have h2 : (X i j) ^ 2 = 0 := by
    rw [pow_two]
    exact hij
  simp only [Pi.zero_apply]
  exact sq_eq_zero_iff.mp h2

/-- **Uniqueness of the Helmholtz parts as fields.** Two splits
of the same field — a drop field plus an antisymmetric
divergence-free remainder — have the SAME gradient field and the
SAME circulation part: the difference of the two remainders is
antisymmetric and divergence-free and equals the difference of
the two drop fields, so by V-1's orthogonality it is orthogonal
to itself, and by positive-definiteness it is zero. (The
potential itself is unique only up to constants — S-4's kernel
fact — which is why the statement is about the drop FIELD.) -/
theorem helmholtz_unique_fields (X : V → V → ℝ)
    (φ₁ φ₂ : V → ℝ) (Z₁ Z₂ : V → V → ℝ)
    (hZ₁ : ∀ i j, Z₁ j i = - Z₁ i j) (hZ₂ : ∀ i j, Z₂ j i = - Z₂ i j)
    (hd₁ : ∀ i, diverge Z₁ i = 0) (hd₂ : ∀ i, diverge Z₂ i = 0)
    (h₁ : X = dropVec φ₁ + Z₁) (h₂ : X = dropVec φ₂ + Z₂) :
    dropVec φ₁ = dropVec φ₂ ∧ Z₁ = Z₂ := by
  have hWanti : ∀ i j, (Z₂ - Z₁) j i = - (Z₂ - Z₁) i j := by
    intro i j
    simp only [Pi.sub_apply]
    rw [hZ₂ i j, hZ₁ i j]
    ring
  have hWdiv : ∀ i, diverge (Z₂ - Z₁) i = 0 := by
    intro i
    have hdiv : diverge (Z₂ - Z₁) i
        = diverge Z₂ i - diverge Z₁ i := by
      rw [diverge_apply, diverge_apply, diverge_apply,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp only [Pi.sub_apply]
    rw [hdiv, hd₂ i, hd₁ i, sub_self]
  have hdrop : dropVec (φ₁ - φ₂) = Z₂ - Z₁ := by
    funext i j
    have e₁ := congrFun (congrFun h₁ i) j
    have e₂ := congrFun (congrFun h₂ i) j
    simp only [Pi.add_apply, Pi.sub_apply, dropVec_apply] at e₁ e₂ ⊢
    linarith
  have hortho : vortexPairing (dropVec (φ₁ - φ₂)) (Z₂ - Z₁) = 0 :=
    vortexOrthogonal _ _ hWanti hWdiv
  rw [hdrop] at hortho
  have hW : Z₂ - Z₁ = 0 := helmholtz_pairing_self_eq_zero _ hortho
  have hZ : Z₁ = Z₂ := by
    funext i j
    have hij := congrFun (congrFun hW i) j
    simp only [Pi.sub_apply, Pi.zero_apply] at hij
    linarith
  refine ⟨?_, hZ⟩
  funext i j
  have e₁ := congrFun (congrFun h₁ i) j
  have e₂ := congrFun (congrFun h₂ i) j
  have ez := congrFun (congrFun hZ i) j
  simp only [Pi.add_apply] at e₁ e₂
  linarith

/-- **The obstruction outside the currents.** If ANY edge field
decomposes as a drop field plus a divergence-free field, then
its total divergence vanishes. A field with nonzero total
divergence therefore admits no Helmholtz split in this dialect
at all: the antisymmetric hypothesis of `helmholtz_split_drop`
marks the exact boundary of the form, not a convenience. -/
theorem helmholtz_split_obstruction (X : V → V → ℝ) (φ : V → ℝ)
    (Z : V → V → ℝ) (hdZ : ∀ i, diverge Z i = 0)
    (h : X = dropVec φ + Z) : ∑ i, diverge X i = 0 := by
  have h1 : ∀ i, diverge X i
      = diverge (dropVec φ) i + diverge Z i := by
    intro i
    rw [h, diverge_apply, diverge_apply, diverge_apply,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply]
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib]
  have hZ : ∑ i, diverge Z i = 0 :=
    Finset.sum_eq_zero fun i _ => hdZ i
  have hφ : ∑ i, diverge (dropVec φ) i = 0 := by
    have htot : (∑ i, diverge (dropVec φ) i)
        = ∑ i, ∑ j, dropVec φ j i :=
      Finset.sum_congr rfl fun i _ => diverge_apply (dropVec φ) i
    have hswap : (∑ i, ∑ j, dropVec φ j i)
        = ∑ i, ∑ j, dropVec φ i j := Finset.sum_comm
    have hneg : (∑ i, ∑ j, dropVec φ i j)
        = -∑ i, ∑ j, dropVec φ j i := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      exact dropVec_antisymm φ i j
    linarith
  rw [hφ, hZ, add_zero]

/-! ## Brick 3 — the weld reading and the headline

The gradient part is circulation-invisible at every face (the
telescope, in the edge-field dialect), circulation is additive
over the split, and so a field's circulation data is exactly its
circulation part's data. Assembled with Bricks 1–2, this is the
full real-valued Helmholtz form the weld's face left unproved. -/

/-- A drop field has zero vortex component at every face: the
potential drops telescope around the closed boundary loop. The
edge-field form of S-4 universality (`circulation_eq_zero`),
read through `vortexComponent`. -/
theorem vortexComponent_dropVec {F : Type*} (bd : F → GraphFace V)
    (f : F) (φ : V → ℝ) : vortexComponent bd f (dropVec φ) = 0 := by
  unfold vortexComponent edgeCirculation
  simp only [dropVec_apply]
  ring

/-- **Circulation data modulo the gradient part.** If `X` splits
as a drop field plus a remainder `Z`, then at every face the
circulation data of `X` equals the circulation data of `Z`:
modulo its gradient part, an edge field's shadow data is its
circulation data. -/
theorem helmholtz_circulation_eq {F : Type*} (bd : F → GraphFace V)
    (X Z : V → V → ℝ) (φ : V → ℝ) (h : X = dropVec φ + Z) (f : F) :
    vortexComponent bd f X = vortexComponent bd f Z := by
  have hadd : vortexComponent bd f (dropVec φ + Z)
      = vortexComponent bd f (dropVec φ)
        + vortexComponent bd f Z := by
    unfold vortexComponent edgeCirculation
    simp only [Pi.add_apply]
    ring
  rw [h, hadd, vortexComponent_dropVec bd f φ, zero_add]

/-- **THE FULL REAL-VALUED HELMHOLTZ FORM OF THE WELD.** At a
general finite seat with any face family, every antisymmetric
edge field `X` admits a decomposition `X = dropVec φ + Z` with
`Z` antisymmetric and divergence-free, such that:

- the two parts are ORTHOGONAL in the edge pairing
  (`vortexPairing (dropVec φ) Z = 0` — V-1's finite 90°, the
  clause the weld's lane could not reach);
- at every face, `X`'s circulation data equals `Z`'s — the
  field's shadow data modulo its gradient part is its
  circulation data;
- the decomposition is UNIQUE at the level of fields: any other
  such split has the same drop field and the same circulation
  part.

This is exactly the statement `ShadowRingWeldPin`'s header left
unproved for want of V-1 in its tree, now assembled from V-1
(`vortexOrthogonal`), S-3's split argument generalized to every
finite seat (Brick 1), and S-4 universality (`circulation_eq_zero`
via `vortexComponent_dropVec`). Assembled here; the weld's
connection-dialect theorems are cited by the weld itself and are
not re-proved. -/
theorem helmholtz_full_form {F : Type*} (bd : F → GraphFace V)
    (X : V → V → ℝ) (hX : ∀ i j, X j i = - X i j) :
    ∃ φ : V → ℝ, ∃ Z : V → V → ℝ,
      (∀ i j, Z j i = - Z i j) ∧ (∀ i, diverge Z i = 0) ∧
      X = dropVec φ + Z ∧ vortexPairing (dropVec φ) Z = 0 ∧
      (∀ f, vortexComponent bd f X = vortexComponent bd f Z) ∧
      (∀ φ' : V → ℝ, ∀ Z' : V → V → ℝ,
        (∀ i j, Z' j i = - Z' i j) → (∀ i, diverge Z' i = 0) →
        X = dropVec φ' + Z' → dropVec φ' = dropVec φ ∧ Z' = Z) := by
  obtain ⟨φ, Z, hZ, hdZ, hsplit⟩ := helmholtz_split_drop X hX
  refine ⟨φ, Z, hZ, hdZ, hsplit, vortexOrthogonal φ Z hZ hdZ,
    fun f => helmholtz_circulation_eq bd X Z φ hsplit f, ?_⟩
  intro φ' Z' hZ' hdZ' h'
  have huniq := helmholtz_unique_fields X φ φ' Z Z' hZ hZ' hdZ hdZ'
    hsplit h'
  exact ⟨huniq.1.symm, huniq.2.symm⟩

/-! ## VERDICT (P-B, recorded at landing)

**The full real-valued Helmholtz form of the weld CLOSES
in-tree.** `helmholtz_full_form` is proved above at a general
finite seat: split, orthogonality, field-level uniqueness, and
the circulation-modulo-gradient reading, assembled from V-1 and
S-4 now that T11 has landed them in the main tree. The scope's
prediction for P-B is confirmed at lane grade.

**K-SHADOW-RING does NOT fire on this verdict.** The kill was
armed against the Ring Residue hypothesis — one potential-sector
quantity distinguishing two configurations with identical ring
data — and nothing here touches that hypothesis either way; the
Helmholtz form is its edge-field half, and its closing removes
the weld's stated gap, no more. The kill stays on the record as
pre-registered, available against any future potential-sector
distinguisher.

**The domain boundary is part of the verdict, proved, not
elided:** the form holds for antisymmetric edge fields (the
seat's currents), and `helmholtz_split_obstruction` proves no
wider form exists in this dialect — a general field with nonzero
total divergence admits no drop-plus-divergence-free split at
all. The weld's gap statement said "an edge field"; the
main-tree record (S-3's face, V-1's hypotheses) always carried
the antisymmetric reading, and this lane closes the form in
exactly that reading, with the boundary named as a theorem.

NO CLAIM beyond these finite statements. No gravity object, no
`G`, no continuum limit. Dial 2 stays 0. Lane grade only —
integration is the parent's ceremony, not this lane's. -/

end ThetLogos
