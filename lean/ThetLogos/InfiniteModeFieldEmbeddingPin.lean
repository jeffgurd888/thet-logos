import Mathlib.Tactic
import ThetLogos.FiniteFieldPin
import ThetLogos.FermionicLimit

/-!
# ThetLogos.InfiniteModeFieldEmbeddingPin — Rung 3a Brick 1

Zero order 2026-12-12, per `scope-continuum-rung3-2026-12-12.md`
Brick 3a-1: mode-family embedding compatibility of the finite-mode
field `ψ(v) = a†(v) + a(v)` (Rung 1, `FiniteFieldPin`) under the
existing Fock tower embeddings `fockEmb (h : d ≤ e)`
(`FermionicLimit`, cited — never re-proved).

**Face, exactly:** for `d ≤ e`, embedding then applying `ψ` at the
larger seat with the zero-padded smearing vector equals applying
`ψ` at the smaller seat then embedding. The padding and the mode
identification `Fin.castLE h` are forced by the tower seat data
(the same identification `fermConfigEmb` already uses), not chosen:
K-CONT-EMBED does not fire. CAR at each seat is Rung 1 cited.

**Fences:** infinite-mode limit leg only. NOT a continuum
distribution, NOT QFT, NOT Dirac. MT-CONT-1 (forced refinement
family) is NOT discharged by this brick — the tower is the
existing seat family, its forcedness is a separate question.
MT-CONT-2 scaling and MT-CONT-3 uniform control remain open.

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0.**
-/

namespace ThetLogos

variable {d e : ℕ} (h : d ≤ e)

/-- **Zero-padded smearing vector** (declaration 1, definition):
extend `v : Fin d → ℂ` to `Fin e` by zero on the new modes.
Forced by the tower identification; no chosen constants. -/
def padVec (_h : d ≤ e) (v : Fin d → ℂ) : Fin e → ℂ :=
  fun j => if hj : j.val < d then v ⟨j.val, hj⟩ else 0

/-- **Padding restricts to the original vector** (declaration 2):
on embedded modes `Fin.castLE h i`, `padVec h v` is `v`. -/
theorem padVec_castLE (v : Fin d → ℂ) (i : Fin d) :
    padVec h v (Fin.castLE h i) = v i := by
  simp [padVec, i.isLt]

/-- **Padding vanishes off the embedded modes** (declaration 3):
a mode of the larger seat not in the image of `Fin.castLE h`
carries coefficient zero. -/
theorem padVec_eq_zero_of_not_mem (v : Fin d → ℂ) (j : Fin e)
    (hj : j ∉ Finset.image (Fin.castLE h) Finset.univ) :
    padVec h v j = 0 := by
  by_cases hjd : j.val < d
  · exfalso
    apply hj
    exact Finset.mem_image.mpr
      ⟨⟨j.val, hjd⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · simp [padVec, hjd]

/-- **Koszul sign is embedding-invariant** (declaration 4):
`sgn` at the larger seat on the embedded configuration equals
`sgn` at the smaller seat — the order-preserving identification
preserves the count of occupied modes below `i`. -/
theorem sgn_emb (i : Fin d) (S : Finset (Fin d)) :
    sgn e (Fin.castLE h i) (fermConfigEmb h S) = sgn d i S := by
  unfold sgn
  congr 1
  have hfilter :
      (fermConfigEmb h S).filter (fun j => j < Fin.castLE h i)
        = (S.filter (fun j => j < i)).map (Fin.castLEEmb h) := by
    ext j
    simp only [fermConfigEmb_apply, Finset.mem_filter, Finset.mem_map,
      Fin.castLEEmb_apply]
    constructor
    · rintro ⟨⟨k, hkS, rfl⟩, hklt⟩
      exact ⟨k, ⟨hkS, hklt⟩, rfl⟩
    · rintro ⟨k, ⟨hkS, hklt⟩, rfl⟩
      exact ⟨⟨k, hkS, rfl⟩, hklt⟩
  rw [hfilter, Finset.card_map]

/-- **Creator intertwining** (declaration 5):
`fockEmb h ∘ adag d i = adag e (castLE h i) ∘ fockEmb h`,
checked on the occupation basis (sign invariance cited above,
basis action of `adag` cited from `FermionicFock`). -/
theorem adag_emb (i : Fin d) (x : FermionicFock d) :
    fockEmb h (adag d i x)
      = adag e (Fin.castLE h i) (fockEmb h x) := by
  have key : ∀ S : Finset (Fin d),
      fockEmb h (adag d i (fockBasis d S))
        = adag e (Fin.castLE h i) (fockEmb h (fockBasis d S)) := by
    intro S
    rw [adag_basis, fockEmb_basis, adag_basis]
    by_cases hiS : i ∈ S
    · have hmem : Fin.castLE h i ∈ fermConfigEmb h S := by
        simp [fermConfigEmb_apply, hiS]
      rw [ite_eq_left hiS, ite_eq_left hmem]
      simp
    · have hmem : Fin.castLE h i ∉ fermConfigEmb h S := by
        simp [fermConfigEmb_apply, hiS]
      rw [ite_eq_right hiS, ite_eq_right hmem, sgn_emb h i S]
      rw [map_smul, fockEmb_basis]
      congr 2
      simp [fermConfigEmb_apply]
  have hspan := fermHilbertBasis_span d
  have hEq : (fockEmb h).toLinearMap.comp (adag d i)
      = (adag e (Fin.castLE h i)).comp (fockEmb h).toLinearMap := by
    apply LinearMap.ext_on (s := Set.range ⇑(fermHilbertBasis d))
    · rw [hspan]
    · rintro y ⟨S, rfl⟩
      rw [fermHilbertBasis_coe]
      exact key S
  exact LinearMap.congr_fun hEq x

/-- **Annihilator intertwining** (declaration 6):
`fockEmb h ∘ ann d i = ann e (castLE h i) ∘ fockEmb h`,
same basis route as the creator. -/
theorem ann_emb (i : Fin d) (x : FermionicFock d) :
    fockEmb h (ann d i x)
      = ann e (Fin.castLE h i) (fockEmb h x) := by
  have key : ∀ S : Finset (Fin d),
      fockEmb h (ann d i (fockBasis d S))
        = ann e (Fin.castLE h i) (fockEmb h (fockBasis d S)) := by
    intro S
    rw [ann_basis, fockEmb_basis, ann_basis]
    by_cases hiS : i ∈ S
    · have hmem : Fin.castLE h i ∈ fermConfigEmb h S := by
        simp [fermConfigEmb_apply, hiS]
      rw [ite_eq_right (not_not.mpr hiS), ite_eq_right (not_not.mpr hmem),
        sgn_emb h i S, map_smul, fockEmb_basis]
      congr 2
      simp [fermConfigEmb_apply]
    · have hmem : Fin.castLE h i ∉ fermConfigEmb h S := by
        simp [fermConfigEmb_apply, hiS]
      rw [ite_eq_left hiS, ite_eq_left hmem]
      simp
  have hspan := fermHilbertBasis_span d
  have hEq : (fockEmb h).toLinearMap.comp (ann d i)
      = (ann e (Fin.castLE h i)).comp (fockEmb h).toLinearMap := by
    apply LinearMap.ext_on (s := Set.range ⇑(fermHilbertBasis d))
    · rw [hspan]
    · rintro y ⟨S, rfl⟩
      rw [fermHilbertBasis_coe]
      exact key S
  exact LinearMap.congr_fun hEq x

/-- **Field embedding compatibility — Brick 3a-1 headline**
(declaration 7): for `d ≤ e`,
`fockEmb h (ψ_d(v) x) = ψ_e(padVec h v) (fockEmb h x)`.
The finite-mode field is compatible across the tower with the
forced zero-padding; no chosen identification (K-CONT-EMBED
clear). Infinite-mode leg only — NOT continuum, NOT QFT. -/
theorem finiteField_emb (v : Fin d → ℂ) (x : FermionicFock d) :
    fockEmb h (finiteField v x)
      = finiteField (padVec h v) (fockEmb h x) := by
  unfold finiteField
  simp only [LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, map_add, map_sum, map_smul]
  have hsum : ∀ (c : Fin d → ℂ) (A : ∀ (n : ℕ), Fin n → Module.End ℂ (FermionicFock n))
      (hA : ∀ i : Fin d, fockEmb h (A d i x) = A e (Fin.castLE h i) (fockEmb h x)),
      (∑ i, c i • fockEmb h (A d i x))
        = ∑ j, padVec h c j • A e j (fockEmb h x) := by
    intro c A hA
    rw [← Finset.sum_subset
      (Finset.subset_univ (Finset.image (Fin.castLE h) Finset.univ))
      (fun j _ hj => by rw [padVec_eq_zero_of_not_mem h c j hj,
        zero_smul])]
    rw [Finset.sum_image (fun i _ k _ hik =>
      Fin.castLE_injective h hik)]
    apply Finset.sum_congr rfl
    intro i _
    rw [padVec_castLE h c i, hA i]
  rw [hsum v (fun n => adag n) (fun i => adag_emb h i x),
    hsum (fun i => (starRingEnd ℂ) (v i)) (fun n => ann n)
      (fun i => ann_emb h i x)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val < d
  · simp [padVec, hj]
  · simp [padVec, hj]

/-- **Ceiling card for Brick 3a-1** (declaration 8, definition, no
theorem): ψ embedding compatibility across the finite tower
banked; MT-CONT-1 forcedness, MT-CONT-2 scaling, MT-CONT-3
uniform control all still open; Rung 3b parked. NO CLAIM;
dials 1/4, move 0. -/
def InfiniteModeFieldEmbeddingCeiling : Prop := True

end ThetLogos
