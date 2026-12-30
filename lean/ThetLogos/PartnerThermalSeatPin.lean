import Mathlib.Tactic
import ThetLogos.PartnerThermal
import ThetLogos.ThermalAcousticPin
import ThetLogos.GibbsSpan

/-!
# PartnerThermalSeatPin — TAB-1, the Partner thermal seat:
# the residue pin (candidate ledger 516)

**TAB-1 of the thermal–acoustic bridge line. NO CLAIM.
Dial-ineligible (pre-registered, K-TAB-DIAL). NO physics
claim.** Statements are made in the tone shore's native
vocabulary — gaps, frequencies, modes, spectra — per
K-TAB-CONVERT: the gap law converts no energy, and
"acoustic" has no in-tree referent. K-TAB-SEAT binds
throughout: every statement here is a property of the
finite web model only.

## Residue verification (grep-verified before building)

TAB-0 (`ThermalAcousticPin`) priced Res-1 as TAB-1
(band M, est. 8–16 strict): "the GibbsClock over
`vertexHam`, its KMS instance by transport, and the
thermal reading of SP-5." Most of that brick ALREADY
STANDS, landed as `PartnerThermal` (2026-11-13):

- the Gibbs state at a general seat (`gibbsForm`, with
  Hermiticity, positivity, trace one — `PartnerThermal`
  §§1–2b);
- **(b) the KMS instance by transport — LANDED IN
  FULL, no residue:** `gibbsForm_isKMSFlow` (§3) and its
  seat specializations `vertexHamC_gibbs_isKMS`,
  `edgeHamC_gibbs_isKMS` (§4). This pin does not
  re-prove it;
- the Partner seats themselves (`vertexHamC`,
  `edgeHamC`, their Hermiticity, their Gibbs densities —
  §4);
- the unrescaled thermal reading of SP-5
  (`resonanceSpectrum_partnerSeats_eq`, §5), under the
  zero-sector hypothesis.

What did NOT stand, and is built here (the residue):

- **(a′) the partition functions at the two seats**,
  named (`vertexPartition`, `edgePartition`), with
  positivity and the trace reading
  (`PartnerThermal.gibbsTraceExp_eq` specialized —
  §5 there never instantiates it at the seats);
- **(a′′) the Gibbs state over `vertexHam` built from
  its spectrum**: the seat Gibbs form in eigenbasis
  form, diagonal with the finite Gibbs weights at the
  seat's eigenvalue function, at `log Z` of the seat's
  partition function — `gibbsForm_eq_unitary_diag_weights`
  in general, `vertexGibbsForm_weights` /
  `edgeGibbsForm_weights` at the seats. The weights
  are carried by `seatGibbsWeights`, the general-index
  form of the corpus's `GibbsSpan.gibbsWeightsE` —
  that object is `Fin N`-indexed only (see the
  non-discharge), and `seatGibbsWeights` is welded to
  it by `seatGibbsWeights_eq_gibbsWeightsE` (an `rfl`:
  the bodies are identical). (TAB-0's "GibbsClock"
  phrasing is met by this weights-and-partition
  reading; see the non-discharge below.)
- **(c′) the thermal reading of SP-5 in the
  `TabPartnerGapForm` shape**: the eigenvalue RANGES
  exported as a standalone fact
  (`partner_eigenvalue_ranges_eq` — in `PartnerThermal`
  §5 it is internal to one proof), and with them the
  β-rescaled gap sets of the two seats agree at EVERY
  β (`partner_rescaled_gapSets_eq`), fed by
  `sp5_charpoly_identity` through
  `mem_range_eigenvalues_vertexHamC_iff`.

## Flagged non-discharge (on the face, ledger-514 style)

**The literal `GibbsClock` package instance is NOT
built.** `ThermalClock.GibbsClock` is indexed by
`Fin N` (a matrix over `Fin N`); the Partner seats are
indexed by `V` and `↥G.edgeSet`. A `GibbsClock
(Fintype.card V)` over `vertexHam` exists only through
a chosen equivalence `V ≃ Fin (card V)` — extra,
noncanonical data — and its clock content (the
conversion `gibbs_conversion`, the group law
`GibbsClock.flow_add`) would be transport along that
choice, proving nothing about the seat that
`PartnerThermal` §§3–4 and this pin do not already
carry in the seat's own indices. The seat is therefore
read through `gibbsForm` (the general-index Gibbs
object) and its weights, and the Fin-indexed clock
package is left uninstantiated at this seat —
recorded, not papered over. The same Fin-indexing
applies to the corpus's weights object
(`GibbsSpan.gibbsWeightsE` is `Fin N → ℝ` only); §2
carries its general-index form `seatGibbsWeights`,
welded to the original by `rfl`.

## The zero-sector hypothesis

`partner_eigenvalue_ranges_eq` and
`partner_rescaled_gapSets_eq` inherit the zero-sector
hypothesis `hzero` from `PartnerThermal` §5 unchanged.
It is a genuine hypothesis, not a gap in the proof:
the edge seat's kernel is the circulation space
(`ker_edgeHam_eq`), of finrank `#edges − #vertices +
#components` (`finrank_ker_edgeHam_add`,
`finrank_ker_vertexHam`) — on a forest it vanishes,
so the edge seat does not carry a zero mode in
general, and no discharge is possible at this level
of generality.

## Tier map

- T2 (definitions): `vertexPartition`, `edgePartition`,
  `seatGibbsWeights`.
- T1 (proved): everything else. The weld
  `resonanceGapSet_eq_resonanceSpectrum` records that
  TAB-0's gap-set name and `ResonanceSpectrum`'s name
  are one definition, so §5 of `PartnerThermal` and
  this pin speak about the same object.

**NO CLAIM. Dials 0/4. K-TAB-CONVERT, K-TAB-SEAT,
K-TAB-DIAL all stand.**
-/

namespace ThetLogos

open Matrix

/-- **Weld** (Tier T1): TAB-0's `resonanceGapSet` and
`ResonanceSpectrum`'s `resonanceSpectrum` are the same
definition under two names — the gap set of a generator
is its resonance spectrum. -/
theorem resonanceGapSet_eq_resonanceSpectrum {ι : Type*}
    (lam : ι → ℝ) :
    resonanceGapSet lam = resonanceSpectrum lam := rfl

section PartnerThermalSeat

-- The Partner files' own device for the edge seat's
-- decidability (AxiomTetPartner, PartnerThermal),
-- confined to this section.
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [LinearOrder V]
  (G : SimpleGraph V) (w : Sym2 V → ℝ)

/-! ## §1 — the partition functions at the seats -/

/-- **The vertex partition function** (Tier T2 —
definition): `Z_v(β) = ∑ i, exp (−β λᵢ)` over the
eigenvalue function of the complexified vertex
Hamiltonian — the trace of its Gibbs exponential, read
as a real sum (`vertexPartition_trace` below). -/
noncomputable def vertexPartition (β : ℝ) : ℝ :=
  ∑ i, Real.exp (-(β * (vertexHamC_isHermitian G w).eigenvalues i))

/-- **The edge partition function** (Tier T2 —
definition): `Z_e(β) = ∑ j, exp (−β μⱼ)` over the
eigenvalue function of the complexified edge
Hamiltonian. -/
noncomputable def edgePartition (β : ℝ) : ℝ :=
  ∑ j, Real.exp (-(β * (edgeHamC_isHermitian G w).eigenvalues j))

/-- The vertex partition function is positive (a
nonempty sum of positive exponentials) —
`PartnerThermal.gibbsTraceExp_pos` at the vertex
seat. -/
theorem vertexPartition_pos (β : ℝ) [Nonempty V] :
    0 < vertexPartition G w β :=
  gibbsTraceExp_pos (vertexHamC_isHermitian G w) β

/-- The edge partition function is positive, where the
edge seat is inhabited —
`PartnerThermal.gibbsTraceExp_pos` at the edge seat. -/
theorem edgePartition_pos (β : ℝ) [Nonempty ↥G.edgeSet] :
    0 < edgePartition G w β :=
  gibbsTraceExp_pos (edgeHamC_isHermitian G w) β

/-- **The partition function is the trace of the Gibbs
exponential** at the vertex seat:
`Tr exp (−β H_v) = (Z_v(β) : ℂ)` —
`PartnerThermal.gibbsTraceExp_eq` specialized. -/
theorem vertexPartition_trace (β : ℝ) :
    Matrix.trace (NormedSpace.exp ((-(β : ℂ)) • vertexHamC G w))
      = ((vertexPartition G w β : ℝ) : ℂ) :=
  gibbsTraceExp_eq (vertexHamC_isHermitian G w) β

/-- **The partition function is the trace of the Gibbs
exponential** at the edge seat:
`Tr exp (−β H_e) = (Z_e(β) : ℂ)` —
`PartnerThermal.gibbsTraceExp_eq` specialized. -/
theorem edgePartition_trace (β : ℝ) :
    Matrix.trace (NormedSpace.exp ((-(β : ℂ)) • edgeHamC G w))
      = ((edgePartition G w β : ℝ) : ℂ) :=
  gibbsTraceExp_eq (edgeHamC_isHermitian G w) β

/-! ## §2 — the Gibbs state from its spectrum:
the finite Gibbs weights at the seats -/

section GibbsWeightsForm

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **The finite Gibbs weights at a general index**
(Tier T2 — definition): `exp (−(β·Eᵢ + logZ))`, the
general-index form of the corpus's
`GibbsSpan.gibbsWeightsE`, which is stated for
`Fin N` only. The bodies are identical
(`seatGibbsWeights_eq_gibbsWeightsE`). -/
noncomputable def seatGibbsWeights (β : ℝ) (E : m → ℝ) (logZ : ℝ) :
    m → ℝ :=
  fun i => Real.exp (-(β * E i + logZ))

/-- **Weld** (Tier T1): at a `Fin N` index,
`seatGibbsWeights` IS `GibbsSpan.gibbsWeightsE` —
the same definition, carried to general indices. -/
theorem seatGibbsWeights_eq_gibbsWeightsE {N : ℕ} (β : ℝ)
    (E : Fin N → ℝ) (logZ : ℝ) :
    seatGibbsWeights β E logZ
      = GibbsSpan.gibbsWeightsE β E logZ := rfl

/-- The Gibbs weight of one level, in partition form:
the weight at `log Z` is the Boltzmann weight over
the partition sum. -/
theorem seatGibbsWeights_eq_exp_div {E : m → ℝ} (β : ℝ)
    {Z : ℝ} (hZ : 0 < Z) (i : m) :
    seatGibbsWeights β E (Real.log Z) i
      = Real.exp (-(β * E i)) / Z := by
  show Real.exp (-(β * E i + Real.log Z))
    = Real.exp (-(β * E i)) / Z
  rw [show -(β * E i + Real.log Z)
      = (-(β * E i)) + (-(Real.log Z)) by ring,
    Real.exp_add,
    show Real.exp (-(Real.log Z)) = Z⁻¹ by
      rw [Real.exp_neg, Real.exp_log hZ],
    div_eq_mul_inv]

/-- **The Gibbs form in eigenbasis form** (Tier T1):
at any Hermitian generator over a nonempty finite
index, the Gibbs form is the unitary conjugate of the
diagonal of its finite Gibbs weights — the state
built from the spectrum, in the corpus's own objects
(`PartnerThermal.gibbsExp_eq_conj_diagK` for the
exponential, `gibbsTraceExp_eq` for the normalizing
trace, `seatGibbsWeights` for the weights). -/
theorem gibbsForm_eq_unitary_diag_weights {H : Matrix m m ℂ}
    (hH : H.IsHermitian) (β : ℝ) [Nonempty m] :
    gibbsForm H β
      = (hH.eigenvectorUnitary : Matrix m m ℂ)
        * Matrix.diagonal (fun i =>
            ((seatGibbsWeights β hH.eigenvalues
              (Real.log (∑ i, Real.exp (-(β * hH.eigenvalues i))))
              i : ℝ) : ℂ))
        * star (hH.eigenvectorUnitary : Matrix m m ℂ) := by
  classical
  set Z : ℝ := ∑ i, Real.exp (-(β * hH.eigenvalues i)) with hZdef
  have hZpos : 0 < Z := gibbsTraceExp_pos hH β
  have hdiag : ((Z : ℂ))⁻¹ • hermitianDiagKernel hH.eigenvalues β
      = Matrix.diagonal (fun i =>
          ((seatGibbsWeights β hH.eigenvalues
            (Real.log Z) i : ℝ) : ℂ)) := by
    ext i j
    unfold hermitianDiagKernel
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, smul_eq_mul,
        Matrix.diagonal_apply_eq]
      rw [show ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)
          = ((Real.exp (-(β * hH.eigenvalues i)) : ℝ) : ℂ) by
        rw [neg_mul], seatGibbsWeights_eq_exp_div β hZpos i]
      push_cast
      ring
    · simp only [Matrix.smul_apply, smul_eq_mul,
        Matrix.diagonal_apply_ne _ hij, mul_zero]
  rw [gibbsForm, gibbsTraceExp_eq hH β, gibbsExp_eq_conj_diagK hH β,
    ← Matrix.smul_mul, ← Matrix.mul_smul, hdiag]

end GibbsWeightsForm

/-- **The Gibbs state over `vertexHam`, built from its
spectrum** (Tier T1): the vertex seat's Gibbs form is
the eigenbasis-unitary conjugate of the diagonal of
the finite Gibbs weights of the vertex eigenvalue
function, at `log Z_v(β)`. -/
theorem vertexGibbsForm_weights (β : ℝ) [Nonempty V] :
    gibbsForm (vertexHamC G w) β
      = ((vertexHamC_isHermitian G w).eigenvectorUnitary
          : Matrix V V ℂ)
        * Matrix.diagonal (fun i =>
            ((seatGibbsWeights β
              (vertexHamC_isHermitian G w).eigenvalues
              (Real.log (vertexPartition G w β)) i : ℝ) : ℂ))
        * star ((vertexHamC_isHermitian G w).eigenvectorUnitary
          : Matrix V V ℂ) :=
  gibbsForm_eq_unitary_diag_weights (vertexHamC_isHermitian G w) β

/-- **The Gibbs state over `edgeHam`, built from its
spectrum** (Tier T1): the edge seat's Gibbs form in
eigenbasis form, weights at `log Z_e(β)`, where the
edge seat is inhabited. -/
theorem edgeGibbsForm_weights (β : ℝ) [Nonempty ↥G.edgeSet] :
    gibbsForm (edgeHamC G w) β
      = ((edgeHamC_isHermitian G w).eigenvectorUnitary
          : Matrix ↥G.edgeSet ↥G.edgeSet ℂ)
        * Matrix.diagonal (fun j =>
            ((seatGibbsWeights β
              (edgeHamC_isHermitian G w).eigenvalues
              (Real.log (edgePartition G w β)) j : ℝ) : ℂ))
        * star ((edgeHamC_isHermitian G w).eigenvectorUnitary
          : Matrix ↥G.edgeSet ↥G.edgeSet ℂ) :=
  gibbsForm_eq_unitary_diag_weights (edgeHamC_isHermitian G w) β

/-! ## §3 — the thermal reading of SP-5,
`TabPartnerGapForm` shape -/

/-- **The two seats have the same eigenvalue range**
(Tier T1), under the zero-sector hypothesis: the
nonzero parts by SP-5
(`mem_range_eigenvalues_vertexHamC_iff`, fed by
`sp5_charpoly_identity`), the zero parts by
hypothesis. In `PartnerThermal` §5 this equality is
internal to the gap-set proof; here it stands on its
own, as the fact the thermal reading consumes. -/
theorem partner_eigenvalue_ranges_eq
    (hzero : (0 : ℝ) ∈ Set.range (vertexHamC_isHermitian G w).eigenvalues
      ∧ (0 : ℝ) ∈ Set.range (edgeHamC_isHermitian G w).eigenvalues) :
    Set.range (vertexHamC_isHermitian G w).eigenvalues
      = Set.range (edgeHamC_isHermitian G w).eigenvalues := by
  ext r
  by_cases hr : r = 0
  · subst hr
    exact ⟨fun _ => hzero.2, fun _ => hzero.1⟩
  · exact mem_range_eigenvalues_vertexHamC_iff G w hr

/-- **The thermal reading of SP-5** (Tier T1), in the
`TabPartnerGapForm` shape TAB-0 registered: at every
inverse temperature β, the β-rescaled gap sets of the
two Partner seats agree — the same spectrum (ranges
equal, `partner_eigenvalue_ranges_eq`) has the same
thermal reading at every temperature. Fenced to the
finite web model (K-TAB-SEAT); the rescaling converts
no energy (K-TAB-CONVERT). -/
theorem partner_rescaled_gapSets_eq
    (hzero : (0 : ℝ) ∈ Set.range (vertexHamC_isHermitian G w).eigenvalues
      ∧ (0 : ℝ) ∈ Set.range (edgeHamC_isHermitian G w).eigenvalues)
    (β : ℝ) :
    resonanceGapSet
        (fun i => β * (vertexHamC_isHermitian G w).eigenvalues i)
      = resonanceGapSet
        (fun j => β * (edgeHamC_isHermitian G w).eigenvalues j) := by
  have hrange := partner_eigenvalue_ranges_eq G w hzero
  ext x
  constructor
  · rintro ⟨⟨i, j⟩, rfl⟩
    obtain ⟨i', hi'⟩ :
        (vertexHamC_isHermitian G w).eigenvalues i
          ∈ Set.range (edgeHamC_isHermitian G w).eigenvalues := by
      rw [← hrange]; exact ⟨i, rfl⟩
    obtain ⟨j', hj'⟩ :
        (vertexHamC_isHermitian G w).eigenvalues j
          ∈ Set.range (edgeHamC_isHermitian G w).eigenvalues := by
      rw [← hrange]; exact ⟨j, rfl⟩
    exact ⟨(i', j'), by simp only [hi', hj']⟩
  · rintro ⟨⟨i, j⟩, rfl⟩
    obtain ⟨i', hi'⟩ :
        (edgeHamC_isHermitian G w).eigenvalues i
          ∈ Set.range (vertexHamC_isHermitian G w).eigenvalues := by
      rw [hrange]; exact ⟨i, rfl⟩
    obtain ⟨j', hj'⟩ :
        (edgeHamC_isHermitian G w).eigenvalues j
          ∈ Set.range (vertexHamC_isHermitian G w).eigenvalues := by
      rw [hrange]; exact ⟨j, rfl⟩
    exact ⟨(i', j'), by simp only [hi', hj']⟩

end PartnerThermalSeat

end ThetLogos
