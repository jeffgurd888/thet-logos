# AXIOMS.md — the complete non-standard axiom census of thet-logos

**Date of census:** 2026-12-24, after the axiom repair at ledger 508.
**Rule of this document:** every `axiom` declaration in `lean/ThetLogos/`
is listed here — file, name, what it asserts, its in-file tier, and its
disposition. Any axiom not on this list is unapproved: the automated
check `scripts/check_axioms.py` fails on it. Any theorem whose proof
transitively depends on an axiom below must be read as conditional on
that axiom; the fence-era pins (ledgers 449–508) are mechanically
verified to depend only on the three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`), which are not declared in this tree
and are not listed here.

## The 2026-12-24 repair (what was removed, and why)

The axiom `exotic_decomposition` (`CFKernelClassification.lean`) was
**false as stated**: the scratch derivation `verdict_false : False`
compiles at ledger 508 from `exotic_decomposition` together with
`exoticReNuLeR_mem` (`CFKernel22.lean`) — entry (0,9) of
`exoticReNuLeR` is 1, while `smDirac_09_zero` proves every
Standard-Model-sector matrix has 0 there, and
`cf_kernel_classification_46_10` forced `exoticReNuLeR` into that
sector. `#print axioms` on the verdict routes through
`exotic_decomposition` and `exoticBasisAux`, so the inconsistency was
genuinely the axiom's, not a proof artifact. Removed in the repair:

| Declaration | File | Kind |
|---|---|---|
| `exotic_decomposition` | CFKernelClassification.lean | axiom (false as stated) |
| `exoticBasisAux` | CFKernelClassification.lean | axiom (auxiliary to the above) |
| `cf_kernel_classification_46_10` | CFKernelClassification.lean | theorem (proved from the axiom) |
| `cf_kernel_classification_full` | CFKernelClassification.lean | theorem (via the above) |
| `ccm_classification` | CCMAlgebraClassification.lean | theorem (via the above) |
| `majorana_Eblock_rigidity` | InnerFluctuations.lean | theorem (via the above) |

The corrected classification — `cf_kernel_classification_46_22` in
`CFKernel22.lean`, with `finrank_W22_le_22` in `CFKernelRetarget.lean` —
never depended on the removed axiom and stands. The lemma
`exotic_coefficients_zero` (CFKernelClassification.lean) also never
depended on it and is retained.

## Remaining axioms — 46 declarations in 7 files

### Axioms.lean — foundational primitives (4)

The framework's assumed primitives, declared in the file whose name is
its disclosure. Tier T1 in-file.

| Name | Asserts | Disposition |
|---|---|---|
| `Void` | An opaque type: the primordial pre-metric origin (Framework Def. 1.1). | Foundational scaffold |
| `thetPair_exists` | `Nonempty ThetPair`: a primitive thet pair (θ, θ†) exists. | Foundational premise |
| `N0` | An opaque 2×2 real matrix: the distinguished tripotent N₀. | Foundational scaffold |
| `N0_tripotent` | `N0 * N0 * N0 = N0`. | Foundational premise (property of the primitive) |

### CCMAlgebraClassification.lean — conditional premise (1)

| Name | Asserts | Tier / disposition |
|---|---|---|
| `AdmitsClassifyingDirac_unpack` | If a factor list `A` admits a classifying Dirac, there is a Dirac operator `D` with `OrderOneHolds D` and `[D, C_F] = 0`, and SM-sector membership of `D` implies `A = smFactors` (algebra↔Dirac reconstruction). | T4 conditional premise — the reconstruction implication is unproved analytic work, carried as a named premise |

### CausalProduct.lean — product-construction scaffold and premises (21)

Opaque data and property axioms for a Lorentzian product construction
that is axiomatized, not built. In-file tiers T2/T5 as marked.

| Name | Asserts | Tier / disposition |
|---|---|---|
| `M` | An opaque type: the Lorentzian spin manifold. | T5 scaffold |
| `Hprod` | An opaque type: the product Hilbert space `L²(M,S) ⊗ ℂ³²`. | T5 scaffold |
| `ProdOp` | An opaque type: the product operator algebra. | T2 scaffold |
| `prodOpRing` | `Ring ProdOp`. | T2 scaffold (instance) |
| `prodStar` | An opaque `*` operation `ProdOp → ProdOp`. | T2 scaffold |
| `prodForm` | An opaque sesquilinear form `Hprod → ProdOp → Hprod → ℂ`. | T2 scaffold |
| `prodSmul` | An opaque scalar action `ℂ → ProdOp → ProdOp`. | T2 scaffold |
| `prodSmul_comp` | `prodSmul a (prodSmul b X) = prodSmul (a*b) X`. | T2 premise (algebraic property) |
| `prodSmul_one` | `prodSmul 1 X = X`. | T2 premise |
| `prodSmul_zero_op` | `prodSmul c 0 = 0`. | T2 premise |
| `DprodCausal` | An opaque operator: the product Dirac `D_M ⊗ 1 + γ₅ ⊗ D_F`. | T5 scaffold |
| `dprod_selfadj` | `prodStar DprodCausal = DprodCausal`. | T2 premise |
| `dprod_noncentral` | Some self-adjoint `a` does not commute with `DprodCausal`. | T2 premise (existence claim) |
| `ηprodCausal` | An opaque operator: the product fundamental symmetry. | T2 scaffold |
| `ηprodCausal_sq` | `ηprodCausal * ηprodCausal = 1`. | T2 premise |
| `ηprodCausal_selfadj` | `prodStar ηprodCausal = ηprodCausal`. | T2 premise |
| `Cprod` | An opaque set: the causal cone on the product (axiomatized membership). | T5 scaffold |
| `prod_coord_in_cone` | A self-adjoint cone element exists ("manifold admission price", part 1). | T2 premise (existence claim) |
| `prod_clifford_hermitian` | For cone elements `f`, `η[D_prod, f]` is Hermitian (Clifford relation). | T2 premise |
| `prod_nonzero_causal_commutator` | A cone element `f` exists with `i[D_prod, f]` PSD but `[D_prod, f] ≠ 0` (trace-rescue exhibit). | T2 premise (existence claim) |
| `GloballyHyperbolicM` | An opaque `Prop`: the manifold factor is globally hyperbolic. Status PIN in-file; no recovery theorem is claimed from it. | T2 premise (PIN) |

### N0Uniqueness.lean — scaffold (3) and mathematical-claim axioms (4)

| Name | Asserts | Tier / disposition |
|---|---|---|
| `n0NullDim` | An opaque function assigning to a representation its order-one nullspace dimension. Kept opaque so no proof can smuggle in an unverified count. | T5 scaffold |
| `SMAlg` | An opaque type: the SM finite algebra `ℂ ⊕ ℍ ⊕ M₃(ℂ)`. | T5 scaffold |
| `SMAlg_ring` | `Ring SMAlg`. | T5 scaffold (instance) |
| `sm_nullDim_eq_10` | `n0NullDim SMAlg rep = 10` for every `rep`. | **T4 MATHEMATICAL-CLAIM axiom** — the Lean-side record of the numerical census, not a machine computation; unproved |
| `sm_four_sectors` | `FourSectorDecomp rep` for the SM representation. | **T4 MATHEMATICAL-CLAIM axiom** — unproved |
| `cand1_nullDim_eq_18` | `n0NullDim CandAlg1 rep = 18`. | **T5 MATHEMATICAL-CLAIM axiom** — labeled CLAIMED in-file, not machine-checked; unproved |
| `cand2_nullDim_eq_6` | `n0NullDim CandAlg2 rep = 6`. | **T5 MATHEMATICAL-CLAIM axiom** — labeled CLAIMED in-file, not machine-checked; unproved |

The claim axioms are categorically different from scaffold: they assert
mathematical facts that could in principle be proved or refuted. None
has been refuted in-tree. Any "uniqueness" conclusion in
N0Uniqueness.lean is conditional on exactly these four claims plus the
opaque dimension function.

### ConcreteBoundedTriple.lean — analytic-claim axiom (1)

| Name | Asserts | Tier / disposition |
|---|---|---|
| `pauli_compactResolvent` | `HasCompactResolvent pauliD`. | **MATHEMATICAL-CLAIM axiom** — an unproved analytic claim held as an axiom. Its content is proved in-file (`pauliD_resolvent`, `pauliD_resolvent_compact`), but `HasCompactResolvent` is an opaque predicate that can only be assumed; the axiom is the named window discharging it. Flagged distinctly, as in N0Uniqueness. |

### SpectralAction.lean — placeholders (6)

All T5 in-file.

| Name | Asserts | Disposition |
|---|---|---|
| `scalarCurv` | An opaque `String` — formal placeholder for the scalar curvature `R ∈ C^∞(M)`. | Placeholder (opaque) |
| `lichnerowicz` | `True` (the Lichnerowicz formula is discussed in the docstring; the axiom asserts nothing). | Vacuous placeholder |
| `heatKernelExpansion` | `True`. | Vacuous placeholder |
| `seely_dewitt_a0` | `True`. | Vacuous placeholder |
| `seely_dewitt_a4` | `True`. | Vacuous placeholder |
| `spectral_action_expansion` | `True`. | Vacuous placeholder |

### SpectralFrontier.lean — unbounded-operator interface markers (6)

All T2 markers in-file: opaque operations/predicates standing where
Mathlib has no API (unbounded-operator adjoints, spectral measures,
Borel functional calculus).

| Name | Asserts | Disposition |
|---|---|---|
| `UnboundedOp.adjoint` | An opaque operation assigning to an unbounded operator its adjoint. | Interface scaffold |
| `UnboundedOp.isClosed` | An opaque predicate: the operator is graph-closed. | Interface scaffold |
| `ProjValuedMeasure` | An opaque type of projection-valued measures. | Interface scaffold |
| `isSpectralMeasureOf` | An opaque predicate: `P` is the spectral measure of `A`. | Interface scaffold |
| `borelFC` | An opaque operation: the Borel functional calculus for unbounded self-adjoint operators. | Interface scaffold |
| `UnboundedOp.cayley` | An opaque operation: the Cayley transform of an unbounded symmetric operator. | Interface scaffold |

### CFKernelClassification.lean — post-repair (0)

No axioms remain. The two axioms formerly declared here
(`exotic_decomposition`, `exoticBasisAux`) were removed in the
2026-12-24 repair recorded above.

## Maintenance rule

Adding an axiom requires, in the same commit: the declaration, an entry
in this census with tier and disposition, and the matching entry in the
approved inventory inside `scripts/check_axioms.py`. Removing one
requires the same three edits in reverse. The check fails on any drift
in either direction.
