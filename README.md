# thet-logos — Active Cartesian Modular Dynamics (ACMD)

[![License: MIT](https://img.shields.io/badge/license-MIT-green.svg)](LICENSE)
[![Paper v4 — DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.23648050.svg)](https://doi.org/10.5281/zenodo.23648050)
![Theorem declarations](https://img.shields.io/badge/theorem%20declarations-24%2C102-blue)
![Lean](https://img.shields.io/badge/Lean%204%20%2B%20Mathlib-formal%20proofs-purple)

> "If we don't stop worrying about the Almighty dollar, we're not
> going to change the world!"
> — Caleb Gurd, as remembered by his father. The standard this
> program answers to at home.

**Machine-verified foundations for quantum field theory, in Lean 4.**

An independent research program (Nexus Research) building rigorous
foundations for 4D quantum field theory one machine-checked rung at a
time. Every theorem is verified by the Lean kernel. Every claim is
labeled by its evidence tier, and every killed claim is published next
to the proofs, with the kill on record.

**2026-12-24 — current state (supersedes every census figure below).** The headline census is now produced by one published counting method, `scripts/census.py` (Legibility Program, Step 2): **24,102 strict theorem declarations / 1,137 modules**. The previous headline (24,107) was the integration chain — a running sum of per-brick fence counts. The −5 difference is a **counting-method correction, not a content change**: no theorem was added or removed by this step. The gap's mechanics are documented in full in the header of `scripts/census.py` (+2 located by name at ledger 468 — the `@[simp] theorem` declarations in GaugeChainSeatPin that a line-anchored count cannot see; +3 a pre-467 residual of the same fence-vs-line-anchor class, with the endpoints verified). Combined corpus 515,291 = 24,102 ours + 491,189 cited external. Living 23,516 and fence registry 10,703 are carried from the integration ledger (ledger-maintained figures, not outputs of the census script). Reproduction from a clean checkout: `BUILDING.md`. Zero sorrys. NO CLAIM on any Millennium statement; dials 1/4, moved 0.

**2026-12-24 — axiom repair (the state this morning, before the Step-2 counting unification above).** Census 24,107 strict theorem declarations / 1,137 modules (chain count; script-ruler recount 24,102 — the two instruments differ by 5, a standing gap since ledger 467, named not smoothed). Living 23,516. Fence registry 10,703. Combined corpus 515,296 = 24,107 ours + 491,189 cited external. Zero sorrys. NO CLAIM on any Millennium statement; dials 1/4, moved 0. **AXIOM REPAIR landed today, at full volume:** the axiom `exotic_decomposition` was FALSE AS STATED and is proved inconsistent in-tree — a derivation of `False` from it compiles (the exotic kernel matrix `exoticReNuLeR` has entry 1 at (0,9), every Standard-Model-sector matrix has 0 there, and the axiom's classification theorem forced it into that sector). The axiom and its whole dependent cascade are deleted: axioms `exotic_decomposition` and `exoticBasisAux`, and theorems `cf_kernel_classification_46_10`, `cf_kernel_classification_full`, `ccm_classification`, `majorana_Eblock_rigidity`. The census drop (−4 strict, −4 living, −4 combined) is the price: the September-era 46-dimensional classification of the kernel complex, its CCM corollary, and the full E-block rigidity theorem are WITHDRAWN. The corrected classification `cf_kernel_classification_46_22` (the 22-dimensional bound, in CFKernel22 + CFKernelRetarget) never used the axiom and stands. Full axiom census: `AXIOMS.md` — 46 remaining axiom declarations in 7 files, each tiered and dispositioned — enforced by `scripts/check_axioms.py`, which fails on any axiom outside the approved inventory.

**2026-11-11 — current state.** Census 15,266 theorem declarations / 604 modules (chain count; declaration-true recount 15,240 — the two counters differ in how they treat declaration headers split across lines and same-line prefixed headlines, and neither number is rounded; 24 points of the standing 26-point gap are fully located on the H-2 ledger record). Zero sorrys across 619 files. Axiom fence 1832 / 1832. Epistemic ledger: 110 records. Paper v4: DOI 10.5281/zenodo.23648050. Recent shipments: the De Rham ladder (LAD-0..4), Finite Arrow (FA-0..7), the Tolman equilibrium exhibit (the literal reading refuted in-brick; the surviving form derived), UA-3 (stationarity of the solid-body action ⟺ the Euler equations, derived), AB-7 (occupation entropy peaks at half occupation). Also on the record at full rank: the FiniteTripleInstance brick STOPPED — the corpus's two spectral-triple frameworks stay unjoined at the algebra seam (the seat's representations are *-representations of a real *-algebra; the generic framework expects a ℂ-algebra map); the stop record is in the tree. And a kill at full rank: the corrected PIU brick landed — piU ∈ DialOneStrengthenedFam is proved (strengthened_piU), so K-CLS-1a-STR is FIRED — the strengthened family does not exclude its witness, and strengthened-set extraction dies by this witness; K-PIU-SEP did not fire; Dial 1 = 0. And the Grade R run (R-CONJ road) landed at partial: the pin is in the tree (the centralizing class, the gauge relation, the road's questions as named Props); C3 transports under the whole class and the base transports modulo reality; gap (α) is CLOSED NEGATIVELY — reality does not follow from the class (the block-repeat unitary U0 is in the class and is not real), so the reality hypothesis is essential; the class was then AMENDED on Jeff's decision the same evening (2026-11-07 — "Amend the class: add the reality condition"): RealCentralizingClass is adopted as the operative gauge class — conjU is in, U0 is out, and preservation on the amended class reduces to the pulled clauses alone, with PreservationQReal and the piAnti orbit on the amended class still open; Dial 1 = 0; preservation at pi1 under conjU is proved (the read-back — preservation's first T1 instance), while class-level preservation stays OPEN and the piAnti orbit question was not attempted; the piAnti package then decided the piAnti questions at the amended class's exhibited member — under conjU, pi1 transports to piU (piU is in pi1's amended orbit), piAnti's three pulled clauses are proved (via piU's own clauses at the flipped direction, the colour twist), so piAnti's own conjugate stays in the strengthened family, but piAnti is NOT pi1's orbit partner at this witness — decided at seat level (at (u1Gen 0 1), seat 2: 0 against −(16/25)·I) — while the class-level preservation and orbit questions stay open; Dial 1 = 0; and the Rope Bridge brick (the line's name is Jeff's) proved the exhibited family generated from pi1 by the bridge operations — conjugation by a RealCentralizingClass member and the colour twist, the twist certified as a real-form operation via totalConj (the total conjugation on AF: a *-automorphism of (AF, af-ops) whose fixed points form the real form of AF) — generation, not reality of the generated, piU staying honestly complex; Dial 1 = 0; the line's second brick (C1) then proved the operator layer's reality as named theorems — gammaF_isRealMat, UJ_isRealMat (the matrix of J; J itself stays the antilinear bridge object), and DF_oneGen_isRealMat at every real Yukawa — K-ROPE-OPREAL, pre-registered by the scoping, armed and not fired; Dial 1 = 0; the quotient stays L+ / FRONTIER; Dial 1 = 0; and R2 — the D4 miniature probe — landed at partial: LayerKernelPos at the (D4, std) seat is pinned (layerKernelPosD4Std), the certificate's expansion and pairing fields are discharged, all five expansion coefficients are proved nonnegative, and the instance is reduced at T1 to the single named field d4KernelEqGap — the separation identities for types of dimension ≥ 2, a priced obstruction (band M at this seat, L (M–L) in general); K-LKP-MINI-D4 and K-GRAM-DEGEN were armed and did not fire; the instance stays OPEN; Dial 3 = 0; and the Spectral Magnetism exhibit (SM-1 — shape (a2) of Zero's coinage, scoped 2026-11-08) landed: a Register-A spectral-weight functional on the Tolman seat (the seat's total occupation entropy read on states over a spectral datum), 12 strict — at fixed total on the (1,2) datum the functional strictly separates states of equal total, its maximality characterization is the landed Tolman characterization transported (cited, not redone), and on slope-equalized states it reduces to a function of totals alone, bounded by (card ι)·log 2; PRE-REGISTERED DIAL-INELIGIBLE; Dial 2 = 0; K-SM-VAC / K-SM-FIAT / K-SM-PROXY armed, not fired; shape (a1) is dead on existing data (K-SM-SQUEEZE, fired at scoping), and as a physical response law shape (a2) is NOT STATEABLE (D2-4); and H-1 — the subset-marginal vocabulary, brick 1 of the priced subset-entropy package from the holographic-shadow scoping — landed: margWeightSet generalizes the single-site marginal to arbitrary subsets (Finset κ) with its IsProbWeight theory, regionEntropy consumes FiniteEntropy's bounds at the marginal, and the single-site map is recovered as the singleton case, 12 strict; VOCABULARY ONLY — the holographic fragment ('4D entropy is 3d gravity') stays NOT STATEABLE, with H-2 (conditional entropy and chain rules at subset level) and H-3 (a locality seat: adjacency graph and Markov-type hypothesis — the choice is Jeff's design decision) still standing between this vocabulary and any area-shaped statement; K-HOL-PROXY / K-HOL-INFLATE armed, not fired; K-HOL-DUP assessed not firing; Dial 2 = 0; and Rope Bridge (B) — the §0 adoption: RealTripleData beside TripleData (TripleData untouched) — landed: the concrete ℂ³² seat carries a RealFiniteFactor for pi1, the pin's frozen target discharged (realSmInstanceTarget_holds); the ℝ-scalar law pi1End_smul_real is proved — the exact analogue of the ℂ-algebra scalar law whose falsity stopped FiniteTripleInstance, TRUE over ℝ — and the sesq adjoint bridge sesq32_end_adjoint is proved; 61 strict over the content module (the pin 0 strict), stated at full rank against the design's 22–32 band: the excess is §1 component infrastructure and §2 coordinate lemmas, disclosed on the ledger record's face; the bundle joins the two frameworks at the algebra seam as a real-species class instance — the bundle alone does not close the join beyond what the design states; K-ROPE-BUNDLE / K-ROPE-SPECIES armed, not fired; DIAL-INELIGIBLE; Dial 1 = 0; and H-2 — conditional entropy at subset level, brick 2 of the subset-entropy package from the holographic-shadow scoping — landed: condEntropy over H-1's subset marginals with its chain rule, nonnegativity, and monotonicity of region entropy under marginalization, 8 strict; the subset-entropy vocabulary (H-1 + H-2) is now complete — the holographic fragment ('4D entropy is 3d gravity') still stays NOT STATEABLE, with H-3 (a locality seat: an adjacency graph and a Markov-type hypothesis — the choice is Jeff's design decision) the sole remaining named piece before any area-shaped statement can even be posed; K-HOL-PROXY / K-HOL-INFLATE armed, not fired; K-HOL-DUP assessed not firing; DIAL-INELIGIBLE; Dial 2 = 0. NO CLAIM on any Millennium statement; dials 0/4.

**2026-10-31 — SEP-0: the imbalance observable,
registered.** The separation line (survived scoping in
reduced form) opens: Qsep, the sector-imbalance
observable over the pump's sectors, with its static
value, one-turn action (= exactly twice the pump flux),
iff characterization, and no-go corollaries registered
— and the vacuity guards proved on the face in both
directions (nonzero at β > 0; exactly zero at β = 0 and
under partition-preserving drives). The observable is
read, not applied; the clock does the moving (dossier
`whitepaper/sep0-landing-2026-10-31.md`). NO CLAIM;
dials 0/4.

**2026-10-31 — PUMP-0: the driven pump, registered.**
The spectral density matrix charge pump is pinned at
the corpus's owned four-rung ladder: chosen sector
labels, the Gibbs state, and the external clock drive —
with the accounting stated honestly on the face
(per-step flux, winding total one, net sector change
exactly zero, trace defect zero, cost paid as state
distortion). The drive's non-preservation of the
sectors is proved at registration, so the transport
headline is not vacuous (dossier
`whitepaper/pump0-landing-2026-10-31.md`). NO CLAIM;
dials 0/4.

**2026-10-31 — SE-0: the Shadow Entropy pin.** The
honest rebuild of the dropped thermo-shadow file opens
with its registration: the Maxwell–Boltzmann density,
the quadratic weight family, and the four target
statements (base value, seat identity −½·log(1 + 2aτ),
the named nonzero seat −½·log 2, and the nullity —
asymmetry and constant filtering shift the entropy by
exactly nothing). The first-quoted candidate identity
was false and was killed at scoping; only the corrected
form registers (dossier
`whitepaper/se0-landing-2026-10-31.md`). NO CLAIM;
dials 0/4.

**2026-10-31 — Q7CR-SA1: PARTIAL at the K-SA-3 seam.**
The spectral-sum composition is proved (sumset,
heat-trace factorization, polynomial agreement), and
diagonalization is PRODUCED from the pin for the two
complex factors — but the R⁴ factor's own spectral list
stays consumed-as-data: its self-adjointness is for the
INDEFINITE Minkowski pairing, and the pin's spectral
theorem is a positive-definite theorem. The seam is
named exactly, on the module's face and in dossier
`whitepaper/sa1-landing-2026-10-31.md`. NO CLAIM;
dials 0/4.

**2026-10-31 — SHELF-4: partial trace stocked.** The
finite-dimensional partial trace (plus purity
vocabulary) now exists in the corpus — the 2026-10-16
Schrödinger-gauntlet fence ("zero hits in Mathlib, zero
in the corpus") is retired: both partial traces, trace
preservation, and the product-state factorization are
theorems (dossier `whitepaper/shelf4-landing-2026-10-31.md`).
NO CLAIM; dials 0/4.

**2026-10-31 — Q7CR-2: the spectrum does work.** The
instantiated Q⁷C⁴R⁴ Dirac's square has its spectrum
certified in Lean: the sumset of the factor squares'
spectra (14 distinct values, 1/64 to 841/64, trace
2723), cross-checked exactly under BRIDGE-1 (BR1-012).
And it is NOT forced — a second admissible Q⁷ package
provably changes the spectrum, so K-Q7CR-2 does not
fire: the spectrum carries information about its
factors (dossier `whitepaper/q7cr2-landing-2026-10-31.md`).
NO CLAIM; dials 0/4; no measured number claimed.

**2026-10-31 — Q7CR-SA0: the moment backbone.** The
Q⁷C⁴R⁴ spectral action is defined numerically (never as
an operator f(D²)), and its moments compose: at general
k, the composite's k-th moment is the trinomial
composition of the three factors' moments off the landed
D² identity (M 0 = 448 on the face). Finite moments are
coefficient-grade data — NOT Seeley–DeWitt coefficients;
Dial 1 unmoved by construction (dossier
`whitepaper/sa0-landing-2026-10-31.md`). NO CLAIM;
dials 0/4.

**2026-10-30 — XYZ-4: PARTIAL — first genuine ternary
reaches.** The symmetry-reduced search (diagonal-unitary
invariance patterns, pre-registered) closed all 11
patterns and fed 7,260 triples: max score 4/12, and 357
genuine ternary-word reaches — all permutation-orbit
mates of pool members; smGen 11 (genM 7) unreached in
any form. The searched slice is exhausted; the reduced
family is not (1/√2 frames outside the pre-registered
alphabet) — so PARTIAL, not exhausted; the question
stays OPEN and XYZ-5 does not fire (dossier
`whitepaper/xyz4-landing-2026-10-30.md`, registry
BR1-013). NO CLAIM; dials 0/4.

**2026-10-30 — C96-1: decoupling proved; 2352
DISCHARGED.** The three-generation order-one condition
splits exactly over the nine generation blocks (no
cross-block coupling), and the admissible space's
dimension is now a theorem: finrank Adm96 = 2352
(3·272 + 3·512, by explicit linear equivalences — the
interface pin's self-check passes, so the 402 question
is well-posed against the pinned space). The solution
space decomposes as 3 diagonal copies of the 1-gen
solution space × 3 pair pieces (named Census96PairSol);
the 46 and 88 finranks are the next bricks' targets,
not touched here (dossier
`whitepaper/c961-landing-2026-10-30.md`). NO CLAIM;
dials 0/4.

**2026-10-30 — XYZ-3: first live family EXHAUSTED at
depth ≤ 2.** The exact word search (385 triples: the
{UJ, genH, genM a≠7} pairs × the tripT family, ℚ(i,√3)
exact, BRIDGE-1 registry BR1-011) reached at most 2 of
12 generators — and every reach was a leaf: the only
generators found were already members of the triple; no
ternary word produced a new generator at depth ≤ 2.
K-XYZ-2 fires at the stated depth and list; the
question xyz_tripotents_exist stays OPEN, and XYZ-4 /
XYZ-K1 schedule only on a parent decision (dossier
`whitepaper/xyz3-landing-2026-10-30.md`). NO CLAIM;
dials 0/4.

**2026-10-30 — C96-0: the Census-96 interface is
pinned.** The arbitrary-Yukawa admissible space Adm96
and the two statements now exist as frozen Lean names:
Census96 (the order-one solution space at three
generations has finrank 402 = 3·46 + 3·88 — not 414;
the mixing pair contributes 88, not 92) and, separately
fenced, Census96Diag (46 — not the census). The pin was
extracted from the actual census code (recovered from
git history; it is purged from the working tree), which
also corrected the scoping memo: no buildDirac ansatz
constrains the admissible space — hermitian, γ-odd,
J-compatible only. The 2352 dimension self-check is
registered as a statement; its proof is the interface's
first discharge (dossier
`whitepaper/c960-landing-2026-10-30.md`). NO CLAIM;
dials 0/4.

**2026-10-30 — XYZ-2: the boundary marker.** A concrete
tripotent now stands outside the ℤ[i] species: tripT,
the rank-one partial isometry e₁₈·((1,1,1)/√3)ᴴ over the
colour triplet (18, 20, 22), tripotent by direct entry
computation, with entries exactly 1/√3 — so R5's kill
route provably cannot extend to it (and neither can R1
or R4, proved; R3 stays honestly open per-triple). The
species boundary XYZ-1 died against is a theorem with
an object beyond it. No triple is exhibited; the
question stays open (dossier
`whitepaper/xyz2-landing-2026-10-30.md`). NO CLAIM;
dials 0/4.

**2026-10-30 — XYZ-1: K-XYZ-2 — the named pool is dead.**
Every triple drawn from the sixteen named tripotents
(1, cfMat, 1 − cfMat, gammaF, UJ, genC, the genH family,
genM a≠7) fails to generate the twelve generators:
all sixteen are Gaussian-integer-valued (entry facts now
proved for each), and ℤ[i]-valued triples provably miss
genM 7 (rubric R5). The named-pool chapter is closed.
This is a FAMILY kill: the question xyz_tripotents_exist
stays OPEN — what remains is everything outside ℤ[i],
starting at the 1/√3 boundary (dossier
`whitepaper/xyz1-landing-2026-10-30.md`). NO CLAIM;
dials 0/4.

**2026-10-30 — S3-4: Δ-as-output is stated; the pier
block closes.** DeltaAsOutput: the uniform trajectory
gap plus the scaling limit's existence imply the limit
system's correlations cluster exponentially at the same
rate m — the gap as a conclusion-shaped property of the
limit, in the weakest statable form, consuming S3-2's
LimitGapClustering by name. Statement only: its proof
is not priced and was not attempted; K-S3-4 checked and
does not fire. The pier stands complete as chartered —
first machine-checkable statements for Span 3's rungs,
every gap between statement and proof named (dossier
`whitepaper/s34-landing-2026-10-30.md`). NO CLAIM;
dials 0/4; continuum distance ZERO.

**2026-10-30 — S3-3: the reconstruction pin, repaired —
and the repair's limit proved.** (Statement repair, not
a proof.) The tied pin OSReconstructionTied now binds
the output's carrier to the input's — and a theorem
(osReconstructionTied_trivial) proves even the tied pin
is satisfiable outright, because the 2026 marker types
carry no Schwinger functions and no field data: no
statable relation on them can say "output arises from
input." The 2026 pin sits below the house pin standard
even after maximal repair, now machine-checked; the
re-charter (OSReconstructionCharter, over genuine
OS-bundle data) is registered. K-S3-3 also fired: the
finite reflection-positivity clause is NOT clause (a)
of TransferFormPos — different quantification class,
different form — and their equivalence stands as the
named open question FiniteE2ClauseAQuestion (dossier
`whitepaper/s33-landing-2026-10-30.md`). NO CLAIM;
dials 0/4.

**2026-10-30 — S3-2: the scaling-limit pin.** "A
continuum limit of the lattice theory" is now a sentence
the house can point at: ScalingLimitOfLattice states,
over owned objects only, an admissible trajectory with
its gap floor m > 0 as a labeled hypothesis, the finite
correlations converging pointwise on stated test
configurations (the weakest convergence stateable
without distribution infrastructure, named as such), and
the limit identified as OS Schwinger data by reference,
opacity inherited. Both pre-registered kills were
checked and do NOT fire — the floor does real work on
the limit system itself (LimitGapClustering: the limit's
connected two-point function decays at rate ≥ m), and
the limit-object type smuggles no content. The pin is
conditional: it asserts nothing exists (dossier
`whitepaper/s32-landing-2026-10-30.md`). NO CLAIM;
dials 0/4; continuum distance ZERO.

**2026-10-30 — S3-1-F2: FACT ⇒ 𝒜 ⪰ 0 (per instance) is
proved; the assembly is PARTIAL at a named weld.**
`fact_implies_layerKernelPos`: if the stratum column
factorization holds at (β, N), the layer kernel is
positive — the constant-kernel pairing computation,
formalized (FACT itself remains unproved; the core
proposition is not proved by an implication). The full
sufficiency assembly to clause (a) is registered as a
target pin, blocked by a named missing component — the
LayerKernelPos-to-slice weld (no integral-kernel Schur
theorem is landed) — and by the tree's duplicate
`reflSite_eq_torusShift_zero` declaration, which
currently prevents even stating the weld in one
environment; the duplicate is now a named blocker on
the record (dossier
`whitepaper/s31f2-landing-2026-10-30.md`). NO CLAIM;
dials 0/4.

**2026-10-30 — S3-1-F1: FACT ⇔ BRIDGE is a theorem.**
The stratum column factorization and the LOC-3 bridge
statement are now formally the same proposition in two
dialects (new module Span3WallIdentity: the real density
layerKernelReal, its cast lemma and positivity, and the
equivalence) — so any future result about one is a result
about the other. Neither statement is proved; the
uniformity wall is untouched; proof-grade distance
toward the continuum remains ZERO (dossier
`whitepaper/s31f1-landing-2026-10-30.md`). NO CLAIM;
dials 0/4.

**2026-10-30 — S3-0: the Span-3 pier's first pins.** The
gap statements now exist at general (G, ρ): GapBound
(mirrored from the landed transfer theorem's consequent —
never from the Doeblin mixing bound), GapPackage,
UniformVolumeGap / UniformTrajectoryGap with a
nondegenerate admissibility class, the U(1) regression
instances by definitional agreement, and the
UniformMarginFactorization TARGET pin (labeled a target:
not a result, not a premise) on the first Lean statement
of the stratum column factorization. Proof-grade
distance toward the continuum remains ZERO — these are
statements, stated exactly so (dossier
`whitepaper/s30-landing-2026-10-30.md`). NO CLAIM; dials
0/4.

**2026-10-30 — B7-2 COMPLETE: `kappa7dep_eq` lands; the
β⁷ line's queued bricks close.** The order-7 assembly
identity now stands as one named theorem (proved by
transport of the total decomposition), with the probe
consistency stated in its exact narrowed form: dressings
and channels vanish on K₆ at the seats; the identity
asserts nothing about the residuals' seat restrictions
and no β⁷ sign. Line state: B7-0's claims settled (both
confirmed), the probe certified outcome (ii) at both
seats (K-K7 did not fire; the decision passes to β⁸,
not queued), the sign FRONTIER (dossier
`whitepaper/b72bv-landing-2026-10-30.md`). NO CLAIM;
dials 0/4.

**2026-10-30 — B7-2b-iv: the order-7 total decomposition.**
kappa7dep = A6·kappa6dep + A5·kappa5dep + A4·kappa4dep +
d⁻⁷·(channels + residuals), proved — with A6 = 4 + (M−4)·B,
the same dressing factor as orders 5 and 6: no new
dressing shape at order 7. The residuals are named, not
fitted: the order-6 C₆/Θ excesses reappear dressed by
2e₁, alongside the theta and book residual sums. One
sub-brick (the kappa7dep_eq packaging) closes B7-2
(dossier `whitepaper/b72biv-landing-2026-10-30.md`). NO
CLAIM; dials 0/4; β⁷ sign FRONTIER.

**2026-10-30 — B7-2b-iii: B7-0's claims settle — both
CONFIRMED.** Card 5 carries no live channel (its content
erases through the lower excesses at a private column, as
predicted), and the card-6 fibers split exactly as
predicted: C₆/Θ(2,2,2) live, the rest factoring by
private-column erasure. The same accounting evaluates
the counts B7-2a refused to guess: adjacent pairs per
primitive quad = 8, opposite = 4, now theorems (every
primitive quad is a C₄ pattern). The total decomposition
and kappa7dep_eq are the chain's last seam (dossier
`whitepaper/b72biii-landing-2026-10-30.md`). NO CLAIM;
dials 0/4.

**2026-10-30 — B7-2b-ii: card-7 and card-6 fibers.** The
(1⁷) fiber is 5040 × the septuple pattern value (top
weight −d⁻⁷ as forced); the card-6 fibers are exactly the
six (2,1,1,1,1,1) patterns at 2520 each — settling the
fiber-structure part of B7-0's card-6 claim in the
predicted direction, with its family-split part deferred
by name to the next sub-brick, where the card-5 claim
also settles (dossier
`whitepaper/b72bii-landing-2026-10-30.md`). NO CLAIM;
dials 0/4.

**2026-10-30 — B7-2b-i: order-7 fiber machinery.** The
β⁷ assembly's fiber expansion and migration lemmas are
ported at order 7 (new module PlaneCrossingBeta7Fibers),
with the constant fibers evaluated in closed form (cards
1–3: A₇; the 7/21/35 splits; the fifteen triples at
42/105/140/210) — no coefficient surprise, no
predicted-dead fiber found live. Card accounting (7/6,
then 5/4) is next in the chain; kappa7dep_eq remains a
named seam, asserted nowhere (dossier
`whitepaper/b72bi-landing-2026-10-30.md`). NO CLAIM;
dials 0/4.

**2026-10-30 — B7-2a: the order-7 excesses are formed.**
All seven channels' excesses now exist with proved
baseline bookkeeping (new module PlaneCrossingBeta7Assembly),
including the split identity (adjacent + opposite excesses
sum to the unsplit (3,2,1,1) excess). On the record at
full rank: the ADJ/OPP baseline totals are NOT numerals —
no landed result makes the per-quad heavy-pair counts
constant — so the split excesses carry explicit counting
sums rather than a fitted guess. The assembly identity
kappa7dep_eq is B7-2b's named seam, asserted nowhere yet;
B7-0's card-5/card-6 claims settle there (dossier
`whitepaper/b72a-landing-2026-10-30.md`). NO CLAIM; dials
0/4; the β⁷ sign stays FRONTIER.

**2026-10-30 — XYZ-0: the tripotent campaign's gate is
confirmed.** The target `xyz_tripotents_exist` stands in
the tree in its converted form (a stated proposition, one
of the seven SORRY-0 conversions): three tripotents in
M₃₂(ℂ) generating all twelve smGen generators — genuinely
open, with proved fences around it (no diagonal triple,
the sector-projection triple fails, conjugation does not
escape, single-sector triples are support-trapped; the
R1–R5 screening rubric is the standing intake). The
campaign dossier restates the attack and the priced path
(XYZ-1 named-pool kill, XYZ-2 boundary marker, XYZ-3 first
live search; XYZ-4/K1 held for a parent decision on
XYZ-3's outcome) — failure to find is not a kill, on the
face (dossier `whitepaper/xyz0-landing-2026-10-30.md`). NO
CLAIM; dials 0/4.

**2026-10-30 — B7-PROBE complete: outcome (ii) certified at
both seats.** The assembled verdict (`verdict_B7Probe`,
registry BR1-008 now certified): every order-7 channel
vanishes on the joint kernel K₆ at (C₃, χ) and (S₃, std);
K-K7 does not fire; the β⁷ decision at the seats passes to
β⁸, which is not queued — the regress has no internal
stop, stated on the verdict's face. At (S₃, std) the
orbit channels' factorization is proved through the
A3-gated product class, and the plain product class's
failure is itself a theorem (the (0,4) entry). B7-2 (the
order-7 assembly identity) is the line's remaining brick;
the β⁷ sign stays FRONTIER (dossier
`whitepaper/b7probe-c-landing-2026-10-30.md`). NO CLAIM;
dials 0/4.

**2026-10-30 — B7-PROBE-b: β⁷ certified at (C₃, χ).** The
Lean side of the β⁷ probe (`ThetLogos.PlaneCrossingBeta7Probe`)
proves the seat re-derivation (seat-K₆ = ker κ₄^dep) and all
seven order-7 channel proportionalities from the channels'
own character sums — 5/2, 3, 3/2, 3, 3/4, 3/4, 1/8 times the
seat κ₄ kernel — so every channel vanishes on K₆ and K-K7
does not fire at this seat (registry BR1-008; Seat (S₃, std)
certification next). Seat data under the interpretation
cap; β⁷ general sign FRONTIER (dossier
`whitepaper/b7probe-b-landing-2026-10-30.md`). NO CLAIM;
dials 0/4.

**2026-10-30 — PHI-C-PROBE: the icosidodecahedron's
incidence census, certified exactly.** The combinatorics
salvage line opens (registry BR1-010): rank ∂₁ = 29,
rank ∂₂ = 31, ker ∂₂ = the constants, face-family ranks
20 and 12, ∂₁∂₂ = 0, homology (1, 0, 1) — the scoping's
paper values, proved in exact arithmetic, tables exported
for the Lean bricks. Combinatorics only: the bridge to
W₂₂ stays killed at scoping (K-PHI-1/2), the count matches
stay refused as numerology (K-PHI-3), and this line
carries zero W₂₂ content (dossier
`whitepaper/phicprobe-landing-2026-10-30.md`). NO CLAIM;
dials 0/4.

**2026-10-30 — VL-0: the flux-zero locus at the thermal seat
has dimension 10 — and contains an exotic.** The
vortex-locus probe (registry BR1-009, exact rational
arithmetic, substitution-verified) computes the
centralizer section of the W₂₂ span at K₀ =
(smDirac 1 2 3 5 7)²: the kernel is the E, U, D directions
individually, the Majorana pair confined to yR = 7·yNu —
and exactly one exotic direction pair (EREbarR), the other
ten exotics excluded. The family locus is 8-dimensional,
not the expected 2. Neither framing kill fires: the locus
is neither empty nor everything (K-VORTEX-1), and it
strictly exceeds the lines landed theorems force
(K-VORTEX-2 — the exotic commutation is forced by nothing
in the corpus). The locus is the flux-ZERO sector — the
silent sector, not a flow (dossier
`whitepaper/vl0-landing-2026-10-30.md`). NO CLAIM; dials
0/4.

**2026-10-30 — the A2-2 line closes: polynomial-stage
PARTIAL, convergence proved, headline not claimed.**
A2-2e as re-scoped (`ThetLogos.PlaqBlockLimit`) proves the
approximant block and kernel converge to the true objects
at general (G, ρ) — the uniform bound |Re tr ρ| ≤ d,
dominated convergence, no irreducibility, no twirls — and
records the non-transfer plainly: polynomial-stage
identities do not become f_β theorems by passage to the
limit. A2-2's final shape: (T)/(P) at K = 0, the contracted
form at K = 1, both corner contractions at total orders
≤ 2, class invariance closed — and the all-β factor
theorem NOT claimed, blocked by two named seams (triple
twirls, TW-1's brick; the J-pattern collapse, unpriced).
A2-3 stays unpriced (dossier
`whitepaper/a22e-landing-2026-10-30.md`). NO CLAIM; dials
0/4.

**2026-10-30 — B7-PROBE-a: outcome (ii) — β⁷ decides
nothing at the seats, and kills nothing.** Every new
order-7 channel vanishes on the joint kernel K₆ at both
owned seats ((C₃, χ), (S₃, std)); the decision passes to
β⁸, and the pre-registered kill K-K7 does NOT fire — Route
A is neither killed nor advanced at order 7 (registry
BR1-008; probe-grade, Lean certification queued as
B7-PROBE-b/c). The class-space multiples continue the
positive-multiple pattern (5/2…20× table in the dossier) —
recorded as seat data under the interpretation cap, not as
mechanism evidence (dossier
`whitepaper/b7probe-a-landing-2026-10-30.md`). NO CLAIM;
dials 0/4.

**2026-10-30 — A2-2d lands PARTIAL at its two named seams —
reported at the same volume as a win.** The polynomial-stage
assembly (`ThetLogos.PlaqBlockAssembly`): (T) and (P) FULL
at K = 0 (PSD via the Gram form), the contracted form at
K = 1 as the headline (block = (1 − β)⁴ + (β/d)⁴ · cycle
integral), Ψ₁'s class invariance closed, datum rotation full
at block level. What does not exist: uniform-in-K (T)/(P) —
blocked by SEAM A2-2c-HIGHER-ORDERS (triple twirls unowned;
their brick is TW-1) and SEAM A2-2d-J-PATTERNS (PSD and (T)
at K = 1 need a J-invariance collapse around the cycle, not
owned). The hypothesis gap is carried on every face. A2-2's
result is this polynomial-stage PARTIAL; the all-β headline
is not claimed (dossier
`whitepaper/a22d-landing-2026-10-30.md`). NO CLAIM; dials
0/4.

**2026-10-30 — A2-2c: both corner contractions land at their
priced orders.** The telescoping step
(`ThetLogos.PlaqBlockContraction`): the mixed corner and the
source/sink corner (the same-orientation Frobenius–Schur
twirl) both contract in closed form at order 1 in each factor
plus the degree-2 boundary, assembled on conjugate pairs per
the probe's caveat; K-A2 does not fire at the landed orders.
The bound is named, not hidden: total degree ≥ 3 needs
triple twirls the corpus does not own (SEAM
A2-2c-HIGHER-ORDERS — the β-line's wall too; its owner is
TW-1), and the formulas carry an irreducibility hypothesis
A2-2a's (T)/(P) do not — closing or carrying that gap is
A2-2d's, whose pre-registered PARTIAL stop is now the
expected landing shape (dossier
`whitepaper/a22c-landing-2026-10-30.md`). NO CLAIM; dials
0/4.

**2026-10-30 — A2-2b: the plaquette block's reductions land;
separate class invariance CLOSED.** Route B's telescoping
continues (`ThetLogos.PlaqBlockReductions`): the block's
full-stratum form equals its corner-integral form, column
words are rotation-invariant under trace, the corner kernel's
elementary symmetries are proved from its own integral
representation, and Ψ is separately class-invariant in each
argument by change of variables alone — the registered
(P)(ii) conjuncts. Two items defer to A2-2d with their
obstructions named (both-arguments inversion is integrated,
not factorwise; corner rotation needs a rotated datum);
neither is a kill and neither is assumed (dossier
`whitepaper/a22b-landing-2026-10-30.md`). NO CLAIM; dials
0/4.

**2026-10-30 — the GD verdict is certified at both seats.**
GD-PROBE-R-c (`ThetLogos.GramDominanceProbeSL23`) certifies
Seat 2 and assembles the joint verdict
(`gd_probe_R_joint_verdict`, registry BR1-007 now certified):
GD-strong is dead at both re-registered seats (Θ escape at
F21; identically-zero channels at SL(2,3)), GD-iii fired at
neither — every kernel restriction exactly zero, Route A
stands at theorem grade — and GD-global / GD-kernel stand as
the live targets (dossier
`whitepaper/gdprobeR-c-landing-2026-10-30.md`). NO CLAIM;
dials 0/4.

**2026-10-30 — GD-ii is now certified in Lean at Seat 1.**
GD-PROBE-R-b (`ThetLogos.GramDominanceProbeF21`) proves the
F21 verdict: the κ₄ kernel theorem, every channel's kernel
restriction exactly zero (GD-iii does not fire — Route A
stands, certified), the class-space multiples (10, 31, 50,
25, 7203/320) as theorems, and the Θ(2,2,2) escape itself
proved — GD-strong is dead at theorem grade, not only
probe-grade (dossier
`whitepaper/gdprobeR-b-landing-2026-10-30.md`, which also
records the builder-session stall this landing was recovered
from and two coordinator pack errors the builder flagged
against the governing script). Seat 2 certification (R-c) is
next in the line. NO CLAIM; dials 0/4.

**2026-10-30 — Q7CR-6a: the C₇ shift action on the Q⁷ factor,
registered.** The linker line's first brick
(`ThetLogos.Q7C4R4Linker`): the register shift S₇ built by
specializing the corpus's FluxTwist machinery, exact order 7,
the unitary representation package q7Rep over ZMod 7, Fourier
diagonalization and the Pontryagin identification cited from
the corpus's own pins, and the realified action with block form
1 ⊕ 2 ⊕ 2 ⊕ 2 stated exactly. The action was supplied by
BONES under Jeff's delegation and is labeled as such; "via C4"
survives only as "graded by C4" (dossier
`whitepaper/q7cr6a-landing-2026-10-30.md`). NO CLAIM; dials
0/4.

**2026-10-30 — Gram dominance, registered.** The dominance
conjecture is now stated in owned vocabulary
(`ThetLogos.GramDominance`): GD-strong / GD-global / GD-kernel
registered per order at orders 5 and 6 from the owned channel
excesses and row-network squares, GD-cmp beside them for the
β⁵ sign — targets asserted nowhere, with the uniform channel
object FRONTIER-marked as resisting statement (dominance stays
a per-order schema; dossier
`whitepaper/gd0-landing-2026-10-30.md`). Its GD-strong instance
stands registered in the same window its probe kill landed —
kills register against statements now. NO CLAIM; dials 0/4.

**2026-10-30 — a kill, at full volume: Gram-dominance STRONG
form is DEAD.** The re-registered discriminator (GD-PROBE-R,
registry BR1-007) ran at two new nonabelian seats behind a
passed gate: every class-space channel at the primary seat is
a positive multiple of κ₄ — and the Θ(2,2,2) channel's orbit
kernel escapes factorization through every single class
variable, so proportionality was a small-seat artifact and
GD-strong is killed as stated (dossier
`whitepaper/gdprobeR-a-landing-2026-10-30.md`). Equally on the
record: every kernel restriction is exactly zero at both
seats — no K-Kn event, Route A stands, and GD-global /
GD-kernel survive as the targets the attack now aims at.
Probe-grade pending Lean certification. NO CLAIM; dials 0/4.

**2026-10-30 — the product Dirac squares to the sum of its
factors.** `ThetLogos.Q7C4R4Assembly` builds the general
product Dirac-type operator on the registered ℝ⁴⁴⁸ in the
filed shape (grading signs explicit, parameterized over factor
operator packages) and proves its two headline tests as stated:
D² is the Kronecker sum of the factor squares, and D is
self-adjoint w.r.t. the registered composite pairing — the
filed shape's kill point passes (dossier
`whitepaper/q7cr1b-landing-2026-10-30.md`). Evidence for none
of the line's larger nouns by itself; no number claimed.
NO CLAIM; dials 0/4.

**2026-10-30 — realification lands; the grading survives it.**
`ThetLogos.Q7C4R4Realify` carries complex factor operators and
their gradings to the realified Q⁷C⁴R⁴ factors: the complex
structure as a real operator (J² = −1), self-adjointness
transported across the registered real pairing, and grading
anticommutation transported in its exact shape — the filed
product-Dirac shape's first kill point passes (dossier
`whitepaper/q7cr1a-landing-2026-10-30.md`). General over factor
operators; no operator is chosen and no number is claimed by
this line. NO CLAIM; dials 0/4.

**2026-10-30 — the trifecta registered; one strong form
refuted-as-stated.** Jeff's assignment of the laws to the
Q⁷C⁴R⁴ factors (Q⁷ → First; C⁴ → Second; R⁴ → Zeroth and
Third, as separate legs) is registered as data
(`ThetLogos.Q7C4R4Trifecta`), and the C⁴ leg's literal strong
form — the clock generating modular time and enforcing entropy
growth — is recorded on the module's face as REFUTED-AS-STATED
by the corpus's own landed stationarity theorems, with its
weakened forms W1/W2 registered beside it (dossier
`whitepaper/q7crt0-landing-2026-10-30.md`). The assignment is
Jeff's T5 choice and no outcome can promote it; its
consequences are what get tested. NO CLAIM; dials 0/4.

**2026-10-30 — Q⁷C⁴R⁴ registered.** Jeff's named target is now
a stated object: one real space ℝ⁴⁴⁸ — the 7-state register and
the 4-level cyclic space realified, tensored over ℝ with the
corpus's Minkowski R⁴ — with its three exact real pairings and
its two-faces duality package stated in pin form
(`ThetLogos.Q7C4R4Post`; dossier
`whitepaper/q7cr0-landing-2026-10-30.md`). Registration only:
nothing proved, the 448 stated as a proposition to prove later;
Jeff's single-thermal-particle reading rides on the module's
face as his attributed interpretation, tiered apart from the
mechanics. NO CLAIM; dials 0/4.

**2026-10-30 — the clock defect, measured.** `ThetLogos.ThermalZ4ClockDefect`
proves the Z₄ clock shift is a broken symmetry of the ladder's
thermal state, with the breaking measured exactly: a factor
exp(−β/4) per step and exp(+3β/4) at the wrap, and (for β > 0)
non-invariance of the shifted state — the defect is the ladder's
slope (dossier `whitepaper/z4kms1-landing-2026-10-30.md`).
Labeled on its face as raw material for the C⁴ leg's weakened
form W2; it lands neither W2 nor any part of any official
statement. NO CLAIM; dials 0/4.

**2026-10-30 — the ladder is a Gibbs state.** `ThetLogos.ThermalZ4KMS`
identifies the Z₄ ladder's weight function with the Gibbs state
of the named diagonal generator H₄ over the full algebra M₄(ℂ) —
partition functions agreeing numeral-for-numeral — and obtains
the corpus's (non-vacuous) KMS condition at the seat by transport
of the owned general theorem, labeled a specialization on its
face (dossier `whitepaper/z4kms0-landing-2026-10-30.md`). NO
CLAIM; dials 0/4.

**2026-10-30 — the Z₄ ladder, built honest.** A new module
(`ThetLogos.ThermalZ4Ladder`) states the 4-state Gibbs ladder
with its energy ladder E_k = k/4 declared as a chosen input and
its step ratios in honest form: three within-ladder steps of
exp(−β/4) and the wrap step at exp(+3β/4) — a staircase that
does not close as a cycle (dossier
`whitepaper/z4ladder-landing-2026-10-30.md`). The dropped
draft's content-free algebra structures and its vacuous KMS
structure were refused on the record, not landed. NO CLAIM;
dials 0/4.

**2026-10-30 — zero sorrys: the census DROPS by seven, on
purpose.** The corpus's seven posted questions (Q1–Q5, the XYZ
tripotent existence post, and the root-weights post) were carried
as theorems proved by `sorry`; they are now stated propositions
(`def … : Prop`) in pin form — same names, same statements,
unproved. The strict count falls 7,453 → 7,446 because the seven
were posted questions, never proofs, and the house count no
longer says otherwise. A full-corpus axiom sweep certifies no
declaration depends on `sorryAx` (dossier
`whitepaper/sorry0-landing-2026-10-30.md`). Reported at the same
volume as any growth: NO CLAIM; zero parts of any official
statement closed; dials 0/4.

**2026-10-29 — the β⁶ selection rule, the cross-check registry,
and the Q-ROOT decision.** B6-0 lands the order-6 weighted
selection rule FULL *as corrected*: the scoping's card-4 line was
FALSE under weighted sharing (an explicit N = 4 counterexample,
registered in the registry below), and the disjunctive corrected
statement is the landed one; no sign is asserted for β⁶, and its
general sign stays FRONTIER. BRIDGE-1 opens the Span 1
(Lean ↔ Python) cross-check registry (`whitepaper/
cross-check-registry.md`): every probe ships with the exact Lean
statement it checks and exact rational arithmetic at the verdict
line; simulations audit and probe — the registry asserts nothing
physical. And QR-D1 decides the Q-ROOT post at the owned level:
**NO** — the triad (−1, 0, 2) is not realized as weights by any
of the corpus's three canonical allocation modes, each fenced by
its landed positivity fact (`rootWeights_not_realized`; dossier
`whitepaper/qrd1-landing-2026-10-29.md`). The decision covers the
three owned modes only: Floor 1 (the triad as notation) stands,
Floors 2/3 stay killed, and a future signed allocation object
would enter as a new entry, not a retrofit. And A0 registers the
campaign's central sufficient target as a Lean proposition for
the first time: `LayerKernelPos` — "𝒜 ⪰ 0 on gauge-invariant
observables" in owned vocabulary, with the landed sufficiency
chain (β1 factorization + twirl reduction + Schur product)
assembled in its dossier (`whitepaper/a0-landing-2026-10-29.md`).
Registration only: no proof of 𝒜 ⪰ 0 is attempted there, and
clause (a) of the finite theory remains its last open clause.
B6-1 then lands the β⁶ definitions (`PlaneCrossingBeta6`):
`betaCoeff6`, the order-6 expansion with tail R₇, `kappa6Const`
over the 11 partitions of 6 — machine-audited to total M⁶ at
values-one — `kappa6dep`, and the raw channel expressions for
the (3,1,1,1) and (2,2,1,1) primitive-quad channels; no sign is
asserted for any of it, and the C6 / Θ(2,2,2) channel sums and
the assembly identity are the probe's and B6-2's work (dossier
`whitepaper/b61-landing-2026-10-29.md`). The probe has now run
(B6-PROBE): at both seats every new order-6 channel vanishes
identically on the joint kernel K = ker κ₄^dep — each channel
kernel is an exact positive multiple of the seat's κ₄ kernel —
so the pre-registered kill K-K6 does **not** fire and the
outcome is (ii): the regress continues, the β⁶ decision on K
is vacuous, and nothing general follows (dossier
`whitepaper/b6probe-landing-2026-10-29.md`; cross-check
registry entry BR1-004). B6-2 then closes the β⁶ line's
priced path with the assembly identity in its true form
(`kappa6dep_eq`): the κ₅ dressing factor is exactly
`4 + (M−4)·B` again; the κ₄ coefficient A₄ is *not* a
polynomial in M, B alone (it carries `½·(M−4)·μ₂/d²` from
the doubled-penta fiber); and one extra term survives —
`−d⁻⁶·e₁²·S4theta`, the quad-excess sum over Θ supports'
rectangle 4-subsets, which no corpus counting reduces to a
multiple of κ₄^dep. Both differences are on the module's
face (dossier `whitepaper/b62-landing-2026-10-29.md`); no
sign is asserted, and the β⁶ general sign stays FRONTIER.
This batch also carries BRIDGE-2: the cross-check registry
is now a mandatory item on every probe's landing checklist.
And A2-1 lays Route B's foundation stone: the
single-plaquette factor `exp(−β·wordDensity ρ g)` is a
positive-definite class function at general (G, ρ) for all
β ≥ 0 (`plaquetteFactor_posDef_classFn`) — proved by the
Gram route (the character kernel is a sum of squared entry
norms; the factor is its positive power series, closed by
the Schur product theorem), previously a paper argument
only. One lemma-level kill rides with it at full rank: the
bare product closure for the real-part PD predicate is
FALSE as stated (counterexample: the constant I function);
the closure landed in Hermitian-kernel form, which is what
the factor satisfies (dossier
`whitepaper/a21-landing-2026-10-29.md`). The telescoping
identity (A2-2) is unbuilt; 𝒜 ⪰ 0 is untouched. The
viscous line opens with VISC-0 (`ViscousLine`): a
registration pack assembling the diagonal one-signedness
of the owned heat/ternary step (diagonal multipliers in
(0, 1], generator values ≤ 0) from landed facts — a
formality brick, priced and labeled as such, with the
generator theorem (VISC-1) and the general-Hermitian
transport (VISC-2) to follow (dossier
`whitepaper/visc0-landing-2026-10-29.md`). VISC-1 has now
landed the generator theorem: `ternaryGenerator
lam X = −(ΛX + XΛ)` is the step's derivative at 0 (on
Hermitian inputs; in general applied to Xᴴ), its
matrix-unit spectrum is exactly `−(λᵢ + λⱼ)`, and it is
dissipative at the diagonal seat in trace form (dossier
`whitepaper/visc1-landing-2026-10-29.md`) — the one brick
shared with the parked TTK-2, built under this line only.
VISC-2 transports the whole picture to the
general-Hermitian seat: for Hermitian PSD K the step
`heatKernelGen K t · X · (heatKernelGen K t)ᴴ` has
eigenbasis multipliers `exp(−t(dᵢ + dⱼ)) ∈ (0, 1]`, equal
to 1 exactly on the ground-eigenspace units, with
generator `−(KX + XK)` dissipative in trace form; the PSD
hypothesis is load-bearing and on every statement's face,
and the master kill K-VISC does not fire inside that
scope (dossier `whitepaper/visc2-landing-2026-10-29.md`).
VISC-3 closes the line: the trace defect of a diagonal
state has the closed form `∑ i, w i·(1 − exp(−2t·λᵢ))`,
trapped sharply between its slowest and fastest occupied
modes' defects, both bounds attained — one pack-level
kill rides with it (the rate bound as first prescribed
ran the wrong way at the slowest mode; the counterexample
and the corrected pair are on the dossier's face,
`whitepaper/visc3-landing-2026-10-29.md`). BSD rung 2
opens with B2-0 (`BSDRefinedPin`): the refined-formula
pin for E2 stated in full — seams as named hypotheses
(Sha finiteness under the Gross–Zagier/Kolyvagin region
licence; the Tamagawa value as the study's Tate read-off),
the (c) value Props at their scoped bars, and `sha`
entering as a bound variable whose value the pin will
*derive*, never input. The refined formula is Wiles's
Remark 1, not the official statement: this rung closes
ZERO parts of the BSD statement even in full (dossier
`whitepaper/b20-landing-2026-10-29.md`). B2-1 follows:
the Nagell–Lutz criterion for E2 is refactored into the
board's single shared seam (`NagellLutzCriterionE2`,
sanctioned strength only) with rung 1's infinite-order
hypothesis *derived* from it as its (3, 5)-instance, and
the torsion sweep lands `Nat.card (torsion of E2.Point)
= 1` conditional on that seam — the study's eight
candidate ordinates and the x³ = 2 case excluded by
integer arithmetic (dossier
`whitepaper/b21-landing-2026-10-29.md`). NO CLAIM;
dials 0/4. Route B's telescoping brick is then scoped
and registered (A2-2a, `PlaquetteTelescoping`): the
statement that survives scoping is a revised entry —
the plaquette block (the joint corner-stratum integral
of four column factors around a column-graph plaquette)
factors through the two plaquette holonomies into a
kernel Ψ expected PSD and separately class in each
argument (`PlaqTelescoping` / `PlaqKernelPos`, stated,
unproved). The claim-path memo's literal quotient-form
sentence does not survive scoping; its death is
conditional on the seat probe (A2-2-PROBE, K-A2 armed)
certifying the counterexample, and no proof brick fires
before that probe passes (dossier
`whitepaper/a22a-landing-2026-10-29.md`). The S3-1 wall-identity
gate has also reported (paper): **DP-1 — two distinct
walls**; factorization ⇔ the LOC-3 bridge is one wall,
uniformity is another, and the campaigns do not merge
(dossier `whitepaper/s31-wall-identity-gate-2026-10-29.md`).
B7-0 lands the β⁷ selection rule FULL
(`OrderSevenSelection`): the new order-7 channels are
exactly (4,1,1,1), (3,2,1,1), (2,2,2,1) on primitive
quads, (2,1,1,1,1,1) on C6 and on Θ(2,2,2), and (1⁷) on
the new book support Θ(1,3,3); card 5 dies by erasure
exactly as scoped (distinctly-shared cards at order 7
are {4, 6, 7}), and the card-7 abstract types are
killed by proof, not prediction — no survivor beyond
Θ(1,3,3). No sign is asserted; the β⁷ sign stays
FRONTIER and B7-PROBE is held behind the
Gram-dominance discriminator (dossier
`whitepaper/b70-landing-2026-10-29.md`). The A2-2
telescoping probe has since PASSED at both kill-bearing
seats ((T) exact, Ψ PSD, coefficient law exact; registry
BR1-005), certifying the quotient form R1 dead and
unlocking Route B's proof bricks
(`whitepaper/a22probe-landing-2026-10-29.md`); and the
Gram-dominance discriminator GD-PROBE-a has reported
its pre-registered step-0 gate FAILING at every seat —
every real-character seat's κ₄ form is rank one
(χχᵀ/d⁴), so no tested seat discriminates; GD-iii did
not fire, no outcome was routed, and the probe
re-scopes on the record
(`whitepaper/gdprobe-a-landing-2026-10-29.md`). B7-1
lands the β⁷ definitions (`PlaneCrossingBeta7`):
`betaCoeff7`, the order-7 expansion with tail R₈,
`kappa7Const` over the 15 partitions of 7 (moments-one
audit passing unadjusted), `kappa7dep`, and the channel
definitions for exactly B7-0's live list — including the
(3,2,1,1) adjacent/opposite split at the definition
level, beyond the β⁶ mirror; the C6/Θ/Θ(1,3,3) support
families are B7-2's construction (dossier
`whitepaper/b71-landing-2026-10-30.md`).

**2026-10-28 — the β⁴ endpoint and the β⁵ assembly.** PW-5 lands
its endpoint: the β⁴ dependent coefficient is nonnegative on the
diagonal for every irreducible ρ at even N ≥ 4
(`kappa4dep_diag_nonneg`) — explicitly NOT 𝒜 ⪰ 0: off-diagonal,
β⁵+, and N = 2 are untouched, and Φ is not bounded away from
zero, so there is no cushion. The β⁵ line then ran its priced
path: selection (B5-0), channel definitions (B5-1, landed
PARTIAL at its pre-named seam), a probe passing at both seats
(B5-PROBE: the κ₅ channel form vanishes exactly on
ker κ₄^dep and is a positive multiple of the κ₄ form — 2× and
4× at the probed seats), and the assembly identity in its true
form (B5-2): κ₅^dep = (4 + (M−4)·B)·κ₄^dep − (d⁻⁵/2)·κ₅^chanExcess
— the naive identity κ₅^dep = channel is FALSE in two named
ways. On the diagonal at irreducible ρ the dressing factor is
exactly M > 0, so the β⁵ sign reduces to one unproved
comparison: whether (d⁻⁵/2)·excess stays under M·κ₄^dep(u,u).
The sign stays FRONTIER (the triple twirls are unowned).
NO CLAIM on any Millennium statement — parts closed: 0;
dials 0/4.

**2026-10-23 — THE FINITE STANDARD MODEL LANDS.** Track 1 (the
gauge algebra) is CLOSED at T1 via Route B: one representation
carries faithfulness, the hypercharge ratios, and the full
spectral-triple compatibilities together, machine-checked
(`ThetLogos.Track1RouteB`; dossier
`whitepaper/track1-routeb-2026-10-23.md`). NO CLAIM on any
Millennium statement — parts of any official Clay statement
closed by this program: 0.

**2026-10-24 — the Gram clause, the third family, brick
F1: the single-plaquette word factorization.** The route
scoped clean this morning (the landed integrated criterion
fits the family verbatim) lands its first brick: the
exponential factor of one crossing plaquette, factored as
a `∑'` over word indices in the criterion's exact
`conj (B) * A` shape (`ThetLogos.LatticeGramWord`). The
factorization is basis-free by construction — an HS inner
product pairs the same entry path on both sides, so no
entry-selection step exists at which the (k, a)/(j, i)
mismatch of the dead factored family could enter — and
its d = 1 control resums to Route C's `fourier_exp_circle`
through the common value, so the family that closed U(1)
is this family's one-dimensional shadow. Entry bounds
enter only through the summability side conditions; the
domination package ships in criterion shape
(`summable_wordCA_mul` discharged) as the named interface
F2 consumes. Neither pre-registered kill fired. F1 asserts
nothing about marginals, Haar integrals, or positivity:
the Damping Lemma is F2's named seat, and Stage 1b-B at
general (G, ρ) remains open until F3 (dossier
`whitepaper/gram-third-family-f1-word-factorization-2026-10-24.md`;
charter `whitepaper/gram-third-family-scoping-2026-10-24.md`).

**2026-10-24 — the Gram clause, the transfer-matrix route.**
With factored and regrouped closures obstructed, the classical
route was scoped against the corpus: most of it was already T1
(the Stage 1b-D transfer package), and its two gaps were fenced
by one missing lemma — the layer factorization of the Gibbs
measure. Step S1 lands the route's first stone: the
**depth-one identification** (`ThetLogos.LatticeTransferID`).
At depth one the identification is a *symmetry* fact, not a
factorization fact: reflection pairs slice 0 with slice N−1,
and one composite symmetry — the axis reflection, reflection
after a one-step time shift — carries that pairing exactly onto
the transfer step's (0, 1) pairing, so the OS form of a slice
observable *equals* the transfer operator's quadratic form, at
general (G, ρ) and every real β, machine-checked. The layer
factorization is not consumed at this depth; it remains the
named question at depths above one (dossier
`whitepaper/gram-transfer-s1-depth-one-identification-2026-10-24.md`;
charter `whitepaper/gram-clause-transfer-matrix-scoping-2026-10-24.md`).
Stage 1b-B at general (G, ρ) remains open.

**2026-10-24 — the STEM bridge, brick B5: the zero-field
weld — the bridge's near bank is complete.** At the trivial
connection `θ ≡ 1`, the magnetic theory of B1–B3 contains
the Bridge exhibit's own theory as its zero-field special
case, end to end (`ThetLogos.BridgeMagneticWeld`). The
operator level cites B1's `magLap_one` and records its
linear and Euclidean forms; the matrix level gives
`magMat w 1` entrywise (row-sum diagonal, bare cast
conductances) and in spectral form
(`magMat_one_eq_conj`: conjugation by the rectangular weld
matrix `weldMat`, whose columns are the exhibit's cast
eigenbasis, onto `diagonal (lapEig)`). The heat level is
the eigenbasis identification, proved three agreeing
ways — on each cast eigenvector (`heatOp`'s own factor
`exp (−t • lapEig k)`), as a solution formula over ℂ, and
as a matrix identity (`magHeat_one_eq_conj`) — and the
trace welds to the exhibit datum at the exhibit's
eigenvalues (`magHeatTrace_one`). The Fiedler value is
the `θ = 1` spectral gap in the corpus's own terms: it
floors every nonzero welded eigenvalue and is attained
as one (`magMat_one_fiedler_floor`,
`magMat_one_fiedler_eigen`). One named seam, kept on the
module's face: the rectangular `weldMat` carries no
`star` in Mathlib — its adjoint is `conjTranspose`
throughout. With B1, B2, B3 and B5 landed, the bridge's
near bank is complete; remaining are B4′
(face-restricted flux-dependence; its landing leaves the
bridge at PARTIAL) and B4 (general flux-dependence —
needs cycle-space machinery the corpus does not yet
hold, a named remainder) (dossier
`whitepaper/stem-bridge-b5-zero-field-weld-2026-10-24.md`).
Finite graph bookkeeping — not Maxwell, not a
unification claim.

**2026-10-24 — the STEM bridge, brick B3: the heat
object.** B1's magnetic Laplacian now has its heat object
(`ThetLogos.BridgeMagneticHeat`): `magMat w θ`, the matrix
of `magLin w θ` in the canonical basis — tied to the
operator by proof (its `*ᵥ` action is `magLap`; its
`Matrix.toLin'` is `magLapFun`), Hermitian under B1's
hypotheses — fed to the corpus's general Hermitian heat
engine in the engine's own packaging:
`magHeat w θ t = heatKernelGen (magMat w θ) t =
exp (−t • L_{w,θ})`, with the semigroup law. The trace is
**proved equal to the datum form** `∑ i, exp (−t • λᵢ)`
over `L_{w,θ}`'s eigenvalues (`magHeatTrace_eq`) — datum,
not forged — and B2's deferred corollary lands with it at
trace level: the heat trace depends only on the gauge class
of `θ` (`magHeatTrace_gauge`, through the entrywise matrix
conjugation `magMat_gauge` and the engine's `exp_conj_star`).
`magMat` is positive semidefinite — its quadratic form is
S1's phased energy — so every `λᵢ ≥ 0`, and for `t ≥ 0` the
heat kernel contracts **at the quadratic-form level**
(`magHeat_contraction`; the operator-norm form is not
asserted — the mark is on the module's face). The
zero-field cheap half stands (at `θ ≡ 1` the matrix's
action is the exhibit's `laplacianOpC`); the full weld to
`BridgeCompletion.heatOp`'s eigenbasis form is brick B5
and is not asserted (dossier
`whitepaper/stem-bridge-b3-heat-object-2026-10-24.md`).
Bricks B4/B4′/B5 remain open. Finite graph bookkeeping —
not Maxwell, not a unification claim.

**2026-10-24 — the STEM bridge, brick B2: gauge
covariance.** B1's magnetic graph Laplacian is
gauge-covariant (`ThetLogos.BridgeMagneticGauge`): for a
vertex gauge transformation `g : V → Circle`, the conjugated
connection is forced to be `θ^g i j = g i · θ i j · (g j)⁻¹`
— the intertwining closes termwise iff `θ^g i j · g j =
g i · θ i j` — and the operator identity
`L_{w,θ^g} = U_g ∘ₗ L_{w,θ} ∘ₗ U_g*` stands
**hypothesis-free**, with `U_g*` proved the adjoint in both
senses the corpus carries. Corollaries: the phased Dirichlet
energy is gauge-invariant, and `μ` is an eigenvalue of
`L_{w,θ^g}` iff it is one of `L_{w,θ}`. The heat-trace half
of the charter's S3 belongs to brick B3 and is not asserted
(dossier
`whitepaper/stem-bridge-b2-gauge-covariance-2026-10-24.md`).
Bricks B3–B5 remain open.

**2026-10-24 — the STEM bridge, brick B1.** The
Spectral–Thermal ElectroMagnetic bridge (charter
`whitepaper/stem-bridge-scoping-2026-10-24.md`) joins the
spectral–thermal bank to the electromagnetic bank through the
heat kernel of a covariant operator; its first brick lands the
operator itself: the **magnetic graph Laplacian** `L_{w,θ}` on
the Bridge exhibit's own graph — the exhibit's conductances
unchanged, a Circle-valued U(1) connection seated in the Ohm
factor, complex potentials (`ThetLogos.BridgeMagnetic`).
Self-adjointness (S1a) and the phased energy identity (S1b)
stand, positivity stands, and at `θ ≡ 1` the operator is the
exhibit's landed `laplacianOp` verbatim (the definitional
weld; the full zero-field weld is brick B5). Finite graph
bookkeeping — not Maxwell, not a unification claim (dossier
`whitepaper/stem-bridge-b1-magnetic-laplacian-2026-10-24.md`).
Bricks B2–B5 remain open.

**2026-10-24 — gap queue Q1: the `posToSlice` marginal
identity.** `LatticeOSSpace` §7 named one unproved loose end
in its own text: the pushforward of the product Haar measure
on the strict positive half under the slice coordinatization
`posToSlice` had never been identified. It now stands
(`ThetLogos.LatticeOSMarginal`): the pushforward is the
product Haar measure on the slice — equivalently, the slice
measure at `β = 0`. A named, priced hole in a landed
module's fence, closed; the transfer route's R1/R3 rungs may
consume it (dossier
`whitepaper/gap-queue-q1-postoslice-2026-10-24.md`).

**2026-10-24 — gap queue Q2: pointwise positivity of
`T_β f`.** Stage 1b-D's dossier fenced a small hole: the
transfer operator's *form* positivity was proved, but
pointwise positivity — positive functions to positive
functions — "is not stated; it follows from the form
positivity by the standard indicator argument." That
argument is now formalized (`ThetLogos.LatticeTransferPointwise`):
a pointwise real nonnegative slice observable transfers to a
vector whose representative is a.e. real and nonnegative, at
every real `β` (dossier
`whitepaper/gap-queue-q2-pointwise-positivity-2026-10-24.md`).
Operator positivity on arbitrary vectors (the half-step
square) remains open.

**2026-10-24 — the Gram clause, transfer-matrix route R1:
the layer factorization.** The one lemma the transfer
route's two remaining gaps shared is landed
(`ThetLogos.LatticeLayerFactor`): in Stage 0's split
coordinatization, the Gibbs measure is `Z⁻¹` times the
product of the two half Gibbs-type measures — both built
from the *same* half-action function `halfActionP`, the
negative half read through the mirror — reweighted by the
layer Boltzmann factor `exp(−S₀)`, the crossing stratum's
weight. Pure finite density algebra on the landed action
split: no disintegration, and no basis expansion of the
Boltzmann weight (charter constraint D5 held; the priced
side door stays shut). The expectation-pairing and
Fubini-iteration forms the next rungs consume ship with it;
gap queue Q1's `posToSlice` was not consumed after all. The
half-step square (R2) and the depth-`N/2` identification
(R3) remain open, and Stage 1b-B at general (G, ρ) remains
open (dossier
`whitepaper/gram-transfer-r1-layer-factorization-2026-10-24.md`).

**2026-10-24 — the Gram clause, Route B (averaging).** Steps T2
(the averaging projection), T3 (word/tensor bookkeeping), T4a and
T4b (feature assembly and its mirror) stand. The word-entry closer
T4c stopped on a **proved obstruction**: a crossing plaquette's
closed-half arc is a stratum · strict · stratum sandwich, whose
monomials are occurrence (tensor) coefficients, not word entries,
so the pointwise Gram identity is false for the word-entry family
(dossier `whitepaper/gram-route-b-t4c-obstruction-2026-10-23.md`).
The repair on occurrence features landed its two halves — T4a′
(A side) and T4b′ (mirror side, sharing one strict-half feature)
(`ThetLogos.GramAssemblyOcc`, `ThetLogos.GramMirrorOcc`) — and the
closer T4c′ then stopped on a **second, deeper proved
obstruction**: the strict factor's two readings differ by the
index-pair swap (k, a) ↔ (j, i), invisible iff d = 1, so no
factored family instantiates the integrated criterion at d ≥ 2
(dossier `whitepaper/gram-route-b-t4cp-obstruction-2026-10-24.md`).
The clause at general (G, ρ) remains open. The regrouped route
was scoped, priced, and tested at its pre-registered R0 gate —
and it died there: symmetrized proportionality is false at the
T4c′ SU(2) instance (wedges 5/8 and −3/8; dossier
`whitepaper/gram-route-b-r0-obstruction-2026-10-24.md`). The
obstruction now covers the factored family and its
reflection-regrouping class; the criterion itself, Route C, and
T4a′/T4b′ stand untouched.

**2026-10-23 — the Gram clause, Route C.** The finite Gram
criterion of Stage 1b-B is proved to have a hypothesis the Wilson
weight cannot satisfy (T0); its replacement — the integrated,
series-form criterion — is proved at general (G, ρ), and
reflection positivity of the U(1) Wilson theory at every β ≥ 0 is
now T1 (`ThetLogos.LatticeGramSeries`; dossier
`whitepaper/gram-route-c-2026-10-23.md`). The clause at general
(G, ρ) remains open: Route B (averaging) is the named next brick.

**14,265 theorem declarations**\*
across 555 counted Lean modules, with whitepaper dossiers for every campaign.

\* *Theorem count and verification scope subject to reproducible build
and proof-dependency audit. Count method (adopted 2026-10-17):
theorem/lemma declarations whose keyword begins a source line at
column 0 (`^(theorem|lemma) ` on comment-stripped source) in the
program's counted modules, each verified by targeted `lake build`;
headline results additionally checked with `#print axioms` (only
`propext`, `Classical.choice`, `Quot.sound`). Sixty-seven declarations
carrying a same-line `@[simp]` attribute are not counted under this
rule — the earlier figure of fifteen was an undercount, corrected by
the full-corpus double-check sweep of 2026-10-18/19, which also
reconciled the counted chain at 116 modules (see
`whitepaper/double-check-sweep-2026-10-18.md`). Under the strict
rule (at the 2026-10-30 census an attribute-inclusive count
reads 7,586); earlier running
totals summed dossier figures made under mixed patterns — the full
reconciliation is printed in Paper v3, §0. A full proof-dependency
audit (2026-10-21/22) then inspected the complete axiom footprint of
every declaration in the counted corpus as it stood at 3,408. **As of
2026-10-30 the corpus contains zero `sorry` terms and no declaration
depends on `sorryAx`**: the seven open questions those audits named
are now posted as stated propositions (`def … : Prop`) in pin form —
`blockedQ1_physicalClock`, `blockedQ2_continuumLimit`,
`blockedQ3_threeGenerations`, `blockedQ4_closedFormGap`,
`blockedQ5_physicalDevice`, `xyz_tripotents_exist`,
`rootWeights_realized` — unproved, exactly as open as they were
(dossier: `whitepaper/sorry0-landing-2026-10-30.md`). The historical
record stands: at the 2026-10-21/22 audit, exactly seven declarations
depended on `sorryAx` — the seven tier-quarantined open obligations,
each containing its own `sorry`, with no transitive contamination of
any other declaration; a further 9–11 declarations rest on the
corpus's own explicitly stated T2 file axioms; the remaining
3,390–3,392 carry footprints inside Lean's standard three axioms
alone (report: `whitepaper/corpus-dependency-audit-2026-10-21.md`).*

## Credit

This program formalizes; it did not originate the ideas, the
problems, or most of the mathematics it verifies. The staircase is
named in [ACKNOWLEDGMENTS.md](ACKNOWLEDGMENTS.md) — Dirac, Connes,
Tomita–Takesaki, Wightman, Osterwalder–Schrader, Wilson, and the
Lean/Mathlib community among them. If this corpus is ever cited,
cite the originators first.

## The paper

**Active Cartesian Modular Dynamics: Machine-Verified Foundations**

- Current version (v4, 2026-10-25): [doi.org/10.5281/zenodo.23648050](https://doi.org/10.5281/zenodo.23648050)
- v3: [doi.org/10.5281/zenodo.23444600](https://doi.org/10.5281/zenodo.23444600)
- v2: [doi.org/10.5281/zenodo.23427964](https://doi.org/10.5281/zenodo.23427964)
- v1: [doi.org/10.5281/zenodo.23408680](https://doi.org/10.5281/zenodo.23408680)
- Author: Jeffrey Michael Gurd, Nexus Research —
  [ORCID 0009-0008-0188-5150](https://orcid.org/0009-0008-0188-5150)
- Paper license: CC BY 4.0. Code license: MIT.

## What stands (all T1 unless noted)

- **Rungs 1–8** — finite spectral triple with three-generation
  inheritance; almost-commutative product geometry; fermionic and
  bosonic Fock spaces with the CAR/CCR algebra proved. (Paper v2.)
- **Rungs 9–10** — second quantization Γ/dΓ for both statistics; the
  free Hamiltonian gap **derived**, not assumed (finite modes).
- **Standard Model match** — 3 MATCH + 1 PARTIAL, caveats *proved*,
  not hidden ([dossier](whitepaper/sm-match-2026-10-11.md)).
- **Pitch 2** — the free theory at **countably many modes**: the gap
  survives the infinite-mode limit, in the
  eigenvalue-on-finite-particle-domain sense
  ([A](whitepaper/pitch-2-campaign-a-2026-10-16.md),
  [B](whitepaper/pitch-2-campaign-b-2026-10-16.md)).
- **Pitch 3** — the program's **first interacting Hamiltonians**.
  Fermionic: complete, gap persistence proved at finite modes
  ([dossier](whitepaper/pitch-3-campaign-1-2026-10-16.md)). Bosonic:
  interaction calculus, exact diagonal gap, windowed persistence —
  with **essential self-adjointness still open and labeled as such**
  ([dossier](whitepaper/pitch-3-campaign-2-2026-10-17.md)).
- **Schrödinger dynamics** — time evolution, unitarity, picture
  equivalence; the interacting gap clusters proved invariant in time
  ([dossier](whitepaper/schrodinger-dynamics-2026-10-17.md)).
- **Rung 7 completion** — the free one-particle mass-shell measure is
  invariant under the **full restricted Lorentz group** (boosts
  discharged 2026-10-17)
  ([dossier](whitepaper/mass-shell-boost-discharge-2026-10-17.md)).
- **Bridge exhibit** — finite graph bridge algebra: L = dᵀσd,
  Kirchhoff's laws, the Fiedler variational bound
  ([dossier](whitepaper/bridge-laplacian-2026-10-17.md)).
- **Pitch 4, Stage 0** — **finite lattice gauge theory STANDS**:
  group-valued links, Wilson action, product-Haar measure, and
  **exact gauge invariance proved for every gauge transformation** —
  the corpus's first quantized gauge sector (finite lattice only;
  reflection positivity is Stage 1b, priced)
  ([dossier](whitepaper/pitch-4-stage-0-2026-10-17.md),
  [scoping](whitepaper/pitch-4-continuum-scoping-DRAFT-2026-10-17.md)).
- **Pitch 4, Stage 1a** — **lattice correlations STAND**: the Gibbs
  measure constructed, covariance and Cauchy–Schwarz proved, and
  **Elitzur's theorem**: gauge-variant insertions have expectation
  zero at every coupling, for a general gauge group
  ([dossier](whitepaper/pitch-4-stage-1a-2026-10-17.md)).
- **Pitch 4, Stage 1b-A** — **reflection structure STANDS**: the
  torus reflection built, its fixed link stratum characterized, the
  Gibbs measure proved reflection-invariant, and the Wilson action
  split S = S₊ + S₋ + S₀ across the reflection
  ([dossier](whitepaper/pitch-4-stage-1b-a-2026-10-17.md)).
- **Pitch 4, Stage 1b-B** — **reflection positivity: STANDS for
  U(1); PARTIAL at general (G, ρ)**: the Osterwalder–Schrader form
  is built in full (conjugate symmetry, sesquilinearity, exact
  kernel factorization) and positivity is **proved at zero
  coupling**. The original finite Gram criterion stands as proved,
  but its hypothesis is now **proved unsatisfiable for the Wilson
  weight** (T0, 2026-10-23); the replacement integrated
  (series-form) Gram criterion is proved at general (G, ρ), and
  the U(1) Wilson theory is **discharged at every β ≥ 0**
  (Route C). The general-group discharge is Route B — averaging
  over the stratum, no Peter–Weyl required: step T2, the
  averaging-projection lemma (the Haar average is the orthogonal
  projection onto the invariant subspace, with its finite Gram
  sum), and step T3, the word/tensor bookkeeping (crossing words
  are coefficients of the joint tensor representation, and the
  joint stratum integral is the averaging operator applied to
  it), **both landed 2026-10-23** (`ThetLogos.AveragingProjection`,
  `ThetLogos.GramWordTensor`); step T4 (assembly) remains
  ([dossier](whitepaper/pitch-4-stage-1b-b-2026-10-17.md),
  [Route C dossier](whitepaper/gram-route-c-2026-10-23.md),
  [Route B step T2 dossier](whitepaper/gram-route-b-t2-averaging-projection-2026-10-23.md),
  [Route B step T3 dossier](whitepaper/gram-route-b-t3-word-tensor-2026-10-23.md)).
- **Pitch 4, Stage 1b-C** — **the OS Hilbert space STANDS**: built
  by the time-slice L² route — the L² space of the Gibbs marginal
  measure on a time slice, at every coupling, with the vacuum vector
  (norm 1), vacuum expectation identified with the Gibbs
  expectation, and bounded slice observables acting as multiplication
  operators with adjoints by conjugation. No appeal to the open
  positivity clause: the clauses that would need it are stated
  conditionally on it, by name
  ([dossier](whitepaper/pitch-4-stage-1b-c-2026-10-17.md)).
- **Pitch 4, Stage 1b-D** — **the transfer matrix STANDS**: the
  one-step transfer operator on the Stage 1b-C space at every
  coupling — a contraction (norm ≤ 1), vacuum-fixing, self-adjoint
  at even extent, nonnegative on nonnegative observables. At zero
  coupling it is *exactly* the vacuum projection, so **the β = 0
  lattice gap is exactly 1**. The general-coupling gap is fenced
  (spectral input priced M–L); nothing in this stage routes
  through Stage 1b-B's open clause
  ([dossier](whitepaper/pitch-4-stage-1b-d-2026-10-17.md)).
- **Yukawa interaction** — **the first mixed fermion–boson
  interaction STANDS**: on the product of the fermionic and bosonic
  finite-mode stacks (made co-importable by the adag repair), a
  Yukawa-shaped coupling (fermion bilinear × boson field) with
  Wick-type calculus, explicit relative bounds, symmetry and
  sectorwise self-adjointness in Pitch 3's scoped senses, and gap
  persistence in windowed form (a band-N threshold with an explicit
  √(N+1) factor; no uniform claim — uniformity is false in
  general). Essential self-adjointness remains fenced as Pitch 3's
  priced remainder
  ([dossier](whitepaper/yukawa-interaction-2026-10-17.md)).

**Foundational results**

- **22-direction classification of the order-one commutant W₂₂** —
  `cf_kernel_classification_46_22`, zero `sorry`s, unconditional: the
  order-one constraint system admits exactly a 22-dimensional real
  solution space (10 SM + 12 exotic directions; the exotic directions
  are explicit non-claims). `lean/ThetLogos/CFKernel22.lean`.
- **Order-zero for all 144 generator pairs** — machine-checked, zero
  `sorry`s. `lean/ThetLogos/MartinettiRep.lean`.

**Background algebra (all T1)** — Weld duality (the boundary pair
algebra: idempotents, trace rigidity, resting-place theorems;
[dossier](whitepaper/weld-duality-2026-10-16.md)) · FluxTwist
(flux-twisted ring spectrum) · TritGrading (ℤ₃ grading) ·
SexagesimalClock (mod-60 CRT grading) · DiffusionDefect (the
finite diffusion law: for the 2D simple random walk, expected squared
displacement from a start (x, y) after t steps is exactly x² + y² + t —
time as the Pythagorean defect, in step units, coefficient pinned as
the walk's normalization;
[dossier](whitepaper/diffusion-defect-2026-10-18.md)) · SpectralClock
(the modular clock's master tick: a state with nondegenerate
`K = −ln ρ` spectrum of width `W` negates its widest coherence first
at exactly `t = π/W`, and at no earlier positive time;
[dossier](whitepaper/spectral-clock-2026-10-18.md)) · ThermalKernel
(the thermal spectral kernel of the modular generator, amortized mode
by mode: the diagonal heat kernel e^{−tK} has the semigroup law, its
trace is the sum of the modes' exponential schedules, each mode's
total payment over all time is exactly 1/λ, and at unit time the
kernel IS the state, e^{−K} = ρ; finite, diagonal case;
[dossier](whitepaper/thermal-kernel-2026-10-18.md)) · WindingRing
(winding numbers on a finite phase ring, as integer bookkeeping:
compound winding is addition in ℤ; a slip — one edge gaining a full
turn of ticks — raises the winding by exactly 1 while leaving every
visible phase unchanged modulo the turn; re-gauging a lift by
anything periodic cannot move it, so winding changes only at slips;
and winding 0 does not imply trivial, by an in-module counterexample;
cabinet tier — not an Abrikosov vortex, no knots, no continuum claim;
[dossier](whitepaper/winding-ring-2026-10-21.md)) · FibonacciReturn
(the golden angle against Fibonacci step counts: after F_{n+2}
golden-angle steps the signed residual from F_n whole turns is
exactly 2πψ^{n+2} — alternating in sign, shrinking geometrically,
tending to 0 — and exact finite return is FALSE for every n, the
kill proved in the same module; one scalar phase, no mass law, the
φ-tower kill untouched;
[dossier](whitepaper/fibonacci-return-2026-10-21.md)) · NoCloning
(qubit gates and the finite no-cloning theorem: any cloning datum
forces every inner product to be 0 or 1, and the pair |0⟩, |+⟩ with
inner product 1/√2 kills every cloning datum on ℂ²; Pauli X/Y/Z and
Hadamard verified unitary with their key actions; a stage theorem —
the composite pairing law is assumed, not derived;
[dossier](whitepaper/no-cloning-2026-10-21.md)) · HermitianReduction
(the general-Hermitian reduction: the shared remainder of the
resonance, clock, and kernel bricks discharged — for a general
Hermitian K, the spectrum, heat-kernel trace schedule, summed
payoff, stationarity, and master tick with firstness transport
along the spectral decomposition, the clock's statements in the
eigenbasis; the non-diagonal e^{−K} = ρ jewel and original-basis
entries are named remainders, not claimed;
[dossier](whitepaper/hermitian-reduction-2026-10-21.md)) ·
ThermalPreCompensation (the thermal instance of the
pre-compensation question: coherences damped by a factor of the
spectral gap; a target is exactly pre-compensable iff its
de-amplified candidate is a density matrix — positivity is the
whole question — and the maximally coherent pair across the
widest gap never is, its negative direction exactly
1 − exp(β · spectralWidth): the width prices the tooth; the
density theorem carries its gap-kernel positivity hypothesis on
its face, and the flow's own cosine factor is unconditional;
[dossier](whitepaper/thermal-pre-compensation-2026-10-21.md)). Theories intake, Round 1:
KMS/Tomita–Takesaki and classical Yang–Mills FIT at the finite level;
continuum claims NO-FIT, on record
([dossier](whitepaper/theories-intake-2026-10-11.md)).

**Exhibit (numerical, not a theorem)** — the
[vacuum portrait](exhibits/vacuum-portrait/EXHIBIT.md): six
portraits sampled from this corpus's own Stage 0/1a U(1) Gibbs
measure on a 6⁴ torus; reproducibility verified by an independent
byte-identical rerun
([shipment note](exhibits/vacuum-portrait/SHIPMENT-2026-10-18.md)).

## Not claimed

- **Not claimed: the continuum limit, interacting 4D QFT, the
  Yang–Mills mass gap.**
- Parts of any official Clay Millennium statement closed by this
  program: **0**. Yang–Mills is the program's horizon, not a result.
- The gap results above are finite-mode / finite-lattice statements in
  the eigenvalue sense stated in their dossiers — scaffolding toward
  the continuum problem, not the continuum problem solved.
- Masses and couplings in the Standard Model match are labeled inputs,
  not predictions.

## Verify it yourself

```bash
cd lean
export PATH="$HOME/.elan/bin:$PATH"
lake build ThetLogos.BridgeLaplacian   # any module, targeted build
```

Headline theorems carry `#print axioms` checks in their dossiers
(standard three axioms only). Tiers: **T1** machine-checked proof ·
**T2** axiomatized input, labeled · **T5** quarantined speculation ·
**KILL** tested and refuted, published as a result · **FRONTIER**
open, obstruction named. Strict rule: Theorem ≠ Simulation ≠
Experiment ≠ Device. (Numerical engines live in `python/` and are
numerical-tier, not proofs.)

## License

MIT — see [LICENSE](LICENSE).

## Support this research

Independent research, no institutional funding. Donations are voluntary
and never a toll — the work is free for everyone, forever:

- **Cash App:** [$Gurd888](https://cash.app/$Gurd888)

— Jeffrey Michael Gurd, Nexus Research

## Clone it — and bring an idea

The repo is public and free to clone, forever: github.com/jeffgurd888/thet-logos. And the door opens both ways — if you have an idea you believe belongs in this system, bring it: in the comments, an issue, a pull request. It gets the same treatment our own ideas get: stated precisely, tiered honestly, tested against the kernel. What survives is a theorem; what doesn't is a published kill — and here, a kill is a result, not a rejection. Tested and trued, in the open, either way.

On GitHub, the doors are an Issue (state the idea as precisely as you can) or a Pull Request (state it in Lean, against a pin). Either way the verdict lands in the open: the epistemic ledger in this repo is where landings and kills are recorded.
