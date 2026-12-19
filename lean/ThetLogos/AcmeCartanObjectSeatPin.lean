import Mathlib.Tactic
import ThetLogos.GibbsGenerationHingeSeatPin
import ThetLogos.GibbsChannelPin
import ThetLogos.WeightRelativeEntropyPin
import ThetLogos.GibbsChannelFlowPin
import ThetLogos.ThermalizationBridgePin

/-!
# ThetLogos.AcmeCartanObjectSeatPin — ACME's Cartan object, seated (MT-GPE-1, Reading 2, Seat 2A)

Commissioned by Zero's order of 2026-12-18 19:05 EST ("we need
the Cartan object at a seat"), scoped the same day
(`~/workspace/proactivity/scope-mt-gpe-1-cartan-object-at-a-seat-2026-12-18.md`),
and built under Zero's ruling on chair **P-GPE-1** (2026-12-18
19:09 EST): **both** Cartans are built, as **two separately
named objects**. This brick is Reading 2's object — the object
inside **Active Cartan Modular Entropy** — and its name is
ACME's own: `AcmeCartanObject`. The Cartan-geometry object is
a parallel lane's territory; nothing here touches it, and the
unqualified word "Cartan" is spent by neither lane alone
(Precision of Vocabulary).

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, dials
move 0.**

## What this brick is

Until this brick, the word "Cartan" in the ACME line occurred
only inside ACME's expansion sentence on module faces
(`GibbsChannelPin:18` and its siblings): the name denoted
nothing in its own line. This brick seats the referent, at the
finite seat of ledger 434 (`GibbsGenerationHingeSeatPin`,
`Fin 4` configurations, Gibbs weights `q^E`):

- **The object** (declaration 1): a structure carrying the
  seat's positive Gibbs **weight** and a **conjugation** `J`
  on pair functions, where `J` is carried by its *role* — the
  exact hypotheses of ledger 434's uniqueness theorem (P1):
  additive, anti-linear, exchanging the algebra and mirror
  actions, fixing the pair-unit. The object's state is the
  weight's normalization (a probability weight, declaration
  4); its modular **twist**, inverse twist, and Gibbs
  functional are *defined from the object* (declarations
  8–10), not carried as fields.
- **The hinge is forced** (declaration 3, NEW): every
  `AcmeCartanObject`'s conjugation *is* ledger 434's `gghJ`,
  by 434's own uniqueness theorem, cited — the object cannot
  wear a private mirror.
- **The canonical inhabitant** (declaration 2): the object
  built from 434's data (weight `gghW q`, conjugation
  `gghJ`). Its twist, inverse twist, functional, and state
  *are* 434's `gghKappa`, `gghDelta`, `gghPhi`, `gghP`
  (declarations 11–13, identifications), and its **structure
  equation** (declaration 14) is 434's KMS package — state
  invariance under the twist, the finite KMS boundary
  identity, the hinge flipping the twist — cited from 434,
  never re-proved (K-ACME-DUP).
- **The defect** (declarations 15–25, NEW data, NEW
  theorems): the object's entropy production of a channel
  step. For a stochastic channel `T`, form the **forward
  joint** `F(i,j) = p i · T j i` and the **reversed joint**
  `R(i,j) = p j · T i j` on the pair space (both probability
  weights, declarations 17–18). The object's defect is
  `σ(T) = D(F ‖ R) + (one-way flux mass)`: the relative
  entropy of the forward joint against the reversed joint,
  **plus** the forward flux whose reverse is absent
  (`∑_{R k = 0} F k`). The second term is not decoration:
  Lean's total log convention (`log 0 = 0`) silently drops
  exactly that flux from `D(F ‖ R)`, and without it the
  vanishing criterion below is false (a one-way channel
  would read as flat). Counted explicitly, the criterion is
  exact, and it is the scope's 2A-2:
  **`σ(T) = 0 ↔ DetailedBalance T p`** (declaration 25),
  with `σ(T) ≥ 0` for every stochastic channel
  (declaration 24). Both sides are inhabited (declarations
  26–27): the swap relabeling at `q ≠ 1` has `σ > 0`; the
  heat-bath channel has `σ = 0`.
- **The S2 weld** (declarations 28–30): the object's entropy
  flow is S2's `channelFlow` (ledger 251, the F-REL form
  Zero ruled on P-S2-1, 2026-12-10) evaluated at the
  object's state — a function of the object. On the object's
  flat channels (detailed balance) the flow vanishes
  (declaration 29: `detailedBalance_fixes` + `relEntropyW_self`,
  cited). **Disclosure, plain:** the MT-GPE-1 scope's
  inventory called S2 "unbuilt"; that was stale when written
  — S2's definition has stood since ledger 251. This brick
  does **not** discharge S2's definition and does not claim
  to; it evaluates S2 at the object and proves the vanishing
  weld. The converse weld (flow `= 0` → the channel fixes
  the state) would need the zero-iff orientation of
  `relEntropyW` (`D(w‖v) = 0 ↔ w = v`), which is **not**
  in-tree — `GibbsChannelFlowPin` carded it as a name-bet;
  it is not claimed here.

## The pre-registered kill, and how it was tested

- **K-GPE2-RENAMING (the sharp kill for 2A):** fires if the
  object is 434's hinge data re-badged — same fields, no new
  data, no new theorem. **It does not fire.** The object's
  σ — the joint-flux defect of declarations 15–19 — is data
  434 does not contain (434 has no channels, no joints, no
  relative entropy), and declarations 20–27 and 29–31 are
  new theorems proved here, not re-exports. What *is* 434's
  (the hinge, the twist, the KMS package) enters only by
  the uniqueness weld (declaration 3) and by citation
  (declaration 14), which is the opposite of re-badging:
  the object's new content is exactly the part 434 lacks.
- **K-GPE2-FLAT-EVERYWHERE:** fires if σ ≡ 0 across the
  object's channel class. The class here is **all**
  stochastic channels — no support restriction was needed,
  because the one-way flux term keeps the criterion exact
  at channels with zero entries — and declaration 26
  exhibits a channel with σ > 0. Does not fire.
- **K-ACME2-CONTACT (standing):** nothing here is modular /
  Tomita–Takesaki theory, and nothing discharges the
  Second-Law Layer Ruling. The σ of this brick is the
  *object's defect*, a finite joint-flux quantity; it is
  not SL-1's `entropyProduction` and not the operative
  statement. MT-ACME-1 stays FRONTIER.

## Fences

Finite seat only (`Fin 4`, weight form). No continuum
thermodynamics, no density-form entropy, no Élie Cartan
geometry (that is the other object's name to carry, under
its own qualifier), no GR, no Einstein content: MT-GPE-2
is untouched in either direction, and K-CPEC-EINSTEIN-RESTATE
bars citing this object as progress toward it. Landed facts
are cited, never re-proved (K-ACME-DUP): 434's hinge package,
S1's channels, REL-1's relative entropy, S2's flow, BR-T's
detailed balance and heat-bath card.
-/

namespace ThetLogos

/-! ## (a) The object and its canonical inhabitant -/

/-- **The ACME Cartan object at the finite seat**
(declaration 1, definition): the object inside Active
Cartan Modular Entropy, seated on ledger 434's `Fin 4`
configuration space. Its data are a positive Gibbs
**weight** and a **conjugation** on pair functions carried
by its role — the hypotheses of ledger 434's uniqueness
theorem `gghJ_unique`: additive, anti-linear (conjugating
scalars), exchanging the algebra action `gghLeft` with the
mirror action `gghRight`, and fixing the pair-unit. A
definition; it asserts nothing beyond the role clauses,
and declaration 3 shows the role already forces the
conjugation to be 434's hinge. -/
structure AcmeCartanObject where
  /-- The seat's Gibbs weight function (unnormalized). -/
  weight : Fin 4 → ℝ
  /-- The weight is positive at every configuration. -/
  weight_pos : ∀ i, 0 < weight i
  /-- The object's modular conjugation on pair functions. -/
  conj : (Fin 4 → Fin 4 → ℂ) → (Fin 4 → Fin 4 → ℂ)
  /-- The conjugation is an involution. -/
  conj_involutive : ∀ F, conj (conj F) = F
  /-- The conjugation is additive. -/
  conj_add : ∀ F G, conj (F + G) = conj F + conj G
  /-- The conjugation is anti-linear: it conjugates
  scalars. -/
  conj_smul : ∀ (c : ℂ) (F), conj (c • F) = (star c) • conj F
  /-- The conjugation exchanges the algebra action with
  the mirror action (left face). -/
  conj_left : ∀ (a : Fin 4 → ℂ) (F),
    conj (gghLeft a F) = gghRight (fun i => star (a i)) (conj F)
  /-- The conjugation exchanges the mirror action with
  the algebra action (right face). -/
  conj_right : ∀ (b : Fin 4 → ℂ) (F),
    conj (gghRight b F) = gghLeft (fun i => star (b i)) (conj F)
  /-- The conjugation fixes the pair-unit. -/
  conj_one : conj (fun _ _ => (1 : ℂ)) = (fun _ _ => (1 : ℂ))

/-- **The canonical inhabitant** (declaration 2,
definition): the `AcmeCartanObject` built from ledger
434's own data at parameter `q` (read `q = e^{-β}`) —
weight `gghW q`, conjugation `gghJ`. Every role clause is
discharged by a ledger-434 theorem, cited on the spot. -/
def acmeCartanObjectOfGibbs (q : ℝ) (hq : 0 < q) :
    AcmeCartanObject where
  weight := gghW q
  weight_pos := fun i => gghW_pos q hq i
  conj := gghJ
  conj_involutive := gghJ_involutive
  conj_add := gghJ_add
  conj_smul := gghJ_smul
  conj_left := gghJ_left
  conj_right := gghJ_right
  conj_one := by
    funext i j
    simp [gghJ]

/-- **The hinge is forced** (declaration 3, NEW — proved):
every `AcmeCartanObject`'s conjugation is ledger 434's
hinge `gghJ`. The object's role clauses are exactly the
hypotheses of 434's uniqueness theorem (P1), so the
object cannot carry a private mirror: whatever satisfies
the role *is* the hinge. Cited, never re-proved: the
content is `gghJ_unique`; the weld — that the object's
face is among its hypotheses — is this brick's. -/
theorem acmeCartanObject_conj_eq_gghJ (O : AcmeCartanObject) :
    O.conj = gghJ := by
  funext F
  exact gghJ_unique O.conj O.conj_add O.conj_smul O.conj_left
    O.conj_right O.conj_one F

/-! ## (b) The object's state -/

/-- **The object's state** (declaration 4, definition):
the normalization of the object's weight — the Gibbs
probability of the seat, as a function of the object. -/
noncomputable def AcmeCartanObject.state (O : AcmeCartanObject) :
    Fin 4 → ℝ :=
  fun i => O.weight i / ∑ j, O.weight j

/-- **The object's state is at full support**
(declaration 5, proved): every configuration carries
positive state weight — the weight is positive and the
normalizing sum is positive and finite. -/
theorem acmeCartanState_pos (O : AcmeCartanObject) (i : Fin 4) :
    0 < O.state i := by
  have hS : (0 : ℝ) < ∑ j, O.weight j :=
    Finset.sum_pos (fun j _ => O.weight_pos j) Finset.univ_nonempty
  show 0 < O.weight i / ∑ j, O.weight j
  exact div_pos (O.weight_pos i) hS

/-- **The object's state is a probability weight**
(declaration 6, proved): nonnegative by declaration 5,
and the normalized weights sum to `1` by the definition
of the normalization. -/
theorem acmeCartanState_isProbWeight (O : AcmeCartanObject) :
    IsProbWeight O.state := by
  have hS : (0 : ℝ) < ∑ j, O.weight j :=
    Finset.sum_pos (fun j _ => O.weight_pos j) Finset.univ_nonempty
  constructor
  · intro i
    exact (acmeCartanState_pos O i).le
  · show (∑ i, O.weight i / ∑ j, O.weight j) = 1
    rw [← Finset.sum_div, div_self (ne_of_gt hS)]

/-- **The canonical object's state is 434's Gibbs
probability** (declaration 7, proved): at the canonical
inhabitant, the object's state is `gghP q` — the
normalization of `gghW q` by the partition sum `gghZ q`,
by 434's own definitions. -/
theorem acmeCartanObjectOfGibbs_state (q : ℝ) (hq : 0 < q) :
    (acmeCartanObjectOfGibbs q hq).state = gghP q := by
  funext i
  show gghW q i / ∑ j, gghW q j = gghW q i / gghZ q
  rfl

/-! ## (c) The object's flow data and structure equation -/

/-- **The object's modular twist** (declaration 8,
definition): the finite modular flow of the object's
state, as a function of the object —
`twist F i j = (weight j / weight i) · F i j`, the same
shape as ledger 434's `gghKappa`, read off the object's
own weight. -/
noncomputable def AcmeCartanObject.twist (O : AcmeCartanObject)
    (F : Fin 4 → Fin 4 → ℂ) : Fin 4 → Fin 4 → ℂ :=
  fun i j => ((O.weight j / O.weight i : ℝ) : ℂ) * F i j

/-- **The object's inverse twist** (declaration 9,
definition): the twist with the weight ratio flipped,
the shape of ledger 434's `gghDelta`. -/
noncomputable def AcmeCartanObject.twistInv (O : AcmeCartanObject)
    (F : Fin 4 → Fin 4 → ℂ) : Fin 4 → Fin 4 → ℂ :=
  fun i j => ((O.weight i / O.weight j : ℝ) : ℂ) * F i j

/-- **The object's Gibbs functional** (declaration 10,
definition): `φ F = ∑ i, weight i · F i i`, the shape of
ledger 434's `gghPhi`, read off the object's weight. -/
noncomputable def AcmeCartanObject.phi (O : AcmeCartanObject)
    (F : Fin 4 → Fin 4 → ℂ) : ℂ :=
  ∑ i, (O.weight i : ℂ) * F i i

/-- **The canonical object's twist is 434's twist**
(declaration 11, proved): the identification is
definitional — the canonical weight is `gghW q`, and the
two definitions have the same body. -/
theorem acmeCartanObjectOfGibbs_twist (q : ℝ) (hq : 0 < q) :
    (acmeCartanObjectOfGibbs q hq).twist = gghKappa q := by
  funext F i j
  rfl

/-- **The canonical object's inverse twist is 434's
inverse twist** (declaration 12, proved): definitional,
as declaration 11. -/
theorem acmeCartanObjectOfGibbs_twistInv (q : ℝ) (hq : 0 < q) :
    (acmeCartanObjectOfGibbs q hq).twistInv = gghDelta q := by
  funext F i j
  rfl

/-- **The canonical object's functional is 434's
functional** (declaration 13, proved): definitional, as
declaration 11. -/
theorem acmeCartanObjectOfGibbs_phi (q : ℝ) (hq : 0 < q) :
    (acmeCartanObjectOfGibbs q hq).phi = gghPhi q := by
  funext F
  rfl

/-- **The structure equation of the canonical object**
(declaration 14, proved by citation): the object's own
law, in three clauses — (i) the object's state is
invariant under its flow: `φ (twist F) = φ F`; (ii) the
**KMS condition**: `φ (twist F * G) = φ (G * F)` for the
pair-function product `gghMul`; (iii) the object's
conjugation flips its twist to the inverse twist:
`J (twist F) = twistInv (J F)`. Each clause is a
ledger-434 theorem (`gghPhi_kappa`, `gghKMS`,
`gghJ_kappa`) transported across declarations 11–13 and
declaration 3 — cited, never re-proved (K-ACME-DUP).
This is the scope's 2A-1, stated as a law of the object:
the flow preserves the state, and the KMS identity is
the object's structure equation. -/
theorem acmeCartan_structure_equation (q : ℝ) (hq : 0 < q)
    (F G : Fin 4 → Fin 4 → ℂ) :
    (acmeCartanObjectOfGibbs q hq).phi
        ((acmeCartanObjectOfGibbs q hq).twist F)
      = (acmeCartanObjectOfGibbs q hq).phi F
    ∧ (acmeCartanObjectOfGibbs q hq).phi
        (gghMul ((acmeCartanObjectOfGibbs q hq).twist F) G)
      = (acmeCartanObjectOfGibbs q hq).phi (gghMul G F)
    ∧ (acmeCartanObjectOfGibbs q hq).conj
        ((acmeCartanObjectOfGibbs q hq).twist F)
      = (acmeCartanObjectOfGibbs q hq).twistInv
        ((acmeCartanObjectOfGibbs q hq).conj F) := by
  have hconj : (acmeCartanObjectOfGibbs q hq).conj = gghJ :=
    acmeCartanObject_conj_eq_gghJ _
  rw [acmeCartanObjectOfGibbs_phi, acmeCartanObjectOfGibbs_twist,
    acmeCartanObjectOfGibbs_twistInv, hconj]
  exact ⟨gghPhi_kappa q hq F, gghKMS q hq F G, gghJ_kappa q hq F⟩

/-! ## (d) The defect: joint fluxes and entropy production -/

/-- **The forward joint** (definition): for a channel
`T`, the probability of the forward path `i → j` under
the object's state: `F(i, j) = p i · T j i`, a weight on
the pair space. -/
noncomputable def AcmeCartanObject.forwardJoint (O : AcmeCartanObject)
    (T : Fin 4 → Fin 4 → ℝ) : Fin 4 × Fin 4 → ℝ :=
  fun k => O.state k.1 * T k.2 k.1

/-- **The reversed joint** (definition): the probability
of the reversed path, read against the same dynamics:
`R(i, j) = p j · T i j`. Detailed balance is exactly the
statement `F = R` (BR-T's `DetailedBalance`, cited). -/
noncomputable def AcmeCartanObject.reversedJoint (O : AcmeCartanObject)
    (T : Fin 4 → Fin 4 → ℝ) : Fin 4 × Fin 4 → ℝ :=
  fun k => O.state k.2 * T k.1 k.2

/-- **The forward joint is a probability weight**
(proved): nonnegativity is termwise; the total is
`∑ i, p i · (∑ j, T j i) = ∑ i, p i = 1` by the channel's
column-sum clause (S1, cited). -/
theorem acmeCartanForwardJoint_isProbWeight (O : AcmeCartanObject)
    (T : Fin 4 → Fin 4 → ℝ) (hT : IsStochasticChannel T) :
    IsProbWeight (O.forwardJoint T) := by
  constructor
  · intro k
    exact mul_nonneg ((acmeCartanState_isProbWeight O).1 k.1)
      (hT.1 k.2 k.1)
  · show (∑ k : Fin 4 × Fin 4, O.state k.1 * T k.2 k.1) = 1
    rw [Fintype.sum_prod_type]
    calc (∑ i, ∑ j, O.state i * T j i)
        = ∑ i, O.state i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.mul_sum, hT.2 i, mul_one]
      _ = 1 := (acmeCartanState_isProbWeight O).2

/-- **The reversed joint is a probability weight**
(proved): the total is
`∑ j, p j · (∑ i, T i j) = ∑ j, p j = 1` — the same
column-sum clause, read along the reversed path. -/
theorem acmeCartanReversedJoint_isProbWeight (O : AcmeCartanObject)
    (T : Fin 4 → Fin 4 → ℝ) (hT : IsStochasticChannel T) :
    IsProbWeight (O.reversedJoint T) := by
  constructor
  · intro k
    exact mul_nonneg ((acmeCartanState_isProbWeight O).1 k.2)
      (hT.1 k.1 k.2)
  · show (∑ k : Fin 4 × Fin 4, O.state k.2 * T k.1 k.2) = 1
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc (∑ j, ∑ i, O.state j * T i j)
        = ∑ j, O.state j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [← Finset.mul_sum, hT.2 j, mul_one]
      _ = 1 := (acmeCartanState_isProbWeight O).2

/-- **The object's entropy production of a channel**
(definition): the defect of the object at a channel
`T` —
`σ(T) = D(F ‖ R) + ∑_{R k = 0} F k`,
the relative entropy of the forward joint against the
reversed joint (REL-1's `relEntropyW`, cited), plus the
**one-way flux mass**: forward flux whose reverse is
absent. The second term is load-bearing, not decorative:
Lean's total log convention makes `D(F ‖ R)` read a
one-way flux as `0`, so without it the vanishing
criterion of declaration `acmeCartanSigma_eq_zero_iff`
would be false. With it, the criterion is exact. -/
noncomputable def AcmeCartanObject.sigma (O : AcmeCartanObject)
    (T : Fin 4 → Fin 4 → ℝ) : ℝ :=
  relEntropyW (O.forwardJoint T) (O.reversedJoint T)
    + ∑ k ∈ Finset.univ.filter (fun k => O.reversedJoint T k = 0),
        O.forwardJoint T k

/-- **Relative entropy reads only the supported part**
(generic lemma, proved): for weights `F, R` with `R`
nonnegative, `D(F ‖ R)` is the sum over the support of
`R` alone — off the support, `F k · log (F k / 0) = 0` by
the total log convention. This is the precise sense in
which the one-way flux is invisible to `D`, and why
`sigma` carries its second term. -/
theorem acmeCartanRelEntropyW_eq_sum_pos {ι : Type*} [Fintype ι]
    {F R : ι → ℝ} (hR : ∀ k, 0 ≤ R k) :
    relEntropyW F R
      = ∑ k ∈ Finset.univ.filter (fun k => 0 < R k),
          F k * Real.log (F k / R k) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k => 0 < R k) (fun k => F k * Real.log (F k / R k))
  have hzero : (∑ k ∈ Finset.univ.filter (fun k => ¬ 0 < R k),
      F k * Real.log (F k / R k)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk0 : R k = 0 :=
      le_antisymm (le_of_not_gt (Finset.mem_filter.mp hk).2) (hR k)
    rw [hk0, div_zero, Real.log_zero, mul_zero]
  show (∑ k, F k * Real.log (F k / R k)) = _
  rw [← hsplit, hzero, add_zero]

/-- **The production is a sum of brackets** (generic
lemma, proved): for probability weights `F, R`, the
production `D(F ‖ R) + (one-way flux mass)` equals the
sum over the support of `R` of the brackets
`F k · log (F k / R k) − (F k − R k)`. The arithmetic is
the two total-mass identities: the supported part of
`R` carries mass `1`, and the supported part of `F`
carries mass `1 − (one-way flux mass)`. -/
theorem acmeCartan_production_eq_bracket_sum {ι : Type*} [Fintype ι]
    {F R : ι → ℝ} (hF : IsProbWeight F) (hR : IsProbWeight R) :
    relEntropyW F R
        + ∑ k ∈ Finset.univ.filter (fun k => R k = 0), F k
      = ∑ k ∈ Finset.univ.filter (fun k => 0 < R k),
          (F k * Real.log (F k / R k) - (F k - R k)) := by
  have hfilter : Finset.univ.filter (fun k => R k = 0)
      = Finset.univ.filter (fun k => ¬ 0 < R k) := by
    apply Finset.filter_congr
    intro k _
    constructor
    · intro h
      rw [h]
      exact lt_irrefl 0
    · intro h
      exact le_antisymm (le_of_not_gt h) (hR.1 k)
  have hRsum : (∑ k ∈ Finset.univ.filter (fun k => 0 < R k), R k)
      = 1 := by
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k => 0 < R k) R
    have hz : (∑ k ∈ Finset.univ.filter (fun k => ¬ 0 < R k),
        R k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      exact le_antisymm
        (le_of_not_gt (Finset.mem_filter.mp hk).2) (hR.1 k)
    rw [hz, add_zero] at h
    rw [h]
    exact hR.2
  have hFsum : (∑ k ∈ Finset.univ.filter (fun k => 0 < R k), F k)
      = 1 - ∑ k ∈ Finset.univ.filter (fun k => R k = 0), F k := by
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k => 0 < R k) F
    rw [← hfilter] at h
    have htot : (∑ k ∈ Finset.univ.filter (fun k => 0 < R k), F k)
        + ∑ k ∈ Finset.univ.filter (fun k => R k = 0), F k = 1 :=
      h.trans hF.2
    linarith
  rw [acmeCartanRelEntropyW_eq_sum_pos hR.1, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, hFsum, hRsum]
  ring

/-- **A production bracket is nonnegative** (proved):
for `a ≥ 0` and `b > 0`,
`a · log (a / b) − (a − b) ≥ 0` — the Gibbs inequality
in bracket form: `log (b / a) ≤ b / a − 1`
(`Real.log_le_sub_one_of_pos`), negated and scaled. -/
theorem acmeCartan_bracket_nonneg {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) :
    0 ≤ a * Real.log (a / b) - (a - b) := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_div, Real.log_zero, zero_mul, zero_sub,
      sub_neg_eq_add, zero_add]
    exact hb.le
  · have h1 : Real.log (b / a) ≤ b / a - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hb ha')
    have h2 : Real.log (a / b) = - Real.log (b / a) := by
      rw [Real.log_div (ne_of_gt ha') (ne_of_gt hb),
        Real.log_div (ne_of_gt hb) (ne_of_gt ha')]
      ring
    have h3 : a * (b / a) = b := by field_simp
    have h4 : a * Real.log (b / a) ≤ a * (b / a - 1) :=
      mul_le_mul_of_nonneg_left h1 ha
    rw [mul_sub, h3, mul_one] at h4
    rw [h2]
    linarith

/-- **A production bracket vanishes exactly at balance**
(proved): for `a ≥ 0` and `b > 0`,
`a · log (a / b) − (a − b) = 0 ↔ a = b` — the strict
Gibbs inequality (`Real.log_lt_sub_one_of_pos`) at
`b / a ≠ 1`. This is the pointwise heart of the
object's vanishing criterion. -/
theorem acmeCartan_bracket_eq_zero_iff {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) :
    a * Real.log (a / b) - (a - b) = 0 ↔ a = b := by
  constructor
  · intro h
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_div, Real.log_zero, zero_mul, zero_sub,
        sub_neg_eq_add, zero_add] at h
      exact absurd h (ne_of_gt hb)
    · by_contra hne
      have hba : b / a ≠ 1 := by
        intro hh
        apply hne
        have h2 := (div_eq_iff (ne_of_gt ha')).mp hh
        linarith
      have h1 : Real.log (b / a) < b / a - 1 :=
        Real.log_lt_sub_one_of_pos (div_pos hb ha') hba
      have h2 : Real.log (a / b) = - Real.log (b / a) := by
        rw [Real.log_div (ne_of_gt ha') (ne_of_gt hb),
          Real.log_div (ne_of_gt hb) (ne_of_gt ha')]
        ring
      have h3 : a * (b / a) = b := by field_simp
      have h4 : a * Real.log (b / a) < a * (b / a - 1) :=
        mul_lt_mul_of_pos_left h1 ha'
      rw [mul_sub, h3, mul_one] at h4
      rw [h2] at h
      linarith
  · intro h
    rw [h, div_self (ne_of_gt hb), Real.log_one, mul_zero,
      sub_self, sub_zero]

/-- **The defect is nonnegative** (proved): for every
stochastic channel `T`, `0 ≤ σ(T)` — the bracket sum of
`acmeCartan_production_eq_bracket_sum` is a sum of
nonnegative brackets. This is a sign theorem for the
*object's defect*, proved here; it is not SL-1's
operative statement and does not discharge the
Second-Law Layer Ruling (K-ACME2-CONTACT). -/
theorem acmeCartanSigma_nonneg (O : AcmeCartanObject)
    (T : Fin 4 → Fin 4 → ℝ) (hT : IsStochasticChannel T) :
    0 ≤ O.sigma T := by
  have hsig : O.sigma T
      = relEntropyW (O.forwardJoint T) (O.reversedJoint T)
        + ∑ k ∈ Finset.univ.filter
            (fun k => O.reversedJoint T k = 0),
            O.forwardJoint T k := rfl
  rw [hsig, acmeCartan_production_eq_bracket_sum
    (acmeCartanForwardJoint_isProbWeight O T hT)
    (acmeCartanReversedJoint_isProbWeight O T hT)]
  apply Finset.sum_nonneg
  intro k hk
  exact acmeCartan_bracket_nonneg
    ((acmeCartanForwardJoint_isProbWeight O T hT).1 k)
    (Finset.mem_filter.mp hk).2

/-- **The vanishing criterion — the object's flatness
law** (proved; the scope's 2A-2): for every stochastic
channel `T`,
`σ(T) = 0 ↔ DetailedBalance T (state of O)`.
Forward: the bracket sum vanishes, so every bracket on
the support of `R` vanishes, so `F = R` there by the
pointwise criterion; the relative entropy then vanishes
termwise, so the one-way flux mass — what remains of
`σ` — is `0`, so `F = 0 = R` off the support as well.
Backward: detailed balance *is* `F = R` (BR-T's
definition, read on the joints), and both terms of `σ`
vanish — the relative entropy by `relEntropyW_self`,
the one-way mass because `F` vanishes wherever `R`
does. -/
theorem acmeCartanSigma_eq_zero_iff (O : AcmeCartanObject)
    (T : Fin 4 → Fin 4 → ℝ) (hT : IsStochasticChannel T) :
    O.sigma T = 0 ↔ DetailedBalance T O.state := by
  have hF := acmeCartanForwardJoint_isProbWeight O T hT
  have hR := acmeCartanReversedJoint_isProbWeight O T hT
  have hsig : O.sigma T
      = relEntropyW (O.forwardJoint T) (O.reversedJoint T)
        + ∑ k ∈ Finset.univ.filter
            (fun k => O.reversedJoint T k = 0),
            O.forwardJoint T k := rfl
  constructor
  · intro hσ
    have hnn : ∀ k ∈ Finset.univ.filter
          (fun k => 0 < O.reversedJoint T k),
        0 ≤ O.forwardJoint T k
            * Real.log (O.forwardJoint T k / O.reversedJoint T k)
          - (O.forwardJoint T k - O.reversedJoint T k) := by
      intro k hk
      exact acmeCartan_bracket_nonneg (hF.1 k)
        (Finset.mem_filter.mp hk).2
    have hbrack : (∑ k ∈ Finset.univ.filter
          (fun k => 0 < O.reversedJoint T k),
          (O.forwardJoint T k
            * Real.log (O.forwardJoint T k / O.reversedJoint T k)
            - (O.forwardJoint T k - O.reversedJoint T k))) = 0 := by
      rw [← acmeCartan_production_eq_bracket_sum hF hR, ← hsig]
      exact hσ
    have hb0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hbrack
    have hFRpos : ∀ k, 0 < O.reversedJoint T k →
        O.forwardJoint T k = O.reversedJoint T k := by
      intro k hk
      exact (acmeCartan_bracket_eq_zero_iff (hF.1 k) hk).mp
        (hb0 k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩))
    have hrel : relEntropyW (O.forwardJoint T) (O.reversedJoint T)
        = 0 := by
      rw [acmeCartanRelEntropyW_eq_sum_pos hR.1]
      apply Finset.sum_eq_zero
      intro k hk
      have hkR : 0 < O.reversedJoint T k :=
        (Finset.mem_filter.mp hk).2
      rw [hFRpos k hkR, div_self (ne_of_gt hkR), Real.log_one,
        mul_zero]
    have hS : (∑ k ∈ Finset.univ.filter
        (fun k => O.reversedJoint T k = 0),
        O.forwardJoint T k) = 0 := by
      rw [hσ, hrel] at hsig
      linarith
    have hFR : O.forwardJoint T = O.reversedJoint T := by
      funext k
      rcases eq_or_lt_of_le (hR.1 k) with h | h
      · have hk0 : O.forwardJoint T k = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg
            (fun k _ => hF.1 k)).mp hS k
            (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h.symm⟩)
        rw [hk0]
        exact h
      · exact hFRpos k h
    intro i j
    exact congrFun hFR (i, j)
  · intro hDB
    have hFR : O.forwardJoint T = O.reversedJoint T := by
      funext k
      obtain ⟨i, j⟩ := k
      exact hDB i j
    rw [hsig, hFR, relEntropyW_self hR, zero_add]
    apply Finset.sum_eq_zero
    intro k hk
    exact (Finset.mem_filter.mp hk).2

/-- **The defect distinguishes, positive side** (proved;
the scope's 2A-3, driven inhabitant): at the canonical
object with `q ≠ 1`, the swap relabeling channel
(`permChannel (Equiv.swap 0 1)`, an S1 channel) has
`σ > 0` — it is not detailed-balanced at the object's
state, since the state separates configurations `0` and
`1` (weights `1` and `q` over one partition sum), and
the vanishing criterion plus nonnegativity close. -/
theorem acmeCartanSigma_swap_pos (q : ℝ) (hq0 : 0 < q)
    (hq1 : q ≠ 1) :
    0 < (acmeCartanObjectOfGibbs q hq0).sigma
      (permChannel (Equiv.swap 0 1)) := by
  have hT := permChannel_isStochastic (Equiv.swap (0 : Fin 4) 1)
  have hnn : 0 ≤ (acmeCartanObjectOfGibbs q hq0).sigma
      (permChannel (Equiv.swap 0 1)) :=
    acmeCartanSigma_nonneg _ _ hT
  have hne : (acmeCartanObjectOfGibbs q hq0).sigma
      (permChannel (Equiv.swap 0 1)) ≠ 0 := by
    intro h0
    have hDB : DetailedBalance
        (permChannel (Equiv.swap (0 : Fin 4) 1))
        (acmeCartanObjectOfGibbs q hq0).state :=
      (acmeCartanSigma_eq_zero_iff _ _ hT).mp h0
    have h01 := hDB 0 1
    rw [acmeCartanObjectOfGibbs_state] at h01
    have hT10 : permChannel (Equiv.swap (0 : Fin 4) 1) 1 0
        = 1 := by
      simp [permChannel]
    have hT01 : permChannel (Equiv.swap (0 : Fin 4) 1) 0 1
        = 1 := by
      simp [permChannel]
    rw [hT10, hT01, mul_one, mul_one] at h01
    have hZ : gghZ q ≠ 0 := ne_of_gt (gghZ_pos q hq0)
    have e0 : gghP q 0 = 1 / gghZ q := by
      show q ^ gghE 0 / gghZ q = 1 / gghZ q
      rw [gghE_zero, pow_zero]
    have e1 : gghP q 1 = q / gghZ q := by
      show q ^ gghE 1 / gghZ q = q / gghZ q
      rw [gghE_one, pow_one]
    rw [e0, e1] at h01
    have h2 : (1 : ℝ) * gghZ q = q * gghZ q :=
      (div_eq_div_iff hZ hZ).mp h01
    exact hq1 (mul_right_cancel₀ hZ h2).symm
  exact lt_of_le_of_ne hnn (Ne.symm hne)

/-- **The defect distinguishes, flat side** (proved; the
scope's 2A-3, equilibrium inhabitant): the heat-bath
channel at mixing weight `1/2` w.r.t. the object's own
state has `σ = 0` — it satisfies detailed balance
(BR-T's `heatBathChannel_card`, cited), and the
vanishing criterion closes. The object's class therefore
has both a flat and a driven inhabitant: the defect is
a real condition on channels, not a tautology
(K-GPE2-FLAT-EVERYWHERE does not fire). -/
theorem acmeCartanSigma_heatBath_eq_zero (O : AcmeCartanObject) :
    O.sigma (heatBathChannel (1 / 2) O.state) = 0 := by
  obtain ⟨hstoch, hDB, -, -, -⟩ :=
    heatBathChannel_card (α := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num) (acmeCartanState_isProbWeight O)
  exact (acmeCartanSigma_eq_zero_iff O _ hstoch).mpr hDB

/-! ## (e) The S2 weld: the object's entropy flow -/

/-- **The object's entropy flow** (definition): S2's
flow of a channel step (`GibbsChannelFlowPin.channelFlow`,
the F-REL form ruled on P-S2-1), evaluated at the
object's state — the flow *as a function of the
object*. This brick does not discharge S2's definition
(it has stood since ledger 251); it welds S2 to the
object by evaluation, and declaration
`acmeCartan_flow_eq_zero_of_detailedBalance` proves the
weld's first theorem. -/
noncomputable def AcmeCartanObject.flow (O : AcmeCartanObject)
    (T : Fin 4 → Fin 4 → ℝ) : ℝ :=
  channelFlow T O.state

/-- **The flow vanishes on the object's flat channels**
(proved): if `T` satisfies detailed balance w.r.t. the
object's state, the object's entropy flow at `T` is
`0` — the channel fixes the state (BR-T's
`detailedBalance_fixes`, cited) and self relative
entropy vanishes (REL-1's `relEntropyW_self`, cited).
The converse — flow `0` forces the channel to fix the
state — is **not** claimed: it is the zero-iff
orientation of `relEntropyW`, not in-tree. -/
theorem acmeCartan_flow_eq_zero_of_detailedBalance
    (O : AcmeCartanObject) (T : Fin 4 → Fin 4 → ℝ)
    (hT : IsStochasticChannel T)
    (hDB : DetailedBalance T O.state) :
    O.flow T = 0 := by
  show channelFlow T O.state = 0
  show relEntropyW O.state (channelApply T O.state) = 0
  rw [detailedBalance_fixes hT hDB]
  exact relEntropyW_self (acmeCartanState_isProbWeight O)

/-- **The object's flow is nonnegative at full support**
(proved): for a stochastic channel whose image of the
object's state is at full support, `0 ≤ flow` — S2's
`channelFlow_nonneg`, cited at the object's state. -/
theorem acmeCartan_flow_nonneg (O : AcmeCartanObject)
    (T : Fin 4 → Fin 4 → ℝ) (hT : IsStochasticChannel T)
    (hpos : ∀ j, 0 < channelApply T O.state j) :
    0 ≤ O.flow T :=
  channelFlow_nonneg hT (acmeCartanState_isProbWeight O) hpos

/-! ## (f) Assembled -/

/-- **Assembled seat:** the headline facts of the ACME
Cartan object, conjoined, at a parameter `q` with
`0 < q`, `q ≠ 1`: every object's conjugation is 434's
hinge; the canonical object's state is `gghP q` and its
structure equation (state invariance, KMS, hinge-flip)
holds; the defect σ is nonnegative for every stochastic
channel, vanishes exactly at detailed balance, is
strictly positive at the swap relabeling, and vanishes
at the heat-bath channel; and the object's S2 flow
vanishes on its detailed-balance channels. -/
theorem acmeCartanObject_assembled (q : ℝ) (hq0 : 0 < q)
    (hq1 : q ≠ 1) (F G : Fin 4 → Fin 4 → ℂ) :
    (∀ O : AcmeCartanObject, O.conj = gghJ)
    ∧ (acmeCartanObjectOfGibbs q hq0).state = gghP q
    ∧ (acmeCartanObjectOfGibbs q hq0).phi
        ((acmeCartanObjectOfGibbs q hq0).twist F)
      = (acmeCartanObjectOfGibbs q hq0).phi F
    ∧ (acmeCartanObjectOfGibbs q hq0).phi
        (gghMul ((acmeCartanObjectOfGibbs q hq0).twist F) G)
      = (acmeCartanObjectOfGibbs q hq0).phi (gghMul G F)
    ∧ (acmeCartanObjectOfGibbs q hq0).conj
        ((acmeCartanObjectOfGibbs q hq0).twist F)
      = (acmeCartanObjectOfGibbs q hq0).twistInv
        ((acmeCartanObjectOfGibbs q hq0).conj F)
    ∧ (∀ T : Fin 4 → Fin 4 → ℝ, IsStochasticChannel T →
        0 ≤ (acmeCartanObjectOfGibbs q hq0).sigma T)
    ∧ (∀ T : Fin 4 → Fin 4 → ℝ, IsStochasticChannel T →
        ((acmeCartanObjectOfGibbs q hq0).sigma T = 0
          ↔ DetailedBalance T
              (acmeCartanObjectOfGibbs q hq0).state))
    ∧ 0 < (acmeCartanObjectOfGibbs q hq0).sigma
        (permChannel (Equiv.swap 0 1))
    ∧ (acmeCartanObjectOfGibbs q hq0).sigma
        (heatBathChannel (1 / 2)
          (acmeCartanObjectOfGibbs q hq0).state) = 0
    ∧ (∀ T : Fin 4 → Fin 4 → ℝ, IsStochasticChannel T →
        DetailedBalance T (acmeCartanObjectOfGibbs q hq0).state →
        (acmeCartanObjectOfGibbs q hq0).flow T = 0) :=
  ⟨fun O => acmeCartanObject_conj_eq_gghJ O,
   acmeCartanObjectOfGibbs_state q hq0,
   (acmeCartan_structure_equation q hq0 F G).1,
   (acmeCartan_structure_equation q hq0 F G).2.1,
   (acmeCartan_structure_equation q hq0 F G).2.2,
   fun T hT => acmeCartanSigma_nonneg _ T hT,
   fun T hT => acmeCartanSigma_eq_zero_iff _ T hT,
   acmeCartanSigma_swap_pos q hq0 hq1,
   acmeCartanSigma_heatBath_eq_zero _,
   fun T hT hDB => acmeCartan_flow_eq_zero_of_detailedBalance _ T hT hDB⟩

/-- **Ceiling card for the ACME Cartan object seat**
(definition, no theorem): T5 · NO CLAIM · DIAL-INELIGIBLE
· dials 1/4, dials move 0. This pin seats ONE object —
`AcmeCartanObject`, ACME's Cartan, the referent of the
middle name of Active Cartan Modular Entropy — at the
finite `Fin 4` Gibbs seat of ledger 434: a weight and a
role-carried conjugation (forced to be 434's hinge),
a structure equation cited from 434's KMS package, a
joint-flux entropy-production defect with an exact
detailed-balance vanishing criterion and both
inhabitants exhibited, and S2's channel flow evaluated
at the object with its vanishing weld. It is NOT the
Cartan-geometry object (a separately named object of a
parallel lane), NOT Tomita–Takesaki theory (MT-ACME-1
FRONTIER), NOT a discharge of the Second-Law Layer
Ruling, NOT density-form entropy, NOT continuum
thermodynamics, and NOT progress toward the Einstein
endpoint (MT-GPE-2 untouched; K-CPEC-EINSTEIN-RESTATE).
K-GPE2-RENAMING and K-GPE2-FLAT-EVERYWHERE were tested
against this brick and do not fire, for the reasons on
the module face. -/
def AcmeCartanObjectCeiling : Prop := True

end ThetLogos
