import Mathlib.Tactic
import ThetLogos.HeisenbergDualityExamPin
import ThetLogos.GaugeDualityExamPin
import ThetLogos.FiniteReflectionPositivityPin

/-!
# DualityClosingInventoryPin — D-1 of the duality-closing line: the inventory, entered

**Lane grade only — built in an isolated worktree, not integrated, not in
the census. NO CLAIM. Dials 1/4, moved 0.**

**THE STANDING GUARDS, NAMED FIRST.** K-DUALITY-BY-WORD IS ARMED, and it
guards exactly this door: nothing in this brick asserts that the
construction's duality is closed, settled, or proved. The forbidden
sentence of the governing scope's §10 — the closing sentence without its
inventory attached — is not written here or anywhere in this line.
K-DUALITY-ROOT-SMUGGLE IS ARMED: the root adjoint pair is entered below
as RULED-OUT-OF-SCOPE, with its reason, and as nothing else — not as an
earned conjunct, not as a proved conjunct, not as a conjunct at all.
K-CLOSING-DEPENDENCY IS ARMED: two entries below carry verdict fields
marked `unfilled`; **`unfilled` is not a verdict** (scope §3 — PENDING
is not a verdict), and any closing stated over unfilled fields is that
kill's firing condition. This brick enters the inventory; it closes
nothing.

**Origin:** Zero's fragment, 2026-12-23 00:27 EST, verbatim: *"now
close the whole of the duality of the construction of the Ill-posed
nested saddle seat face"* — and his commission of 00:28 EST: *"Scope
the whole-construction closing, saddle face as the crux."* The
fragment is this line's mandate, quoted as a mandate; it is not
evidence, and no declaration below cites it as content. Firing: Zero,
2026-12-24 01:12 EST, verbatim: *"scope fire and build any and all."*

**Governing scope:** `~/workspace/proactivity/duality-closing-
saddle-scope-2026-12-23.md` §2 (the inventory as found), §3 (the
definition of "closed": three verdicts, no fourth state), §5 (brick
D-1), §7 (pre-registered kills), §8 chair D-C1(a) (the inventory's
boundary: every duality claim carried in a landed module, a landed
exam, a standing ruling, or the doctrine record), §10 (what this line
does not settle), §11 (fences).

## What this brick is

The inventory of §2, entered in-tree as data: nine entries, each
carrying its claim's name, its kind, its verdict field, and a note
carrying — for ruled-out entries — the §2 reason as data, so the
exclusion is a stated object and not an omission; for earned entries,
the exam that earned it; for unfilled entries, the exam that owes the
verdict. The already-decided entries' verdicts are proved below as
theorems: (b) and (c) EARNED, each citing its landed exam rather than
re-proving it (chair D-C3(a): landed exams are cited, not re-run);
(e-uncoupled) EARNED as a pairing verdict, citing ledger 475; (a),
(f), (g), (h) RULED-OUT-OF-SCOPE with reasons. Entries (d) and
(e-coupled) are entered with their verdict fields UNFILLED — this
brick asserts nothing about them.

The boundary statement is a theorem-shaped object below: the list of
what was considered at the D-C1(a) boundary and NOT entered (the
thermal bridge as a second gauge entry — it is entry (c)'s mechanism,
not an entry; the junction's face assignment, J-C8 — part of line
(d)'s own scope, not an entry here; `IllPosedNablaEntropyPin` — a
neighbouring seat's treatment of ill-posedness, not a duality claim),
proved disjoint from the entered names. K-CLOSING-SCOPE-CREEP guards
the boundary in both directions from here to D-4.

## Kills at this brick

* K-DUALITY-BY-WORD DOES NOT FIRE: no statement here asserts a closing;
  the inventory is entered with two fields unfilled and says so.
* K-DUALITY-ROOT-SMUGGLE DOES NOT FIRE: entry (a)'s verdict field is
  `ruledOut`, proved below, and `root_not_earned` records that the
  root is not carried as earned in any form.
* K-CLOSING-SCOPE-CREEP DOES NOT FIRE: the nine entries of §2 are all
  entered — (e) as its two sub-entries, the uncoupled pairing verdicted
  at 475 and the coupled pairing unfilled — and the considered-but-not-
  entered list is proved disjoint from them, not silently dropped.
* K-CLOSING-DEPENDENCY DOES NOT FIRE: the unfilled fields are marked
  `unfilled`, a non-verdict, on the face; nothing here states or
  implies a closing over them.
* K-TST-STRING and K-TST-MATTER STAY ARMED. No continuum duality is
  built, implied, or promised (scope §10). Landed law is cited, never
  amended: H-D2's exam (ledger 458), G-5's exam (ledger 472), and
  475's pairing stand exactly as integrated.
-/

namespace ThetLogos.DualityClosingInventoryPin

/-- The kind of a claim, as classified at the inventory's boundary
(chair D-C1(a)): an examined duality carries a two-face exam of the
H-D2 / G-5 shape; a pairing carries a verdict but no recovery maps;
a ruling (or a ruling's face) is obeyed or re-ruled, never examined;
a non-duality is excluded as a category error in all directions; an
unseated conditional's antecedent has no finite seat. -/
inductive EntryKind
  | examinedDuality
  | pairing
  | ruling
  | nonDuality
  | unseatedConditional
  deriving DecidableEq, Repr

/-- The verdict field of an inventory entry. Exactly three of these
are verdicts in the scope's §3 sense — `earned`, `killed`,
`ruledOut`. **`unfilled` is not a verdict**: it marks a claim whose
exam is named and in flight, and a closing stated over an unfilled
field is K-CLOSING-DEPENDENCY's firing condition. -/
inductive VerdictField
  | earned
  | killed
  | ruledOut
  | unfilled
  deriving DecidableEq, Repr

/-- One inventory entry: the claim's name, its kind, its verdict
field, and its note — for a ruled-out entry, the §2 reason carried as
data, so the exclusion is a stated object and not an omission; for an
earned entry, the exam that earned it; for an unfilled entry, the
exam that owes the verdict. -/
structure InventoryEntry where
  name : String
  kind : EntryKind
  verdict : VerdictField
  note : String
  deriving DecidableEq, Repr

/-- The inventory of scope §2, entered. Entry (e) of the scope is
entered as its two sub-entries — the uncoupled seam pairing, verdicted
at ledger 475, and the coupled seam pairing, whose verdict X-3 owes —
because the two carry different verdict fields and entering them as
one entry would hide exactly the distinction §2 states. -/
def inventory : List InventoryEntry :=
  [ { name := "root-adjoint-pair"
      kind := EntryKind.ruling
      verdict := VerdictField.ruledOut
      note := "Ruled 2026-11-26: generation and identity are co-primitive, neither first; Tet is the pair seen from the identity face. A ruling is obeyed or re-ruled by Zero; it is not examined. The closing cannot prove the root and may not pretend to." }
  , { name := "heisenberg-dual-pair"
      kind := EntryKind.examinedDuality
      verdict := VerdictField.earned
      note := "Exam: HeisenbergDualityExamPin (ledgers 457/458), heisenberg_duality_exam — bidirectional recovery proved at the exam seat; K-HEIS-DUAL does not fire. Cited below, not re-proved." }
  , { name := "gauge-duality-thermal-bridge"
      kind := EntryKind.examinedDuality
      verdict := VerdictField.earned
      note := "Exam: GaugeDualityExamPin (ledger 472), gaugeDualityExam — four conjuncts, the duality earned through the thermal bridge (B-47 as amended). K-GAUGE-OPENPATH-EMPTY fired at G-2; the product was reversed on Zero's repair ruling and the kill stands beside the repair. The verdict is over the repaired construction. The thermal bridge is this entry's mechanism, not a separate entry." }
  , { name := "junction-two-faces"
      kind := EntryKind.examinedDuality
      verdict := VerdictField.unfilled
      note := "Chair ruled by Zero 2026-12-22, verbatim: 'both in duality' — a ruling about what the object is, not a verdict that the duality holds. Verdict owed by J-5's four-conjunct exam (junction line), in flight. This entry asserts nothing." }
  , { name := "seam-pairing-uncoupled"
      kind := EntryKind.pairing
      verdict := VerdictField.earned
      note := "Ledger 475, FiniteReflectionPositivityPin: the reflected pairing is a square of a Gibbs expectation, hence nonnegative (reflPairing_nonneg), the finite Gram form PSD. A pairing with a verdict — entered classified as a pairing, not promoted to a duality exam: there are no two faces and no recovery maps." }
  , { name := "seam-pairing-coupled"
      kind := EntryKind.pairing
      verdict := VerdictField.unfilled
      note := "The seam question re-asked under coupling (cross-seam line, X-1 landed as ledger 478). Verdict owed by X-3, in flight; K-SEAM-NEGATIVE pre-registered there as a live risk. This entry asserts nothing." }
  , { name := "tet-ec1-identity-face"
      kind := EntryKind.ruling
      verdict := VerdictField.ruledOut
      note := "Face-assignment rulings attached to the root pair: Tet is the pair seen from the identity face; EC-1's third slot = Tet itself (ledger 450). No second face to recover, no exam statable. Excluded on the record under entry (a)'s reason." }
  , { name := "dial4-red-blue"
      kind := EntryKind.nonDuality
      verdict := VerdictField.ruledOut
      note := "Ruled 2026-12-04: Dial 4 is the open-door Red/Blue gateway — the standing invitation to test the work, directed at no one person. No pair of readouts, no recovery map in either direction. A gateway doctrine, not a duality; entered as a duality, as earned, or as killed, it would be a category error in all three directions." }
  , { name := "tst-dynamical-conditional"
      kind := EntryKind.unseatedConditional
      verdict := VerdictField.ruledOut
      note := "Seeing-grade conditional (2026-12-12, T5): 'duality only if slack phase is compact and gapless, else Proca-like.' The antecedent has no finite seat, no carrier, and no priced exam; not earned (nothing built), not killed (nothing tested). Entered solely to be excluded on the record — the boundary's demonstration case." } ]

/-- What was considered at the D-C1(a) boundary and NOT entered, with
the boundary reason in each name's expansion in the header: the
thermal bridge as a separate entry (it is entry (c)'s mechanism —
entering it twice would pad the inventory); the junction's face
assignment (J-C8 — a chair inside line (d)'s own scope, not an entry
here); the nabla pin (a neighbouring seat's ill-posedness treatment,
not a duality claim). Distinct from the ruled-out entries inside the
inventory: those were entered to be excluded with reasons; these were
never claims of the construction's duality at all. -/
def consideredExcluded : List String :=
  [ "thermal-bridge-as-separate-entry"
  , "junction-face-assignment-jc8"
  , "illposed-nabla-entropy-pin" ]

/-- Lookup of an entry by its claim name. -/
def entryNamed (s : String) : Option InventoryEntry :=
  inventory.find? (fun e => e.name = s)

/-- The verdict field carried under a claim name, if entered. -/
def verdictOf (s : String) : Option VerdictField :=
  (entryNamed s).map InventoryEntry.verdict

/-! ## The entered inventory: shape and boundary -/

/-- The inventory has nine entries: the eight of scope §2, with (e)
entered as its two sub-entries. -/
theorem inventory_length : inventory.length = 9 := rfl

/-- The entered claim names are pairwise distinct — no claim is
entered twice, under any name. -/
theorem inventory_names_nodup :
    (inventory.map InventoryEntry.name).Nodup := by decide

/-- The boundary statement: nothing considered-and-excluded at the
D-C1(a) boundary was silently entered under another name. -/
theorem considered_excluded_disjoint :
    ∀ s ∈ consideredExcluded, s ∉ inventory.map InventoryEntry.name := by
  decide

/-- Exactly seven entries carry a verdict today; exactly two are
unfilled; none is killed — the inventory's kills column is empty at
this brick, stated rather than left implicit. -/
theorem inventory_decided_count :
    (inventory.filter (fun e => e.verdict ≠ VerdictField.unfilled)).length
      = 7 := rfl

theorem inventory_unfilled_count :
    (inventory.filter (fun e => e.verdict = VerdictField.unfilled)).length
      = 2 := rfl

theorem inventory_killed_count :
    (inventory.filter (fun e => e.verdict = VerdictField.killed)).length
      = 0 := rfl

/-- The unfilled entries are exactly the two whose verdicts are owed
by in-flight exams — (d) the junction's faces and (e-coupled) the
coupled seam pairing. No other entry is pending, and these two are
pending under their own names, not absorbed or renamed. -/
theorem unfilled_exactly :
    (inventory.filter (fun e => e.verdict = VerdictField.unfilled)).map
        InventoryEntry.name
      = ["junction-two-faces", "seam-pairing-coupled"] := by decide

/-! ## The verdicts of the already-decided entries -/

/-- (a) The root adjoint pair is RULED-OUT-OF-SCOPE, by design. -/
theorem root_ruled_out :
    verdictOf "root-adjoint-pair" = some VerdictField.ruledOut := by
  decide

/-- The anti-smuggle record, as a data check: the root is not carried
as earned, in any form (K-DUALITY-ROOT-SMUGGLE's standing test at
this brick). -/
theorem root_not_earned :
    verdictOf "root-adjoint-pair" ≠ some VerdictField.earned := by
  decide

/-- (b) The Heisenberg dual pair is EARNED — its field. -/
theorem heisenberg_earned :
    verdictOf "heisenberg-dual-pair" = some VerdictField.earned := by
  decide

local instance : Fintype ThetLogos.HeisenbergDualityExam.examSe.carrier :=
  inferInstanceAs (Fintype (Fin 2))

local instance : DecidableEq ThetLogos.HeisenbergDualityExam.examSe.carrier :=
  inferInstanceAs (DecidableEq (Fin 2))

local instance : Nonempty ThetLogos.HeisenbergDualityExam.examSe.carrier :=
  inferInstanceAs (Nonempty (Fin 2))

local instance : OfNat ThetLogos.HeisenbergDualityExam.examSe.carrier 0 :=
  inferInstanceAs (OfNat (Fin 2) 0)

local instance : OfNat ThetLogos.HeisenbergDualityExam.examSe.carrier 1 :=
  inferInstanceAs (OfNat (Fin 2) 1)

open ThetLogos.HeisenbergDualityExam in
open ThetLogos.ThermalStringB0 in
open ThetLogos.TSTGenerator in
open ThetLogos.TSTDensityRealization in
open ThetLogos.TSTFlow in
open scoped Matrix in
/-- (b)'s citation: H-D2's landed exam itself (ledger 458), restated
here as this brick's citation — the statement is the exam's own
statement and the proof is the exam's own proof. Landed law, cited,
not re-proved and not amended (chair D-C3(a)). -/
theorem heisenberg_exam_cited :
    gradingOp examSe = ThetLogos.TSTVertex.pauli3 ∧
    (densityOp examSe).trace = 1 ∧
    RealizationLaws examSe ∧
    densityOp examSe examSe.pointA examSe.pointB = (1 / 2 : ℂ) ∧
    (densityOp examSe * gradingOp examSe).trace = 0 ∧
    (∀ (t : ℝ) (A : Matrix examSe.carrier examSe.carrier ℂ),
      (densityOp examSe * collapseFlow examSe t A).trace
        = (collapseFlow examSe (-t) (densityOp examSe) * A).trace) ∧
    (∀ D : Matrix examSe.carrier examSe.carrier ℂ,
      D.IsHermitian → D.trace = 1 →
      D examSe.pointA examSe.pointA = (1 / 2 : ℂ) →
      D examSe.pointB examSe.pointB = (1 / 2 : ℂ) →
      D examSe.pointA examSe.pointB = (1 / 2 : ℂ) →
      D = densityOp examSe) ∧
    (∀ G : Matrix examSe.carrier examSe.carrier ℂ,
      (∀ i j : examSe.carrier, i ≠ j → G i j = 0) →
      G examSe.pointA examSe.pointA = (1 : ℂ) →
      G examSe.pointB examSe.pointB = (-1 : ℂ) →
      G = gradingOp examSe) :=
  ThetLogos.HeisenbergDualityExam.heisenberg_duality_exam

/-- (c) The gauge duality is EARNED — its field. The verdict is over
the repaired construction, with K-GAUGE-OPENPATH-EMPTY's firing at
G-2 carried in the entry's note; citing the exam here does not hide
the kill. -/
theorem gauge_earned :
    verdictOf "gauge-duality-thermal-bridge" = some VerdictField.earned := by
  decide

open ThetLogos.GaugeDualityExamPin in
open ThetLogos.GaugeChainSeatPin in
open ThetLogos.GaugeWilsonFacePin in
open ThetLogos.GaugeElectricFacePin in
open ThetLogos.GaugeDualPairPin in
/-- (c)'s citation: G-5's landed exam itself (ledger 472) — the
statement is the exam's own statement and the proof is the exam's
own proof. -/
theorem gauge_exam_cited :
    (∀ β : ℝ, bridgePairing 2 β examChi (fun _ => examPsi)
        = (∑ s : GE, (Real.exp (-(β * examChi s)) : ℂ) * examPsi s)
          / (∑ s : GE, (Real.exp (-(β * examChi s)) : ℂ))
      ∧ bridgePairing 2 β examChi (fun _ => examPsi)
        = (((Real.exp (-β) - Real.exp (β / 2))
            / (Real.exp (-β) + 2 * Real.exp (β / 2)) : ℝ) : ℂ)
      ∧ fluxPairing (fun _ => examPsi) examConfig = examPsi (pathProd examConfig))
    ∧ (∀ β : ℝ, (bridgePairing 2 β examChi examFlux).re
        = (∑ U : Fin 2 → GE, ThetLogos.GaugeDualPairPin.gibbsWeight β examChi U * wilsonReadout examChi U)
          / partitionSum 2 β examChi
      ∧ bridgePairing 2 β examChi examFlux
        = bridgePairing 2 β examChi (fun _ => examPsi)
      ∧ (fluxPairing examFlux examConfig).re = wilsonReadout examChi examConfig)
    ∧ (∀ (β₁ β₂ : ℝ) (F : Fin 2 → GE → ℂ),
        bridgePairing 2 (β₁ + β₂) examChi F
        = (∑ U : Fin 2 → GE,
            ((ThetLogos.GaugeDualPairPin.gibbsWeight β₁ examChi U * ThetLogos.GaugeDualPairPin.gibbsWeight β₂ examChi U : ℝ) : ℂ)
              * fluxPairing F U)
          / ((∑ U : Fin 2 → GE,
              ThetLogos.GaugeDualPairPin.gibbsWeight β₁ examChi U * ThetLogos.GaugeDualPairPin.gibbsWeight β₂ examChi U : ℝ) : ℂ))
    ∧ (¬ ∀ β₁ β₂ : ℝ, bridgePairing 2 (β₁ + β₂) examChi (fun _ => examPsi)
        = bridgePairing 2 β₁ examChi (fun _ => examPsi)
          * bridgePairing 2 β₂ examChi (fun _ => examPsi))
    ∧ (¬ ∀ β₁ β₂ : ℝ, bridgePairing 2 (β₁ + β₂) examChi (fun _ => examPsi)
        = bridgePairing 2 β₁ examChi (fun _ => examPsi)
          + bridgePairing 2 β₂ examChi (fun _ => examPsi))
    ∧ (∀ (F : Fin 2 → GE → ℂ), (∀ i, IsCharacter (F i))
        → (∀ U : Fin 2 → GE, fluxPairing F U = fluxPairing examFlux U)
        → F = examFlux)
    ∧ (∀ g : GE, examPsi g = examPsi (pathProd examConfig)
        → g = pathProd examConfig)
    ∧ (∃ U U' : Fin 2 → GE, pathProd U = pathProd U' ∧
        fluxPairing (fluxInsert (fun _ _ => (1 : ℂ)) 0 examPsi) U
          ≠ fluxPairing (fluxInsert (fun _ _ => (1 : ℂ)) 0 examPsi) U')
    ∧ bridgePairing 2 0 examChi (fun _ => examPsi) = 0
    ∧ bridgePairing 2 (2 * Real.log 2) examChi (fun _ => examPsi) ≠ 0
    ∧ (∃ P : GaugeDualPair GE 2, P.wilsonChi = examChi ∧ P.flux = examFlux) :=
  ThetLogos.GaugeDualityExamPin.gaugeDualityExam

/-- (e-uncoupled) The seam pairing is EARNED as a pairing verdict —
its field. -/
theorem seam_uncoupled_earned :
    verdictOf "seam-pairing-uncoupled" = some VerdictField.earned := by
  decide

/-- (e-uncoupled)'s citation: ledger 475's pairing theorem itself —
the reflected pairing is nonnegative at every observable, because it
is a square of a Gibbs expectation. The statement is 475's own and
the proof is 475's own. -/
theorem seam_pairing_cited {m : ℕ} (τ β : ℝ) (f : (Fin m → Fin 2) → ℝ) :
    0 ≤ ThetLogos.FiniteReflectionPositivityPin.reflPairing τ β f :=
  ThetLogos.FiniteReflectionPositivityPin.reflPairing_nonneg τ β f

/-- (f) Tet as identity face and the EC-1 third slot are
RULED-OUT-OF-SCOPE — the root's own face, under (a)'s reason. -/
theorem tet_ec1_ruled_out :
    verdictOf "tet-ec1-identity-face" = some VerdictField.ruledOut := by
  decide

/-- (g) Dial 4 Red/Blue is RULED-OUT-OF-SCOPE — not a duality. -/
theorem dial4_ruled_out :
    verdictOf "dial4-red-blue" = some VerdictField.ruledOut := by
  decide

/-- (h) The TST dynamical-extension conditional is
RULED-OUT-OF-SCOPE — a seeing-grade conditional with no seat. -/
theorem tst_conditional_ruled_out :
    verdictOf "tst-dynamical-conditional" = some VerdictField.ruledOut := by
  decide

/-- (d) The junction's two faces are entered UNFILLED — a claim with
its exam named (J-5) and its verdict owed. Unfilled is not a verdict;
this theorem records the field, and asserts nothing about the
junction's duality. -/
theorem junction_unfilled :
    verdictOf "junction-two-faces" = some VerdictField.unfilled := by
  decide

/-- (e-coupled) The coupled seam pairing is entered UNFILLED — its
verdict owed by X-3. Unfilled is not a verdict. -/
theorem seam_coupled_unfilled :
    verdictOf "seam-pairing-coupled" = some VerdictField.unfilled := by
  decide

end ThetLogos.DualityClosingInventoryPin
