import ThetLogos.SilverHalideEmulsionSeatPin
import ThetLogos.SilverHalideAccretionPin
import ThetLogos.SilverHalideRegressionPin
import ThetLogos.SilverHalideDevelopmentPin
import Mathlib.Data.Finset.Basic

/-!
# SilverHalideCorrespondenceExamPin — H-5 of the silver halide emulsion line

Lane grade only — built in an isolated worktree, not integrated, not in
the census. NO CLAIM. Dials 1/4, moved 0.

H-5 of the silver halide emulsion line; governing scope:
`silver-halide-emulsion-scope-2026-12-23.md` §4 (THE EXAM: the four
conjuncts, stated exactly), §3 (H-5), §5 (pre-registered kills),
§6 chair H-C7(a) (derived exam data at the smallest nondegenerate
seat: ν = 2, sites `Fin 2`), §7 (the cliff and the conjunct-4
weakness ride on the exam's face), §8 (what the line does not
settle), §9 fences.

## The exam seat (chair H-C7(a))

Sites: `Fin 2` — site `0` carries the threshold/accretion witnesses;
site `1` carries the regression witness and the information-loss
pair. Threshold: `ν = 2` — the smallest nondegenerate value (count 1
is sub-threshold, count 2 developed; the threshold does visible
work). ν = 2 is an EXAM-SEAT CHOICE, never a derived or physical
fact (K-HALIDE-VALUE); the physical ~4 appears nowhere in this
module. Every exam configuration is DERIVED: `examCfg l = exposeSeq
examSeat seedZero l` — H-1's named seed, written only by the line's
own exposure steps. No hand-built configuration appears in any
statement (K-HALIDE-EXAM-SWAP).

## The exam and its verdict, conjunct by conjunct

(1) THRESHOLD — the developed set at the seat is exactly
`{s | 2 ≤ count s}`, and the threshold does work there: a derived
site at count 1 (= ν − 1) is not developed, and after one further
exposure step, at count 2 (= ν), is developed.
(2) MONOTONE ACCRETION — at the seat, developed membership after
any exposure sequence is exactly `2 ≤ arrivals`; counts are the
arrival counts; developed sets grow monotonically under appended
exposure.
(3) THERMAL REGRESSION DIRECTION — no count increases and no
developed set grows under thermal steps at the seat; the derived
witness at count 1 reaches 0 in exactly ν − 1 = 1 thermal steps;
the developed witness of conjunct 1 is a fixed point of every
thermal step. This conjunct binds DIRECTION only (§7's cliff rides
here: developed sites are fixed by the H-3 map's definition, not by
a thermal law).
(4) DEVELOPMENT BOOKKEEPING — development after wash equals
development before wash; wash is idempotent; the amplification
accounting identity holds under wash; and the information loss is
EXHIBITED at the seat by two distinct derived configurations with
the same developed image and the same washed configuration. NAMED
WEAKNESS (§4, §7): conjunct 4 verifies accounting — the readout's
internal consistency — and is weaker than conjuncts 1–3, which
verify dynamics; the correspondence's weight rests on 1–3.

The correspondence, earned exactly as far as the four conjuncts: to
the model's own operations (threshold, monotone accretion,
regression direction, development bookkeeping as formal
properties), never to silver halide as a material (§8). Mechanism
5 (tracks/holography) is out of this line (H-C6(a)) and nothing
here speaks to it.

## Kills at this brick

* K-HALIDE-EXAM-SWAP DOES NOT FIRE: every exam configuration is
  `examCfg l`, derived from H-1's seed by the line's own steps; the
  derivation is part of the information-loss statement itself.
* K-HALIDE-COSTUME DOES NOT FIRE: all four conjuncts are stated and
  proved as registered in scope §4 — none dropped, weakened, or
  discharged by unfolding a definition: each is computed at the seat
  through H-2/H-3/H-4's laws.
* K-HALIDE-VALUE DOES NOT FIRE: ν = 2 is an exam-seat choice under
  H-C7(a), the smallest nondegenerate value — not derived, not
  physical; `A` carries no value.
* K-HALIDE-COPY-SMUGGLE DOES NOT FIRE: no rope-life module is
  imported, and no copying object (`Induction`, `CopyOf`, or any
  merged-locus object) is used anywhere in this module.
* K-HALIDE-THRESHOLD-TRIVIAL DOES NOT FIRE: the seat exhibits
  counts 0, ν − 1, and ν in derived configurations.
* K-HALIDE-REGRESSION-REVERSAL DOES NOT FIRE (conjunct 3).
* K-TST-STRING STAYS ARMED; K-TST-MATTER STAYS ARMED.

## Finite grade only

Finite sites, natural-number counts, finite sequences. Nothing
physical is claimed.
-/

namespace ThetLogos.SilverHalideCorrespondenceExamPin

open ThetLogos.SilverHalideEmulsionSeatPin
open ThetLogos.SilverHalideAccretionPin
open ThetLogos.SilverHalideRegressionPin
open ThetLogos.SilverHalideDevelopmentPin

/-- The exam seat (chair H-C7(a)): sites `Fin 2`, threshold `ν = 2`,
the smallest nondegenerate value — an exam-seat choice, never a
derived or physical fact. -/
def examSeat : EmulsionSeat 2 := ⟨2, by omega⟩

/-- Every exam configuration, derived: H-1's named seed `seedZero`
written only by the line's own exposure steps along the list `l`.
No hand-built configuration appears in any statement of this
module (K-HALIDE-EXAM-SWAP). -/
def examCfg (l : List (Fin 2)) : Fin 2 → ℕ :=
  exposeSeq examSeat seedZero l

/-- The exam seat's threshold is `2`. -/
theorem exam_nu : examSeat.nu = 2 :=
  rfl

/-- Conjunct 1, readout half: the developed set at the seat is
exactly `{s | 2 ≤ count s}`. -/
theorem exam_developedSet_eq (c : Fin 2 → ℕ) :
    developedSet examSeat c = Finset.univ.filter (fun s => 2 ≤ c s) :=
  rfl

/-- Conjunct 2, count law at the seat: a site's count in a derived
configuration is exactly the sequence's arrival count at that site
(H-2's `exposeSeq_count` at the zero seed). -/
theorem examCfg_count (l : List (Fin 2)) (s : Fin 2) :
    examCfg l s = arrivals l s := by
  rw [examCfg, exposeSeq_count]
  simp [seedZero]

/-- The sub-threshold exhibit: one arrival at site `0` gives count
`1 = ν − 1` there. -/
theorem exam_sub_count : examCfg [0] 0 = 1 := by
  rw [examCfg_count]
  rfl

/-- Conjunct 1, work half (below): the derived site at count
`ν − 1` is not developed. -/
theorem exam_sub_not_developed :
    ¬ Developed examSeat (examCfg [0]) 0 := by
  rw [developed_iff, exam_nu, exam_sub_count]
  omega

/-- The crossing exhibit: two arrivals at site `0` give count
`2 = ν` there. -/
theorem exam_cross_count : examCfg [0, 0] 0 = 2 := by
  rw [examCfg_count]
  rfl

/-- Conjunct 1, work half (at): the same derived site, after one
further exposure step, at count `ν`, is developed. -/
theorem exam_cross_developed :
    Developed examSeat (examCfg [0, 0]) 0 := by
  rw [developed_iff, exam_nu, exam_cross_count]

/-- Conjunct 2, monotonicity of counts at the seat: pointwise
arrival domination gives pointwise count domination in the derived
configurations. -/
theorem examCfg_count_mono {l₁ l₂ : List (Fin 2)}
    (h : ∀ s, arrivals l₁ s ≤ arrivals l₂ s) (s : Fin 2) :
    examCfg l₁ s ≤ examCfg l₂ s := by
  rw [examCfg_count, examCfg_count]
  exact h s

/-- Conjunct 2, membership at the seat: a site is developed after a
derived exposure sequence iff the sequence's arrivals at it reach
`2` (H-2's laws, instantiated and computed at the seat). -/
theorem exam_mem_developedSet (l : List (Fin 2)) (s : Fin 2) :
    s ∈ developedSet examSeat (examCfg l) ↔ 2 ≤ arrivals l s := by
  rw [mem_developedSet, exam_nu, examCfg_count]

/-- Conjunct 2, developed-set monotonicity at the seat: appending
exposure can only grow the developed set. -/
theorem exam_developedSet_append_mono (l l' : List (Fin 2)) :
    developedSet examSeat (examCfg l) ⊆
      developedSet examSeat (examCfg (l ++ l')) := by
  intro x hx
  rw [mem_developedSet, exam_nu, examCfg_count] at hx ⊢
  have harr : arrivals l x ≤ arrivals (l ++ l') x := by
    unfold arrivals
    rw [List.filter_append, List.length_append]
    omega
  omega

/-- Conjunct 3, direction (counts): no count ever increases under
a thermal sequence at the seat (H-3's `thermalSeq_le`). -/
theorem exam_thermal_le (c : Fin 2 → ℕ) (k : ℕ) (s : Fin 2) :
    thermalSeq examSeat c k s ≤ c s :=
  thermalSeq_le

/-- Conjunct 3, direction (developed sets): the developed set never
grows under a thermal sequence at the seat (H-3's
`developedSet_thermalSeq_subset`). -/
theorem exam_thermal_developedSet_subset (c : Fin 2 → ℕ) (k : ℕ) :
    developedSet examSeat (thermalSeq examSeat c k) ⊆
      developedSet examSeat c :=
  developedSet_thermalSeq_subset

/-- The regression witness: one arrival at site `1` gives count
`1 = ν − 1` there. -/
theorem exam_witness_count : examCfg [1] 1 = 1 := by
  rw [examCfg_count]
  rfl

/-- Conjunct 3, witness decay: the derived witness at count
`ν − 1 = 1` is carried to `0` by thermal steps alone. -/
theorem exam_witness_decay :
    thermalSeq examSeat (examCfg [1]) 1 1 = 0 := by
  have hlt : examCfg [1] 1 < examSeat.nu := by
    rw [exam_witness_count, exam_nu]
    omega
  have h := thermalSeq_self_eq_zero (S := examSeat) (c := examCfg [1])
    (s := 1) hlt
  rw [exam_witness_count] at h
  exact h

/-- Conjunct 3, witness decay is exact: the witness is at count
`1` before any thermal step and at `0` after exactly `ν − 1 = 1`
thermal steps. -/
theorem exam_witness_decay_exact :
    thermalSeq examSeat (examCfg [1]) 0 1 = 1 ∧
      thermalSeq examSeat (examCfg [1]) 1 1 = 0 := by
  refine ⟨?_, exam_witness_decay⟩
  rw [thermalSeq_zero]
  exact exam_witness_count

/-- Conjunct 3, fixed point: the developed witness of conjunct 1 is
a fixed point of every thermal sequence at the seat — by
definition of the H-3 map (§7's cliff rides here: this binds
direction, not a thermal law). -/
theorem exam_developed_fixed (k : ℕ) :
    thermalSeq examSeat (examCfg [0, 0]) k 0 = 2 := by
  rw [thermalSeq_developed_fixed (S := examSeat) (c := examCfg [0, 0])
    (s := 0) (k := k) exam_cross_developed]
  exact exam_cross_count

/-- Conjunct 4, development factors through wash at the seat:
development after wash equals development before wash (H-4's
`developedSet_wash`). -/
theorem exam_developedSet_wash (c : Fin 2 → ℕ) :
    developedSet examSeat (wash examSeat c) = developedSet examSeat c :=
  developedSet_wash

/-- Conjunct 4, wash is idempotent at the seat (H-4's
`wash_idempotent`). -/
theorem exam_wash_idempotent (c : Fin 2 → ℕ) :
    wash examSeat (wash examSeat c) = wash examSeat c :=
  wash_idempotent

/-- Conjunct 4, the amplification accounting identity at the seat,
for every carried datum `A` (H-4's `developedWeight_wash`).
Accounting, not physics (§7's named weakness). -/
theorem exam_weight_wash (A : ℕ) (c : Fin 2 → ℕ) :
    developedWeight examSeat A (wash examSeat c) =
      developedWeight examSeat A c :=
  developedWeight_wash

/-- Conjunct 4, information loss EXHIBITED at the seat: two
distinct derived configurations — the empty exposure sequence and
one arrival at site `1` — with the same developed image and the
same washed configuration. The derivation of both configurations
is part of the statement itself (K-HALIDE-EXAM-SWAP does not
fire). -/
theorem exam_info_loss :
    ∃ c₁ c₂ : Fin 2 → ℕ, (∃ l₁, c₁ = examCfg l₁) ∧
      (∃ l₂, c₂ = examCfg l₂) ∧ c₁ ≠ c₂ ∧
      developedSet examSeat c₁ = developedSet examSeat c₂ ∧
      wash examSeat c₁ = wash examSeat c₂ := by
  have hnil : ∀ s : Fin 2, examCfg [] s = 0 := by
    intro s
    rw [examCfg_count]
    rfl
  have hone_le : ∀ s : Fin 2, arrivals [1] s ≤ 1 := by
    intro s
    unfold arrivals
    exact le_trans (List.length_filter_le _ _) (by simp)
  have hone : ∀ s : Fin 2, examCfg [1] s ≤ 1 := by
    intro s
    rw [examCfg_count]
    exact hone_le s
  have hdev₁ : ∀ s : Fin 2, ¬ Developed examSeat (examCfg []) s := by
    intro s
    rw [developed_iff, exam_nu, hnil s]
    omega
  have hdev₂ : ∀ s : Fin 2, ¬ Developed examSeat (examCfg [1]) s := by
    intro s
    rw [developed_iff, exam_nu]
    have h := hone s
    omega
  refine ⟨examCfg [], examCfg [1], ⟨[], rfl⟩, ⟨[1], rfl⟩, ?_, ?_, ?_⟩
  · intro h
    have hcon := congrFun h 1
    rw [hnil 1, exam_witness_count] at hcon
    omega
  · have e1 : developedSet examSeat (examCfg []) = ∅ := by
      ext x
      simp only [mem_developedSet, Finset.notMem_empty, iff_false]
      exact hdev₁ x
    have e2 : developedSet examSeat (examCfg [1]) = ∅ := by
      ext x
      simp only [mem_developedSet, Finset.notMem_empty, iff_false]
      exact hdev₂ x
    rw [e1, e2]
  · funext x
    rw [wash_sub (hdev₁ x), wash_sub (hdev₂ x)]

/-- The assembled verdict: the correspondence exam at the H-C7(a)
seat, all four conjuncts as registered in scope §4 — (1) threshold
does work, (2) monotone accretion with membership exactly
`2 ≤ arrivals`, (3) thermal regression direction with the witness
decayed in exactly `ν − 1` steps and the developed witness fixed,
(4) development bookkeeping with the information loss exhibited
(weaker than 1–3: accounting, §7). The correspondence is earned
exactly as far as these conjuncts: to the model's own operations,
never to silver halide as a material (§8). -/
theorem correspondence_exam :
    (¬ Developed examSeat (examCfg [0]) 0 ∧
      Developed examSeat (examCfg [0, 0]) 0) ∧
    (∀ l : List (Fin 2), ∀ s : Fin 2,
      s ∈ developedSet examSeat (examCfg l) ↔ 2 ≤ arrivals l s) ∧
    (thermalSeq examSeat (examCfg [1]) 1 1 = 0 ∧
      ∀ k : ℕ, thermalSeq examSeat (examCfg [0, 0]) k 0 = 2) ∧
    ((∀ c : Fin 2 → ℕ,
       developedSet examSeat (wash examSeat c) = developedSet examSeat c ∧
       wash examSeat (wash examSeat c) = wash examSeat c) ∧
     ∃ c₁ c₂ : Fin 2 → ℕ, (∃ l₁, c₁ = examCfg l₁) ∧
       (∃ l₂, c₂ = examCfg l₂) ∧ c₁ ≠ c₂ ∧
       developedSet examSeat c₁ = developedSet examSeat c₂ ∧
       wash examSeat c₁ = wash examSeat c₂) :=
  ⟨⟨exam_sub_not_developed, exam_cross_developed⟩,
   fun l s => exam_mem_developedSet l s,
   ⟨exam_witness_decay, fun k => exam_developed_fixed k⟩,
   ⟨fun c => ⟨exam_developedSet_wash c, exam_wash_idempotent c⟩,
    exam_info_loss⟩⟩

end ThetLogos.SilverHalideCorrespondenceExamPin
