/-
# PlanckFrequencyExamPin — P-3 of the Planck-scale seat line: THE EXAM.

Governing scope: `~/workspace/proactivity/planck-scale-seat-scope-2026-12-23.md`
§5 (the exam, its three legitimate outcomes), §3 (the fence), §4 P-3,
§6 (the kills), §7 chair P-C5 (the exam seat, fixed), §9 (licensed
language). Fired by Zero 2026-12-24 ("scope fire and build any and
all"). This module sits on P-2 (`ReflectionFractalSpectrumPin`, lane
commit on `p2-reflection-fractal-spectrum`) and P-1 beneath it.

## The question on trial

Zero's notation, carried exactly as written and never expanded:
μf(planck). At the exam seat — the seam-reflection doubling generator
of P-1/P-2, at level 2, fixed by chair P-C5 and not moved anywhere in
this module (moving it would fire K-PLANCK-EXAM-SWAP) — does the
seat's generator determine a relation between its readout (P-2) and
the datum it carries (P-1)? The scope's §5 names three legitimate
outcomes: (a) a relation proved at the seat BY SEAT DEFINITION and
labeled as one; (b) K-PLANCK-SMUGGLE fires; (c) non-determination
proved. (a) and (c) can both land.

## The verdict — (a) and (c) BOTH LAND; the kill does not fire

**(c) NON-DETERMINATION, proved.** The readout at the doubling seat is
`4 ^ j` at level `j` for EVERY carried datum (`doubling_readout`), so
any two seats sharing the generator have the same readout at every
level while their data remain whatever they were carried as
(`readout_independent_all_levels`, `data_distinguished`). At the exam
level the readout is 16 for every datum (`examReadout_eq_sixteen`),
while the datum itself is free: with datum `1` carried, datum ≠
readout (`nonidentification_witness`). The sharp form is
`datum_eq_readout_iff`: at this seat, datum = readout holds if and
only if the datum is 16 — the identification has exactly one fixed
point, and reaching it is a choice of what to carry, not a conclusion
the generator can draw.

**(a) THE SEAT DEFINITION, labeled as one.** `identifiedSeat` is the
doubling seat whose datum is SET to the readout's exam value, 16, and
at that seat datum = readout (`identified_datum_eq_readout`). This
equality holds because the seat was built that way. IT IS A SEAT
DEFINITION. A definition cannot discover. Any write-up of this line
that presents `identified_datum_eq_readout` as a derivation of the
datum from the generator — any sentence of the form "the Planck
frequency is computed" without the seat qualifier, or "the Planck
scale is derived" in any form — fires K-PLANCK-SMUGGLE on the
write-up. Those sentences remain FORBIDDEN IN ADVANCE (scope §3).

**K-PLANCK-SMUGGLE DOES NOT FIRE on this module.** No theorem here
derives the datum from the generator. The only theorem equating datum
and readout is the labeled seat definition (a), and the module proves
the datum independent of the readout everywhere else. The exam was not
rigged toward a derivation: outcome (c) is the substantive verdict,
and it is the opposite of a smuggle — the generator provably does not
determine the datum.

**K-PLANCK-EXAM-SWAP DOES NOT FIRE.** The exam seat is P-C5's seat —
the doubling generator at level 2 — fixed in `examSeat` and
`examReadout` below and never moved.

## What the exam does not do

It does not compute a physical frequency, does not derive the Planck
scale, does not amend, inhabit, or cite as filled
`CpecPillarPlanckAbsent`, and does not touch the Planck factor (the
1900 law), which is not the scale (K-PLANCK-FACTOR-BLUR, scope §3).
The datum remains what P-1 made it: carried, named, positive — and,
after this exam, PROVED underdetermined by the seat's own generator.
The licensed outward sentence is the narrow one of scope §9: the
finite seat carries a Planck-named datum under the standing fence, and
the exam verdicted what may be proved between the readout and the
datum, with the verdict named — non-determination, plus one labeled
seat definition.

Tier: NO CLAIM. Dial-ineligible: this brick moves no dial.
-/

import ThetLogos.ReflectionFractalSpectrumPin

namespace ThetLogos.PlanckFrequencyExamPin

open ThetLogos.PlanckScaleSeatPin
open ThetLogos.ReflectionFractalSpectrumPin

/-- **The exam seat (chair P-C5, FIXED).** The seam-reflection
doubling generator at level 2, carrying datum `μ`. This definition is
the seat the exam is run on; it is not moved, specialized, or swapped
anywhere in this module (K-PLANCK-EXAM-SWAP). -/
noncomputable def examSeat (μ : ℝ) (hμ : 0 < μ) : ReflectionFractalSeat :=
  doublingSeat μ hμ

/-- The exam seat is the doubling seat — the fixed seat, by
definition. -/
theorem examSeat_eq (μ : ℝ) (hμ : 0 < μ) :
    examSeat μ hμ = doublingSeat μ hμ :=
  rfl

/-- The seat's datum is the datum it was built carrying: the
projection is the carried `μ` itself, by construction. -/
theorem doublingSeat_datum (μ : ℝ) (hμ : 0 < μ) :
    (doublingSeat μ hμ).muFPlanck = μ :=
  rfl

/-- The readout at the doubling seat, at every level, for every
carried datum: `4 ^ j`. The generator's closed form — pattern `2` at
carried ratio `1/2` — with the datum nowhere in it. -/
theorem doubling_readout (μ : ℝ) (hμ : 0 < μ) (j : ℕ) :
    readout (doublingSeat μ hμ) j = 4 ^ j := by
  show (((doublingSeat μ hμ).patternSize : ℝ)
    * (doublingSeat μ hμ).ratio⁻¹) ^ j = 4 ^ j
  norm_num [doublingSeat]

/-- **Non-determination, the ∀-form (outcome (c)).** Two doubling
seats carrying different data have the same readout at EVERY level:
the generator's readout does not determine the datum, at any level,
for any pair of data. -/
theorem readout_independent_all_levels (μ₁ μ₂ : ℝ) (h₁ : 0 < μ₁)
    (h₂ : 0 < μ₂) (j : ℕ) :
    readout (doublingSeat μ₁ h₁) j = readout (doublingSeat μ₂ h₂) j := by
  rw [doubling_readout, doubling_readout]

/-- The data, meanwhile, stay distinguished: different carried data
are different data at the seat. The seat pair of
`readout_independent_all_levels` and this theorem is the C-2 shape of
the container chain, at this seat: one generator, one readout, the
datum free. -/
theorem data_distinguished (μ₁ μ₂ : ℝ) (h₁ : 0 < μ₁) (h₂ : 0 < μ₂)
    (h : μ₁ ≠ μ₂) :
    (doublingSeat μ₁ h₁).muFPlanck ≠ (doublingSeat μ₂ h₂).muFPlanck :=
  h

/-- The exam readout: P-2's readout at the exam seat, at the exam
level (level 2, chair P-C5). -/
noncomputable def examReadout (μ : ℝ) (hμ : 0 < μ) : ℝ :=
  readout (examSeat μ hμ) 2

/-- The exam readout is 16 — for every carried datum. The number the
generator produces at the exam seat; the datum is not consulted. -/
theorem examReadout_eq_sixteen (μ : ℝ) (hμ : 0 < μ) :
    examReadout μ hμ = 16 :=
  doubling_readout_two μ hμ

/-- The exam readout does not depend on the datum carried: any two
exam seats, whatever they carry, read out the same. -/
theorem examReadout_independent (μ₁ μ₂ : ℝ) (h₁ : 0 < μ₁) (h₂ : 0 < μ₂) :
    examReadout μ₁ h₁ = examReadout μ₂ h₂ := by
  rw [examReadout_eq_sixteen, examReadout_eq_sixteen]

/-- **The identified seat (outcome (a) — A SEAT DEFINITION).** The
doubling seat whose datum is SET to the readout's exam value, 16. The
seat is built this way by the definition below; nothing about the
generator forced the choice, as `datum_eq_readout_iff` proves. -/
noncomputable def identifiedSeat : ReflectionFractalSeat :=
  doublingSeat 16 (by norm_num)

/-- The identified seat's datum is 16 — because it was set to 16. -/
theorem identifiedSeat_datum : identifiedSeat.muFPlanck = 16 :=
  rfl

/-- The identified seat's readout is 16. -/
theorem identified_readout : readout identifiedSeat 2 = 16 :=
  doubling_readout_two 16 (by norm_num)

/-- **Outcome (a), labeled on its face.** At the identified seat,
datum = readout. THIS IS A SEAT DEFINITION: it holds because the
seat's datum was set to the readout's value when the seat was defined
just above. It is not a derivation of the datum from the generator —
`datum_eq_readout_iff` and `nonidentification_witness` prove the
generator alone draws no such conclusion. Any presentation of this
theorem as a derivation fires K-PLANCK-SMUGGLE on the presentation. -/
theorem identified_datum_eq_readout :
    identifiedSeat.muFPlanck = readout identifiedSeat 2 := by
  rw [identified_readout]
  rfl

/-- **The sharp form of the verdict.** At the doubling seat, datum =
readout at the exam level holds if and only if the datum is 16. The
identification of outcome (a) is the unique fixed point of a free
choice: exactly one value of the datum makes the equality true, and
the generator does not choose it — the seat definition in (a) does. -/
theorem datum_eq_readout_iff (μ : ℝ) (hμ : 0 < μ) :
    (doublingSeat μ hμ).muFPlanck = readout (doublingSeat μ hμ) 2
      ↔ μ = 16 := by
  rw [doubling_readout_two]
  constructor
  · intro h
    exact h
  · intro h
    subst h
    rfl

/-- Whenever the carried datum is not the readout's fixed point, the
datum is not the readout: the generator plus a freely carried datum
never accidentally identifies them. -/
theorem datum_ne_readout_of_ne (μ : ℝ) (hμ : 0 < μ) (h : μ ≠ 16) :
    (doublingSeat μ hμ).muFPlanck ≠ readout (doublingSeat μ hμ) 2 := by
  rw [doubling_readout_two]
  exact h

/-- **Non-determination, the ∃-witness (outcome (c)).** Carry datum
`1` at the exam seat: the datum is 1, the readout is 16, and they are
not equal. One generator, one readout, a datum the generator did not
produce and does not constrain. -/
theorem nonidentification_witness :
    (doublingSeat (1 : ℝ) (by norm_num)).muFPlanck
      ≠ readout (doublingSeat (1 : ℝ) (by norm_num)) 2 :=
  datum_ne_readout_of_ne 1 (by norm_num) (by norm_num)

/-- **Two seats, one readout.** The seats carrying `1` and `16` have
different data and the same exam readout: the pair the exam was built
to exhibit, in one statement. -/
theorem two_seats_one_readout :
    (doublingSeat (1 : ℝ) (by norm_num)).muFPlanck
      ≠ (doublingSeat (16 : ℝ) (by norm_num)).muFPlanck
    ∧ readout (doublingSeat (1 : ℝ) (by norm_num)) 2
      = readout (doublingSeat (16 : ℝ) (by norm_num)) 2 := by
  constructor
  · show (1 : ℝ) ≠ 16
    norm_num
  · exact examReadout_independent 1 16 (by norm_num) (by norm_num)

/-- **THE EXAM, verdicted.** The conjunction the line was built to
carry, with the verdict named on its face: the exam readout is 16 for
every carried datum; different data stay different at seats whose
readouts agree; the identified seat — a seat definition, outcome
(a) — has datum = readout; and the witness seat carrying `1` —
outcome (c) — has datum ≠ readout. Non-determination is proved; the
identification exists only where a definition put it. K-PLANCK-SMUGGLE
does not fire: nothing here derives the datum from the generator. -/
theorem planck_frequency_exam :
    (∀ μ : ℝ, ∀ hμ : 0 < μ, examReadout μ hμ = 16)
    ∧ (∀ μ₁ μ₂ : ℝ, ∀ h₁ : 0 < μ₁, ∀ h₂ : 0 < μ₂, μ₁ ≠ μ₂ →
        (doublingSeat μ₁ h₁).muFPlanck ≠ (doublingSeat μ₂ h₂).muFPlanck)
    ∧ identifiedSeat.muFPlanck = readout identifiedSeat 2
    ∧ (doublingSeat (1 : ℝ) (by norm_num)).muFPlanck
        ≠ readout (doublingSeat (1 : ℝ) (by norm_num)) 2 :=
  ⟨fun μ hμ => examReadout_eq_sixteen μ hμ,
   fun μ₁ μ₂ h₁ h₂ h => data_distinguished μ₁ μ₂ h₁ h₂ h,
   identified_datum_eq_readout,
   nonidentification_witness⟩

end ThetLogos.PlanckFrequencyExamPin
