import Mathlib.Tactic
import ThetLogos.ResonanceSpectrum
import ThetLogos.ThermalAcousticPin

open Matrix Finset

namespace ThetLogos

/-!
# TMSA — the thermomagnetic spectral acoustic bridge
# (a rope bridge: a working span across, at exhibit grade)

## Origin

Zero, 2026-12-29, in one sitting: the 5th Thermal field →
acoustic resonance → "the physical sound of hot" → the CMB
seeing → "then can we manipulate thermal acoustics from
Spectral Magnetism" — and then the fire word, verbatim:
**"scope it rope it 🌉 it and build it. Thermomagnetic
spectral acoustic bridge"** (2026-12-29 14:53 EST). Scope
of record:
`thermomagnetic-spectral-acoustic-bridge-scope-2026-12-29.md`.

## What this bridge is

The thermal–acoustic span stands in-tree (TAB-0,
`ThermalAcousticPin`, registering among its forms
`ResonanceSpectrum.gibbs_resonance_phase`: the Gibbs
coherence `(i, j)` rotates at frequency
`β·(lam i² − lam j²)`). The span built here is the corpus's
first **magneto-acoustic coupling object**, in finite form:
a **magnetic spectral register** `b : Fin N → ℝ` (Register A
— declared datum) acting on the laboratory spectrum by
per-level shift, `lamB i := lam i + b i`, and the Gibbs
resonance law derived over the shifted spectrum
(Register B — derived or it dies). "Rope bridge" is the
corpus's bridge genre for exactly this: a working span
across, at exhibit grade, honestly labeled — not a
suspension bridge dressed as one.

Spectral Magnetism (Zero's coinage, scoped 2026-11-08) is
the *question* this exhibit serves. Its identity claim —
spectral state altering weight or gravity — is **not**
assumed, touched, or advanced anywhere in this module
(K-TMSA-IDENTITY fence, below). This module is about
**frequencies only**.

## Fences (on the face)

- **NO CLAIM.** Nothing here is a claim about Nature, a
  physical magnet, or a real acoustic device. Finite
  exhibit only (K-TMSA-BORROW: no literature MHD /
  magnetoacoustics result is imported as ours).
- **Pre-registered DIAL-INELIGIBLE.** This module moves no
  dial, and by its scope it never can: it sharpens a
  candidate's tripwire list, nothing more.
- **K-TMSA-IDENTITY.** Any statement reading this exhibit
  as evidence for the Spectral Magnetism identity (spectral
  state altering weight/gravity) fires this kill on sight.
  Frequencies only.

## Kill register (pre-registered in the scope; verdicts
## are recorded in the lane report, not pre-judged here)

- **K-TMSA-COSTUME** — fires if the content collapses to
  restating TAB-0 with a register that does nothing
  (TMSA-3/4/5 all vacuous or definitional).
- **K-TMSA-BORROW** — fires if a literature result is
  imported as ours.
- **K-TMSA-IDENTITY** — fires on any weight/gravity
  reading of this exhibit.
- **K-TMSA-VACUOUS** — fires if TMSA-3 is not exhibited on
  named numbers as well as proved in general form
  (both-sides certification, house standard).

## Contents

- `shiftedSpectrum` — the shifted spectrum (Register A).
- TMSA-1 `shifted_gibbs_resonance_phase` — the shifted
  resonance law. Honest rank: **corollary by transport** of
  TAB-0's `gibbs_resonance_phase`, labeled as such.
- TMSA-2 `shifted_gibbs_resonance_phase_zero` — at
  `b = 0` the bridge's law is exactly TAB-0's law.
- TMSA-3 `split_frequency`, `split_frequency_ne_zero`,
  `shifted_phase_fin2_split`, `exhibit_split_numbers`,
  `exhibit_unsplit` — degeneracy splitting on `Fin 2`,
  general form, exhibited numbers, and the unsplit side.
- TMSA-4 `resonanceSpectrum_uniform_shift` — the fence
  theorem: the linear gap set is blind to uniform shifts.
- TMSA-5 `frequency_change` — the conversion identity,
  derived by algebra.
-/

-- ============================================================================
-- The datum (Register A — declared)
-- ============================================================================

/-- **The shifted spectrum.** The magnetic spectral register
`b` acts on the laboratory spectrum `lam` by per-level
shift: `lamB i = lam i + b i`. Register A — a declared
datum, not a claim. Tier T2 (definition). -/
def shiftedSpectrum {N : ℕ} (lam b : Fin N → ℝ) : Fin N → ℝ :=
  fun i => lam i + b i

/-- The shift, pointwise (definitional unfolding). -/
theorem shiftedSpectrum_apply {N : ℕ} (lam b : Fin N → ℝ) (i : Fin N) :
    shiftedSpectrum lam b i = lam i + b i :=
  rfl

-- ============================================================================
-- TMSA-1. The shifted resonance law (transport of TAB-0)
-- ============================================================================

/-- **TMSA-1 — the shifted resonance law.** The Gibbs
resonance phase law holds over the shifted spectrum: the
`(i, j)` coherence of the thermal flow rotates at frequency
`β·((lam i + b i)² − (lam j + b j)²)`.

**Honest rank: corollary by transport.** This is TAB-0's
`gibbs_resonance_phase` (`ResonanceSpectrum`) applied to
the shifted spectrum `lam + b` — no new proof content is
claimed for it. Its work in this module is to fix the
statement the rest of the bridge is about. -/
theorem shifted_gibbs_resonance_phase {N : ℕ} (β : ℝ) (lam b : Fin N → ℝ)
    (logZ : ℝ) (s : ℝ) (a : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    diagFlow (gibbsDiagWeights β (shiftedSpectrum lam b) logZ) s a i j
      = Complex.exp (-(Complex.I * (s : ℂ)
          * ((β : ℂ) * (((lam i + b i : ℝ) : ℂ) ^ 2
            - ((lam j + b j : ℝ) : ℂ) ^ 2)))) * a i j :=
  gibbs_resonance_phase β (shiftedSpectrum lam b) logZ s a i j

-- ============================================================================
-- TMSA-2. Reduction at zero register
-- ============================================================================

/-- At the zero register the shifted spectrum is the
laboratory spectrum, exactly. -/
theorem shiftedSpectrum_zero {N : ℕ} (lam : Fin N → ℝ) :
    shiftedSpectrum lam 0 = lam := by
  funext i
  simp [shiftedSpectrum]

/-- **TMSA-2 — reduction at zero register.** At `b = 0` the
bridge's law is exactly TAB-0's law: the right-hand side
below is the statement of `gibbs_resonance_phase` itself.
The bridge contains the old bridge; nothing is renamed. -/
theorem shifted_gibbs_resonance_phase_zero {N : ℕ} (β : ℝ) (lam : Fin N → ℝ)
    (logZ : ℝ) (s : ℝ) (a : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    diagFlow (gibbsDiagWeights β (shiftedSpectrum lam 0) logZ) s a i j
      = Complex.exp (-(Complex.I * (s : ℂ)
          * ((β : ℂ) * ((lam i : ℂ) ^ 2 - (lam j : ℂ) ^ 2)))) * a i j := by
  rw [shiftedSpectrum_zero]
  exact gibbs_resonance_phase β lam logZ s a i j

-- ============================================================================
-- TMSA-3. Degeneracy splitting on Fin 2 (the anti-costume content)
-- ============================================================================

/-- **TMSA-3, algebra.** The split frequency: a degenerate
pair at level `L`, split by the antisymmetric register
`(+δ, −δ)`, resonates at `β·4·L·δ`. Pure algebra, derived
(`ring`), never assumed. -/
theorem split_frequency (β L δ : ℝ) :
    β * ((L + δ) ^ 2 - (L - δ) ^ 2) = β * (4 * L * δ) := by
  ring

/-- **TMSA-3, nonvanishing.** The split frequency is
nonzero whenever `β`, `L` and `δ` are all nonzero: the
register genuinely moves the frequency off the degenerate
value `0`. This is the exhibit's anti-costume witness at
the level of the frequency itself. -/
theorem split_frequency_ne_zero {β L δ : ℝ} (hβ : β ≠ 0) (hL : L ≠ 0)
    (hδ : δ ≠ 0) :
    β * ((L + δ) ^ 2 - (L - δ) ^ 2) ≠ 0 := by
  rw [split_frequency]
  exact mul_ne_zero hβ (mul_ne_zero (mul_ne_zero (by norm_num) hL) hδ)

/-- **TMSA-3, flow form.** On `Fin 2` with both levels at
`L` and any register with `b 0 = δ`, `b 1 = −δ`, the
`(0, 1)` coherence of the Gibbs flow over the shifted
spectrum rotates at the split frequency `β·4·L·δ`. The
finite echo of field-lifted degeneracy (Zeeman /
magnetosonic splitting), as exhibit, labeled. -/
theorem shifted_phase_fin2_split (β L δ logZ s : ℝ)
    (a : Matrix (Fin 2) (Fin 2) ℂ) (b : Fin 2 → ℝ)
    (hb0 : b 0 = δ) (hb1 : b 1 = -δ) :
    diagFlow (gibbsDiagWeights β (shiftedSpectrum (fun _ => L) b) logZ)
        s a 0 1
      = Complex.exp (-(Complex.I * (s : ℂ)
          * (((β * (4 * L * δ) : ℝ) : ℂ)))) * a 0 1 := by
  have h := shifted_gibbs_resonance_phase β (fun _ => L) b logZ s a 0 1
  rw [hb0, hb1] at h
  have hfreq : (β : ℂ) * (((L + δ : ℝ) : ℂ) ^ 2 - ((L + -δ : ℝ) : ℂ) ^ 2)
      = ((β * (4 * L * δ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hfreq] at h
  exact h

/-- **TMSA-3, exhibited on named numbers**
(K-TMSA-VACUOUS's both-sides standard). At `β = 1`,
`L = 1`, `δ = 1` with the concrete register `![1, -1]`, the
`(0, 1)` coherence rotates at frequency exactly `4`. -/
theorem exhibit_split_numbers (s : ℝ) (a : Matrix (Fin 2) (Fin 2) ℂ) :
    diagFlow (gibbsDiagWeights 1 (shiftedSpectrum (fun _ => (1 : ℝ))
        ![1, -1]) 0) s a 0 1
      = Complex.exp (-(Complex.I * (s : ℂ) * (((4 : ℝ) : ℂ)))) * a 0 1 := by
  have h := shifted_phase_fin2_split 1 1 1 0 s a ![1, -1] (by simp) (by simp)
  norm_num at h
  exact h

/-- **TMSA-3, the unsplit side** (both-sides certification,
other direction). At the zero register, a degenerate pair's
coherence does not rotate at all: the flow fixes it,
`diagFlow … a 0 1 = a 0 1`. Zero field, zero frequency —
the baseline the split is measured against. -/
theorem exhibit_unsplit (β L logZ s : ℝ) (a : Matrix (Fin 2) (Fin 2) ℂ) :
    diagFlow (gibbsDiagWeights β (shiftedSpectrum (fun _ => L) 0) logZ)
        s a 0 1 = a 0 1 := by
  rw [shifted_gibbs_resonance_phase_zero]
  simp

-- ============================================================================
-- TMSA-4. The fence theorem: the gap set is blind to uniform shifts
-- ============================================================================

/-- **TMSA-4 — the fence theorem.** The linear gap set is
invariant under uniform shifts of the spectrum:
`resonanceSpectrum (lam + c) = resonanceSpectrum lam`.
Only a **differential** register acts on the gaps; a
uniform spectral offset is gauge-like at this seat. The
exhibit's honest negative, carried at the same volume as
its positives — and the finite shadow of the spectral-state
intuition: the *shape* of the spectral state acts, not its
absolute offset. -/
theorem resonanceSpectrum_uniform_shift {ι : Type*} (lam : ι → ℝ) (c : ℝ) :
    resonanceSpectrum (fun i => lam i + c) = resonanceSpectrum lam := by
  unfold resonanceSpectrum
  congr 1
  funext p
  ring

-- ============================================================================
-- TMSA-5. The conversion identity
-- ============================================================================

/-- **TMSA-5 — the conversion identity.** The exact change
of the `(i, j)` resonance frequency under a register `b`:

`β·[((lam i + b i)² − (lam j + b j)²) − (lam i² − lam j²)]`
`= β·[2·(lam i·b i − lam j·b j) + (b i² − b j²)]`.

The span's conversion law — how a magnetic spectral
register converts into a thermal-acoustic frequency shift —
derived by algebra (`ring`), never assumed. Note the two
channels on the right: a **cross term**, linear in the
register and weighted by the laboratory levels, and a
**pure register term**, quadratic in `b`. A register where
the laboratory spectrum is degenerate (`lam i = lam j`)
still shifts the frequency through the pure term alone
unless `b i² = b j²` — and TMSA-3 is the cross term at
work on a degenerate pair. -/
theorem frequency_change {N : ℕ} (β : ℝ) (lam b : Fin N → ℝ) (i j : Fin N) :
    β * (((lam i + b i) ^ 2 - (lam j + b j) ^ 2) - (lam i ^ 2 - lam j ^ 2))
      = β * (2 * (lam i * b i - lam j * b j) + (b i ^ 2 - b j ^ 2)) := by
  ring

end ThetLogos
