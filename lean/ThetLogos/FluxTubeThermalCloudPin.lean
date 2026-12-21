-- ============================================================================
-- LANE GRADE ONLY — built in an isolated worktree, not integrated, not in
-- the census. NO CLAIM. Dials 1/4, move 0.
-- Brick F2 — FluxTubeThermalCloudPin: the Gibbs cloud over the tube.
-- Governing scope: seeing-scope-flux-tube-thermal-strings-2026-12-19.md
-- §4 Seat F2. Prep audit: flux-queue-prep/F2-audit.md; skeleton:
-- flux-queue-prep/F2-skeleton.lean.draft (statement shape followed).
-- ============================================================================

import Mathlib.Tactic
import ThetLogos.ModularVariance
import ThetLogos.TstStringLengthTensionCloudPin
import ThetLogos.FluxTubeLinearSeatPin

/-!
# ThetLogos.FluxTubeThermalCloudPin — the Gibbs cloud over the tube (F2)

Zero seeing 2026-12-19 ("Heisenberg quantum flux tube thermal
strings"), priced at Zero's word 2026-12-19 17:08 EST. Scope:
`seeing-scope-flux-tube-thermal-strings-2026-12-19.md` §4 Seat F2.
**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0.**

**Lane grade only.** This module was built in an isolated worktree
on top of F1 (`FluxTubeLinearSeatPin`, banked at lane grade, copied
byte-identical into this worktree and cited at lane grade on this
face). It is not integrated and not in the census.

## Seat (finite, bare units, retained on face)

Seat F1's ordered chain, links `Fin n`. A configuration is a
link-activation pattern `x : Fin n → Fin 2` (link `i` inactive iff
`x i = 0`, active iff `x i = 1`). Energy
`E(x) = τ • #{active links}`, `τ : ℝ` the uniform link cost carried
from F1 (seat datum — no value, no units). Gibbs weights from
`ModularVariance.gibbsProb` at slope `β : ℝ` — `β` is an INPUT in
every statement (K-MASSGIBBS-SPLIT stands; no derived temperature).

## What is claimed at build (conjuncts priced by the scope)

1. **Partition factorization:** `partSum E β = (1 + exp (−βτ))ⁿ`.
2. **Mean extension:** `𝔼[#active] = n / (exp (βτ) + 1)`.
3. **Cloud variance:** `Var(#active) = n • exp (βτ) / (exp (βτ) + 1)²`.
4. **Hot card:** at `β = 0`, mean `n/2`, variance `n/4` — the
   maximal-spread seat of this cloud.

These honestly generalise `TstStringLengthTensionCloudPin`
declarations 7–9 (the `Fin 2` closed forms) to `n` independent links.
They are NOT substitution instances of those declarations (the
dipole's energy is quadratic in its separation; this seat's energy
is linear in the activation count) — declarations 7–9 supply the
form, this brick supplies the `n`-link content.

## Fences on the face

- **Independent-link activation is this seat's stated model.** It is
  a thermal cloud over **extension count**, not a model of the QCD
  tube's transverse quantum fluctuations. No correlated or
  transverse fluctuation structure is stated or implied; no in-tree
  carrier for one exists.
- **The variance here is Gibbs variance. K-TSTLT-UNCERTAINTY is
  inherited in full** (from `TstStringLengthTensionCloudPin`
  declaration 10, `failed_closures`): no uncertainty principle, no
  conjugate observable, no positive variance floor — the `n`-link
  variance still tends to `0` as `βτ → ∞` at fixed `n` — and no `ħ`
  appears anywhere in this seat.
- K-TSTLT-CONTINUUM stands: finite `Fin n → Fin 2` configurations;
  no continuum string, no `α′`, no spectrum, no Lüscher term.
- No physical value or units for `τ` or `β`; no QCD evidence is
  claimed for any finite identity proved here.

## Must NOT decide (Zero's chairs, scope §7)

- Correlated / transverse fluctuation structure (no carrier).
- A derived `β` (K-MASSGIBBS-SPLIT).
- Any Hagedorn-style reading of the hot card (conjunct 4).
- That this seat's `τ` is the cloud pin's `tension s` (chair 4).
- The rope identification (chair 3).

## Pre-registered kills

- **K-FT-CLOUD-FACTOR** — fires if the factorization is obtained by
  silently assuming independence that the seat's energy does not
  actually give. Here independence is the energy's own additive
  form: `tubeEnergy_eq_sum` displays `E(x)` as a sum over links of
  per-link costs depending only on `x i`, and conjunct 1's proof
  runs through that display (`Real.exp_sum` +
  `Finset.prod_univ_sum`), never through an assumed product form.
- **K-FT-CLOUD-COSTUME** — fires if this brick restates the cloud
  pin's `Fin 2` formulas with `n` symbols and no tube datum from
  F1. The tube datum carried: F1's link carrier `Fin n` and its
  uniform link cost `τ`, with `tubeEnergy_eq_sum` tying the Gibbs
  energy to F1's link-sum shape (`u i = if x i = 1 then τ else 0`,
  zero endpoint terms), and `tubeEnergy_eq_tubeTotal` stating the
  energy is literally F1's `tubeTotal 0 0 u` at that cost function.
- K-TSTLT-UNCERTAINTY, K-TSTLT-CONTINUUM — standing, inherited.

## Shape notes (audit §6, not hidden)

- S5: conjuncts 1–4 are identities at every real `τ`, `β`; the
  scope's "`τ > 0` where strictness is needed" attaches to no
  conjunct here, so no `τ` hypothesis is carried.
- S6: stated for all `n : ℕ` (scope §4 F2 does not restate F1's
  `n ≥ 1`; the identities hold at `n = 0`).
- S3: `activeCount` is defined in indicator-sum form; the
  filter-card form `#{i | x i = 1}` is the same number
  (`activeCount_eq_card_filter`, proved below).
-/

namespace ThetLogos

open ModularVariance

/-- **Active-link count** (definition): the number of active links
of the configuration `x : Fin n → Fin 2`, as a real number — the
observable whose Gibbs mean and variance are conjuncts 2–4.
Indicator-sum form of `#{i | x i = 1}` (audit S3). -/
def activeCount {n : ℕ} (x : Fin n → Fin 2) : ℝ :=
  ∑ i, (if x i = 1 then (1 : ℝ) else 0)

/-- **Tube energy** (definition): `E(x) = τ • #{active links}` —
F1's uniform link cost `τ` times the activation count. This is the
energy fed to `ModularVariance.gibbsProb` at this seat. -/
def tubeEnergy {n : ℕ} (τ : ℝ) (x : Fin n → Fin 2) : ℝ :=
  τ * activeCount x

/-- The indicator-sum form of `activeCount` is the filter-card form
`#{i | x i = 1}` (audit S3, owed elementary lemma). -/
theorem activeCount_eq_card_filter {n : ℕ} (x : Fin n → Fin 2) :
    activeCount x
      = ((Finset.univ.filter (fun i => x i = 1)).card : ℝ) := by
  unfold activeCount
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x i = 1 <;> simp [h]

/-- **Additive form of the tube energy** (the K-FT-CLOUD-FACTOR
display): the energy is a sum over links of per-link costs, each
depending only on that link's own activation:
`E(x) = ∑ i, (if x i = 1 then τ else 0)`. Independence is read off
THIS form — it is the energy's own shape (F1's link sum with
`u i = if x i = 1 then τ else 0`), never an assumption added later. -/
theorem tubeEnergy_eq_sum {n : ℕ} (τ : ℝ) (x : Fin n → Fin 2) :
    tubeEnergy τ x = ∑ i, (if x i = 1 then τ else 0) := by
  unfold tubeEnergy activeCount
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x i = 1 <;> simp [h]

/-- **The tube datum from F1, carried literally** (the
K-FT-CLOUD-COSTUME tie): the Gibbs energy at this seat IS F1's
`tubeTotal` with zero endpoint terms and link costs
`u i = if x i = 1 then τ else 0`. F1 is cited at lane grade (it is
banked at lane grade in its own worktree, not integrated). -/
theorem tubeEnergy_eq_tubeTotal {n : ℕ} (τ : ℝ) (x : Fin n → Fin 2) :
    tubeEnergy τ x
      = FluxTubeLinearSeatPin.tubeTotal (n := n) 0 0
          (fun i => if x i = 1 then τ else 0) := by
  rw [tubeEnergy_eq_sum]
  unfold FluxTubeLinearSeatPin.tubeTotal
  simp

/-! ## Factorization machinery (the brick's own assembly, audit §4 M1–M2)

The per-link Gibbs factor, the sum-over-configurations /
product-over-links step (`Finset.prod_univ_sum`), and the one- and
two-coordinate factorization lemmas the moment computations consume.
Everything below is derived from `tubeEnergy_eq_sum` — the energy's
own additive form. -/

/-- **Per-link Gibbs factor**: the Boltzmann factor of a single link
in state `j : Fin 2` at uniform cost `τ` and slope `β`. -/
noncomputable def ftcLink (τ β : ℝ) (j : Fin 2) : ℝ :=
  Real.exp (-(β * (if j = 1 then τ else 0)))

/-- **Per-link indicator**: `1` on the active state, `0` on the
inactive state. -/
def ftcInd (j : Fin 2) : ℝ :=
  if j = 1 then (1 : ℝ) else 0

theorem ftcInd_mul_self (j : Fin 2) : ftcInd j * ftcInd j = ftcInd j := by
  unfold ftcInd
  by_cases h : j = 1 <;> simp [h]

theorem ftcLink_zero (τ β : ℝ) : ftcLink τ β 0 = 1 := by
  unfold ftcLink
  simp

theorem ftcLink_one (τ β : ℝ) :
    ftcLink τ β 1 = Real.exp (-(β * τ)) := by
  unfold ftcLink
  simp

/-- The per-link factor sum: `∑ j : Fin 2, ftcLink τ β j
= 1 + exp (−(β * τ))`. -/
theorem ftcLink_sum (τ β : ℝ) :
    (∑ j : Fin 2, ftcLink τ β j) = 1 + Real.exp (-(β * τ)) := by
  rw [Fin.sum_univ_two, ftcLink_zero, ftcLink_one]

/-- The per-link indicator-weighted factor sum:
`∑ j : Fin 2, ftcInd j * ftcLink τ β j = exp (−(β * τ))`. -/
theorem ftcInd_ftcLink_sum (τ β : ℝ) :
    (∑ j : Fin 2, ftcInd j * ftcLink τ β j)
      = Real.exp (-(β * τ)) := by
  rw [Fin.sum_univ_two]
  unfold ftcInd
  rw [ftcLink_zero, ftcLink_one]
  simp

/-- **Sum over configurations of a product over links factors**
(audit §4: `Finset.prod_univ_sum` read right-to-left, bridged by
`Fintype.piFinset_univ`; in-tree precedent
`LatticeGramAssembly.sum_piFinset_prod`). -/
theorem ftc_sum_prod {n : ℕ} (g : Fin n → Fin 2 → ℝ) :
    (∑ x : Fin n → Fin 2, ∏ i, g i (x i)) = ∏ i, ∑ j, g i j := by
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin 2)))
    (fun i j => g i j)
  rw [Fintype.piFinset_univ] at h
  simpa using h.symm

/-- **The Boltzmann weight of a configuration factors over links**,
through `tubeEnergy_eq_sum` (the energy's own additive form) and
`Real.exp_sum` — K-FT-CLOUD-FACTOR's displayed route. -/
theorem ftc_weight_eq_prod {n : ℕ} (τ β : ℝ) (x : Fin n → Fin 2) :
    Real.exp (-(β * tubeEnergy τ x)) = ∏ i, ftcLink τ β (x i) := by
  rw [tubeEnergy_eq_sum]
  have h1 : -(β * ∑ i, (if x i = 1 then τ else 0))
      = ∑ i, -(β * (if x i = 1 then τ else 0)) := by
    rw [Finset.mul_sum, Finset.sum_neg_distrib]
  rw [h1, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rfl

/-- **One-coordinate factorization**: summing a one-link observable
times the factored weight over all configurations splits off that
link's own factor sum, leaving the product of the other links'
factor sums. -/
theorem ftc_sum_prod_single {n : ℕ} (τ β : ℝ) (f : Fin 2 → ℝ) (i : Fin n) :
    (∑ x : Fin n → Fin 2, f (x i) * ∏ k, ftcLink τ β (x k))
      = (∑ j, f j * ftcLink τ β j)
        * ∏ k ∈ Finset.univ.erase i, ∑ j, ftcLink τ β j := by
  have hterm : ∀ x : Fin n → Fin 2,
      f (x i) * ∏ k, ftcLink τ β (x k)
        = ∏ k, (if k = i then f (x k) * ftcLink τ β (x k)
                else ftcLink τ β (x k)) := by
    intro x
    rw [← Finset.mul_prod_erase Finset.univ
      (fun k => (if k = i then f (x k) * ftcLink τ β (x k)
                 else ftcLink τ β (x k))) (Finset.mem_univ i)]
    have h1 : (if i = i then f (x i) * ftcLink τ β (x i)
                else ftcLink τ β (x i)) = f (x i) * ftcLink τ β (x i) :=
      if_pos rfl
    have h2 : ∀ k ∈ Finset.univ.erase i,
        (if k = i then f (x k) * ftcLink τ β (x k) else ftcLink τ β (x k))
          = ftcLink τ β (x k) := by
      intro k hk
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      exact if_neg (fun h => hki h)
    rw [h1, Finset.prod_congr rfl h2, ← Finset.mul_prod_erase Finset.univ
      (fun k => ftcLink τ β (x k)) (Finset.mem_univ i)]
    ring
  rw [Finset.sum_congr rfl (fun x _ => hterm x)]
  have hprod : (∑ x : Fin n → Fin 2, ∏ k, (if k = i then f (x k) * ftcLink τ β (x k)
        else ftcLink τ β (x k)))
      = ∏ k, ∑ j, (if k = i then f j * ftcLink τ β j else ftcLink τ β j) :=
    ftc_sum_prod (fun k j => if k = i then f j * ftcLink τ β j else ftcLink τ β j)
  rw [hprod,
    ← Finset.mul_prod_erase Finset.univ
      (fun k => ∑ j, (if k = i then f j * ftcLink τ β j
                      else ftcLink τ β j)) (Finset.mem_univ i)]
  have h1 : (∑ j, (if i = i then f j * ftcLink τ β j else ftcLink τ β j))
      = ∑ j, f j * ftcLink τ β j :=
    Finset.sum_congr rfl (fun j _ => if_pos rfl)
  have h2 : ∀ k ∈ Finset.univ.erase i,
      (∑ j, (if k = i then f j * ftcLink τ β j else ftcLink τ β j))
        = ∑ j, ftcLink τ β j := by
    intro k hk
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    exact Finset.sum_congr rfl (fun j _ => if_neg (fun h => hki h))
  rw [h1, Finset.prod_congr rfl h2]

/-- **Two-coordinate factorization** (`i ≠ j`): summing a product of
one-link observables at two distinct links times the factored weight
splits off both links' factor sums. -/
theorem ftc_sum_prod_pair {n : ℕ} (τ β : ℝ) (f g : Fin 2 → ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    (∑ x : Fin n → Fin 2, f (x i) * g (x j) * ∏ k, ftcLink τ β (x k))
      = (∑ t, f t * ftcLink τ β t) * (∑ t, g t * ftcLink τ β t)
        * ∏ k ∈ (Finset.univ.erase i).erase j, ∑ t, ftcLink τ β t := by
  classical
  have hji : j ≠ i := fun h => hij h.symm
  have hterm : ∀ x : Fin n → Fin 2,
      f (x i) * g (x j) * ∏ k, ftcLink τ β (x k)
        = ∏ k, (if k = i then f (x k) * ftcLink τ β (x k)
                else if k = j then g (x k) * ftcLink τ β (x k)
                else ftcLink τ β (x k)) := by
    intro x
    set G : Fin n → ℝ := fun k =>
      (if k = i then f (x k) * ftcLink τ β (x k)
       else if k = j then g (x k) * ftcLink τ β (x k)
       else ftcLink τ β (x k)) with hG
    have hsplit : ∏ k, G k
        = G i * (G j * ∏ k ∈ (Finset.univ.erase i).erase j, G k) := by
      rw [← Finset.mul_prod_erase Finset.univ G (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) G
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
    have hGi : G i = f (x i) * ftcLink τ β (x i) := if_pos rfl
    have hGj : G j = g (x j) * ftcLink τ β (x j) := by
      show (if j = i then f (x j) * ftcLink τ β (x j)
            else if j = j then g (x j) * ftcLink τ β (x j)
            else ftcLink τ β (x j)) = _
      rw [if_neg hji, if_pos rfl]
    have hGk : ∀ k ∈ (Finset.univ.erase i).erase j, G k = ftcLink τ β (x k) := by
      intro k hk
      have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
      have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      show (if k = i then f (x k) * ftcLink τ β (x k)
            else if k = j then g (x k) * ftcLink τ β (x k)
            else ftcLink τ β (x k)) = _
      rw [if_neg hk2, if_neg hk1]
    have hwsplit : ∏ k, ftcLink τ β (x k)
        = ftcLink τ β (x i)
          * (ftcLink τ β (x j)
            * ∏ k ∈ (Finset.univ.erase i).erase j, ftcLink τ β (x k)) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun k => ftcLink τ β (x k))
          (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i)
          (fun k => ftcLink τ β (x k))
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
    rw [hsplit, hGi, hGj, Finset.prod_congr rfl hGk, hwsplit]
    ring
  rw [Finset.sum_congr rfl (fun x _ => hterm x)]
  have hprod : (∑ x : Fin n → Fin 2, ∏ k, (if k = i then f (x k) * ftcLink τ β (x k)
        else if k = j then g (x k) * ftcLink τ β (x k) else ftcLink τ β (x k)))
      = ∏ k, ∑ t, (if k = i then f t * ftcLink τ β t
        else if k = j then g t * ftcLink τ β t else ftcLink τ β t) :=
    ftc_sum_prod (fun k t => if k = i then f t * ftcLink τ β t
      else if k = j then g t * ftcLink τ β t else ftcLink τ β t)
  rw [hprod]
  set S : Fin n → ℝ := fun k => ∑ t,
    (if k = i then f t * ftcLink τ β t
     else if k = j then g t * ftcLink τ β t
     else ftcLink τ β t) with hS
  have hsplit : ∏ k, S k
      = S i * (S j * ∏ k ∈ (Finset.univ.erase i).erase j, S k) := by
    rw [← Finset.mul_prod_erase Finset.univ S (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) S
        (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
  have hSi : S i = ∑ t, f t * ftcLink τ β t :=
    Finset.sum_congr rfl (fun t _ => if_pos rfl)
  have hSj : S j = ∑ t, g t * ftcLink τ β t := by
    apply Finset.sum_congr rfl
    intro t _
    show (if j = i then f t * ftcLink τ β t
          else if j = j then g t * ftcLink τ β t
          else ftcLink τ β t) = g t * ftcLink τ β t
    rw [if_neg hji, if_pos rfl]
  have hSk : ∀ k ∈ (Finset.univ.erase i).erase j,
      S k = ∑ t, ftcLink τ β t := by
    intro k hk
    have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
    have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    apply Finset.sum_congr rfl
    intro t _
    show (if k = i then f t * ftcLink τ β t
          else if k = j then g t * ftcLink τ β t
          else ftcLink τ β t) = ftcLink τ β t
    rw [if_neg hk2, if_neg hk1]
  rw [hsplit, hSi, hSj, Finset.prod_congr rfl hSk]
  ring

/-- Expectation of a sum of observables is the sum of the
expectations (finite linearity of `gibbsExpect`, assembled here). -/
theorem ftc_gibbsExpect_sum {n : ℕ} {ι : Type*} [Fintype ι]
    (τ β : ℝ) (F : ι → (Fin n → Fin 2) → ℝ) :
    gibbsExpect (tubeEnergy τ) β (fun x => ∑ i, F i x)
      = ∑ i, gibbsExpect (tubeEnergy τ) β (F i) := by
  show (∑ x, gibbsProb (tubeEnergy τ) β x * ∑ i, F i x)
      = ∑ i, ∑ x, gibbsProb (tubeEnergy τ) β x * F i x
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

/-- The partition sum split at one link:
`partSum = (per-link sum) * ∏ (other links' per-link sums)`. -/
theorem ftc_partSum_split {n : ℕ} (τ β : ℝ) (i : Fin n) :
    partSum (tubeEnergy (n := n) τ) β
      = (∑ j, ftcLink τ β j)
        * ∏ k ∈ Finset.univ.erase i, ∑ j, ftcLink τ β j := by
  have h : partSum (tubeEnergy (n := n) τ) β
      = ∏ k : Fin n, ∑ j, ftcLink τ β j := by
    have h1 : partSum (tubeEnergy (n := n) τ) β
        = ∑ x : Fin n → Fin 2, Real.exp (-(β * tubeEnergy (n := n) τ x)) := rfl
    rw [h1, Finset.sum_congr rfl (fun x _ => ftc_weight_eq_prod τ β x)]
    exact ftc_sum_prod (fun _ j => ftcLink τ β j)
  rw [h, ← Finset.mul_prod_erase Finset.univ
    (fun k => ∑ j, ftcLink τ β j) (Finset.mem_univ i)]

/-- The partition sum split at two distinct links. -/
theorem ftc_partSum_split_pair {n : ℕ} (τ β : ℝ) {i j : Fin n} (hij : i ≠ j) :
    partSum (tubeEnergy (n := n) τ) β
      = (∑ t, ftcLink τ β t) * ((∑ t, ftcLink τ β t)
        * ∏ k ∈ (Finset.univ.erase i).erase j, ∑ t, ftcLink τ β t) := by
  have h : partSum (tubeEnergy (n := n) τ) β
      = ∏ k : Fin n, ∑ t, ftcLink τ β t := by
    have h1 : partSum (tubeEnergy (n := n) τ) β
        = ∑ x : Fin n → Fin 2, Real.exp (-(β * tubeEnergy (n := n) τ x)) := rfl
    rw [h1, Finset.sum_congr rfl (fun x _ => ftc_weight_eq_prod τ β x)]
    exact ftc_sum_prod (fun _ t => ftcLink τ β t)
  rw [h, ← Finset.mul_prod_erase Finset.univ
      (fun k => ∑ t, ftcLink τ β t) (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i)
      (fun k => ∑ t, ftcLink τ β t)
      (Finset.mem_erase.mpr ⟨fun hh => hij hh.symm, Finset.mem_univ j⟩)]

/-- **One-link Gibbs probability of being active**:
`𝔼[indicator of link i] = exp(−βτ) / (1 + exp(−βτ))`, by the
one-coordinate factorization and cancellation of the other links'
factor product (strictly positive, hence nonzero). -/
theorem ftc_expect_ind {n : ℕ} (τ β : ℝ) (i : Fin n) :
    gibbsExpect (tubeEnergy τ) β (fun x => ftcInd (x i))
      = Real.exp (-(β * τ)) / (1 + Real.exp (-(β * τ))) := by
  have hS : (0:ℝ) < 1 + Real.exp (-(β * τ)) :=
    add_pos_of_pos_of_nonneg zero_lt_one (le_of_lt (Real.exp_pos _))
  have hP : (0:ℝ) < ∏ k ∈ Finset.univ.erase i, ∑ j, ftcLink τ β j := by
    apply Finset.prod_pos
    intro k _
    rw [ftcLink_sum]
    exact hS
  rw [gibbsExpect_eq_ratio]
  have hnum : (∑ x, (fun x => ftcInd (x i)) x
        * Real.exp (-(β * tubeEnergy τ x)))
      = Real.exp (-(β * τ))
        * ∏ k ∈ Finset.univ.erase i, ∑ j, ftcLink τ β j := by
    have h1 : ∀ x : Fin n → Fin 2,
        (fun x => ftcInd (x i)) x * Real.exp (-(β * tubeEnergy τ x))
          = ftcInd (x i) * ∏ k, ftcLink τ β (x k) := by
      intro x
      rw [ftc_weight_eq_prod τ β x]
    rw [Finset.sum_congr rfl (fun x _ => h1 x),
      ftc_sum_prod_single τ β ftcInd i, ftcInd_ftcLink_sum]
  rw [hnum, ftc_partSum_split τ β i]
  have h := mul_div_mul_right (Real.exp (-(β * τ))) (∑ j, ftcLink τ β j)
    (ne_of_gt hP)
  rw [ftcLink_sum] at h
  rw [ftcLink_sum]
  exact h

/-- **Two-link Gibbs probability of both being active** (`i ≠ j`):
`𝔼[indᵢ · indⱼ] = (exp(−βτ))² / (1 + exp(−βτ))²`. -/
theorem ftc_expect_ind_pair {n : ℕ} (τ β : ℝ) {i j : Fin n} (hij : i ≠ j) :
    gibbsExpect (tubeEnergy τ) β (fun x => ftcInd (x i) * ftcInd (x j))
      = (Real.exp (-(β * τ))) ^ 2 / (1 + Real.exp (-(β * τ))) ^ 2 := by
  have hS : (0:ℝ) < 1 + Real.exp (-(β * τ)) :=
    add_pos_of_pos_of_nonneg zero_lt_one (le_of_lt (Real.exp_pos _))
  have hP : (0:ℝ) < ∏ k ∈ (Finset.univ.erase i).erase j,
      ∑ t, ftcLink τ β t := by
    apply Finset.prod_pos
    intro k _
    rw [ftcLink_sum]
    exact hS
  rw [gibbsExpect_eq_ratio]
  have hnum : (∑ x, (fun x => ftcInd (x i) * ftcInd (x j)) x
        * Real.exp (-(β * tubeEnergy τ x)))
      = Real.exp (-(β * τ)) * (Real.exp (-(β * τ))
        * ∏ k ∈ (Finset.univ.erase i).erase j, ∑ t, ftcLink τ β t) := by
    have h1 : ∀ x : Fin n → Fin 2,
        (fun x => ftcInd (x i) * ftcInd (x j)) x
          * Real.exp (-(β * tubeEnergy τ x))
          = ftcInd (x i) * ftcInd (x j) * ∏ k, ftcLink τ β (x k) := by
      intro x
      rw [ftc_weight_eq_prod τ β x]
    rw [Finset.sum_congr rfl (fun x _ => h1 x),
      ftc_sum_prod_pair τ β ftcInd ftcInd hij, ftcInd_ftcLink_sum]
    ring
  rw [hnum, ftc_partSum_split_pair τ β hij, ftcLink_sum]
  field_simp

/-! ## The four conjuncts -/

/-- **Conjunct 1 — partition factorization:**
`partSum (tubeEnergy τ) β = (1 + exp (−(β * τ)))^n`.
Route (audit §4): unfold `partSum`; per configuration the weight
factors by `ftc_weight_eq_prod` (`tubeEnergy_eq_sum` +
`Real.exp_sum`); the sum over configurations factors by
`ftc_sum_prod` (`Finset.prod_univ_sum`); each per-link sum is
`ftcLink_sum`; close by `Finset.prod_const` + `Fintype.card_fin`. -/
theorem tubePartSum_eq {n : ℕ} (τ β : ℝ) :
    partSum (tubeEnergy (n := n) τ) β = (1 + Real.exp (-(β * τ))) ^ n := by
  show (∑ x : Fin n → Fin 2, Real.exp (-(β * tubeEnergy (n := n) τ x))) = _
  rw [Finset.sum_congr rfl (fun x _ => ftc_weight_eq_prod τ β x),
    ftc_sum_prod]
  rw [Finset.prod_congr rfl (fun k _ => ftcLink_sum τ β)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Internal form of the mean: `𝔼[#active] = n • (exp(−βτ) / (1 + exp(−βτ)))`,
before the conversion `exp(−βτ)/(1+exp(−βτ)) = 1/(exp(βτ)+1)`. -/
theorem ftc_mean_active {n : ℕ} (τ β : ℝ) :
    gibbsExpect (tubeEnergy (n := n) τ) β (activeCount (n := n))
      = (n : ℝ) * (Real.exp (-(β * τ)) / (1 + Real.exp (-(β * τ)))) := by
  have hdecomp : gibbsExpect (tubeEnergy (n := n) τ) β (activeCount (n := n))
      = ∑ i : Fin n, gibbsExpect (tubeEnergy (n := n) τ) β
          (fun x : Fin n → Fin 2 => ftcInd (x i)) := by
    have h : (activeCount (n := n))
        = fun x : Fin n → Fin 2 => ∑ i, ftcInd (x i) := rfl
    rw [h]
    exact ftc_gibbsExpect_sum τ β (fun i x => ftcInd (x i))
  rw [hdecomp, Finset.sum_congr rfl (fun i _ => ftc_expect_ind τ β i),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Conversion: `exp(−βτ) / (1 + exp(−βτ)) = 1 / (exp(βτ) + 1)`,
from `exp(βτ) * exp(−βτ) = 1`. -/
theorem ftc_ratio_eq (τ β : ℝ) :
    Real.exp (-(β * τ)) / (1 + Real.exp (-(β * τ)))
      = 1 / (Real.exp (β * τ) + 1) := by
  have haE : Real.exp (β * τ) * Real.exp (-(β * τ)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hE : (0:ℝ) < Real.exp (β * τ) + 1 :=
    add_pos_of_nonneg_of_pos (le_of_lt (Real.exp_pos _)) zero_lt_one
  have ha : (0:ℝ) < 1 + Real.exp (-(β * τ)) :=
    add_pos_of_pos_of_nonneg zero_lt_one (le_of_lt (Real.exp_pos _))
  rw [div_eq_div_iff (ne_of_gt ha) (ne_of_gt hE)]
  nlinarith [haE]

/-- **Conjunct 2 — mean extension:**
`𝔼[#active] = n / (exp (βτ) + 1)`, as the exact `gibbsExpect`
application `gibbsExpect (tubeEnergy τ) β activeCount`. Route
(audit §4, M2): indicator expansion of `activeCount`, expectation
linearity, and the one-coordinate factorization `ftc_expect_ind`
per fixed link. -/
theorem tubeMeanActive_eq {n : ℕ} (τ β : ℝ) :
    gibbsExpect (tubeEnergy (n := n) τ) β (activeCount (n := n))
      = (n : ℝ) / (Real.exp (β * τ) + 1) := by
  rw [ftc_mean_active, ftc_ratio_eq, mul_one_div]

/-- Internal second moment:
`𝔼[(#active)²] = n•(a/S) + n•((n−1)•(a²/S²))` with
`a = exp(−βτ)`, `S = 1 + a` — diagonal terms contribute the
one-link probability, off-diagonal terms the two-link probability. -/
theorem ftc_second_moment {n : ℕ} (τ β : ℝ) :
    gibbsExpect (tubeEnergy (n := n) τ) β (fun x => ((activeCount (n := n)) x) ^ 2)
      = (n : ℝ) * (Real.exp (-(β * τ)) / (1 + Real.exp (-(β * τ))))
        + (n : ℝ) * (((n : ℝ) - 1)
          * ((Real.exp (-(β * τ))) ^ 2
            / (1 + Real.exp (-(β * τ))) ^ 2)) := by
  have hdecomp : gibbsExpect (tubeEnergy (n := n) τ) β
        (fun x : Fin n → Fin 2 => ((activeCount (n := n)) x) ^ 2)
      = ∑ i : Fin n, ∑ j : Fin n, gibbsExpect (tubeEnergy (n := n) τ) β
          (fun x : Fin n → Fin 2 => ftcInd (x i) * ftcInd (x j)) := by
    have hsq : (fun x : Fin n → Fin 2 => ((activeCount (n := n)) x) ^ 2)
        = fun x => ∑ i, ∑ j, ftcInd (x i) * ftcInd (x j) := by
      funext x
      show (∑ i, ftcInd (x i)) ^ 2 = _
      rw [pow_two, Finset.sum_mul_sum]
    rw [hsq, ftc_gibbsExpect_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact ftc_gibbsExpect_sum τ β (fun j x => ftcInd (x i) * ftcInd (x j))
  rw [hdecomp]
  have hinner : ∀ i : Fin n,
      (∑ j, gibbsExpect (tubeEnergy τ) β
          (fun x => ftcInd (x i) * ftcInd (x j)))
        = Real.exp (-(β * τ)) / (1 + Real.exp (-(β * τ)))
          + ((n : ℝ) - 1) * ((Real.exp (-(β * τ))) ^ 2
              / (1 + Real.exp (-(β * τ))) ^ 2) := by
    intro i
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        exact Fin.elim0 i
      · exact h
    rw [← Finset.add_sum_erase Finset.univ
      (fun j => gibbsExpect (tubeEnergy τ) β
        (fun x => ftcInd (x i) * ftcInd (x j))) (Finset.mem_univ i)]
    have hdiag : gibbsExpect (tubeEnergy (n := n) τ) β
          (fun x : Fin n → Fin 2 => ftcInd (x i) * ftcInd (x i))
        = Real.exp (-(β * τ)) / (1 + Real.exp (-(β * τ))) := by
      have hfun : (fun x : Fin n → Fin 2 => ftcInd (x i) * ftcInd (x i))
          = (fun x : Fin n → Fin 2 => ftcInd (x i)) :=
        funext fun x => ftcInd_mul_self (x i)
      rw [hfun]
      exact ftc_expect_ind τ β i
    have hoff : (∑ j ∈ Finset.univ.erase i, gibbsExpect (tubeEnergy τ) β
          (fun x => ftcInd (x i) * ftcInd (x j)))
        = ((n : ℝ) - 1) * ((Real.exp (-(β * τ))) ^ 2
            / (1 + Real.exp (-(β * τ))) ^ 2) := by
      rw [Finset.sum_congr rfl (fun j hj => by
        have hji : i ≠ j := by
          have h := (Finset.mem_erase.mp hj).1
          exact fun hh => h hh.symm
        exact ftc_expect_ind_pair τ β hji :
        ∀ j ∈ Finset.univ.erase i, gibbsExpect (tubeEnergy τ) β
            (fun x => ftcInd (x i) * ftcInd (x j))
          = (Real.exp (-(β * τ))) ^ 2 / (1 + Real.exp (-(β * τ))) ^ 2)]
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
      rw [nsmul_eq_mul, Nat.cast_sub hn1, Nat.cast_one]
    rw [hdiag, hoff]
  rw [Finset.sum_congr rfl (fun i _ => hinner i), Finset.sum_add_distrib,
    Finset.sum_const, Finset.sum_const]
  simp [nsmul_eq_mul]

/-- Conversion: `exp(−βτ) / (1 + exp(−βτ))² = exp(βτ) / (exp(βτ) + 1)²`,
from `exp(βτ) * exp(−βτ) = 1`. -/
theorem ftc_var_ratio_eq (τ β : ℝ) :
    Real.exp (-(β * τ)) / (1 + Real.exp (-(β * τ))) ^ 2
      = Real.exp (β * τ) / (Real.exp (β * τ) + 1) ^ 2 := by
  have haE : Real.exp (β * τ) * Real.exp (-(β * τ)) = 1 := by
    rw [← Real.exp_add]
    simp
  have haE' : Real.exp (-(β * τ)) * Real.exp (β * τ) = 1 := by
    rw [mul_comm]; exact haE
  have hE : (0:ℝ) < Real.exp (β * τ) + 1 :=
    add_pos_of_nonneg_of_pos (le_of_lt (Real.exp_pos _)) zero_lt_one
  have ha : (0:ℝ) < 1 + Real.exp (-(β * τ)) :=
    add_pos_of_pos_of_nonneg zero_lt_one (le_of_lt (Real.exp_pos _))
  rw [div_eq_div_iff (by positivity : (1 + Real.exp (-(β * τ))) ^ 2 ≠ 0)
    (by positivity : (Real.exp (β * τ) + 1) ^ 2 ≠ 0)]
  have h1 : Real.exp (-(β * τ)) * Real.exp (β * τ) ^ 2
      = Real.exp (β * τ) := by
    calc Real.exp (-(β * τ)) * Real.exp (β * τ) ^ 2
        = (Real.exp (-(β * τ)) * Real.exp (β * τ)) * Real.exp (β * τ) := by ring
      _ = Real.exp (β * τ) := by rw [haE', one_mul]
  have h2 : Real.exp (β * τ) * (1 + Real.exp (-(β * τ))) ^ 2
      = Real.exp (β * τ) + 2 + Real.exp (-(β * τ)) := by
    have e1 : Real.exp (β * τ) * Real.exp (-(β * τ)) = 1 := haE
    have e2 : Real.exp (β * τ) * (Real.exp (-(β * τ))) ^ 2
        = Real.exp (-(β * τ)) := by
      calc Real.exp (β * τ) * (Real.exp (-(β * τ))) ^ 2
          = (Real.exp (β * τ) * Real.exp (-(β * τ)))
            * Real.exp (-(β * τ)) := by ring
        _ = Real.exp (-(β * τ)) := by rw [e1, one_mul]
    nlinarith [e1, e2]
  nlinarith [h1, h2, haE]

/-- **Conjunct 3 — cloud variance:**
`Var(#active) = n • exp (βτ) / (exp (βτ) + 1)²`, as the exact
`gibbsVar` application `gibbsVar (tubeEnergy τ) β activeCount`.
Gibbs variance only (K-TSTLT-UNCERTAINTY, see face). Route
(audit §4, M2): `gibbsVar_eq` (second-moment form, landed in
`ModularVariance`), conjunct 2's internal form, and the second
moment `ftc_second_moment` (diagonal/off-diagonal split). -/
theorem tubeVarActive_eq {n : ℕ} (τ β : ℝ) :
    gibbsVar (tubeEnergy (n := n) τ) β (activeCount (n := n))
      = (n : ℝ) * Real.exp (β * τ) / (Real.exp (β * τ) + 1) ^ 2 := by
  have hS : (0:ℝ) < 1 + Real.exp (-(β * τ)) :=
    add_pos_of_pos_of_nonneg zero_lt_one (le_of_lt (Real.exp_pos _))
  rw [gibbsVar_eq, ftc_second_moment, ftc_mean_active]
  have hconv : Real.exp (-(β * τ)) / (1 + Real.exp (-(β * τ))) ^ 2
      = Real.exp (β * τ) / (Real.exp (β * τ) + 1) ^ 2 :=
    ftc_var_ratio_eq τ β
  have halg : (n : ℝ) * (Real.exp (-(β * τ)) / (1 + Real.exp (-(β * τ))))
        + (n : ℝ) * (((n : ℝ) - 1)
          * ((Real.exp (-(β * τ))) ^ 2 / (1 + Real.exp (-(β * τ))) ^ 2))
      - ((n : ℝ) * (Real.exp (-(β * τ)) / (1 + Real.exp (-(β * τ))))) ^ 2
      = (n : ℝ) * (Real.exp (-(β * τ)) / (1 + Real.exp (-(β * τ))) ^ 2) := by
    field_simp
    ring
  rw [halg, hconv, mul_div_assoc]

/-- **Conjunct 4 — hot card:** at `β = 0` the cloud is uniform over
all `2ⁿ` configurations — mean `(n : ℝ)/2`, variance `(n : ℝ)/4`,
the maximal-spread seat of this cloud. No Hagedorn-style reading is
stated or implied (must-not-decide, see face). Corollary of
conjuncts 2–3 at `β = 0` (`Real.exp_zero`). -/
theorem tubeCloud_beta_zero {n : ℕ} (τ : ℝ) :
    gibbsExpect (tubeEnergy (n := n) τ) 0 (activeCount (n := n)) = (n : ℝ) / 2
      ∧ gibbsVar (tubeEnergy (n := n) τ) 0 (activeCount (n := n)) = (n : ℝ) / 4 := by
  constructor
  · rw [tubeMeanActive_eq]
    simp only [zero_mul, Real.exp_zero]
    norm_num
  · rw [tubeVarActive_eq]
    simp
    ring

/-- **Verdict (F2, all four conjuncts):** the Gibbs cloud over
F1's tube at uniform link cost `τ` and input slope `β` has
partition sum `(1 + exp (−βτ))ⁿ`, mean extension
`n / (exp (βτ) + 1)`, Gibbs variance
`n • exp (βτ) / (exp (βτ) + 1)²`, and hot card `n/2`, `n/4` at
`β = 0`. A thermal cloud over extension count — nothing more is
claimed (fences on the face). -/
theorem fluxTubeThermalCloud {n : ℕ} (τ β : ℝ) :
    partSum (tubeEnergy (n := n) τ) β = (1 + Real.exp (-(β * τ))) ^ n
      ∧ gibbsExpect (tubeEnergy (n := n) τ) β (activeCount (n := n))
          = (n : ℝ) / (Real.exp (β * τ) + 1)
      ∧ gibbsVar (tubeEnergy (n := n) τ) β (activeCount (n := n))
          = (n : ℝ) * Real.exp (β * τ) / (Real.exp (β * τ) + 1) ^ 2
      ∧ gibbsExpect (tubeEnergy (n := n) τ) 0 (activeCount (n := n)) = (n : ℝ) / 2
      ∧ gibbsVar (tubeEnergy (n := n) τ) 0 (activeCount (n := n)) = (n : ℝ) / 4 :=
  ⟨tubePartSum_eq τ β, tubeMeanActive_eq τ β, tubeVarActive_eq τ β,
    (tubeCloud_beta_zero τ).1, (tubeCloud_beta_zero τ).2⟩

end ThetLogos
