/-
# FiniteReflectionPositivityPin — the finite shadow of the thermal mirage

**Lane grade only — built in an isolated worktree, not integrated, not in
the census. NO CLAIM. Dials 1/4, moved 0.**

**Origin: Zero's seeing, 2026-12-21 23:27 EST, verbatim: "reflection
positivity sounds like a Thermal mirage like the lights on a lake".
His order, 23:29 EST: "build it". Seat contract:
MIRAGE-build-state.md in the lane worktree (written before building;
it governs this file).**

THE SEAT: the finite shadow of reflection positivity on the bench's
finite chain, at finite grade, honestly named. The carrier is F1/F2's
chain at even length: links `Fin (m + m)`, configurations
`x : Fin (m + m) → Fin 2`, F2's energy `tubeEnergy τ` (ledger 460),
and the bench's Gibbs state `ModularVariance.gibbsProb` at slope
`β : ℝ` — **β an INPUT in every statement, no value, no units, never
derived** (the thermal-bridge discipline of the gauge line, G-4,
ledger 471). The reflection is the chain's own seam reflection:
**index reversal** `seamIdx i = ⟨m + m - 1 - i.val, _⟩`, exchanging
the chain's two halves. An observable supported on the first half is
`halfObs f x = f (seamLeft x)`; its reflection is the same `f` read
on the mirror half. The pairing is the Gibbs pairing of an observable
with its reflection, `reflForm` / `reflPairing` below.

**FACE STATEMENT, ON THE FACE: this is a FINITE analogue only. It
is NOT Osterwalder–Schrader reflection positivity. It constructs no
Hilbert space, performs no reconstruction, and implies nothing about
any continuum theory. NO CLAIM. Dials 1/4, moved 0.**

WHAT THE PROOF DECIDES (the seat contract's question, answered
either way): the pairing is positive semidefinite on its whole
stated domain, and the identity the proof produces is stated
exactly: **the reflected pairing of two half-supported observables
is the product of their half-chain Gibbs means**,

    `reflForm τ β f g = gibbsExpect (tubeEnergy τ) β f
                        * gibbsExpect (tubeEnergy τ) β g`,

so the quadratic form is a square,
`reflPairing τ β f = (gibbsExpect (tubeEnergy τ) β f) ^ 2 ≥ 0`,
and every finite Gram matrix of the form is positive semidefinite
(`reflForm_gram_nonneg`). **The mechanism is named, not hidden:**
the form factors through the half-chain mean because F2's energy
splits additively across the seam — a proved property of the
landed energy (`tubeEnergy_split`, from `tubeEnergy`'s own additive
form), NOT an assumption and NOT a hypothesis added to any
statement. The two halves are independent under this Gibbs weight;
the seam carries no interaction term in F2's energy. The finite
shadow is exactly as strong as that seam-split: a cross-seam
interaction term is FRONTIER, not built here. The lights double on
the lake because the surface is smooth — at this seat, that is a
theorem about the weight, stated in the open.

**PRE-REGISTERED KILL — K-MIRAGE** (registered in the seat
contract before building): the kill fires if the pairing is
indefinite or negative anywhere in its stated domain, or positive
only in a degenerate/trivial sense — nonnegative only for the zero
observable, or nonnegative only because the pairing is identically
zero. **K-MIRAGE DOES NOT FIRE, and both degenerate horns are
closed by named witnesses:** the pairing is a square of a real
number at every `f` (never negative), `reflPairing τ β (fun _ => 1)
= 1` exactly (not the zero form), and the indicator of the
all-active half configuration has pairing equal to the square of
its Gibbs probability, hence strictly positive
(`reflPairing_indicator_pos`) — a genuine nonconstant observable
the form sees. No bespoke weight was chosen: the weight is F2's
landed Gibbs weight, the reflection is the chain's index reversal,
and no hypothesis was folded into any definition.

DISTINCT FROM THE IN-TREE REFLECTION SEATS, on the face:
`GaugeReflectionPositivityFiniteSeatPin` proves positivity for
gauge configurations from an ASSUMED factorized weight carried as a
hypothesis; `PairwiseReflectionPositivitySeatPin` (ledger 330) is a
two-point covariance kernel. This seat assumes no factorization —
the split is proved from the landed energy's own form — and its
carrier is the chain, its reflection the chain's seam reversal.

FENCES: Gibbs/KMS is the only second-law language; entropy a
bookkeeper, never an author; no arrow of time. K-TST-STRING stays
ARMED — this chain is not a TST string. B-10/B-11 stand (no rope
identification; `τ` equated with nothing). No physical value or
units for `τ` or `β` (K-FT-VALUE). FRONTIER: a cross-seam
interaction in the energy and the positivity question re-asked
there; the continuum OS statement itself — neither is in this file.
-/

import Mathlib.Tactic
import ThetLogos.FluxTubeThermalCloudPin

open ThetLogos.ModularVariance

namespace ThetLogos.FiniteReflectionPositivityPin

variable {m : ℕ}

/-! ## §1 — the seam reflection: index reversal of the chain -/

/-- **The seam index reversal** on the chain's links `Fin (m + m)`:
`i ↦ m + m - 1 - i`. The seam is the middle of the chain; reversal
exchanges the first half (indices `< m`) with the second. This is
the chain's own reflection — no other reflection is defined or used
at this seat. -/
def seamIdx (i : Fin (m + m)) : Fin (m + m) :=
  ⟨m + m - 1 - i.val, by have h := i.isLt; omega⟩

theorem seamIdx_val (i : Fin (m + m)) :
    (seamIdx i).val = m + m - 1 - i.val :=
  rfl

/-- Index reversal is an involution: reflecting the chain twice is
the chain. -/
theorem seamIdx_involutive :
    Function.Involutive (seamIdx (m := m)) := by
  intro i
  apply Fin.ext
  rw [seamIdx_val, seamIdx_val]
  have h := i.isLt
  omega

/-- The seam reversal as an equivalence (for reindexing sums). -/
def seamEquiv : Fin (m + m) ≃ Fin (m + m) where
  toFun := seamIdx
  invFun := seamIdx
  left_inv i := seamIdx_involutive i
  right_inv i := seamIdx_involutive i

/-- **The mirror index reversal** on a half chain `Fin m`:
`j ↦ m - 1 - j` — the reversal a reflected observable is read by. -/
def mirrorIdx (j : Fin m) : Fin m :=
  ⟨m - 1 - j.val, by have h := j.isLt; omega⟩

theorem mirrorIdx_val (j : Fin m) :
    (mirrorIdx j).val = m - 1 - j.val :=
  rfl

theorem mirrorIdx_involutive :
    Function.Involutive (mirrorIdx (m := m)) := by
  intro j
  apply Fin.ext
  rw [mirrorIdx_val, mirrorIdx_val]
  have h := j.isLt
  omega

/-- The mirror reversal as an equivalence. -/
def mirrorEquiv : Fin m ≃ Fin m where
  toFun := mirrorIdx
  invFun := mirrorIdx
  left_inv j := mirrorIdx_involutive j
  right_inv j := mirrorIdx_involutive j

/-- **The seam reflection of a configuration**: precomposition with
index reversal, `(seamReflect x) i = x (seamIdx i)`. -/
def seamReflect (x : Fin (m + m) → Fin 2) : Fin (m + m) → Fin 2 :=
  fun i => x (seamIdx i)

/-- The seam reflection is an involution on configurations. -/
theorem seamReflect_involutive :
    Function.Involutive (seamReflect (m := m)) := by
  intro x
  funext i
  exact congrArg x (seamIdx_involutive i)

/-! ## §2 — the halves and the reflected half -/

/-- **The left half** of a configuration: restriction to the first
`m` links, via `Fin.castAdd`. -/
def seamLeft (x : Fin (m + m) → Fin 2) : Fin m → Fin 2 :=
  fun j => x (Fin.castAdd m j)

/-- **The right half** of a configuration: restriction to the last
`m` links, via `Fin.natAdd`, in forward order. -/
def seamRight (x : Fin (m + m) → Fin 2) : Fin m → Fin 2 :=
  fun j => x (Fin.natAdd m j)

/-- **The reflected half**: the left half of the reflected
configuration, read directly — link `j` of the reflected half is
link `m + m - 1 - j` of the original, the mirror image of the right
half. -/
def seamReflHalf (x : Fin (m + m) → Fin 2) : Fin m → Fin 2 :=
  fun j => x ⟨m + m - 1 - j.val, by have h := j.isLt; omega⟩

/-- The left half of the reflected configuration is the reflected
half: reflection carries the left half to the mirror of the right
half. -/
theorem seamLeft_seamReflect (x : Fin (m + m) → Fin 2) :
    seamLeft (seamReflect x) = seamReflHalf x := by
  funext j
  congr 1

/-- The reflected half is the right half read in mirror order:
`seamReflHalf x = seamRight x ∘ mirrorIdx`. -/
theorem seamReflHalf_eq (x : Fin (m + m) → Fin 2) :
    seamReflHalf x = seamRight x ∘ mirrorIdx := by
  funext j
  have hidx : (⟨m + m - 1 - j.val, by have h := j.isLt; omega⟩ : Fin (m + m))
      = Fin.natAdd m (mirrorIdx j) := by
    apply Fin.ext
    show m + m - 1 - j.val = m + (mirrorIdx j).val
    rw [mirrorIdx_val]
    have h := j.isLt
    omega
  show x ⟨m + m - 1 - j.val, by have h := j.isLt; omega⟩
      = x (Fin.natAdd m (mirrorIdx j))
  rw [hidx]

/-! ## §3 — the Gibbs weight under reflection and across the seam -/

/-- The activation count is reflection-invariant: reversal permutes
the links, and `activeCount` is a sum over all links. -/
theorem activeCount_seamReflect (x : Fin (m + m) → Fin 2) :
    activeCount (seamReflect x) = activeCount x := by
  have h : activeCount (seamReflect x)
      = ∑ i, (fun k => if x k = 1 then (1 : ℝ) else 0) (seamEquiv i) := by
    show (∑ i, if seamReflect x i = 1 then (1 : ℝ) else 0) = _
    exact Finset.sum_congr rfl (fun i _ => rfl)
  rw [h]
  exact Equiv.sum_comp seamEquiv (fun k => if x k = 1 then (1 : ℝ) else 0)

/-- The tube energy is reflection-invariant — the Gibbs weight
agrees with its own reflection at the seam, at every configuration. -/
theorem tubeEnergy_seamReflect (τ : ℝ) (x : Fin (m + m) → Fin 2) :
    tubeEnergy τ (seamReflect x) = tubeEnergy τ x := by
  unfold tubeEnergy
  rw [activeCount_seamReflect]

/-- The Gibbs probability of a configuration equals that of its
reflection: the finite Gibbs state is seam-reflection invariant. -/
theorem gibbsProb_seamReflect (τ β : ℝ) (x : Fin (m + m) → Fin 2) :
    gibbsProb (tubeEnergy τ) β (seamReflect x)
      = gibbsProb (tubeEnergy τ) β x := by
  unfold gibbsProb
  rw [tubeEnergy_seamReflect]

/-- **The seam split of the activation count**: the count over the
whole chain is the count over the left half plus the count over
the right half (`Fin.sum_univ_add`). -/
theorem activeCount_split (x : Fin (m + m) → Fin 2) :
    activeCount x
      = activeCount (seamLeft x) + activeCount (seamRight x) := by
  show (∑ i, if x i = 1 then (1 : ℝ) else 0)
      = (∑ j, if seamLeft x j = 1 then (1 : ℝ) else 0)
        + (∑ j, if seamRight x j = 1 then (1 : ℝ) else 0)
  exact Fin.sum_univ_add (fun i => if x i = 1 then (1 : ℝ) else 0)

/-- **The seam split of the tube energy** (the mechanism of this
seat, proved from the energy's own form): the energy of a whole
configuration is the energy of its left half plus the energy of
its right half. No cross-seam term exists in F2's energy — stated
here as the theorem it is, not assumed anywhere. -/
theorem tubeEnergy_split (τ : ℝ) (x : Fin (m + m) → Fin 2) :
    tubeEnergy τ x
      = tubeEnergy τ (seamLeft x) + tubeEnergy τ (seamRight x) := by
  unfold tubeEnergy
  rw [activeCount_split, mul_add]

/-- The Boltzmann weight factors across the seam, through
`tubeEnergy_split` and `Real.exp_add`. -/
theorem weight_split (τ β : ℝ) (x : Fin (m + m) → Fin 2) :
    Real.exp (-(β * tubeEnergy τ x))
      = Real.exp (-(β * tubeEnergy τ (seamLeft x)))
        * Real.exp (-(β * tubeEnergy τ (seamRight x))) := by
  rw [tubeEnergy_split, ← Real.exp_add]
  congr 1
  ring

/-! ## §4 — splitting the configuration sum at the seam -/

/-- **The chain split equivalence**: a configuration of the whole
chain is a pair of half configurations, assembled by `Fin.append`. -/
def chainSplitEquiv :
    (Fin (m + m) → Fin 2) ≃ (Fin m → Fin 2) × (Fin m → Fin 2) where
  toFun x := (seamLeft x, seamRight x)
  invFun p := Fin.append p.1 p.2
  left_inv := by
    intro x
    funext i
    refine Fin.addCases
      (motive := fun i => Fin.append (seamLeft x) (seamRight x) i = x i)
      ?_ ?_ i
    · intro j
      simp [seamLeft]
    · intro j
      calc Fin.append (seamLeft x) (seamRight x) (Fin.natAdd m j)
          = seamRight x j := by rw [Fin.append_right]
        _ = x (Fin.natAdd m j) := rfl
  right_inv := by
    rintro ⟨a, b⟩
    refine Prod.ext ?_ ?_
    · funext j
      simp [seamLeft]
    · funext j
      simp only [seamRight]
      rw [Fin.append_right]

theorem chainSplitEquiv_apply (x : Fin (m + m) → Fin 2) :
    chainSplitEquiv x = (seamLeft x, seamRight x) :=
  rfl

theorem chainSplitEquiv_symm_apply (a b : Fin m → Fin 2) :
    chainSplitEquiv.symm (a, b) = Fin.append a b :=
  rfl

/-- The left half of an assembled pair is its left factor. -/
theorem seamLeft_append (a b : Fin m → Fin 2) :
    seamLeft (Fin.append a b) = a := by
  funext j
  simp [seamLeft]

/-- The right half of an assembled pair is its right factor. -/
theorem seamRight_append (a b : Fin m → Fin 2) :
    seamRight (Fin.append a b) = b := by
  funext j
  simp only [seamRight]
  rw [Fin.append_right]

/-- The reflected half of an assembled pair is the right factor
read in mirror order. -/
theorem seamReflHalf_append (a b : Fin m → Fin 2) :
    seamReflHalf (Fin.append a b) = b ∘ mirrorIdx := by
  funext j
  show Fin.append a b ⟨m + m - 1 - j.val, by have h := j.isLt; omega⟩
      = b (mirrorIdx j)
  have hidx : (⟨m + m - 1 - j.val, by have h := j.isLt; omega⟩ : Fin (m + m))
      = Fin.natAdd m (mirrorIdx j) := by
    apply Fin.ext
    show m + m - 1 - j.val = m + (mirrorIdx j).val
    rw [mirrorIdx_val]
    have h := j.isLt
    omega
  rw [hidx, Fin.append_right]

/-- The tube energy is invariant under mirror-reading a half
configuration: the mirror permutes the half's links. -/
theorem tubeEnergy_comp_mirror (τ : ℝ) (b : Fin m → Fin 2) :
    tubeEnergy τ (b ∘ mirrorIdx) = tubeEnergy τ b := by
  unfold tubeEnergy
  congr 1
  show (∑ j, if (b ∘ mirrorIdx) j = 1 then (1 : ℝ) else 0)
      = activeCount b
  have h : (∑ j, if (b ∘ mirrorIdx) j = 1 then (1 : ℝ) else 0)
      = ∑ j, (fun k => if b k = 1 then (1 : ℝ) else 0) (mirrorEquiv j) := by
    apply Finset.sum_congr rfl
    intro j _
    rfl
  rw [h]
  exact Equiv.sum_comp mirrorEquiv (fun k => if b k = 1 then (1 : ℝ) else 0)

/-- Precomposition with the mirror, as an equivalence on half
configurations (for the mirror substitution in sums). -/
def mirrorCompEquiv : (Fin m → Fin 2) ≃ (Fin m → Fin 2) where
  toFun b := b ∘ mirrorIdx
  invFun b := b ∘ mirrorIdx
  left_inv := by
    intro b
    funext j
    show b (mirrorIdx (mirrorIdx j)) = b j
    rw [mirrorIdx_involutive]
  right_inv := by
    intro b
    funext j
    show b (mirrorIdx (mirrorIdx j)) = b j
    rw [mirrorIdx_involutive]

/-- **The mirror substitution**: a Gibbs-weighted sum over half
configurations is unchanged when the observable is read in mirror
order — the weight is mirror-invariant (`tubeEnergy_comp_mirror`)
and mirror-reading permutes the configurations. -/
theorem gibbs_sum_mirror (τ β : ℝ) (B : (Fin m → Fin 2) → ℝ) :
    (∑ b : Fin m → Fin 2,
        Real.exp (-(β * tubeEnergy τ b)) * B (b ∘ mirrorIdx))
      = ∑ b : Fin m → Fin 2,
          Real.exp (-(β * tubeEnergy τ b)) * B b := by
  have h : (∑ b : Fin m → Fin 2,
        Real.exp (-(β * tubeEnergy τ b)) * B (b ∘ mirrorIdx))
      = ∑ b : Fin m → Fin 2,
          (fun c => Real.exp (-(β * tubeEnergy τ c)) * B c)
            (mirrorCompEquiv b) := by
    apply Finset.sum_congr rfl
    intro b _
    show Real.exp (-(β * tubeEnergy τ b)) * B (b ∘ mirrorIdx)
        = Real.exp (-(β * tubeEnergy τ (b ∘ mirrorIdx)))
          * B (b ∘ mirrorIdx)
    rw [tubeEnergy_comp_mirror]
  rw [h]
  exact Equiv.sum_comp mirrorCompEquiv
    (fun c => Real.exp (-(β * tubeEnergy τ c)) * B c)

/-- **The Gibbs sum splits at the seam** (the computational heart):
a Gibbs-weighted sum over whole-chain configurations of a product
of a left-half observable and a reflected-half observable factors
as the product of the two half-chain Gibbs-weighted sums. Route:
the chain split equivalence, `weight_split`, the append laws, and
the mirror substitution. -/
theorem gibbs_sum_split (τ β : ℝ) (A B : (Fin m → Fin 2) → ℝ) :
    (∑ x : Fin (m + m) → Fin 2,
        Real.exp (-(β * tubeEnergy τ x))
          * (A (seamLeft x) * B (seamReflHalf x)))
      = (∑ a : Fin m → Fin 2, Real.exp (-(β * tubeEnergy τ a)) * A a)
        * (∑ b : Fin m → Fin 2, Real.exp (-(β * tubeEnergy τ b)) * B b) := by
  have hterm : ∀ a b : Fin m → Fin 2,
      Real.exp (-(β * tubeEnergy τ (chainSplitEquiv.symm (a, b))))
          * (A (seamLeft (chainSplitEquiv.symm (a, b)))
            * B (seamReflHalf (chainSplitEquiv.symm (a, b))))
        = (Real.exp (-(β * tubeEnergy τ a)) * A a)
          * (Real.exp (-(β * tubeEnergy τ b)) * B (b ∘ mirrorIdx)) := by
    intro a b
    rw [chainSplitEquiv_symm_apply, weight_split, seamLeft_append,
      seamRight_append, seamReflHalf_append]
    ring
  rw [← Equiv.sum_comp chainSplitEquiv.symm
    (fun x : Fin (m + m) → Fin 2 =>
      Real.exp (-(β * tubeEnergy τ x))
        * (A (seamLeft x) * B (seamReflHalf x))),
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  calc (∑ b : Fin m → Fin 2,
          Real.exp (-(β * tubeEnergy τ (chainSplitEquiv.symm (a, b))))
            * (A (seamLeft (chainSplitEquiv.symm (a, b)))
              * B (seamReflHalf (chainSplitEquiv.symm (a, b)))))
      = ∑ b : Fin m → Fin 2,
          (Real.exp (-(β * tubeEnergy τ a)) * A a)
            * (Real.exp (-(β * tubeEnergy τ b)) * B (b ∘ mirrorIdx)) :=
        Finset.sum_congr rfl (fun b _ => hterm a b)
    _ = (Real.exp (-(β * tubeEnergy τ a)) * A a)
          * ∑ b : Fin m → Fin 2,
              Real.exp (-(β * tubeEnergy τ b)) * B (b ∘ mirrorIdx) := by
        rw [Finset.mul_sum]
    _ = (Real.exp (-(β * tubeEnergy τ a)) * A a)
          * ∑ b : Fin m → Fin 2,
              Real.exp (-(β * tubeEnergy τ b)) * B b := by
        rw [gibbs_sum_mirror]
    _ = ∑ b : Fin m → Fin 2,
          (Real.exp (-(β * tubeEnergy τ a)) * A a)
            * (Real.exp (-(β * tubeEnergy τ b)) * B b) := by
        rw [Finset.mul_sum]

/-- The partition sum splits at the seam: the whole chain's
partition sum is the square of the half chain's. -/
theorem partSum_split (τ β : ℝ) :
    partSum (tubeEnergy (n := m + m) τ) β
      = partSum (tubeEnergy (n := m) τ) β
        * partSum (tubeEnergy (n := m) τ) β := by
  have h := gibbs_sum_split τ β (fun _ : Fin m → Fin 2 => (1 : ℝ))
    (fun _ : Fin m → Fin 2 => (1 : ℝ))
  simpa [partSum] using h

/-! ## §5 — the reflected pairing and the verdict -/

/-- **A half-supported observable**: `halfObs f x = f (seamLeft x)`
— the observable `f` of the left half, read on the whole chain.
Its support is the first half by construction. -/
def halfObs (f : (Fin m → Fin 2) → ℝ) (x : Fin (m + m) → Fin 2) : ℝ :=
  f (seamLeft x)

/-- Support, stated: `halfObs f` depends only on the left half —
two configurations agreeing on the first `m` links give it the
same value. -/
theorem halfObs_support (f : (Fin m → Fin 2) → ℝ)
    (x y : Fin (m + m) → Fin 2)
    (h : ∀ j, x (Fin.castAdd m j) = y (Fin.castAdd m j)) :
    halfObs f x = halfObs f y := by
  unfold halfObs seamLeft
  congr 1
  funext j
  exact h j

/-- The reflected observable, read on the reflected half:
`halfObs g (seamReflect x) = g (seamReflHalf x)`. -/
theorem halfObs_seamReflect (g : (Fin m → Fin 2) → ℝ)
    (x : Fin (m + m) → Fin 2) :
    halfObs g (seamReflect x) = g (seamReflHalf x) := by
  unfold halfObs
  rw [seamLeft_seamReflect]

/-- **The reflected pairing** of two half-supported observables
under the bench's Gibbs weight: the Gibbs expectation of the first
observable times the reflection of the second. `β` is an input. -/
noncomputable def reflForm (τ β : ℝ) (f g : (Fin m → Fin 2) → ℝ) : ℝ :=
  gibbsExpect (tubeEnergy τ) β
    (fun x => halfObs f x * halfObs g (seamReflect x))

/-- **The quadratic reflected pairing**: an observable paired with
its own reflection. -/
noncomputable def reflPairing (τ β : ℝ) (f : (Fin m → Fin 2) → ℝ) : ℝ :=
  reflForm τ β f f

/-- **The pairing identity** (the verdict's content): the reflected
pairing of two half-supported observables is the product of their
half-chain Gibbs means. Route: the ratio form of `gibbsExpect` on
both sides, `partSum_split` on the denominators, and
`gibbs_sum_split` on the numerator. -/
theorem reflForm_eq (τ β : ℝ) (f g : (Fin m → Fin 2) → ℝ) :
    reflForm τ β f g
      = gibbsExpect (tubeEnergy (n := m) τ) β f
        * gibbsExpect (tubeEnergy (n := m) τ) β g := by
  unfold reflForm
  simp only [gibbsExpect_eq_ratio]
  rw [div_mul_div_comm, ← partSum_split]
  congr 1
  have hterm : ∀ x : Fin (m + m) → Fin 2,
      (halfObs f x * halfObs g (seamReflect x))
          * Real.exp (-(β * tubeEnergy τ x))
        = Real.exp (-(β * tubeEnergy τ x))
          * (f (seamLeft x) * g (seamReflHalf x)) := by
    intro x
    rw [halfObs_seamReflect]
    unfold halfObs
    ring
  rw [Finset.sum_congr rfl (fun x _ => hterm x), gibbs_sum_split]
  congr 1 <;>
    exact Finset.sum_congr rfl (fun a _ => mul_comm _ _)

/-- The quadratic pairing is the square of the half-chain Gibbs
mean. -/
theorem reflPairing_eq_sq (τ β : ℝ) (f : (Fin m → Fin 2) → ℝ) :
    reflPairing τ β f
      = (gibbsExpect (tubeEnergy (n := m) τ) β f) ^ 2 := by
  unfold reflPairing
  rw [reflForm_eq]
  exact (pow_two _).symm

/-- **Positivity, at finite grade**: the quadratic reflected
pairing is nonnegative for every half-supported observable, every
`τ`, every `β` — it is a square. -/
theorem reflPairing_nonneg (τ β : ℝ) (f : (Fin m → Fin 2) → ℝ) :
    0 ≤ reflPairing τ β f := by
  rw [reflPairing_eq_sq]
  exact sq_nonneg _

/-- **Positive semidefiniteness in the Gram sense**: for any finite
family of half-supported observables and any real coefficients,
the Gram quadratic form of `reflForm` is nonnegative — it is the
square of the corresponding combination of half-chain means. -/
theorem reflForm_gram_nonneg {k : ℕ} (τ β : ℝ)
    (F : Fin k → (Fin m → Fin 2) → ℝ) (v : Fin k → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * v j * reflForm τ β (F i) (F j) := by
  have h : (∑ i, ∑ j, v i * v j * reflForm τ β (F i) (F j))
      = (∑ i, v i * gibbsExpect (tubeEnergy (n := m) τ) β (F i)) ^ 2 := by
    rw [pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [reflForm_eq]
    ring
  rw [h]
  exact sq_nonneg _

/-- **Nondegeneracy witness 1** (K-MIRAGE's identically-zero horn,
closed): the pairing of the constant-one observable with its
reflection is exactly `1`. The form is not the zero form. -/
theorem reflPairing_one (τ β : ℝ) :
    reflPairing τ β (fun _ : Fin m → Fin 2 => (1 : ℝ)) = 1 := by
  rw [reflPairing_eq_sq, gibbsExpect_const]
  norm_num

/-- **Nondegeneracy witness 2** (K-MIRAGE's zero-observable horn,
closed): the indicator of the all-active half configuration — a
genuine nonconstant observable — has strictly positive pairing:
its pairing is the square of that configuration's Gibbs
probability (`reflPairing_eq_sq` with the expectation computed by
`Finset.sum_eq_single`), and Gibbs probabilities are positive. -/
theorem reflPairing_indicator_pos (τ β : ℝ) :
    0 < reflPairing τ β
      (fun a : Fin m → Fin 2 =>
        if a = (fun _ : Fin m => (1 : Fin 2)) then (1 : ℝ) else 0) := by
  rw [reflPairing_eq_sq]
  apply pow_pos
  have h : gibbsExpect (tubeEnergy (n := m) τ) β
        (fun a : Fin m → Fin 2 =>
          if a = (fun _ : Fin m => (1 : Fin 2)) then (1 : ℝ) else 0)
      = gibbsProb (tubeEnergy (n := m) τ) β (fun _ : Fin m => (1 : Fin 2)) := by
    unfold gibbsExpect
    rw [Finset.sum_eq_single (fun _ : Fin m => (1 : Fin 2))]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  rw [h]
  exact gibbsProb_pos _ _ _

/-- **Seat verdict, packaged**: at every `m`, `τ`, `β` — the seam
reflection is an involution; the tube energy (hence the Gibbs
state) is reflection-invariant; the reflected pairing of two
half-supported observables is the product of their half-chain
Gibbs means; the quadratic pairing is nonnegative everywhere
(positive semidefinite at this finite grade, Gram form included);
and the form is nondegenerate, with the two named witnesses.
FINITE analogue only — not Osterwalder–Schrader reflection
positivity, no continuum content, NO CLAIM, dials 1/4, moved 0.
K-MIRAGE does not fire (see the module face). -/
theorem finiteReflectionPositivity (τ β : ℝ) :
    Function.Involutive (seamReflect (m := m))
      ∧ (∀ x : Fin (m + m) → Fin 2,
          tubeEnergy τ (seamReflect x) = tubeEnergy τ x)
      ∧ (∀ f g : (Fin m → Fin 2) → ℝ,
          reflForm τ β f g
            = gibbsExpect (tubeEnergy (n := m) τ) β f
              * gibbsExpect (tubeEnergy (n := m) τ) β g)
      ∧ (∀ f : (Fin m → Fin 2) → ℝ, 0 ≤ reflPairing τ β f)
      ∧ reflPairing τ β (fun _ : Fin m → Fin 2 => (1 : ℝ)) = 1
      ∧ 0 < reflPairing τ β
          (fun a : Fin m → Fin 2 =>
            if a = (fun _ : Fin m => (1 : Fin 2)) then (1 : ℝ) else 0) :=
  ⟨seamReflect_involutive, fun x => tubeEnergy_seamReflect τ x,
   fun f g => reflForm_eq τ β f g, fun f => reflPairing_nonneg τ β f,
   reflPairing_one τ β, reflPairing_indicator_pos τ β⟩

end ThetLogos.FiniteReflectionPositivityPin
