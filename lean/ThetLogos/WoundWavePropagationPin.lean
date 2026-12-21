/-
# WoundWavePropagationPin — QCV-2 Brick 2: the wound wave propagates

Provenance. Ledger 451 seated the Quantum Cartesian Vortex: a
wound tube whose links carry electric and magnetic increments,
whose scalar register is a temperature, and whose winding is a
static integer. Zero's ruling of 2026-12-20 (03:25 EST) — "when
I say wound I meant a 5th wound wave field" — settled that the
fifth wound is a fifth FIELD, a wound-wave field, not a second
name for the static winding register. The specification and
feasibility investigation for that field
(`qcv2-spec-feasibility-2026-12-20.md`, verdict FEASIBLE AS
SPECIFIED) priced two bricks; Zero fired the build on
2026-12-20 (03:45 EST, "build it"). Brick 1
(`WoundWaveSeatPin`) seated the register: primitive displacement
`wu` and velocity `wv` on the links over `ℚ`, the leapfrog step
`wv' = wv + c2 · Δwu`, `wu' = wu + wv'`, the identity on
`(elec, mag, therm, wind)`, and the invariance of every 451
quantity verbatim at every step.

This brick proves the wave DYNAMICS the feasibility argument
exhibited, all at lane grade, nothing integrated, nothing
pushed:

* the finite-speed cone: after `k` steps the register's support
  lies in the `k`-fold ring-neighbourhood of its initial
  support — influence travels at most one link per step;
* the exhibited one-step travel of a spike to BOTH neighbours
  at `n ≥ 4`, with the exact values the hand computation gives;
* conservation of the total velocity `Σ wv` exactly;
* conservation of the staggered discrete energy exactly — the
  two-time energy of the spec §4.3.5, by summation by parts on
  the ring, for EVERY value of the parameter `c2`;
* the `c2 = 1` rigid-translation solution family: at `c2 = 1`
  the travelling profiles `u_t = f` shifted by `t` satisfy the
  step exactly — the shift returns as a SOLUTION of the law,
  exhibited, never imposed on the definition;
* and the standing non-triviality exhibits: in the regime the
  step does not fix the spike tube, and the stepped spike's
  displacement is not any relabelling of the initial one (its
  square-sum moves `1 → 3`).

## The chair fences, restated for this brick

The six chair questions of the specification are Zero's,
undecided, and this brick decides none of them. The wave sector
stays FREE: nothing here couples the register back into
`qcvTension` or `therm`. The parameter `c2` stays a parameter;
the `c2 = 1` material is a solution-family theorem only, never
the seat's definition, and `c2` is never derived from `therm`.
The energy is proved conserved as a function of the wave
register; it is NOT crowned a named book of the tube. No
quantization is imposed on the wave sector. The names stay the
spec's neutral `wu` / `wv`.

## The named boundary exceptions, restated

* `c2 = 0`: decoupling — Brick 1 carries it as a theorem; the
  propagation statements here are stated for the exhibits at
  `c2 ≠ 0` where the statement needs it.
* `n = 1`: the Laplacian is identically zero (Brick 1); no
  travel is claimed.
* `n = 2`: the two neighbours of a link coincide, the
  Laplacian degenerates to twice a difference, and the motion
  is a period-2 oscillation rather than travel; the travel and
  square-sum exhibits are therefore stated at `n ≥ 4`, exactly
  as the specification fences them.
* `n = 3`: the two neighbours of a link are distinct but
  exhaust the ring — the one-step values at the neighbours are
  already proved there (the `waveLap` value lemmas carry
  `3 ≤ n`); the assembled exhibits keep the spec's `n ≥ 4`.

## The kills, re-tested in this brick

* K-QCV2-STATIC (the step secretly a relabelling): re-tested
  here by `waveStep_spike_not_perm` — the stepped spike's
  square-sum is `3`, every relabelling's is `1`, so the step's
  output is no permutation of its input — and by
  `waveStep_spike_ne`, the step not fixing the spike tube.
  Status reported with the build.
* K-QCV2-TRIVIAL (no propagation): re-tested here by the cone
  (`waveStep_iterate_supp_subset`) together with the exhibited
  travel (`waveStep_spike_travel`): support grows by exactly
  the one ring-neighbourhood the cone allows, and the spike
  demonstrably reaches both neighbours in one step.
  Status reported with the build.
* K-QCV2-COSTUME and K-QCV2-WINDING were re-tested in Brick 1
  (the register is primitive; the winding and every 451
  quantity are invariant verbatim).

NO CLAIM. Dials 1/4, moved 0. This brick is a lane artifact:
no integration, no census line, no push — the desk serializes
integrations behind ledgers 452–454.
-/

import Mathlib.Tactic
import ThetLogos.WoundWaveSeatPin

namespace ThetLogos

variable {n : ℕ}

/-! ## Extensionality for the extended tube -/

/-- Two wound-wave tubes with the same base tube, the same
displacement, and the same velocity are equal — by Brick 1's
eta for the extension. -/
theorem woundWaveTube_ext {T₁ T₂ : WoundWaveTube n}
    (hb : T₁.toWoundTube = T₂.toWoundTube) (hu : T₁.wu = T₂.wu)
    (hv : T₁.wv = T₂.wv) : T₁ = T₂ := by
  rw [← waveExtend_eta T₁, ← waveExtend_eta T₂, hb, hu, hv]

/-! ## The rotation moves every link

The arithmetic heart of the exhibits: on `Fin n`, adding or
subtracting a link-count of nonzero value genuinely moves a
link. Proved on values, once, and every distinctness the
propagation exhibits need is a corollary. -/

/-- Adding a link-count of nonzero value moves every link. -/
theorem fin_add_ne_self {c : Fin n} (hc : c.val ≠ 0) (x : Fin n) :
    x + c ≠ x := by
  intro h
  have hv : (x.val + c.val) % n = x.val := by
    have h2 := congrArg Fin.val h
    rwa [Fin.val_add] at h2
  have hcx : x.val < n := x.isLt
  have hcc : c.val < n := c.isLt
  rcases lt_or_ge (x.val + c.val) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · have hmod : (x.val + c.val) % n = x.val + c.val - n := by
      conv_lhs =>
        rw [show x.val + c.val = (x.val + c.val - n) + n by omega,
          Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hv
    omega

/-- Subtracting a link-count of nonzero value moves every
link. -/
theorem fin_sub_ne_self {c : Fin n} (hc : c.val ≠ 0) (x : Fin n) :
    x - c ≠ x := by
  intro h
  have hv : ((n - c.val) + x.val) % n = x.val := by
    have h2 := congrArg Fin.val h
    rwa [Fin.val_sub] at h2
  have hcx : x.val < n := x.isLt
  have hcc : c.val < n := c.isLt
  rcases lt_or_ge ((n - c.val) + x.val) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · have hmod : ((n - c.val) + x.val) % n = (n - c.val) + x.val - n := by
      conv_lhs =>
        rw [show (n - c.val) + x.val = ((n - c.val) + x.val - n) + n by omega,
          Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hv
    omega

/-- The forward rotation moves every link, once the ring has
at least two links. -/
theorem finRotate_ne_self (hn : 2 ≤ n) (a : Fin n) :
    finRotate n a ≠ a := by
  haveI : NeZero n := ⟨by omega⟩
  rw [finRotate_apply]
  apply fin_add_ne_self
  rw [Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)]
  exact one_ne_zero

/-- The backward rotation moves every link, once the ring has
at least two links. -/
theorem finRotate_symm_ne_self (hn : 2 ≤ n) (a : Fin n) :
    (finRotate n).symm a ≠ a := by
  haveI : NeZero n := ⟨by omega⟩
  rw [finRotate_symm_apply_sub]
  apply fin_sub_ne_self
  rw [Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)]
  exact one_ne_zero

/-- Two forward rotations move every link, once the ring has
at least three links: at `n ≥ 3` the second neighbour is not
the starting link. -/
theorem finRotate_two_ne_self (hn : 3 ≤ n) (a : Fin n) :
    finRotate n (finRotate n a) ≠ a := by
  haveI : NeZero n := ⟨by omega⟩
  rw [finRotate_apply, finRotate_apply, add_assoc]
  apply fin_add_ne_self
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega),
    show (1 + 1 : ℕ) = 2 from rfl, Nat.mod_eq_of_lt (show 2 < n by omega)]
  exact two_ne_zero

/-- Two backward rotations move every link, once the ring has
at least three links. -/
theorem finRotate_symm_two_ne_self (hn : 3 ≤ n) (a : Fin n) :
    (finRotate n).symm ((finRotate n).symm a) ≠ a := by
  intro h
  have h2 := congrArg (fun x => finRotate n (finRotate n x)) h
  simp only [Equiv.apply_symm_apply] at h2
  exact finRotate_two_ne_self hn a h2.symm

/-! ## Summation by parts on the ring

The forward difference `waveDiff u i = u(i+1) − u(i)` and the
ring identity the energy conservation stands on: the
Laplacian is the negative adjoint of the forward difference.
The proof is the three reindexings of the ring — a sum over
the ring does not see a rotation of its index — and nothing
else. -/

/-- **The forward difference** of a link function: the drop
across one link, `u(i+1) − u(i)`, with the rotation standing
for `i + 1` exactly as in `waveLap`. -/
def waveDiff (u : Fin n → ℚ) (i : Fin n) : ℚ :=
  u (finRotate n i) - u i

/-- **Summation by parts on the ring**:
`Σᵢ aᵢ · (Δb)ᵢ = − Σᵢ (da)ᵢ · (db)ᵢ`. No boundary term: the
ring has no boundary. -/
theorem sum_mul_waveLap (a b : Fin n → ℚ) :
    (∑ i, a i * waveLap b i) = -∑ i, waveDiff a i * waveDiff b i := by
  have r1 : (∑ i, a i * b (finRotate n i))
      = ∑ i, a ((finRotate n).symm i) * b i := by
    have h := Equiv.sum_comp (finRotate n)
      (fun i => a ((finRotate n).symm i) * b i)
    simp only [Equiv.symm_apply_apply] at h
    exact h
  have r2 : (∑ i, a i * b ((finRotate n).symm i))
      = ∑ i, a (finRotate n i) * b i := by
    have h := Equiv.sum_comp (finRotate n).symm
      (fun i => a (finRotate n i) * b i)
    simp only [Equiv.apply_symm_apply] at h
    exact h
  have r3 : (∑ i, a (finRotate n i) * b (finRotate n i))
      = ∑ i, a i * b i :=
    Equiv.sum_comp (finRotate n) (fun i => a i * b i)
  have e1 : (∑ i, a i * waveLap b i)
      = (∑ i, a ((finRotate n).symm i) * b i) - 2 * (∑ i, a i * b i)
        + (∑ i, a (finRotate n i) * b i) := by
    calc (∑ i, a i * waveLap b i)
        = ∑ i, (a i * b (finRotate n i) - 2 * (a i * b i)
            + a i * b ((finRotate n).symm i)) :=
          Finset.sum_congr rfl (fun i _ => by simp only [waveLap]; ring)
      _ = (∑ i, a i * b (finRotate n i)) - (∑ i, 2 * (a i * b i))
            + (∑ i, a i * b ((finRotate n).symm i)) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ i, a ((finRotate n).symm i) * b i) - 2 * (∑ i, a i * b i)
            + (∑ i, a (finRotate n i) * b i) := by
          rw [r1, r2, Finset.mul_sum]
  have e2 : (∑ i, waveDiff a i * waveDiff b i)
      = 2 * (∑ i, a i * b i) - (∑ i, a (finRotate n i) * b i)
        - (∑ i, a ((finRotate n).symm i) * b i) := by
    calc (∑ i, waveDiff a i * waveDiff b i)
        = ∑ i, (a (finRotate n i) * b (finRotate n i)
            - a (finRotate n i) * b i - a i * b (finRotate n i)
            + a i * b i) :=
          Finset.sum_congr rfl (fun i _ => by simp only [waveDiff]; ring)
      _ = (∑ i, a (finRotate n i) * b (finRotate n i))
            - (∑ i, a (finRotate n i) * b i)
            - (∑ i, a i * b (finRotate n i)) + (∑ i, a i * b i) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_sub_distrib]
      _ = 2 * (∑ i, a i * b i) - (∑ i, a (finRotate n i) * b i)
            - (∑ i, a ((finRotate n).symm i) * b i) := by
          rw [r3, r1]; ring
  rw [e1, e2]; ring

/-- The Laplacian sums to zero around the ring — the
discrete divergence theorem, and the reason the step's total
velocity is conserved. -/
theorem sum_waveLap_eq_zero (u : Fin n → ℚ) :
    (∑ i, waveLap u i) = 0 := by
  have h := sum_mul_waveLap (fun _ => 1) u
  have h2 : (∑ i, waveDiff (fun _ => (1 : ℚ)) i * waveDiff u i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    show ((fun _ => (1 : ℚ)) (finRotate n i) - (fun _ => (1 : ℚ)) i)
        * waveDiff u i = 0
    norm_num
  rw [h2, neg_zero] at h
  simpa only [one_mul] using h

/-! ## Conservation laws

The total velocity is conserved exactly, and the total
displacement drifts by exactly the new total velocity — the
linear drift of the specification, no more. The energy is
conserved exactly at the staggered two-time form. -/

/-- **Conservation of total velocity**: `Σ wv` is the same
after the step as before it, for every `c2`, because the
Laplacian sums to zero on the ring. -/
theorem qcvSum_waveStep_wv (c2 : ℚ) (T : WoundWaveTube n) :
    qcvSum (waveStep c2 T).wv = qcvSum T.wv := by
  rw [qcvSum_eq_sum, qcvSum_eq_sum]
  calc (∑ i, (waveStep c2 T).wv i)
      = ∑ i, (T.wv i + c2 * waveLap T.wu i) :=
        Finset.sum_congr rfl (fun i _ => waveStep_wv_apply c2 T i)
    _ = (∑ i, T.wv i) + c2 * (∑ i, waveLap T.wu i) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = ∑ i, T.wv i := by
        rw [sum_waveLap_eq_zero, mul_zero, add_zero]

/-- **The displacement drift**: the total displacement after
the step is the total displacement before it plus the new
total velocity — exactly linear, as the specification's
bookkeeping states. -/
theorem qcvSum_waveStep_wu (c2 : ℚ) (T : WoundWaveTube n) :
    qcvSum (waveStep c2 T).wu
      = qcvSum T.wu + qcvSum (waveStep c2 T).wv := by
  simp only [qcvSum_eq_sum]
  calc (∑ i, (waveStep c2 T).wu i)
      = ∑ i, (T.wu i + (waveStep c2 T).wv i) :=
        Finset.sum_congr rfl (fun i _ => waveStep_wu_eq_add_wv c2 T i)
    _ = (∑ i, T.wu i) + ∑ i, (waveStep c2 T).wv i :=
        Finset.sum_add_distrib

/-- **The staggered discrete energy** of a consecutive pair
of tubes: half the squared velocity the step actually used,
plus `c2 / 2` times the cross-term of the two displacements'
forward differences. A function of the wave register of the
two tubes — proved conserved below, and NOT crowned a named
book of the tube: the chair question of whether wave energy
joins the tube's books is Zero's, undecided. -/
def waveEnergy (c2 : ℚ) (T T' : WoundWaveTube n) : ℚ :=
  (1 / 2) * qcvSum (fun i => (T'.wu i - T.wu i) ^ 2)
    + (c2 / 2) * qcvSum (fun i => waveDiff T'.wu i * waveDiff T.wu i)

/-- The algebraic heart of energy conservation: for three
consecutive displacements and their two velocities satisfying
the step's three pointwise identities, the staggered energy
of the second pair equals the staggered energy of the first.
Summation by parts is the only input. -/
theorem wave_energy_key (c2 : ℚ) (u u' u'' v' v'' : Fin n → ℚ)
    (h1 : ∀ i, u' i - u i = v' i)
    (h2 : ∀ i, u'' i - u' i = v'' i)
    (h3 : ∀ i, v'' i - v' i = c2 * waveLap u' i) :
    (∑ i, (v'' i) ^ 2) + c2 * (∑ i, waveDiff u'' i * waveDiff u' i)
      = (∑ i, (v' i) ^ 2) + c2 * (∑ i, waveDiff u' i * waveDiff u i) := by
  have hsq : (∑ i, (v'' i) ^ 2) - (∑ i, (v' i) ^ 2)
      = ∑ i, (v'' i - v' i) * (v'' i + v' i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hstep : (∑ i, (v'' i - v' i) * (v'' i + v' i))
      = c2 * (∑ i, (v'' i + v' i) * waveLap u' i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [h3 i]; ring)
  have hsbp : (∑ i, (v'' i + v' i) * waveLap u' i)
      = (∑ i, waveDiff u i * waveDiff u' i)
        - (∑ i, waveDiff u'' i * waveDiff u' i) := by
    have h := sum_mul_waveLap (fun i => v'' i + v' i) u'
    have hpt : ∀ i, waveDiff (fun i => v'' i + v' i) i
        = waveDiff u'' i - waveDiff u i := by
      intro i
      have e1i : v' i = u' i - u i := (h1 i).symm
      have e2i : v'' i = u'' i - u' i := (h2 i).symm
      have e1r : v' (finRotate n i)
          = u' (finRotate n i) - u (finRotate n i) := (h1 _).symm
      have e2r : v'' (finRotate n i)
          = u'' (finRotate n i) - u' (finRotate n i) := (h2 _).symm
      simp only [waveDiff]
      linarith [e1i, e2i, e1r, e2r]
    have hdist : (∑ i, (waveDiff u'' i - waveDiff u i) * waveDiff u' i)
        = (∑ i, waveDiff u'' i * waveDiff u' i)
          - (∑ i, waveDiff u i * waveDiff u' i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    calc (∑ i, (v'' i + v' i) * waveLap u' i)
        = -∑ i, waveDiff (fun i => v'' i + v' i) i * waveDiff u' i := h
      _ = -∑ i, (waveDiff u'' i - waveDiff u i) * waveDiff u' i := by
          congr 1
          exact Finset.sum_congr rfl (fun i _ => by rw [hpt i])
      _ = (∑ i, waveDiff u i * waveDiff u' i)
            - (∑ i, waveDiff u'' i * waveDiff u' i) := by
          rw [hdist]; ring
  have hcomm : (∑ i, waveDiff u i * waveDiff u' i)
      = ∑ i, waveDiff u' i * waveDiff u i :=
    Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [hcomm] at hsbp
  have heq : (∑ i, (v'' i) ^ 2) - (∑ i, (v' i) ^ 2)
      = c2 * ((∑ i, waveDiff u' i * waveDiff u i)
        - (∑ i, waveDiff u'' i * waveDiff u' i)) := by
    rw [hsq, hstep, hsbp]
  linarith [heq]

/-- The energy, written in sums, at a tube and its step. -/
theorem waveEnergy_eq_sum_form (c2 : ℚ) (T : WoundWaveTube n) :
    waveEnergy c2 T (waveStep c2 T)
      = (1 / 2) * (∑ i, ((waveStep c2 T).wv i) ^ 2)
        + (c2 / 2) * (∑ i, waveDiff (waveStep c2 T).wu i
            * waveDiff T.wu i) := by
  unfold waveEnergy
  rw [qcvSum_eq_sum, qcvSum_eq_sum]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl (fun i _ => by rw [waveStep_wu_sub])

/-- **Conservation of the staggered energy**: the energy of
the pair `(step T, step (step T))` equals the energy of the
pair `(T, step T)`, exactly, for every `c2` — the discrete
wave equation's energy bookkeeping on the ring, with no
boundary term because the ring has no boundary. -/
theorem waveEnergy_step_conserved (c2 : ℚ) (T : WoundWaveTube n) :
    waveEnergy c2 (waveStep c2 T) (waveStep c2 (waveStep c2 T))
      = waveEnergy c2 T (waveStep c2 T) := by
  rw [waveEnergy_eq_sum_form c2 (waveStep c2 T),
    waveEnergy_eq_sum_form c2 T]
  have h3 : ∀ i, (waveStep c2 (waveStep c2 T)).wv i
      - (waveStep c2 T).wv i = c2 * waveLap (waveStep c2 T).wu i := by
    intro i
    rw [waveStep_wv_apply]
    ring
  have key := wave_energy_key c2 T.wu (waveStep c2 T).wu
    (waveStep c2 (waveStep c2 T)).wu (waveStep c2 T).wv
    (waveStep c2 (waveStep c2 T)).wv
    (fun i => waveStep_wu_sub c2 T i)
    (fun i => waveStep_wu_sub c2 (waveStep c2 T) i) h3
  linarith [key]

/-! ## The finite-speed cone

The support of the register — the links where displacement or
velocity is nonzero — grows by at most the one ring-
neighbourhood per step: a link outside the neighbourhood of
the support sees only vanishing data at itself and its two
neighbours, and the step is a local rule. -/

/-- **The support of the wave register**: the links where the
displacement or the velocity is nonzero. -/
def waveSupp (T : WoundWaveTube n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => T.wu i ≠ 0 ∨ T.wv i ≠ 0)

/-- **The ring-neighbourhood** of a set of links: the set,
its forward rotation, and its backward rotation. -/
def ringNbhd (S : Finset (Fin n)) : Finset (Fin n) :=
  S ∪ S.image (finRotate n) ∪ S.image ((finRotate n).symm)

/-- The ring-neighbourhood is monotone. -/
theorem ringNbhd_mono {S S' : Finset (Fin n)} (h : S ⊆ S') :
    ringNbhd S ⊆ ringNbhd S' :=
  Finset.union_subset_union
    (Finset.union_subset_union h (Finset.image_subset_image h))
    (Finset.image_subset_image h)

/-- **One step of the cone**: after one step, the support
lies in the ring-neighbourhood of the support before it. -/
theorem waveStep_supp_subset (c2 : ℚ) (T : WoundWaveTube n) :
    waveSupp (waveStep c2 T) ⊆ ringNbhd (waveSupp T) := by
  intro i hi
  by_contra hni
  have hnot : ∀ j, j ∉ waveSupp T → T.wu j = 0 ∧ T.wv j = 0 := by
    intro j hj
    simp only [waveSupp, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or] at hj
    exact ⟨not_not.mp hj.1, not_not.mp hj.2⟩
  have hiS : i ∉ waveSupp T :=
    fun h => hni (Finset.mem_union_left _
      (Finset.mem_union_left _ h))
  have hrotS : finRotate n i ∉ waveSupp T := by
    intro h
    apply hni
    refine Finset.mem_union_right _ ?_
    exact Finset.mem_image.mpr ⟨finRotate n i, h,
      Equiv.symm_apply_apply (finRotate n) i⟩
  have hsymmS : (finRotate n).symm i ∉ waveSupp T := by
    intro h
    apply hni
    refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    exact Finset.mem_image.mpr ⟨(finRotate n).symm i, h,
      Equiv.apply_symm_apply (finRotate n) i⟩
  obtain ⟨hwu, hwv⟩ := hnot i hiS
  obtain ⟨hwuR, _⟩ := hnot _ hrotS
  obtain ⟨hwuS, _⟩ := hnot _ hsymmS
  have hlap : waveLap T.wu i = 0 := by
    show T.wu (finRotate n i) - 2 * T.wu i
        + T.wu ((finRotate n).symm i) = 0
    rw [hwu, hwuR, hwuS]
    norm_num
  have hstepwv : (waveStep c2 T).wv i = 0 := by
    rw [waveStep_wv_apply, hwv, hlap]
    norm_num
  have hstepwu : (waveStep c2 T).wu i = 0 := by
    rw [waveStep_wu_apply, hwu, hwv, hlap]
    norm_num
  simp only [waveSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rcases hi with h | h
  · exact h hstepwu
  · exact h hstepwv

/-- **The finite-speed cone**: after `k` steps, the support
lies in the `k`-fold ring-neighbourhood of the initial
support. Influence travels at most one link per step — the
discrete light cone of the wound wave. -/
theorem waveStep_iterate_supp_subset (c2 : ℚ) (T : WoundWaveTube n)
    (k : ℕ) :
    waveSupp ((waveStep c2)^[k] T) ⊆ (ringNbhd)^[k] (waveSupp T) := by
  induction k with
  | zero => exact Finset.Subset.refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Finset.Subset.trans (waveStep_supp_subset c2 _)
      (ringNbhd_mono ih)

/-! ## The spike exhibits

The spike tube: the zero base tube carrying a unit spike of
displacement at one link and zero velocity — the cleanest
initial datum the register admits. Everything the
specification's propagation exhibits assert is computed on
it, exactly. -/

/-- **The spike tube**: zero base, a unit displacement spike
at `a`, zero velocity. -/
def waveSpikeTube (a : Fin n) : WoundWaveTube n :=
  waveExtend ⟨0, 0, 0, 0⟩ (waveSpike a 1) 0

/-- The spike tube's displacement is the spike. -/
theorem waveSpikeTube_wu (a : Fin n) :
    (waveSpikeTube a).wu = waveSpike a 1 :=
  waveExtend_wu _ _ _

/-- The spike tube's velocity is zero. -/
theorem waveSpikeTube_wv (a : Fin n) :
    (waveSpikeTube a).wv = 0 :=
  waveExtend_wv _ _ _

/-- The Laplacian of the spike, at the spike: the two
neighbours contribute nothing, the centre contributes its
own `−2`. Needs only two distinct links. -/
theorem waveLap_spike_self (hn : 2 ≤ n) (a : Fin n) :
    waveLap (waveSpike a 1) a = -2 := by
  show waveSpike a 1 (finRotate n a) - 2 * waveSpike a 1 a
      + waveSpike a 1 ((finRotate n).symm a) = -2
  rw [waveSpike_of_ne _ (finRotate_ne_self hn a),
    waveSpike_of_ne _ (finRotate_symm_ne_self hn a),
    waveSpike_self]
  norm_num

/-- The Laplacian of the spike, at the forward neighbour:
exactly `1` — the spike's own value arrives through the
backward slot of the second difference. Needs three distinct
links, so the far slot misses the spike. -/
theorem waveLap_spike_rot (hn : 3 ≤ n) (a : Fin n) :
    waveLap (waveSpike a 1) (finRotate n a) = 1 := by
  have e1 : waveSpike a (1 : ℚ) (finRotate n (finRotate n a)) = 0 :=
    waveSpike_of_ne _ (finRotate_two_ne_self hn a)
  have e2 : waveSpike a (1 : ℚ) (finRotate n a) = 0 :=
    waveSpike_of_ne _ (finRotate_ne_self (by omega : 2 ≤ n) a)
  have e3 : waveSpike a (1 : ℚ) ((finRotate n).symm (finRotate n a))
      = 1 := by
    rw [Equiv.symm_apply_apply]
    exact waveSpike_self a 1
  show waveSpike a 1 (finRotate n (finRotate n a))
      - 2 * waveSpike a 1 (finRotate n a)
      + waveSpike a 1 ((finRotate n).symm (finRotate n a)) = 1
  rw [e1, e2, e3]
  norm_num

/-- The Laplacian of the spike, at the backward neighbour:
exactly `1`, by the mirror computation. -/
theorem waveLap_spike_symm (hn : 3 ≤ n) (a : Fin n) :
    waveLap (waveSpike a 1) ((finRotate n).symm a) = 1 := by
  have e1 : waveSpike a (1 : ℚ) (finRotate n ((finRotate n).symm a))
      = 1 := by
    rw [Equiv.apply_symm_apply]
    exact waveSpike_self a 1
  have e2 : waveSpike a (1 : ℚ) ((finRotate n).symm a) = 0 :=
    waveSpike_of_ne _ (finRotate_symm_ne_self (by omega : 2 ≤ n) a)
  have e3 : waveSpike a (1 : ℚ)
      ((finRotate n).symm ((finRotate n).symm a)) = 0 :=
    waveSpike_of_ne _ (finRotate_symm_two_ne_self hn a)
  show waveSpike a 1 (finRotate n ((finRotate n).symm a))
      - 2 * waveSpike a 1 ((finRotate n).symm a)
      + waveSpike a 1 ((finRotate n).symm ((finRotate n).symm a)) = 1
  rw [e1, e2, e3]
  norm_num

/-- **The exhibited travel**: after one step at any `c2`, the
spike's velocity and displacement have reached BOTH
neighbours with value exactly `c2`, the centre's velocity is
`−2 · c2`, and the centre's displacement is `1 − 2 · c2` —
the hand computation of the specification, proved. Stated at
`n ≥ 4`, the specification's exhibit fence. -/
theorem waveStep_spike_travel (hn : 4 ≤ n) (a : Fin n) (c2 : ℚ) :
    (waveStep c2 (waveSpikeTube a)).wv (finRotate n a) = c2
    ∧ (waveStep c2 (waveSpikeTube a)).wu (finRotate n a) = c2
    ∧ (waveStep c2 (waveSpikeTube a)).wv ((finRotate n).symm a) = c2
    ∧ (waveStep c2 (waveSpikeTube a)).wu ((finRotate n).symm a) = c2
    ∧ (waveStep c2 (waveSpikeTube a)).wv a = -2 * c2
    ∧ (waveStep c2 (waveSpikeTube a)).wu a = 1 - 2 * c2 := by
  have hwv : ∀ x, (waveStep c2 (waveSpikeTube a)).wv x
      = c2 * waveLap (waveSpike a 1) x := by
    intro x
    rw [waveStep_wv_apply, waveSpikeTube_wv, waveSpikeTube_wu]
    simp only [Pi.zero_apply, zero_add]
  have hwu : ∀ x, (waveStep c2 (waveSpikeTube a)).wu x
      = waveSpike a 1 x + c2 * waveLap (waveSpike a 1) x := by
    intro x
    rw [waveStep_wu_eq_add_wv, hwv, waveSpikeTube_wu]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hwv, waveLap_spike_rot (by omega : 3 ≤ n) a]; ring
  · rw [hwu, waveLap_spike_rot (by omega : 3 ≤ n) a,
      waveSpike_of_ne _ (finRotate_ne_self (by omega : 2 ≤ n) a)]; ring
  · rw [hwv, waveLap_spike_symm (by omega : 3 ≤ n) a]; ring
  · rw [hwu, waveLap_spike_symm (by omega : 3 ≤ n) a,
      waveSpike_of_ne _ (finRotate_symm_ne_self (by omega : 2 ≤ n) a)];
    ring
  · rw [hwv, waveLap_spike_self (by omega : 2 ≤ n) a]; ring
  · rw [hwu, waveLap_spike_self (by omega : 2 ≤ n) a, waveSpike_self];
    ring

/-- **The step does not fix the spike tube** in the regime:
at any `c2 ≠ 0` the centre's velocity moves from `0` to
`−2 · c2`. One arm of the K-QCV2-STATIC re-test. -/
theorem waveStep_spike_ne (hn : 2 ≤ n) (a : Fin n) {c2 : ℚ}
    (hc2 : c2 ≠ 0) :
    waveStep c2 (waveSpikeTube a) ≠ waveSpikeTube a := by
  have hval : (waveStep c2 (waveSpikeTube a)).wv a = -2 * c2 := by
    rw [waveStep_wv_apply, waveSpikeTube_wv, waveSpikeTube_wu,
      waveLap_spike_self hn a, Pi.zero_apply]
    ring
  intro h
  have h2 := congrFun (congrArg WoundWaveTube.wv h) a
  rw [hval, waveSpikeTube_wv, Pi.zero_apply] at h2
  exact (mul_ne_zero (by norm_num : (-2 : ℚ) ≠ 0) hc2) h2

/-- Away from the spike and its two neighbours, the stepped
spike's displacement vanishes: the one-step profile is
supported exactly on the three links the travel exhibit
names. -/
theorem waveStep_spike_wu_eq_zero (a : Fin n) {x : Fin n}
    (h1 : x ≠ (finRotate n).symm a) (h2 : x ≠ a)
    (h3 : x ≠ finRotate n a) :
    (waveStep 1 (waveSpikeTube a)).wu x = 0 := by
  have e1 : waveSpike a (1 : ℚ) x = 0 := waveSpike_of_ne _ h2
  have e2 : waveSpike a (1 : ℚ) (finRotate n x) = 0 := by
    apply waveSpike_of_ne
    intro hcon
    exact h1 (by rw [← hcon, Equiv.symm_apply_apply])
  have e3 : waveSpike a (1 : ℚ) ((finRotate n).symm x) = 0 := by
    apply waveSpike_of_ne
    intro hcon
    exact h3 (by rw [← hcon, Equiv.apply_symm_apply])
  have hlap : waveLap (waveSpike a 1) x = 0 := by
    show waveSpike a 1 (finRotate n x) - 2 * waveSpike a 1 x
        + waveSpike a 1 ((finRotate n).symm x) = 0
    rw [e1, e2, e3]
    norm_num
  rw [waveStep_wu_eq_add_wv, waveSpikeTube_wu, e1, waveStep_wv_apply,
    waveSpikeTube_wv, waveSpikeTube_wu, hlap]
  simp

/-- **The square-sum of the initial spike is `1`.** -/
theorem waveSpikeTube_sq_sum (a : Fin n) :
    (∑ i, ((waveSpikeTube a).wu i) ^ 2) = 1 := by
  rw [waveSpikeTube_wu]
  have hpt : ∀ i, (waveSpike a (1 : ℚ) i) ^ 2 = waveSpike a 1 i := by
    intro i
    by_cases h : i = a
    · rw [h, waveSpike_self]; norm_num
    · rw [waveSpike_of_ne _ h]; norm_num
  calc (∑ i, (waveSpike a (1 : ℚ) i) ^ 2)
      = ∑ i, waveSpike a (1 : ℚ) i :=
        Finset.sum_congr rfl (fun i _ => hpt i)
    _ = waveSpike a (1 : ℚ) a :=
        Finset.sum_eq_single a
          (fun i _ hi => waveSpike_of_ne _ hi)
          (fun hna => absurd (Finset.mem_univ a) hna)
    _ = 1 := waveSpike_self a 1

/-- **The square-sum of the stepped spike is `3`**: the
profile `(−1, +1, +1)` on the spike and its two neighbours,
zero elsewhere — its energy-like bookkeeping has genuinely
changed, which no relabelling can do. -/
theorem waveStep_spike_sq_sum (hn : 4 ≤ n) (a : Fin n) :
    (∑ i, ((waveStep 1 (waveSpikeTube a)).wu i) ^ 2) = 3 := by
  have hval : ∀ x, (waveStep 1 (waveSpikeTube a)).wu x
      = waveSpike a 1 x + waveLap (waveSpike a 1) x := by
    intro x
    rw [waveStep_wu_eq_add_wv, waveSpikeTube_wu]
    congr 1
    rw [waveStep_wv_apply, waveSpikeTube_wv, waveSpikeTube_wu]
    simp only [Pi.zero_apply, zero_add, one_mul]
  have hsum : (∑ i, ((waveStep 1 (waveSpikeTube a)).wu i) ^ 2)
      = ∑ i ∈ ({(finRotate n).symm a, a, finRotate n a}
          : Finset (Fin n)), ((waveStep 1 (waveSpikeTube a)).wu i) ^ 2 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [waveStep_spike_wu_eq_zero a hi.1 hi.2.1 hi.2.2]
    norm_num
  rw [hsum]
  have d1 : (finRotate n).symm a ≠ a :=
    finRotate_symm_ne_self (by omega : 2 ≤ n) a
  have d2 : (finRotate n).symm a ≠ finRotate n a := by
    intro hcon
    have h4 := congrArg (finRotate n) hcon
    rw [Equiv.apply_symm_apply] at h4
    exact finRotate_two_ne_self (by omega : 3 ≤ n) a h4.symm
  have d3 : a ≠ finRotate n a :=
    fun h => finRotate_ne_self (by omega : 2 ≤ n) a h.symm
  have v1 : ((waveStep 1 (waveSpikeTube a)).wu
      ((finRotate n).symm a)) ^ 2 = 1 := by
    rw [hval, waveSpike_of_ne _ d1,
      waveLap_spike_symm (by omega : 3 ≤ n) a]
    norm_num
  have v2 : ((waveStep 1 (waveSpikeTube a)).wu a) ^ 2 = 1 := by
    rw [hval, waveSpike_self, waveLap_spike_self (by omega : 2 ≤ n) a]
    norm_num
  have v3 : ((waveStep 1 (waveSpikeTube a)).wu (finRotate n a)) ^ 2
      = 1 := by
    rw [hval, waveSpike_of_ne _
      (finRotate_ne_self (by omega : 2 ≤ n) a),
      waveLap_spike_rot (by omega : 3 ≤ n) a]
    norm_num
  rw [Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨d1, d2⟩),
    Finset.sum_insert (by
        simp only [Finset.mem_singleton]
        exact d3),
    Finset.sum_singleton, v1, v2, v3]
  norm_num

/-- **The step is not a relabelling** (the K-QCV2-STATIC
re-test, second arm): the stepped spike's displacement is
not the initial displacement composed with any permutation
of the links — a permutation preserves the square-sum, and
the square-sum moved from `1` to `3`. -/
theorem waveStep_spike_not_perm (hn : 4 ≤ n) (a : Fin n)
    (π : Equiv.Perm (Fin n)) :
    (waveStep 1 (waveSpikeTube a)).wu ≠ (waveSpikeTube a).wu ∘ π := by
  intro h
  have hsum := congrArg
    (fun f : Fin n → ℚ => ∑ i, (f i) ^ 2) h
  rw [waveStep_spike_sq_sum hn a] at hsum
  have hcomp : (∑ i, (((waveSpikeTube a).wu ∘ π) i) ^ 2)
      = ∑ i, ((waveSpikeTube a).wu i) ^ 2 :=
    Equiv.sum_comp π (fun i => ((waveSpikeTube a).wu i) ^ 2)
  rw [hcomp, waveSpikeTube_sq_sum a] at hsum
  norm_num at hsum

/-! ## The `c2 = 1` rigid-translation family

At `c2 = 1` the step admits the rigidly travelling profiles:
the displacement after `t` steps is the initial profile
shifted by `t` links. The shift is exhibited here as a
SOLUTION of the law — the definition of the step never
mentions it. -/

/-- **The `t`-fold backward shift of a profile**: the
profile read `t` links back, defined by recursion on `t` —
the travelling wave's shape, as data. -/
def waveShiftPow : ℕ → (Fin n → ℚ) → Fin n → ℚ
  | 0, f => f
  | (t + 1), f => fun i => waveShiftPow t f ((finRotate n).symm i)

/-- One shift step, pointwise. -/
theorem waveShiftPow_succ_apply (t : ℕ) (f : Fin n → ℚ) (i : Fin n) :
    waveShiftPow (t + 1) f i
      = waveShiftPow t f ((finRotate n).symm i) :=
  rfl

/-- **The second-order form at `c2 = 1`**: the shifted
profiles satisfy `u(t+2) = 2·u(t+1) − u(t) + Δu(t+1)`
pointwise — the wave equation's own identity, which is what
makes them solutions of the leapfrog step. -/
theorem waveShiftPow_add_two (f : Fin n → ℚ) (t : ℕ) (i : Fin n) :
    waveShiftPow (t + 2) f i
      = 2 * waveShiftPow (t + 1) f i - waveShiftPow t f i
        + waveLap (waveShiftPow (t + 1) f) i := by
  have h1 : waveShiftPow (t + 2) f i
      = waveShiftPow t f ((finRotate n).symm ((finRotate n).symm i)) := by
    show waveShiftPow (t + 1 + 1) f i = _
    rw [waveShiftPow_succ_apply, waveShiftPow_succ_apply]
  have h2 : waveLap (waveShiftPow (t + 1) f) i
      = waveShiftPow t f i - 2 * waveShiftPow (t + 1) f i
        + waveShiftPow t f ((finRotate n).symm ((finRotate n).symm i)) := by
    show waveShiftPow (t + 1) f (finRotate n i)
        - 2 * waveShiftPow (t + 1) f i
        + waveShiftPow (t + 1) f ((finRotate n).symm i) = _
    rw [waveShiftPow_succ_apply t f (finRotate n i),
      waveShiftPow_succ_apply t f ((finRotate n).symm i),
      Equiv.symm_apply_apply]
  rw [h1, h2]; ring

/-- **The travelling tube at time `t`**: the zero base tube
whose displacement is the profile shifted by `t + 1` and
whose velocity is the exact backward difference of the
shifted profiles — the state the `c2 = 1` step carries from
one time to the next. -/
def waveTransTube (f : Fin n → ℚ) (t : ℕ) : WoundWaveTube n :=
  waveExtend ⟨0, 0, 0, 0⟩ (waveShiftPow (t + 1) f)
    (fun i => waveShiftPow (t + 1) f i - waveShiftPow t f i)

/-- **The shift is a solution, not an imposition**: at
`c2 = 1`, one step of the law carries the travelling tube at
time `t` to the travelling tube at time `t + 1`, exactly.
The rigid translations are a solution family of the wound
wave — the one place the shift appears in this seat, and it
appears as a theorem. -/
theorem waveStep_one_transTube (f : Fin n → ℚ) (t : ℕ) :
    waveStep 1 (waveTransTube f t) = waveTransTube f (t + 1) := by
  apply woundWaveTube_ext
  · rw [waveStep_toWoundTube]
    rfl
  · funext i
    rw [waveStep_wu_apply]
    show waveShiftPow (t + 1) f i
        + ((waveShiftPow (t + 1) f i - waveShiftPow t f i)
          + 1 * waveLap (waveShiftPow (t + 1) f) i)
        = waveShiftPow (t + 2) f i
    have hid := waveShiftPow_add_two f t i
    linarith [hid]
  · funext i
    rw [waveStep_wv_apply]
    show (waveShiftPow (t + 1) f i - waveShiftPow t f i)
        + 1 * waveLap (waveShiftPow (t + 1) f) i
        = waveShiftPow (t + 2) f i - waveShiftPow (t + 1) f i
    have hid := waveShiftPow_add_two f t i
    linarith [hid]

/-! ## The verdict

Everything this brick was priced to prove, assembled: in the
regime `0 < c2 ≤ 1`, on a ring of at least four links, the
wound wave propagates inside its finite-speed cone, carries
its spike to both neighbours in one step, conserves its
total velocity and its staggered energy exactly, does not
fix or relabel its spike, and at `c2 = 1` admits the rigid
translations as a solution family. -/

/-- **The WoundWavePropagation verdict.** -/
theorem woundWavePropagation_verdict (hn : 4 ≤ n) (c2 : ℚ)
    (hc2 : 0 < c2 ∧ c2 ≤ 1) (T : WoundWaveTube n) (a : Fin n)
    (f : Fin n → ℚ) :
    (∀ k, waveSupp ((waveStep c2)^[k] T)
        ⊆ (ringNbhd)^[k] (waveSupp T))
    ∧ qcvSum (waveStep c2 T).wv = qcvSum T.wv
    ∧ waveEnergy c2 (waveStep c2 T) (waveStep c2 (waveStep c2 T))
        = waveEnergy c2 T (waveStep c2 T)
    ∧ (waveStep c2 (waveSpikeTube a)).wv (finRotate n a) = c2
    ∧ (waveStep c2 (waveSpikeTube a)).wu a = 1 - 2 * c2
    ∧ waveStep c2 (waveSpikeTube a) ≠ waveSpikeTube a
    ∧ (∀ π : Equiv.Perm (Fin n),
        (waveStep 1 (waveSpikeTube a)).wu ≠ (waveSpikeTube a).wu ∘ π)
    ∧ (∀ t, waveStep 1 (waveTransTube f t) = waveTransTube f (t + 1)) :=
  ⟨fun k => waveStep_iterate_supp_subset c2 T k,
   qcvSum_waveStep_wv c2 T,
   waveEnergy_step_conserved c2 T,
   (waveStep_spike_travel hn a c2).1,
   (waveStep_spike_travel hn a c2).2.2.2.2.2,
   waveStep_spike_ne (by omega : 2 ≤ n) a (ne_of_gt hc2.1),
   fun π => waveStep_spike_not_perm hn a π,
   fun t => waveStep_one_transTube f t⟩

end ThetLogos
