import Mathlib.Tactic

/-!
# ThetLogos.FiniteWeylConjugateSeatPin — finite Weyl clock/shift pair

Conjugate-seat brick, finite leg of **MT-TSTLT-1 / MT-SLACK-1**
(the conjugate seat `(p_ℓ, p_θ)` + `ħ` named open in
`SlackFieldPin` fence 2 and `TstStringLengthTensionCloudPin`).
This brick builds ONLY the finite conjugate kinematics: a clock
operator and a cyclic shift operator on functions on a finite
cycle, satisfying the Weyl relation. It does not build the
conjugate momentum seat, does not derive a phase, and does not
produce `ħ`.

**Grade: T5 · NO CLAIM · DIAL-INELIGIBLE · dials 1/4, move 0.
Banked lane-grade; census unmoved at bank (17,089/886, ledger
263).** Not imported by the root; integration is a separate act.

Governing ruling: **no theorem inherits more certainty than its
primitives warrant.** Conditions retained on the face; failed
closures recorded; no primitive proved from itself.

## Duplicate check (tree, 2026-12-12)

- `grep -ri "weyl"` over `lean/ThetLogos`: every hit is
  Peter–Weyl orthogonality (absent from pinned Mathlib, cited as
  a wall in `LatticeOSSpace`, `OSRepin`, etc.), Weyl gravity
  (`SpectralAction`), or a Gershgorin "Weyl substitute"
  (`FermionicInteraction`). No finite Weyl clock/shift pair, no
  Weyl relation, anywhere in-tree.
- `grep -ri "clock|shift"` on the cited neighbors:
  `SlackFieldPin` has phase-shift invariance of a free energy
  (decl 6–7), not an operator pair; `DiracGibbsBridgePin`
  (BR-3) has a measured-clock tolerance in prose. Neither is a
  conjugate operator pair. Cited, not rebuilt.
- Names `weylShift`, `weylClock` have zero hits before this file.

New content: the finite clock/shift operator pair, its Weyl
relation, both `N`-th powers trivial, no common eigenvector, and
the `N = 1` failed closure. Not a rename of any of the above.

## Seat (finite, bare, retained on face)

Cycle `ZMod N`, seat space `ZMod N → ℂ` (bare functions; no
inner product, no norm, no Hilbert-space structure is built or
needed). Phase datum `ω : ℂ` retained bare: the hypotheses
`ω ^ N = 1` and, where needed, `ω ≠ 1` are carried on the face
of each theorem. **No value of `ω` is derived, no phase
`exp (2πi/N)` is constructed, and `ħ` does not appear.**
Choosing `ω` a primitive `N`-th root is seat data a later brick
may supply; nothing here forces or values it (K-WEYL-HBAR).

- **Shift** (decl 1): `weylShift f k = f (k - 1)`, cyclic
  translation by one site (pullback convention).
- **Clock** (decl 2): `weylClock ω f k = ω ^ k.val * f k`,
  multiplication by the site phase power.

Sign/convention, checked: with the pullback shift above,
`(U (S f)) k = ω^k * f (k-1)` and `(S (U f)) k = ω^(k-1) *
f (k-1)`, so `U ∘ S = ω • (S ∘ U)` (decl 3), including at the
wrap site `k = 0`, where `ω^(N-1)` meets `ω^N = 1`. The
opposite shift convention would carry `ω⁻¹`; the convention is
fixed here and the relation is proved as stated, not up to sign.

## What is proved

1. **Weyl relation** (decl 3): under `ω ^ N = 1`,
   `weylClock ω (weylShift f) = ω • weylShift (weylClock ω f)`.
2. **Shift iterates** (decl 4): `weylShift^[m] f k = f (k - m)`;
   hence **`S^N = id`** (decl 5) at every `N`, no hypothesis.
3. **`U^N = id`** (decl 6) under `ω ^ N = 1`.
4. **No common eigenvector** (decl 7): if `ω ^ N = 1`, `ω ≠ 1`,
   `f ≠ 0`, then `f` cannot be simultaneously an eigenvector of
   shift and clock, at any eigenvalues. The pair is genuinely
   noncommuting conjugate kinematics, not two commuting labels.
5. **Noncommutation exhibited** (decl 8): at `N ≥ 2`, `ω ≠ 1`,
   clock-after-shift and shift-after-clock already differ on the
   constant function.
6. **`N = 1` failed closure** (decl 9): `ω ^ 1 = 1` forces
   `ω = 1`, and both operators collapse to the identity. A
   one-site cycle carries no conjugate pair; the nontrivial
   phase is exactly what `N = 1` cannot hold.
7. **Seat inhabited** (decl 10): `N = 2`, `ω = -1` (chosen seat
   data, disclosed) satisfies the relation and the
   no-common-eigenvector conclusion. No derived constant claimed.

## Fences / kills

- **K-WEYL-HBAR**: no `ħ`, no phase value, no `exp (2πi/N)`
  construction. `ω` is retained bare with hypotheses on the
  face. Anyone reading a value of `ħ` off this file is reading
  past its face.
- **K-WEYL-HEISENBERG**: this is NOT Heisenberg
  `Δx · Δp ≥ ħ/2`, and not a Robertson bound. No position or
  momentum operator, no variance, no inner product exists at
  this seat. BR-3 `DiracGibbsBridgePin`'s Robertson obstruction
  (RHS identically `0` at the chiral seat, bound vacuous,
  K-BR3-UNCERTAINTY) stands untouched; a non-vacuous Robertson
  bound still needs the conjugate momentum seat of MT-TSTLT-1,
  which this finite leg does not supply.
- **K-WEYL-TUNNEL**: quantum tunneling `exp (-S_E / ħ)` remains
  open exactly as `SlackFieldPin` fence 2 left it. Finite
  conjugate kinematics is not a tunneling rate; the thermal
  rate is still the honest rate today.
- `TstStringLengthTensionCloudPin`'s cloud variance is still
  not an uncertainty principle (its K-TSTLT-UNCERTAINTY stands);
  this brick adds the operator pair that a future uncertainty
  statement would need, not the statement.

## Open (named, not closed here)

- **MT-TSTLT-1 / MT-SLACK-1, remainder**: conjugate momentum
  seat proper, non-vacuous Robertson bound, `ħ` itself, and
  quantum tunneling. This brick is the finite kinematic leg
  only.
- Primitive-root choice for `ω`, Fourier duality between the
  two eigenbases, inner-product/unitarity structure, and any
  continuum limit: all unbuilt, none claimed.
-/

namespace ThetLogos

/-- **Shift** (declaration 1): cyclic translation by one site on
`ZMod N → ℂ`, pullback convention `S f k = f (k - 1)`. -/
def weylShift {N : ℕ} (f : ZMod N → ℂ) : ZMod N → ℂ :=
  fun k => f (k - 1)

/-- **Clock** (declaration 2): multiplication by the site phase
power, `U f k = ω ^ k.val * f k`. `ω` retained bare; no value,
no phase construction, no `ħ` (K-WEYL-HBAR). -/
def weylClock {N : ℕ} (ω : ℂ) (f : ZMod N → ℂ) : ZMod N → ℂ :=
  fun k => ω ^ k.val * f k

/-- **Weyl relation** (declaration 3): under the retained
hypothesis `ω ^ N = 1`, clock-after-shift is `ω` times
shift-after-clock, at the convention fixed in decls 1–2,
including the wrap site. -/
theorem weyl_clock_shift {N : ℕ} [NeZero N] {ω : ℂ}
    (hω : ω ^ N = 1) (f : ZMod N → ℂ) :
    weylClock ω (weylShift f) = ω • weylShift (weylClock ω f) := by
  funext k
  simp only [weylClock, weylShift, Pi.smul_apply, smul_eq_mul]
  have key : ω ^ k.val = ω * ω ^ (k - 1).val := by
    have hcast : (((k - 1).val + 1 : ℕ) : ZMod N) = (k.val : ZMod N) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_add_cancel]
    have hmod : (k - 1).val + 1 ≡ k.val [MOD N] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hb1 : (k - 1).val < N := ZMod.val_lt _
    have hb2 : k.val < N := ZMod.val_lt _
    have hcases : (k - 1).val + 1 = k.val
        ∨ ((k - 1).val + 1 = N ∧ k.val = 0) := by
      by_cases hlt : (k - 1).val + 1 < N
      · exact Or.inl (hmod.eq_of_lt_of_lt hlt hb2)
      · have hN' : (k - 1).val + 1 = N := by omega
        refine Or.inr ⟨hN', ?_⟩
        have h2 : k.val % N = ((k - 1).val + 1) % N := hmod.symm
        rw [hN', Nat.mod_self] at h2
        exact Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h2) hb2
    rcases hcases with h | ⟨hN', hk0⟩
    · rw [← h, pow_succ']
    · rw [hk0, pow_zero, ← pow_succ', hN', hω]
  rw [key]; ring

/-- **Shift iterates** (declaration 4): `m` shifts translate by
`m` sites, `S^[m] f k = f (k - m)`. -/
theorem weylShift_iterate {N : ℕ} (m : ℕ) (f : ZMod N → ℂ)
    (k : ZMod N) :
    weylShift^[m] f k = f (k - m) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    have h : weylShift^[m + 1] f k = f (k - 1 - m) := by
      rw [Function.iterate_succ_apply']
      exact ih (k - 1)
    rw [h]
    congr 1
    push_cast
    abel

/-- **`S^N = id`** (declaration 5): `N` cyclic shifts return
every function, at every `N`, no hypothesis on `ω` (none
present). -/
theorem weylShift_pow_N {N : ℕ} (f : ZMod N → ℂ) :
    weylShift^[N] f = f := by
  funext k
  rw [weylShift_iterate]
  simp

/-- **`U^N = id`** (declaration 6): under `ω ^ N = 1`, `N` clock
multiplications return every function. -/
theorem weylClock_pow_N {N : ℕ} {ω : ℂ} (hω : ω ^ N = 1)
    (f : ZMod N → ℂ) :
    (weylClock ω)^[N] f = f := by
  have aux : ∀ m : ℕ, ∀ k : ZMod N,
      (weylClock ω)^[m] f k = ω ^ (m * k.val) * f k := by
    intro m
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      rw [Function.iterate_succ_apply']
      show ω ^ k.val * (weylClock ω)^[m] f k = _
      rw [ih k, Nat.add_mul, one_mul, pow_add]
      ring
  funext k
  rw [aux N k, pow_mul, hω, one_pow, one_mul]

/-- **No common eigenvector** (declaration 7): if `ω ^ N = 1`
and `ω ≠ 1`, no nonzero function is simultaneously an
eigenvector of shift and clock, at any eigenvalues `α`, `β`.
Conjugate kinematics only — no Robertson bound, no `ħ`
(K-WEYL-HEISENBERG, K-WEYL-HBAR). -/
theorem weyl_no_common_eigenvector {N : ℕ} [NeZero N] {ω : ℂ}
    (hω : ω ^ N = 1) (hω1 : ω ≠ 1)
    {f : ZMod N → ℂ} (hf : f ≠ 0) {α β : ℂ}
    (hS : weylShift f = α • f) (hU : weylClock ω f = β • f) :
    False := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hf
  simp only [Pi.zero_apply, ne_eq] at hk
  have hω0 : ω ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne N)] at hω
    exact zero_ne_one hω
  have hα : α ≠ 0 := by
    intro hα
    apply hf
    funext j
    have h := congrFun hS (j + 1)
    simp only [weylShift, Pi.smul_apply, smul_eq_mul, hα, zero_mul] at h
    simpa using h
  have hβ : β ≠ 0 := by
    intro hβ
    apply hf
    funext j
    have h : ω ^ j.val * f j = 0 := by
      have h' := congrFun hU j
      simpa [weylClock, hβ] using h'
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hω0)
  have hSk : f (k - 1) = α * f k := by
    have h := congrFun hS k
    simpa [weylShift] using h
  have hUk : ω ^ k.val * f k = β * f k := by
    have h := congrFun hU k
    simpa [weylClock] using h
  have hUk1 : ω ^ (k - 1).val * f (k - 1) = β * f (k - 1) := by
    have h := congrFun hU (k - 1)
    simpa [weylClock] using h
  have hrel : ω ^ k.val * (α * f k) = ω * (β * (α * f k)) := by
    have h := congrFun (weyl_clock_shift hω f) k
    simp only [weylClock, weylShift, Pi.smul_apply, smul_eq_mul] at h
    rw [hUk1, hSk] at h
    exact h
  have e1 : ω ^ k.val * (α * f k) = α * β * f k := by
    linear_combination α * hUk
  rw [e1] at hrel
  have e2 : ω * (β * (α * f k)) = ω * (α * β * f k) := by ring
  rw [e2] at hrel
  have hne : α * β * f k ≠ 0 := mul_ne_zero (mul_ne_zero hα hβ) hk
  apply hω1
  have hz : (1 - ω) * (α * β * f k) = 0 := by
    linear_combination hrel
  rcases mul_eq_zero.mp hz with h | h
  · exact (eq_of_sub_eq_zero h).symm
  · exact absurd h hne

/-- **Noncommutation exhibited** (declaration 8): at `N ≥ 2`
with `ω ≠ 1`, clock-after-shift and shift-after-clock already
differ on the constant function. -/
theorem weyl_not_commute {N : ℕ} (hN : 2 ≤ N) {ω : ℂ}
    (hω1 : ω ≠ 1) :
    weylClock ω (weylShift (fun _ : ZMod N => (1 : ℂ)))
      ≠ weylShift (weylClock ω (fun _ : ZMod N => (1 : ℂ))) := by
  intro h
  have h1 := congrFun h (1 : ZMod N)
  simp only [weylClock, weylShift, sub_self, ZMod.val_zero,
    pow_zero, mul_one, ZMod.val_one_eq_one_mod,
    Nat.mod_eq_of_lt (show 1 < N by omega), pow_one] at h1
  exact hω1 h1

/-- **`N = 1` failed closure** (declaration 9): on a one-site
cycle `ω ^ 1 = 1` forces `ω = 1` and both operators collapse to
the identity. No conjugate pair lives at `N = 1`. -/
theorem weyl_N_one_failed_closure {ω : ℂ} (hω : ω ^ 1 = 1) :
    ω = 1 ∧ ∀ f : ZMod 1 → ℂ,
      weylClock ω f = f ∧ weylShift f = f := by
  refine ⟨by simpa using hω, fun f => ⟨?_, ?_⟩⟩
  · funext k
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    simp [weylClock]
  · funext k
    show f (k - 1) = f k
    congr 1
    exact Subsingleton.elim _ _

/-- **Seat inhabited** (declaration 10): chosen seat data
`N = 2`, `ω = -1`, disclosed — the Weyl relation holds and no
nonzero function is a common eigenvector. No derived constant
claimed (K-WEYL-HBAR). -/
theorem weyl_seat_inhabited :
    weylClock (-1 : ℂ) (weylShift (fun _ : ZMod 2 => (1 : ℂ)))
        = (-1 : ℂ) • weylShift (weylClock (-1 : ℂ) (fun _ => 1))
      ∧ ∀ (f : ZMod 2 → ℂ), f ≠ 0 → ∀ α β : ℂ,
        weylShift f = α • f → weylClock (-1 : ℂ) f = β • f →
        False := by
  refine ⟨weyl_clock_shift (by norm_num) _, fun f hf α β hS hU => ?_⟩
  exact weyl_no_common_eigenvector (by norm_num) (by norm_num) hf hS hU

end ThetLogos
