import ThetLogos.ProjectiveLimitGibbsSeatPin

/-!
# ThetLogos.DLRLimitEquationSeatPin

**Infinite-volume DLR conditional shadow from the projective
limit of finite conditionals. Shadow only — no specification
on the infinite configuration space is claimed, constructed,
or named as existing beyond the shadow.**

`ProjectiveLimitGibbsSeatPin` constructed, for a countable site
type `ι` and a `ConsistentFamily` of finite Bool laws, the
projective-limit probability measure `μ∞` on `∀ i : ι, Bool`,
and recorded as frontier exactly what it did *not* do: no
infinite-volume DLR equation, no infinite-volume Gibbs
specification, no conditional probabilities on the infinite
configuration space. This pin takes the next honest step and
no further one:

**What is proved.**

* *Finite conditional of an arbitrary DLR law:* on any finite
  site type, an `IsDLR` law (not only the exact Gibbs law)
  satisfies the single-site conditional identity
  `μ(join true r) = (μ(join true r) + μ(join false r)) · pᵢ r`
  with `pᵢ` the exact finite specification `dlrCondProb`
  (`dlr_cond_marginal_of_isDLR`). Packaged with the
  magnetization DLR equation this is `IsFiniteDLRCond`.
* *Limit conditional shadow:* for a consistent family whose
  finite laws all satisfy `IsFiniteDLRCond` for the volume
  restrictions of fixed couplings `J` and field `h`
  (`FiniteDLRCondFamily`), define at every finite volume `V`,
  site `i : ↥V`, and rest `r` the **limit conditional shadow**
  `limitCondShadow` to be the ratio of the two finite (hence,
  by the previous pin, cylinder) masses at the two joins of
  `r`, with the convention `0` when the rest mass is `0`.
  Then:
  - the shadow is a genuine conditional ratio wherever it is
    read off masses: `0 ≤ shadow ≤ 1`, and
    `S · shadow = μ(true-join)` for the rest mass `S`;
  - the **DLR limit equation (shadow form)** holds at every
    finite seat of the limit: `μ(true-join) = S · pᵢ r` in
    `ℝ`, and on cylinders of `μ∞`
    `μ∞(cyl true) = (μ∞(cyl true) + μ∞(cyl false)) ·
    ENNReal.ofReal (pᵢ r)`;
  - consequently `shadow = pᵢ r` **or** the rest mass is `0`
    (`dlrLimitCond_eq_or_zeroMass`): the specification value
    is recovered by the shadow exactly on the rests that
    carry mass, and nowhere else is claimed;
  - the **magnetization DLR equation (shadow form)** holds at
    every finite seat: the limit magnetization shadow at
    `(V, i)` is `∑ σ, μ V σ · tanh (fieldᵢ σ)`, with the
    volume-restricted field;
  - existence is assembled: a countable-`ι`
    `FiniteDLRCondFamily` has a projective-limit probability
    measure carrying all of the above
    (`exists_dlrLimitEquationShadow`).
* *Concrete seat:* for `zeroFamily` the limit conditional
  shadow is identically `0` (`limitCondShadow_zeroFamily`),
  matching its limit, the Dirac mass at all-`false`.
* *Kills (proved):*
  - **No specification beyond the shadow (support kill).**
    On `Fin 2` with the zero couplings and zero field, at the
    rest `r ≡ true` of site `0` in the full volume, the
    `zeroFamily` rest mass is `0`, its shadow is `0`, and the
    finite specification value is `1/2`:
    `shadow ≠ p` there
    (`zeroFamily_shadow_ne_spec_fin2`). Off the support, the
    shadow does not recover — and this pin does not claim —
    any specification value.
  - **No specification beyond the shadow (candidate kill).**
    Two distinct candidate functions on the whole infinite
    configuration space, `0` and the indicator of the
    all-`true` configuration, both agree with the
    `zeroFamily` shadow at its support point all-`false`
    (`kill_no_spec_beyond_shadow`). The shadow therefore
    does not determine a specification on
    `ι → Bool`; none is asserted.
  - **Inconsistent families have no shadow at all:**
    `fvBad` admits no projective limit
    (`fvBad_no_limitEquationShadow`, restated from the
    previous pin), hence no limit conditional shadow in the
    sense of this pin.

**Frontier / not claimed:** any specification (kernel) on the
infinite configuration space `ι → Bool` depending on the
exterior of a finite volume; conditional probabilities given
an infinite exterior; a DLR equation for `μ∞` in any sense
stronger than the finite-seat cylinder identities above;
existence of a `FiniteDLRCondFamily` for any concrete
interacting `(J, h)` (the interacting finite Gibbs laws are
not asserted to form a consistent family); phase transitions;
thermodynamic or continuum limits; continuum mass gap;
Yang–Mills; Clay. Finite conditionals, their projective
limit, and the equation the limit's cylinders inherit — that
is the whole face.

**Grade: NO CLAIM · dials 1/4, move 0.**
-/

open MeasureTheory

namespace ThetLogos

/-! ## The conditional identity for an arbitrary finite DLR law -/

section FiniteDLR

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {J : κ → κ → ℝ} {h : κ → ℝ} {μ : (κ → Bool) → ℝ}

/-- **Conditional marginal of an arbitrary DLR law.** Any
`IsDLR` law — not only the exact Gibbs law — has conditional
marginal at site `i` given the rest `r` exactly the finite
specification's `dlrCondProb`, in unnormalised form. -/
theorem dlr_cond_marginal_of_isDLR (hμ : IsDLR J h μ) (i : κ)
    (r : {j // j ≠ i} → Bool) :
    μ (dlrJoin i (true, r))
      = (μ (dlrJoin i (true, r)) + μ (dlrJoin i (false, r)))
        * dlrCondProb J h i r := by
  have h1 : dlrResample J h i μ (dlrJoin i (true, r))
      = μ (dlrJoin i (true, r)) := by
    rw [hμ.resample_eq i]
  rw [dlrResample_join] at h1
  have hrest : dlrRestMass μ i r
      = μ (dlrJoin i (true, r)) + μ (dlrJoin i (false, r)) := by
    unfold dlrRestMass
    rw [Fintype.sum_bool]
  rw [hrest] at h1
  simpa [dlrCondBit] using h1.symm

/-- **Finite DLR conditional package** for one finite law:
the single-site conditional identity at every site and rest,
and the magnetization DLR equation at every site. This is
the finite conditional data the limit shadow is built from. -/
def IsFiniteDLRCond (J : κ → κ → ℝ) (h : κ → ℝ)
    (μ : (κ → Bool) → ℝ) : Prop :=
  (∀ (i : κ) (r : {j // j ≠ i} → Bool),
      μ (dlrJoin i (true, r))
        = (μ (dlrJoin i (true, r)) + μ (dlrJoin i (false, r)))
          * dlrCondProb J h i r)
    ∧ ∀ i : κ, dlrMagnet μ i
        = ∑ σ, μ σ * Real.tanh (dlrField J h i (fun j => σ j))

/-- Every finite `IsDLR` law carries the finite DLR
conditional package. -/
theorem isFiniteDLRCond_of_isDLR (hμ : IsDLR J h μ) :
    IsFiniteDLRCond J h μ :=
  ⟨fun i r => dlr_cond_marginal_of_isDLR hμ i r,
    fun i => dlrMagnet_eq_expect_tanh hμ i⟩

end FiniteDLR

/-! ## Volume restrictions and the limit conditional shadow -/

section LimitShadow

variable {ι : Type*} [DecidableEq ι] {J : ι → ι → ℝ} {h : ι → ℝ}

/-- Couplings restricted to a finite volume `V`. -/
def volJ (J : ι → ι → ℝ) (V : Finset ι) : ↥V → ↥V → ℝ :=
  fun a b => J a.1 b.1

/-- Field restricted to a finite volume `V`. -/
def volh (h : ι → ℝ) (V : Finset ι) : ↥V → ℝ :=
  fun a => h a.1

/-- A consistent family whose finite law at every volume
satisfies the finite DLR conditional package for the
volume restrictions of `(J, h)`. No interacting example is
asserted to exist; this is the hypothesis the shadow is
proved under. -/
def FiniteDLRCondFamily (J : ι → ι → ℝ) (h : ι → ℝ)
    (fam : ConsistentFamily ι) : Prop :=
  ∀ V : Finset ι, IsFiniteDLRCond (volJ J V) (volh h V) (fam.μ V)

/-- **Limit conditional shadow** at volume `V`, site
`i : ↥V`, rest `r`: the ratio of the finite true-join mass to
the rest mass `S` (the sum of the two join masses), with the
convention `0` when `S = 0`. By the previous pin the finite
masses are the `ofReal` cylinder masses of any projective
limit, so this ratio is read off the limit's cylinders; the
convention at `S = 0` is a convention, recorded as such, and
carries no specification value (see the kills). -/
noncomputable def limitCondShadow (fam : ConsistentFamily ι)
    (V : Finset ι) (i : ↥V) (r : {j // j ≠ i} → Bool) : ℝ :=
  if fam.μ V (dlrJoin i (true, r)) + fam.μ V (dlrJoin i (false, r)) = 0
    then 0
    else fam.μ V (dlrJoin i (true, r))
      / (fam.μ V (dlrJoin i (true, r)) + fam.μ V (dlrJoin i (false, r)))

/-- The rest mass times the shadow is the true-join mass, in
both the zero-mass and the positive-mass cases. -/
theorem restMass_mul_limitCondShadow (fam : ConsistentFamily ι)
    (V : Finset ι) (i : ↥V) (r : {j // j ≠ i} → Bool) :
    (fam.μ V (dlrJoin i (true, r)) + fam.μ V (dlrJoin i (false, r)))
        * limitCondShadow fam V i r
      = fam.μ V (dlrJoin i (true, r)) := by
  unfold limitCondShadow
  by_cases hS : fam.μ V (dlrJoin i (true, r))
      + fam.μ V (dlrJoin i (false, r)) = 0
  · rw [if_pos hS, mul_zero]
    have ht : 0 ≤ fam.μ V (dlrJoin i (true, r)) :=
      (fam.prob V).nonneg _
    have hf : 0 ≤ fam.μ V (dlrJoin i (false, r)) :=
      (fam.prob V).nonneg _
    linarith
  · rw [if_neg hS, mul_div_cancel₀ _ hS]

theorem limitCondShadow_nonneg (fam : ConsistentFamily ι)
    (V : Finset ι) (i : ↥V) (r : {j // j ≠ i} → Bool) :
    0 ≤ limitCondShadow fam V i r := by
  unfold limitCondShadow
  by_cases hS : fam.μ V (dlrJoin i (true, r))
      + fam.μ V (dlrJoin i (false, r)) = 0
  · rw [if_pos hS]
  · rw [if_neg hS]
    apply div_nonneg ((fam.prob V).nonneg _)
    have ht : 0 ≤ fam.μ V (dlrJoin i (true, r)) :=
      (fam.prob V).nonneg _
    have hf : 0 ≤ fam.μ V (dlrJoin i (false, r)) :=
      (fam.prob V).nonneg _
    linarith

theorem limitCondShadow_le_one (fam : ConsistentFamily ι)
    (V : Finset ι) (i : ↥V) (r : {j // j ≠ i} → Bool) :
    limitCondShadow fam V i r ≤ 1 := by
  unfold limitCondShadow
  by_cases hS : fam.μ V (dlrJoin i (true, r))
      + fam.μ V (dlrJoin i (false, r)) = 0
  · rw [if_pos hS]; norm_num
  · rw [if_neg hS]
    have ht : 0 ≤ fam.μ V (dlrJoin i (true, r)) :=
      (fam.prob V).nonneg _
    have hf : 0 ≤ fam.μ V (dlrJoin i (false, r)) :=
      (fam.prob V).nonneg _
    have hpos : 0 < fam.μ V (dlrJoin i (true, r))
        + fam.μ V (dlrJoin i (false, r)) := by
      rcases (add_nonneg ht hf).eq_or_lt with he | hlt
      · exact absurd he.symm hS
      · exact hlt
    rw [div_le_one hpos]
    linarith

/-! ## The DLR limit equation, shadow form -/

/-- **DLR limit equation (shadow form, real masses).** Under
`FiniteDLRCondFamily`, at every finite volume, site, and
rest, the true-join mass is the rest mass times the finite
specification value. Read through the previous pin, the
masses are the limit's cylinder masses; the equation is
exactly the finite DLR conditional, inherited by the
limit's cylinders. -/
theorem dlrLimitEquation_shadow
    (fam : ConsistentFamily ι) (hfam : FiniteDLRCondFamily J h fam)
    (V : Finset ι) (i : ↥V) (r : {j // j ≠ i} → Bool) :
    fam.μ V (dlrJoin i (true, r))
      = (fam.μ V (dlrJoin i (true, r)) + fam.μ V (dlrJoin i (false, r)))
        * dlrCondProb (volJ J V) (volh h V) i r :=
  (hfam V).1 i r

/-- **The shadow recovers the specification exactly on
mass-carrying rests:** at every seat, either the rest mass
is `0` — where no recovery is claimed — or the limit
conditional shadow equals the finite specification value. -/
theorem dlrLimitCond_eq_or_zeroMass
    (fam : ConsistentFamily ι) (hfam : FiniteDLRCondFamily J h fam)
    (V : Finset ι) (i : ↥V) (r : {j // j ≠ i} → Bool) :
    fam.μ V (dlrJoin i (true, r)) + fam.μ V (dlrJoin i (false, r)) = 0
      ∨ limitCondShadow fam V i r
        = dlrCondProb (volJ J V) (volh h V) i r := by
  by_cases hS : fam.μ V (dlrJoin i (true, r))
      + fam.μ V (dlrJoin i (false, r)) = 0
  · exact Or.inl hS
  · right
    have heq := dlrLimitEquation_shadow fam hfam V i r
    unfold limitCondShadow
    rw [if_neg hS, div_eq_iff hS, mul_comm]
    exact heq

/-- **DLR limit equation (shadow form, cylinders).** For a
projective limit `μ∞` of a `FiniteDLRCondFamily`, the
cylinder mass of the true join is the sum of the two join
cylinder masses times `ENNReal.ofReal` of the finite
specification value. This is a statement about finite
cylinders of `μ∞` only. -/
theorem dlrLimitEquation_cylinder [Countable ι]
    (fam : ConsistentFamily ι) (hfam : FiniteDLRCondFamily J h fam)
    {μlim : Measure (∀ i : ι, Bool)}
    (hlim : IsDLRLimitShadow fam μlim)
    (V : Finset ι) (i : ↥V) (r : {j // j ≠ i} → Bool) :
    μlim (cylinder V {dlrJoin i (true, r)})
      = (μlim (cylinder V {dlrJoin i (true, r)})
          + μlim (cylinder V {dlrJoin i (false, r)}))
        * ENNReal.ofReal (dlrCondProb (volJ J V) (volh h V) i r) := by
  haveI : Nonempty ↥V := ⟨i⟩
  have ht : 0 ≤ fam.μ V (dlrJoin i (true, r)) :=
    (fam.prob V).nonneg _
  have hf : 0 ≤ fam.μ V (dlrJoin i (false, r)) :=
    (fam.prob V).nonneg _
  have hp : 0 ≤ dlrCondProb (volJ J V) (volh h V) i r :=
    (dlrCondProb_mem i r).1.le
  have hRHS : (ENNReal.ofReal (fam.μ V (dlrJoin i (true, r)))
        + ENNReal.ofReal (fam.μ V (dlrJoin i (false, r))))
        * ENNReal.ofReal (dlrCondProb (volJ J V) (volh h V) i r)
      = ENNReal.ofReal (fam.μ V (dlrJoin i (true, r))) := by
    calc (ENNReal.ofReal (fam.μ V (dlrJoin i (true, r)))
          + ENNReal.ofReal (fam.μ V (dlrJoin i (false, r))))
          * ENNReal.ofReal (dlrCondProb (volJ J V) (volh h V) i r)
        = ENNReal.ofReal
            ((fam.μ V (dlrJoin i (true, r))
              + fam.μ V (dlrJoin i (false, r)))
              * dlrCondProb (volJ J V) (volh h V) i r) := by
          rw [← ENNReal.ofReal_add ht hf,
            ← ENNReal.ofReal_mul (add_nonneg ht hf)]
      _ = ENNReal.ofReal (fam.μ V (dlrJoin i (true, r))) := by
          rw [← dlrLimitEquation_shadow fam hfam V i r]
  rw [dlrLimitShadow_marginal fam hlim V (dlrJoin i (true, r)),
    dlrLimitShadow_marginal fam hlim V (dlrJoin i (false, r))]
  exact hRHS.symm

/-- **Magnetization DLR equation (shadow form).** The limit
magnetization shadow at `(V, i)` — `dlrMagnet` of the finite
seat law, which is the seat the limit's cylinders carry —
equals the seat expectation of `tanh` of the
volume-restricted field. -/
theorem dlrLimitMagnet_eq_expect_tanh
    (fam : ConsistentFamily ι) (hfam : FiniteDLRCondFamily J h fam)
    (V : Finset ι) (i : ↥V) :
    dlrMagnet (fam.μ V) i
      = ∑ σ, fam.μ V σ
          * Real.tanh (dlrField (volJ J V) (volh h V) i
              (fun j => σ j)) :=
  (hfam V).2 i

/-- **Existence of the DLR limit equation shadow.** A
countable-`ι` `FiniteDLRCondFamily` has a projective-limit
probability measure, and at every finite seat the DLR limit
equation and the magnetization equation above hold for its
cylinders / seat masses. -/
theorem exists_dlrLimitEquationShadow [Countable ι]
    (fam : ConsistentFamily ι) (hfam : FiniteDLRCondFamily J h fam) :
    ∃ μlim : Measure (∀ i : ι, Bool),
      IsDLRLimitShadow fam μlim ∧ IsProbabilityMeasure μlim
        ∧ ∀ (V : Finset ι) (i : ↥V) (r : {j // j ≠ i} → Bool),
            fam.μ V (dlrJoin i (true, r))
              = (fam.μ V (dlrJoin i (true, r))
                  + fam.μ V (dlrJoin i (false, r)))
                * dlrCondProb (volJ J V) (volh h V) i r := by
  obtain ⟨μlim, hlim, hprob⟩ := exists_dlrLimitShadow fam
  exact ⟨μlim, hlim, hprob,
    fun V i r => dlrLimitEquation_shadow fam hfam V i r⟩

end LimitShadow

/-! ## Concrete seat: the zero family shadow is `0` -/

section ZeroSeat

variable {ι : Type*} [DecidableEq ι]

theorem zeroFamily_join_true_mass (V : Finset ι) (i : ↥V)
    (r : {j // j ≠ i} → Bool) :
    zeroFamily.μ V (dlrJoin i (true, r)) = 0 := by
  haveI : Nonempty ↥V := ⟨i⟩
  have hne : dlrJoin i (true, r) ≠ (fun _ : ↥V => false) := by
    intro hcon
    have happ := congrFun hcon i
    rw [dlrJoin_self] at happ
    exact (by decide : ¬ (true : Bool) = false) happ
  show fvDirac (fun _ : ↥V => false) (dlrJoin i (true, r)) = 0
  unfold fvDirac
  rw [if_neg hne]

/-- The limit conditional shadow of `zeroFamily` is
identically `0`, at every volume, site, and rest — matching
its projective limit, Dirac at the all-`false` configuration
(previous pin). -/
theorem limitCondShadow_zeroFamily (V : Finset ι) (i : ↥V)
    (r : {j // j ≠ i} → Bool) :
    limitCondShadow zeroFamily V i r = 0 := by
  unfold limitCondShadow
  rw [zeroFamily_join_true_mass V i r]
  by_cases hS : (0 : ℝ) + zeroFamily.μ V (dlrJoin i (false, r)) = 0
  · rw [if_pos hS]
  · rw [if_neg hS, zero_div]

end ZeroSeat

/-! ## Kills: no specification beyond the shadow -/

section Kills

/-- **Kill (candidate form): the shadow does not determine a
specification on the infinite configuration space.** Both
the constant-`0` candidate and the indicator of the
all-`true` configuration agree with the `zeroFamily` shadow
value `0` at the shadow's support point (the all-`false`
configuration, the previous pin's identified limit), yet the
two candidates are different functions on `ι → Bool`. So no
function on the whole infinite configuration space is
recovered, claimed, or named by the shadow. -/
theorem kill_no_spec_beyond_shadow {ι : Type*} [Nonempty ι] :
    ∃ specA specB : (ι → Bool) → ℝ,
      specA (fun _ => false) = 0 ∧ specB (fun _ => false) = 0
        ∧ specA (fun _ => true) = 0 ∧ specB (fun _ => true) = 1
        ∧ specA ≠ specB := by
  classical
  refine ⟨fun _ => 0,
    fun σ => if σ = (fun _ => true) then 1 else 0, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · have hne : (fun _ : ι => false) ≠ (fun _ => true) := by
      intro hcon
      obtain ⟨i0⟩ := ‹Nonempty ι›
      have happ := congrFun hcon i0
      exact (by decide : ¬ (false : Bool) = true) happ
    show (if (fun _ : ι => false) = (fun _ => true) then (1 : ℝ)
      else 0) = 0
    rw [if_neg hne]
  · rfl
  · show (if (fun _ : ι => true) = (fun _ => true) then (1 : ℝ)
      else 0) = 1
    rw [if_pos rfl]
  · intro hcon
    have happ := congrFun hcon (fun _ : ι => true)
    have happ' : (0 : ℝ)
        = (if (fun _ : ι => true) = (fun _ => true) then (1 : ℝ)
            else 0) := happ
    rw [if_pos rfl] at happ'
    exact one_ne_zero happ'.symm

/-- **Kill (support form, on `Fin 2`): off the support the
shadow does not recover the specification.** For
`zeroFamily` on `Fin 2`, zero couplings, zero field, at site
`0` with rest `r ≡ true` (the other site `true`): the rest
mass is `0`, the limit conditional shadow is `0` by its
recorded convention, and the finite specification value is
`1 / 2`. Hence `shadow ≠ specification` there, and any
reading of the shadow as a specification on such rests is
killed. -/
theorem zeroFamily_shadow_ne_spec_fin2 :
    let V : Finset (Fin 2) := Finset.univ
    let i : ↥V := ⟨0, by decide⟩
    let r : {j // j ≠ i} → Bool := fun _ => true
    zeroFamily.μ V (dlrJoin i (true, r))
        + zeroFamily.μ V (dlrJoin i (false, r)) = 0
      ∧ limitCondShadow zeroFamily V i r = 0
      ∧ dlrCondProb (volJ 0 V) (volh 0 V) i r = 1 / 2
      ∧ limitCondShadow zeroFamily V i r
          ≠ dlrCondProb (volJ 0 V) (volh 0 V) i r := by
  intro V i r
  haveI : Nonempty ↥V := ⟨i⟩
  have hmass : ∀ b : Bool,
      zeroFamily.μ V (dlrJoin i (b, r)) = 0 := by
    intro b
    have hne : dlrJoin i (b, r) ≠ (fun _ : ↥V => false) := by
      intro hcon
      have hj : (⟨1, by decide⟩ : ↥V) ≠ i := by decide
      have happ := congrFun hcon ⟨1, by decide⟩
      rw [dlrJoin_ne i b r hj] at happ
      have hr : r ⟨(⟨1, by decide⟩ : ↥V), hj⟩ = true := rfl
      rw [hr] at happ
      exact (by decide : ¬ (true : Bool) = false) happ
    show fvDirac (fun _ : ↥V => false) (dlrJoin i (b, r)) = 0
    unfold fvDirac
    rw [if_neg hne]
  have hS : zeroFamily.μ V (dlrJoin i (true, r))
      + zeroFamily.μ V (dlrJoin i (false, r)) = 0 := by
    rw [hmass true, hmass false, add_zero]
  have hshadow : limitCondShadow zeroFamily V i r = 0 :=
    limitCondShadow_zeroFamily V i r
  have hspec : dlrCondProb (volJ 0 V) (volh 0 V) i r = 1 / 2 := by
    have hfield : dlrField (volJ 0 V) (volh 0 V) i r = 0 := by
      unfold dlrField volJ volh
      simp
    unfold dlrCondProb
    rw [hfield, Real.tanh_zero]
    norm_num
  exact ⟨hS, hshadow, hspec, by rw [hshadow, hspec]; norm_num⟩

/-- **Kill: `fvBad` has no limit equation shadow.** The bad
two-site family admits no projective limit at all (previous
pin), so there is no limit measure whose cylinders could
carry a conditional shadow for it. Per-volume laws and
per-volume tightness do not buy a shadow; consistency is
the load-bearing hypothesis. -/
theorem fvBad_no_limitEquationShadow :
    ¬ ∃ μlim : Measure (∀ i : Fin 2, Bool),
        IsProjectiveLimit (α := fun _ : Fin 2 => Bool) μlim
          (fun V : Finset (Fin 2) => boolMeasure (fvBad V)) :=
  fvBad_no_projectiveLimit

end Kills

end ThetLogos
