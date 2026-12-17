import ThetLogos.UniformGapDoeblinSeatPin

/-!
# ThetLogos.LatticeKernelMinorizationSeatPin

A **concrete** finite lattice heat-bath (Glauber) kernel and an
explicit Doeblin minorization bound for it, with the coupling and
volume dependence on the face. This discharges, for one concrete
interacting kernel, the hypothesis that
`UniformGapDoeblinSeatPin` assumes: there a minorization constant
`ε` is hypothesised (and, for uniformity in volume, hypothesised
shared by a whole family). Here `ε` is derived from the lattice
data — and it **decays with the volume**, so this route does not
produce the uniform-in-volume constant that module needs. That
decay is proved, not just named.

**Seat.** A finite lattice `Λ` (any finite site type), bond set
`E : Finset (Λ × Λ)`, coupling `J`, field `h`, inverse temperature
`β ≥ 0`. Configurations are `σ : Λ → Bool` (spin `±1`), Ising
energy
`H σ = -J * ∑ e ∈ E, s (σ e.1) * s (σ e.2) - h * ∑ i, s (σ i)`,
Gibbs weight `exp (-(β * H σ))`, i.e. the predecessor Gibbs law
at `S = 0`, `V = H`, `g = β`. The single-site heat-bath kernel at
site `i` resamples `σ i` from its exact conditional Gibbs law
given the other sites and leaves the other sites fixed. The
**sweep kernel** is the composition of the single-site kernels
over a list of sites; the full sweep runs over every site once.

**Proved here (finite lattice only):**

* Each single-site kernel is stochastic and Gibbs-stationary;
  hence so is every sweep (kernel composition preserves both).
* Single-site conditional lower bound: resampling site `i` to any
  prescribed spin has probability at least
  `δ = 1 / (1 + exp (2 * β * (|J| * |E| + |h|)))`,
  from the single-site energy-oscillation bound
  `|H (σ[i:=b]) - H (σ[i:=b'])| ≤ 2 * (|J| * |E| + |h|)`.
  (Crude: `|E|` in place of the degree of `i`.)
* Full-sweep pointwise bound `δ ^ |Λ| ≤ P ω y` for all `ω, y`:
  follow the one path that installs `y` site by site.
* Gibbs-law bound `π y ≤ exp (2 * β * B) / 2 ^ |Λ|` with
  `B = |J| * |E| + |h| * |Λ| ≥ |H|`, hence the minorization
  `ε * π y ≤ P ω y` at the explicit constant
  `ε = (2 * δ) ^ |Λ| * exp (-(2 * β * B))`.
  So the full sweep inhabits `DoeblinMinorizationSeat` at this
  `ε`, and inherits the predecessor's gap seat and exponential
  clustering at rate `ε` — for this one finite volume.

**Kills (proved, not just named):**

* One Glauber step does **not** minorize: if some site `j ≠ i`
  exists, the single-site kernel at `i` puts mass `0` on
  configurations differing from `ω` at `j`, while `π y > 0`, so no
  `ε > 0` minorizes it. The full sweep is necessary.
* The derived `ε` decays with volume: `ε ≤ exp (-(2 * β * B))`
  and `ε ≤ (2 * δ) ^ |Λ|`, and `δ ^ |Λ| ≤ (1/2) ^ |Λ|`. For the
  all-pairs bond family on `Fin n` with `β > 0`, `J ≠ 0`, the
  bound `ε` gets below every prescribed `ε₀ > 0` at large `n`:
  no uniform-in-volume minorization comes out of this bound.
  This kills the *bound* as a uniformity route; it does not prove
  the sweep's optimal minorization constant decays (the bound is
  lossy, e.g. at `β = 0` the sweep resamples `π` exactly while
  `δ ^ |Λ| = (1/2) ^ |Λ|`).

**Duplication check.** `UniformGapDoeblinSeatPin` assumes
minorization and proves contraction/clustering from it; its only
inhabitant is the abstract mixture kernel. `DoeblinGap` is the
lattice gauge transfer form/spectrum with a decaying modulus; it
has no Ising heat-bath kernel, no Gibbs minorization, and no
clustering corollary. The joint here — concrete interacting
lattice kernel, explicit `ε(β, J, h, |E|, |Λ|)`, seat inhabited,
decay kill — is new.

**Frontier / not claimed:** a uniform-in-volume `ε > 0` for this
or any interacting kernel; sharpness of `ε`; Dobrushin /
spectral-independence / log-Sobolev routes; infinite-volume or
thermodynamic limit; continuum limit or a continuum mass gap;
Yang–Mills; Clay. Finite lattice, finite sweep, explicit decaying
`ε` — that is the whole face. In particular this is **not** a
continuum mass gap.

**Grade: NO CLAIM · dials 1/4, move 0.**
-/

namespace ThetLogos

/-! ## Kernel composition (generic finite seat) -/

section KernelComp

variable {Ω : Type*} [Fintype Ω]

/-- Composition of Markov kernels: first `P`, then `K`. -/
def kernelComp (P K : Ω → Ω → ℝ) (ω y : Ω) : ℝ :=
  ∑ z, P ω z * K z y

theorem kernelComp_apply (P K : Ω → Ω → ℝ) (ω y : Ω) :
    kernelComp P K ω y = ∑ z, P ω z * K z y := rfl

theorem kernelComp_nonneg {P K : Ω → Ω → ℝ}
    (hP : ∀ ω z, 0 ≤ P ω z) (hK : ∀ z y, 0 ≤ K z y) (ω y : Ω) :
    0 ≤ kernelComp P K ω y :=
  Finset.sum_nonneg fun z _ => mul_nonneg (hP ω z) (hK z y)

theorem kernelComp_row_sum {P K : Ω → Ω → ℝ}
    (hP : ∀ ω, ∑ z, P ω z = 1) (hK : ∀ z, ∑ y, K z y = 1)
    (ω : Ω) :
    ∑ y, kernelComp P K ω y = 1 := by
  simp only [kernelComp_apply]
  rw [Finset.sum_comm]
  calc ∑ z, ∑ y, P ω z * K z y
      = ∑ z, P ω z := by
        apply Finset.sum_congr rfl
        intro z _
        rw [← Finset.mul_sum, hK z, mul_one]
    _ = 1 := hP ω

variable [Nonempty Ω] (S V : Ω → ℝ) (g : ℝ)

omit [Nonempty Ω] in
/-- Composition of Gibbs-stationary kernels is Gibbs-stationary. -/
theorem kernelComp_stationary {P K : Ω → Ω → ℝ}
    (hP : ∀ z, ∑ ω, fvGibbsProb S V g ω * P ω z
      = fvGibbsProb S V g z)
    (hK : ∀ y, ∑ z, fvGibbsProb S V g z * K z y
      = fvGibbsProb S V g y)
    (y : Ω) :
    ∑ ω, fvGibbsProb S V g ω * kernelComp P K ω y
      = fvGibbsProb S V g y := by
  calc ∑ ω, fvGibbsProb S V g ω * kernelComp P K ω y
      = ∑ ω, ∑ z, fvGibbsProb S V g ω * (P ω z * K z y) := by
        apply Finset.sum_congr rfl
        intro ω _
        rw [kernelComp_apply, Finset.mul_sum]
    _ = ∑ z, ∑ ω, fvGibbsProb S V g ω * (P ω z * K z y) :=
        Finset.sum_comm
    _ = ∑ z, fvGibbsProb S V g z * K z y := by
        apply Finset.sum_congr rfl
        intro z _
        have hfact : (∑ ω, fvGibbsProb S V g ω * (P ω z * K z y))
            = (∑ ω, fvGibbsProb S V g ω * P ω z) * K z y := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro ω _
          ring
        rw [hfact, hP z]
    _ = fvGibbsProb S V g y := hK y

omit [Nonempty Ω] in
/-- Path lower bound for a composition: one intermediate
configuration `z` already contributes `a * b`. -/
theorem kernelComp_lower_path {P K : Ω → Ω → ℝ} {a b : ℝ}
    (hP : ∀ ω z, 0 ≤ P ω z) (hK : ∀ z y, 0 ≤ K z y)
    (ω z y : Ω) (ha : a ≤ P ω z) (hb : b ≤ K z y)
    (hb0 : 0 ≤ b) :
    a * b ≤ kernelComp P K ω y := by
  apply le_trans _ (Finset.single_le_sum
    (fun z' _ => mul_nonneg (hP ω z') (hK z' y))
    (Finset.mem_univ z))
  exact mul_le_mul ha hb hb0 (hP ω z)

variable [DecidableEq Ω]

omit [Fintype Ω] [Nonempty Ω] in
theorem identityKernel_nonneg (ω y : Ω) :
    0 ≤ identityKernel ω y := by
  rw [identityKernel_apply]
  split_ifs <;> norm_num

omit [Nonempty Ω] in
theorem identityKernel_row_sum (ω : Ω) :
    ∑ y, identityKernel ω y = 1 := by
  simp [identityKernel_apply]

omit [Nonempty Ω] in
/-- The identity kernel is Gibbs-stationary. -/
theorem identityKernel_stationary (y : Ω) :
    ∑ ω, fvGibbsProb S V g ω * identityKernel ω y
      = fvGibbsProb S V g y := by
  rw [Finset.sum_eq_single y]
  · simp [identityKernel_apply]
  · intro ω _ hω
    have hyω : y ≠ ω := fun h => hω h.symm
    simp [identityKernel_apply, hyω]
  · simp

end KernelComp

/-! ## The Ising lattice seat -/

section IsingLattice

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
  (E : Finset (Λ × Λ)) (J h β : ℝ)

/-- Spin value of a Bool configuration entry. -/
def isingSpin (b : Bool) : ℝ := if b then 1 else -1

theorem isingSpin_abs (b : Bool) : |isingSpin b| = 1 := by
  cases b <;> simp [isingSpin]

theorem isingSpin_mul_abs (a b : Bool) :
    |isingSpin a * isingSpin b| = 1 := by
  rw [abs_mul, isingSpin_abs, isingSpin_abs, mul_one]

/-- Ising energy: bond coupling `J`, field `h`. -/
def isingEnergy (σ : Λ → Bool) : ℝ :=
  -J * ∑ e ∈ E, isingSpin (σ e.1) * isingSpin (σ e.2)
    - h * ∑ i, isingSpin (σ i)

/-- Global energy bound `B = |J| * |E| + |h| * |Λ|`. -/
def isingEnergyBound (Λ : Type*) [Fintype Λ]
    (E : Finset (Λ × Λ)) (J h : ℝ) : ℝ :=
  |J| * E.card + |h| * Fintype.card Λ

omit [DecidableEq Λ] in
theorem isingEnergyBound_nonneg :
    0 ≤ isingEnergyBound Λ E J h := by
  unfold isingEnergyBound
  positivity

omit [DecidableEq Λ] in
/-- `|H σ| ≤ B` for every configuration. -/
theorem isingEnergy_abs_le (σ : Λ → Bool) :
    |isingEnergy E J h σ| ≤ isingEnergyBound Λ E J h := by
  have hbond : |∑ e ∈ E, isingSpin (σ e.1) * isingSpin (σ e.2)|
      ≤ E.card := by
    calc |∑ e ∈ E, isingSpin (σ e.1) * isingSpin (σ e.2)|
        ≤ ∑ e ∈ E, |isingSpin (σ e.1) * isingSpin (σ e.2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _e ∈ E, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro e _
          exact isingSpin_mul_abs _ _
      _ = E.card := by simp
  have hfield : |∑ i, isingSpin (σ i)| ≤ Fintype.card Λ := by
    calc |∑ i, isingSpin (σ i)|
        ≤ ∑ i, |isingSpin (σ i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _i : Λ, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro i _
          exact isingSpin_abs _
      _ = Fintype.card Λ := by simp
  have htri : |isingEnergy E J h σ|
      ≤ |J| * |∑ e ∈ E, isingSpin (σ e.1) * isingSpin (σ e.2)|
        + |h| * |∑ i, isingSpin (σ i)| := by
    unfold isingEnergy
    calc |-J * _ - h * _|
        ≤ |-J * ∑ e ∈ E, isingSpin (σ e.1) * isingSpin (σ e.2)|
          + |h * ∑ i, isingSpin (σ i)| := abs_sub _ _
      _ = |J| * |∑ e ∈ E, isingSpin (σ e.1) * isingSpin (σ e.2)|
          + |h| * |∑ i, isingSpin (σ i)| := by
          rw [abs_mul, abs_mul, abs_neg]
  unfold isingEnergyBound
  exact le_trans htri (add_le_add
    (mul_le_mul_of_nonneg_left hbond (abs_nonneg J))
    (mul_le_mul_of_nonneg_left hfield (abs_nonneg h)))

/-- **Single-site energy oscillation.** Configurations agreeing
off site `i` have energies within `2 * (|J| * |E| + |h|)`: only
bonds touching `i` and the field term at `i` can move. Crude in
`|E|` (degree of `i` would be sharper). -/
theorem isingEnergy_diff_le_of_agree_off (i : Λ)
    {σ τ : Λ → Bool} (hagree : ∀ j, j ≠ i → σ j = τ j) :
    |isingEnergy E J h σ - isingEnergy E J h τ|
      ≤ 2 * (|J| * E.card + |h|) := by
  have hbond : |∑ e ∈ E, (isingSpin (σ e.1) * isingSpin (σ e.2)
        - isingSpin (τ e.1) * isingSpin (τ e.2))|
      ≤ 2 * E.card := by
    calc |∑ e ∈ E, (isingSpin (σ e.1) * isingSpin (σ e.2)
          - isingSpin (τ e.1) * isingSpin (τ e.2))|
        ≤ ∑ e ∈ E, |isingSpin (σ e.1) * isingSpin (σ e.2)
            - isingSpin (τ e.1) * isingSpin (τ e.2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e ∈ E, (2 : ℝ) := by
          apply Finset.sum_le_sum
          intro e _
          by_cases he : e.1 = i ∨ e.2 = i
          · calc |isingSpin (σ e.1) * isingSpin (σ e.2)
                  - isingSpin (τ e.1) * isingSpin (τ e.2)|
                ≤ |isingSpin (σ e.1) * isingSpin (σ e.2)|
                  + |isingSpin (τ e.1) * isingSpin (τ e.2)| :=
                  abs_sub _ _
              _ = 2 := by
                  rw [isingSpin_mul_abs, isingSpin_mul_abs]
                  norm_num
          · push Not at he
            rw [hagree e.1 he.1, hagree e.2 he.2]
            simp
      _ = 2 * E.card := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  have hfield : |∑ j, (isingSpin (σ j) - isingSpin (τ j))| ≤ 2 := by
    calc |∑ j, (isingSpin (σ j) - isingSpin (τ j))|
        ≤ ∑ j, |isingSpin (σ j) - isingSpin (τ j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (if j = i then (2 : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro j _
          by_cases hj : j = i
          · rw [ite_eq_left hj]
            calc |isingSpin (σ j) - isingSpin (τ j)|
                ≤ |isingSpin (σ j)| + |isingSpin (τ j)| :=
                  abs_sub _ _
              _ = 2 := by
                  rw [isingSpin_abs, isingSpin_abs]
                  norm_num
          · rw [ite_eq_right hj, hagree j hj]
            simp
      _ = 2 := by simp
  have htri : |isingEnergy E J h σ - isingEnergy E J h τ|
      ≤ |J| * |∑ e ∈ E, (isingSpin (σ e.1) * isingSpin (σ e.2)
            - isingSpin (τ e.1) * isingSpin (τ e.2))|
        + |h| * |∑ j, (isingSpin (σ j) - isingSpin (τ j))| := by
    have heq : isingEnergy E J h σ - isingEnergy E J h τ
        = -(J * ∑ e ∈ E, (isingSpin (σ e.1) * isingSpin (σ e.2)
              - isingSpin (τ e.1) * isingSpin (τ e.2))
            + h * ∑ j, (isingSpin (σ j) - isingSpin (τ j))) := by
      unfold isingEnergy
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      ring
    rw [heq, abs_neg]
    calc |J * _ + h * _|
        ≤ |J * ∑ e ∈ E, (isingSpin (σ e.1) * isingSpin (σ e.2)
              - isingSpin (τ e.1) * isingSpin (τ e.2))|
          + |h * ∑ j, (isingSpin (σ j) - isingSpin (τ j))| :=
            abs_add_le _ _
      _ = |J| * |∑ e ∈ E, (isingSpin (σ e.1) * isingSpin (σ e.2)
              - isingSpin (τ e.1) * isingSpin (τ e.2))|
          + |h| * |∑ j, (isingSpin (σ j) - isingSpin (τ j))| := by
            rw [abs_mul, abs_mul]
  calc |isingEnergy E J h σ - isingEnergy E J h τ|
      ≤ |J| * (2 * E.card) + |h| * 2 :=
        le_trans htri (add_le_add
          (mul_le_mul_of_nonneg_left hbond (abs_nonneg J))
          (mul_le_mul_of_nonneg_left hfield (abs_nonneg h)))
    _ = 2 * (|J| * E.card + |h|) := by ring

/-- Gibbs weight `exp (-(β * H σ))`, as the predecessor weight at
`S = 0`, `V = H`, `g = β`. -/
noncomputable def isingWeight (σ : Λ → Bool) : ℝ :=
  interactingScalarFVWeight (fun _ => 0) (isingEnergy E J h) β σ

omit [DecidableEq Λ] in
theorem isingWeight_eq (σ : Λ → Bool) :
    isingWeight E J h β σ
      = Real.exp (-(β * isingEnergy E J h σ)) := by
  unfold isingWeight interactingScalarFVWeight
  congr 1
  ring

omit [DecidableEq Λ] in
theorem isingWeight_pos (σ : Λ → Bool) :
    0 < isingWeight E J h β σ := by
  rw [isingWeight_eq]
  exact Real.exp_pos _

omit [DecidableEq Λ] in
theorem isingWeight_le_exp_bound (hβ : 0 ≤ β) (σ : Λ → Bool) :
    isingWeight E J h β σ
      ≤ Real.exp (β * isingEnergyBound Λ E J h) := by
  rw [isingWeight_eq]
  apply Real.exp_le_exp.mpr
  have hH := isingEnergy_abs_le E J h σ
  have h1 : β * (-isingEnergy E J h σ)
      ≤ β * isingEnergyBound Λ E J h :=
    mul_le_mul_of_nonneg_left
      (by linarith [neg_le_of_abs_le hH]) hβ
  linarith

omit [DecidableEq Λ] in
theorem exp_neg_bound_le_isingWeight (hβ : 0 ≤ β)
    (σ : Λ → Bool) :
    Real.exp (-(β * isingEnergyBound Λ E J h))
      ≤ isingWeight E J h β σ := by
  rw [isingWeight_eq]
  apply Real.exp_le_exp.mpr
  have hH := isingEnergy_abs_le E J h σ
  have h1 : β * isingEnergy E J h σ
      ≤ β * isingEnergyBound Λ E J h :=
    mul_le_mul_of_nonneg_left (le_of_abs_le hH) hβ
  linarith

/-! ## The single-site conditional bound `δ` -/

/-- Single-site resampling lower bound
`δ = 1 / (1 + exp (2 * β * (|J| * |E| + |h|)))`: explicit in
coupling `β, J, h` and bond count `|E|`. -/
noncomputable def isingSiteDelta (E : Finset (Λ × Λ))
    (J h β : ℝ) : ℝ :=
  1 / (1 + Real.exp (2 * β * (|J| * E.card + |h|)))

omit [Fintype Λ] [DecidableEq Λ] in
theorem isingSiteDelta_pos : 0 < isingSiteDelta E J h β := by
  unfold isingSiteDelta
  positivity

omit [Fintype Λ] [DecidableEq Λ] in
theorem isingSiteDelta_le_half (hβ : 0 ≤ β) :
    isingSiteDelta E J h β ≤ 1 / 2 := by
  have hx : 0 ≤ 2 * β * (|J| * E.card + |h|) := by positivity
  have hexp : (1 : ℝ)
      ≤ Real.exp (2 * β * (|J| * E.card + |h|)) := by
    calc (1 : ℝ) = Real.exp 0 := (Real.exp_zero).symm
      _ ≤ Real.exp (2 * β * (|J| * E.card + |h|)) :=
          Real.exp_le_exp.mpr hx
  unfold isingSiteDelta
  calc 1 / (1 + Real.exp (2 * β * (|J| * E.card + |h|)))
      ≤ 1 / (1 + 1) :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
    _ = 1 / 2 := by norm_num

omit [Fintype Λ] [DecidableEq Λ] in
theorem two_mul_isingSiteDelta_le_one (hβ : 0 ≤ β) :
    2 * isingSiteDelta E J h β ≤ 1 := by
  have := isingSiteDelta_le_half E J h β hβ
  linarith

/-- **Conditional bound:** the heat-bath probability of installing
spin `b` at site `i`, given the rest of `ω`, is at least `δ`. -/
theorem isingSiteDelta_le_conditional (hβ : 0 ≤ β)
    (ω : Λ → Bool) (i : Λ) (b : Bool) :
    isingSiteDelta E J h β
      ≤ isingWeight E J h β (Function.update ω i b)
        / (isingWeight E J h β (Function.update ω i true)
          + isingWeight E J h β (Function.update ω i false)) := by
  set wb := isingWeight E J h β (Function.update ω i b) with hwb
  set walt := isingWeight E J h β (Function.update ω i (!b))
    with hwalt
  have hwb_pos : 0 < wb := isingWeight_pos E J h β _
  have hwalt_pos : 0 < walt := isingWeight_pos E J h β _
  have hden : isingWeight E J h β (Function.update ω i true)
        + isingWeight E J h β (Function.update ω i false)
      = wb + walt := by
    cases b <;> simp [hwb, hwalt, add_comm]
  rw [hden]
  have hagree : ∀ j, j ≠ i →
      Function.update ω i b j = Function.update ω i (!b) j := by
    intro j hj
    rw [Function.update_of_ne hj, Function.update_of_ne hj]
  have hdiff := isingEnergy_diff_le_of_agree_off E J h i hagree
  have hkey : walt
      ≤ wb * Real.exp (2 * β * (|J| * E.card + |h|)) := by
    have hexp_eq : walt = wb * Real.exp
        (β * (isingEnergy E J h (Function.update ω i b)
          - isingEnergy E J h (Function.update ω i (!b)))) := by
      rw [hwalt, hwb, isingWeight_eq, isingWeight_eq,
        ← Real.exp_add]
      congr 1
      ring
    rw [hexp_eq]
    apply mul_le_mul_of_nonneg_left _ hwb_pos.le
    apply Real.exp_le_exp.mpr
    calc β * (isingEnergy E J h (Function.update ω i b)
          - isingEnergy E J h (Function.update ω i (!b)))
        ≤ β * (2 * (|J| * E.card + |h|)) :=
          mul_le_mul_of_nonneg_left
            (le_trans (le_abs_self _) hdiff) hβ
      _ = 2 * β * (|J| * E.card + |h|) := by ring
  unfold isingSiteDelta
  rw [div_le_iff₀ (by positivity :
    (0 : ℝ) < 1 + Real.exp (2 * β * (|J| * E.card + |h|)))]
  rw [div_mul_eq_mul_div,
    le_div_iff₀ (add_pos hwb_pos hwalt_pos)]
  have hexpand : wb * (1 + Real.exp (2 * β * (|J| * E.card + |h|)))
      = wb + wb * Real.exp (2 * β * (|J| * E.card + |h|)) := by
    ring
  rw [hexpand]
  linarith

/-! ## Single-site heat-bath kernel -/

/-- Heat-bath (Glauber) kernel at site `i`: resample `σ i` from
its conditional Gibbs law given the other sites, fix the rest. -/
noncomputable def heatBathSiteKernel (i : Λ) :
    (Λ → Bool) → (Λ → Bool) → ℝ :=
  fun ω y =>
    if ∀ j, j ≠ i → y j = ω j then
      isingWeight E J h β y
        / (isingWeight E J h β (Function.update ω i true)
          + isingWeight E J h β (Function.update ω i false))
    else 0

theorem heatBathSiteKernel_apply (i : Λ) (ω y : Λ → Bool) :
    heatBathSiteKernel E J h β i ω y
      = if ∀ j, j ≠ i → y j = ω j then
          isingWeight E J h β y
            / (isingWeight E J h β (Function.update ω i true)
              + isingWeight E J h β (Function.update ω i false))
        else 0 := rfl

theorem heatBathSiteKernel_nonneg (i : Λ) (ω y : Λ → Bool) :
    0 ≤ heatBathSiteKernel E J h β i ω y := by
  rw [heatBathSiteKernel_apply]
  split_ifs
  · exact div_nonneg (isingWeight_pos E J h β y).le
      (add_pos (isingWeight_pos E J h β _)
        (isingWeight_pos E J h β _)).le
  · exact le_refl 0

/-- A single-site step cannot change another site. -/
theorem heatBathSiteKernel_eq_zero_of_disagree (i j : Λ)
    (hj : j ≠ i) {ω y : Λ → Bool} (hne : y j ≠ ω j) :
    heatBathSiteKernel E J h β i ω y = 0 := by
  rw [heatBathSiteKernel_apply,
    ite_eq_right (fun hall => hne (hall j hj))]

/-- Installing a prescribed spin at the updated site has
probability at least `δ`. -/
theorem isingSiteDelta_le_heatBathSiteKernel (hβ : 0 ≤ β)
    (ω : Λ → Bool) (i : Λ) (b : Bool) :
    isingSiteDelta E J h β
      ≤ heatBathSiteKernel E J h β i ω (Function.update ω i b) := by
  rw [heatBathSiteKernel_apply,
    ite_eq_left (fun j hj => Function.update_of_ne hj b ω)]
  exact isingSiteDelta_le_conditional E J h β hβ ω i b

omit [Fintype Λ] in
/-- Configurations agreeing off `i` are determined by the spin
at `i`. -/
theorem eq_update_of_agree_off {i : Λ} {ω y : Λ → Bool}
    (hagree : ∀ j, j ≠ i → y j = ω j) :
    y = Function.update ω i (y i) := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
  · rw [Function.update_of_ne hj]
    exact hagree j hj

theorem heatBathSiteKernel_row_sum (i : Λ) (ω : Λ → Bool) :
    ∑ y, heatBathSiteKernel E J h β i ω y = 1 := by
  have hD : (0 : ℝ) < isingWeight E J h β (Function.update ω i true)
      + isingWeight E J h β (Function.update ω i false) :=
    add_pos (isingWeight_pos E J h β _) (isingWeight_pos E J h β _)
  have hpoint : ∀ y : Λ → Bool,
      heatBathSiteKernel E J h β i ω y
        = (if y = Function.update ω i true then
              isingWeight E J h β (Function.update ω i true)
                / (isingWeight E J h β (Function.update ω i true)
                  + isingWeight E J h β
                      (Function.update ω i false))
            else 0)
          + (if y = Function.update ω i false then
              isingWeight E J h β (Function.update ω i false)
                / (isingWeight E J h β (Function.update ω i true)
                  + isingWeight E J h β
                      (Function.update ω i false))
            else 0) := by
    intro y
    by_cases hy : ∀ j, j ≠ i → y j = ω j
    · have hyupd : y = Function.update ω i (y i) :=
        eq_update_of_agree_off hy
      cases hyi : y i with
      | false =>
        have hyeq : y = Function.update ω i false := by
          rw [hyupd, hyi]
        have hyne : y ≠ Function.update ω i true := by
          intro heq
          have hAt := congrFun heq i
          rw [Function.update_self, hyi] at hAt
          exact absurd hAt (by decide)
        rw [heatBathSiteKernel_apply, ite_eq_left hy,
          ite_eq_right hyne, ite_eq_left hyeq, hyeq]
        simp
      | true =>
        have hyeq : y = Function.update ω i true := by
          rw [hyupd, hyi]
        have hyne : y ≠ Function.update ω i false := by
          intro heq
          have hAt := congrFun heq i
          rw [Function.update_self, hyi] at hAt
          exact absurd hAt (by decide)
        rw [heatBathSiteKernel_apply, ite_eq_left hy,
          ite_eq_left hyeq, ite_eq_right hyne, hyeq]
        simp
    · push Not at hy
      obtain ⟨j, hj, hne⟩ := hy
      have hyne : ∀ b : Bool, y ≠ Function.update ω i b := by
        intro b heq
        apply hne
        rw [heq]
        exact Function.update_of_ne hj b ω
      rw [heatBathSiteKernel_apply, ite_eq_right (fun hall =>
        hne (hall j hj)), ite_eq_right (hyne true), ite_eq_right (hyne false)]
      simp
  rw [Finset.sum_congr rfl (fun y _ => hpoint y),
    Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← add_div, div_self hD.ne']

/-- The single-site heat-bath kernel is Gibbs-stationary. -/
theorem heatBathSiteKernel_stationary (i : Λ) (y : Λ → Bool) :
    ∑ ω, fvGibbsProb (fun _ => 0) (isingEnergy E J h) β ω
        * heatBathSiteKernel E J h β i ω y
      = fvGibbsProb (fun _ => 0) (isingEnergy E J h) β y := by
  set Z := interactingScalarFVPartition (fun _ => 0)
    (isingEnergy E J h) β with hZdef
  have hZ : 0 < Z :=
    interactingScalarFVPartition_pos _ _ _
  have hD : (0 : ℝ) < isingWeight E J h β (Function.update y i true)
      + isingWeight E J h β (Function.update y i false) :=
    add_pos (isingWeight_pos E J h β _) (isingWeight_pos E J h β _)
  have hpoint : ∀ ω : Λ → Bool,
      fvGibbsProb (fun _ => 0) (isingEnergy E J h) β ω
          * heatBathSiteKernel E J h β i ω y
        = (if ω = Function.update y i true then
              (isingWeight E J h β (Function.update y i true) / Z)
                * (isingWeight E J h β y
                  / (isingWeight E J h β (Function.update y i true)
                    + isingWeight E J h β
                        (Function.update y i false)))
            else 0)
          + (if ω = Function.update y i false then
              (isingWeight E J h β (Function.update y i false) / Z)
                * (isingWeight E J h β y
                  / (isingWeight E J h β (Function.update y i true)
                    + isingWeight E J h β
                        (Function.update y i false)))
            else 0) := by
    intro ω
    by_cases hy : ∀ j, j ≠ i → y j = ω j
    · have hωupd : ω = Function.update y i (ω i) :=
        eq_update_of_agree_off (fun j hj => (hy j hj).symm)
      have hDω : isingWeight E J h β (Function.update ω i true)
            + isingWeight E J h β (Function.update ω i false)
          = isingWeight E J h β (Function.update y i true)
            + isingWeight E J h β (Function.update y i false) := by
        rw [hωupd, Function.update_idem, Function.update_idem]
      have hπ : fvGibbsProb (fun _ => 0) (isingEnergy E J h) β ω
          = isingWeight E J h β ω / Z := rfl
      cases hωi : ω i with
      | false =>
        have hωeq : ω = Function.update y i false := by
          rw [hωupd, hωi]
        have hωne : ω ≠ Function.update y i true := by
          intro heq
          have hAt := congrFun heq i
          rw [Function.update_self, hωi] at hAt
          exact absurd hAt (by decide)
        rw [heatBathSiteKernel_apply, ite_eq_left hy, hDω, hπ,
          ite_eq_right hωne, ite_eq_left hωeq, hωeq]
        simp
      | true =>
        have hωeq : ω = Function.update y i true := by
          rw [hωupd, hωi]
        have hωne : ω ≠ Function.update y i false := by
          intro heq
          have hAt := congrFun heq i
          rw [Function.update_self, hωi] at hAt
          exact absurd hAt (by decide)
        rw [heatBathSiteKernel_apply, ite_eq_left hy, hDω, hπ,
          ite_eq_left hωeq, ite_eq_right hωne, hωeq]
        simp
    · push Not at hy
      obtain ⟨j, hj, hne⟩ := hy
      have hωne : ∀ b : Bool, ω ≠ Function.update y i b := by
        intro b heq
        apply hne
        rw [heq]
        exact (Function.update_of_ne hj b y).symm
      rw [heatBathSiteKernel_apply, ite_eq_right (fun hall =>
        hne (hall j hj)), ite_eq_right (hωne true), ite_eq_right (hωne false)]
      simp
  rw [Finset.sum_congr rfl (fun ω _ => hpoint ω),
    Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hπy : fvGibbsProb (fun _ => 0) (isingEnergy E J h) β y
      = isingWeight E J h β y / Z := rfl
  rw [hπy, ← add_mul, ← add_div]
  field_simp

/-! ## The sweep kernel -/

/-- Heat-bath sweep over a list of sites: single-site kernels
composed in list order. -/
noncomputable def heatBathSweep : List Λ →
    (Λ → Bool) → (Λ → Bool) → ℝ
  | [] => identityKernel
  | i :: L => kernelComp (heatBathSiteKernel E J h β i)
      (heatBathSweep L)

theorem heatBathSweep_nil :
    heatBathSweep E J h β ([] : List Λ) = identityKernel := rfl

theorem heatBathSweep_cons (i : Λ) (L : List Λ) :
    heatBathSweep E J h β (i :: L)
      = kernelComp (heatBathSiteKernel E J h β i)
          (heatBathSweep E J h β L) := rfl

theorem heatBathSweep_nonneg (L : List Λ) (ω y : Λ → Bool) :
    0 ≤ heatBathSweep E J h β L ω y := by
  induction L generalizing ω y with
  | nil =>
    rw [heatBathSweep_nil]
    exact identityKernel_nonneg ω y
  | cons i L ih =>
    rw [heatBathSweep_cons]
    exact kernelComp_nonneg
      (heatBathSiteKernel_nonneg E J h β i)
      (fun z y => ih z y) ω y

theorem heatBathSweep_row_sum (L : List Λ) (ω : Λ → Bool) :
    ∑ y, heatBathSweep E J h β L ω y = 1 := by
  induction L generalizing ω with
  | nil =>
    rw [heatBathSweep_nil]
    exact identityKernel_row_sum ω
  | cons i L ih =>
    rw [heatBathSweep_cons]
    exact kernelComp_row_sum
      (heatBathSiteKernel_row_sum E J h β i) ih ω

theorem heatBathSweep_stationary (L : List Λ) (y : Λ → Bool) :
    ∑ ω, fvGibbsProb (fun _ => 0) (isingEnergy E J h) β ω
        * heatBathSweep E J h β L ω y
      = fvGibbsProb (fun _ => 0) (isingEnergy E J h) β y := by
  induction L generalizing y with
  | nil =>
    rw [heatBathSweep_nil]
    exact identityKernel_stationary _ _ _ y
  | cons i L ih =>
    rw [heatBathSweep_cons]
    exact kernelComp_stationary _ _ _
      (heatBathSiteKernel_stationary E J h β i) ih y

/-- **Sweep path bound:** a sweep over a duplicate-free list `L`
installs any target `y` agreeing with `ω` off `L` with
probability at least `δ ^ L.length`. -/
theorem isingSiteDelta_pow_le_heatBathSweep (hβ : 0 ≤ β)
    (L : List Λ) (hL : L.Nodup) (ω y : Λ → Bool)
    (hagree : ∀ j, j ∉ L → y j = ω j) :
    isingSiteDelta E J h β ^ L.length
      ≤ heatBathSweep E J h β L ω y := by
  induction L generalizing ω y with
  | nil =>
    have hyω : y = ω := by
      funext j
      exact hagree j (by simp)
    subst hyω
    simp [heatBathSweep_nil, identityKernel_apply]
  | cons i L ih =>
    rw [List.nodup_cons] at hL
    obtain ⟨hiL, hL⟩ := hL
    set z := Function.update ω i (y i) with hz
    have hsite : isingSiteDelta E J h β
        ≤ heatBathSiteKernel E J h β i ω z :=
      isingSiteDelta_le_heatBathSiteKernel E J h β hβ ω i (y i)
    have hrest : isingSiteDelta E J h β ^ L.length
        ≤ heatBathSweep E J h β L z y := by
      apply ih hL
      intro j hjL
      by_cases hj : j = i
      · subst hj
        rw [hz, Function.update_self]
      · have hjcons : j ∉ i :: L := by
          simp [hj, hjL]
        rw [hz, Function.update_of_ne hj]
        exact hagree j hjcons
    rw [heatBathSweep_cons, List.length_cons, pow_succ']
    apply le_trans _ (kernelComp_lower_path
      (heatBathSiteKernel_nonneg E J h β i)
      (heatBathSweep_nonneg E J h β L) ω z y hsite hrest
      (pow_nonneg (isingSiteDelta_pos E J h β).le _))
    exact le_refl _

/-- Full sweep: every site updated once. -/
noncomputable def heatBathFullSweep (Λ : Type*) [Fintype Λ]
    [DecidableEq Λ] (E : Finset (Λ × Λ)) (J h β : ℝ) :
    (Λ → Bool) → (Λ → Bool) → ℝ :=
  heatBathSweep E J h β (Finset.univ : Finset Λ).toList

/-- **Pointwise full-sweep bound:** `δ ^ |Λ| ≤ P ω y` for all
starting and target configurations. -/
theorem isingSiteDelta_pow_card_le_heatBathFullSweep
    (hβ : 0 ≤ β) (ω y : Λ → Bool) :
    isingSiteDelta E J h β ^ Fintype.card Λ
      ≤ heatBathFullSweep Λ E J h β ω y := by
  unfold heatBathFullSweep
  have hlen : (Finset.univ : Finset Λ).toList.length
      = Fintype.card Λ := by
    rw [Finset.length_toList, Finset.card_univ]
  rw [← hlen]
  apply isingSiteDelta_pow_le_heatBathSweep E J h β hβ
    _ (Finset.nodup_toList _)
  intro j hj
  rw [Finset.mem_toList] at hj
  exact absurd (Finset.mem_univ j) hj

/-! ## Minorization at the explicit `ε` -/

/-- Gibbs-law pointwise bound
`π y ≤ exp (2 * β * B) / 2 ^ |Λ|`. -/
theorem fvGibbsProb_ising_le (hβ : 0 ≤ β) (y : Λ → Bool) :
    fvGibbsProb (fun _ => 0) (isingEnergy E J h) β y
      ≤ Real.exp (2 * β * isingEnergyBound Λ E J h)
        / 2 ^ Fintype.card Λ := by
  set B := isingEnergyBound Λ E J h with hB
  set Z := interactingScalarFVPartition (fun _ => 0)
    (isingEnergy E J h) β with hZdef
  have hZge : (2 : ℝ) ^ Fintype.card Λ
        * Real.exp (-(β * B)) ≤ Z := by
    have hcard : Fintype.card (Λ → Bool)
        = 2 ^ Fintype.card Λ := by simp
    calc (2 : ℝ) ^ Fintype.card Λ * Real.exp (-(β * B))
        = ∑ _σ : Λ → Bool, Real.exp (-(β * B)) := by
          rw [Finset.sum_const, Finset.card_univ, hcard,
            nsmul_eq_mul]
          push_cast
          ring
      _ ≤ ∑ σ : Λ → Bool, isingWeight E J h β σ := by
          apply Finset.sum_le_sum
          intro σ _
          exact exp_neg_bound_le_isingWeight E J h β hβ σ
      _ = Z := rfl
  have hπ : fvGibbsProb (fun _ => 0) (isingEnergy E J h) β y
      = isingWeight E J h β y / Z := rfl
  have hZpos : 0 < (2 : ℝ) ^ Fintype.card Λ
      * Real.exp (-(β * B)) := by positivity
  calc fvGibbsProb (fun _ => 0) (isingEnergy E J h) β y
      = isingWeight E J h β y / Z := hπ
    _ ≤ Real.exp (β * B) / Z :=
        div_le_div_of_nonneg_right
          (isingWeight_le_exp_bound E J h β hβ y)
          (lt_of_lt_of_le hZpos hZge).le
    _ ≤ Real.exp (β * B)
          / ((2 : ℝ) ^ Fintype.card Λ * Real.exp (-(β * B))) :=
        div_le_div_of_nonneg_left (Real.exp_nonneg _) hZpos hZge
    _ = Real.exp (2 * β * B) / 2 ^ Fintype.card Λ := by
        rw [Real.exp_neg]
        field_simp
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring

/-- **Explicit minorization constant**
`ε = (2 * δ) ^ |Λ| * exp (-(2 * β * B))`, with
`δ = 1 / (1 + exp (2 * β * (|J| * |E| + |h|)))` and
`B = |J| * |E| + |h| * |Λ|`. Coupling and volume dependence are
on the face. -/
noncomputable def isingMinorizationEps (Λ : Type*) [Fintype Λ]
    [DecidableEq Λ] (E : Finset (Λ × Λ)) (J h β : ℝ) : ℝ :=
  (2 * isingSiteDelta E J h β) ^ Fintype.card Λ
    * Real.exp (-(2 * β * isingEnergyBound Λ E J h))

theorem isingMinorizationEps_pos :
    0 < isingMinorizationEps Λ E J h β := by
  unfold isingMinorizationEps
  exact mul_pos (pow_pos (mul_pos (by norm_num)
    (isingSiteDelta_pos E J h β)) _) (Real.exp_pos _)

theorem isingMinorizationEps_le_one (hβ : 0 ≤ β) :
    isingMinorizationEps Λ E J h β ≤ 1 := by
  unfold isingMinorizationEps
  have hpow : (2 * isingSiteDelta E J h β) ^ Fintype.card Λ
      ≤ 1 :=
    pow_le_one₀ (mul_nonneg (by norm_num)
      (isingSiteDelta_pos E J h β).le)
      (two_mul_isingSiteDelta_le_one E J h β hβ)
  have hexp : Real.exp (-(2 * β * isingEnergyBound Λ E J h))
      ≤ 1 := by
    have hB := isingEnergyBound_nonneg (Λ := Λ) E J h
    have hle : Real.exp (-(2 * β * isingEnergyBound Λ E J h))
        ≤ Real.exp 0 :=
      Real.exp_le_exp.mpr (by
        have : 0 ≤ 2 * β * isingEnergyBound Λ E J h := by
          positivity
        linarith)
    simpa using hle
  calc (2 * isingSiteDelta E J h β) ^ Fintype.card Λ
        * Real.exp (-(2 * β * isingEnergyBound Λ E J h))
      ≤ 1 * 1 := mul_le_mul hpow hexp (Real.exp_nonneg _)
        zero_le_one
    _ = 1 := mul_one 1

/-- **Minorization:** `ε * π y ≤ P ω y` for the full sweep, at
the explicit `ε` above. -/
theorem isingMinorizationEps_mul_gibbsProb_le (hβ : 0 ≤ β)
    (ω y : Λ → Bool) :
    isingMinorizationEps Λ E J h β
        * fvGibbsProb (fun _ => 0) (isingEnergy E J h) β y
      ≤ heatBathFullSweep Λ E J h β ω y := by
  have hε0 : 0 ≤ isingMinorizationEps Λ E J h β :=
    (isingMinorizationEps_pos E J h β).le
  have hstep : isingMinorizationEps Λ E J h β
        * fvGibbsProb (fun _ => 0) (isingEnergy E J h) β y
      ≤ isingSiteDelta E J h β ^ Fintype.card Λ := by
    calc isingMinorizationEps Λ E J h β
          * fvGibbsProb (fun _ => 0) (isingEnergy E J h) β y
        ≤ isingMinorizationEps Λ E J h β
            * (Real.exp (2 * β * isingEnergyBound Λ E J h)
              / 2 ^ Fintype.card Λ) :=
          mul_le_mul_of_nonneg_left
            (fvGibbsProb_ising_le E J h β hβ y) hε0
      _ = isingSiteDelta E J h β ^ Fintype.card Λ := by
          unfold isingMinorizationEps
          rw [mul_pow, Real.exp_neg]
          have h2 : ((2 : ℝ) ^ Fintype.card Λ) ≠ 0 := by
            positivity
          have he : Real.exp
              (2 * β * isingEnergyBound Λ E J h) ≠ 0 :=
            Real.exp_ne_zero _
          field_simp
  exact le_trans hstep
    (isingSiteDelta_pow_card_le_heatBathFullSweep E J h β hβ ω y)

/-- **The concrete kernel inhabits the Doeblin seat** at the
explicit `ε(β, J, h, |E|, |Λ|)`. -/
theorem heatBathFullSweep_doeblinSeat (hβ : 0 ≤ β) :
    DoeblinMinorizationSeat (fun _ => 0) (isingEnergy E J h) β
      (heatBathFullSweep Λ E J h β)
      (isingMinorizationEps Λ E J h β) where
  eps_pos := isingMinorizationEps_pos E J h β
  eps_le_one := isingMinorizationEps_le_one E J h β hβ
  kernel_nonneg ω y :=
    heatBathSweep_nonneg E J h β _ ω y
  kernel_row_sum ω :=
    heatBathSweep_row_sum E J h β _ ω
  stationary y :=
    heatBathSweep_stationary E J h β _ y
  minorization ω y :=
    isingMinorizationEps_mul_gibbsProb_le E J h β hβ ω y

/-- Clustering corollary for this finite volume, at rate `ε`
(explicit, volume-dependent — not uniform in volume). -/
theorem heatBathFullSweep_connectedCorr_abs_le_exp (hβ : 0 ≤ β)
    (F G : (Λ → Bool) → ℝ) (C D : ℝ)
    (hF : ∀ ω, |F ω| ≤ C) (hG : ∀ ω, |G ω| ≤ D) (n : ℕ) :
    |fvConnectedCorr (fun _ => 0) (isingEnergy E J h) β
        (markovTransfer (heatBathFullSweep Λ E J h β)) F G n|
      ≤ 4 * C * D
        * Real.exp (-(isingMinorizationEps Λ E J h β * n)) :=
  doeblinSeat_connectedCorr_abs_le_exp _ _ _
    (heatBathFullSweep_doeblinSeat E J h β hβ) F G C D hF hG n

/-! ## Kills: one step does not minorize; `ε` decays in volume -/

/-- **Kill: one Glauber step has no minorization.** If some site
`j ≠ i` exists, no `ε > 0` satisfies `ε * π y ≤ P_i ω y` for all
`ω, y`: the step cannot move site `j`, but `π` charges every
configuration. The full sweep is necessary. -/
theorem heatBathSiteKernel_no_minorization {i j : Λ} (hj : j ≠ i)
    {ε : ℝ} (hε : 0 < ε) :
    ¬ ∀ ω y, ε * fvGibbsProb (fun _ => 0) (isingEnergy E J h) β y
        ≤ heatBathSiteKernel E J h β i ω y := by
  intro hmin
  set ω : Λ → Bool := fun _ => true with hω
  set y : Λ → Bool := Function.update ω j false with hy
  have hzero : heatBathSiteKernel E J h β i ω y = 0 :=
    heatBathSiteKernel_eq_zero_of_disagree E J h β i j hj (by
      rw [hy, Function.update_self, hω]
      exact Bool.false_ne_true)
  have hle := hmin ω y
  rw [hzero] at hle
  have hπ : 0 < fvGibbsProb (fun _ => 0) (isingEnergy E J h) β y :=
    fvGibbsProb_pos _ _ _ y
  have : 0 < ε * fvGibbsProb (fun _ => 0) (isingEnergy E J h) β y :=
    mul_pos hε hπ
  linarith

/-- `ε ≤ exp (-(2 * β * B))`: exponential decay in the energy
bound `B`, hence in volume at fixed coupling density. -/
theorem isingMinorizationEps_le_exp_neg_bound (hβ : 0 ≤ β) :
    isingMinorizationEps Λ E J h β
      ≤ Real.exp (-(2 * β * isingEnergyBound Λ E J h)) := by
  unfold isingMinorizationEps
  apply mul_le_of_le_one_left (Real.exp_nonneg _)
  apply pow_le_one₀
  · exact mul_nonneg (by norm_num)
      (isingSiteDelta_pos E J h β).le
  · exact two_mul_isingSiteDelta_le_one E J h β hβ

/-- `ε ≤ (2 * δ) ^ |Λ|`: per-site factor decay. -/
theorem isingMinorizationEps_le_two_delta_pow (hβ : 0 ≤ β) :
    isingMinorizationEps Λ E J h β
      ≤ (2 * isingSiteDelta E J h β) ^ Fintype.card Λ := by
  unfold isingMinorizationEps
  have hexp : Real.exp (-(2 * β * isingEnergyBound Λ E J h))
      ≤ 1 := by
    have hB := isingEnergyBound_nonneg (Λ := Λ) E J h
    have hle : Real.exp (-(2 * β * isingEnergyBound Λ E J h))
        ≤ Real.exp 0 :=
      Real.exp_le_exp.mpr (by
        have : 0 ≤ 2 * β * isingEnergyBound Λ E J h := by
          positivity
        linarith)
    simpa using hle
  calc (2 * isingSiteDelta E J h β) ^ Fintype.card Λ
        * Real.exp (-(2 * β * isingEnergyBound Λ E J h))
      ≤ (2 * isingSiteDelta E J h β) ^ Fintype.card Λ * 1 :=
        mul_le_mul_of_nonneg_left hexp (pow_nonneg (mul_nonneg (by norm_num) (isingSiteDelta_pos E J h β).le) _)
    _ = (2 * isingSiteDelta E J h β) ^ Fintype.card Λ :=
        mul_one _

omit [DecidableEq Λ] in
/-- `δ ^ |Λ| ≤ (1/2) ^ |Λ|`: the pointwise sweep bound decays
exponentially in volume at every coupling. -/
theorem isingSiteDelta_pow_card_le_half_pow (hβ : 0 ≤ β) :
    isingSiteDelta E J h β ^ Fintype.card Λ
      ≤ (1 / 2) ^ Fintype.card Λ :=
  pow_le_pow_left₀ (isingSiteDelta_pos E J h β).le
    (isingSiteDelta_le_half E J h β hβ) _

end IsingLattice

/-- **Kill: no uniform `ε` from this bound across volumes.** For
the all-pairs bond family on `Fin n` at `β > 0`, `J ≠ 0`, the
explicit bound `ε` falls below every prescribed `ε₀ > 0` for
large `n`. (A statement about this bound, not about the sweep's
optimal minorization constant.) -/
theorem isingMinorizationEps_no_uniform_bound
    {J h β : ℝ} (hβ : 0 < β) (hJ : J ≠ 0)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ n : ℕ, isingMinorizationEps (Fin n)
        (Finset.univ : Finset (Fin n × Fin n)) J h β < ε₀ := by
  set c : ℝ := 2 * β * |J| with hc
  have hc_pos : 0 < c := by
    rw [hc]
    positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (c * ε₀))
  refine ⟨m + 1, ?_⟩
  set n : ℕ := m + 1 with hn
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hBge : |J| * n
      ≤ isingEnergyBound (Fin n)
          (Finset.univ : Finset (Fin n × Fin n)) J h := by
    unfold isingEnergyBound
    have hcard : (Finset.univ : Finset (Fin n × Fin n)).card
        = n * n := by simp
    rw [hcard]
    have hnn : n ≤ n * n := Nat.le_mul_self n
    have h1 : |J| * (n : ℝ) ≤ |J| * ((n * n : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hnn)
        (abs_nonneg J)
    have h2 : (0 : ℝ) ≤ |h| * Fintype.card (Fin n) := by
      positivity
    push_cast at h1 ⊢
    linarith
  have hεle : isingMinorizationEps (Fin n)
        (Finset.univ : Finset (Fin n × Fin n)) J h β
      ≤ Real.exp (-(c * n)) := by
    apply le_trans (isingMinorizationEps_le_exp_neg_bound
      _ J h β hβ.le)
    apply Real.exp_le_exp.mpr
    have h1 : c * n ≤ 2 * β * isingEnergyBound (Fin n)
        (Finset.univ : Finset (Fin n × Fin n)) J h := by
      rw [hc]
      have h2 : 2 * β * (|J| * n)
          ≤ 2 * β * isingEnergyBound (Fin n)
              (Finset.univ : Finset (Fin n × Fin n)) J h :=
        mul_le_mul_of_nonneg_left hBge (by positivity)
      have heq : 2 * β * |J| * n = 2 * β * (|J| * n) := by ring
      rw [heq]
      exact h2
    linarith
  apply lt_of_le_of_lt hεle
  have hcn : 1 / ε₀ < c * n := by
    have hmn : 1 / (c * ε₀) < (n : ℝ) := by
      have : (m : ℝ) < (n : ℝ) := by
        rw [hn]
        push_cast
        linarith
      linarith
    have hmul : c * (1 / (c * ε₀)) < c * n :=
      mul_lt_mul_of_pos_left hmn hc_pos
    have heq : c * (1 / (c * ε₀)) = 1 / ε₀ := by
      field_simp
    rw [heq] at hmul
    exact hmul
  have hexp : 1 / ε₀ < Real.exp (c * n) :=
    lt_of_lt_of_le hcn (by
      have := Real.add_one_le_exp (c * n)
      have hcn_pos : 0 < c * n := by positivity
      linarith)
  rw [Real.exp_neg, ← one_div,
    div_lt_iff₀ (Real.exp_pos _)]
  have h1 : (1 : ℝ) < Real.exp (c * n) * ε₀ := by
    rw [← div_lt_iff₀ hε₀]
    exact hexp
  linarith [h1]

/-! ## The seat, assembled -/

section Assembled

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
  (E : Finset (Λ × Λ)) (J h β : ℝ)

/-- **Lattice kernel minorization seat, assembled:** the concrete
Ising heat-bath full sweep is Gibbs-stationary and minorized at
the explicit `ε = (2 * δ) ^ |Λ| * exp (-(2 * β * B))`, with
pointwise bound `δ ^ |Λ|`, clustering at rate `ε`, and the decay
bound `ε ≤ exp (-(2 * β * B))`. Finite lattice only; `ε` decays
in volume, so no uniform-in-volume or continuum gap is claimed. -/
theorem latticeKernelMinorizationSeat_assembled (hβ : 0 ≤ β)
    (F G : (Λ → Bool) → ℝ) (C D : ℝ)
    (hF : ∀ ω, |F ω| ≤ C) (hG : ∀ ω, |G ω| ≤ D) :
    DoeblinMinorizationSeat (fun _ => 0) (isingEnergy E J h) β
        (heatBathFullSweep Λ E J h β)
        (isingMinorizationEps Λ E J h β)
      ∧ (∀ ω y, isingSiteDelta E J h β ^ Fintype.card Λ
          ≤ heatBathFullSweep Λ E J h β ω y)
      ∧ isingMinorizationEps Λ E J h β
          ≤ Real.exp (-(2 * β * isingEnergyBound Λ E J h))
      ∧ (∀ n : ℕ,
          |fvConnectedCorr (fun _ => 0) (isingEnergy E J h) β
              (markovTransfer (heatBathFullSweep Λ E J h β))
              F G n|
            ≤ 4 * C * D
              * Real.exp
                  (-(isingMinorizationEps Λ E J h β * n))) :=
  ⟨heatBathFullSweep_doeblinSeat E J h β hβ,
    fun ω y =>
      isingSiteDelta_pow_card_le_heatBathFullSweep E J h β hβ ω y,
    isingMinorizationEps_le_exp_neg_bound E J h β hβ,
    fun n => heatBathFullSweep_connectedCorr_abs_le_exp
      E J h β hβ F G C D hF hG n⟩

end Assembled

end ThetLogos
