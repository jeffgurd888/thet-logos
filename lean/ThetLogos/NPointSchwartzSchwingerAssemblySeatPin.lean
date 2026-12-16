import ThetLogos.SchwartzOSAssemblySeatPin

/-!
# Ledger 345 — n-point Schwartz Schwinger assembly
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledger 344 named n-point Schwartz Schwinger assembly as
frontier: the OS clauses were assembled at the two-point
seat only. This brick assembles the full Gaussian (Wick)
Schwinger family over Schwartz test functions at the
countable-mode spectral seat of ledgers 338--344, fence on
its face:

* The n-point function is the Wick moment of the smeared
  two-point form, defined by head-pairing recursion: the
  head test function pairs with each other argument in
  turn, times the moment of the rest. Vacuum normalization,
  one-point vanishing, two-point exactly the smeared form,
  three-point vanishing, four-point exactly the three Wick
  pairings, and every odd moment vanishing outright.
* E0 temperedness for every n: the moment is priced by a
  factorial times a power of the two-point tempered
  constant and the seminorm masses -- a tempered
  multilinear form at every degree.
* Multilinearity in the head argument: zero, additivity
  and homogeneity, from the two-point bilinearity of
  ledger 344 through the recursion.
* E2 reflection positivity assembled at the four-point
  seat: the reflected pairing form is symmetric, and the
  reflected four-point Wick assembly
  `B(f,g)² + C(f,f)C(g,g) + C(f,g)C(g,f)` is nonnegative
  for positive-time-supported Schwartz arguments.
* E4 clustering at the four-point seat: the defect from
  factorisation `S₄ - B(f,g)B(h,i)` is priced by the cross
  pairings, and under time separation of the cross pairs
  by `2 (∏ L1 masses) (W exp(-R))²`.
* Kills at full volume: odd moments vanish -- no one- or
  three-point signal at this seat; the family is Gaussian,
  `S₄(f,f,f,f) = 3 (S₂(f,f))²`, so NOT interacting;
  Euclidean covariance is NOT bought -- the single-mode
  rotation witness of ledger 338 stands, so E1 fails;
  a constant kernel's moments factorise exactly and do
  not cluster.

FENCE ON ITS FACE: free Gaussian Wick family over real
Schwartz test functions at the countable-mode spectral
seat only. No interacting field, no OS bundle inhabited,
no represented-theory mass gap, NOT continuum
QFT/Yang--Mills/Clay. General permutation symmetry of the
moment and reflection of a Schwartz test function as a
Schwartz argument are frontier, named not claimed.
FRONTIER: profile general-position RP, interacting
continuum construction, general n-point permutation
symmetry and reflected-argument assembly.
-/
open MeasureTheory Filter Topology
open scoped SchwartzMap
namespace ThetLogos

/-! ## The Wick moment of a bilinear form, by head pairing -/

/-- Fuelled Wick moment: the head pairs with each other
argument in turn, times the moment of the rest. -/
def wickAux {α : Type*} (B : α → α → ℝ) :
    ℕ → List α → ℝ
  | 0, [] => 1
  | 0, _ :: _ => 0
  | _ + 1, [] => 1
  | n + 1, f :: L =>
      ∑ i : Fin L.length,
        B f (L.get i) * wickAux B n (L.eraseIdx i.val)

/-- The Wick moment of a list of arguments. -/
def wickMoment {α : Type*} (B : α → α → ℝ)
    (L : List α) : ℝ :=
  wickAux B L.length L

theorem wickAux_eq_of_le {α : Type*} (B : α → α → ℝ) :
    ∀ (m n : ℕ) (L : List α),
      L.length ≤ m → L.length ≤ n →
      wickAux B m L = wickAux B n L := by
  intro m
  induction m with
  | zero =>
      intro n L hm _
      cases L with
      | nil => cases n <;> rfl
      | cons f L => simp at hm
  | succ m ih =>
      intro n L hm hn
      cases L with
      | nil => cases n <;> rfl
      | cons f L =>
          cases n with
          | zero =>
              simp at hn
          | succ n =>
              simp only [wickAux]
              apply Finset.sum_congr rfl
              intro i _
              congr 1
              apply ih
              · have h1 := List.length_eraseIdx_of_lt i.isLt
                simp only [List.length_cons] at hm
                omega
              · have h1 := List.length_eraseIdx_of_lt i.isLt
                simp only [List.length_cons] at hn
                omega

theorem wickMoment_cons {α : Type*} (B : α → α → ℝ)
    (f : α) (L : List α) :
    wickMoment B (f :: L)
      = ∑ i : Fin L.length,
          B f (L.get i) * wickMoment B (L.eraseIdx i.val) := by
  unfold wickMoment
  simp only [List.length_cons, wickAux]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply wickAux_eq_of_le
  · have h1 := List.length_eraseIdx_of_lt i.isLt
    omega
  · exact le_rfl

theorem wickMoment_nil {α : Type*} (B : α → α → ℝ) :
    wickMoment B [] = 1 := rfl

theorem wickMoment_singleton {α : Type*} (B : α → α → ℝ)
    (f : α) :
    wickMoment B [f] = 0 := by
  rw [wickMoment_cons]
  simp

theorem wickMoment_pair {α : Type*} (B : α → α → ℝ)
    (f g : α) :
    wickMoment B [f, g] = B f g := by
  rw [wickMoment_cons]
  simp [wickMoment_nil]

theorem wickMoment_triple {α : Type*} (B : α → α → ℝ)
    (f g h : α) :
    wickMoment B [f, g, h] = 0 := by
  rw [wickMoment_cons]
  simp [Fin.sum_univ_two, wickMoment_singleton]

theorem wickMoment_four {α : Type*} (B : α → α → ℝ)
    (f g h i : α) :
    wickMoment B [f, g, h, i]
      = B f g * B h i + B f h * B g i
        + B f i * B g h := by
  rw [wickMoment_cons]
  simp [Fin.sum_univ_three, wickMoment_pair]

/-- Every odd Wick moment vanishes. -/
theorem wickMoment_odd {α : Type*} (B : α → α → ℝ)
    (L : List α) (hL : Odd L.length) :
    wickMoment B L = 0 := by
  have key : ∀ n : ℕ, ∀ L : List α, L.length = n →
      Odd n → wickMoment B L = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        intro L hlen hodd
        cases L with
        | nil =>
            obtain ⟨t, ht⟩ := hodd
            simp at hlen
            omega
        | cons f L =>
            rw [wickMoment_cons]
            apply Finset.sum_eq_zero
            intro i _
            have hlt : (L.eraseIdx i.val).length < n := by
              have h1 := List.length_eraseIdx_of_lt i.isLt
              simp only [List.length_cons] at hlen
              omega
            have hodd' : Odd (L.eraseIdx i.val).length := by
              have h1 := List.length_eraseIdx_of_lt i.isLt
              simp only [List.length_cons] at hlen
              obtain ⟨t, ht⟩ := hodd
              refine ⟨t - 1, ?_⟩
              have hi := i.isLt
              omega
            rw [ih _ hlt _ rfl hodd']
            simp
  exact key L.length L rfl hL

/-! ## Head multilinearity and the tempered bound, generic -/

theorem wickMoment_head_zero {α : Type*} {B : α → α → ℝ}
    {z : α} (hB : ∀ g, B z g = 0) (L : List α) :
    wickMoment B (z :: L) = 0 := by
  rw [wickMoment_cons]
  exact Finset.sum_eq_zero fun i _ => by rw [hB]; simp

theorem wickMoment_head_add {α : Type*} {B : α → α → ℝ}
    {f₁ f₂ f : α}
    (hB : ∀ g, B f g = B f₁ g + B f₂ g) (L : List α) :
    wickMoment B (f :: L)
      = wickMoment B (f₁ :: L)
        + wickMoment B (f₂ :: L) := by
  rw [wickMoment_cons, wickMoment_cons, wickMoment_cons,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hB]
  ring

theorem wickMoment_head_smul {α : Type*} {B : α → α → ℝ}
    {f₁ f : α} {c : ℝ}
    (hB : ∀ g, B f g = c * B f₁ g) (L : List α) :
    wickMoment B (f :: L)
      = c * wickMoment B (f₁ :: L) := by
  rw [wickMoment_cons, wickMoment_cons, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hB]
  ring

/-- **E0 price at every degree, generic.** If every pairing
is priced by `K ≥ 1`, the moment is priced by a factorial
times a power of `K`. -/
theorem wickMoment_abs_le {α : Type*} {B : α → α → ℝ}
    {K : ℝ} (hK : 1 ≤ K) (L : List α)
    (hB : ∀ f ∈ L, ∀ g ∈ L, |B f g| ≤ K) :
    |wickMoment B L|
      ≤ (Nat.factorial L.length : ℝ) * K ^ L.length := by
  have key : ∀ n : ℕ, ∀ L : List α, L.length = n →
      (∀ f ∈ L, ∀ g ∈ L, |B f g| ≤ K) →
      |wickMoment B L| ≤ (Nat.factorial n : ℝ) * K ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        intro L hlen hB
        cases L with
        | nil =>
            simp only [List.length_nil] at hlen
            subst hlen
            simp [wickMoment_nil]
        | cons f L =>
            cases L with
            | nil =>
                rw [wickMoment_singleton]
                simp only [abs_zero]
                positivity
            | cons g L =>
                rw [wickMoment_cons]
                have hK0 : (0 : ℝ) ≤ K := le_trans zero_le_one hK
                calc |∑ i : Fin (g :: L).length,
                        B f ((g :: L).get i)
                          * wickMoment B
                              ((g :: L).eraseIdx i.val)|
                    ≤ ∑ i : Fin (g :: L).length,
                        K * (((g :: L).eraseIdx i.val).length.factorial
                            : ℝ)
                          * K ^ ((g :: L).eraseIdx i.val).length :=
                      le_trans (Finset.abs_sum_le_sum_abs _ _)
                        (Finset.sum_le_sum fun i _ => by
                          rw [abs_mul]
                          have herase :
                              ((g :: L).eraseIdx i.val).length
                                < n := by
                            have h1 :=
                              List.length_eraseIdx_of_lt i.isLt
                            simp only [List.length_cons] at hlen h1
                            omega
                          have hih := ih _
                            herase _ rfl (fun a ha b hb =>
                              hB a (List.mem_cons_of_mem _
                                ((List.eraseIdx_sublist _ _).subset
                                  ha))
                                b (List.mem_cons_of_mem _
                                  ((List.eraseIdx_sublist _ _).subset
                                    hb)))
                          calc |B f ((g :: L).get i)|
                                * |wickMoment B
                                    ((g :: L).eraseIdx i.val)|
                              ≤ K * (((g :: L).eraseIdx
                                      i.val).length.factorial : ℝ)
                                  * K ^ ((g :: L).eraseIdx
                                      i.val).length := by
                                calc |B f ((g :: L).get i)|
                                      * |wickMoment B
                                          ((g :: L).eraseIdx i.val)|
                                    ≤ K * ((((g :: L).eraseIdx
                                            i.val).length.factorial : ℝ)
                                        * K ^ ((g :: L).eraseIdx
                                            i.val).length) :=
                                      mul_le_mul (hB f (by simp)
                                        _ (List.mem_cons_of_mem _
                                          (List.get_mem _ _))) hih
                                        (abs_nonneg _) hK0
                                  _ = K * (((g :: L).eraseIdx
                                            i.val).length.factorial : ℝ)
                                        * K ^ ((g :: L).eraseIdx
                                            i.val).length := by
                                      ring)
                  _ ≤ ((g :: L).length : ℝ)
                        * (K * ((Nat.factorial L.length : ℝ)
                            * K ^ L.length)) := by
                      have herase_len :
                          ∀ i : Fin (g :: L).length,
                            ((g :: L).eraseIdx i.val).length
                              = L.length := by
                        intro i
                        have h1 :=
                          List.length_eraseIdx_of_lt i.isLt
                        simp only [List.length_cons] at h1 ⊢
                        omega
                      simp only [herase_len]
                      rw [Finset.sum_const, Finset.card_univ,
                        Fintype.card_fin, nsmul_eq_mul]
                      apply le_of_eq
                      ring
                  _ ≤ (Nat.factorial n : ℝ) * K ^ n := by
                      have hlen2 : n = L.length + 2 := by
                        simp only [List.length_cons] at hlen
                        omega
                      subst hlen2
                      have hfact : ((L.length + 1 : ℕ) : ℝ)
                            * ((Nat.factorial L.length : ℝ))
                          ≤ (Nat.factorial (L.length + 2) : ℝ) := by
                        rw [Nat.factorial_succ,
                          Nat.factorial_succ]
                        push_cast
                        have h1 : (0 : ℝ) ≤ (Nat.factorial L.length : ℝ) := by
                          positivity
                        nlinarith [h1,
                          Nat.cast_nonneg (α := ℝ) L.length,
                          mul_nonneg
                            (Nat.cast_nonneg (α := ℝ) L.length)
                            h1,
                          mul_nonneg
                            (Nat.cast_nonneg (α := ℝ)
                              (L.length + 1)) h1]
                      have hpow : K ^ (L.length + 1)
                          ≤ K ^ (L.length + 2) :=
                        pow_le_pow_right₀ hK (by omega)
                      have hfact0 : (0 : ℝ)
                          ≤ (Nat.factorial (L.length + 2) : ℝ) := by
                        positivity
                      calc ((g :: L).length : ℝ)
                            * (K * ((Nat.factorial L.length : ℝ)
                                * K ^ L.length))
                          = ((L.length + 1 : ℕ) : ℝ)
                              * (Nat.factorial L.length : ℝ)
                              * K ^ (L.length + 1) := by
                            simp only [List.length_cons]
                            push_cast
                            ring
                        _ ≤ (Nat.factorial (L.length + 2) : ℝ)
                              * K ^ (L.length + 2) :=
                            mul_le_mul hfact hpow
                              (pow_nonneg hK0 _) hfact0
  exact key L.length L rfl hB

/-- Four-point clustering defect, generic: priced by the
cross pairings. -/
theorem wickMoment_four_defect_abs_le {α : Type*}
    (B : α → α → ℝ) (f g h i : α) :
    |wickMoment B [f, g, h, i] - B f g * B h i|
      ≤ |B f h| * |B g i| + |B f i| * |B g h| := by
  rw [wickMoment_four]
  have heq : B f g * B h i + B f h * B g i
        + B f i * B g h - B f g * B h i
      = B f h * B g i + B f i * B g h := by ring
  rw [heq]
  exact le_trans (abs_add_le _ _)
    (by rw [abs_mul, abs_mul])

/-- **Gaussian kill, generic.** The four-point self-moment
is exactly three times the squared two-point function. -/
theorem wickMoment_self_four {α : Type*} (B : α → α → ℝ)
    (f : α) :
    wickMoment B [f, f, f, f] = 3 * (B f f) ^ 2 := by
  rw [wickMoment_four]
  ring

/-- Constant-form four-point defect, exact: factorised
pairings do not cluster away. -/
theorem wickMoment_const_four_defect {α : Type*}
    (c : ℝ) (m : α → ℝ) (f g h i : α) :
    wickMoment (fun x y => c * m x * m y) [f, g, h, i]
        - (c * m f * m g) * (c * m h * m i)
      = 2 * c ^ 2 * m f * m g * m h * m i := by
  rw [wickMoment_four]
  ring

/-! ## The Schwartz Schwinger family -/

/-- The n-point Schwartz Schwinger function: Wick moment
of the smeared two-point form over a list of Schwartz
test functions. -/
noncomputable def schwartzSchwinger (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (L : List SchwartzTest4) : ℝ :=
  wickMoment (schwartzSmeared w k) L

theorem schwartzSchwinger_nil (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) :
    schwartzSchwinger w k [] = 1 :=
  wickMoment_nil _

theorem schwartzSchwinger_one (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (f : SchwartzTest4) :
    schwartzSchwinger w k [f] = 0 :=
  wickMoment_singleton _ _

theorem schwartzSchwinger_two (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (f g : SchwartzTest4) :
    schwartzSchwinger w k [f, g]
      = schwartzSmeared w k f g :=
  wickMoment_pair _ _ _

theorem schwartzSchwinger_three (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (f g h : SchwartzTest4) :
    schwartzSchwinger w k [f, g, h] = 0 :=
  wickMoment_triple _ _ _ _

theorem schwartzSchwinger_four (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (f g h i : SchwartzTest4) :
    schwartzSchwinger w k [f, g, h, i]
      = schwartzSmeared w k f g * schwartzSmeared w k h i
        + schwartzSmeared w k f h * schwartzSmeared w k g i
        + schwartzSmeared w k f i * schwartzSmeared w k g h :=
  wickMoment_four _ _ _ _ _

theorem schwartzSchwinger_odd (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (L : List SchwartzTest4)
    (hL : Odd L.length) :
    schwartzSchwinger w k L = 0 :=
  wickMoment_odd _ _ hL

theorem schwartzSchwinger_head_zero (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (L : List SchwartzTest4) :
    schwartzSchwinger w k (0 :: L) = 0 :=
  wickMoment_head_zero
    (fun g => schwartzSmeared_zero_left k g) L

theorem schwartzSchwinger_head_add {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (f₁ f₂ : SchwartzTest4) (L : List SchwartzTest4) :
    schwartzSchwinger w k ((f₁ + f₂) :: L)
      = schwartzSchwinger w k (f₁ :: L)
        + schwartzSchwinger w k (f₂ :: L) :=
  wickMoment_head_add
    (fun g => schwartzSmeared_add_left hw k hsum f₁ f₂ g) L

theorem schwartzSchwinger_head_smul (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (c : ℝ) (f : SchwartzTest4)
    (L : List SchwartzTest4) :
    schwartzSchwinger w k ((c • f) :: L)
      = c * schwartzSchwinger w k (f :: L) :=
  wickMoment_head_smul
    (fun g => schwartzSmeared_smul_left k c f g) L

/-- **E0 temperedness at every degree.** One constant
prices every n-point function by the seminorm masses of
its arguments. -/
theorem schwartzSchwinger_tempered {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : List SchwartzTest4) (M : ℝ),
      0 ≤ M → (∀ f ∈ L, schwartzSeminormMass f ≤ M) →
      |schwartzSchwinger w k L|
        ≤ (Nat.factorial L.length : ℝ)
          * (max 1 (C * M * M)) ^ L.length := by
  obtain ⟨C, hC, hbound⟩ :=
    schwartzSmeared_tempered hw k hsum
  refine ⟨C, hC, fun L M hM hLM => ?_⟩
  apply wickMoment_abs_le (le_max_left _ _)
  intro f hf g hg
  refine le_trans (hbound f g) ?_
  refine le_trans ?_ (le_max_right _ _)
  have hmf := schwartzSeminormMass_nonneg f
  have hmg := schwartzSeminormMass_nonneg g
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hLM f hf) hC)
    (hLM g hg) hmg (mul_nonneg hC (le_trans hmf (hLM f hf)))

/-! ## E2 reflection positivity at the four-point seat -/

/-- Reflected pairing form: kernel reflected in its first
argument, smeared against Schwartz test functions. -/
noncomputable def schwartzReflectedPair (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (f g : SchwartzTest4) : ℝ :=
  smearedTwoPoint
    (fun x y => continuumModeKernel w k (reflPoint x) y)
    (fun x => f x) (fun y => g y)

theorem schwartzReflectedPair_self (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (f : SchwartzTest4) :
    schwartzReflectedPair w k f f
      = schwartzReflectedForm w k f := rfl

theorem continuumModeTerm_refl_symm (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (m : ℕ) (x y : Fin 4 → ℝ) :
    continuumModeTerm w k m (reflPoint x) y
      = continuumModeTerm w k m (reflPoint y) x := by
  unfold continuumModeTerm
  rw [spectralModePhase_reflPoint, spectralModePhase_reflPoint]
  have hcos : Real.cos (spectralModePhase (k m) x
        - spectralModePhase (k m) y)
      = Real.cos (spectralModePhase (k m) y
        - spectralModePhase (k m) x) := by
    rw [← Real.cos_neg]
    congr 1
    ring
  have htime : (reflPoint x) 0 = -x 0 := by
    simp [reflPoint]
  have htime' : (reflPoint y) 0 = -y 0 := by
    simp [reflPoint]
  rw [hcos, htime, htime']
  congr 2
  congr 1
  rw [show (-x 0 - y 0) = -(x 0 + y 0) by ring,
    show (-y 0 - x 0) = -(x 0 + y 0) by ring]

theorem continuumModeKernel_refl_symm (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (x y : Fin 4 → ℝ) :
    continuumModeKernel w k (reflPoint x) y
      = continuumModeKernel w k (reflPoint y) x := by
  unfold continuumModeKernel
  exact tsum_congr fun m =>
    continuumModeTerm_refl_symm w k m x y

/-- The reflected pairing form is symmetric. -/
theorem schwartzReflectedPair_symm {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (f g : SchwartzTest4) :
    schwartzReflectedPair w k f g
      = schwartzReflectedPair w k g f := by
  have hmeas : Measurable
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
        continuumModeKernel w k (reflPoint p.1) p.2) :=
    (continuumModeKernel_measurable_pair w k).comp
      ((continuous_reflPoint.comp
        continuous_fst).measurable.prodMk measurable_snd)
  have hbound : ∀ x y,
      |continuumModeKernel w k (reflPoint x) y|
        ≤ ∑' m, continuumModeWeight w k m :=
    fun x y => continuumModeKernel_abs_le hw k hsum _ _
  unfold schwartzReflectedPair smearedTwoPoint
  rw [integral_integral_swap
    (μ := (volume : Measure (Fin 4 → ℝ)))
    (ν := (volume : Measure (Fin 4 → ℝ)))
    (f := fun x y => f x * g y
      * continuumModeKernel w k (reflPoint x) y)
    (integrable_prod_smeared hmeas hbound f g)]
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with x
  rw [continuumModeKernel_refl_symm]
  ring

/-- Reflected four-point Wick assembly: the pairing
expression of `S₄(Θf, Θg, f, g)`, assembled from the
two-point and reflected pairing forms. -/
noncomputable def schwartzReflectedFour (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (f g : SchwartzTest4) : ℝ :=
  schwartzSmeared w k f g * schwartzSmeared w k f g
    + schwartzReflectedPair w k f f
      * schwartzReflectedPair w k g g
    + schwartzReflectedPair w k f g
      * schwartzReflectedPair w k g f

/-- **E2 reflection positivity at the four-point seat.** -/
theorem schwartzReflectedFour_nonneg {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (f g : SchwartzTest4)
    (hf : ∀ x, f x ≠ 0 → 0 < x 0)
    (hg : ∀ x, g x ≠ 0 → 0 < x 0) :
    0 ≤ schwartzReflectedFour w k f g := by
  unfold schwartzReflectedFour
  rw [schwartzReflectedPair_symm hw k hsum g f]
  have hff : 0 ≤ schwartzReflectedPair w k f f := by
    rw [schwartzReflectedPair_self]
    exact schwartzReflectedForm_nonneg hw k hsum f hf
  have hgg : 0 ≤ schwartzReflectedPair w k g g := by
    rw [schwartzReflectedPair_self]
    exact schwartzReflectedForm_nonneg hw k hsum g hg
  exact add_nonneg
    (add_nonneg (mul_self_nonneg _) (mul_nonneg hff hgg))
    (mul_self_nonneg _)

/-! ## E4 clustering and the Gaussian kill -/

/-- **E4 clustering at the four-point seat:** under time
separation of the cross pairs, the defect from
factorisation is priced by `2 (∏ L1) (W exp(-R))²`. -/
theorem schwartzSchwinger_four_defect_separation
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (f g h i : SchwartzTest4) {R : ℝ}
    (hfh : ∀ x y, f x ≠ 0 → h y ≠ 0 → R ≤ |x 0 - y 0|)
    (hgi : ∀ x y, g x ≠ 0 → i y ≠ 0 → R ≤ |x 0 - y 0|)
    (hfi : ∀ x y, f x ≠ 0 → i y ≠ 0 → R ≤ |x 0 - y 0|)
    (hgh : ∀ x y, g x ≠ 0 → h y ≠ 0 → R ≤ |x 0 - y 0|) :
    |schwartzSchwinger w k [f, g, h, i]
        - schwartzSmeared w k f g
          * schwartzSmeared w k h i|
      ≤ 2 * (testL1 (fun x => f x) * testL1 (fun x => g x)
          * testL1 (fun x => h x) * testL1 (fun x => i x))
        * ((∑' m, continuumModeWeight w k m)
          * Real.exp (-R)) ^ 2 := by
  have hW : 0 ≤ (∑' m, continuumModeWeight w k m)
      * Real.exp (-R) :=
    mul_nonneg (continuumModeWeight_tsum_nonneg hw k)
      (Real.exp_nonneg _)
  have e1 := schwartzSmeared_separation_abs_le hw k hsum
    f h hfh
  have e2 := schwartzSmeared_separation_abs_le hw k hsum
    g i hgi
  have e3 := schwartzSmeared_separation_abs_le hw k hsum
    f i hfi
  have e4 := schwartzSmeared_separation_abs_le hw k hsum
    g h hgh
  have hprod : ∀ {a b c d : ℝ},
      0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
      a * b * (c * d) ≤ a * c * b * d := by
    intro a b c d _ _ _ _
    have : a * b * (c * d) = a * c * b * d := by ring
    exact le_of_eq this
  refine le_trans (wickMoment_four_defect_abs_le _ _ _ _ _) ?_
  have t1 : |schwartzSmeared w k f h|
        * |schwartzSmeared w k g i|
      ≤ (testL1 (fun x => f x) * testL1 (fun x => g x)
          * testL1 (fun x => h x) * testL1 (fun x => i x))
        * ((∑' m, continuumModeWeight w k m)
          * Real.exp (-R)) ^ 2 := by
    calc |schwartzSmeared w k f h|
          * |schwartzSmeared w k g i|
        ≤ (testL1 (fun x => f x) * testL1 (fun x => h x)
            * ((∑' m, continuumModeWeight w k m)
              * Real.exp (-R)))
          * (testL1 (fun x => g x) * testL1 (fun x => i x)
            * ((∑' m, continuumModeWeight w k m)
              * Real.exp (-R))) :=
          mul_le_mul e1 e2 (abs_nonneg _)
            (mul_nonneg (mul_nonneg (testL1_nonneg _)
              (testL1_nonneg _)) hW)
      _ = (testL1 (fun x => f x) * testL1 (fun x => g x)
            * testL1 (fun x => h x) * testL1 (fun x => i x))
          * ((∑' m, continuumModeWeight w k m)
            * Real.exp (-R)) ^ 2 := by ring
  have t2 : |schwartzSmeared w k f i|
        * |schwartzSmeared w k g h|
      ≤ (testL1 (fun x => f x) * testL1 (fun x => g x)
          * testL1 (fun x => h x) * testL1 (fun x => i x))
        * ((∑' m, continuumModeWeight w k m)
          * Real.exp (-R)) ^ 2 := by
    calc |schwartzSmeared w k f i|
          * |schwartzSmeared w k g h|
        ≤ (testL1 (fun x => f x) * testL1 (fun x => i x)
            * ((∑' m, continuumModeWeight w k m)
              * Real.exp (-R)))
          * (testL1 (fun x => g x) * testL1 (fun x => h x)
            * ((∑' m, continuumModeWeight w k m)
              * Real.exp (-R))) :=
          mul_le_mul e3 e4 (abs_nonneg _)
            (mul_nonneg (mul_nonneg (testL1_nonneg _)
              (testL1_nonneg _)) hW)
      _ = (testL1 (fun x => f x) * testL1 (fun x => g x)
            * testL1 (fun x => h x) * testL1 (fun x => i x))
          * ((∑' m, continuumModeWeight w k m)
            * Real.exp (-R)) ^ 2 := by ring
  calc |schwartzSmeared w k f h| * |schwartzSmeared w k g i|
        + |schwartzSmeared w k f i|
          * |schwartzSmeared w k g h|
      ≤ (testL1 (fun x => f x) * testL1 (fun x => g x)
          * testL1 (fun x => h x) * testL1 (fun x => i x))
        * ((∑' m, continuumModeWeight w k m)
          * Real.exp (-R)) ^ 2
        + (testL1 (fun x => f x) * testL1 (fun x => g x)
          * testL1 (fun x => h x) * testL1 (fun x => i x))
        * ((∑' m, continuumModeWeight w k m)
          * Real.exp (-R)) ^ 2 :=
        add_le_add t1 t2
    _ = 2 * (testL1 (fun x => f x) * testL1 (fun x => g x)
          * testL1 (fun x => h x) * testL1 (fun x => i x))
        * ((∑' m, continuumModeWeight w k m)
          * Real.exp (-R)) ^ 2 := by ring

/-- **Kill (Gaussian, not interacting).**
`S₄(f,f,f,f) = 3 (S₂(f,f))²` exactly. -/
theorem schwartzSchwinger_gaussian_kill (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (f : SchwartzTest4) :
    schwartzSchwinger w k [f, f, f, f]
      = 3 * (schwartzSmeared w k f f) ^ 2 :=
  wickMoment_self_four _ _

/-- Seat statement: n-point Schwartz Schwinger assembly --
vacuum, odd vanishing, two- and four-point forms, E0
tempering at every degree, head multilinearity, E2
reflected four-point positivity, E4 four-point clustering
defect, with the Gaussian and E1 rotation kills on its
face. -/
theorem schwartz_schwinger_assembly_seat {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k)) :
    schwartzSchwinger w k [] = 1
    ∧ (∀ L : List SchwartzTest4, Odd L.length →
        schwartzSchwinger w k L = 0)
    ∧ (∀ f g : SchwartzTest4,
        schwartzSchwinger w k [f, g]
          = schwartzSmeared w k f g)
    ∧ (∀ f g h i : SchwartzTest4,
        schwartzSchwinger w k [f, g, h, i]
          = schwartzSmeared w k f g
              * schwartzSmeared w k h i
            + schwartzSmeared w k f h
              * schwartzSmeared w k g i
            + schwartzSmeared w k f i
              * schwartzSmeared w k g h)
    ∧ (∃ C : ℝ, 0 ≤ C ∧ ∀ (L : List SchwartzTest4) (M : ℝ),
        0 ≤ M → (∀ f ∈ L, schwartzSeminormMass f ≤ M) →
        |schwartzSchwinger w k L|
          ≤ (Nat.factorial L.length : ℝ)
            * (max 1 (C * M * M)) ^ L.length)
    ∧ (∀ (f₁ f₂ : SchwartzTest4) (L : List SchwartzTest4),
        schwartzSchwinger w k ((f₁ + f₂) :: L)
          = schwartzSchwinger w k (f₁ :: L)
            + schwartzSchwinger w k (f₂ :: L))
    ∧ (∀ f g : SchwartzTest4,
        (∀ x, f x ≠ 0 → 0 < x 0) →
        (∀ x, g x ≠ 0 → 0 < x 0) →
        0 ≤ schwartzReflectedFour w k f g)
    ∧ (∀ f : SchwartzTest4,
        schwartzSchwinger w k [f, f, f, f]
          = 3 * (schwartzSmeared w k f f) ^ 2)
    ∧ spectralBesselKernel (fun _ : Fin 1 => 1)
          (fun _ : Fin 1 => ![1, 0, 0])
          ![0, Real.pi, 0, 0] ![0, 0, 0, 0]
        ≠ spectralBesselKernel (fun _ : Fin 1 => 1)
          (fun _ : Fin 1 => ![1, 0, 0])
          ![0, 0, Real.pi, 0] ![0, 0, 0, 0] :=
  ⟨schwartzSchwinger_nil w k,
   fun L hL => schwartzSchwinger_odd w k L hL,
   fun f g => schwartzSchwinger_two w k f g,
   fun f g h i => schwartzSchwinger_four w k f g h i,
   schwartzSchwinger_tempered hw k hsum,
   fun f₁ f₂ L => schwartzSchwinger_head_add hw k hsum f₁ f₂ L,
   fun f g hf hg =>
     schwartzReflectedFour_nonneg hw k hsum f g hf hg,
   fun f => schwartzSchwinger_gaussian_kill w k f,
   schwartz_seat_not_rotation_covariant⟩

end ThetLogos
