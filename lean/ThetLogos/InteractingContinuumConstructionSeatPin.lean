import ThetLogos.ReflectedArgumentAssemblySeatPin

/-!
# Ledger 349 — interacting continuum construction
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledgers 344--348 named interacting continuum construction
as frontier: the assembled Schwartz Schwinger family was
Gaussian, `S₄(f,f,f,f) = 3 (S₂(f,f))²` exactly, so NOT
interacting. This brick constructs the interacting
deformation at that seat, fence on its face:

* **Quartic-cumulant moment, generic.** Given a pairing
  form `B`, a four-point connected cumulant `κ` and a
  coupling `λ`, the interacting moment is defined by
  head recursion: the head pairs with each other argument
  (the Wick term of ledger 345) or joins an ordered triple
  of other arguments through `κ` with weight `λ/6` (the
  interaction vertex). This is the partition expansion
  with two- and four-point cumulants only, at every
  degree: vacuum `1`, one- and three-point `0`, two-point
  exactly `B`, four-point exactly the three Wick pairings
  plus `λ κ`, every odd moment vanishing, six-point
  self-moment `15 B³ + 15 λ κ B`. At `λ = 0` or `κ = 0`
  it is exactly the Wick moment of ledger 345.
* **Non-Gaussian outright.** The self four-point function
  is `3 (B f f)² + λ κ f f f f`; a unit witness with
  `B = 0`, `κ = 1` has four-point function exactly `λ`,
  so for `λ ≠ 0` the family is not Gaussian. Kills at
  full volume: at `λ = -1` the same witness has
  four-point function `-1 < 0`, so the truncated
  quartic-cumulant family is NOT a positive-measure
  moment family in general -- positivity is priced, not
  assumed.
* **Contact cumulant at the continuum seat.** The
  interaction vertex is the local contact term
  `κ(f,g,h,i) = ∫ f g h i` over spacetime, smeared
  against Schwartz test functions at the countable-mode
  spectral seat of ledgers 338--348. It is symmetric,
  multilinear in the head argument, tempered by seminorm
  masses, reflection invariant, and -- because it is
  local -- it vanishes in the reflected four-point
  assembly `κ(Θf,Θg,f,g) = 0` for positive-time supports
  and under cross time separation. Locality is exactly
  what lets the interaction keep the OS clauses the
  Gaussian family had.
* **Interacting Schwartz Schwinger family.** Head
  multilinearity, odd vanishing, E0 temperedness at every
  degree (factorial times a power of a constant pricing
  seminorm masses), E2 reflection positivity at the
  four-point seat, E4 four-point clustering under time
  separation with the same bound as ledger 345, n-point
  reflection invariance, and the non-Gaussian self
  four-point function `3 (S₂(f,f))² + λ ∫ f⁴`, strictly
  above the Gaussian value when `λ > 0` and `∫ f⁴ > 0`.

FENCE ON ITS FACE: algebraic quartic-cumulant deformation
of the free Gaussian family over real Schwartz test
functions at the countable-mode spectral seat only. No
positive measure realization, no OS bundle inhabited, no
interacting field as a represented theory, no
represented-theory mass gap, NOT continuum
QFT/Yang--Mills/Clay. General permutation symmetry of the
interacting family, Euclidean covariance (E1, the
single-mode rotation witness of ledger 338 stands), and
positivity of the full family are frontier, named not
claimed.
FRONTIER: Hamiltonian gap seat, arbitrary-measure KL
converse, interacting permutation symmetry and measure
realization.
-/
open MeasureTheory Filter Topology
open scoped SchwartzMap
namespace ThetLogos

/-! ## Erase-sum helpers -/

theorem eraseSum_eq_zero_of_forall {α : Type*}
    {φ : α → List α → ℝ} {L : List α}
    (h : ∀ i : Fin L.length,
      φ (L.get i) (L.eraseIdx i.val) = 0) :
    eraseSum φ L = 0 := by
  unfold eraseSum
  exact Finset.sum_eq_zero fun i _ => h i

theorem eraseSum_abs_le_of_forall {α : Type*}
    {φ : α → List α → ℝ} {L : List α} {T : ℝ}
    (h : ∀ i : Fin L.length,
      |φ (L.get i) (L.eraseIdx i.val)| ≤ T) :
    |eraseSum φ L| ≤ (L.length : ℝ) * T := by
  unfold eraseSum
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum fun i _ => h i) ?_
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem eraseSum_one {α : Type*} (φ : α → List α → ℝ)
    (a : α) :
    eraseSum φ [a] = φ a [] := by
  unfold eraseSum
  simp

theorem eraseSum_two {α : Type*} (φ : α → List α → ℝ)
    (a b : α) :
    eraseSum φ [a, b] = φ a [b] + φ b [a] := by
  unfold eraseSum
  simp [Fin.sum_univ_two]

theorem eraseSum_three {α : Type*} (φ : α → List α → ℝ)
    (a b c : α) :
    eraseSum φ [a, b, c]
      = φ a [b, c] + φ b [a, c] + φ c [a, b] := by
  unfold eraseSum
  simp [Fin.sum_univ_three]

/-- Triple erase-sum: sum over ordered triples of distinct
positions, term depends on the three chosen elements and
the list with all three erased. -/
def tripleEraseSum {α : Type*}
    (ψ : α → α → α → List α → ℝ) (L : List α) : ℝ :=
  eraseSum (fun g M =>
    eraseSum (fun h N =>
      eraseSum (fun i P => ψ g h i P) N) M) L

theorem tripleEraseSum_eq_zero_of_forall {α : Type*}
    {ψ : α → α → α → List α → ℝ} {L : List α}
    (h : ∀ (i : Fin L.length)
        (j : Fin (L.eraseIdx i.val).length)
        (k : Fin ((L.eraseIdx i.val).eraseIdx j.val).length),
      ψ (L.get i) ((L.eraseIdx i.val).get j)
          (((L.eraseIdx i.val).eraseIdx j.val).get k)
          (((L.eraseIdx i.val).eraseIdx j.val).eraseIdx
            k.val) = 0) :
    tripleEraseSum ψ L = 0 := by
  unfold tripleEraseSum
  apply eraseSum_eq_zero_of_forall
  intro i
  apply eraseSum_eq_zero_of_forall
  intro j
  apply eraseSum_eq_zero_of_forall
  intro k
  exact h i j k

theorem tripleEraseSum_abs_le_of_forall {α : Type*}
    {ψ : α → α → α → List α → ℝ} {L : List α} {T : ℝ}
    (h : ∀ (i : Fin L.length)
        (j : Fin (L.eraseIdx i.val).length)
        (k : Fin ((L.eraseIdx i.val).eraseIdx j.val).length),
      |ψ (L.get i) ((L.eraseIdx i.val).get j)
          (((L.eraseIdx i.val).eraseIdx j.val).get k)
          (((L.eraseIdx i.val).eraseIdx j.val).eraseIdx
            k.val)| ≤ T) :
    |tripleEraseSum ψ L|
      ≤ ((L.length * (L.length - 1) * (L.length - 2) : ℕ)
          : ℝ) * T := by
  unfold tripleEraseSum
  refine le_trans
    (eraseSum_abs_le_of_forall
      (T := (((L.length - 1) * (L.length - 2) : ℕ) : ℝ)
        * T) ?_) ?_
  · intro i
    refine le_trans
      (eraseSum_abs_le_of_forall
        (T := ((L.length - 2 : ℕ) : ℝ) * T) ?_) ?_
    · intro j
      refine le_trans
        (eraseSum_abs_le_of_forall fun k => h i j k) ?_
      have hN : ((L.eraseIdx i.val).eraseIdx j.val).length
          = L.length - 2 := by
        have h1 := List.length_eraseIdx_of_lt i.isLt
        have h2 := List.length_eraseIdx_of_lt j.isLt
        omega
      rw [hN]
    · have hM : (L.eraseIdx i.val).length
          = L.length - 1 :=
        List.length_eraseIdx_of_lt i.isLt
      rw [hM]
      apply le_of_eq
      push_cast
      ring
  · apply le_of_eq
    push_cast
    ring

theorem tripleEraseSum_add {α : Type*}
    (ψ χ : α → α → α → List α → ℝ) (L : List α) :
    tripleEraseSum (fun a b c P => ψ a b c P + χ a b c P) L
      = tripleEraseSum ψ L + tripleEraseSum χ L := by
  unfold tripleEraseSum
  rw [← eraseSum_add]
  apply eraseSum_congr
  intro g M
  rw [← eraseSum_add]
  apply eraseSum_congr
  intro h N
  exact eraseSum_add _ _ _

theorem tripleEraseSum_smul {α : Type*} (c : ℝ)
    (ψ : α → α → α → List α → ℝ) (L : List α) :
    tripleEraseSum (fun a b d P => c * ψ a b d P) L
      = c * tripleEraseSum ψ L := by
  unfold tripleEraseSum
  rw [mul_eraseSum]
  apply eraseSum_congr
  intro g M
  rw [mul_eraseSum]
  apply eraseSum_congr
  intro h N
  rw [mul_eraseSum]

theorem tripleEraseSum_map {α : Type*} (θ : α → α)
    (ψ : α → α → α → List α → ℝ) (L : List α) :
    tripleEraseSum ψ (L.map θ)
      = tripleEraseSum
          (fun a b c P => ψ (θ a) (θ b) (θ c) (P.map θ)) L := by
  unfold tripleEraseSum
  rw [eraseSum_map]
  apply eraseSum_congr
  intro g M
  rw [eraseSum_map]
  apply eraseSum_congr
  intro h N
  rw [eraseSum_map]

theorem eraseSum_replicate {α : Type*}
    (φ : α → List α → ℝ) (n : ℕ) (a : α) :
    eraseSum φ (List.replicate n a)
      = (n : ℝ) * φ a (List.replicate (n - 1) a) := by
  unfold eraseSum
  have hterm : ∀ i : Fin (List.replicate n a).length,
      φ ((List.replicate n a).get i)
          ((List.replicate n a).eraseIdx i.val)
        = φ a (List.replicate (n - 1) a) := by
    intro i
    congr 1
    · simp
    · apply List.eq_replicate_iff.mpr
      constructor
      · rw [List.length_eraseIdx_of_lt i.isLt]
        simp
      · intro b hb
        have hb2 := (List.eraseIdx_sublist _ _).subset hb
        exact List.eq_of_mem_replicate hb2
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  simp [Finset.sum_const, Finset.card_univ,
    List.length_replicate, nsmul_eq_mul]

theorem tripleEraseSum_replicate {α : Type*}
    (ψ : α → α → α → List α → ℝ) (n : ℕ) (a : α) :
    tripleEraseSum ψ (List.replicate n a)
      = ((n * (n - 1) * (n - 2) : ℕ) : ℝ)
          * ψ a a a (List.replicate (n - 3) a) := by
  unfold tripleEraseSum
  rw [eraseSum_replicate, eraseSum_replicate,
    eraseSum_replicate]
  have e2 : n - 1 - 1 - 1 = n - 3 := by omega
  have e1 : n - 1 - 1 = n - 2 := by omega
  rw [e2, e1]
  push_cast
  ring

/-! ## The quartic-cumulant moment, generic -/

/-- Fuelled quartic-cumulant moment: the head pairs with
each other argument in turn (Wick term), or joins an
ordered triple of other arguments through the connected
cumulant `κ` with weight `λ/6` (interaction vertex). -/
noncomputable def quarticAux {α : Type*} (B : α → α → ℝ)
    (κ : α → α → α → α → ℝ) (lam : ℝ) :
    ℕ → List α → ℝ
  | 0, [] => 1
  | 0, _ :: _ => 0
  | _ + 1, [] => 1
  | n + 1, f :: L =>
      eraseSum (fun g M => B f g * quarticAux B κ lam n M) L
        + (lam / 6) * tripleEraseSum
            (fun g h i P =>
              κ f g h i * quarticAux B κ lam n P) L

/-- The interacting moment of a list of arguments:
partition expansion with two- and four-point cumulants
only. -/
noncomputable def quarticMoment {α : Type*} (B : α → α → ℝ)
    (κ : α → α → α → α → ℝ) (lam : ℝ)
    (L : List α) : ℝ :=
  quarticAux B κ lam L.length L

theorem quarticAux_eq_of_le {α : Type*} (B : α → α → ℝ)
    (κ : α → α → α → α → ℝ) (lam : ℝ) :
    ∀ (m n : ℕ) (L : List α),
      L.length ≤ m → L.length ≤ n →
      quarticAux B κ lam m L = quarticAux B κ lam n L := by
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
          | zero => simp at hn
          | succ n =>
              simp only [List.length_cons] at hm hn
              simp only [quarticAux]
              congr 1
              · apply eraseSum_congr_erase_length
                intro z M hM
                congr 1
                apply ih <;> omega
              · congr 1
                unfold tripleEraseSum
                apply eraseSum_congr_erase_length
                intro g M hM
                apply eraseSum_congr_erase_length
                intro h N hN
                apply eraseSum_congr_erase_length
                intro i P hP
                show κ f g h i * quarticAux B κ lam m P
                    = κ f g h i * quarticAux B κ lam n P
                congr 1
                apply ih <;> omega

theorem quarticMoment_cons {α : Type*} (B : α → α → ℝ)
    (κ : α → α → α → α → ℝ) (lam : ℝ)
    (f : α) (L : List α) :
    quarticMoment B κ lam (f :: L)
      = eraseSum (fun g M =>
            B f g * quarticMoment B κ lam M) L
          + (lam / 6) * tripleEraseSum
              (fun g h i P =>
                κ f g h i * quarticMoment B κ lam P) L := by
  unfold quarticMoment
  simp only [List.length_cons, quarticAux]
  congr 1
  · apply eraseSum_congr_erase_length
    intro z M hM
    show B f z * quarticAux B κ lam L.length M
        = B f z * quarticAux B κ lam M.length M
    congr 1
    exact quarticAux_eq_of_le B κ lam _ _ M
      (by omega) le_rfl
  · congr 1
    unfold tripleEraseSum
    apply eraseSum_congr_erase_length
    intro g M hM
    apply eraseSum_congr_erase_length
    intro h N hN
    apply eraseSum_congr_erase_length
    intro i P hP
    show κ f g h i * quarticAux B κ lam L.length P
        = κ f g h i * quarticAux B κ lam P.length P
    congr 1
    exact quarticAux_eq_of_le B κ lam _ _ P
      (by omega) le_rfl

theorem quarticMoment_nil {α : Type*} (B : α → α → ℝ)
    (κ : α → α → α → α → ℝ) (lam : ℝ) :
    quarticMoment B κ lam [] = 1 := rfl

theorem quarticMoment_singleton {α : Type*}
    (B : α → α → ℝ) (κ : α → α → α → α → ℝ)
    (lam : ℝ) (f : α) :
    quarticMoment B κ lam [f] = 0 := by
  rw [quarticMoment_cons]
  simp [tripleEraseSum, eraseSum_nil]

theorem quarticMoment_pair {α : Type*} (B : α → α → ℝ)
    (κ : α → α → α → α → ℝ) (lam : ℝ) (f g : α) :
    quarticMoment B κ lam [f, g] = B f g := by
  rw [quarticMoment_cons]
  simp [tripleEraseSum, eraseSum, quarticMoment_nil]

theorem quarticMoment_triple {α : Type*}
    (B : α → α → ℝ) (κ : α → α → α → α → ℝ)
    (lam : ℝ) (f g h : α) :
    quarticMoment B κ lam [f, g, h] = 0 := by
  rw [quarticMoment_cons]
  have hpair :
      eraseSum (fun x M =>
          B f x * quarticMoment B κ lam M) [g, h] = 0 := by
    rw [eraseSum_two]
    simp [quarticMoment_singleton]
  have htriple :
      tripleEraseSum (fun x y z P =>
          κ f x y z * quarticMoment B κ lam P) [g, h]
        = 0 := by
    apply tripleEraseSum_eq_zero_of_forall
    intro i j k
    have h1 := List.length_eraseIdx_of_lt i.isLt
    have h2 := List.length_eraseIdx_of_lt j.isLt
    simp at h1
    have hk := k.isLt
    omega
  rw [hpair, htriple]
  simp

/-- **Four-point function, exact:** the three Wick
pairings plus the connected term `λ κ`. -/
theorem quarticMoment_four {α : Type*} (B : α → α → ℝ)
    {κ : α → α → α → α → ℝ}
    (hκ : ∀ a b c d : α,
      κ a b c d = κ a c b d ∧ κ a b c d = κ a b d c)
    (lam : ℝ) (f g h i : α) :
    quarticMoment B κ lam [f, g, h, i]
      = B f g * B h i + B f h * B g i
          + B f i * B g h
          + lam * κ f g h i := by
  rw [quarticMoment_cons]
  have hpair :
      eraseSum (fun x M =>
          B f x * quarticMoment B κ lam M) [g, h, i]
        = B f g * B h i + B f h * B g i
            + B f i * B g h := by
    rw [eraseSum_three]
    simp [quarticMoment_pair]
  have htriple :
      tripleEraseSum (fun x y z P =>
          κ f x y z * quarticMoment B κ lam P) [g, h, i]
        = 6 * κ f g h i := by
    unfold tripleEraseSum
    rw [eraseSum_three, eraseSum_two, eraseSum_two,
      eraseSum_two, eraseSum_one, eraseSum_one,
      eraseSum_one, eraseSum_one, eraseSum_one,
      eraseSum_one]
    simp only [quarticMoment_nil, mul_one]
    rw [(hκ f g i h).2, (hκ f h g i).1,
      (hκ f h i g).2, (hκ f h g i).1,
      (hκ f i g h).1, (hκ f g i h).2,
      (hκ f i h g).2, (hκ f i g h).1,
      (hκ f g i h).2]
    ring
  rw [hpair, htriple]
  ring

/-- **Self four-point function:** Gaussian value plus the
connected term. -/
theorem quarticMoment_self_four {α : Type*}
    (B : α → α → ℝ) (κ : α → α → α → α → ℝ)
    (lam : ℝ) (f : α) :
    quarticMoment B κ lam [f, f, f, f]
      = 3 * (B f f) ^ 2 + lam * κ f f f f := by
  have h4 : [f, f, f, f] = f :: List.replicate 3 f := rfl
  rw [h4, quarticMoment_cons, eraseSum_replicate,
    tripleEraseSum_replicate]
  have h2 : quarticMoment B κ lam (List.replicate 2 f)
      = B f f :=
    quarticMoment_pair B κ lam f f
  have h0 : quarticMoment B κ lam (List.replicate 0 f)
      = 1 :=
    quarticMoment_nil B κ lam
  simp only [show 3 - 1 = 2 from rfl,
    show 3 - 3 = 0 from rfl]
  rw [h2, h0]
  norm_num
  ring

/-- **Self six-point function:** the interaction
propagates to every even degree, `15 B³ + 15 λ κ B`. -/
theorem quarticMoment_self_six {α : Type*}
    (B : α → α → ℝ) (κ : α → α → α → α → ℝ)
    (lam : ℝ) (f : α) :
    quarticMoment B κ lam [f, f, f, f, f, f]
      = 15 * (B f f) ^ 3
          + 15 * lam * κ f f f f * B f f := by
  have h6 : [f, f, f, f, f, f]
      = f :: List.replicate 5 f := rfl
  rw [h6, quarticMoment_cons, eraseSum_replicate,
    tripleEraseSum_replicate]
  have h4 : quarticMoment B κ lam (List.replicate 4 f)
      = 3 * (B f f) ^ 2 + lam * κ f f f f :=
    quarticMoment_self_four B κ lam f
  have h2 : quarticMoment B κ lam (List.replicate 2 f)
      = B f f :=
    quarticMoment_pair B κ lam f f
  simp only [show 5 - 1 = 4 from rfl,
    show 5 - 3 = 2 from rfl]
  rw [h4, h2]
  norm_num
  ring

/-- Every odd interacting moment vanishes. -/
theorem quarticMoment_odd {α : Type*} (B : α → α → ℝ)
    (κ : α → α → α → α → ℝ) (lam : ℝ)
    (L : List α) (hL : Odd L.length) :
    quarticMoment B κ lam L = 0 := by
  have key : ∀ n : ℕ, ∀ L : List α, L.length = n →
      Odd n → quarticMoment B κ lam L = 0 := by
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
            rw [quarticMoment_cons]
            have hpair :
                eraseSum (fun g M =>
                    B f g * quarticMoment B κ lam M) L
                  = 0 := by
              apply eraseSum_eq_zero_of_forall
              intro i
              have hMlen : (L.eraseIdx i.val).length
                  = L.length - 1 :=
                List.length_eraseIdx_of_lt i.isLt
              have hodd' :
                  Odd (L.eraseIdx i.val).length := by
                simp only [List.length_cons] at hlen
                obtain ⟨t, ht⟩ := hodd
                have hi := i.isLt
                refine ⟨t - 1, ?_⟩
                omega
              have hlt : (L.eraseIdx i.val).length < n := by
                simp only [List.length_cons] at hlen
                omega
              rw [ih _ hlt _ rfl hodd']
              simp
            have htriple :
                tripleEraseSum (fun g h i P =>
                    κ f g h i
                      * quarticMoment B κ lam P) L
                  = 0 := by
              apply tripleEraseSum_eq_zero_of_forall
              intro i j k
              have h1 := List.length_eraseIdx_of_lt i.isLt
              have h2 := List.length_eraseIdx_of_lt j.isLt
              have h3 := List.length_eraseIdx_of_lt k.isLt
              have hPlen :
                  (((L.eraseIdx i.val).eraseIdx j.val).eraseIdx
                      k.val).length
                    = L.length - 3 := by omega
              have hodd' :
                  Odd (((L.eraseIdx i.val).eraseIdx
                      j.val).eraseIdx k.val).length := by
                simp only [List.length_cons] at hlen
                obtain ⟨t, ht⟩ := hodd
                have hi := i.isLt
                have hj := j.isLt
                have hk := k.isLt
                refine ⟨t - 2, ?_⟩
                omega
              have hlt :
                  (((L.eraseIdx i.val).eraseIdx j.val).eraseIdx
                      k.val).length < n := by
                simp only [List.length_cons] at hlen
                omega
              rw [ih _ hlt _ rfl hodd']
              simp
            rw [hpair, htriple]
            simp
  exact key L.length L rfl hL

/-- If the coupling-cumulant product vanishes, the
interacting moment is exactly the Wick moment. -/
theorem quarticMoment_eq_wick_of_mul_eq_zero
    {α : Type*} (B : α → α → ℝ)
    {κ : α → α → α → α → ℝ} {lam : ℝ}
    (h : ∀ a b c d : α, lam * κ a b c d = 0)
    (L : List α) :
    quarticMoment B κ lam L = wickMoment B L := by
  have key : ∀ n : ℕ, ∀ L : List α, L.length = n →
      quarticMoment B κ lam L = wickMoment B L := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        intro L hlen
        cases L with
        | nil => rfl
        | cons f L =>
            rw [quarticMoment_cons,
              wickMoment_cons_eraseSum]
            have htriple :
                (lam / 6) * tripleEraseSum
                    (fun g h i P =>
                      κ f g h i
                        * quarticMoment B κ lam P) L
                  = 0 := by
              rw [← tripleEraseSum_smul]
              apply tripleEraseSum_eq_zero_of_forall
              intro i j k
              have h1 := h f (L.get i)
                ((L.eraseIdx i.val).get j)
                (((L.eraseIdx i.val).eraseIdx j.val).get k)
              calc (lam / 6)
                    * (κ f (L.get i)
                        ((L.eraseIdx i.val).get j)
                        (((L.eraseIdx i.val).eraseIdx
                            j.val).get k)
                      * quarticMoment B κ lam
                          (((L.eraseIdx i.val).eraseIdx
                              j.val).eraseIdx k.val))
                  = (lam * κ f (L.get i)
                        ((L.eraseIdx i.val).get j)
                        (((L.eraseIdx i.val).eraseIdx
                            j.val).get k))
                      * (quarticMoment B κ lam
                          (((L.eraseIdx i.val).eraseIdx
                              j.val).eraseIdx k.val) / 6) := by
                    ring
                _ = 0 := by rw [h1]; simp
            rw [htriple, add_zero]
            apply eraseSum_congr_erase_length
            intro z M hM
            congr 1
            exact ih M.length (by
              simp only [List.length_cons] at hlen
              omega) M rfl
  exact key L.length L rfl

theorem quarticMoment_zero_coupling {α : Type*}
    (B : α → α → ℝ) (κ : α → α → α → α → ℝ)
    (L : List α) :
    quarticMoment B κ 0 L = wickMoment B L :=
  quarticMoment_eq_wick_of_mul_eq_zero (B := B)
    (fun a b c d => by simp) L

theorem quarticMoment_zero_cumulant {α : Type*}
    (B : α → α → ℝ) (lam : ℝ) (L : List α) :
    quarticMoment B (fun _ _ _ _ => 0) lam L
      = wickMoment B L :=
  quarticMoment_eq_wick_of_mul_eq_zero (B := B)
    (fun a b c d => by simp) L

/-! ## Head multilinearity and map invariance, generic -/

theorem quarticMoment_head_zero {α : Type*}
    {B : α → α → ℝ} {κ : α → α → α → α → ℝ}
    {lam : ℝ} {z : α}
    (hB : ∀ g, B z g = 0)
    (hκ : ∀ a b c, κ z a b c = 0) (L : List α) :
    quarticMoment B κ lam (z :: L) = 0 := by
  rw [quarticMoment_cons]
  have hpair :
      eraseSum (fun g M =>
          B z g * quarticMoment B κ lam M) L = 0 :=
    eraseSum_eq_zero_of_forall fun i => by
      rw [hB]; simp
  have htriple :
      tripleEraseSum (fun g h i P =>
          κ z g h i * quarticMoment B κ lam P) L = 0 :=
    tripleEraseSum_eq_zero_of_forall fun i j k => by
      rw [hκ]; simp
  rw [hpair, htriple]
  simp

theorem quarticMoment_head_add {α : Type*}
    {B : α → α → ℝ} {κ : α → α → α → α → ℝ}
    {lam : ℝ} {f f₁ f₂ : α}
    (hB : ∀ g, B f g = B f₁ g + B f₂ g)
    (hκ : ∀ a b c,
      κ f a b c = κ f₁ a b c + κ f₂ a b c)
    (L : List α) :
    quarticMoment B κ lam (f :: L)
      = quarticMoment B κ lam (f₁ :: L)
          + quarticMoment B κ lam (f₂ :: L) := by
  rw [quarticMoment_cons, quarticMoment_cons,
    quarticMoment_cons]
  have hpair :
      eraseSum (fun g M =>
            B f g * quarticMoment B κ lam M) L
        = eraseSum (fun g M =>
              B f₁ g * quarticMoment B κ lam M) L
            + eraseSum (fun g M =>
                B f₂ g * quarticMoment B κ lam M) L := by
    rw [← eraseSum_add]
    apply eraseSum_congr
    intro g M
    rw [hB]
    ring
  have htriple :
      tripleEraseSum (fun g h i P =>
            κ f g h i * quarticMoment B κ lam P) L
        = tripleEraseSum (fun g h i P =>
              κ f₁ g h i * quarticMoment B κ lam P) L
            + tripleEraseSum (fun g h i P =>
                κ f₂ g h i
                  * quarticMoment B κ lam P) L := by
    rw [← tripleEraseSum_add]
    unfold tripleEraseSum
    apply eraseSum_congr
    intro g M
    apply eraseSum_congr
    intro h N
    apply eraseSum_congr
    intro i P
    show κ f g h i * quarticMoment B κ lam P
        = κ f₁ g h i * quarticMoment B κ lam P
            + κ f₂ g h i * quarticMoment B κ lam P
    rw [hκ]
    ring
  rw [hpair, htriple]
  ring

theorem quarticMoment_head_smul {α : Type*}
    {B : α → α → ℝ} {κ : α → α → α → α → ℝ}
    {lam : ℝ} {f f₁ : α} {c : ℝ}
    (hB : ∀ g, B f g = c * B f₁ g)
    (hκ : ∀ a b d, κ f a b d = c * κ f₁ a b d)
    (L : List α) :
    quarticMoment B κ lam (f :: L)
      = c * quarticMoment B κ lam (f₁ :: L) := by
  rw [quarticMoment_cons, quarticMoment_cons]
  have hpair :
      eraseSum (fun g M =>
            B f g * quarticMoment B κ lam M) L
        = c * eraseSum (fun g M =>
              B f₁ g * quarticMoment B κ lam M) L := by
    rw [mul_eraseSum]
    apply eraseSum_congr
    intro g M
    rw [hB]
    ring
  have htriple :
      tripleEraseSum (fun g h i P =>
            κ f g h i * quarticMoment B κ lam P) L
        = c * tripleEraseSum (fun g h i P =>
              κ f₁ g h i
                * quarticMoment B κ lam P) L := by
    rw [← tripleEraseSum_smul]
    unfold tripleEraseSum
    apply eraseSum_congr
    intro g M
    apply eraseSum_congr
    intro h N
    apply eraseSum_congr
    intro i P
    show κ f g h i * quarticMoment B κ lam P
        = c * (κ f₁ g h i * quarticMoment B κ lam P)
    rw [hκ]
    ring
  rw [hpair, htriple]
  ring

/-- Generic: the interacting moment is invariant under
mapping its arguments by any map preserving both the
pairing form and the cumulant. -/
theorem quarticMoment_map_invariant {α : Type*}
    {B : α → α → ℝ} {κ : α → α → α → α → ℝ}
    {lam : ℝ} (θ : α → α)
    (hB : ∀ a b, B (θ a) (θ b) = B a b)
    (hκ : ∀ a b c d,
      κ (θ a) (θ b) (θ c) (θ d) = κ a b c d) :
    ∀ L : List α,
      quarticMoment B κ lam (L.map θ)
        = quarticMoment B κ lam L := by
  have key : ∀ n : ℕ, ∀ L : List α, L.length = n →
      quarticMoment B κ lam (L.map θ)
        = quarticMoment B κ lam L := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        intro L hlen
        cases L with
        | nil => rfl
        | cons a L =>
            rw [List.map_cons, quarticMoment_cons,
              quarticMoment_cons, eraseSum_map,
              tripleEraseSum_map]
            congr 1
            · apply eraseSum_congr_erase_length
              intro z M hM
              rw [hB]
              congr 1
              apply ih M.length _ M rfl
              simp only [List.length_cons] at hlen
              omega
            · congr 1
              unfold tripleEraseSum
              apply eraseSum_congr_erase_length
              intro g M hM
              apply eraseSum_congr_erase_length
              intro h N hN
              apply eraseSum_congr_erase_length
              intro i P hP
              show κ (θ a) (θ g) (θ h) (θ i)
                    * quarticMoment B κ lam (P.map θ)
                  = κ a g h i * quarticMoment B κ lam P
              rw [hκ]
              congr 1
              apply ih P.length _ P rfl
              simp only [List.length_cons] at hlen
              omega
  intro L
  exact key L.length L rfl

/-! ## Tempered bound and witnesses, generic -/

/-- **E0 price at every degree, generic.** If every
pairing and cumulant value on the list is priced by
`K ≥ 0`, the interacting moment is priced by a factorial
times a power of `1 + 2K + |λ|K`. -/
theorem quarticMoment_abs_le {α : Type*}
    {B : α → α → ℝ} {κ : α → α → α → α → ℝ}
    {lam K : ℝ} (hK : 0 ≤ K) :
    ∀ L : List α,
      (∀ a ∈ L, ∀ b ∈ L, |B a b| ≤ K) →
      (∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, ∀ d ∈ L,
        |κ a b c d| ≤ K) →
      |quarticMoment B κ lam L|
        ≤ (L.length.factorial : ℝ)
            * (1 + 2 * K + |lam| * K) ^ L.length := by
  set C : ℝ := 1 + 2 * K + |lam| * K with hCdef
  have hlamK0 : 0 ≤ |lam| * K :=
    mul_nonneg (abs_nonneg lam) hK
  have hC1 : 1 ≤ C := by
    rw [hCdef]
    linarith
  have hC0 : 0 ≤ C := le_trans zero_le_one hC1
  have hK2 : 2 * K ≤ C := by
    rw [hCdef]
    linarith
  have hlamK : |lam| * K ≤ C := by
    rw [hCdef]
    linarith
  have key : ∀ n : ℕ, ∀ L : List α, L.length = n →
      (∀ a ∈ L, ∀ b ∈ L, |B a b| ≤ K) →
      (∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, ∀ d ∈ L,
        |κ a b c d| ≤ K) →
      |quarticMoment B κ lam L|
        ≤ (L.length.factorial : ℝ) * C ^ L.length := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        intro L hlen hB hκ
        cases L with
        | nil =>
            rw [quarticMoment_nil]
            norm_num
        | cons f L₀ =>
            cases L₀ with
            | nil =>
                rw [quarticMoment_singleton]
                norm_num
                linarith
            | cons g L₁ =>
                cases L₁ with
                | nil =>
                    rw [quarticMoment_pair]
                    refine le_trans
                      (hB f (by simp) g (by simp)) ?_
                    norm_num
                    have hCC : C ≤ C ^ 2 :=
                      le_self_pow₀ hC1 (by norm_num)
                    nlinarith
                | cons h L₂ =>
                    cases L₂ with
                    | nil =>
                        rw [quarticMoment_triple]
                        simp only [abs_zero]
                        apply mul_nonneg (by positivity)
                        exact pow_nonneg hC0 _
                    | cons i L =>
                        -- total list f :: g :: h :: i :: L,
                        -- length L.length + 4
                        have hsub : ∀ {x : α}
                            {M : List α},
                            M ⊆ g :: h :: i :: L →
                            x ∈ M →
                            x ∈ f :: g :: h :: i :: L :=
                          fun hM hx =>
                            List.mem_cons_of_mem f (hM hx)
                        have hA0 : 0 ≤
                            ((L.length + 3).factorial : ℝ)
                              * C ^ L.length :=
                          mul_nonneg (by positivity)
                            (pow_nonneg hC0 _)
                        rw [quarticMoment_cons]
                        have hpair :
                            |eraseSum (fun x M =>
                                B f x
                                  * quarticMoment B κ lam M)
                                (g :: h :: i :: L)|
                              ≤ K * C ^ 2
                                  * (((L.length + 3).factorial
                                      : ℝ)
                                    * C ^ L.length) := by
                          refine le_trans
                            (eraseSum_abs_le_of_forall
                              (T := K
                                * ((L.length + 2).factorial
                                    : ℝ)
                                * C ^ (L.length + 2))
                              ?_) ?_
                          · intro p
                            have hMlen :
                                ((g :: h :: i :: L).eraseIdx
                                    p.val).length
                                  = L.length + 2 := by
                              have h1 :=
                                List.length_eraseIdx_of_lt
                                  p.isLt
                              simp only [List.length_cons]
                                at h1
                              omega
                            have hMsub :
                                (g :: h :: i :: L).eraseIdx
                                    p.val
                                  ⊆ g :: h :: i :: L :=
                              (List.eraseIdx_sublist _ _).subset
                            have hih := ih
                              ((g :: h :: i :: L).eraseIdx
                                  p.val).length
                              (by
                                rw [hMlen]
                                simp only [List.length_cons]
                                  at hlen
                                omega)
                              _ rfl
                              (fun a ha b hb =>
                                hB a (hsub hMsub ha)
                                  b (hsub hMsub hb))
                              (fun a ha b hb c hc d hd =>
                                hκ a (hsub hMsub ha)
                                  b (hsub hMsub hb)
                                  c (hsub hMsub hc)
                                  d (hsub hMsub hd))
                            rw [hMlen] at hih
                            rw [abs_mul]
                            refine le_trans
                              (mul_le_mul
                                (hB f (by simp)
                                  _ (hsub (List.Subset.refl _)
                                    (List.get_mem _ _)))
                                hih (abs_nonneg _) hK) ?_
                            apply le_of_eq
                            ring
                          · have hfact :
                                ((L.length + 3).factorial : ℝ)
                                  = (L.length + 3 : ℝ)
                                      * ((L.length + 2).factorial
                                          : ℝ) := by
                              rw [Nat.factorial_succ]
                              push_cast
                              ring
                            simp only [List.length_cons]
                            rw [hfact]
                            apply le_of_eq
                            push_cast
                            ring
                        have htriple :
                            |(lam / 6) * tripleEraseSum
                                (fun x y z P =>
                                  κ f x y z
                                    * quarticMoment B κ lam P)
                                (g :: h :: i :: L)|
                              ≤ |lam| * K / 6
                                  * (((L.length + 3).factorial
                                      : ℝ)
                                    * C ^ L.length) := by
                          have hper :
                              ∀ (p : Fin
                                    (g :: h :: i :: L).length)
                                  (q : Fin
                                    ((g :: h :: i :: L).eraseIdx
                                        p.val).length)
                                  (r : Fin
                                    (((g :: h :: i :: L).eraseIdx
                                        p.val).eraseIdx
                                        q.val).length),
                                |κ f ((g :: h :: i :: L).get p)
                                    (((g :: h :: i :: L).eraseIdx
                                        p.val).get q)
                                    ((((g :: h :: i :: L).eraseIdx
                                        p.val).eraseIdx
                                        q.val).get r)
                                  * quarticMoment B κ lam
                                      ((((g :: h :: i :: L).eraseIdx
                                          p.val).eraseIdx
                                          q.val).eraseIdx
                                          r.val)|
                                  ≤ K
                                      * (L.length.factorial : ℝ)
                                      * C ^ L.length := by
                            intro p q r
                            have h1 :=
                              List.length_eraseIdx_of_lt
                                p.isLt
                            have h2 :=
                              List.length_eraseIdx_of_lt
                                q.isLt
                            have h3 :=
                              List.length_eraseIdx_of_lt
                                r.isLt
                            have hPlen :
                                ((((g :: h :: i :: L).eraseIdx
                                    p.val).eraseIdx
                                    q.val).eraseIdx
                                    r.val).length
                                  = L.length := by
                              simp only [List.length_cons]
                                at h1
                              omega
                            have hPsub :
                                (((g :: h :: i :: L).eraseIdx
                                    p.val).eraseIdx
                                    q.val).eraseIdx r.val
                                  ⊆ g :: h :: i :: L :=
                              ((List.eraseIdx_sublist _ _).trans
                                ((List.eraseIdx_sublist
                                    _ _).trans
                                  (List.eraseIdx_sublist
                                    _ _))).subset
                            have hih := ih
                              ((((g :: h :: i :: L).eraseIdx
                                  p.val).eraseIdx
                                  q.val).eraseIdx r.val).length
                              (by
                                rw [hPlen]
                                simp only [List.length_cons]
                                  at hlen
                                omega)
                              _ rfl
                              (fun a ha b hb =>
                                hB a (hsub hPsub ha)
                                  b (hsub hPsub hb))
                              (fun a ha b hb c hc d hd =>
                                hκ a (hsub hPsub ha)
                                  b (hsub hPsub hb)
                                  c (hsub hPsub hc)
                                  d (hsub hPsub hd))
                            rw [hPlen] at hih
                            have hMsub :
                                (g :: h :: i :: L).eraseIdx
                                    p.val
                                  ⊆ g :: h :: i :: L :=
                              (List.eraseIdx_sublist _ _).subset
                            have hNsub :
                                ((g :: h :: i :: L).eraseIdx
                                    p.val).eraseIdx q.val
                                  ⊆ g :: h :: i :: L :=
                              ((List.eraseIdx_sublist _ _).trans
                                (List.eraseIdx_sublist
                                  _ _)).subset
                            rw [abs_mul]
                            refine le_trans
                              (mul_le_mul
                                (hκ f (by simp)
                                  _ (hsub (List.Subset.refl _)
                                    (List.get_mem _ _))
                                  _ (hsub hMsub
                                    (List.get_mem _ _))
                                  _ (hsub hNsub
                                    (List.get_mem _ _)))
                                hih (abs_nonneg _) hK) ?_
                            apply le_of_eq
                            ring
                          calc |(lam / 6) * tripleEraseSum
                                  (fun x y z P =>
                                    κ f x y z
                                      * quarticMoment B κ lam P)
                                  (g :: h :: i :: L)|
                              = |lam| / 6
                                  * |tripleEraseSum
                                      (fun x y z P =>
                                        κ f x y z
                                          * quarticMoment B κ lam
                                              P)
                                      (g :: h :: i :: L)| := by
                                rw [abs_mul, abs_div]
                                norm_num
                            _ ≤ |lam| / 6
                                  * ((((g :: h :: i :: L).length
                                        * ((g :: h :: i :: L).length
                                            - 1)
                                        * ((g :: h :: i :: L).length
                                            - 2) : ℕ) : ℝ)
                                      * (K
                                          * (L.length.factorial
                                              : ℝ)
                                          * C ^ L.length)) :=
                                mul_le_mul_of_nonneg_left
                                  (tripleEraseSum_abs_le_of_forall
                                    hper)
                                  (by positivity)
                            _ = |lam| * K / 6
                                  * (((L.length + 3).factorial
                                      : ℝ)
                                    * C ^ L.length) := by
                                have hfact :
                                    ((L.length + 3).factorial
                                        : ℝ)
                                      = (L.length + 3 : ℝ)
                                          * (L.length + 2 : ℝ)
                                          * (L.length + 1 : ℝ)
                                          * (L.length.factorial
                                              : ℝ) := by
                                  rw [Nat.factorial_succ,
                                    Nat.factorial_succ,
                                    Nat.factorial_succ]
                                  push_cast
                                  ring
                                simp only [List.length_cons]
                                rw [hfact]
                                push_cast
                                ring
                        have hnum :
                            K * C ^ 2 + |lam| * K / 6
                              ≤ (L.length + 4 : ℝ) * C ^ 4 := by
                          have hC24 : C ^ 2 ≤ C ^ 4 :=
                            pow_le_pow_right₀ hC1
                              (by norm_num)
                          have hC34 : C ^ 3 ≤ C ^ 4 :=
                            pow_le_pow_right₀ hC1
                              (by norm_num)
                          have hC14 : C ≤ C ^ 4 :=
                            le_self_pow₀ hC1 (by norm_num)
                          have hKC : K * C ^ 2 ≤ C ^ 4 / 2 := by
                            have hmul :=
                              mul_le_mul_of_nonneg_right hK2
                                (pow_nonneg hC0 2)
                            have hC3 : C * C ^ 2 ≤ C ^ 4 := by
                              calc C * C ^ 2 = C ^ 3 := by
                                    ring
                                _ ≤ C ^ 4 := hC34
                            nlinarith
                          have hlamC :
                              |lam| * K / 6 ≤ C ^ 4 / 6 := by
                            linarith
                          have hC40 : (0 : ℝ) ≤ C ^ 4 :=
                            pow_nonneg hC0 4
                          nlinarith [Nat.cast_nonneg
                            (α := ℝ) L.length]
                        calc |eraseSum (fun x M =>
                                  B f x
                                    * quarticMoment B κ lam M)
                                  (g :: h :: i :: L)
                                + (lam / 6) * tripleEraseSum
                                    (fun x y z P =>
                                      κ f x y z
                                        * quarticMoment B κ lam
                                            P)
                                    (g :: h :: i :: L)|
                            ≤ |eraseSum (fun x M =>
                                  B f x
                                    * quarticMoment B κ lam M)
                                  (g :: h :: i :: L)|
                                + |(lam / 6) * tripleEraseSum
                                    (fun x y z P =>
                                      κ f x y z
                                        * quarticMoment B κ lam
                                            P)
                                    (g :: h :: i :: L)| :=
                              abs_add_le _ _
                          _ ≤ K * C ^ 2
                                  * (((L.length + 3).factorial
                                      : ℝ)
                                    * C ^ L.length)
                                + |lam| * K / 6
                                  * (((L.length + 3).factorial
                                      : ℝ)
                                    * C ^ L.length) :=
                              add_le_add hpair htriple
                          _ = (((L.length + 3).factorial : ℝ)
                                  * C ^ L.length)
                                * (K * C ^ 2
                                    + |lam| * K / 6) := by
                              ring
                          _ ≤ (((L.length + 3).factorial : ℝ)
                                  * C ^ L.length)
                                * ((L.length + 4 : ℝ)
                                    * C ^ 4) :=
                              mul_le_mul_of_nonneg_left hnum
                                hA0
                          _ = (Nat.factorial
                                  (f :: g :: h :: i :: L).length
                                  : ℝ)
                                * C ^ (f :: g :: h :: i
                                    :: L).length := by
                              have hfact :
                                  ((L.length + 4).factorial : ℝ)
                                    = (L.length + 4 : ℝ)
                                        * ((L.length + 3).factorial
                                            : ℝ) := by
                                rw [Nat.factorial_succ]
                                push_cast
                                ring
                              simp only [List.length_cons]
                              rw [hfact]
                              ring
  intro L hB hκ
  exact key L.length L rfl hB hκ

/-- Four-point clustering defect, generic: priced by the
cross pairings plus the connected term. -/
theorem quarticMoment_four_defect {α : Type*}
    (B : α → α → ℝ) {κ : α → α → α → α → ℝ}
    (hκ : ∀ a b c d : α,
      κ a b c d = κ a c b d ∧ κ a b c d = κ a b d c)
    (lam : ℝ) (f g h i : α) :
    quarticMoment B κ lam [f, g, h, i] - B f g * B h i
      = B f h * B g i + B f i * B g h
          + lam * κ f g h i := by
  rw [quarticMoment_four B hκ lam f g h i]
  ring

/-- **Non-Gaussian witness:** with `B = 0` and `κ = 1`
the four-point function is exactly the coupling. -/
theorem quarticMoment_unit_witness (lam : ℝ) :
    quarticMoment (fun _ _ : Unit => (0 : ℝ))
        (fun _ _ _ _ : Unit => (1 : ℝ)) lam
        [(), (), (), ()]
      = lam := by
  rw [quarticMoment_self_four]
  norm_num

theorem quarticMoment_not_gaussian_witness
    {lam : ℝ} (hlam : lam ≠ 0) :
    quarticMoment (fun _ _ : Unit => (0 : ℝ))
        (fun _ _ _ _ : Unit => (1 : ℝ)) lam
        [(), (), (), ()]
      ≠ 3 * ((fun _ _ : Unit => (0 : ℝ)) () ()) ^ 2 := by
  rw [quarticMoment_unit_witness]
  simp [hlam]

/-- **Positivity kill:** at coupling `-1` the witness
four-point function is `-1 < 0`, so the truncated
quartic-cumulant family is not a positive-measure moment
family in general. -/
theorem quarticMoment_positivity_kill :
    quarticMoment (fun _ _ : Unit => (0 : ℝ))
        (fun _ _ _ _ : Unit => (1 : ℝ)) (-1)
        [(), (), (), ()]
      = -1
    ∧ ¬ 0 ≤ quarticMoment (fun _ _ : Unit => (0 : ℝ))
        (fun _ _ _ _ : Unit => (1 : ℝ)) (-1)
        [(), (), (), ()] := by
  rw [quarticMoment_unit_witness]
  norm_num

/-! ## The contact cumulant at the continuum seat -/

theorem schwartz_abs_le_mass (f : SchwartzTest4)
    (x : Fin 4 → ℝ) :
    |f x| ≤ schwartzSeminormMass f := by
  have h1 := schwartz_norm_le_seminorm f x
  rw [Real.norm_eq_abs] at h1
  refine le_trans h1 ?_
  unfold schwartzSeminormMass
  have h2 := apply_nonneg
    (SchwartzMap.seminorm ℝ
      ((volume : Measure (Fin 4 → ℝ)).integrablePower) 0) f
  linarith

/-- The local contact cumulant: the interaction vertex
`κ(f,g,h,i) = ∫ f g h i` over spacetime. -/
noncomputable def contactCumulant
    (f g h i : SchwartzTest4) : ℝ :=
  ∫ x, f x * g x * h x * i x

theorem contact_integrable (f g h i : SchwartzTest4) :
    Integrable (fun x => f x * g x * h x * i x) := by
  have hbound : ∀ x : Fin 4 → ℝ,
      ‖g x * h x * i x‖
        ≤ schwartzSeminormMass g
            * schwartzSeminormMass h
            * schwartzSeminormMass i := by
    intro x
    rw [norm_mul, norm_mul, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul
      (mul_le_mul (schwartz_abs_le_mass g x)
        (schwartz_abs_le_mass h x) (abs_nonneg _)
        (schwartzSeminormMass_nonneg g))
      (schwartz_abs_le_mass i x) (abs_nonneg _)
      (mul_nonneg (schwartzSeminormMass_nonneg g)
        (schwartzSeminormMass_nonneg h))
  have hcont : AEStronglyMeasurable
      (fun x => g x * h x * i x)
      (volume : Measure (Fin 4 → ℝ)) :=
    (((schwartz_continuous g).mul
      (schwartz_continuous h)).mul
      (schwartz_continuous i)).aestronglyMeasurable
  have hint := (schwartz_integrable f).bdd_mul hcont
    (Filter.Eventually.of_forall hbound)
  refine hint.congr (Filter.Eventually.of_forall fun x => ?_)
  ring

theorem contact_swap_head (f g h i : SchwartzTest4) :
    contactCumulant f g h i = contactCumulant g f h i := by
  unfold contactCumulant
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem contact_swap_middle (f g h i : SchwartzTest4) :
    contactCumulant f g h i = contactCumulant f h g i := by
  unfold contactCumulant
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem contact_swap_last (f g h i : SchwartzTest4) :
    contactCumulant f g h i = contactCumulant f g i h := by
  unfold contactCumulant
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem contact_head_zero (g h i : SchwartzTest4) :
    contactCumulant 0 g h i = 0 := by
  unfold contactCumulant
  simp

theorem contact_head_add (f₁ f₂ g h i : SchwartzTest4) :
    contactCumulant (f₁ + f₂) g h i
      = contactCumulant f₁ g h i
          + contactCumulant f₂ g h i := by
  unfold contactCumulant
  rw [← integral_add (contact_integrable f₁ g h i)
    (contact_integrable f₂ g h i)]
  apply integral_congr_ae
  filter_upwards with x
  show (f₁ x + f₂ x) * g x * h x * i x
      = f₁ x * g x * h x * i x
          + f₂ x * g x * h x * i x
  ring

theorem contact_head_smul (c : ℝ) (f g h i : SchwartzTest4) :
    contactCumulant (c • f) g h i
      = c * contactCumulant f g h i := by
  unfold contactCumulant
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have hsmul : (c • f) x = c * f x := by simp
  rw [hsmul]
  ring

theorem contact_self_nonneg (f : SchwartzTest4) :
    0 ≤ contactCumulant f f f f := by
  unfold contactCumulant
  apply integral_nonneg
  intro x
  show 0 ≤ f x * f x * f x * f x
  nlinarith [sq_nonneg (f x * f x)]

theorem contact_self_eq_pow (f : SchwartzTest4) :
    contactCumulant f f f f = ∫ x, (f x) ^ 4 := by
  unfold contactCumulant
  apply integral_congr_ae
  filter_upwards with x
  ring

/-- E0 price of the contact vertex by L1 and seminorm
masses. -/
theorem contact_abs_le (f g h i : SchwartzTest4) :
    |contactCumulant f g h i|
      ≤ testL1 (fun x => f x)
          * (schwartzSeminormMass g
              * schwartzSeminormMass h
              * schwartzSeminormMass i) := by
  unfold contactCumulant
  refine le_trans abs_integral_le_integral_abs ?_
  refine le_trans
    (integral_mono_ae
      (contact_integrable f g h i).abs
      ((schwartz_integrable f).abs.const_mul
        (schwartzSeminormMass g
          * schwartzSeminormMass h
          * schwartzSeminormMass i))
      (Filter.Eventually.of_forall fun x => ?_)) ?_
  · have hg := schwartz_abs_le_mass g x
    have hh := schwartz_abs_le_mass h x
    have hi := schwartz_abs_le_mass i x
    have hprod :
        |g x| * |h x| * |i x|
          ≤ schwartzSeminormMass g
              * schwartzSeminormMass h
              * schwartzSeminormMass i :=
      mul_le_mul
        (mul_le_mul hg hh (abs_nonneg _)
          (schwartzSeminormMass_nonneg g))
        hi (abs_nonneg _)
        (mul_nonneg (schwartzSeminormMass_nonneg g)
          (schwartzSeminormMass_nonneg h))
    calc |f x * g x * h x * i x|
        = |f x| * (|g x| * |h x| * |i x|) := by
          rw [abs_mul, abs_mul, abs_mul]
          ring
      _ ≤ |f x|
            * (schwartzSeminormMass g
                * schwartzSeminormMass h
                * schwartzSeminormMass i) :=
          mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
      _ = (schwartzSeminormMass g
              * schwartzSeminormMass h
              * schwartzSeminormMass i) * |f x| := by
          ring
  · rw [integral_const_mul]
    apply le_of_eq
    unfold testL1
    ring

/-- E0 price of the contact vertex by seminorm masses
only. -/
theorem contact_tempered_abs_le (f g h i : SchwartzTest4) :
    |contactCumulant f g h i|
      ≤ schwartzTemperateConstant
          * (schwartzSeminormMass f
              * schwartzSeminormMass g
              * schwartzSeminormMass h
              * schwartzSeminormMass i) := by
  refine le_trans (contact_abs_le f g h i) ?_
  have hmass0 :
      0 ≤ schwartzSeminormMass g
          * schwartzSeminormMass h
          * schwartzSeminormMass i :=
    mul_nonneg
      (mul_nonneg (schwartzSeminormMass_nonneg g)
        (schwartzSeminormMass_nonneg h))
      (schwartzSeminormMass_nonneg i)
  calc testL1 (fun x => f x)
        * (schwartzSeminormMass g
            * schwartzSeminormMass h
            * schwartzSeminormMass i)
      ≤ (schwartzTemperateConstant
            * schwartzSeminormMass f)
          * (schwartzSeminormMass g
              * schwartzSeminormMass h
              * schwartzSeminormMass i) :=
        mul_le_mul_of_nonneg_right
          (schwartz_testL1_le f) hmass0
    _ = schwartzTemperateConstant
          * (schwartzSeminormMass f
              * schwartzSeminormMass g
              * schwartzSeminormMass h
              * schwartzSeminormMass i) := by
        ring

/-- The contact vertex is reflection invariant. -/
theorem contact_reflect (f g h i : SchwartzTest4) :
    contactCumulant (schwartzReflect f)
        (schwartzReflect g) (schwartzReflect h)
        (schwartzReflect i)
      = contactCumulant f g h i := by
  unfold contactCumulant
  calc ∫ x, schwartzReflect f x * schwartzReflect g x
          * schwartzReflect h x * schwartzReflect i x
      = ∫ x, (fun y => f y * g y * h y * i y)
          (reflPoint x) := by
        apply integral_congr_ae
        filter_upwards with x
        simp [schwartzReflect_apply]
    _ = ∫ x, f x * g x * h x * i x :=
        integral_reflPoint_comp
          (contact_integrable f g h i).aestronglyMeasurable

/-- **Locality kill, reflected:** the contact vertex
vanishes in the reflected four-point assembly for
positive-time supports -- reflected and unreflected
supports are disjoint. -/
theorem contact_reflected_pair_zero (f g : SchwartzTest4)
    (hf : ∀ x, f x ≠ 0 → 0 < x 0) :
    contactCumulant (schwartzReflect f)
        (schwartzReflect g) f g = 0 := by
  unfold contactCumulant
  have hpoint : ∀ x : Fin 4 → ℝ,
      schwartzReflect f x * schwartzReflect g x
          * f x * g x = 0 := by
    intro x
    have hprod : schwartzReflect f x * f x = 0 := by
      by_cases hf0 : f x = 0
      · rw [hf0]; simp
      · by_cases hΘ : schwartzReflect f x = 0
        · rw [hΘ]; simp
        · exfalso
          have hpos := hf x hf0
          have hΘ' : f (reflPoint x) ≠ 0 := by
            rwa [schwartzReflect_apply] at hΘ
          have hneg := hf (reflPoint x) hΘ'
          have hrefl : (reflPoint x) 0 = -x 0 := by
            simp [reflPoint]
          rw [hrefl] at hneg
          linarith
    linear_combination (schwartzReflect g x * g x) * hprod
  calc ∫ x, schwartzReflect f x * schwartzReflect g x
          * f x * g x
      = ∫ _x : Fin 4 → ℝ, (0 : ℝ) :=
        integral_congr_ae
          (Filter.Eventually.of_forall hpoint)
    _ = 0 := by simp

/-- **Locality kill, separated:** the contact vertex
vanishes under cross time separation -- a local vertex
cannot join separated supports. -/
theorem contact_separation_zero (f g h i : SchwartzTest4)
    {R : ℝ} (hR : 0 < R)
    (hsep : ∀ x y, f x ≠ 0 → h y ≠ 0 →
      R ≤ |x 0 - y 0|) :
    contactCumulant f g h i = 0 := by
  unfold contactCumulant
  have hpoint : ∀ x : Fin 4 → ℝ,
      f x * g x * h x * i x = 0 := by
    intro x
    by_cases hf0 : f x = 0
    · rw [hf0]; simp
    · by_cases hh0 : h x = 0
      · rw [hh0]; simp
      · exfalso
        have hle := hsep x x hf0 hh0
        simp at hle
        linarith
  calc ∫ x, f x * g x * h x * i x
      = ∫ _x : Fin 4 → ℝ, (0 : ℝ) :=
        integral_congr_ae
          (Filter.Eventually.of_forall hpoint)
    _ = 0 := by simp

/-! ## The interacting Schwartz Schwinger family -/

/-- The interacting n-point Schwartz Schwinger function:
quartic-cumulant moment of the smeared two-point form
with the local contact vertex, at coupling `lam`. -/
noncomputable def schwartzInteracting (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (lam : ℝ)
    (L : List SchwartzTest4) : ℝ :=
  quarticMoment (schwartzSmeared w k) contactCumulant lam L

theorem schwartzInteracting_nil (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (lam : ℝ) :
    schwartzInteracting w k lam [] = 1 :=
  quarticMoment_nil _ _ _

theorem schwartzInteracting_one (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (lam : ℝ) (f : SchwartzTest4) :
    schwartzInteracting w k lam [f] = 0 :=
  quarticMoment_singleton _ _ _ _

theorem schwartzInteracting_two (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (lam : ℝ)
    (f g : SchwartzTest4) :
    schwartzInteracting w k lam [f, g]
      = schwartzSmeared w k f g :=
  quarticMoment_pair _ _ _ _ _

theorem schwartzInteracting_three (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (lam : ℝ)
    (f g h : SchwartzTest4) :
    schwartzInteracting w k lam [f, g, h] = 0 :=
  quarticMoment_triple _ _ _ _ _ _

/-- **Interacting four-point function, exact:** Wick
pairings plus `λ ∫ f g h i`. -/
theorem schwartzInteracting_four (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (lam : ℝ)
    (f g h i : SchwartzTest4) :
    schwartzInteracting w k lam [f, g, h, i]
      = schwartzSmeared w k f g * schwartzSmeared w k h i
          + schwartzSmeared w k f h
              * schwartzSmeared w k g i
          + schwartzSmeared w k f i
              * schwartzSmeared w k g h
          + lam * contactCumulant f g h i :=
  quarticMoment_four _ (fun a b c d =>
    ⟨contact_swap_middle a b c d,
     contact_swap_last a b c d⟩) lam f g h i

theorem schwartzInteracting_odd (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (lam : ℝ)
    (L : List SchwartzTest4) (hL : Odd L.length) :
    schwartzInteracting w k lam L = 0 :=
  quarticMoment_odd _ _ _ L hL

theorem schwartzInteracting_head_zero (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (lam : ℝ)
    (L : List SchwartzTest4) :
    schwartzInteracting w k lam (0 :: L) = 0 :=
  quarticMoment_head_zero
    (fun g => schwartzSmeared_zero_left k g)
    (fun a b c => contact_head_zero a b c) L

theorem schwartzInteracting_head_add {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (lam : ℝ) (f₁ f₂ : SchwartzTest4)
    (L : List SchwartzTest4) :
    schwartzInteracting w k lam ((f₁ + f₂) :: L)
      = schwartzInteracting w k lam (f₁ :: L)
          + schwartzInteracting w k lam (f₂ :: L) :=
  quarticMoment_head_add
    (fun g => schwartzSmeared_add_left hw k hsum f₁ f₂ g)
    (fun a b c => contact_head_add f₁ f₂ a b c) L

theorem schwartzInteracting_head_smul (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (lam c : ℝ) (f : SchwartzTest4)
    (L : List SchwartzTest4) :
    schwartzInteracting w k lam ((c • f) :: L)
      = c * schwartzInteracting w k lam (f :: L) :=
  quarticMoment_head_smul
    (fun g => schwartzSmeared_smul_left k c f g)
    (fun a b d => contact_head_smul c f a b d) L

/-- At zero coupling the interacting family is exactly
the Gaussian family of ledger 345. -/
theorem schwartzInteracting_zero_coupling (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (L : List SchwartzTest4) :
    schwartzInteracting w k 0 L
      = schwartzSchwinger w k L :=
  quarticMoment_zero_coupling _ _ L

/-- **Non-Gaussian self four-point function:**
`3 (S₂(f,f))² + λ ∫ f⁴`. -/
theorem schwartzInteracting_self_four (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (lam : ℝ) (f : SchwartzTest4) :
    schwartzInteracting w k lam [f, f, f, f]
      = 3 * (schwartzSmeared w k f f) ^ 2
          + lam * ∫ x, (f x) ^ 4 := by
  unfold schwartzInteracting
  rw [quarticMoment_self_four, contact_self_eq_pow]

theorem schwartzInteracting_self_four_gt (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (f : SchwartzTest4) (hf : 0 < ∫ x, (f x) ^ 4) :
    3 * (schwartzSmeared w k f f) ^ 2
      < schwartzInteracting w k lam [f, f, f, f] := by
  rw [schwartzInteracting_self_four]
  have hpos : 0 < lam * ∫ x, (f x) ^ 4 :=
    mul_pos hlam hf
  linarith

theorem schwartzInteracting_self_six (w : ℕ → ℝ)
    (k : ℕ → Fin 3 → ℝ) (lam : ℝ) (f : SchwartzTest4) :
    schwartzInteracting w k lam [f, f, f, f, f, f]
      = 15 * (schwartzSmeared w k f f) ^ 3
          + 15 * lam * contactCumulant f f f f
              * schwartzSmeared w k f f :=
  quarticMoment_self_six _ _ _ _

/-- **E0 temperedness at every degree** for the
interacting family: one constant prices every n-point
function by the seminorm masses of its arguments. -/
theorem schwartzInteracting_tempered {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (lam : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : List SchwartzTest4) (M : ℝ),
      0 ≤ M → (∀ f ∈ L, schwartzSeminormMass f ≤ M) →
      |schwartzInteracting w k lam L|
        ≤ (Nat.factorial L.length : ℝ)
            * (max 1 (C * (1 + M ^ 4))) ^ L.length := by
  obtain ⟨CB, hCB, hBbound⟩ :=
    schwartzSmeared_tempered hw k hsum
  set A : ℝ := max CB schwartzTemperateConstant with hAdef
  have hA : 0 ≤ A :=
    le_trans hCB (le_max_left _ _)
  refine ⟨1 + (2 + |lam|) * A, by
    have h1 : 0 ≤ (2 + |lam|) * A :=
      mul_nonneg (by positivity) hA
    linarith, fun L M hM hLM => ?_⟩
  set K : ℝ := max (CB * M ^ 2)
    (schwartzTemperateConstant * M ^ 4) with hKdef
  have hK0 : 0 ≤ K :=
    le_trans (mul_nonneg hCB (pow_nonneg hM 2))
      (le_max_left _ _)
  have hBlist : ∀ a ∈ L, ∀ b ∈ L,
      |schwartzSmeared w k a b| ≤ K := by
    intro a ha b hb
    refine le_trans (hBbound a b) ?_
    refine le_trans ?_ (le_max_left _ _)
    calc CB * schwartzSeminormMass a
            * schwartzSeminormMass b
        ≤ CB * M * M :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (hLM a ha) hCB)
            (hLM b hb) (schwartzSeminormMass_nonneg b)
            (mul_nonneg hCB
              (le_trans (schwartzSeminormMass_nonneg a)
                (hLM a ha)))
      _ = CB * M ^ 2 := by ring
  have hκlist : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, ∀ d ∈ L,
      |contactCumulant a b c d| ≤ K := by
    intro a ha b hb c hc d hd
    refine le_trans (contact_tempered_abs_le a b c d) ?_
    refine le_trans ?_ (le_max_right _ _)
    have hprod :
        schwartzSeminormMass a * schwartzSeminormMass b
            * schwartzSeminormMass c
            * schwartzSeminormMass d
          ≤ M ^ 4 := by
      calc schwartzSeminormMass a * schwartzSeminormMass b
              * schwartzSeminormMass c
              * schwartzSeminormMass d
          ≤ M * M * M * M :=
            mul_le_mul
              (mul_le_mul
                (mul_le_mul (hLM a ha) (hLM b hb)
                  (schwartzSeminormMass_nonneg b)
                  (le_trans (schwartzSeminormMass_nonneg a)
                    (hLM a ha)))
                (hLM c hc) (schwartzSeminormMass_nonneg c)
                (mul_nonneg
                  (le_trans (schwartzSeminormMass_nonneg a)
                    (hLM a ha))
                  (le_trans (schwartzSeminormMass_nonneg b)
                    (hLM b hb))))
              (hLM d hd) (schwartzSeminormMass_nonneg d)
              (mul_nonneg
                (mul_nonneg
                  (le_trans (schwartzSeminormMass_nonneg a)
                    (hLM a ha))
                  (le_trans (schwartzSeminormMass_nonneg b)
                    (hLM b hb)))
                (le_trans (schwartzSeminormMass_nonneg c)
                  (hLM c hc)))
        _ = M ^ 4 := by ring
    exact mul_le_mul_of_nonneg_left hprod
      schwartzTemperateConstant_nonneg
  have hgen :
      |quarticMoment (schwartzSmeared w k)
          contactCumulant lam L|
        ≤ (Nat.factorial L.length : ℝ)
            * (1 + 2 * K + |lam| * K) ^ L.length :=
    quarticMoment_abs_le hK0 L hBlist hκlist
  refine le_trans hgen ?_
  have hKle : K ≤ A * (1 + M ^ 4) := by
    refine max_le ?_ ?_
    · exact mul_le_mul (le_max_left _ _)
        (by nlinarith [sq_nonneg (M ^ 2 - 1 / 2)])
        (pow_nonneg hM 2) hA
    · exact mul_le_mul (le_max_right _ _)
        (by have h4 : (0 : ℝ) ≤ M ^ 4 :=
              pow_nonneg hM 4
            linarith)
        (pow_nonneg hM 4) hA
  have hbase :
      1 + 2 * K + |lam| * K
        ≤ max 1 ((1 + (2 + |lam|) * A) * (1 + M ^ 4)) := by
    refine le_trans ?_ (le_max_right _ _)
    have hmul : (2 + |lam|) * K
        ≤ (2 + |lam|) * (A * (1 + M ^ 4)) :=
      mul_le_mul_of_nonneg_left hKle (by positivity)
    have h4 : (0 : ℝ) ≤ M ^ 4 := pow_nonneg hM 4
    nlinarith [hmul, h4,
      mul_nonneg (show (0 : ℝ) ≤ 2 + |lam| by positivity)
        hA]
  have hbase0 : (0 : ℝ) ≤ 1 + 2 * K + |lam| * K := by
    have h1 : 0 ≤ |lam| * K :=
      mul_nonneg (abs_nonneg lam) hK0
    linarith
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hbase0 hbase L.length)
    (by positivity)

/-- **E2 reflection positivity at the four-point seat**
for the interacting family: the local vertex vanishes in
the reflected assembly, so the Gaussian positivity of
ledger 347 survives the interaction. -/
theorem schwartzInteracting_reflected_four_nonneg
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (lam : ℝ) (f g : SchwartzTest4)
    (hf : ∀ x, f x ≠ 0 → 0 < x 0)
    (hg : ∀ x, g x ≠ 0 → 0 < x 0) :
    0 ≤ schwartzInteracting w k lam
        [schwartzReflect f, schwartzReflect g, f, g] := by
  rw [schwartzInteracting_four,
    contact_reflected_pair_zero f g hf]
  have h := schwartzSchwinger_reflected_four_nonneg
    hw k hsum f g hf hg
  rw [schwartzSchwinger_four] at h
  simp only [mul_zero, add_zero]
  linarith

/-- **E4 clustering at the four-point seat** for the
interacting family: under time separation the local
vertex vanishes and the defect bound of ledger 345
survives unchanged. -/
theorem schwartzInteracting_four_clustering_separation
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (lam : ℝ) (f g h i : SchwartzTest4) {R : ℝ}
    (hR : 0 < R)
    (hfh : ∀ x y, f x ≠ 0 → h y ≠ 0 → R ≤ |x 0 - y 0|)
    (hgi : ∀ x y, g x ≠ 0 → i y ≠ 0 → R ≤ |x 0 - y 0|)
    (hfi : ∀ x y, f x ≠ 0 → i y ≠ 0 → R ≤ |x 0 - y 0|)
    (hgh : ∀ x y, g x ≠ 0 → h y ≠ 0 → R ≤ |x 0 - y 0|) :
    |schwartzInteracting w k lam [f, g, h, i]
        - schwartzSmeared w k f g
            * schwartzSmeared w k h i|
      ≤ 2 * (testL1 (fun x => f x) * testL1 (fun x => g x)
            * testL1 (fun x => h x)
            * testL1 (fun x => i x))
          * ((∑' m, continuumModeWeight w k m)
              * Real.exp (-R)) ^ 2 := by
  rw [schwartzInteracting_four,
    contact_separation_zero f g h i hR hfh]
  have h345 := schwartzSchwinger_four_defect_separation
    hw k hsum f g h i hfh hgi hfi hgh
  rw [schwartzSchwinger_four] at h345
  simp only [mul_zero, add_zero]
  exact h345

/-- **n-point reflection invariance** for the interacting
family at every degree. -/
theorem schwartzInteracting_reflect_map {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (lam : ℝ) (L : List SchwartzTest4) :
    schwartzInteracting w k lam (L.map schwartzReflect)
      = schwartzInteracting w k lam L :=
  quarticMoment_map_invariant schwartzReflect
    (fun a b =>
      schwartzSmeared_reflect_reflect hw k hsum a b)
    (fun a b c d => contact_reflect a b c d) L

/-- Seat statement: interacting continuum construction --
vacuum, odd vanishing, two- and four-point forms with
the connected contact term, E0 tempering at every
degree, head multilinearity, E2 reflected four-point
positivity, E4 four-point clustering, n-point reflection
invariance, the non-Gaussian self four-point function,
zero-coupling reduction to the Gaussian family, with
the E1 rotation kill on its face. -/
theorem schwartz_interacting_continuum_seat {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (lam : ℝ) :
    schwartzInteracting w k lam [] = 1
    ∧ (∀ L : List SchwartzTest4, Odd L.length →
        schwartzInteracting w k lam L = 0)
    ∧ (∀ f g : SchwartzTest4,
        schwartzInteracting w k lam [f, g]
          = schwartzSmeared w k f g)
    ∧ (∀ f g h i : SchwartzTest4,
        schwartzInteracting w k lam [f, g, h, i]
          = schwartzSmeared w k f g
                * schwartzSmeared w k h i
              + schwartzSmeared w k f h
                  * schwartzSmeared w k g i
              + schwartzSmeared w k f i
                  * schwartzSmeared w k g h
              + lam * contactCumulant f g h i)
    ∧ (∃ C : ℝ, 0 ≤ C
        ∧ ∀ (L : List SchwartzTest4) (M : ℝ),
          0 ≤ M → (∀ f ∈ L, schwartzSeminormMass f ≤ M) →
          |schwartzInteracting w k lam L|
            ≤ (Nat.factorial L.length : ℝ)
                * (max 1 (C * (1 + M ^ 4))) ^ L.length)
    ∧ (∀ (f₁ f₂ : SchwartzTest4) (L : List SchwartzTest4),
        schwartzInteracting w k lam ((f₁ + f₂) :: L)
          = schwartzInteracting w k lam (f₁ :: L)
              + schwartzInteracting w k lam (f₂ :: L))
    ∧ (∀ f g : SchwartzTest4,
        (∀ x, f x ≠ 0 → 0 < x 0) →
        (∀ x, g x ≠ 0 → 0 < x 0) →
        0 ≤ schwartzInteracting w k lam
            [schwartzReflect f, schwartzReflect g, f, g])
    ∧ (∀ L : List SchwartzTest4,
        schwartzInteracting w k lam (L.map schwartzReflect)
          = schwartzInteracting w k lam L)
    ∧ (∀ f : SchwartzTest4,
        schwartzInteracting w k lam [f, f, f, f]
          = 3 * (schwartzSmeared w k f f) ^ 2
              + lam * ∫ x, (f x) ^ 4)
    ∧ (∀ L : List SchwartzTest4,
        schwartzInteracting w k 0 L
          = schwartzSchwinger w k L)
    ∧ spectralBesselKernel (fun _ : Fin 1 => 1)
          (fun _ : Fin 1 => ![1, 0, 0])
          ![0, Real.pi, 0, 0] ![0, 0, 0, 0]
        ≠ spectralBesselKernel (fun _ : Fin 1 => 1)
          (fun _ : Fin 1 => ![1, 0, 0])
          ![0, 0, Real.pi, 0] ![0, 0, 0, 0] :=
  ⟨schwartzInteracting_nil w k lam,
   fun L hL => schwartzInteracting_odd w k lam L hL,
   fun f g => schwartzInteracting_two w k lam f g,
   fun f g h i => schwartzInteracting_four w k lam f g h i,
   schwartzInteracting_tempered hw k hsum lam,
   fun f₁ f₂ L =>
     schwartzInteracting_head_add hw k hsum lam f₁ f₂ L,
   fun f g hf hg =>
     schwartzInteracting_reflected_four_nonneg
       hw k hsum lam f g hf hg,
   fun L => schwartzInteracting_reflect_map hw k hsum lam L,
   fun f => schwartzInteracting_self_four w k lam f,
   fun L => schwartzInteracting_zero_coupling w k L,
   schwartz_seat_not_rotation_covariant⟩

end ThetLogos
