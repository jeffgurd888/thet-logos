import ThetLogos.NPointSchwartzSchwingerAssemblySeatPin

/-!
# Ledger 346 — general n-point permutation symmetry
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledger 345 named general permutation symmetry of the
moment as frontier: the Wick moment was defined by
head-pairing recursion, so symmetry in its arguments was
not on its face. This brick proves it outright, fence on
its face:

* The erase-sum -- sum over positions of a term depending
  on the element at the position and the list with it
  erased -- is permutation invariant whenever the term
  depends only on the permutation class of the erased
  list.
* The double erase-sum over ordered pairs of distinct
  positions is symmetric outright, for any term: erasing
  two positions in either order leaves the same list.
* Head swap outright: for a symmetric pairing form,
  swapping the first two arguments does not change the
  Wick moment, by the double erase-sum symmetry.
* **General n-point permutation symmetry outright:** for
  a symmetric pairing form, the Wick moment is invariant
  under every permutation of its arguments, by strong
  induction on length through the erase-sum. Adjacent
  swap anywhere, reversal, append commutation, head to
  tail, and multilinearity at any position (zero, add,
  smul) follow.
* **E3 at every degree:** the n-point Schwartz Schwinger
  function of ledger 345 is invariant under every
  permutation of its test-function arguments, with
  multilinearity at any position.
* Kills at full volume: symmetry of the pairing is
  necessary -- an asymmetric form has permuted lists with
  different moments, and permutation symmetry of the
  family is exactly symmetry of the pairing; the family
  is Gaussian, `S₄(f,f,f,f) = 3 (S₂(f,f))²`, so NOT
  interacting; Euclidean covariance is NOT bought -- the
  single-mode rotation witness of ledger 338 stands, so
  E1 fails.

FENCE ON ITS FACE: free Gaussian Wick family over real
Schwartz test functions at the countable-mode spectral
seat only. No interacting field, no OS bundle inhabited,
no represented-theory mass gap, NOT continuum
QFT/Yang--Mills/Clay. Reflection of a Schwartz test
function as a Schwartz argument is frontier, named not
claimed.
FRONTIER: profile general-position RP, interacting
continuum construction, reflected-argument assembly.
-/
open MeasureTheory Filter Topology
open scoped SchwartzMap
namespace ThetLogos

/-! ## The erase-sum and its permutation invariance -/

/-- Erase-sum: sum over positions, term depends on the
element at the position and the list with it erased. -/
def eraseSum {α : Type*} (φ : α → List α → ℝ)
    (L : List α) : ℝ :=
  ∑ i : Fin L.length, φ (L.get i) (L.eraseIdx i.val)

theorem eraseSum_nil {α : Type*} (φ : α → List α → ℝ) :
    eraseSum φ [] = 0 := by
  simp [eraseSum]

theorem eraseSum_cons {α : Type*} (φ : α → List α → ℝ)
    (x : α) (L : List α) :
    eraseSum φ (x :: L)
      = φ x L
        + eraseSum (fun y M => φ y (x :: M)) L := by
  unfold eraseSum
  simp only [List.length_cons]
  rw [Fin.sum_univ_succ]
  simp [List.eraseIdx_cons_succ]


theorem eraseSum_congr {α : Type*} {φ ψ : α → List α → ℝ}
    (h : ∀ x M, φ x M = ψ x M) (L : List α) :
    eraseSum φ L = eraseSum ψ L := by
  unfold eraseSum
  exact Finset.sum_congr rfl fun i _ => h _ _

theorem eraseSum_add {α : Type*} (φ ψ : α → List α → ℝ)
    (L : List α) :
    eraseSum (fun x M => φ x M + ψ x M) L
      = eraseSum φ L + eraseSum ψ L := by
  unfold eraseSum
  exact Finset.sum_add_distrib

theorem eraseSum_perm {α : Type*} {φ : α → List α → ℝ}
    (hφ : ∀ x M M', List.Perm M M' → φ x M = φ x M')
    {L L' : List α} (h : List.Perm L L') :
    eraseSum φ L = eraseSum φ L' := by
  induction h generalizing φ with
  | nil => rfl
  | cons x h ih =>
      rw [eraseSum_cons, eraseSum_cons, hφ x _ _ h]
      congr 1
      exact ih (fun y M M' hM =>
        hφ y _ _ (List.Perm.cons x hM))
  | swap x y l =>
      simp only [eraseSum_cons]
      have hsum :
          eraseSum (fun z M => φ z (y :: x :: M)) l
            = eraseSum (fun z M => φ z (x :: y :: M)) l := by
        unfold eraseSum
        apply Finset.sum_congr rfl
        intro i _
        exact hφ _ _ _ (List.Perm.swap x y _)
      rw [hsum]
      ring
  | trans _ _ ih1 ih2 =>
      exact (ih1 hφ).trans (ih2 hφ)

theorem eraseSum_eraseSum_comm {α : Type*}
    (φ : α → α → List α → ℝ) (L : List α) :
    eraseSum (fun x M =>
        eraseSum (fun y N => φ x y N) M) L
      = eraseSum (fun y M =>
          eraseSum (fun x N => φ x y N) M) L := by
  induction L generalizing φ with
  | nil => simp [eraseSum_nil]
  | cons c L ih =>
      have hexp : ∀ ψ : α → α → List α → ℝ,
          eraseSum (fun x M =>
              eraseSum (fun y N => ψ x y N) M) (c :: L)
            = eraseSum (fun y N => ψ c y N) L
              + (eraseSum (fun x M => ψ x c M) L
                + eraseSum (fun x M =>
                    eraseSum (fun y N =>
                      ψ x y (c :: N)) M) L) := by
        intro ψ
        rw [eraseSum_cons]
        congr 1
        have h1 : (fun x M =>
              eraseSum (fun y N => ψ x y N) (c :: M))
            = (fun x M => ψ x c M
                + eraseSum (fun y N =>
                    ψ x y (c :: N)) M) := by
          funext x M
          exact eraseSum_cons _ c M
        rw [h1, eraseSum_add]
      rw [hexp, hexp]
      have hD := ih (fun x y N => φ x y (c :: N))
      linarith [hD]


theorem mul_eraseSum {α : Type*} (c : ℝ)
    (φ : α → List α → ℝ) (L : List α) :
    c * eraseSum φ L
      = eraseSum (fun x M => c * φ x M) L := by
  unfold eraseSum
  rw [Finset.mul_sum]

theorem wickMoment_cons_eraseSum {α : Type*}
    (B : α → α → ℝ) (a : α) (L : List α) :
    wickMoment B (a :: L)
      = eraseSum (fun z M => B a z * wickMoment B M) L :=
  wickMoment_cons B a L

/-- **Head swap.** For a symmetric pairing form, swapping
the first two arguments does not change the Wick moment.
The double erase-sum over ordered pairs of distinct
positions is symmetric outright. -/
theorem wickMoment_swap_head {α : Type*}
    {B : α → α → ℝ} (hB : ∀ x y, B x y = B y x)
    (a b : α) (L : List α) :
    wickMoment B (a :: b :: L)
      = wickMoment B (b :: a :: L) := by
  have expand : ∀ a b : α,
      wickMoment B (a :: b :: L)
        = B a b * wickMoment B L
          + eraseSum (fun z M =>
              eraseSum (fun w N =>
                B a z * (B b w * wickMoment B N)) M) L := by
    intro a b
    calc wickMoment B (a :: b :: L)
        = eraseSum (fun z M =>
            B a z * wickMoment B M) (b :: L) :=
          wickMoment_cons_eraseSum B a (b :: L)
      _ = B a b * wickMoment B L
            + eraseSum (fun z M =>
                B a z * wickMoment B (b :: M)) L :=
          eraseSum_cons _ b L
      _ = B a b * wickMoment B L
            + eraseSum (fun z M =>
                eraseSum (fun w N =>
                  B a z * (B b w * wickMoment B N)) M) L := by
          congr 1
          apply eraseSum_congr
          intro z M
          rw [wickMoment_cons_eraseSum, mul_eraseSum]
  rw [expand a b, expand b a, hB a b]
  congr 1
  have hD := eraseSum_eraseSum_comm
    (fun z w N => B a z * (B b w * wickMoment B N)) L
  rw [hD]
  apply eraseSum_congr
  intro w M
  apply eraseSum_congr
  intro z N
  ring


theorem eraseSum_congr_erase_length {α : Type*}
    {φ ψ : α → List α → ℝ} (L : List α)
    (h : ∀ z M, M.length = L.length - 1 → φ z M = ψ z M) :
    eraseSum φ L = eraseSum ψ L := by
  unfold eraseSum
  apply Finset.sum_congr rfl
  intro i _
  apply h
  have h1 := List.length_eraseIdx_of_lt i.isLt
  omega

/-- **General n-point permutation symmetry, generic.**
For a symmetric pairing form, the Wick moment is
invariant under every permutation of its arguments. -/
theorem wickMoment_perm {α : Type*}
    {B : α → α → ℝ} (hB : ∀ x y, B x y = B y x)
    {L L' : List α} (h : List.Perm L L') :
    wickMoment B L = wickMoment B L' := by
  have key : ∀ n : ℕ, ∀ L L' : List α,
      L.length = n → List.Perm L L' →
      wickMoment B L = wickMoment B L' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        intro L L' hlen h
        induction h with
        | nil => rfl
        | cons x h ihperm =>
            rename_i _ _ _ l1 l2
            -- truncated pairing sum, respecting perm outright
            set φ : α → List α → ℝ :=
              fun z M => B x z * wickMoment B M with hφdef
            set φt : α → List α → ℝ :=
              fun z M => if M.length ≤ l1.length - 1
                then B x z * wickMoment B M else 0 with hφtdef
            have hrespect : ∀ z M M', List.Perm M M' →
                φt z M = φt z M' := by
              intro z M M' hM
              have hlenM : M.length = M'.length :=
                hM.length_eq
              by_cases hle : M.length ≤ l1.length - 1
              · have hle' : M'.length ≤ l1.length - 1 := by
                  omega
                simp only [hφtdef, ite_eq_left hle, ite_eq_left hle']
                congr 1
                have hlt : M.length < n := by
                  simp only [List.length_cons] at hlen
                  omega
                exact ih M.length hlt M M' rfl hM
              · have hle' : ¬ M'.length ≤ l1.length - 1 := by
                  omega
                simp only [hφtdef, ite_eq_right hle, ite_eq_right hle']
            have hL : eraseSum φ l1 = eraseSum φt l1 := by
              apply eraseSum_congr_erase_length
              intro z M hM
              simp only [hφdef, hφtdef, ite_eq_left (le_of_eq hM)]
            have hL' : eraseSum φ l2 = eraseSum φt l2 := by
              apply eraseSum_congr_erase_length
              intro z M hM
              have hlenLL : l1.length = l2.length :=
                h.length_eq
              have hle : M.length ≤ l1.length - 1 := by
                omega
              simp only [hφdef, hφtdef, ite_eq_left hle]
            rw [wickMoment_cons_eraseSum,
              wickMoment_cons_eraseSum]
            show eraseSum φ l1 = eraseSum φ l2
            rw [hL, hL']
            exact eraseSum_perm hrespect h
        | swap x y l =>
            exact wickMoment_swap_head hB y x l
        | trans h1 h2 ih1 ih2 =>
            exact (ih1 hlen).trans
              (ih2 (by rw [← hlen]; exact h1.length_eq.symm))
  exact key L.length L L' rfl h


theorem wickMoment_swap_adjacent {α : Type*}
    {B : α → α → ℝ} (hB : ∀ x y, B x y = B y x)
    (L₁ : List α) (a b : α) (L₂ : List α) :
    wickMoment B (L₁ ++ a :: b :: L₂)
      = wickMoment B (L₁ ++ b :: a :: L₂) :=
  wickMoment_perm hB
    ((List.Perm.swap b a L₂).append_left L₁)

theorem wickMoment_reverse {α : Type*}
    {B : α → α → ℝ} (hB : ∀ x y, B x y = B y x)
    (L : List α) :
    wickMoment B L.reverse = wickMoment B L :=
  wickMoment_perm hB L.reverse_perm

theorem wickMoment_append_comm {α : Type*}
    {B : α → α → ℝ} (hB : ∀ x y, B x y = B y x)
    (L₁ L₂ : List α) :
    wickMoment B (L₁ ++ L₂)
      = wickMoment B (L₂ ++ L₁) :=
  wickMoment_perm hB List.perm_append_comm

theorem wickMoment_cons_append {α : Type*}
    {B : α → α → ℝ} (hB : ∀ x y, B x y = B y x)
    (a : α) (L : List α) :
    wickMoment B (a :: L)
      = wickMoment B (L ++ [a]) :=
  wickMoment_perm hB
    (show List.Perm ([a] ++ L) (L ++ [a]) from
      List.perm_append_comm)

theorem wickMoment_middle {α : Type*}
    {B : α → α → ℝ} (hB : ∀ x y, B x y = B y x)
    (L₁ : List α) (a : α) (L₂ : List α) :
    wickMoment B (L₁ ++ a :: L₂)
      = wickMoment B (a :: (L₁ ++ L₂)) :=
  wickMoment_perm hB List.perm_middle

/-- Multilinearity at any position, zero: permutation
symmetry moves the slot to the head. -/
theorem wickMoment_middle_zero {α : Type*}
    {B : α → α → ℝ} (hB : ∀ x y, B x y = B y x)
    {z : α} (hz : ∀ g, B z g = 0)
    (L₁ L₂ : List α) :
    wickMoment B (L₁ ++ z :: L₂) = 0 := by
  rw [wickMoment_middle hB]
  exact wickMoment_head_zero hz _

theorem wickMoment_middle_add {α : Type*}
    {B : α → α → ℝ} (hB : ∀ x y, B x y = B y x)
    {f₁ f₂ f : α}
    (hf : ∀ g, B f g = B f₁ g + B f₂ g)
    (L₁ L₂ : List α) :
    wickMoment B (L₁ ++ f :: L₂)
      = wickMoment B (L₁ ++ f₁ :: L₂)
        + wickMoment B (L₁ ++ f₂ :: L₂) := by
  rw [wickMoment_middle hB, wickMoment_middle hB L₁ f₁ L₂,
    wickMoment_middle hB L₁ f₂ L₂]
  exact wickMoment_head_add hf _

theorem wickMoment_middle_smul {α : Type*}
    {B : α → α → ℝ} (hB : ∀ x y, B x y = B y x)
    {f₁ f : α} {c : ℝ}
    (hf : ∀ g, B f g = c * B f₁ g)
    (L₁ L₂ : List α) :
    wickMoment B (L₁ ++ f :: L₂)
      = c * wickMoment B (L₁ ++ f₁ :: L₂) := by
  rw [wickMoment_middle hB, wickMoment_middle hB L₁ f₁ L₂]
  exact wickMoment_head_smul hf _

/-- **Kill (symmetry of the pairing is necessary).**
An asymmetric pairing form has permuted lists with
different Wick moments. -/
theorem wickMoment_asymm_kill :
    ¬ ∀ L L' : List ℝ, List.Perm L L' →
      wickMoment (fun x _ => x) L
        = wickMoment (fun x _ => x) L' := by
  intro h
  have h1 := h [1, 0] [0, 1] (List.Perm.swap 0 1 [])
  simp [wickMoment_pair] at h1

/-- Permutation symmetry of the Wick family is exactly
symmetry of the pairing form. -/
theorem wickMoment_perm_iff_symm {α : Type*}
    {B : α → α → ℝ} :
    (∀ L L' : List α, List.Perm L L' →
        wickMoment B L = wickMoment B L')
      ↔ ∀ x y, B x y = B y x := by
  constructor
  · intro h x y
    have h1 := h [x, y] [y, x] (List.Perm.swap y x [])
    simpa [wickMoment_pair] using h1
  · intro hB L L' h
    exact wickMoment_perm hB h

/-! ## E3 permutation symmetry of the Schwartz
Schwinger family -/

/-- **E3 at every degree.** The n-point Schwartz
Schwinger function is invariant under every permutation
of its test-function arguments. -/
theorem schwartzSchwinger_perm {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    {L L' : List SchwartzTest4}
    (h : List.Perm L L') :
    schwartzSchwinger w k L
      = schwartzSchwinger w k L' :=
  wickMoment_perm
    (fun f g => schwartzSmeared_symm hw k hsum f g) h

theorem schwartzSchwinger_reverse {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (L : List SchwartzTest4) :
    schwartzSchwinger w k L.reverse
      = schwartzSchwinger w k L :=
  wickMoment_reverse
    (fun f g => schwartzSmeared_symm hw k hsum f g) L

theorem schwartzSchwinger_append_comm {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (L₁ L₂ : List SchwartzTest4) :
    schwartzSchwinger w k (L₁ ++ L₂)
      = schwartzSchwinger w k (L₂ ++ L₁) :=
  wickMoment_append_comm
    (fun f g => schwartzSmeared_symm hw k hsum f g) L₁ L₂

theorem schwartzSchwinger_swap_adjacent {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (L₁ : List SchwartzTest4) (f g : SchwartzTest4)
    (L₂ : List SchwartzTest4) :
    schwartzSchwinger w k (L₁ ++ f :: g :: L₂)
      = schwartzSchwinger w k (L₁ ++ g :: f :: L₂) :=
  wickMoment_swap_adjacent
    (fun f g => schwartzSmeared_symm hw k hsum f g) L₁ f g L₂

theorem schwartzSchwinger_cons_append {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (f : SchwartzTest4) (L : List SchwartzTest4) :
    schwartzSchwinger w k (f :: L)
      = schwartzSchwinger w k (L ++ [f]) :=
  wickMoment_cons_append
    (fun f g => schwartzSmeared_symm hw k hsum f g) f L

theorem schwartzSchwinger_middle {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (L₁ : List SchwartzTest4) (f : SchwartzTest4)
    (L₂ : List SchwartzTest4) :
    schwartzSchwinger w k (L₁ ++ f :: L₂)
      = schwartzSchwinger w k (f :: (L₁ ++ L₂)) :=
  wickMoment_middle
    (fun f g => schwartzSmeared_symm hw k hsum f g) L₁ f L₂

/-- Multilinearity at any position of the Schwinger
family: zero slot. -/
theorem schwartzSchwinger_middle_zero {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (L₁ L₂ : List SchwartzTest4) :
    schwartzSchwinger w k (L₁ ++ 0 :: L₂) = 0 := by
  rw [schwartzSchwinger_middle hw k hsum]
  exact schwartzSchwinger_head_zero w k _

theorem schwartzSchwinger_middle_add {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (f₁ f₂ : SchwartzTest4)
    (L₁ L₂ : List SchwartzTest4) :
    schwartzSchwinger w k (L₁ ++ (f₁ + f₂) :: L₂)
      = schwartzSchwinger w k (L₁ ++ f₁ :: L₂)
        + schwartzSchwinger w k (L₁ ++ f₂ :: L₂) := by
  rw [schwartzSchwinger_middle hw k hsum,
    schwartzSchwinger_middle hw k hsum L₁ f₁ L₂,
    schwartzSchwinger_middle hw k hsum L₁ f₂ L₂]
  exact schwartzSchwinger_head_add hw k hsum f₁ f₂ _

theorem schwartzSchwinger_middle_smul {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (c : ℝ) (f : SchwartzTest4)
    (L₁ L₂ : List SchwartzTest4) :
    schwartzSchwinger w k (L₁ ++ (c • f) :: L₂)
      = c * schwartzSchwinger w k (L₁ ++ f :: L₂) := by
  rw [schwartzSchwinger_middle hw k hsum,
    schwartzSchwinger_middle hw k hsum L₁ f L₂]
  exact schwartzSchwinger_head_smul w k c f _

/-- Seat statement: general n-point permutation symmetry
-- E3 at every degree, reversal, append commutation,
adjacent swap, multilinearity at any position, with the
Gaussian and E1 rotation kills on its face. -/
theorem schwartz_permutation_symmetry_seat {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k)) :
    (∀ L L' : List SchwartzTest4, List.Perm L L' →
        schwartzSchwinger w k L
          = schwartzSchwinger w k L')
    ∧ (∀ L : List SchwartzTest4,
        schwartzSchwinger w k L.reverse
          = schwartzSchwinger w k L)
    ∧ (∀ L₁ L₂ : List SchwartzTest4,
        schwartzSchwinger w k (L₁ ++ L₂)
          = schwartzSchwinger w k (L₂ ++ L₁))
    ∧ (∀ (f₁ f₂ : SchwartzTest4)
          (L₁ L₂ : List SchwartzTest4),
        schwartzSchwinger w k (L₁ ++ (f₁ + f₂) :: L₂)
          = schwartzSchwinger w k (L₁ ++ f₁ :: L₂)
            + schwartzSchwinger w k (L₁ ++ f₂ :: L₂))
    ∧ (∀ f : SchwartzTest4,
        schwartzSchwinger w k [f, f, f, f]
          = 3 * (schwartzSmeared w k f f) ^ 2)
    ∧ spectralBesselKernel (fun _ : Fin 1 => 1)
          (fun _ : Fin 1 => ![1, 0, 0])
          ![0, Real.pi, 0, 0] ![0, 0, 0, 0]
        ≠ spectralBesselKernel (fun _ : Fin 1 => 1)
          (fun _ : Fin 1 => ![1, 0, 0])
          ![0, 0, Real.pi, 0] ![0, 0, 0, 0] :=
  ⟨fun _L _L' h => schwartzSchwinger_perm hw k hsum h,
   fun L => schwartzSchwinger_reverse hw k hsum L,
   fun L₁ L₂ =>
     schwartzSchwinger_append_comm hw k hsum L₁ L₂,
   fun f₁ f₂ L₁ L₂ =>
     schwartzSchwinger_middle_add hw k hsum f₁ f₂ L₁ L₂,
   fun f => schwartzSchwinger_gaussian_kill w k f,
   schwartz_seat_not_rotation_covariant⟩

end ThetLogos
