import ThetLogos.InteractingContinuumConstructionSeatPin

/-!
# Ledger 354 — interacting permutation symmetry
NO CLAIM, dials 1/4, moved 0. Zero sorry.

A piece of the jigsaw on the continuum road: not a QFT, one
kernel-checked piece that fits the pieces before it.

Ledgers 349--353 named interacting permutation symmetry as
frontier: the interacting moment of ledger 349 is defined by
head recursion -- the head pairs with another argument or
joins an ordered triple through the quartic cumulant -- so
symmetry in its arguments (E3 for the interacting family)
was not on its face. This brick proves it outright, fence
on its face:

* **Erase-tuple slot swaps.** Double, triple, quadruple and
  sextuple erase-sums over ordered distinct positions are
  invariant under adjacent slot swaps outright, for any
  term: erasing positions in either order leaves the same
  rest list. Hence the quadruple erase-sum is invariant
  under rotation of its four slots and the sextuple
  erase-sum under swapping its two triple blocks.
* **Head swap outright.** For a symmetric pairing form and
  a cumulant symmetric under adjacent argument swaps,
  swapping the first two arguments does not change the
  interacting moment. The proof is the double expansion:
  expand the block containing the first head, then the
  block containing the second head in the rest, grouping
  by block relation -- paired together, paired separately,
  same quadruple, one paired and one in a quadruple,
  disjoint quadruples. Every group is manifestly symmetric
  by the slot swaps. No induction hypothesis is needed.
* **General n-point permutation symmetry outright:** the
  interacting moment is invariant under every permutation
  of its arguments, by strong induction on length through
  the erase-sum. Adjacent swap anywhere, reversal, append
  commutation, head to tail, and multilinearity at any
  position (zero, add, smul) follow.
* **E3 at every degree, interacting:** the interacting
  Schwartz Schwinger function of ledger 349 is invariant
  under every permutation of its test-function arguments,
  with multilinearity at any position. Together with
  ledger 349 this gives the interacting family E0, E2 at
  the four-point seat, E3 at every degree and E4 at the
  four-point seat, at this seat.
* Kills at full volume: symmetry of the pairing is
  necessary -- an asymmetric pairing has permuted lists
  with different moments already at two points; symmetry
  of the cumulant is necessary -- a head-weighted
  cumulant has permuted four-point lists with different
  moments; the family is NOT Gaussian, the self
  four-point function is `3 (S₂(f,f))² + λ ∫ f⁴`;
  Euclidean covariance is NOT bought -- the single-mode
  rotation witness of ledger 338 stands, so E1 fails;
  positivity of the truncated family is NOT bought --
  the `λ = -1` unit witness of ledger 349 stands.

FENCE ON ITS FACE: algebraic quartic-cumulant deformation
of the free Gaussian family over real Schwartz test
functions at the countable-mode spectral seat only. No
positive measure realization, no OS bundle inhabited, no
interacting field as a represented theory, no
represented-theory mass gap, NOT continuum
QFT/Yang--Mills/Clay. Measure realization, Hamiltonian
completion and Laplace uniqueness are frontier, named not
claimed.
FRONTIER: measure realization, Hamiltonian completion,
Laplace uniqueness.
-/
open MeasureTheory Filter Topology
open scoped SchwartzMap
namespace ThetLogos

/-! ## Erase-tuple sums and slot swaps -/

/-- Double erase-sum: sum over ordered pairs of distinct
positions, term depends on the two chosen elements and the
list with both erased. -/
def doubleEraseSum {α : Type*}
    (φ : α → α → List α → ℝ) (L : List α) : ℝ :=
  eraseSum (fun x M =>
    eraseSum (fun y N => φ x y N) M) L

/-- Quadruple erase-sum: sum over ordered quadruples of
distinct positions. -/
def quadEraseSum {α : Type*}
    (φ : α → α → α → α → List α → ℝ)
    (L : List α) : ℝ :=
  eraseSum (fun x M =>
    tripleEraseSum (fun y z w P => φ x y z w P) M) L

/-- Sextuple erase-sum: sum over ordered sextuples of
distinct positions, grouped as two ordered triples. -/
def sixEraseSum {α : Type*}
    (φ : α → α → α → α → α → α → List α → ℝ)
    (L : List α) : ℝ :=
  tripleEraseSum (fun x y z M =>
    tripleEraseSum (fun u v w P =>
      φ x y z u v w P) M) L

theorem doubleEraseSum_congr {α : Type*}
    {φ ψ : α → α → List α → ℝ}
    (h : ∀ x y P, φ x y P = ψ x y P) (L : List α) :
    doubleEraseSum φ L = doubleEraseSum ψ L := by
  unfold doubleEraseSum
  apply eraseSum_congr
  intro x M
  apply eraseSum_congr
  intro y N
  exact h x y N

/-- The double erase-sum is symmetric outright, for any
term. -/
theorem doubleEraseSum_comm {α : Type*}
    (φ : α → α → List α → ℝ) (L : List α) :
    doubleEraseSum φ L
      = doubleEraseSum (fun y x P => φ x y P) L := by
  unfold doubleEraseSum
  exact eraseSum_eraseSum_comm φ L

theorem doubleEraseSum_cons {α : Type*}
    (φ : α → α → List α → ℝ) (c : α) (L : List α) :
    doubleEraseSum φ (c :: L)
      = eraseSum (fun y P => φ c y P) L
        + eraseSum (fun x P => φ x c P) L
        + doubleEraseSum
            (fun x y P => φ x y (c :: P)) L := by
  unfold doubleEraseSum
  rw [eraseSum_cons]
  have h2 : eraseSum (fun x M =>
          eraseSum (fun y N => φ x y N) (c :: M)) L
      = eraseSum (fun x P => φ x c P) L
          + doubleEraseSum
              (fun x y P => φ x y (c :: P)) L := by
    calc eraseSum (fun x M =>
            eraseSum (fun y N => φ x y N) (c :: M)) L
        = eraseSum (fun x M =>
            φ x c M
              + eraseSum (fun y N =>
                  φ x y (c :: N)) M) L := by
          apply eraseSum_congr
          intro x M
          exact eraseSum_cons _ c M
      _ = eraseSum (fun x M => φ x c M) L
            + eraseSum (fun x M =>
                eraseSum (fun y N =>
                  φ x y (c :: N)) M) L :=
          eraseSum_add _ _ _
      _ = eraseSum (fun x P => φ x c P) L
            + doubleEraseSum
                (fun x y P => φ x y (c :: P)) L := rfl
  rw [h2]
  unfold doubleEraseSum
  ring

theorem tripleEraseSum_congr {α : Type*}
    {ψ χ : α → α → α → List α → ℝ}
    (h : ∀ x y z P, ψ x y z P = χ x y z P)
    (L : List α) :
    tripleEraseSum ψ L = tripleEraseSum χ L := by
  unfold tripleEraseSum
  apply eraseSum_congr
  intro x M
  apply eraseSum_congr
  intro y N
  apply eraseSum_congr
  intro z P
  exact h x y z P

theorem tripleEraseSum_swap12 {α : Type*}
    (ψ : α → α → α → List α → ℝ) (L : List α) :
    tripleEraseSum ψ L
      = tripleEraseSum
          (fun y x z P => ψ x y z P) L := by
  unfold tripleEraseSum
  exact eraseSum_eraseSum_comm
    (fun x y M =>
      eraseSum (fun z P => ψ x y z P) M) L

theorem tripleEraseSum_swap23 {α : Type*}
    (ψ : α → α → α → List α → ℝ) (L : List α) :
    tripleEraseSum ψ L
      = tripleEraseSum
          (fun x z y P => ψ x y z P) L := by
  unfold tripleEraseSum
  apply eraseSum_congr
  intro x M
  exact eraseSum_eraseSum_comm
    (fun y z P => ψ x y z P) M

/-- Triple erase-sum over a cons list: the distinguished
element occupies slot one, two, three, or none. -/
theorem tripleEraseSum_cons {α : Type*}
    (ψ : α → α → α → List α → ℝ) (c : α)
    (L : List α) :
    tripleEraseSum ψ (c :: L)
      = doubleEraseSum
            (fun y z P => ψ c y z P) L
        + doubleEraseSum
            (fun x z P => ψ x c z P) L
        + doubleEraseSum
            (fun x y P => ψ x y c P) L
        + tripleEraseSum
            (fun x y z P => ψ x y z (c :: P)) L := by
  have hexp : ∀ x : α, ∀ M : List α,
      doubleEraseSum (fun y z P => ψ x y z P) (c :: M)
        = eraseSum (fun z P => ψ x c z P) M
          + eraseSum (fun y P => ψ x y c P) M
          + doubleEraseSum
              (fun y z P => ψ x y z (c :: P)) M :=
    fun x M => doubleEraseSum_cons _ c M
  calc tripleEraseSum ψ (c :: L)
      = eraseSum (fun x M =>
            doubleEraseSum
              (fun y z P => ψ x y z P) M) (c :: L) := rfl
    _ = doubleEraseSum
            (fun y z P => ψ c y z P) L
          + eraseSum (fun x M =>
              doubleEraseSum
                (fun y z P => ψ x y z P) (c :: M)) L :=
        eraseSum_cons _ c L
    _ = doubleEraseSum
            (fun y z P => ψ c y z P) L
          + eraseSum (fun x M =>
              eraseSum (fun z P => ψ x c z P) M
                + eraseSum (fun y P => ψ x y c P) M
                + doubleEraseSum
                    (fun y z P =>
                      ψ x y z (c :: P)) M) L := by
        congr 1
        apply eraseSum_congr
        intro x M
        exact hexp x M
    _ = doubleEraseSum
            (fun y z P => ψ c y z P) L
          + doubleEraseSum
              (fun x z P => ψ x c z P) L
          + doubleEraseSum
              (fun x y P => ψ x y c P) L
          + tripleEraseSum
              (fun x y z P => ψ x y z (c :: P)) L := by
        rw [eraseSum_add, eraseSum_add]
        unfold doubleEraseSum tripleEraseSum
        ring

theorem quadEraseSum_congr {α : Type*}
    {φ ψ : α → α → α → α → List α → ℝ}
    (h : ∀ x y z w P, φ x y z w P = ψ x y z w P)
    (L : List α) :
    quadEraseSum φ L = quadEraseSum ψ L := by
  unfold quadEraseSum
  apply eraseSum_congr
  intro x M
  apply tripleEraseSum_congr
  intro y z w P
  exact h x y z w P

theorem quadEraseSum_swap12 {α : Type*}
    (φ : α → α → α → α → List α → ℝ) (L : List α) :
    quadEraseSum φ L
      = quadEraseSum
          (fun y x z w P => φ x y z w P) L := by
  unfold quadEraseSum tripleEraseSum
  exact eraseSum_eraseSum_comm
    (fun x y M =>
      eraseSum (fun z N =>
        eraseSum (fun w P => φ x y z w P) N) M) L

theorem quadEraseSum_swap23 {α : Type*}
    (φ : α → α → α → α → List α → ℝ) (L : List α) :
    quadEraseSum φ L
      = quadEraseSum
          (fun x z y w P => φ x y z w P) L := by
  unfold quadEraseSum
  apply eraseSum_congr
  intro x M
  exact tripleEraseSum_swap12 _ M

theorem quadEraseSum_swap34 {α : Type*}
    (φ : α → α → α → α → List α → ℝ) (L : List α) :
    quadEraseSum φ L
      = quadEraseSum
          (fun x y w z P => φ x y z w P) L := by
  unfold quadEraseSum
  apply eraseSum_congr
  intro x M
  exact tripleEraseSum_swap23 _ M

/-- The quadruple erase-sum is invariant under rotating
its four slots. -/
theorem quadEraseSum_rotate {α : Type*}
    (φ : α → α → α → α → List α → ℝ) (L : List α) :
    quadEraseSum φ L
      = quadEraseSum
          (fun w x y z P => φ x y z w P) L := by
  calc quadEraseSum φ L
      = quadEraseSum
            (fun x y w z P => φ x y z w P) L :=
        quadEraseSum_swap34 φ L
    _ = quadEraseSum
            (fun x w y z P => φ x y z w P) L :=
        quadEraseSum_swap23 _ L
    _ = quadEraseSum
            (fun w x y z P => φ x y z w P) L :=
        quadEraseSum_swap12 _ L

theorem sixEraseSum_congr {α : Type*}
    {φ ψ : α → α → α → α → α → α → List α → ℝ}
    (h : ∀ x y z u v w P,
      φ x y z u v w P = ψ x y z u v w P)
    (L : List α) :
    sixEraseSum φ L = sixEraseSum ψ L := by
  unfold sixEraseSum
  apply tripleEraseSum_congr
  intro x y z M
  apply tripleEraseSum_congr
  intro u v w P
  exact h x y z u v w P

theorem sixEraseSum_swap12 {α : Type*}
    (φ : α → α → α → α → α → α → List α → ℝ)
    (L : List α) :
    sixEraseSum φ L
      = sixEraseSum
          (fun y x z u v w P =>
            φ x y z u v w P) L := by
  unfold sixEraseSum
  exact tripleEraseSum_swap12 _ L

theorem sixEraseSum_swap23 {α : Type*}
    (φ : α → α → α → α → α → α → List α → ℝ)
    (L : List α) :
    sixEraseSum φ L
      = sixEraseSum
          (fun x z y u v w P =>
            φ x y z u v w P) L := by
  unfold sixEraseSum
  exact tripleEraseSum_swap23 _ L

theorem sixEraseSum_swap34 {α : Type*}
    (φ : α → α → α → α → α → α → List α → ℝ)
    (L : List α) :
    sixEraseSum φ L
      = sixEraseSum
          (fun x y u z v w P =>
            φ x y z u v w P) L := by
  unfold sixEraseSum tripleEraseSum
  apply eraseSum_congr
  intro x M
  apply eraseSum_congr
  intro y N
  exact eraseSum_eraseSum_comm
    (fun z u P =>
      eraseSum (fun v Q =>
        eraseSum (fun w R =>
          φ x y z u v w R) Q) P) N

theorem sixEraseSum_swap45 {α : Type*}
    (φ : α → α → α → α → α → α → List α → ℝ)
    (L : List α) :
    sixEraseSum φ L
      = sixEraseSum
          (fun x y z v u w P =>
            φ x y z u v w P) L := by
  unfold sixEraseSum
  apply tripleEraseSum_congr
  intro x y z M
  exact tripleEraseSum_swap12 _ M

theorem sixEraseSum_swap56 {α : Type*}
    (φ : α → α → α → α → α → α → List α → ℝ)
    (L : List α) :
    sixEraseSum φ L
      = sixEraseSum
          (fun x y z u w v P =>
            φ x y z u v w P) L := by
  unfold sixEraseSum
  apply tripleEraseSum_congr
  intro x y z M
  exact tripleEraseSum_swap23 _ M

/-- The sextuple erase-sum is invariant under swapping
its two triple blocks. -/
theorem sixEraseSum_block_swap {α : Type*}
    (φ : α → α → α → α → α → α → List α → ℝ)
    (L : List α) :
    sixEraseSum φ L
      = sixEraseSum
          (fun u v w x y z P =>
            φ x y z u v w P) L := by
  calc sixEraseSum φ L
      = sixEraseSum
            (fun a b d c e f P =>
              φ a b c d e f P) L :=
        sixEraseSum_swap34 φ L
    _ = sixEraseSum
            (fun a d b c e f P =>
              φ a b c d e f P) L :=
        sixEraseSum_swap23 _ L
    _ = sixEraseSum
            (fun d a b c e f P =>
              φ a b c d e f P) L :=
        sixEraseSum_swap12 _ L
    _ = sixEraseSum
            (fun d a b e c f P =>
              φ a b c d e f P) L :=
        sixEraseSum_swap45 _ L
    _ = sixEraseSum
            (fun d a e b c f P =>
              φ a b c d e f P) L :=
        sixEraseSum_swap34 _ L
    _ = sixEraseSum
            (fun d e a b c f P =>
              φ a b c d e f P) L :=
        sixEraseSum_swap23 _ L
    _ = sixEraseSum
            (fun d e a b f c P =>
              φ a b c d e f P) L :=
        sixEraseSum_swap56 _ L
    _ = sixEraseSum
            (fun d e a f b c P =>
              φ a b c d e f P) L :=
        sixEraseSum_swap45 _ L
    _ = sixEraseSum
            (fun d e f a b c P =>
              φ a b c d e f P) L :=
        sixEraseSum_swap34 _ L

/-! ## Permutation invariance at fixed erase length -/

/-- Erase-sum permutation invariance when the term respects
permutation of the erased list at the one length that
actually occurs. -/
theorem eraseSum_perm_of_length {α : Type*}
    {φ : α → List α → ℝ} {L L' : List α}
    (h : List.Perm L L')
    (hφ : ∀ x M M', M.length + 1 = L.length →
      List.Perm M M' → φ x M = φ x M') :
    eraseSum φ L = eraseSum φ L' := by
  induction h generalizing φ with
  | nil => rfl
  | cons x h ih =>
      rename_i l1 l2
      rw [eraseSum_cons, eraseSum_cons,
        hφ x l1 l2 (by simp) h]
      congr 1
      apply ih
      intro y M M' hMlen hM
      apply hφ y (x :: M) (x :: M')
      · simp only [List.length_cons]
        have hlen : l1.length = l2.length :=
          h.length_eq
        omega
      · exact List.Perm.cons x hM
  | swap x y l =>
      simp only [eraseSum_cons]
      have hsum :
          eraseSum (fun z M => φ z (y :: x :: M)) l
            = eraseSum (fun z M => φ z (x :: y :: M)) l := by
        cases l with
        | nil => simp [eraseSum_nil]
        | cons c l' =>
            apply eraseSum_congr_erase_length
            intro z M hM
            apply hφ z (y :: x :: M) (x :: y :: M)
            · simp only [List.length_cons] at hM ⊢
              omega
            · exact List.Perm.swap x y M
      rw [hsum]
      ring
  | trans h1 h2 ih1 ih2 =>
      rename_i l1 l2 l3
      refine (ih1 hφ).trans (ih2 ?_)
      intro x M M' hMlen hM
      apply hφ x M M' _ hM
      have hlen : l1.length = l2.length :=
        h1.length_eq
      omega

/-- Triple erase-sum permutation invariance when the term
respects permutation of the rest list at the one length
that actually occurs. -/
theorem tripleEraseSum_perm_of_length {α : Type*}
    {ψ : α → α → α → List α → ℝ} {L L' : List α}
    (h : List.Perm L L')
    (hψ : ∀ x y z P P', P.length + 3 = L.length →
      List.Perm P P' → ψ x y z P = ψ x y z P') :
    tripleEraseSum ψ L = tripleEraseSum ψ L' := by
  unfold tripleEraseSum
  apply eraseSum_perm_of_length h
  intro x M M' hMlen hM
  apply eraseSum_perm_of_length hM
  intro y N N' hNlen hN
  apply eraseSum_perm_of_length hN
  intro z P P' hPlen hP
  apply hψ x y z P P' _ hP
  omega

/-! ## Head swap by double expansion -/

/-- **Double expansion.** Expand the block containing the
first head, then the block containing the second head in
the rest, grouping by block relation: paired together,
paired separately, same quadruple, one paired and one in
a quadruple, disjoint quadruples. -/
theorem quarticMoment_cons_cons_expand {α : Type*}
    (B : α → α → ℝ) {κ : α → α → α → α → ℝ}
    (hκ23 : ∀ a b c d : α, κ a b c d = κ a c b d)
    (hκ34 : ∀ a b c d : α, κ a b c d = κ a b d c)
    (lam : ℝ) (a b : α) (L : List α) :
    quarticMoment B κ lam (a :: b :: L)
      = B a b * quarticMoment B κ lam L
        + doubleEraseSum
            (fun z w P => B a z
              * (B b w * quarticMoment B κ lam P)) L
        + (lam / 2) * doubleEraseSum
            (fun y z P => κ a b y z
              * quarticMoment B κ lam P) L
        + (lam / 6) * (quadEraseSum
              (fun z y1 y2 y3 P => B a z
                * (κ b y1 y2 y3
                  * quarticMoment B κ lam P)) L
            + quadEraseSum
              (fun y1 y2 y3 p P => κ a y1 y2 y3
                * (B b p
                  * quarticMoment B κ lam P)) L)
        + (lam ^ 2 / 36) * sixEraseSum
            (fun y1 y2 y3 u1 u2 u3 P =>
              κ a y1 y2 y3
                * (κ b u1 u2 u3
                  * quarticMoment B κ lam P)) L := by
  have hpair :
      eraseSum (fun z M =>
          B a z * quarticMoment B κ lam M) (b :: L)
        = B a b * quarticMoment B κ lam L
          + doubleEraseSum
              (fun z w P => B a z
                * (B b w
                  * quarticMoment B κ lam P)) L
          + (lam / 6) * quadEraseSum
              (fun z y1 y2 y3 P => B a z
                * (κ b y1 y2 y3
                  * quarticMoment B κ lam P)) L := by
    calc eraseSum (fun z M =>
            B a z * quarticMoment B κ lam M) (b :: L)
        = B a b * quarticMoment B κ lam L
            + eraseSum (fun z M =>
                B a z
                  * quarticMoment B κ lam (b :: M)) L :=
          eraseSum_cons _ b L
      _ = B a b * quarticMoment B κ lam L
            + eraseSum (fun z M =>
                eraseSum (fun w N => B a z
                    * (B b w
                      * quarticMoment B κ lam N)) M
                  + (lam / 6) * tripleEraseSum
                      (fun y1 y2 y3 P => B a z
                        * (κ b y1 y2 y3
                          * quarticMoment B κ lam P))
                      M) L := by
          congr 1
          apply eraseSum_congr
          intro z M
          rw [quarticMoment_cons, mul_add]
          congr 1
          · rw [mul_eraseSum]
          · rw [tripleEraseSum_smul]
            ring
      _ = B a b * quarticMoment B κ lam L
            + doubleEraseSum
                (fun z w P => B a z
                  * (B b w
                    * quarticMoment B κ lam P)) L
            + (lam / 6) * quadEraseSum
                (fun z y1 y2 y3 P => B a z
                  * (κ b y1 y2 y3
                    * quarticMoment B κ lam P)) L := by
          rw [eraseSum_add, ← mul_eraseSum]
          unfold doubleEraseSum quadEraseSum
          ring
  have hD :
      tripleEraseSum (fun x y w P =>
          κ a x y w
            * quarticMoment B κ lam (b :: P)) L
        = quadEraseSum
              (fun y1 y2 y3 p P => κ a y1 y2 y3
                * (B b p
                  * quarticMoment B κ lam P)) L
          + (lam / 6) * sixEraseSum
              (fun y1 y2 y3 u1 u2 u3 P =>
                κ a y1 y2 y3
                  * (κ b u1 u2 u3
                    * quarticMoment B κ lam P)) L := by
    calc tripleEraseSum (fun x y w P =>
            κ a x y w
              * quarticMoment B κ lam (b :: P)) L
        = tripleEraseSum (fun x y w P =>
            eraseSum (fun p N => κ a x y w
                * (B b p
                  * quarticMoment B κ lam N)) P
              + (lam / 6) * tripleEraseSum
                  (fun u1 u2 u3 R => κ a x y w
                    * (κ b u1 u2 u3
                      * quarticMoment B κ lam R))
                  P) L := by
          apply tripleEraseSum_congr
          intro x y w P
          rw [quarticMoment_cons, mul_add]
          congr 1
          · rw [mul_eraseSum]
          · rw [tripleEraseSum_smul]
            ring
      _ = quadEraseSum
              (fun y1 y2 y3 p P => κ a y1 y2 y3
                * (B b p
                  * quarticMoment B κ lam P)) L
            + (lam / 6) * sixEraseSum
                (fun y1 y2 y3 u1 u2 u3 P =>
                  κ a y1 y2 y3
                    * (κ b u1 u2 u3
                      * quarticMoment B κ lam P)) L := by
          rw [tripleEraseSum_add,
            tripleEraseSum_smul]
          unfold quadEraseSum sixEraseSum
            tripleEraseSum
          ring
  have hquad :
      tripleEraseSum (fun y z w P =>
          κ a y z w * quarticMoment B κ lam P) (b :: L)
        = 3 * doubleEraseSum
              (fun y z P => κ a b y z
                * quarticMoment B κ lam P) L
          + quadEraseSum
              (fun y1 y2 y3 p P => κ a y1 y2 y3
                * (B b p
                  * quarticMoment B κ lam P)) L
          + (lam / 6) * sixEraseSum
              (fun y1 y2 y3 u1 u2 u3 P =>
                κ a y1 y2 y3
                  * (κ b u1 u2 u3
                    * quarticMoment B κ lam P)) L := by
    rw [tripleEraseSum_cons, hD]
    have hBterm :
        doubleEraseSum (fun x z P =>
            κ a x b z * quarticMoment B κ lam P) L
          = doubleEraseSum (fun y z P =>
              κ a b y z
                * quarticMoment B κ lam P) L := by
      apply doubleEraseSum_congr
      intro x z P
      rw [hκ23 a x b z]
    have hCterm :
        doubleEraseSum (fun x y P =>
            κ a x y b * quarticMoment B κ lam P) L
          = doubleEraseSum (fun y z P =>
              κ a b y z
                * quarticMoment B κ lam P) L := by
      apply doubleEraseSum_congr
      intro x y P
      rw [hκ34 a x y b, hκ23 a x b y]
    rw [hBterm, hCterm]
    ring
  rw [quarticMoment_cons, hpair, hquad]
  ring

/-- **Head swap.** For a symmetric pairing form and a
cumulant symmetric under adjacent argument swaps,
swapping the first two arguments does not change the
interacting moment. Every group of the double expansion
is manifestly symmetric. -/
theorem quarticMoment_swap_head {α : Type*}
    {B : α → α → ℝ} {κ : α → α → α → α → ℝ}
    (hB : ∀ x y, B x y = B y x)
    (hκ12 : ∀ a b c d : α, κ a b c d = κ b a c d)
    (hκ23 : ∀ a b c d : α, κ a b c d = κ a c b d)
    (hκ34 : ∀ a b c d : α, κ a b c d = κ a b d c)
    (lam : ℝ) (a b : α) (L : List α) :
    quarticMoment B κ lam (a :: b :: L)
      = quarticMoment B κ lam (b :: a :: L) := by
  rw [quarticMoment_cons_cons_expand B hκ23 hκ34 lam a b L,
    quarticMoment_cons_cons_expand B hκ23 hκ34 lam b a L]
  have h1 : B a b * quarticMoment B κ lam L
      = B b a * quarticMoment B κ lam L := by
    rw [hB a b]
  have h2 :
      doubleEraseSum (fun z w P => B a z
          * (B b w * quarticMoment B κ lam P)) L
        = doubleEraseSum (fun z w P => B b z
            * (B a w
              * quarticMoment B κ lam P)) L := by
    calc doubleEraseSum (fun z w P => B a z
            * (B b w * quarticMoment B κ lam P)) L
        = doubleEraseSum (fun w z P => B a z
            * (B b w
              * quarticMoment B κ lam P)) L :=
          doubleEraseSum_comm _ L
      _ = doubleEraseSum (fun z w P => B b z
            * (B a w
              * quarticMoment B κ lam P)) L := by
          apply doubleEraseSum_congr
          intro x y P
          ring
  have h3 :
      doubleEraseSum (fun y z P => κ a b y z
          * quarticMoment B κ lam P) L
        = doubleEraseSum (fun y z P => κ b a y z
            * quarticMoment B κ lam P) L := by
    apply doubleEraseSum_congr
    intro y z P
    rw [hκ12 a b y z]
  have h4 :
      quadEraseSum (fun z y1 y2 y3 P => B a z
          * (κ b y1 y2 y3
            * quarticMoment B κ lam P)) L
        = quadEraseSum (fun y1 y2 y3 p P =>
            κ b y1 y2 y3
              * (B a p
                * quarticMoment B κ lam P)) L := by
    calc quadEraseSum (fun z y1 y2 y3 P => B a z
            * (κ b y1 y2 y3
              * quarticMoment B κ lam P)) L
        = quadEraseSum (fun p y1 y2 y3 P =>
            κ b y1 y2 y3
              * (B a p
                * quarticMoment B κ lam P)) L := by
          apply quadEraseSum_congr
          intro z y1 y2 y3 P
          ring
      _ = quadEraseSum (fun y1 y2 y3 p P =>
            κ b y1 y2 y3
              * (B a p
                * quarticMoment B κ lam P)) L :=
          (quadEraseSum_rotate _ L).symm
  have h5 :
      quadEraseSum (fun y1 y2 y3 p P =>
          κ a y1 y2 y3
            * (B b p
              * quarticMoment B κ lam P)) L
        = quadEraseSum (fun z y1 y2 y3 P => B b z
            * (κ a y1 y2 y3
              * quarticMoment B κ lam P)) L := by
    calc quadEraseSum (fun y1 y2 y3 p P =>
            κ a y1 y2 y3
              * (B b p
                * quarticMoment B κ lam P)) L
        = quadEraseSum (fun p y1 y2 y3 P =>
            κ a y1 y2 y3
              * (B b p
                * quarticMoment B κ lam P)) L :=
          quadEraseSum_rotate _ L
      _ = quadEraseSum (fun z y1 y2 y3 P => B b z
            * (κ a y1 y2 y3
              * quarticMoment B κ lam P)) L := by
          apply quadEraseSum_congr
          intro p y1 y2 y3 P
          ring
  have h6 :
      sixEraseSum (fun y1 y2 y3 u1 u2 u3 P =>
          κ a y1 y2 y3
            * (κ b u1 u2 u3
              * quarticMoment B κ lam P)) L
        = sixEraseSum (fun y1 y2 y3 u1 u2 u3 P =>
            κ b y1 y2 y3
              * (κ a u1 u2 u3
                * quarticMoment B κ lam P)) L := by
    calc sixEraseSum (fun y1 y2 y3 u1 u2 u3 P =>
            κ a y1 y2 y3
              * (κ b u1 u2 u3
                * quarticMoment B κ lam P)) L
        = sixEraseSum (fun u1 u2 u3 y1 y2 y3 P =>
            κ a y1 y2 y3
              * (κ b u1 u2 u3
                * quarticMoment B κ lam P)) L :=
          sixEraseSum_block_swap _ L
      _ = sixEraseSum (fun y1 y2 y3 u1 u2 u3 P =>
            κ b y1 y2 y3
              * (κ a u1 u2 u3
                * quarticMoment B κ lam P)) L := by
          apply sixEraseSum_congr
          intro u1 u2 u3 y1 y2 y3 P
          ring
  rw [h1, h2, h3, h4, h5, h6]
  ring

/-! ## General permutation symmetry, generic -/

/-- **General n-point permutation symmetry, generic.**
For a symmetric pairing form and a cumulant symmetric
under adjacent argument swaps, the interacting moment is
invariant under every permutation of its arguments. -/
theorem quarticMoment_perm {α : Type*}
    {B : α → α → ℝ} {κ : α → α → α → α → ℝ}
    (hB : ∀ x y, B x y = B y x)
    (hκ12 : ∀ a b c d : α, κ a b c d = κ b a c d)
    (hκ23 : ∀ a b c d : α, κ a b c d = κ a c b d)
    (hκ34 : ∀ a b c d : α, κ a b c d = κ a b d c)
    (lam : ℝ) {L L' : List α}
    (h : List.Perm L L') :
    quarticMoment B κ lam L
      = quarticMoment B κ lam L' := by
  have key : ∀ n : ℕ, ∀ L L' : List α,
      L.length = n → List.Perm L L' →
      quarticMoment B κ lam L
        = quarticMoment B κ lam L' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        intro L L' hlen h
        induction h with
        | nil => rfl
        | cons x h ihperm =>
            rename_i l1 l2
            rw [quarticMoment_cons, quarticMoment_cons]
            congr 1
            · apply eraseSum_perm_of_length h
              intro z M M' hMlen hM
              congr 1
              apply ih M.length _ M M' rfl hM
              simp only [List.length_cons] at hlen
              omega
            · congr 1
              apply tripleEraseSum_perm_of_length h
              intro y z w P P' hPlen hP
              congr 1
              apply ih P.length _ P P' rfl hP
              simp only [List.length_cons] at hlen
              omega
        | swap x y l =>
            exact quarticMoment_swap_head
              hB hκ12 hκ23 hκ34 lam y x l
        | trans h1 h2 ih1 ih2 =>
            exact (ih1 hlen).trans
              (ih2 (by
                rw [← hlen]
                exact h1.length_eq.symm))
  exact key L.length L L' rfl h

theorem quarticMoment_swap_adjacent {α : Type*}
    {B : α → α → ℝ} {κ : α → α → α → α → ℝ}
    (hB : ∀ x y, B x y = B y x)
    (hκ12 : ∀ a b c d : α, κ a b c d = κ b a c d)
    (hκ23 : ∀ a b c d : α, κ a b c d = κ a c b d)
    (hκ34 : ∀ a b c d : α, κ a b c d = κ a b d c)
    (lam : ℝ) (L₁ : List α) (a b : α) (L₂ : List α) :
    quarticMoment B κ lam (L₁ ++ a :: b :: L₂)
      = quarticMoment B κ lam (L₁ ++ b :: a :: L₂) :=
  quarticMoment_perm hB hκ12 hκ23 hκ34 lam
    ((List.Perm.swap b a L₂).append_left L₁)

theorem quarticMoment_reverse {α : Type*}
    {B : α → α → ℝ} {κ : α → α → α → α → ℝ}
    (hB : ∀ x y, B x y = B y x)
    (hκ12 : ∀ a b c d : α, κ a b c d = κ b a c d)
    (hκ23 : ∀ a b c d : α, κ a b c d = κ a c b d)
    (hκ34 : ∀ a b c d : α, κ a b c d = κ a b d c)
    (lam : ℝ) (L : List α) :
    quarticMoment B κ lam L.reverse
      = quarticMoment B κ lam L :=
  quarticMoment_perm hB hκ12 hκ23 hκ34 lam
    L.reverse_perm

theorem quarticMoment_append_comm {α : Type*}
    {B : α → α → ℝ} {κ : α → α → α → α → ℝ}
    (hB : ∀ x y, B x y = B y x)
    (hκ12 : ∀ a b c d : α, κ a b c d = κ b a c d)
    (hκ23 : ∀ a b c d : α, κ a b c d = κ a c b d)
    (hκ34 : ∀ a b c d : α, κ a b c d = κ a b d c)
    (lam : ℝ) (L₁ L₂ : List α) :
    quarticMoment B κ lam (L₁ ++ L₂)
      = quarticMoment B κ lam (L₂ ++ L₁) :=
  quarticMoment_perm hB hκ12 hκ23 hκ34 lam
    List.perm_append_comm

theorem quarticMoment_cons_append {α : Type*}
    {B : α → α → ℝ} {κ : α → α → α → α → ℝ}
    (hB : ∀ x y, B x y = B y x)
    (hκ12 : ∀ a b c d : α, κ a b c d = κ b a c d)
    (hκ23 : ∀ a b c d : α, κ a b c d = κ a c b d)
    (hκ34 : ∀ a b c d : α, κ a b c d = κ a b d c)
    (lam : ℝ) (a : α) (L : List α) :
    quarticMoment B κ lam (a :: L)
      = quarticMoment B κ lam (L ++ [a]) :=
  quarticMoment_perm hB hκ12 hκ23 hκ34 lam
    (show List.Perm ([a] ++ L) (L ++ [a]) from
      List.perm_append_comm)

theorem quarticMoment_middle {α : Type*}
    {B : α → α → ℝ} {κ : α → α → α → α → ℝ}
    (hB : ∀ x y, B x y = B y x)
    (hκ12 : ∀ a b c d : α, κ a b c d = κ b a c d)
    (hκ23 : ∀ a b c d : α, κ a b c d = κ a c b d)
    (hκ34 : ∀ a b c d : α, κ a b c d = κ a b d c)
    (lam : ℝ) (L₁ : List α) (a : α) (L₂ : List α) :
    quarticMoment B κ lam (L₁ ++ a :: L₂)
      = quarticMoment B κ lam (a :: (L₁ ++ L₂)) :=
  quarticMoment_perm hB hκ12 hκ23 hκ34 lam
    List.perm_middle

/-- Multilinearity at any position of the interacting
moment: zero slot. Permutation symmetry moves the slot
to the head. -/
theorem quarticMoment_middle_zero {α : Type*}
    {B : α → α → ℝ} {κ : α → α → α → α → ℝ}
    (hB : ∀ x y, B x y = B y x)
    (hκ12 : ∀ a b c d : α, κ a b c d = κ b a c d)
    (hκ23 : ∀ a b c d : α, κ a b c d = κ a c b d)
    (hκ34 : ∀ a b c d : α, κ a b c d = κ a b d c)
    (lam : ℝ) {z : α}
    (hzB : ∀ g, B z g = 0)
    (hzκ : ∀ a b c, κ z a b c = 0)
    (L₁ L₂ : List α) :
    quarticMoment B κ lam (L₁ ++ z :: L₂) = 0 := by
  rw [quarticMoment_middle hB hκ12 hκ23 hκ34 lam]
  exact quarticMoment_head_zero hzB hzκ _

theorem quarticMoment_middle_add {α : Type*}
    {B : α → α → ℝ} {κ : α → α → α → α → ℝ}
    (hB : ∀ x y, B x y = B y x)
    (hκ12 : ∀ a b c d : α, κ a b c d = κ b a c d)
    (hκ23 : ∀ a b c d : α, κ a b c d = κ a c b d)
    (hκ34 : ∀ a b c d : α, κ a b c d = κ a b d c)
    (lam : ℝ) {f f₁ f₂ : α}
    (hfB : ∀ g, B f g = B f₁ g + B f₂ g)
    (hfκ : ∀ a b c,
      κ f a b c = κ f₁ a b c + κ f₂ a b c)
    (L₁ L₂ : List α) :
    quarticMoment B κ lam (L₁ ++ f :: L₂)
      = quarticMoment B κ lam (L₁ ++ f₁ :: L₂)
        + quarticMoment B κ lam (L₁ ++ f₂ :: L₂) := by
  rw [quarticMoment_middle hB hκ12 hκ23 hκ34 lam,
    quarticMoment_middle hB hκ12 hκ23 hκ34 lam
      L₁ f₁ L₂,
    quarticMoment_middle hB hκ12 hκ23 hκ34 lam
      L₁ f₂ L₂]
  exact quarticMoment_head_add hfB hfκ _

theorem quarticMoment_middle_smul {α : Type*}
    {B : α → α → ℝ} {κ : α → α → α → α → ℝ}
    (hB : ∀ x y, B x y = B y x)
    (hκ12 : ∀ a b c d : α, κ a b c d = κ b a c d)
    (hκ23 : ∀ a b c d : α, κ a b c d = κ a c b d)
    (hκ34 : ∀ a b c d : α, κ a b c d = κ a b d c)
    (lam : ℝ) {f f₁ : α} {c : ℝ}
    (hfB : ∀ g, B f g = c * B f₁ g)
    (hfκ : ∀ a b d, κ f a b d = c * κ f₁ a b d)
    (L₁ L₂ : List α) :
    quarticMoment B κ lam (L₁ ++ f :: L₂)
      = c * quarticMoment B κ lam (L₁ ++ f₁ :: L₂) := by
  rw [quarticMoment_middle hB hκ12 hκ23 hκ34 lam,
    quarticMoment_middle hB hκ12 hκ23 hκ34 lam
      L₁ f₁ L₂]
  exact quarticMoment_head_smul hfB hfκ _

/-- **Kill (symmetry of the pairing is necessary).** An
asymmetric pairing form has permuted lists with
different interacting moments already at two points. -/
theorem quarticMoment_asymm_pairing_kill :
    ¬ ∀ L L' : List ℝ, List.Perm L L' →
      quarticMoment (fun x _ => x)
          (fun _ _ _ _ => (0 : ℝ)) 1 L
        = quarticMoment (fun x _ => x)
            (fun _ _ _ _ => (0 : ℝ)) 1 L' := by
  intro h
  have h1 := h [1, 0] [0, 1] (List.Perm.swap 0 1 [])
  simp [quarticMoment_pair] at h1

/-- **Kill (symmetry of the cumulant is necessary).** A
head-weighted cumulant has permuted four-point lists
with different interacting moments. -/
theorem quarticMoment_asymm_cumulant_kill :
    ¬ ∀ L L' : List ℝ, List.Perm L L' →
      quarticMoment (fun _ _ => (0 : ℝ))
          (fun a _ _ _ => a) 1 L
        = quarticMoment (fun _ _ => (0 : ℝ))
            (fun a _ _ _ => a) 1 L' := by
  intro h
  have h1 := h [1, 0, 0, 0] [0, 1, 0, 0]
    (List.Perm.swap 0 1 [0, 0])
  rw [quarticMoment_four _ (fun a b c d =>
        ⟨rfl, rfl⟩) 1 1 0 0 0,
    quarticMoment_four _ (fun a b c d =>
        ⟨rfl, rfl⟩) 1 0 1 0 0] at h1
  norm_num at h1

/-! ## E3 permutation symmetry of the interacting
Schwartz Schwinger family -/

/-- **E3 at every degree, interacting.** The interacting
n-point Schwartz Schwinger function is invariant under
every permutation of its test-function arguments. -/
theorem schwartzInteracting_perm {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (lam : ℝ) {L L' : List SchwartzTest4}
    (h : List.Perm L L') :
    schwartzInteracting w k lam L
      = schwartzInteracting w k lam L' :=
  quarticMoment_perm
    (fun f g => schwartzSmeared_symm hw k hsum f g)
    contact_swap_head contact_swap_middle
    contact_swap_last lam h

theorem schwartzInteracting_reverse {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (lam : ℝ) (L : List SchwartzTest4) :
    schwartzInteracting w k lam L.reverse
      = schwartzInteracting w k lam L :=
  quarticMoment_reverse
    (fun f g => schwartzSmeared_symm hw k hsum f g)
    contact_swap_head contact_swap_middle
    contact_swap_last lam L

theorem schwartzInteracting_append_comm {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (lam : ℝ) (L₁ L₂ : List SchwartzTest4) :
    schwartzInteracting w k lam (L₁ ++ L₂)
      = schwartzInteracting w k lam (L₂ ++ L₁) :=
  quarticMoment_append_comm
    (fun f g => schwartzSmeared_symm hw k hsum f g)
    contact_swap_head contact_swap_middle
    contact_swap_last lam L₁ L₂

theorem schwartzInteracting_swap_adjacent {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (lam : ℝ) (L₁ : List SchwartzTest4)
    (f g : SchwartzTest4) (L₂ : List SchwartzTest4) :
    schwartzInteracting w k lam (L₁ ++ f :: g :: L₂)
      = schwartzInteracting w k lam
          (L₁ ++ g :: f :: L₂) :=
  quarticMoment_swap_adjacent
    (fun f g => schwartzSmeared_symm hw k hsum f g)
    contact_swap_head contact_swap_middle
    contact_swap_last lam L₁ f g L₂

theorem schwartzInteracting_cons_append {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (lam : ℝ) (f : SchwartzTest4)
    (L : List SchwartzTest4) :
    schwartzInteracting w k lam (f :: L)
      = schwartzInteracting w k lam (L ++ [f]) :=
  quarticMoment_cons_append
    (fun f g => schwartzSmeared_symm hw k hsum f g)
    contact_swap_head contact_swap_middle
    contact_swap_last lam f L

theorem schwartzInteracting_middle {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (lam : ℝ) (L₁ : List SchwartzTest4)
    (f : SchwartzTest4) (L₂ : List SchwartzTest4) :
    schwartzInteracting w k lam (L₁ ++ f :: L₂)
      = schwartzInteracting w k lam
          (f :: (L₁ ++ L₂)) :=
  quarticMoment_middle
    (fun f g => schwartzSmeared_symm hw k hsum f g)
    contact_swap_head contact_swap_middle
    contact_swap_last lam L₁ f L₂

/-- Multilinearity at any position of the interacting
Schwinger family: zero slot. -/
theorem schwartzInteracting_middle_zero {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (lam : ℝ) (L₁ L₂ : List SchwartzTest4) :
    schwartzInteracting w k lam (L₁ ++ 0 :: L₂) = 0 := by
  rw [schwartzInteracting_middle hw k hsum lam]
  exact schwartzInteracting_head_zero w k lam _

theorem schwartzInteracting_middle_add {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (lam : ℝ) (f₁ f₂ : SchwartzTest4)
    (L₁ L₂ : List SchwartzTest4) :
    schwartzInteracting w k lam (L₁ ++ (f₁ + f₂) :: L₂)
      = schwartzInteracting w k lam (L₁ ++ f₁ :: L₂)
        + schwartzInteracting w k lam
            (L₁ ++ f₂ :: L₂) := by
  rw [schwartzInteracting_middle hw k hsum lam,
    schwartzInteracting_middle hw k hsum lam L₁ f₁ L₂,
    schwartzInteracting_middle hw k hsum lam L₁ f₂ L₂]
  exact schwartzInteracting_head_add hw k hsum lam
    f₁ f₂ _

theorem schwartzInteracting_middle_smul {w : ℕ → ℝ}
    (hw : ∀ m, 0 ≤ w m) (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (lam c : ℝ) (f : SchwartzTest4)
    (L₁ L₂ : List SchwartzTest4) :
    schwartzInteracting w k lam (L₁ ++ (c • f) :: L₂)
      = c * schwartzInteracting w k lam
            (L₁ ++ f :: L₂) := by
  rw [schwartzInteracting_middle hw k hsum lam,
    schwartzInteracting_middle hw k hsum lam L₁ f L₂]
  exact schwartzInteracting_head_smul w k lam c f _

/-- Seat statement: interacting permutation symmetry --
E3 at every degree for the interacting family, reversal,
append commutation, adjacent swap, multilinearity at any
position, the non-Gaussian self four-point function, with
the E1 rotation kill on its face. -/
theorem schwartz_interacting_permutation_symmetry_seat
    {w : ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (k : ℕ → Fin 3 → ℝ)
    (hsum : Summable (continuumModeWeight w k))
    (lam : ℝ) :
    (∀ L L' : List SchwartzTest4, List.Perm L L' →
        schwartzInteracting w k lam L
          = schwartzInteracting w k lam L')
    ∧ (∀ L : List SchwartzTest4,
        schwartzInteracting w k lam L.reverse
          = schwartzInteracting w k lam L)
    ∧ (∀ L₁ L₂ : List SchwartzTest4,
        schwartzInteracting w k lam (L₁ ++ L₂)
          = schwartzInteracting w k lam (L₂ ++ L₁))
    ∧ (∀ (f₁ f₂ : SchwartzTest4)
          (L₁ L₂ : List SchwartzTest4),
        schwartzInteracting w k lam
            (L₁ ++ (f₁ + f₂) :: L₂)
          = schwartzInteracting w k lam (L₁ ++ f₁ :: L₂)
            + schwartzInteracting w k lam
                (L₁ ++ f₂ :: L₂))
    ∧ (∀ f g : SchwartzTest4,
        (∀ x, f x ≠ 0 → 0 < x 0) →
        (∀ x, g x ≠ 0 → 0 < x 0) →
        0 ≤ schwartzInteracting w k lam
            [schwartzReflect f, schwartzReflect g, f, g])
    ∧ (∀ f : SchwartzTest4,
        schwartzInteracting w k lam [f, f, f, f]
          = 3 * (schwartzSmeared w k f f) ^ 2
            + lam * ∫ x, (f x) ^ 4)
    ∧ spectralBesselKernel (fun _ : Fin 1 => 1)
          (fun _ : Fin 1 => ![1, 0, 0])
          ![0, Real.pi, 0, 0] ![0, 0, 0, 0]
        ≠ spectralBesselKernel (fun _ : Fin 1 => 1)
          (fun _ : Fin 1 => ![1, 0, 0])
          ![0, 0, Real.pi, 0] ![0, 0, 0, 0] :=
  ⟨fun _L _L' h =>
     schwartzInteracting_perm hw k hsum lam h,
   fun L => schwartzInteracting_reverse hw k hsum lam L,
   fun L₁ L₂ =>
     schwartzInteracting_append_comm hw k hsum lam L₁ L₂,
   fun f₁ f₂ L₁ L₂ =>
     schwartzInteracting_middle_add hw k hsum lam
       f₁ f₂ L₁ L₂,
   fun f g hf hg =>
     schwartzInteracting_reflected_four_nonneg
       hw k hsum lam f g hf hg,
   fun f => schwartzInteracting_self_four w k lam f,
   schwartz_seat_not_rotation_covariant⟩

end ThetLogos
