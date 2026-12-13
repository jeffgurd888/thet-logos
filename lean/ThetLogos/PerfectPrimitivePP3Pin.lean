import ThetLogos.PairPrimitivePin

/-!
# PP-3 Faithfulness forced-or-refuted (2026-12-12)
Governing ruling: no theorem inherits more certainty than primitives warrant.
Verdict both sides: faithfulness is NOT forced by pair data alone
(constant reading countermodel, K-PAIR-BALANCE shape), but it is
EXACTLY equivalent to balance=identity coincidence: coincidence
forces faithfulness, faithfulness gives coincidence (cited).
NO CLAIM, dials 1/4.
-/
namespace ThetLogos

/-- Identity always implies balance, no faithfulness needed. -/
theorem pairIdentity_balanced {α : Type*} (v : α → ℤ) (p : α × α)
    (h : pairIdentity p) : pairBalanced v p := by
  have : p.1 = p.2 := (pairGen_eq_iff p).mp h
  show v p.1 - v p.2 = 0; rw [this]; simp

/-- Coincidence (unconditional) forces faithfulness. -/
theorem injective_of_coincidence {α : Type*} (v : α → ℤ)
    (h : ∀ p : α × α, pairBalanced v p ↔ pairIdentity p) :
    Function.Injective v := by
  intro a b hab
  have hb : pairBalanced v (a, b) := by show v a - v b = 0; rw [hab]; simp
  have hi := (h (a, b)).mp hb
  exact (pairGen_eq_iff (a, b)).mp hi

/-- Exact equivalence: faithfulness iff coincidence. -/
theorem injective_iff_coincidence {α : Type*} (v : α → ℤ) :
    Function.Injective v ↔
      ∀ p : α × α, pairBalanced v p ↔ pairIdentity p :=
  ⟨fun hv => pairCoincidence_holds v hv, injective_of_coincidence v⟩

/-- Unfaithful countermodel: constant reading on Bool is balanced
off-diagonal but not identity. Faithfulness not forced by pair data. -/
theorem constantReading_not_coincidence :
    ¬ ∀ p : Bool × Bool, pairBalanced (fun _ => (0 : ℤ)) p ↔ pairIdentity p := by
  intro h
  have hb : pairBalanced (fun _ => (0 : ℤ)) (true, false) := rfl
  have hi := (h (true, false)).mp hb
  have : (true : Bool) = false := (pairGen_eq_iff _).mp hi
  exact Bool.noConfusion this

/-- Hence constant reading is not faithful (failed closure recorded). -/
theorem constantReading_not_injective :
    ¬ Function.Injective (fun _ : Bool => (0 : ℤ)) :=
  fun hv => constantReading_not_coincidence
    ((injective_iff_coincidence _).mp hv)

/-- Balanced-but-moved witness explicitly (K-PAIR-BALANCE shape
outside registered class; inside class it cannot occur). -/
theorem balanced_moved_witness :
    pairBalanced (fun _ : Bool => (0 : ℤ)) (true, false) ∧
    ¬ pairIdentity (true, false) :=
  ⟨rfl, fun hi => Bool.noConfusion ((pairGen_eq_iff _).mp hi)⟩

end ThetLogos
