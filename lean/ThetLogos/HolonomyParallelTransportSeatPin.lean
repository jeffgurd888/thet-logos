import Mathlib.Tactic
import ThetLogos.CovariantDerivativeSeatPin

/-!
# HolonomyParallelTransportSeatPin — transport priced

Ledger 295 census (ruler) 17,445/925. NO CLAIM, dials 1/4,
moved 0. Plain logical name for the final concept: a charged
vector carried along a path is transformed step by step —
parallel transport — and carried around a closed loop it
returns transformed by the holonomy. This pin prices that
seat exactly for a discrete path: a list of matrices, the
first step applied first, total transport the ordered
product. Transport composes over concatenated paths,
preserves zero, addition and rescaling of the carried
vector, identity steps do nothing, scalar steps commute.
Kills at same volume: holonomy need not be identity — a
loop can return a vector changed; transport order matters,
steps do not commute in general; holonomy does not
determine the path; nontrivial steps can cancel to
identity holonomy. No smooth path, path-ordered exponential
of a connection, Ambrose–Singer, continuum limit,
interacting bundle or mass gap is constructed. The discrete
seat alone is not Yang–Mills data.
NOT continuum QFT, NOT Yang–Mills, NOT Clay.
-/
namespace ThetLogos

/-- Parallel transport along a discrete path: steps applied
in list order, first step first. -/
def parallelTransport {n : Type*} [Fintype n] [DecidableEq n]
    (steps : List (Matrix n n ℝ)) : Matrix n n ℝ :=
  steps.foldl (fun acc M => M * acc) 1

/-- Holonomy of a closed discrete loop: its parallel
transport, the transformation a carried vector returns
with. -/
def holonomy {n : Type*} [Fintype n] [DecidableEq n]
    (loop : List (Matrix n n ℝ)) : Matrix n n ℝ :=
  parallelTransport loop

theorem parallelTransport_nil {n : Type*} [Fintype n]
    [DecidableEq n] :
    parallelTransport ([] : List (Matrix n n ℝ)) = 1 := rfl

theorem parallelTransport_single {n : Type*} [Fintype n]
    [DecidableEq n] (M : Matrix n n ℝ) :
    parallelTransport [M] = M := by
  simp [parallelTransport]

theorem parallelTransport_pair {n : Type*} [Fintype n]
    [DecidableEq n] (A B : Matrix n n ℝ) :
    parallelTransport [A, B] = B * A := by
  simp [parallelTransport]

private lemma foldl_transport {n : Type*} [Fintype n]
    [DecidableEq n] (l : List (Matrix n n ℝ))
    (acc : Matrix n n ℝ) :
    l.foldl (fun a M => M * a) acc
      = parallelTransport l * acc := by
  induction l generalizing acc with
  | nil => simp [parallelTransport]
  | cons M l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    have hcons : parallelTransport (M :: l)
        = parallelTransport l * M := by
      simp only [parallelTransport, List.foldl_cons, mul_one]
      exact ih (acc := M)
    rw [hcons, mul_assoc]

/-- Transport composes over concatenated paths: first path
first, second path acting after. -/
theorem parallelTransport_append {n : Type*} [Fintype n]
    [DecidableEq n] (l₁ l₂ : List (Matrix n n ℝ)) :
    parallelTransport (l₁ ++ l₂)
      = parallelTransport l₂ * parallelTransport l₁ := by
  show List.foldl (fun a M => M * a) 1 (l₁ ++ l₂) = _
  rw [List.foldl_append, foldl_transport]
  rfl

/-- Carrying a vector along concatenated paths is carrying
it along the first, then the second. -/
theorem parallelTransport_append_mulVec {n : Type*}
    [Fintype n] [DecidableEq n]
    (l₁ l₂ : List (Matrix n n ℝ)) (v : n → ℝ) :
    Matrix.mulVec (parallelTransport (l₁ ++ l₂)) v
      = Matrix.mulVec (parallelTransport l₂)
          (Matrix.mulVec (parallelTransport l₁) v) := by
  rw [parallelTransport_append, Matrix.mulVec_mulVec]

theorem parallelTransport_mulVec_zero {n : Type*}
    [Fintype n] [DecidableEq n]
    (l : List (Matrix n n ℝ)) :
    Matrix.mulVec (parallelTransport l) 0 = 0 := by
  simp

theorem parallelTransport_mulVec_add {n : Type*}
    [Fintype n] [DecidableEq n]
    (l : List (Matrix n n ℝ)) (v w : n → ℝ) :
    Matrix.mulVec (parallelTransport l) (v + w)
      = Matrix.mulVec (parallelTransport l) v
        + Matrix.mulVec (parallelTransport l) w :=
  Matrix.mulVec_add _ _ _

theorem parallelTransport_mulVec_smul {n : Type*}
    [Fintype n] [DecidableEq n]
    (l : List (Matrix n n ℝ)) (c : ℝ) (v : n → ℝ) :
    Matrix.mulVec (parallelTransport l) (c • v)
      = c • Matrix.mulVec (parallelTransport l) v :=
  Matrix.mulVec_smul _ _ _

/-- Identity steps transport nothing: a loop of identity
steps has identity holonomy. -/
theorem holonomy_replicate_one {n : Type*} [Fintype n]
    [DecidableEq n] (k : ℕ) :
    holonomy (List.replicate k (1 : Matrix n n ℝ)) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [holonomy] at ih ⊢
    have h : List.replicate (k + 1) (1 : Matrix n n ℝ)
        = List.replicate k 1 ++ [1] := by
      rw [List.replicate_succ']
    rw [h, parallelTransport_append, ih]
    simp [parallelTransport]

/-- Scalar steps commute: holonomy of two scalar steps is
the product scalar, order-free. -/
theorem holonomy_scalar_pair {n : Type*} [Fintype n]
    [DecidableEq n] (c d : ℝ) :
    holonomy [c • (1 : Matrix n n ℝ), d • 1]
      = (d * c) • 1 := by
  rw [holonomy, parallelTransport_pair]
  simp [smul_smul, mul_comm]

theorem holonomy_nil {n : Type*} [Fintype n] [DecidableEq n] :
    holonomy ([] : List (Matrix n n ℝ)) = 1 := rfl

/-- Kill: holonomy need not be identity. A shear loop
returns the second basis vector changed. -/
theorem exists_holonomy_not_identity :
    ∃ loop : List (Matrix (Fin 2) (Fin 2) ℝ),
      ∃ v : Fin 2 → ℝ,
        Matrix.mulVec (holonomy loop) v ≠ v := by
  refine ⟨[!![1, 1; 0, 1]], ![0, 1], ?_⟩
  rw [holonomy, parallelTransport_single]
  intro h
  have h0 := congrFun h 0
  simp [Matrix.mulVec, Fin.sum_univ_two, dotProduct] at h0

/-- Kill: transport order matters. Swapping two steps
changes the transport in general. -/
theorem exists_parallelTransport_not_commute_order :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      parallelTransport [A, B] ≠ parallelTransport [B, A] := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  rw [parallelTransport_pair, parallelTransport_pair]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Kill: holonomy does not determine the path. Inserting
an identity step changes the path, not the holonomy. -/
theorem holonomy_not_determine_path :
    ∃ l₁ l₂ : List (Matrix (Fin 2) (Fin 2) ℝ),
      l₁ ≠ l₂ ∧ holonomy l₁ = holonomy l₂ := by
  refine ⟨[!![1, 1; 0, 1]], [1, !![1, 1; 0, 1]], by simp,
    ?_⟩
  rw [holonomy, holonomy, parallelTransport_single,
    parallelTransport_pair]
  simp

/-- Kill: identity holonomy does not mean trivial steps.
A shear and its inverse cancel: nontrivial loop, identity
return. -/
theorem exists_nontrivial_steps_holonomy_identity_not_trivial :
    ∃ loop : List (Matrix (Fin 2) (Fin 2) ℝ),
      (∀ M ∈ loop, M ≠ 1) ∧ holonomy loop = 1 := by
  refine ⟨[!![1, 1; 0, 1], !![1, -1; 0, 1]], ?_, ?_⟩
  · intro M hM
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl <;> intro h <;>
      have h01 := congrFun (congrFun h 0) 1 <;>
      simp at h01
  · rw [holonomy, parallelTransport_pair]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

def HolonomyParallelTransportSeatCeiling : Prop := True

end ThetLogos
