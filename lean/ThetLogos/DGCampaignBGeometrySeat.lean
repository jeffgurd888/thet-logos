import Mathlib.Tactic
import ThetLogos.HolonomyParallelTransportSeatPin

/-!
# Campaign B (DG-02–DG-07) — geometry audit and bridging seats

SEPARATE FILE. Not integrated into the root, not pushed, census
unmoved. NO CLAIM, dials 1/4.

Audit of what already stands in-tree (2026-12-15):
* DG-02 curvature identity: affine seat T1 —
  `connectionCurvature` (ledger 293), `nonabelianCurvature`
  = antisymmetrised derivative + commutator (294),
  `covariantDerivative_commutator_affineField` = D² acting
  as curvature (295). Smooth `F = dA + A∧A` on a principal
  bundle: FRONTIER (no bundle/manifold modules in tree).
* DG-03 Bianchi: only the algebraic Jacobi core T1
  (`matrixCommutator_jacobi`, `ClassicalYangMills.commutator_jacobi`).
  Full `D_A F_A = 0` for smooth connections: FRONTIER.
  This file adds the constant-connection Bianchi seat.
* DG-04 gauge covariance: lattice T1 (`plaquette_gauge`,
  `loopProd_gauge`), finite unitary `gaugeAct` T1.
  Spacetime-varying smooth `A^g = gAg⁻¹ - (dg)g⁻¹`: FRONTIER.
  This file adds constant-conjugation covariance of the
  affine nonabelian curvature.
* DG-05 parallel transport: discrete ordered product T1
  (296 seat, composition over concatenation). Smooth
  path-ordered exponential, existence/uniqueness: FRONTIER.
  This file adds inverse/reversal cancellation seats.
* DG-06 holonomy covariance: lattice base-point conjugation
  T1 (`loopProd_gauge`). This file adds the discrete-matrix
  conjugation seat.
* DG-07 Wilson-loop invariance: lattice T1
  (`wilsonLoop_gauge_invariant`, `wilsonAction_gauge_invariant`).
  This file adds the discrete trace seat and its kill:
  the Wilson trace does not determine the holonomy.

Nothing here is a smooth connection, continuum QFT,
Yang–Mills, or Clay. Kills are stated in the audit report,
not in the headline count.
-/
namespace ThetLogos

/-- Constant gauge conjugation of matrix data: `g X h`,
where `h` is the inverse of `g` (hypotheses carried by
each theorem, never assumed silently). -/
def gaugeConjugate {n : Type*} [Fintype n] [DecidableEq n]
    (g h X : Matrix n n ℝ) : Matrix n n ℝ :=
  g * X * h

/-- Wilson trace of a discrete loop: trace of its holonomy. -/
def wilsonTrace {n : Type*} [Fintype n] [DecidableEq n]
    (loop : List (Matrix n n ℝ)) : ℝ :=
  Matrix.trace (holonomy loop)

/-! ## DG-02 — curvature identity seat -/

/-- DG-02: nonabelian curvature decomposes exactly as
antisymmetrised derivative plus commutator term. -/
theorem dgB_curvature_decomposition {n : Type*} [Fintype n]
    [DecidableEq n] (a : Fin 4 → Matrix n n ℝ)
    (M : Fin 4 → Fin 4 → Matrix n n ℝ) (μ ν : Fin 4) :
    nonabelianCurvature a M μ ν
      = (M ν μ - M μ ν) + matrixCommutator (a μ) (a ν) :=
  rfl

/-- DG-02: a constant connection's curvature is exactly
the commutator term — the derivative term dies. -/
theorem dgB_curvature_constant_connection {n : Type*}
    [Fintype n] [DecidableEq n] (a : Fin 4 → Matrix n n ℝ)
    (μ ν : Fin 4) :
    nonabelianCurvature a 0 μ ν
      = matrixCommutator (a μ) (a ν) := by
  simp [nonabelianCurvature]

/-! ## DG-03 — Bianchi seat (constant connection) -/

/-- DG-03 seat: Bianchi for a constant connection. With
`F μ ν = [a μ, a ν]` and covariant derivative acting as
commutator with `a`, the cyclic sum
`[a λ, F μ ν] + [a μ, F ν lam] + [a ν, F λ μ]` vanishes —
the Jacobi identity read as Bianchi. The smooth
`D_A F_A = 0` remains FRONTIER. -/
theorem dgB_bianchi_constant_connection {n : Type*}
    [Fintype n] [DecidableEq n] (a : Fin 4 → Matrix n n ℝ)
    (lam μ ν : Fin 4) :
    matrixCommutator (a lam) (nonabelianCurvature a 0 μ ν)
      + matrixCommutator (a μ) (nonabelianCurvature a 0 ν lam)
      + matrixCommutator (a ν) (nonabelianCurvature a 0 lam μ)
      = 0 := by
  rw [dgB_curvature_constant_connection,
    dgB_curvature_constant_connection,
    dgB_curvature_constant_connection]
  exact matrixCommutator_jacobi (a lam) (a μ) (a ν)

/-- DG-03 abelian seat: affine abelian curvature is
constant, so its derivative in any direction is zero and
the cyclic Bianchi sum of derivatives vanishes. -/
theorem dgB_bianchi_abelian_affine (M : Fin 4 → Fin 4 → ℝ)
    (lam μ ν : Fin 4) :
    deriv (fun _ : ℝ => connectionCurvature M μ ν) 0
      + deriv (fun _ : ℝ => connectionCurvature M ν lam) 0
      + deriv (fun _ : ℝ => connectionCurvature M lam μ) 0
      = 0 := by
  simp

/-! ## DG-04 — gauge covariance seat (constant conjugation) -/

/-- Conjugation is multiplicative when `h` is a left
inverse of `g`: the middle `h * g` cancels. -/
theorem dgB_gaugeConjugate_mul {n : Type*} [Fintype n]
    [DecidableEq n] (g h X Y : Matrix n n ℝ)
    (hhg : h * g = 1) :
    gaugeConjugate g h (X * Y)
      = gaugeConjugate g h X * gaugeConjugate g h Y := by
  simp only [gaugeConjugate]
  calc g * (X * Y) * h
      = g * X * (h * g) * Y * h := by
        rw [hhg]; noncomm_ring
    _ = g * X * h * (g * Y * h) := by noncomm_ring

/-- DG-04 seat: conjugation carries commutators to
commutators of conjugates. -/
theorem dgB_gaugeConjugate_commutator {n : Type*} [Fintype n]
    [DecidableEq n] (g h X Y : Matrix n n ℝ)
    (hhg : h * g = 1) :
    gaugeConjugate g h (matrixCommutator X Y)
      = matrixCommutator (gaugeConjugate g h X)
          (gaugeConjugate g h Y) := by
  simp only [matrixCommutator, gaugeConjugate, mul_sub, sub_mul]
  have key : ∀ U V : Matrix n n ℝ,
      g * U * h * (g * V * h) = g * (U * V) * h := by
    intro U V
    calc g * U * h * (g * V * h)
        = g * U * (h * g) * V * h := by noncomm_ring
      _ = g * (U * V) * h := by rw [hhg]; noncomm_ring
  rw [key, key]

/-- DG-04 seat: affine nonabelian curvature is gauge
covariant under constant conjugation — conjugating the
connection data conjugates the curvature. The smooth
spacetime-varying law remains FRONTIER. -/
theorem dgB_curvature_gauge_covariant {n : Type*} [Fintype n]
    [DecidableEq n] (g h : Matrix n n ℝ) (hhg : h * g = 1)
    (a : Fin 4 → Matrix n n ℝ)
    (M : Fin 4 → Fin 4 → Matrix n n ℝ) (μ ν : Fin 4) :
    gaugeConjugate g h (nonabelianCurvature a M μ ν)
      = nonabelianCurvature
          (fun κ => gaugeConjugate g h (a κ))
          (fun κ ρ => gaugeConjugate g h (M κ ρ)) μ ν := by
  simp only [nonabelianCurvature, gaugeConjugate, mul_add,
    add_mul, mul_sub, sub_mul]
  have hcomm := dgB_gaugeConjugate_commutator g h (a μ) (a ν) hhg
  simp only [gaugeConjugate] at hcomm
  rw [hcomm]

/-! ## DG-05 — transport reversal seats -/

/-- DG-05 seat: a step followed by its inverse transports
nothing — reversal cancels. -/
theorem dgB_transport_inverse_pair {n : Type*} [Fintype n]
    [DecidableEq n] (A B : Matrix n n ℝ) (hBA : B * A = 1) :
    parallelTransport [A, B] = 1 := by
  rw [parallelTransport_pair, hBA]

/-- DG-05 seat: three steps whose ordered product is the
identity transport nothing. -/
theorem dgB_transport_triple_cancel {n : Type*} [Fintype n]
    [DecidableEq n] (A B C : Matrix n n ℝ)
    (h : C * (B * A) = 1) :
    parallelTransport [A, B, C] = 1 := by
  have : parallelTransport [A, B, C] = C * (B * A) := by
    simp [parallelTransport]
  rw [this, h]

/-! ## DG-06 — holonomy covariance seat -/

private lemma dgB_foldl_transport {n : Type*} [Fintype n]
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

theorem dgB_parallelTransport_cons {n : Type*} [Fintype n]
    [DecidableEq n] (M : Matrix n n ℝ)
    (l : List (Matrix n n ℝ)) :
    parallelTransport (M :: l) = parallelTransport l * M := by
  simp only [parallelTransport, List.foldl_cons, mul_one]
  exact dgB_foldl_transport l M

/-- DG-06 seat: holonomy is gauge covariant — conjugating
every step of a loop conjugates its holonomy (base-point
conjugation at the discrete seat). -/
theorem dgB_holonomy_gauge_covariant {n : Type*} [Fintype n]
    [DecidableEq n] (g h : Matrix n n ℝ)
    (hgh : g * h = 1) (hhg : h * g = 1)
    (loop : List (Matrix n n ℝ)) :
    holonomy (loop.map (gaugeConjugate g h))
      = gaugeConjugate g h (holonomy loop) := by
  induction loop with
  | nil =>
    simp [holonomy, parallelTransport, gaugeConjugate, hgh]
  | cons M l ih =>
    rw [List.map_cons, holonomy, holonomy,
      dgB_parallelTransport_cons, dgB_parallelTransport_cons]
    have ih' : parallelTransport (l.map (gaugeConjugate g h))
        = gaugeConjugate g h (parallelTransport l) := ih
    rw [ih']
    simp only [gaugeConjugate]
    calc g * parallelTransport l * h * (g * M * h)
        = g * parallelTransport l * (h * g) * M * h := by
          noncomm_ring
      _ = g * (parallelTransport l * M) * h := by
          rw [hhg]; noncomm_ring

/-! ## DG-07 — Wilson trace seat -/

/-- DG-07 seat: the Wilson trace is gauge invariant under
constant conjugation of every step. -/
theorem dgB_wilsonTrace_gauge_invariant {n : Type*} [Fintype n]
    [DecidableEq n] (g h : Matrix n n ℝ)
    (hgh : g * h = 1) (hhg : h * g = 1)
    (loop : List (Matrix n n ℝ)) :
    wilsonTrace (loop.map (gaugeConjugate g h))
      = wilsonTrace loop := by
  rw [wilsonTrace, wilsonTrace,
    dgB_holonomy_gauge_covariant g h hgh hhg]
  simp only [gaugeConjugate]
  calc Matrix.trace (g * holonomy loop * h)
      = Matrix.trace (h * (g * holonomy loop)) :=
        Matrix.trace_mul_comm _ _
    _ = Matrix.trace (holonomy loop) := by
        rw [← mul_assoc, hhg, one_mul]

/-- The empty loop's Wilson trace counts the fibre
dimension. -/
theorem dgB_wilsonTrace_nil {n : Type*} [Fintype n]
    [DecidableEq n] :
    wilsonTrace ([] : List (Matrix n n ℝ))
      = Fintype.card n := by
  simp [wilsonTrace, holonomy, parallelTransport]

/-- A scalar loop's Wilson trace is the scalar times the
fibre dimension. -/
theorem dgB_wilsonTrace_single_scalar {n : Type*} [Fintype n]
    [DecidableEq n] (c : ℝ) :
    wilsonTrace [c • (1 : Matrix n n ℝ)]
      = c * Fintype.card n := by
  simp [wilsonTrace, holonomy, parallelTransport_single]

/-- Kill: the Wilson trace does not determine the
holonomy. A shear loop and the empty loop share Wilson
trace `2` with different holonomies. -/
theorem dgB_wilsonTrace_not_determine_holonomy :
    ∃ l₁ l₂ : List (Matrix (Fin 2) (Fin 2) ℝ),
      wilsonTrace l₁ = wilsonTrace l₂
        ∧ holonomy l₁ ≠ holonomy l₂ := by
  refine ⟨[!![1, 1; 0, 1]], [], ?_, ?_⟩
  · norm_num [wilsonTrace, holonomy, parallelTransport, Matrix.trace,
      Fin.sum_univ_two]
  · rw [holonomy, holonomy, parallelTransport_single]
    simp only [parallelTransport, List.foldl_nil]
    intro hcon
    have h01 := congrFun (congrFun hcon 0) 1
    simp at h01

/-- Kill: holonomy itself is not gauge invariant — only
its trace is. Conjugating a diagonal loop by the swap
moves the holonomy while the Wilson trace stays. -/
theorem dgB_holonomy_not_gauge_invariant :
    ∃ g h : Matrix (Fin 2) (Fin 2) ℝ,
      ∃ loop : List (Matrix (Fin 2) (Fin 2) ℝ),
        g * h = 1 ∧ h * g = 1
          ∧ holonomy (loop.map (gaugeConjugate g h))
            ≠ holonomy loop
          ∧ wilsonTrace (loop.map (gaugeConjugate g h))
            = wilsonTrace loop := by
  refine ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], [!![1, 0; 0, 0]],
    ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro hcon
    have h00 := congrFun (congrFun hcon 0) 0
    simp [holonomy, parallelTransport_single, gaugeConjugate] at h00
  · apply dgB_wilsonTrace_gauge_invariant
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]

def DGCampaignBGeometrySeatCeiling : Prop := True

end ThetLogos
