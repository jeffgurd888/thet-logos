import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# ThetLogos.SphericalEntropyRenderSeatPin

**The finite-seat shadow of a seeing — nothing more.**

Zero's seeing, 2026-12-18 02:07–02:11 EST, in three fragments,
verbatim, one sequence:

1. "what if reality really is just 2 d strings viewed through 3 D spherical entropy"
2. "Well 2 D thermomagnetic strings creating the electrical magnetic vertex adjointnees"
3. "is it's only 3 D because of the heat"

("Adjointnees" is recorded as spoken; the desk's reading of it as
*adjointness* is an interpretation, flagged as such in the scope
document, never silently corrected in Zero's line.)

This brick formalizes the SHAPE of that seeing in a finite seat,
so the shape can be checked by the kernel. The seat is concrete
and finite throughout:

* **Sheet (fragment 1/2 substrate):** cells indexed by `Fin 4`
  (a `2 × 2` sheet); a sheet configuration assigns each cell a
  charge pair `(thermal t : ℤ, magnetic m : ℤ)`.
* **Vertex / adjoint rule (fragment 2):** vertex types are
  `Fin 4`; the adjoint map is the cyclic shift `A i = i + 1`.
  It is proved that `A` has orbit period exactly `4` (no fixed
  point, no `2`-cycle), and that a vertex-count vector is
  *permitted* iff it is constant on `A`-orbits — which forces
  all four counts equal, total `4 * c 0`.
* **Reader / entropy (fragment 1):** a boundary ring of `Fin 4`
  boundary sites with boundary data `b : Fin 4 → ℤ`; the entropy
  is `S b = ∑ i, (b i)^2`, a function of boundary data alone.
  The rendered entropy of a `(sheet, boundary)` pair is proved
  to factor through the boundary component, and `S` of the
  constant-`1` boundary on `Fin 4` is `4`: `S` counts boundary
  sites, and no volume term exists in this seat.
* **Rendering / heat (fragment 3, load-bearing):** cell `i` has
  2D position `pos i = (i.val % 2, i.val / 2)`; with thermal
  parameter `θ : ℝ` and thermal charges `t : Fin 4 → ℝ`, the
  rendered depth of cell `i` is `θ * t i`. It is proved that at
  `θ = 0` every depth is `0` and the rendered configuration is
  the same for any two charge assignments; that the depth-spread
  satisfies `∑ i, (depth θ t i)^2 = θ^2 * ∑ i, (t i)^2`; and
  hence that the spread vanishes iff `θ = 0` or every charge
  vanishes, and (when some charge is nonzero) the spread is
  positive iff `θ ≠ 0`.

**The pre-registered kills, and how this seat answers each:**

* **K1** (a rendering at zero thermal parameter with the same
  vertex rules — heat not load-bearing — would kill fragment 3):
  the seat answers K1 by theorem. In THIS seat the rendering
  degenerates completely at `θ = 0`
  (`serRendered_zero_degenerate`) and the depth-spread is zero
  iff the heat is off or there is nothing to render
  (`serSpread_eq_zero_iff`); with a nonzero charge present,
  positive spread is equivalent to `θ ≠ 0`
  (`serSpread_pos_iff_of_charge_ne_zero`). Heat is load-bearing
  BY THEOREM here, so K1 does not fire against this seat.
* **K2** (a permitted configuration with an unpaired vertex
  type would kill fragment 2's adjointness reading): the seat
  answers K2 by theorem. A count vector supported on a single
  vertex (nonzero there, zero at the others) is NOT permitted
  (`serSingle_not_permitted`): an unpaired vertex cannot
  survive the adjoint rule.
* **K3** (an area-law failure — reader entropy scaling with
  volume at fixed boundary rules — would kill fragment 1's
  spherical-entropy reading): the seat answers K3 by theorem.
  The rendered entropy is defined from boundary data alone and
  is proved independent of the sheet/interior data
  (`serRenderedEntropy_factors`, `serRenderedEntropy_interior_indep`),
  and on `Fin 4` it counts boundary sites exactly
  (`serEntropy_const_one`): there is no volume term in this
  seat for the entropy to scale with.

**FENCE — printed here, binding everywhere this file is cited:**
finite mathematics only. The physical reading (reality is 2D
strings; 3D is a thermal artifact) is a T5 seeing NOT proved and
NOT claimed by this seat. This brick is NOT evidence about
physics, strings, spacetime, or thermodynamics. What is proved
is only what is stated above, about the finite objects defined
below.

**Grade: NO CLAIM · dials 1/4, moved 0. Zero sorry. Lane file: not imported into the root, not committed, not pushed, no census change; parent integration owns any census update.**
-/

namespace ThetLogos

/-! ## (a) The sheet -/

/-- A sheet configuration: each of the `Fin 4` cells (a `2 × 2`
sheet) carries a charge pair `(thermal, magnetic)` in `ℤ × ℤ`. -/
abbrev serCfg := Fin 4 → ℤ × ℤ

/-- The thermal charge of a cell in a sheet configuration. -/
def serThermal (cfg : serCfg) (i : Fin 4) : ℤ := (cfg i).1

/-- The magnetic charge of a cell in a sheet configuration. -/
def serMagnetic (cfg : serCfg) (i : Fin 4) : ℤ := (cfg i).2

/-- The thermal charge is the first component of the cell's
charge pair. -/
theorem serThermal_apply (cfg : serCfg) (i : Fin 4) :
    serThermal cfg i = (cfg i).1 := rfl

/-- The magnetic charge is the second component of the cell's
charge pair. -/
theorem serMagnetic_apply (cfg : serCfg) (i : Fin 4) :
    serMagnetic cfg i = (cfg i).2 := rfl

/-! ## (b) The vertex / adjoint rule -/

/-- The adjoint map on vertex types: the cyclic shift
`A i = i + 1` in `Fin 4`. -/
def serAdj (i : Fin 4) : Fin 4 := i + 1

/-- The adjoint orbit has period dividing `4`: four applications
of `A` return every vertex to itself. -/
theorem serAdj_four (i : Fin 4) :
    serAdj (serAdj (serAdj (serAdj i))) = i := by
  fin_cases i <;> decide

/-- No fixed point: `A i ≠ i` for every vertex. -/
theorem serAdj_ne_self (i : Fin 4) : serAdj i ≠ i := by
  fin_cases i <;> decide

/-- No `2`-cycle: `A (A i) ≠ i` for every vertex (so, with
`serAdj_four`, the orbit period of every vertex is exactly `4`). -/
theorem serAdj_two_ne_self (i : Fin 4) : serAdj (serAdj i) ≠ i := by
  fin_cases i <;> decide

/-- A vertex-count vector is *permitted* iff it is constant on
`A`-orbits: `c (A i) = c i` for every vertex `i`. -/
def serPermitted (c : Fin 4 → ℕ) : Prop := ∀ i, c (serAdj i) = c i

/-- A permitted count vector takes the same value at every
vertex as at vertex `0`: the single `A`-orbit visits all four
vertices, so orbit-constancy is full constancy. -/
theorem serPermitted_eq_zero (c : Fin 4 → ℕ) (h : serPermitted c)
    (i : Fin 4) : c i = c 0 := by
  have h0 : c 1 = c 0 := h 0
  have h1 : c 2 = c 1 := h 1
  have h2 : c 3 = c 2 := h 2
  fin_cases i
  · rfl
  · exact h0
  · show c 2 = c 0; rw [h1, h0]
  · show c 3 = c 0; rw [h2, h1, h0]

/-- A permitted count vector has all four counts equal and
total `4 * c 0`. -/
theorem serPermitted_total (c : Fin 4 → ℕ) (h : serPermitted c) :
    (∑ i, c i) = 4 * c 0 := by
  rw [Fin.sum_univ_four]
  have e1 : c 1 = c 0 := serPermitted_eq_zero c h 1
  have e2 : c 2 = c 0 := serPermitted_eq_zero c h 2
  have e3 : c 3 = c 0 := serPermitted_eq_zero c h 3
  rw [e1, e2, e3]; ring

/-- The count vector supported on a single vertex `k` with
value `n` there and `0` at the other three vertices. -/
def serSingle (k : Fin 4) (n : ℕ) : Fin 4 → ℕ :=
  fun i => if i = k then n else 0

/-- **K2 test:** a count vector supported on a single vertex,
with a nonzero count there, is NOT permitted. An unpaired
vertex cannot survive the adjoint rule. -/
theorem serSingle_not_permitted (k : Fin 4) {n : ℕ} (hn : n ≠ 0) :
    ¬ serPermitted (serSingle k n) := by
  intro h
  have hne : serAdj k ≠ k := serAdj_ne_self k
  have e1 : serSingle k n (serAdj k) = 0 := by
    simp [serSingle, hne]
  have e2 : serSingle k n k = n := by
    simp [serSingle]
  have hstep : serSingle k n (serAdj k) = serSingle k n k := h k
  rw [e1, e2] at hstep
  exact hn hstep.symm

/-! ## (c) The reader / entropy (area law) -/

/-- The reader's entropy of boundary data `b : Fin 4 → ℤ`:
`S b = ∑ i, (b i)^2`. A function of boundary data alone. -/
def serEntropy (b : Fin 4 → ℤ) : ℤ := ∑ i, (b i) ^ 2

/-- The rendered entropy of a `(sheet, boundary)` pair: the
reader reads the boundary component only. -/
def serRenderedEntropy (p : serCfg × (Fin 4 → ℤ)) : ℤ :=
  serEntropy p.2

/-- **K3 test (i), factoring:** the rendered entropy of a
`(sheet, boundary)` pair equals the entropy of its boundary
component — it factors through the boundary. -/
theorem serRenderedEntropy_factors (cfg : serCfg) (b : Fin 4 → ℤ) :
    serRenderedEntropy (cfg, b) = serEntropy b := rfl

/-- **K3 test (i), interior independence:** two readers sharing
boundary data have equal rendered entropy, regardless of the
sheet/interior data paired with that boundary. -/
theorem serRenderedEntropy_interior_indep (cfg cfg' : serCfg)
    (b : Fin 4 → ℤ) :
    serRenderedEntropy (cfg, b) = serRenderedEntropy (cfg', b) := rfl

/-- **K3 test (ii), boundary scaling:** the entropy of the
constant-`1` boundary on `Fin 4` is `4`. `S` counts boundary
sites; no volume term exists in this seat. -/
theorem serEntropy_const_one :
    serEntropy (fun _ => 1) = 4 := by
  simp [serEntropy]

/-! ## (d) Rendering / heat -/

/-- The 2D position of cell `i` on the `2 × 2` sheet:
`(i.val % 2, i.val / 2)`. -/
def serPos (i : Fin 4) : ℤ × ℤ :=
  ((i.val % 2 : ℤ), (i.val / 2 : ℤ))

/-- The rendered depth of cell `i`: the thermal parameter `θ`
times the cell's thermal charge. -/
def serDepth (θ : ℝ) (t : Fin 4 → ℝ) (i : Fin 4) : ℝ := θ * t i

/-- The rendered point of cell `i`: its 2D position together
with its rendered depth. -/
def serRenderedPoint (θ : ℝ) (t : Fin 4 → ℝ) (i : Fin 4) :
    (ℤ × ℤ) × ℝ :=
  (serPos i, serDepth θ t i)

/-- At `θ = 0` every rendered depth is `0`. -/
theorem serDepth_zero (t : Fin 4 → ℝ) (i : Fin 4) :
    serDepth 0 t i = 0 := by
  simp [serDepth]

/-- **Degeneracy at zero (the P3 shadow):** at `θ = 0` the
rendered configuration is the same for any two charge
assignments — depth carries no information at `θ = 0`, and the
rendering degenerates as a whole rather than per-object. -/
theorem serRendered_zero_degenerate (t t' : Fin 4 → ℝ) :
    (fun i => serRenderedPoint 0 t i)
      = (fun i => serRenderedPoint 0 t' i) := by
  funext i
  simp [serRenderedPoint, serDepth]

/-- The depth-spread: the sum of squared rendered depths. -/
def serSpread (θ : ℝ) (t : Fin 4 → ℝ) : ℝ :=
  ∑ i, (serDepth θ t i) ^ 2

/-- The depth-spread factors: `∑ i, (depth θ t i)^2`
equals `θ^2 * ∑ i, (t i)^2`. -/
theorem serSpread_eq (θ : ℝ) (t : Fin 4 → ℝ) :
    serSpread θ t = θ ^ 2 * ∑ i, (t i) ^ 2 := by
  rw [serSpread, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [serDepth]; ring

/-- The sum of squared charges vanishes iff every charge
vanishes. -/
theorem serSumSq_eq_zero_iff (t : Fin 4 → ℝ) :
    (∑ i, (t i) ^ 2) = 0 ↔ ∀ i, t i = 0 := by
  constructor
  · intro h i
    have hnonneg : ∀ j ∈ Finset.univ, (0 : ℝ) ≤ (t j) ^ 2 :=
      fun j _ => sq_nonneg _
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h i
      (Finset.mem_univ i)
    exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hi
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    rw [h i]; norm_num

/-- **K1 test — depth iff heat:** the depth-spread vanishes iff
the thermal parameter is `0` or every thermal charge vanishes.
In this seat, with any charge present, no heat means no depth. -/
theorem serSpread_eq_zero_iff (θ : ℝ) (t : Fin 4 → ℝ) :
    serSpread θ t = 0 ↔ θ = 0 ∨ ∀ i, t i = 0 := by
  rw [serSpread_eq, mul_eq_zero, serSumSq_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp h)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (by rw [h]; norm_num)
    · exact Or.inr h

/-- **K1 test, positive form:** if some thermal charge is
nonzero, the depth-spread is positive iff `θ ≠ 0`. Heat is
load-bearing in this seat, by theorem. -/
theorem serSpread_pos_iff_of_charge_ne_zero (θ : ℝ) (t : Fin 4 → ℝ)
    {k : Fin 4} (hk : t k ≠ 0) :
    0 < serSpread θ t ↔ θ ≠ 0 := by
  have hS_pos : 0 < ∑ i, (t i) ^ 2 := by
    have hnonneg : ∀ j ∈ Finset.univ, (0 : ℝ) ≤ (t j) ^ 2 :=
      fun j _ => sq_nonneg _
    have hle : (t k) ^ 2 ≤ ∑ i, (t i) ^ 2 :=
      Finset.single_le_sum hnonneg (Finset.mem_univ k)
    have hkpos : 0 < (t k) ^ 2 := sq_pos_of_ne_zero hk
    linarith
  rw [serSpread_eq]
  constructor
  · intro h hθ
    rw [hθ] at h
    simp at h
  · intro hθ
    apply mul_pos _ hS_pos
    exact sq_pos_of_ne_zero hθ

/-- **Concrete example:** at `θ = 2` with every thermal charge
equal to `1`, the depth-spread is the positive numeral `16`. -/
theorem serSpread_concrete :
    serSpread 2 (fun _ => 1) = 16 := by
  simp [serSpread, serDepth]
  norm_num

/-! ## Assembled -/

/-- **Assembled seat:** the headline facts of the
SphericalEntropyRender seat, conjoined: the adjoint orbit has
period `4` with no fixed point and no `2`-cycle; a permitted
count vector totals `4 * c 0`; a single-vertex count vector is
not permitted (K2); rendered entropy factors through the
boundary and counts `4` boundary sites on the constant-`1`
boundary (K3); at `θ = 0` the rendering is degenerate; the
depth-spread is `θ^2` times the charge spread, vanishes iff
`θ = 0` or all charges vanish, and at `θ = 2` with unit charges
equals `16` (K1: heat is load-bearing in this seat). -/
theorem ser_assembled (c : Fin 4 → ℕ) (hc : serPermitted c)
    (cfg : serCfg) (b : Fin 4 → ℤ) (θ : ℝ) (t t' : Fin 4 → ℝ) :
    (∀ i, serAdj (serAdj (serAdj (serAdj i))) = i)
      ∧ (∀ i, serAdj i ≠ i)
      ∧ (∀ i, serAdj (serAdj i) ≠ i)
      ∧ (∑ i, c i) = 4 * c 0
      ∧ ¬ serPermitted (serSingle 0 1)
      ∧ serRenderedEntropy (cfg, b) = serEntropy b
      ∧ serEntropy (fun _ => 1) = 4
      ∧ (fun i => serRenderedPoint 0 t i)
          = (fun i => serRenderedPoint 0 t' i)
      ∧ serSpread θ t = θ ^ 2 * ∑ i, (t i) ^ 2
      ∧ (serSpread θ t = 0 ↔ θ = 0 ∨ ∀ i, t i = 0)
      ∧ serSpread 2 (fun _ => 1) = 16 :=
  ⟨serAdj_four, serAdj_ne_self, serAdj_two_ne_self,
   serPermitted_total c hc,
   serSingle_not_permitted 0 (by norm_num),
   serRenderedEntropy_factors cfg b,
   serEntropy_const_one,
   serRendered_zero_degenerate t t',
   serSpread_eq θ t,
   serSpread_eq_zero_iff θ t,
   serSpread_concrete⟩

end ThetLogos
