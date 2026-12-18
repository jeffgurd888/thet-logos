import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# ThetLogos.FiniteGaugePlaquetteSeatPin

**One plaquette of lattice gauge theory, in an additive finite
seat — the gauge brick of the DG campaign.**

The seat is a single square plaquette with four `ℝ`-valued
links (the additive, log-chart form of an abelian gauge field):

* `bot` : `(0,0) → (1,0)`,  * `rgt` : `(1,0) → (1,1)`,
* `top` : `(0,1) → (1,1)`,  * `lft` : `(0,0) → (0,1)`.

The gauge-invariant content of the plaquette is its flux
(holonomy, in additive form), the signed sum around the loop:

`fgpFlux bot rgt top lft = bot + rgt - top - lft`.

A gauge transformation is a choice of potentials
`p = θ(0,0)`, `q = θ(1,0)`, `r = θ(1,1)`, `s = θ(0,1)` at the
four corners; each link shifts by the difference of its endpoint
potentials. What is proved, outright, in this seat:

* the flux is gauge invariant, and it is the *complete*
  invariant: two connections with equal flux are gauge-related,
  and a connection is flat (flux `0`) iff it is pure gauge;
* the flux is additive under gluing two plaquettes along a
  shared link — the shared link cancels (discrete Stokes /
  telescoping on a `1 × 2` rectangle);
* the pre-registered kills: a single link is NOT gauge
  invariant; an open two-link chain is NOT gauge invariant; a
  flat connection need not be zero (flux does not determine the
  links); orientation matters (reversing the loop negates the
  flux, and flux `1 ≠ -1`).

**FENCE — printed here, binding everywhere this file is cited:**
one plaquette, additive `ℝ`-valued links only. This is the
abelian log-chart seat; the additive seat is *blind to path
ordering* (proved below as `fgpFlux_swap_bot_rgt`), which is
exactly the nonabelian content it cannot see. This brick does
NOT prove anything about nonabelian gauge theory, a lattice
theory in the large, the continuum limit, Yang–Mills, or any
mass gap. FRONTIER: nonabelian seat, multi-plaquette curvature
coupling, continuum limit.

**Grade: NO CLAIM · dials 1/4, moved 0.** Zero sorry. Lane file:
not imported into the root, not committed, not pushed, no census
change; parent integration owns any census update.
-/

namespace ThetLogos

/-- The plaquette flux: the signed link sum around the loop
`bot + rgt - top - lft` (counterclockwise from `(0,0)`). -/
def fgpFlux (bot rgt top lft : ℝ) : ℝ := bot + rgt - top - lft

/-- Gauge action on the bottom link: shift by `θ(1,0) - θ(0,0)`. -/
def fgpGBot (p q x : ℝ) : ℝ := x + q - p

/-- Gauge action on the right link: shift by `θ(1,1) - θ(1,0)`. -/
def fgpGRgt (q r x : ℝ) : ℝ := x + r - q

/-- Gauge action on the top link: shift by `θ(1,1) - θ(0,1)`. -/
def fgpGTop (s r x : ℝ) : ℝ := x + r - s

/-- Gauge action on the left link: shift by `θ(0,1) - θ(0,0)`. -/
def fgpGLft (p s x : ℝ) : ℝ := x + s - p

/-! ## Gauge invariance of the flux -/

/-- **Gauge invariance:** the flux of a gauge-transformed
connection equals the flux of the original. The four corner
potentials cancel in pairs around the closed loop. -/
theorem fgpFlux_gauge_invariant (p q r s bot rgt top lft : ℝ) :
    fgpFlux (fgpGBot p q bot) (fgpGRgt q r rgt) (fgpGTop s r top)
      (fgpGLft p s lft) = fgpFlux bot rgt top lft := by
  simp only [fgpFlux, fgpGBot, fgpGRgt, fgpGTop, fgpGLft]; ring

/-- The zero connection has zero flux. -/
theorem fgpFlux_zero : fgpFlux 0 0 0 0 = 0 := by
  simp [fgpFlux]

/-- A pure-gauge connection (a gauge transform of zero) is
flat: its flux vanishes. -/
theorem fgpFlux_pure_gauge (p q r s : ℝ) :
    fgpFlux (fgpGBot p q 0) (fgpGRgt q r 0) (fgpGTop s r 0)
      (fgpGLft p s 0) = 0 := by
  simp only [fgpFlux, fgpGBot, fgpGRgt, fgpGTop, fgpGLft]; ring

/-! ## Linearity of the flux -/

/-- The flux is additive in the connection. -/
theorem fgpFlux_add (a b c d a' b' c' d' : ℝ) :
    fgpFlux (a + a') (b + b') (c + c') (d + d')
      = fgpFlux a b c d + fgpFlux a' b' c' d' := by
  simp only [fgpFlux]; ring

/-- The flux negates with the connection. -/
theorem fgpFlux_neg (a b c d : ℝ) :
    fgpFlux (-a) (-b) (-c) (-d) = - fgpFlux a b c d := by
  simp only [fgpFlux]; ring

/-- The flux respects real scaling of the connection. -/
theorem fgpFlux_smul (t a b c d : ℝ) :
    fgpFlux (t * a) (t * b) (t * c) (t * d) = t * fgpFlux a b c d := by
  simp only [fgpFlux]; ring

/-- The flux subtracts with the connection. -/
theorem fgpFlux_sub (a b c d a' b' c' d' : ℝ) :
    fgpFlux (a - a') (b - b') (c - c') (d - d')
      = fgpFlux a b c d - fgpFlux a' b' c' d' := by
  simp only [fgpFlux]; ring

/-! ## Orientation -/

/-- Reversing the loop (every link traversed backwards) negates
the flux. -/
theorem fgpFlux_reverse_neg (a b c d : ℝ) :
    fgpFlux (-a) (-b) (-c) (-d) = - fgpFlux a b c d :=
  fgpFlux_neg a b c d

/-- **Abelian blindness, on its face:** in the additive seat the
flux cannot see the order of the two forward links. This is
exactly the path-ordering content a nonabelian seat would carry
and this seat does not. -/
theorem fgpFlux_swap_bot_rgt (a b c d : ℝ) :
    fgpFlux a b c d = fgpFlux b a c d := by
  simp only [fgpFlux]; ring

/-! ## The gauge action: identity and composition -/

/-- A constant potential (all four corners equal) acts
trivially on the bottom link. -/
theorem fgpGBot_id (p x : ℝ) : fgpGBot p p x = x := by
  simp [fgpGBot]

theorem fgpGRgt_id (q x : ℝ) : fgpGRgt q q x = x := by
  simp [fgpGRgt]

theorem fgpGTop_id (s x : ℝ) : fgpGTop s s x = x := by
  simp [fgpGTop]

theorem fgpGLft_id (p x : ℝ) : fgpGLft p p x = x := by
  simp [fgpGLft]

/-- Gauge actions compose by adding potentials (bottom link). -/
theorem fgpGBot_comp (p q p' q' x : ℝ) :
    fgpGBot p q (fgpGBot p' q' x) = fgpGBot (p + p') (q + q') x := by
  simp only [fgpGBot]; ring

theorem fgpGRgt_comp (q r q' r' x : ℝ) :
    fgpGRgt q r (fgpGRgt q' r' x) = fgpGRgt (q + q') (r + r') x := by
  simp only [fgpGRgt]; ring

theorem fgpGTop_comp (s r s' r' x : ℝ) :
    fgpGTop s r (fgpGTop s' r' x) = fgpGTop (s + s') (r + r') x := by
  simp only [fgpGTop]; ring

theorem fgpGLft_comp (p s p' s' x : ℝ) :
    fgpGLft p s (fgpGLft p' s' x) = fgpGLft (p + p') (s + s') x := by
  simp only [fgpGLft]; ring

/-- The gauge transform of the zero link is the potential
difference itself. -/
theorem fgpGBot_zero (p q : ℝ) : fgpGBot p q 0 = q - p := by
  simp [fgpGBot]

/-! ## Flat iff pure gauge; flux is the complete invariant -/

/-- **Flat ⇒ pure gauge on the plaquette:** if the flux
vanishes, the connection is a gauge transform of the zero
connection. Witnesses: `p = 0`, `q = bot`, `r = bot + rgt`,
`s = lft`; the top link is then forced by flatness. -/
theorem fgp_exists_gauge_of_flux_eq_zero {bot rgt top lft : ℝ}
    (h : fgpFlux bot rgt top lft = 0) :
    ∃ p q r s : ℝ, bot = fgpGBot p q 0 ∧ rgt = fgpGRgt q r 0 ∧
      top = fgpGTop s r 0 ∧ lft = fgpGLft p s 0 := by
  refine ⟨0, bot, bot + rgt, lft, ?_, ?_, ?_, ?_⟩ <;>
    simp only [fgpGBot, fgpGRgt, fgpGTop, fgpGLft] <;>
    simp only [fgpFlux] at h
  · ring
  · ring
  · linarith
  · ring

/-- **The flux is the complete gauge invariant on the
plaquette:** any two connections with equal flux are related
by a gauge transformation. -/
theorem fgp_gauge_orbit_of_flux_eq {bot rgt top lft bot' rgt' top' lft' : ℝ}
    (h : fgpFlux bot rgt top lft = fgpFlux bot' rgt' top' lft') :
    ∃ p q r s : ℝ, fgpGBot p q bot = bot' ∧ fgpGRgt q r rgt = rgt' ∧
      fgpGTop s r top = top' ∧ fgpGLft p s lft = lft' := by
  refine ⟨0, bot' - bot, (bot' - bot) + (rgt' - rgt), lft' - lft,
    ?_, ?_, ?_, ?_⟩ <;>
    simp only [fgpGBot, fgpGRgt, fgpGTop, fgpGLft] <;>
    simp only [fgpFlux] at h
  · ring
  · ring
  · linarith
  · ring

/-! ## Gluing: discrete Stokes on two plaquettes -/

/-- **Two-plaquette telescoping:** glue a second plaquette to
the right of the first along the shared link `b`. The sum of
the two fluxes is the flux of the `1 × 2` rectangle — the
shared link enters once with each sign and cancels. -/
theorem fgpFlux_two_plaquette (a b c d a₂ b₂ c₂ : ℝ) :
    fgpFlux a b c d + fgpFlux a₂ b₂ c₂ b
      = fgpFlux (a + a₂) b₂ (c + c₂) d := by
  simp only [fgpFlux]; ring

/-! ## Concrete instances -/

/-- A concrete flux, computed: `1 + 2 - 3 - 4 = -4`. -/
theorem fgpFlux_concrete : fgpFlux 1 2 3 4 = -4 := by
  norm_num [fgpFlux]

/-- The unit bottom link alone carries unit flux. -/
theorem fgpFlux_concrete_unit : fgpFlux 1 0 0 0 = 1 := by
  norm_num [fgpFlux]

/-! ## The pre-registered kills -/

/-- **KILL 1 — a single link is not gauge invariant.** The
bottom link genuinely moves under a gauge transformation
(`x ↦ x + q - p` with `q - p = 1` at `x = 0`). Only the closed
loop sum is invariant; no link is. -/
theorem kill_single_link_not_gauge_invariant :
    ¬ ∀ (x p q : ℝ), fgpGBot p q x = x := by
  intro h
  have h1 := h 0 0 1
  norm_num [fgpGBot] at h1

/-- **KILL 2 — an open chain is not gauge invariant.** The
two-link open sum `bot + rgt` still sees the far corner
potential `r - p`; only closing the loop cancels every corner. -/
theorem kill_open_chain_not_gauge_invariant :
    ¬ ∀ (bot rgt p q r : ℝ),
      fgpGBot p q bot + fgpGRgt q r rgt = bot + rgt := by
  intro h
  have h1 := h 0 0 0 0 1
  norm_num [fgpGBot, fgpGRgt] at h1

/-- **KILL 3 — flat does not mean zero.** The connection
`(1, 0, 1, 0)` has flux `0` and a nonzero link: the flux does
not determine the connection (its gauge orbit is the extra
data, per `fgp_gauge_orbit_of_flux_eq`). -/
theorem kill_flat_connection_not_unique :
    ∃ bot rgt top lft : ℝ, fgpFlux bot rgt top lft = 0 ∧ bot ≠ 0 := by
  exact ⟨1, 0, 1, 0, by norm_num [fgpFlux], one_ne_zero⟩

/-- **KILL 4 — orientation matters.** The flux is not
sign-blind: at the unit connection the flux is `1`, and
`1 ≠ -1`, so no orientation-free reading of the flux exists
in this seat. -/
theorem kill_orientation_matters :
    fgpFlux 1 0 0 0 ≠ - fgpFlux 1 0 0 0 := by
  norm_num [fgpFlux]

/-! ## Assembly -/

/-- The seat, assembled: one plaquette, its flux gauge
invariant and complete, flat iff pure gauge, Stokes gluing,
and the single link dead as an invariant — all at once. -/
theorem finiteGaugePlaquetteSeat_assembled :
    (∀ p q r s bot rgt top lft : ℝ,
      fgpFlux (fgpGBot p q bot) (fgpGRgt q r rgt) (fgpGTop s r top)
        (fgpGLft p s lft) = fgpFlux bot rgt top lft) ∧
    (∀ p q r s : ℝ,
      fgpFlux (fgpGBot p q 0) (fgpGRgt q r 0) (fgpGTop s r 0)
        (fgpGLft p s 0) = 0) ∧
    (∀ {bot rgt top lft : ℝ}, fgpFlux bot rgt top lft = 0 →
      ∃ p q r s : ℝ, bot = fgpGBot p q 0 ∧ rgt = fgpGRgt q r 0 ∧
        top = fgpGTop s r 0 ∧ lft = fgpGLft p s 0) ∧
    (∀ a b c d a₂ b₂ c₂ : ℝ,
      fgpFlux a b c d + fgpFlux a₂ b₂ c₂ b
        = fgpFlux (a + a₂) b₂ (c + c₂) d) ∧
    (¬ ∀ (x p q : ℝ), fgpGBot p q x = x) :=
  ⟨fgpFlux_gauge_invariant, fgpFlux_pure_gauge,
   @fgp_exists_gauge_of_flux_eq_zero,
   fgpFlux_two_plaquette, kill_single_link_not_gauge_invariant⟩

end ThetLogos
