import ThetLogos.FiniteGaugePlaquetteSeatPin

/-!
# ThetLogos.GaugeTorusSeatPin

**A `2 × 2` block of plaquettes on a torus — the closed-surface
gauge seat of the DG campaign, extending the single-plaquette
seat of `FiniteGaugePlaquetteSeatPin` (ledger 430).**

The seat is the `2 × 2` periodic lattice: sites `(i, j)` with
`i, j : Fin 2`, and the wrap in both directions made explicit by
the successor `gtpSucc : Fin 2 → Fin 2` (`0 ↦ 1`, `1 ↦ 0`, and
`gtpSucc (gtpSucc i) = i`). Links are `ℝ`-valued (the additive,
log-chart form of an abelian gauge field):

* horizontal links `h i j : (i, j) → (gtpSucc i, j)`,
* vertical links `v i j : (i, j) → (i, gtpSucc j)`.

The plaquette flux at `(i, j)` is the signed loop sum around
that plaquette, using the wrapped links:

`gtpFlux h v i j = h i j + v (gtpSucc i) j - h i (gtpSucc j) - v i j`.

A gauge transformation is a choice of corner potentials
`θ : Fin 2 → Fin 2 → ℝ`; each link shifts by the difference of
its endpoint potentials, with the same wrap:

* `h i j ↦ h i j + θ (gtpSucc i) j - θ i j`,
* `v i j ↦ v i j + θ i (gtpSucc j) - θ i j`.

What is proved, outright, in this seat:

* each of the four plaquette fluxes is gauge invariant;
* **total flux vanishes on the closed surface:** for every
  connection,
  `F(0,0) + F(0,1) + F(1,0) + F(1,1) = 0` identically —
  telescoping on the torus, every link appearing twice with
  opposite signs (once as one plaquette's forward link, once
  as the neighbouring plaquette's wrapped backward link);
* the gauge action composes (potentials add, link by link),
  and a constant potential acts trivially on every link;
* a pure-gauge connection is flat on every plaquette;
* concrete numeric evaluations of the fluxes of a named
  concrete connection (the spike connection below);
* the pre-registered kills: on the **open** `2 × 2` block —
  the same flux formula with `ℕ`-indexed, non-wrapped links,
  so boundary links are distinct — total flux need **not**
  vanish (an explicit connection carries total flux `-1` out
  through its boundary); and on the torus, total flux zero
  does **not** imply each plaquette is flat (the spike
  connection has `F(0,0) = 1`, `F(0,1) = -1`, total `0`).

**FENCE — printed here, binding everywhere this file is cited:**
a `2 × 2` torus, additive `ℝ`-valued links only. This is the
abelian log-chart seat; the additive seat is blind to path
ordering, exactly the nonabelian content it cannot see. This
brick does NOT prove anything about nonabelian gauge theory,
larger lattices, curvature coupling, a lattice theory in the
large, the continuum limit, Yang–Mills, or any mass gap.
FRONTIER: nonabelian seat, larger lattices, curvature
coupling, continuum limit, Yang–Mills — NOT proved, NOT
claimed.

**Grade: NO CLAIM · dials 1/4, moved 0.** Zero sorry. Lane file:
not imported into the root, not committed, not pushed, no census
change; parent integration owns any census update.
-/

namespace ThetLogos

/-! ## The wrap -/

/-- The mod-2 successor on `Fin 2`: `0 ↦ 1`, `1 ↦ 0`. This is
the periodic boundary condition, made explicit: the neighbour
of site `1` in either direction is site `0` again. -/
def gtpSucc (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

/-- The successor sends `0` to `1`. -/
theorem gtpSucc_zero : gtpSucc 0 = 1 := by
  simp [gtpSucc]

/-- The successor wraps: it sends `1` back to `0`. -/
theorem gtpSucc_one : gtpSucc 1 = 0 := by
  simp [gtpSucc]

/-- Wrapping twice is the identity: the torus closes. -/
theorem gtpSucc_succ (i : Fin 2) : gtpSucc (gtpSucc i) = i := by
  fin_cases i <;> simp [gtpSucc]

/-! ## Links, fluxes, and the gauge action on the torus -/

/-- The plaquette flux at `(i, j)`: the signed link sum around
the plaquette, counterclockwise from `(i, j)`, with wrapped
links — bottom `h i j`, right `v (gtpSucc i) j`, top
`h i (gtpSucc j)` backwards, left `v i j` backwards. -/
def gtpFlux (h v : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  h i j + v (gtpSucc i) j - h i (gtpSucc j) - v i j

/-- Gauge action on a horizontal link: shift by the difference
of the endpoint potentials `θ (gtpSucc i) j - θ i j`. -/
def gtpHGauge (θ h : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  h i j + θ (gtpSucc i) j - θ i j

/-- Gauge action on a vertical link: shift by the difference
of the endpoint potentials `θ i (gtpSucc j) - θ i j`. -/
def gtpVGauge (θ v : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  v i j + θ i (gtpSucc j) - θ i j

/-- The total flux: the sum of the four plaquette fluxes
`F(0,0) + F(0,1) + F(1,0) + F(1,1)`. -/
def gtpTotalFlux (h v : Fin 2 → Fin 2 → ℝ) : ℝ :=
  gtpFlux h v 0 0 + gtpFlux h v 0 1 + gtpFlux h v 1 0
    + gtpFlux h v 1 1

/-! ## Gauge invariance of each plaquette flux -/

/-- **Gauge invariance, plaquette by plaquette:** the flux of
a gauge-transformed connection equals the flux of the
original, at every plaquette `(i, j)`. The four corner
potentials cancel in pairs around the closed loop — the wrap
changes nothing, because the same wrapped corner appears with
each sign. -/
theorem gtpFlux_gauge_invariant (θ h v : Fin 2 → Fin 2 → ℝ)
    (i j : Fin 2) :
    gtpFlux (gtpHGauge θ h) (gtpVGauge θ v) i j = gtpFlux h v i j := by
  simp only [gtpFlux, gtpHGauge, gtpVGauge]; ring

/-- The zero connection has zero flux at every plaquette. -/
theorem gtpFlux_zero (i j : Fin 2) :
    gtpFlux (fun _ _ => 0) (fun _ _ => 0) i j = 0 := by
  simp [gtpFlux]

/-- A pure-gauge connection (a gauge transform of the zero
connection) is flat at every plaquette. -/
theorem gtpFlux_pure_gauge (θ : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) :
    gtpFlux (gtpHGauge θ (fun _ _ => 0)) (gtpVGauge θ (fun _ _ => 0))
      i j = 0 := by
  rw [gtpFlux_gauge_invariant]; exact gtpFlux_zero i j

/-! ## Total flux vanishes on the closed surface -/

/-- **Total flux vanishes on the torus:** for every
connection, `F(0,0) + F(0,1) + F(1,0) + F(1,1) = 0`
identically. Telescoping on the closed surface: expanding the
four fluxes with `gtpSucc 0 = 1` and `gtpSucc 1 = 0`, each of
the eight links appears exactly twice, once with each sign —
the right link of one plaquette is the left link of its
wrapped neighbour, and the top link of one plaquette is the
bottom link of the plaquette above it, across the wrap. There
is no boundary for the flux to escape through. -/
theorem gtpTotalFlux_vanishes (h v : Fin 2 → Fin 2 → ℝ) :
    gtpTotalFlux h v = 0 := by
  simp only [gtpTotalFlux, gtpFlux, gtpSucc_zero, gtpSucc_one]; ring

/-- The total flux is gauge invariant — here, because it is
identically zero before and after the transformation. -/
theorem gtpTotalFlux_gauge_invariant (θ h v : Fin 2 → Fin 2 → ℝ) :
    gtpTotalFlux (gtpHGauge θ h) (gtpVGauge θ v) = gtpTotalFlux h v := by
  rw [gtpTotalFlux_vanishes, gtpTotalFlux_vanishes]

/-! ## The gauge action: composition and constant potentials -/

/-- Gauge actions compose on horizontal links: transforming
by `θ` and then by `θ'` is transforming by the pointwise sum
of the potentials. -/
theorem gtpHGauge_comp (θ θ' h : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) :
    gtpHGauge θ' (gtpHGauge θ h) i j
      = gtpHGauge (fun a b => θ a b + θ' a b) h i j := by
  simp only [gtpHGauge]; ring

/-- Gauge actions compose on vertical links: transforming by
`θ` and then by `θ'` is transforming by the pointwise sum of
the potentials. -/
theorem gtpVGauge_comp (θ θ' v : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) :
    gtpVGauge θ' (gtpVGauge θ v) i j
      = gtpVGauge (fun a b => θ a b + θ' a b) v i j := by
  simp only [gtpVGauge]; ring

/-- A constant potential acts trivially on every horizontal
link: both endpoint potentials are the same constant, so the
shift is `c - c = 0`, wrap included. -/
theorem gtpHGauge_const (c : ℝ) (h : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) :
    gtpHGauge (fun _ _ => c) h i j = h i j := by
  simp only [gtpHGauge]; ring

/-- A constant potential acts trivially on every vertical
link. -/
theorem gtpVGauge_const (c : ℝ) (v : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) :
    gtpVGauge (fun _ _ => c) v i j = v i j := by
  simp only [gtpVGauge]; ring

/-! ## The open block: same fluxes, no wrap -/

/-- The plaquette flux on the **open** block: the same signed
loop sum, but the links are `ℕ`-indexed with no wrap, so the
links on the boundary of the `2 × 2` block are distinct links,
not the wrapped images of the opposite side. -/
def gtpOpenFlux (ho vo : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  ho i j + vo (i + 1) j - ho i (j + 1) - vo i j

/-- The total flux on the open block: the sum of the four
plaquette fluxes `F(0,0) + F(0,1) + F(1,0) + F(1,1)` with the
open (non-wrapped) fluxes. -/
def gtpOpenTotalFlux (ho vo : ℕ → ℕ → ℝ) : ℝ :=
  gtpOpenFlux ho vo 0 0 + gtpOpenFlux ho vo 0 1
    + gtpOpenFlux ho vo 1 0 + gtpOpenFlux ho vo 1 1

/-- The concrete open connection for the kill: a single unit
horizontal link on the top boundary of the open block
(`ho 0 2 = 1`), every other horizontal link zero. -/
def gtpOpenSpikeH (i j : ℕ) : ℝ := if i = 0 ∧ j = 2 then 1 else 0

/-- The open spike's total flux, computed: the interior links
cancel as usual, but the unit boundary link has no wrapped
partner to cancel it, and the total is `-1`, not `0`. -/
theorem gtpOpenTotalFlux_spike :
    gtpOpenTotalFlux gtpOpenSpikeH (fun _ _ => 0) = -1 := by
  norm_num [gtpOpenTotalFlux, gtpOpenFlux, gtpOpenSpikeH]

/-! ## Concrete connections on the torus -/

/-- The spike connection on the torus: a single unit
horizontal link at `(0, 0)`, every other horizontal link
zero. -/
def gtpSpikeH (i j : Fin 2) : ℝ := if i = 0 ∧ j = 0 then 1 else 0

/-- The identically zero link field, named for the concrete
evaluations. -/
def gtpZeroLink (_ _ : Fin 2) : ℝ := 0

/-- Concrete evaluation: the spike plaquette itself carries
flux `1`. -/
theorem gtpFlux_spike_00 : gtpFlux gtpSpikeH gtpZeroLink 0 0 = 1 := by
  norm_num [gtpFlux, gtpSpikeH, gtpZeroLink, gtpSucc]

/-- Concrete evaluation: the plaquette above the spike
carries flux `-1` — on the torus the spike link is that
plaquette's *top* link, across the wrap (`gtpSucc 1 = 0`). -/
theorem gtpFlux_spike_01 : gtpFlux gtpSpikeH gtpZeroLink 0 1 = -1 := by
  norm_num [gtpFlux, gtpSpikeH, gtpZeroLink, gtpSucc]

/-- Concrete evaluation: the plaquette to the right of the
spike is flat. -/
theorem gtpFlux_spike_10 : gtpFlux gtpSpikeH gtpZeroLink 1 0 = 0 := by
  norm_num [gtpFlux, gtpSpikeH, gtpZeroLink, gtpSucc]

/-- Concrete evaluation: the diagonal plaquette is flat. -/
theorem gtpFlux_spike_11 : gtpFlux gtpSpikeH gtpZeroLink 1 1 = 0 := by
  norm_num [gtpFlux, gtpSpikeH, gtpZeroLink, gtpSucc]

/-- Concrete evaluation: the spike connection's total flux is
`1 + (-1) + 0 + 0 = 0`, as the closed-surface theorem
requires. -/
theorem gtpTotalFlux_spike : gtpTotalFlux gtpSpikeH gtpZeroLink = 0 :=
  gtpTotalFlux_vanishes gtpSpikeH gtpZeroLink

/-! ## The pre-registered kills -/

/-- **KILL 1 — on the open block, total flux need not
vanish.** The same `2 × 2` fluxes without the wrap: the
explicit spike connection on the open block has total flux
`-1 ≠ 0`. The boundary carries the flux; closing the surface
(the wrap identifying the boundary links with the opposite
side's links) is exactly what forces the total to zero in
`gtpTotalFlux_vanishes`. -/
theorem gtpKill_open_total_flux_need_not_vanish :
    ∃ ho vo : ℕ → ℕ → ℝ, gtpOpenTotalFlux ho vo ≠ 0 := by
  refine ⟨gtpOpenSpikeH, (fun _ _ => 0), ?_⟩
  rw [gtpOpenTotalFlux_spike]; norm_num

/-- **KILL 2 — total flux zero does not imply each plaquette
flat.** The spike connection on the torus has total flux `0`
(the closed-surface theorem) but its `(0, 0)` plaquette
carries flux `1 ≠ 0`: the vanishing total is a cancellation
between plaquettes (`1` against `-1` across the wrap), not
flatness. -/
theorem gtpKill_total_zero_not_each_flat :
    ∃ h v : Fin 2 → Fin 2 → ℝ,
      gtpTotalFlux h v = 0 ∧ gtpFlux h v 0 0 ≠ 0 :=
  ⟨gtpSpikeH, gtpZeroLink, gtpTotalFlux_spike,
   by rw [gtpFlux_spike_00]; norm_num⟩

/-! ## Assembly -/

/-- The seat, assembled: a `2 × 2` torus of plaquettes, each
flux gauge invariant, the total flux identically zero on the
closed surface, the gauge action composing by addition of
potentials with constant potentials trivial, the open block
dead as a closed surface (its total flux can be `-1`), and
total-zero dead as flatness (the spike has a plaquette of
flux `1` at total `0`) — all at once. -/
theorem gtpGaugeTorusSeat_assembled :
    (∀ (θ h v : Fin 2 → Fin 2 → ℝ) (i j : Fin 2),
      gtpFlux (gtpHGauge θ h) (gtpVGauge θ v) i j
        = gtpFlux h v i j) ∧
    (∀ h v : Fin 2 → Fin 2 → ℝ, gtpTotalFlux h v = 0) ∧
    (∀ (θ θ' h : Fin 2 → Fin 2 → ℝ) (i j : Fin 2),
      gtpHGauge θ' (gtpHGauge θ h) i j
        = gtpHGauge (fun a b => θ a b + θ' a b) h i j) ∧
    (∀ (θ θ' v : Fin 2 → Fin 2 → ℝ) (i j : Fin 2),
      gtpVGauge θ' (gtpVGauge θ v) i j
        = gtpVGauge (fun a b => θ a b + θ' a b) v i j) ∧
    (∀ (c : ℝ) (h : Fin 2 → Fin 2 → ℝ) (i j : Fin 2),
      gtpHGauge (fun _ _ => c) h i j = h i j) ∧
    (∀ (c : ℝ) (v : Fin 2 → Fin 2 → ℝ) (i j : Fin 2),
      gtpVGauge (fun _ _ => c) v i j = v i j) ∧
    (∃ ho vo : ℕ → ℕ → ℝ, gtpOpenTotalFlux ho vo ≠ 0) ∧
    (∃ h v : Fin 2 → Fin 2 → ℝ,
      gtpTotalFlux h v = 0 ∧ gtpFlux h v 0 0 ≠ 0) :=
  ⟨gtpFlux_gauge_invariant, gtpTotalFlux_vanishes, gtpHGauge_comp,
   gtpVGauge_comp, gtpHGauge_const, gtpVGauge_const,
   gtpKill_open_total_flux_need_not_vanish,
   gtpKill_total_zero_not_each_flat⟩

end ThetLogos
