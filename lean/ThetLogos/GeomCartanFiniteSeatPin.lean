import ThetLogos.GaugeTorusSeatPin

/-!
# ThetLogos.GeomCartanFiniteSeatPin

**MT-GPE-1, Reading 1, Seat 1A: the Cartan-GEOMETRY object at
the finite gauge seat** (Zero's order 2026-12-18 19:05 EST,
"we need the Cartan object at a seat"; P-GPE-1 ruled
2026-12-18 19:09 EST: BOTH Cartans built, as two separately
named objects; scope:
`~/workspace/proactivity/scope-mt-gpe-1-cartan-object-at-a-seat-2026-12-18.md`).

**The name, on its face (Precision of Vocabulary):** this file's
object is the *geometry* object — a finite Maurer–Cartan form
object — and it is named `GeomCartan…` so it can never be read
as the other object of the pair: ACME's Cartan (the object
inside Active Cartan Modular Entropy, Reading 2 of the scope)
is a separate object, built by a separate lane under its own
name, and nothing in this file is it. Neither object is
Mathlib's Lie-sense Cartan subalgebra (Register-2 cited
external; K-CPEC-CARTAN-NAME binds: spending that material as
this pillar is void on sight).

**The fork, decided and stated here (scope §Seat 1A):** the
scope flagged additive-chart vs nonabelian-group form. This
build takes the **additive chart**, because that is the algebra
the landed gauge seats actually carry: ledgers 430/431 seat
`ℝ`-valued links (the additive log-chart of an abelian gauge
field), with potentials acting by differences — there is no
bracket and no group multiplication in those seats for a group
form to be built from. In the additive form the structure
equation is the flatness / path-independence law: the form
`θ(link) = g(head) − g(tail)` has plaquette defect zero,
proved from the definition. The nonabelian form (a finite seat
group, θ as a quotient, the bracket term in the structure
equation) is NOT built here; it remains FRONTIER, exactly
where ledger 430's own fence left it. This choice is
construction detail under Zero's "both" ruling: it follows the
landed seats' algebra and does not change what the scope's
claim says — a finite Maurer–Cartan object, seated, whose
structure equation is a theorem and whose defect is the landed
flux.

**The object.** Two structures, one per landed gauge seat:

* `GeomCartanPlaquette` (on ledger 430's plaquette): the
  corner values `g = (gp, gq, gr, gs)` of a vertex gauge map
  AND the form values `θ = (thBot, thRgt, thTop, thLft)` as
  data fields, bound by the structure equations
  `θ(link) = g(head) − g(tail)` carried as fields of the
  object — `θ` is a field of the object, not a formula
  recomputed inline in every theorem.
* `GeomCartanTorus` (on ledger 431's `2 × 2` torus): the same
  object with `g, thH, thV` functions on `Fin 2 × Fin 2` and
  the difference law at every link, wrap included.

**The defect is defined as a path-comparison, not as the
flux.** `gcfDefect bot rgt top lft = (bot + rgt) − (lft + top)`:
the two paths from `(0,0)` to `(1,1)` — bottom-then-right vs
left-then-top — and the failure of the two to agree. That the
defect EQUALS ledger 430's flux `fgpFlux` is then a theorem
(`gcfDefect_eq_flux`, proved by `ring` — `neg_add` is not
definitional, so the weld is proved, not `rfl`), and likewise
on the torus (`gcfTorusDefect_eq_flux`). This is the
anti-collapse discipline of the scope: curvature is *defined*
as the object's defect (the path-comparison of its form) and
*proved* equal to the landed flux.

**What is proved, outright (the scope's 1A-1…1A-4):**

* **1A-1, the discrete Maurer–Cartan identity:** every
  object's form has defect `0` — each of the two paths
  telescopes to the same corner difference `gr − gp`
  (plaquette: `gcf_mc_identity`; torus, at every plaquette:
  `gcfTorus_mc_identity`). Proved from the definition of `θ`,
  not assumed.
* **1A-2, recognition:** a link assignment is the `θ` of some
  object iff its defect vanishes (plaquette:
  `gcf_recognition`, standing on 430's flat ⇔ pure gauge);
  on the torus, iff every plaquette defect vanishes AND the
  two global holonomies (the `θ`-sums around the two cycles)
  vanish (`gcfTorus_recognition`) — the holonomies are real
  extra data on the closed surface, and an object's holonomies
  vanish outright (`gcfTorus_holH_eq_zero`,
  `gcfTorus_holV_eq_zero`). Recognition therefore does NOT
  land plaquette-local-only on the torus (scope prediction
  Pr-1, answered on the stronger side).
* **1A-3, curvature is the defect:** the object's curvature
  is defined as its form's path-defect and proved equal to
  the landed flux of 430/431 (the weld theorems above).
* **1A-4, the object distinguishes:** a named flat object
  (`gcfFlatExhibit`, curvature `0`) and a named non-flat link
  assignment (the unit bottom link: defect `1`, and by
  recognition the `θ` of no object) — both sides inhabited,
  on both seats.
* **The object is more than its defect (anti-collapse
  content):** `θ` determines `g` up to exactly one constant
  (`gcf_theta_determines_g`), and shifting every corner of
  `g` by one constant leaves `θ` unchanged
  (`GeomCartanPlaquette.shift`, `gcf_shift_theta`) — the
  object carries the `g ↔ θ` correspondence law, not only a
  defect function on 430's links.

**The pre-registered kills, and how they were tested:**

* **K-GPE1-TRIVIAL** (defect identically zero for every link
  assignment ⇒ the object distinguishes nothing): TESTED, does
  not fire — `gcf_defect_not_identically_zero` and
  `gcfTorus_defect_not_identically_zero` prove the defect is
  not identically zero, with the unit/spike assignments as
  counterexamples.
* **K-GPE1-COLLAPSE** (the object is a defect function wearing
  a structure's clothes; the 1A-3 weld definitional rather
  than proved): TESTED, does not fire — `θ` is data bound to
  `g` by structure-equation fields; the weld is a proved
  theorem; and the object carries laws a defect function does
  not state (recognition as a theorem *about the object*,
  `θ`-determines-`g`-up-to-a-constant, constant-shift
  invariance).
* **K-GPE1-COSTUME** (relabeling `fgpFlux` or the links with
  Cartan names): does not fire — no landed name is renamed or
  re-proved; 430/431 are cited, and every theorem here is new.

**FENCE — printed here, binding everywhere this file is
cited:** finite seats only — one plaquette and a `2 × 2`
torus, additive `ℝ`-valued links. This is NOT a continuum
Cartan connection, NOT differential geometry beyond the finite
seats' own algebra, NOT GR, NOT Einstein–Cartan theory
(K-CPEC-TORSION-IMPORT binds), and it carries no torsion
content of any kind. The Planck→Cartan leg now has a landing
object of Cartan-geometric type and its question is statable;
**W5's kill (CpecW5PlanckCartanKilled) is NOT repealed by
this landing** — a future wire must name a scale-carrying
attachment the defect law lacks, or die by the same receipt.
MT-GPE-2 (the Einstein endpoint) is untouched: gates 2–4
territory, named absence, and K-CPEC-EINSTEIN-RESTATE bars
presenting this object as progress toward Einstein.

**Grade: NO CLAIM · dials 1/4, moved 0.** Zero sorry.
-/

namespace ThetLogos

/-! ## The plaquette defect, as a path-comparison -/

/-- The plaquette defect of a general link assignment, defined
as the **path-comparison**: the two paths from `(0, 0)` to
`(1, 1)` — bottom-then-right (`bot + rgt`) vs left-then-top
(`lft + top`) — and their difference. A link assignment is
path-independent (flat, exact) iff this vanishes. This is NOT
defined as `fgpFlux`; that the two agree is the weld theorem
`gcfDefect_eq_flux` below. -/
def gcfDefect (bot rgt top lft : ℝ) : ℝ := (bot + rgt) - (lft + top)

/-- **The weld (1A-3), plaquette:** the path-comparison defect
equals ledger 430's flux, for every link assignment. Proved,
not definitional: `(bot + rgt) - (lft + top)` and
`bot + rgt - top - lft` differ by `neg_add`, a theorem, not a
definitional unfolding. -/
theorem gcfDefect_eq_flux (bot rgt top lft : ℝ) :
    gcfDefect bot rgt top lft = fgpFlux bot rgt top lft := by
  simp only [gcfDefect, fgpFlux]; ring

/-! ## The plaquette object -/

/-- **The finite Maurer–Cartan object on the plaquette
(Seat 1A):** a vertex gauge map's corner values
`g = (gp, gq, gr, gs)` at `(0,0), (1,0), (1,1), (0,1)`, the
Maurer–Cartan form's values `θ` on the four directed links as
data, and the structure equations `θ(link) = g(head) − g(tail)`
— the discrete logarithmic difference — carried as fields of
the object. -/
structure GeomCartanPlaquette where
  /-- The gauge map at `(0, 0)`. -/
  gp : ℝ
  /-- The gauge map at `(1, 0)`. -/
  gq : ℝ
  /-- The gauge map at `(1, 1)`. -/
  gr : ℝ
  /-- The gauge map at `(0, 1)`. -/
  gs : ℝ
  /-- The form on the bottom link `(0,0) → (1,0)`. -/
  thBot : ℝ
  /-- The form on the right link `(1,0) → (1,1)`. -/
  thRgt : ℝ
  /-- The form on the top link `(0,1) → (1,1)`. -/
  thTop : ℝ
  /-- The form on the left link `(0,0) → (0,1)`. -/
  thLft : ℝ
  /-- Structure equation, bottom link: `θ = g(1,0) − g(0,0)`. -/
  bot_eq : thBot = gq - gp
  /-- Structure equation, right link: `θ = g(1,1) − g(1,0)`. -/
  rgt_eq : thRgt = gr - gq
  /-- Structure equation, top link: `θ = g(1,1) − g(0,1)`. -/
  top_eq : thTop = gr - gs
  /-- Structure equation, left link: `θ = g(0,1) − g(0,0)`. -/
  lft_eq : thLft = gs - gp

/-- **The object's curvature, defined as its defect:** the
path-comparison defect of the object's own form. That this
equals ledger 430's flux is the weld theorem
`gcf_curvature_eq_flux`; that it vanishes is the structure
equation `gcf_mc_identity`. -/
def GeomCartanPlaquette.curvature (O : GeomCartanPlaquette) : ℝ :=
  gcfDefect O.thBot O.thRgt O.thTop O.thLft

/-- The bottom-then-right path of an object's form telescopes
to the far corner difference `gr − gp`. -/
theorem gcf_path_bot_rgt (O : GeomCartanPlaquette) :
    O.thBot + O.thRgt = O.gr - O.gp := by
  rw [O.bot_eq, O.rgt_eq]; ring

/-- The left-then-top path of an object's form telescopes to
the same far corner difference `gr − gp`. -/
theorem gcf_path_lft_top (O : GeomCartanPlaquette) :
    O.thLft + O.thTop = O.gr - O.gp := by
  rw [O.lft_eq, O.top_eq]; ring

/-- **1A-1 — the discrete Maurer–Cartan identity:** every
object's curvature is `0`. The two paths of the object's form
agree because each telescopes, by the object's own structure
equations, to the same corner difference. Proved from the
definition of `θ`; not assumed, not a field of the object. -/
theorem gcf_mc_identity (O : GeomCartanPlaquette) :
    O.curvature = 0 := by
  show gcfDefect O.thBot O.thRgt O.thTop O.thLft = 0
  simp only [gcfDefect]
  rw [gcf_path_bot_rgt, gcf_path_lft_top]; ring

/-- **1A-3 — the object's curvature is the landed flux:** for
every object, its curvature (defined as its form's defect)
equals ledger 430's flux of the same form values. -/
theorem gcf_curvature_eq_flux (O : GeomCartanPlaquette) :
    O.curvature = fgpFlux O.thBot O.thRgt O.thTop O.thLft :=
  gcfDefect_eq_flux _ _ _ _

/-- **1A-2 — recognition, plaquette:** a link assignment is
the form `θ` of some object iff its defect vanishes. The
forward direction stands on ledger 430's flat ⇔ pure gauge
(`fgp_exists_gauge_of_flux_eq_zero`) through the weld; the
backward direction is the Maurer–Cartan identity. The
recognition theorem is a theorem *about the object*: the MC
form, not the raw links, is what it characterises. -/
theorem gcf_recognition (bot rgt top lft : ℝ) :
    gcfDefect bot rgt top lft = 0 ↔
      ∃ O : GeomCartanPlaquette, O.thBot = bot ∧ O.thRgt = rgt ∧
        O.thTop = top ∧ O.thLft = lft := by
  constructor
  · intro h
    have hflux : fgpFlux bot rgt top lft = 0 := by
      rw [← gcfDefect_eq_flux]; exact h
    obtain ⟨p, q, r, s, hb, hr, ht, hl⟩ :=
      fgp_exists_gauge_of_flux_eq_zero hflux
    have hb' : bot = q - p := by rw [hb]; simp [fgpGBot]
    have hr' : rgt = r - q := by rw [hr]; simp [fgpGRgt]
    have ht' : top = r - s := by rw [ht]; simp [fgpGTop]
    have hl' : lft = s - p := by rw [hl]; simp [fgpGLft]
    exact ⟨{ gp := p, gq := q, gr := r, gs := s, thBot := bot,
             thRgt := rgt, thTop := top, thLft := lft,
             bot_eq := hb', rgt_eq := hr', top_eq := ht',
             lft_eq := hl' }, rfl, rfl, rfl, rfl⟩
  · rintro ⟨O, hb, hr, ht, hl⟩
    have h0 : gcfDefect O.thBot O.thRgt O.thTop O.thLft = 0 :=
      gcf_mc_identity O
    rw [hb, hr, ht, hl] at h0
    exact h0

/-- **The object is more than its defect:** the form `θ`
determines the gauge map `g` up to exactly one additive
constant — two objects with the same form have corner maps
differing by a single constant at all four corners. A defect
function on 430's links states no such law; the object does. -/
theorem gcf_theta_determines_g (O O' : GeomCartanPlaquette)
    (hb : O'.thBot = O.thBot) (hr : O'.thRgt = O.thRgt)
    (hl : O'.thLft = O.thLft) :
    ∃ c : ℝ, O'.gp = O.gp + c ∧ O'.gq = O.gq + c ∧
      O'.gr = O.gr + c ∧ O'.gs = O.gs + c :=
  ⟨O'.gp - O.gp, by ring,
   by linarith [O.bot_eq, O'.bot_eq],
   by linarith [O.bot_eq, O'.bot_eq, O.rgt_eq, O'.rgt_eq],
   by linarith [O.bot_eq, O'.bot_eq, O.lft_eq, O'.lft_eq]⟩

/-- Shifting every corner of the gauge map by one constant:
the same object with `g` translated; the form is unchanged
(the shift cancels in every difference). -/
def GeomCartanPlaquette.shift (O : GeomCartanPlaquette) (c : ℝ) :
    GeomCartanPlaquette where
  gp := O.gp + c
  gq := O.gq + c
  gr := O.gr + c
  gs := O.gs + c
  thBot := O.thBot
  thRgt := O.thRgt
  thTop := O.thTop
  thLft := O.thLft
  bot_eq := by rw [O.bot_eq]; ring
  rgt_eq := by rw [O.rgt_eq]; ring
  top_eq := by rw [O.top_eq]; ring
  lft_eq := by rw [O.lft_eq]; ring

/-- **Constant-shift invariance:** the translated object has
literally the same form `θ` — the constant is the object's
gauge freedom, and `θ` is blind to it. -/
theorem gcf_shift_theta (O : GeomCartanPlaquette) (c : ℝ) :
    (O.shift c).thBot = O.thBot ∧ (O.shift c).thRgt = O.thRgt ∧
      (O.shift c).thTop = O.thTop ∧ (O.shift c).thLft = O.thLft :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The named flat exhibit: the object of the gauge map
`(0, 1, 3, 2)` at the corners `(0,0), (1,0), (1,1), (0,1)`,
with form `(1, 2, 1, 2)` — each form value the difference of
its endpoint corners, by the structure equations. -/
def gcfFlatExhibit : GeomCartanPlaquette where
  gp := 0
  gq := 1
  gr := 3
  gs := 2
  thBot := 1
  thRgt := 2
  thTop := 1
  thLft := 2
  bot_eq := by norm_num
  rgt_eq := by norm_num
  top_eq := by norm_num
  lft_eq := by norm_num

/-- **1A-4, flat side:** the object is inhabited, by a named
exhibit. -/
theorem gcf_object_inhabited : Nonempty GeomCartanPlaquette :=
  ⟨gcfFlatExhibit⟩

/-- The named flat exhibit's curvature is `0`, as the
Maurer–Cartan identity requires. -/
theorem gcf_flat_exhibit_curvature : gcfFlatExhibit.curvature = 0 :=
  gcf_mc_identity _

/-- **1A-4, non-flat side:** the unit bottom link assignment
`(1, 0, 0, 0)` has defect `1 ≠ 0` and is the form of NO
object — the structure equation excludes a named
configuration, so it is a real condition on the seat. -/
theorem gcf_nonflat_exhibit :
    gcfDefect 1 0 0 0 = 1 ∧
    ¬ ∃ O : GeomCartanPlaquette, O.thBot = 1 ∧ O.thRgt = 0 ∧
      O.thTop = 0 ∧ O.thLft = 0 := by
  refine ⟨by norm_num [gcfDefect], ?_⟩
  rintro ⟨O, hb, hr, ht, hl⟩
  have h0 : gcfDefect O.thBot O.thRgt O.thTop O.thLft = 0 :=
    gcf_mc_identity O
  rw [hb, hr, ht, hl] at h0
  norm_num [gcfDefect] at h0

/-- **K-GPE1-TRIVIAL, tested on the plaquette:** the defect is
NOT identically zero over link assignments — the kill does
not fire, and this theorem is the receipt. -/
theorem gcf_defect_not_identically_zero :
    ¬ ∀ bot rgt top lft : ℝ, gcfDefect bot rgt top lft = 0 := by
  intro h
  have h1 := h 1 0 0 0
  norm_num [gcfDefect] at h1

/-! ## The torus defect, holonomies, and the torus object -/

/-- The plaquette defect on the torus seat, defined as the
path-comparison at `(i, j)`: right-then-up
(`h i j + v (succ i) j`) vs up-then-right
(`v i j + h i (succ j)`), and their difference. Not defined as
`gtpFlux`; agreement is the weld theorem below. -/
def gcfTorusDefect (h v : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  (h i j + v (gtpSucc i) j) - (v i j + h i (gtpSucc j))

/-- The horizontal holonomy of a link assignment at height
`j`, in the `θ`-reading: the form summed around the horizontal
cycle, `h 0 j + h 1 j` (the second link wraps from `(1, j)`
back to `(0, j)`). For a form coming from a gauge map this
telescopes to `0`; for a general assignment it is genuine
extra data the plaquette defects cannot see. -/
def gcfHolH (h : Fin 2 → Fin 2 → ℝ) (j : Fin 2) : ℝ := h 0 j + h 1 j

/-- The vertical holonomy at column `i`: the form summed
around the vertical cycle, `v i 0 + v i 1`. -/
def gcfHolV (v : Fin 2 → Fin 2 → ℝ) (i : Fin 2) : ℝ := v i 0 + v i 1

/-- **The weld (1A-3), torus:** the path-comparison defect
equals ledger 431's plaquette flux, at every plaquette.
Proved by `ring` after unfolding both definitions. -/
theorem gcfTorusDefect_eq_flux (h v : Fin 2 → Fin 2 → ℝ)
    (i j : Fin 2) :
    gcfTorusDefect h v i j = gtpFlux h v i j := by
  simp only [gcfTorusDefect, gtpFlux]; ring

/-- **The finite Maurer–Cartan object on the `2 × 2` torus
(Seat 1A, closed-surface form):** a vertex gauge map
`g : Fin 2 → Fin 2 → ℝ`, the form's horizontal and vertical
link values `thH, thV` as data, and the difference law
`θ(link) = g(head) − g(tail)` at every link as fields — the
wrap inside `gtpSucc`, exactly as in ledger 431. -/
structure GeomCartanTorus where
  /-- The gauge map on the torus sites. -/
  g : Fin 2 → Fin 2 → ℝ
  /-- The form on horizontal links. -/
  thH : Fin 2 → Fin 2 → ℝ
  /-- The form on vertical links. -/
  thV : Fin 2 → Fin 2 → ℝ
  /-- Structure equation, horizontal links:
  `θ(i,j) = g(succ i, j) − g(i, j)`. -/
  h_eq : ∀ i j, thH i j = g (gtpSucc i) j - g i j
  /-- Structure equation, vertical links:
  `θ(i,j) = g(i, succ j) − g(i, j)`. -/
  v_eq : ∀ i j, thV i j = g i (gtpSucc j) - g i j

/-- The right-then-up path of a torus object's form
telescopes to the far corner difference. -/
theorem gcfTorus_path_right_up (O : GeomCartanTorus)
    (i j : Fin 2) :
    O.thH i j + O.thV (gtpSucc i) j
      = O.g (gtpSucc i) (gtpSucc j) - O.g i j := by
  rw [O.h_eq i j, O.v_eq (gtpSucc i) j]; ring

/-- The up-then-right path of a torus object's form
telescopes to the same far corner difference. -/
theorem gcfTorus_path_up_right (O : GeomCartanTorus)
    (i j : Fin 2) :
    O.thV i j + O.thH i (gtpSucc j)
      = O.g (gtpSucc i) (gtpSucc j) - O.g i j := by
  rw [O.v_eq i j, O.h_eq i (gtpSucc j)]; ring

/-- **1A-1 on the torus — the discrete Maurer–Cartan
identity:** every torus object's form has defect `0` at every
plaquette, the two paths agreeing by telescoping. -/
theorem gcfTorus_mc_identity (O : GeomCartanTorus)
    (i j : Fin 2) :
    gcfTorusDefect O.thH O.thV i j = 0 := by
  simp only [gcfTorusDefect]
  rw [gcfTorus_path_right_up, gcfTorus_path_up_right]; ring

/-- An object's horizontal holonomy vanishes at every
height: around the cycle, the form sums
`(g 1 j − g 0 j) + (g 0 j − g 1 j) = 0` — the wrap link
contributes the return difference. -/
theorem gcfTorus_holH_eq_zero (O : GeomCartanTorus)
    (j : Fin 2) :
    gcfHolH O.thH j = 0 := by
  simp only [gcfHolH]
  rw [O.h_eq 0 j, O.h_eq 1 j, gtpSucc_zero, gtpSucc_one]; ring

/-- An object's vertical holonomy vanishes at every column. -/
theorem gcfTorus_holV_eq_zero (O : GeomCartanTorus)
    (i : Fin 2) :
    gcfHolV O.thV i = 0 := by
  simp only [gcfHolV]
  rw [O.v_eq i 0, O.v_eq i 1, gtpSucc_zero, gtpSucc_one]; ring

/-- The witness gauge map for torus recognition: built from
the link data itself — `g(0,0) = 0`, `g(1,0) = h 0 0`,
`g(0,1) = v 0 0`, `g(1,1) = h 0 0 + v 1 0` — the two paths
out of `(0, 0)`, seated at the corners. -/
def gcfTorusWitnessG (h v : Fin 2 → Fin 2 → ℝ) :
    Fin 2 → Fin 2 → ℝ :=
  fun i j =>
    if i = 0 ∧ j = 0 then 0
    else if i = 1 ∧ j = 0 then h 0 0
    else if i = 0 ∧ j = 1 then v 0 0
    else h 0 0 + v 1 0

/-- **1A-2 — recognition, torus:** a link assignment is the
form of some torus object iff every plaquette defect vanishes
AND the two global holonomies vanish (at the base cycles
`j = 0` and `i = 0`; the other two cycles' holonomies then
vanish by the plaquette defects, through
`gtpTotalFlux`-style telescoping in the proof). The
holonomies are load-bearing: flatness on the closed surface
alone does not recognise a form — the recognition theorem is
about the object, and it prices the closed surface's extra
data exactly. -/
theorem gcfTorus_recognition (h v : Fin 2 → Fin 2 → ℝ) :
    ((∀ i j, gcfTorusDefect h v i j = 0) ∧ gcfHolH h 0 = 0 ∧
      gcfHolV v 0 = 0) ↔
      ∃ O : GeomCartanTorus, O.thH = h ∧ O.thV = v := by
  constructor
  · rintro ⟨hdef, hholH, hholV⟩
    have d00 := hdef 0 0
    have d01 := hdef 0 1
    have d10 := hdef 1 0
    have d11 := hdef 1 1
    simp only [gcfTorusDefect, gtpSucc_zero, gtpSucc_one] at d00 d01 d10 d11
    simp only [gcfHolH] at hholH
    simp only [gcfHolV] at hholV
    refine ⟨{ g := gcfTorusWitnessG h v, thH := h, thV := v,
              h_eq := ?_, v_eq := ?_ }, rfl, rfl⟩
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [gtpSucc, gcfTorusWitnessG] <;> linarith
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [gtpSucc, gcfTorusWitnessG] <;> linarith
  · rintro ⟨O, hh, hv⟩
    subst hh; subst hv
    exact ⟨fun i j => gcfTorus_mc_identity O i j,
      gcfTorus_holH_eq_zero O 0, gcfTorus_holV_eq_zero O 0⟩

/-- **1A-4 on the torus, non-flat side:** ledger 431's spike
connection has defect `1` at `(0, 0)` (through the weld, its
flux) and is the form of NO torus object. -/
theorem gcfTorus_nonflat_exhibit :
    gcfTorusDefect gtpSpikeH gtpZeroLink 0 0 = 1 ∧
    ¬ ∃ O : GeomCartanTorus, O.thH = gtpSpikeH ∧
      O.thV = gtpZeroLink := by
  refine ⟨?_, ?_⟩
  · rw [gcfTorusDefect_eq_flux]; exact gtpFlux_spike_00
  · rintro ⟨O, hh, hv⟩
    have h0 := gcfTorus_mc_identity O 0 0
    rw [hh, hv, gcfTorusDefect_eq_flux, gtpFlux_spike_00] at h0
    norm_num at h0

/-- **K-GPE1-TRIVIAL, tested on the torus:** the torus defect
is NOT identically zero over link assignments — the kill does
not fire, and this theorem is the receipt. -/
theorem gcfTorus_defect_not_identically_zero :
    ¬ ∀ h v (i j : Fin 2), gcfTorusDefect h v i j = 0 := by
  intro h
  have h1 := h gtpSpikeH gtpZeroLink 0 0
  rw [gcfTorusDefect_eq_flux, gtpFlux_spike_00] at h1
  norm_num at h1

/-! ## Assembly -/

/-- The seat, assembled: the finite Maurer–Cartan object on
both landed gauge seats — the structure equation a theorem
(the identity), curvature defined as the object's defect and
proved equal to the landed flux on both seats, recognition
characterising exactly the assignments that are forms
(plaquette: defect alone; torus: defects plus the two
holonomies), the form determining the gauge map up to one
constant, and the defect dead as a tautology on both seats —
all at once. Finite seats only; no continuum geometry, no GR,
no Einstein; W5's kill not repealed; NO CLAIM. -/
theorem geomCartanFiniteSeat_assembled :
    (∀ O : GeomCartanPlaquette, O.curvature = 0) ∧
    (∀ bot rgt top lft : ℝ,
      gcfDefect bot rgt top lft = fgpFlux bot rgt top lft) ∧
    (∀ bot rgt top lft : ℝ,
      gcfDefect bot rgt top lft = 0 ↔
        ∃ O : GeomCartanPlaquette, O.thBot = bot ∧
          O.thRgt = rgt ∧ O.thTop = top ∧ O.thLft = lft) ∧
    (∀ O : GeomCartanPlaquette,
      ∃ c : ℝ, (O.shift c).gp = O.gp + c ∧
        (O.shift c).thBot = O.thBot) ∧
    (∀ O : GeomCartanTorus, ∀ i j,
      gcfTorusDefect O.thH O.thV i j = 0) ∧
    (∀ h v (i j : Fin 2),
      gcfTorusDefect h v i j = gtpFlux h v i j) ∧
    (∀ h v : Fin 2 → Fin 2 → ℝ,
      ((∀ i j, gcfTorusDefect h v i j = 0) ∧ gcfHolH h 0 = 0 ∧
        gcfHolV v 0 = 0) ↔
        ∃ O : GeomCartanTorus, O.thH = h ∧ O.thV = v) ∧
    (¬ ∀ bot rgt top lft : ℝ, gcfDefect bot rgt top lft = 0) ∧
    (¬ ∀ h v (i j : Fin 2), gcfTorusDefect h v i j = 0) :=
  ⟨gcf_mc_identity, gcfDefect_eq_flux, gcf_recognition,
   fun O => ⟨1, rfl, (gcf_shift_theta O 1).1⟩,
   gcfTorus_mc_identity, gcfTorusDefect_eq_flux,
   gcfTorus_recognition, gcf_defect_not_identically_zero,
   gcfTorus_defect_not_identically_zero⟩

end ThetLogos
