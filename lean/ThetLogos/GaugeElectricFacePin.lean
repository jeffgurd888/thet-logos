/-
# GaugeElectricFacePin — the electric face of the gauge seat (Seat G-3)

**Lane grade only — built in an isolated worktree, not integrated, not in
the census. NO CLAIM. Dials 1/4, moved 0.**

**Scope: ~/workspace/proactivity/gauge-data-seat-scope-DUALITY-2026-12-21.md
§4, brick G-3 (B-47 as amended 2026-12-21: gauge theory kept, built in
duality, the seat and the face with a thermal bridge; fired by Zero
2026-12-21 17:47 EST, "Fire the gauge line — G-1 through G-5").
Interface contract: ~/workspace/proactivity/gauge-line-lane-contracts-2026-12-21.md,
section G-3, which this brick follows declaration by declaration.**

THE FACE: the electric face of the gauge-data seat — flux data dual to
the links of F1's finite chain (sites `Fin (n+1)`, links `Fin n`, the
carrier of G-1 `GaugeChainSeatPin`, this brick's ONLY in-tree
dependency). A flux assignment attaches to each link a readout of that
link's group element; at the general level the readouts are valued in
characters of `G` (complex-valued, `IsCharacter`), and the flux readout
of a configuration is the linkwise product of the readouts — the
`fluxPairing`. At the exam level the group is `ZMod 2`, the character
is the explicit real sign character `zmod2Char`, and the pairing is the
real product `fluxPairingR`. This brick does NOT import the Wilson
face (G-2, `GaugeWilsonFacePin`): the two faces build in parallel and
statement-independent of each other; the pairing of the faces is G-4's
brick, and the duality exam is G-5's.

WHAT THIS BRICK PROVES:
  1. a character is a class function (`character_class`): conjugation
     cannot move a character's value — proved from multiplicativity,
     commutativity of `ℂ`, and `χ a * χ a⁻¹ = χ 1 = 1`; the supporting
     facts `character_ne_zero` and `character_inv` are proved first
     (a character never vanishes, and `χ x⁻¹ = (χ x)⁻¹`);
  2. the linkwise transformation law of the pairing
     (`fluxPairing_gaugeAct`): under the gauge action each link's
     readout splits into its three factors, under multiplicativity
     hypotheses only;
  3. the constant-flux covariance law (`fluxPairing_const_gauge`):
     for a constant character-valued flux, the pairing of a
     gauge-transformed configuration is the pairing of the original,
     conjugated at the endpoints only —
     `χ (g (last n)) * fluxPairing * (χ (g 0))⁻¹` — the interior gauge
     factors telescope away. This is the dual of the Wilson face's
     covariance law, proved here from the chain's own algebra (the
     induction is `fluxPairing_const_gauge_telescope`);
  4. flux insertion (`fluxInsert`, `fluxPairing_insert`): the
     't Hooft-side operator at finite grade, stated as data — inserting
     a character-valued flux at link `j` multiplies the pairing by
     `χ (U j)`. Its action on Wilson-face readouts is NOT computed
     here; per scope §4 that computation is an exam-seat test, deferred
     to G-5 (see the kill verdict below);
  5. at the exam level (`ZMod 2`): the sign character is multiplicative
     in both arguments (`zmod2Char_mul`, `zmod2Char_add`, both by
     finite case exhaustion); the constant-flux pairing is the sign
     character of the total link sum (`fluxPairingR_const` — the
     additive holonomy weld, stated WITHOUT G-2's `pathProd`, which
     this brick does not import); the single-link flux reads exactly
     that link (`fluxPairingR_singleLink`); and the flux face
     SEPARATES configurations completely (`fluxPairingR_separates`):
     if every flux assignment pairs equally on `U` and `U'`, then
     `U = U'`. The face carries link-local data of its own.

PRE-REGISTERED KILL — **K-GAUGE-FLUX-COSTUME**: if the flux data as
defined is a function of the Wilson face's data alone with no
independent content — if every flux readout is already a Wilson
readout renamed — the "second face" is a costume on the first, and the
duality frame collapses at this brick, reported at full volume.
**VERDICT: DOES NOT FIRE AT THIS BRICK.** `fluxPairingR_separates`
shows the face carries link-local data and separates configurations
completely: the single-link fluxes read individual links, which no
single Wilson readout (a function of the whole path product) carries.
**THE HEAD-TO-HEAD IS DEFERRED, ON THE FACE:** the direct comparison
against the Wilson face's `pathProd` — whether every flux readout is
or is not recoverable from Wilson-face data — is an EXAM-seat test,
placed at G-5 by scope §4 (where the 't Hooft action on Wilson-face
readouts is computed). It is stated here as a deferral, NOT claimed
closed at this brick; this brick is statement-independent of G-2 by
design, so the comparison cannot even be stated in this file.

CHAIRS / DEFAULTS NAMED ON THE FACE (Zero fired the line without
ruling G-C1…G-C7 individually; the scope's defaults govern):
- G-C1 default (a): abstract `G` for the general bricks; `ZMod 2` is
  this brick's exam level (the smallest nondegenerate case of the
  scope's `ZMod N` exam default, and the level at which the
  coordinator's contract fixes the real sign character).
- B-6: this face is built TO the root adjoint pair's grammar only; it
  is not a seat of the root pair, and nothing here identifies it as one.
- B-7: NO face assignment (identity/generation) is made or assumed
  anywhere in this brick; the faces are named neutrally until the exam
  earns an assignment.
- B-45 fence, stated in full: electric flux at this line is link-dual
  data, NOT a momentum; the Wilson face is not a position; the
  `fluxPairing` is a linkwise product of character values, NOT a
  Fourier transform; no conjugate pair, no conjugacy relation, and no
  uncertainty statement is stated, implied, or smuggled anywhere in
  this brick. B-45's `x ↔ p` term is registered, unbuilt, and untouched
  here.

STANDS ON: G-1 `GaugeChainSeatPin` (the carrier and the gauge action —
imported; the endpoint convention is G-1's). The DG campaign's gauge
seats are cited as neighbours, not dependencies. K-TST-STRING STAYS
ARMED, inherited, not discharged. "Yang–Mills", physical units, and
continuum language appear nowhere in this brick.

DEFINITION COUNT, NAMED NOT SMOOTHED: scope §4 priced G-3 at
10–16 theorems + 2–3 defs; the coordinator's contract lists five
definitions (`IsCharacter`, `fluxPairing`, `fluxInsert`, `zmod2Char`,
`fluxPairingR`) — the overage against the scope's def range was
pre-noted in the contract, and all five are kept. The theorem count
lands inside the priced range.

NOTATION NOTE: the contract writes the character's inverse law with
`conj`; in this tree's Mathlib the complex conjugation is
`starRingEnd ℂ` (there is no `Complex.conj` constant), so
`IsCharacter` is stated with `(starRingEnd ℂ) (χ x)` — the same map,
spelled in the form this Mathlib carries. No statement is changed by
the spelling.
-/

import Mathlib.Tactic
import ThetLogos.GaugeChainSeatPin

open ThetLogos.GaugeChainSeatPin

namespace ThetLogos.GaugeElectricFacePin

variable {G : Type*} [Group G] {n : ℕ}

/-- A character of `G`: a complex-valued function with `χ 1 = 1`,
multiplicative, and sending inverses to conjugates. From these,
`χ x * χ x⁻¹ = 1`, so `χ x ≠ 0` and `χ x⁻¹ = (χ x)⁻¹`
(`character_ne_zero`, `character_inv`). -/
def IsCharacter (χ : G → ℂ) : Prop :=
  χ 1 = 1 ∧ (∀ x y, χ (x * y) = χ x * χ y) ∧ (∀ x, χ x⁻¹ = (starRingEnd ℂ) (χ x))

/-- The flux pairing: a flux assignment `F` attaches to each link a
readout `F i : G → ℂ`; the pairing of `F` with a configuration `U` is
the linkwise product of the readouts. -/
def fluxPairing (F : Fin n → G → ℂ) (U : Fin n → G) : ℂ :=
  ∏ i, F i (U i)

/-- Flux insertion at link `j`: the 't Hooft-side operator at finite
grade, stated as data. The inserted flux multiplies link `j`'s readout
by the character `χ` and leaves every other link's readout untouched.
Its action on the pairing is `fluxPairing_insert`. -/
def fluxInsert (F : Fin n → G → ℂ) (j : Fin n) (χ : G → ℂ) : Fin n → G → ℂ :=
  fun i => if i = j then fun x => F i x * χ x else F i

/-- The exam character of `ZMod 2`, real-valued: `zmod2Char k` is the
sign character `x ↦ (-1)^(k·x)`, spelled out as an if on `k * x = 0`
so it is computable by finite case exhaustion. -/
def zmod2Char (k : ZMod 2) : ZMod 2 → ℝ :=
  fun x => if k * x = 0 then 1 else -1

/-- The real flux pairing at the exam level: the product over links of
the sign character of each link's flux–configuration pair. -/
def fluxPairingR (F U : Fin n → ZMod 2) : ℝ :=
  ∏ i, zmod2Char (F i) (U i)

/-- A character never vanishes: `χ x * χ x⁻¹ = χ (x * x⁻¹) = χ 1 = 1`. -/
theorem character_ne_zero {χ : G → ℂ} (hχ : IsCharacter χ) (x : G) : χ x ≠ 0 := by
  intro h
  have hunit : χ x * χ x⁻¹ = 1 := by
    rw [← hχ.2.1, mul_inv_cancel, hχ.1]
  rw [h, zero_mul] at hunit
  exact zero_ne_one hunit

/-- A character sends inverses to inverses: `χ x⁻¹ = (χ x)⁻¹`. -/
theorem character_inv {χ : G → ℂ} (hχ : IsCharacter χ) (x : G) : χ x⁻¹ = (χ x)⁻¹ := by
  have hunit : χ x⁻¹ * χ x = 1 := by
    rw [← hχ.2.1, inv_mul_cancel, hχ.1]
  exact eq_inv_of_mul_eq_one_left hunit

/-- A character is a class function: conjugation cannot move its
value. Proved from multiplicativity, commutativity of `ℂ`, and
`χ a * χ a⁻¹ = 1`. -/
theorem character_class {χ : G → ℂ} (hχ : IsCharacter χ) (a x : G) :
    χ (a * x * a⁻¹) = χ x := by
  have hunit : χ a * χ a⁻¹ = 1 := by
    rw [← hχ.2.1, mul_inv_cancel, hχ.1]
  calc χ (a * x * a⁻¹) = χ a * χ x * χ a⁻¹ := by rw [hχ.2.1, hχ.2.1]
    _ = χ x * (χ a * χ a⁻¹) := by ring
    _ = χ x := by rw [hunit, mul_one]

/-- The linkwise transformation law of the pairing: under the gauge
action, each link's readout splits into its three factors — the two
endpoint values and the link's own value. Stated under
multiplicativity hypotheses only (no character axioms needed). -/
theorem fluxPairing_gaugeAct (F : Fin n → G → ℂ)
    (hF : ∀ i x y, F i (x * y) = F i x * F i y)
    (g : Fin (n + 1) → G) (U : Fin n → G) :
    fluxPairing F (gaugeAct g U) =
      ∏ i, (F i (g i.succ) * F i (U i) * F i ((g i.castSucc)⁻¹)) := by
  show ∏ i, F i (gaugeAct g U i) = ∏ i, (F i (g i.succ) * F i (U i) * F i ((g i.castSucc)⁻¹))
  apply Finset.prod_congr rfl
  intro i _
  simp only [gaugeAct_apply, hF]

/-- The telescoping induction behind `fluxPairing_const_gauge`, in
unfolded product form: the linkwise endpoint factors cancel in the
interior of the chain, leaving the last site's factor at the front
and the first site's inverse factor at the back. -/
theorem fluxPairing_const_gauge_telescope {χ : G → ℂ} (hχ : IsCharacter χ) :
    ∀ (m : ℕ) (g : Fin (m + 1) → G) (U : Fin m → G),
      (∏ i, (χ (g i.succ) * χ (U i) * (χ (g i.castSucc))⁻¹)) =
        χ (g (Fin.last m)) * (∏ i, χ (U i)) * (χ (g 0))⁻¹ := by
  intro m
  induction m with
  | zero =>
      intro g U
      simp [Fin.last_zero, mul_inv_cancel₀ (character_ne_zero hχ (g 0))]
  | succ m ih =>
      intro g U
      have htail : (∏ i : Fin m, (χ (g (Fin.succ i).succ) * χ (U (Fin.succ i)) *
            (χ (g (Fin.succ i).castSucc))⁻¹))
          = ∏ i : Fin m, (χ ((fun k => g (Fin.succ k)) i.succ) *
              χ ((fun i => U (Fin.succ i)) i) *
              (χ ((fun k => g (Fin.succ k)) i.castSucc))⁻¹) := by
        apply Finset.prod_congr rfl
        intro i _
        simp only [Fin.succ_castSucc]
      have hUprod : (∏ i : Fin (m + 1), χ (U i))
          = χ (U 0) * ∏ i : Fin m, χ (U (Fin.succ i)) :=
        Fin.prod_univ_succ _
      have ih' := ih (fun k => g (Fin.succ k)) (fun i => U (Fin.succ i))
      rw [Fin.prod_univ_succ, htail, ih', hUprod]
      simp only [Fin.succ_last, Fin.castSucc_zero]
      set P : ℂ := ∏ i : Fin m, χ (U (Fin.succ i)) with hP
      have hne : χ (g (Fin.succ (0 : Fin (m + 1)))) ≠ 0 := character_ne_zero hχ _
      have e1 : (χ (g (Fin.succ (0 : Fin (m + 1)))) * χ (U 0) * (χ (g 0))⁻¹) *
            (χ (g (Fin.last (m + 1))) * P * (χ (g (Fin.succ (0 : Fin (m + 1)))))⁻¹)
          = (χ (g (Fin.succ (0 : Fin (m + 1)))) *
              (χ (g (Fin.succ (0 : Fin (m + 1)))))⁻¹) *
            (χ (g (Fin.last (m + 1))) * (χ (U 0) * P) * (χ (g 0))⁻¹) := by
        ring
      rw [e1, mul_inv_cancel₀ hne, one_mul]

/-- The constant-flux covariance law — the telescoping dual of the
Wilson law: for a constant character-valued flux, the pairing of a
gauge-transformed configuration is the pairing of the original,
conjugated at the endpoints only. The interior gauge factors cancel
exactly (`fluxPairing_const_gauge_telescope`). -/
theorem fluxPairing_const_gauge {χ : G → ℂ} (hχ : IsCharacter χ)
    (g : Fin (n + 1) → G) (U : Fin n → G) :
    fluxPairing (fun _ => χ) (gaugeAct g U) =
      χ (g (Fin.last n)) * fluxPairing (fun _ => χ) U * (χ (g 0))⁻¹ := by
  rw [fluxPairing_gaugeAct _ (fun i x y => hχ.2.1 x y) g U]
  simp only [character_inv hχ]
  exact fluxPairing_const_gauge_telescope hχ n g U

/-- Insertion multiplies the pairing: inserting the character `χ` at
link `j` multiplies the flux pairing by `χ (U j)`. -/
theorem fluxPairing_insert (F : Fin n → G → ℂ) (j : Fin n) (χ : G → ℂ) (U : Fin n → G) :
    fluxPairing (fluxInsert F j χ) U = fluxPairing F U * χ (U j) := by
  have hprod : ∏ i ∈ (Finset.univ : Finset (Fin n)) \ {j}, (fluxInsert F j χ) i (U i)
      = ∏ i ∈ (Finset.univ : Finset (Fin n)) \ {j}, F i (U i) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hi
    show (if i = j then (fun x => F i x * χ x) else F i) (U i) = F i (U i)
    rw [if_neg hi.2]
  have hsplit : ∀ (H : Fin n → G → ℂ),
      fluxPairing H U = H j (U j) * ∏ i ∈ (Finset.univ : Finset (Fin n)) \ {j}, H i (U i) :=
    fun H => Finset.prod_eq_mul_prod_sdiff_singleton j (fun i => H i (U i))
      (fun hj => absurd (Finset.mem_univ j) hj)
  have hjj : (fluxInsert F j χ) j (U j) = F j (U j) * χ (U j) := by
    show (if j = j then (fun x => F j x * χ x) else F j) (U j) = F j (U j) * χ (U j)
    rw [if_pos rfl]
  rw [hsplit (fluxInsert F j χ), hsplit F, hprod, hjj]
  ring

/-- The pairing of the trivial configuration is `1` whenever every
link readout sends `1` to `1` (as characters do). -/
theorem fluxPairing_one (F : Fin n → G → ℂ) (hF : ∀ i, F i 1 = 1) :
    fluxPairing F (fun _ => (1 : G)) = 1 := by
  simp [fluxPairing, hF]

/-- The exam character is multiplicative in the configuration
argument. By finite case exhaustion over `ZMod 2` (the contract's
"by decide": the values are real, so the exhaustion is closed by
`decide`-powered simp on the finite `ZMod 2` conditions). -/
theorem zmod2Char_mul (k x y : ZMod 2) :
    zmod2Char k (x + y) = zmod2Char k x * zmod2Char k y := by
  fin_cases k <;> fin_cases x <;> fin_cases y <;> simp (decide := true) [zmod2Char]

/-- The exam character is multiplicative in the flux argument. By
finite case exhaustion over `ZMod 2`, as `zmod2Char_mul`. -/
theorem zmod2Char_add (k l x : ZMod 2) :
    zmod2Char (k + l) x = zmod2Char k x * zmod2Char l x := by
  fin_cases k <;> fin_cases l <;> fin_cases x <;> simp (decide := true) [zmod2Char]

/-- The induction behind `fluxPairingR_const`, in unfolded product
form: peeling the first link off both the product and the sum, and
closing with `zmod2Char_mul`. -/
theorem fluxPairingR_const_aux (k : ZMod 2) :
    ∀ (m : ℕ) (U : Fin m → ZMod 2),
      (∏ i, zmod2Char k (U i)) = zmod2Char k (∑ i, U i) := by
  intro m
  induction m with
  | zero =>
      intro U
      simp [zmod2Char]
  | succ m ih =>
      intro U
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ, zmod2Char_mul,
        ← ih (fun i => U (Fin.succ i))]

/-- The additive holonomy weld at the exam level: the constant-flux
real pairing is the sign character of the total link sum. Stated
WITHOUT G-2's `pathProd` — this brick does not import the Wilson
face; the weld to `pathProd` at `ZMod 2` is the exam's (G-5). -/
theorem fluxPairingR_const {m : ℕ} (k : ZMod 2) (U : Fin m → ZMod 2) :
    fluxPairingR (fun _ => k) U = zmod2Char k (∑ i, U i) :=
  fluxPairingR_const_aux k m U

/-- A single-link flux reads exactly that link: the flux supported at
`j` with value `1` pairs with `U` to the sign character of `U j`
alone. -/
theorem fluxPairingR_singleLink (F : Fin n → ZMod 2) (j : Fin n) (U : Fin n → ZMod 2)
    (hF : F = fun i => if i = j then (1 : ZMod 2) else 0) :
    fluxPairingR F U = zmod2Char 1 (U j) := by
  have h0 : ∀ b ∈ (Finset.univ : Finset (Fin n)), b ≠ j →
      zmod2Char ((fun i => if i = j then (1 : ZMod 2) else 0) b) (U b) = 1 := by
    intro b _ hb
    show zmod2Char (if b = j then (1 : ZMod 2) else 0) (U b) = 1
    rw [if_neg hb]
    simp [zmod2Char]
  have h1 : j ∉ (Finset.univ : Finset (Fin n)) →
      zmod2Char ((fun i => if i = j then (1 : ZMod 2) else 0) j) (U j) = 1 :=
    fun hj => absurd (Finset.mem_univ j) hj
  have hfj : zmod2Char ((fun i => if i = j then (1 : ZMod 2) else 0) j) (U j)
      = zmod2Char 1 (U j) := by
    show zmod2Char (if j = j then (1 : ZMod 2) else 0) (U j) = zmod2Char 1 (U j)
    rw [if_pos rfl]
  unfold fluxPairingR
  rw [hF, Finset.prod_eq_single j h0 h1]
  exact hfj

/-- The flux face separates configurations completely — the
anti-costume content of this brick: if every flux assignment pairs
equally on `U` and `U'`, then `U = U'`. The single-link fluxes read
the links one at a time, so the pairing sees every link. -/
theorem fluxPairingR_separates {m : ℕ} (U U' : Fin m → ZMod 2)
    (h : ∀ F : Fin m → ZMod 2, fluxPairingR F U = fluxPairingR F U') : U = U' := by
  have key : ∀ a b : ZMod 2, zmod2Char 1 a = zmod2Char 1 b → a = b := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp (decide := true) [zmod2Char] at hab ⊢ <;>
      first | rfl | (exfalso; norm_num at hab)
  funext j
  have hj := h (fun i => if i = j then (1 : ZMod 2) else 0)
  rw [fluxPairingR_singleLink _ j U rfl, fluxPairingR_singleLink _ j U' rfl] at hj
  exact key _ _ hj

/-- The electric face, packaged: characters are class functions; the
constant-flux pairing is endpoint-covariant under the gauge action
(the telescoping dual of the Wilson law); insertion at a link
multiplies the pairing by the inserted character at that link; at the
exam level the constant-flux pairing is the sign character of the
total link sum; and the flux face separates configurations
completely. K-GAUGE-FLUX-COSTUME does not fire at this brick — the
head-to-head against the Wilson face is deferred to the exam (G-5),
as stated on this module's face. -/
theorem gaugeElectricFace :
    (∀ (χ : G → ℂ), IsCharacter χ → ∀ a x, χ (a * x * a⁻¹) = χ x) ∧
    (∀ (χ : G → ℂ), IsCharacter χ → ∀ (g : Fin (n + 1) → G) (U : Fin n → G),
      fluxPairing (fun _ => χ) (gaugeAct g U) =
        χ (g (Fin.last n)) * fluxPairing (fun _ => χ) U * (χ (g 0))⁻¹) ∧
    (∀ (F : Fin n → G → ℂ) (j : Fin n) (χ : G → ℂ) (U : Fin n → G),
      fluxPairing (fluxInsert F j χ) U = fluxPairing F U * χ (U j)) ∧
    (∀ (k : ZMod 2) (m : ℕ) (U : Fin m → ZMod 2),
      fluxPairingR (fun _ => k) U = zmod2Char k (∑ i, U i)) ∧
    (∀ (m : ℕ) (U U' : Fin m → ZMod 2),
      (∀ F, fluxPairingR F U = fluxPairingR F U') → U = U') :=
  ⟨fun χ hχ a x => character_class hχ a x,
   fun χ hχ g U => fluxPairing_const_gauge hχ g U,
   fun F j χ U => fluxPairing_insert F j χ U,
   fun k m U => fluxPairingR_const k U,
   fun m U U' h => fluxPairingR_separates U U' h⟩

end ThetLogos.GaugeElectricFacePin
