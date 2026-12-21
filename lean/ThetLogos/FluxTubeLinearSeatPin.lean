/-
# FluxTubeLinearSeatPin — the finite tube and its constant slope (Seat F1)

**Lane grade only — built in an isolated worktree, not integrated, not in
the census. NO CLAIM. Dials 1/4. NO CLAIM, dial-ineligible.**

**Scope: ~/workspace/proactivity/seeing-scope-flux-tube-thermal-strings-2026-12-19.md
§4, Seat F1 (Zero fragment "Heisenberg quantum flux tube thermal strings",
2026-12-19 17:03 EST; priced 2026-12-19). Prep audit:
~/workspace/proactivity/flux-queue-prep/F1-audit.md.**

THE SEAT: an ADJACENT CHAIN SEAT under its own name. It is **NOT yet a TST
tube**: it does not import Brick 0, it does not mention the TST string object,
and the words "TST flux tube" may not be used of it until Seat F4 welds a
path realization to Brick 0's derived interface (scope §4, §5). Until then
this seat is a finite ordered chain with endpoint data and a proved constant
slope — nothing more.

THE CARRIER: an ordered finite chain, sites `Fin (n+1)`, links `Fin n`,
`n ≥ 1`. NOTE (audit Problem 4): no definition or theorem at this seat
quantifies over sites — `n` links determine `n+1` sites and nothing here is
a function of a site — so this file carries NO site type. The chain is
its link index set `Fin n`, in the exact idiom of the neighbour pins
(`StringSeatPin`, `StringWindingPin`: configurations/functions out of
`Fin n`, no site object).

ENDPOINT DATA (seat data, uninterpreted):
- endpoint terms `e₋, e₊ : ℝ` — real numbers carried by the seat. No value,
  no units, no reading as physical self-energy (K-FT-VALUE).
- opposite endpoint sign labels `endpointSigns : ℤ × ℤ = (-1, 1)`.
  NOTE (audit Problem 3): the labels enter NO equation — `tubeTotal` does
  not read them. They are carried as a standalone seat datum plus its
  opposite-labels theorem, following the `SpinChargeStringPin` precedent
  (endpoint charges are seat parameters, never arguments of `effEnergy`).
  ALTERNATIVE NOT TAKEN: labels fully abstract, as a hypothesis pair
  `s₊ = -s₋` on the verdict. If Zero wants the labels as uninterpreted as
  `e₋, e₊`, that is the one-line change; this file proposes the concrete
  `(-1, 1)` form because the scope names the labels "opposite" and fixes
  which end is which by the names `e₋, e₊` themselves.

LINK COSTS: a function `u : Fin n → ℝ`. No link state, no bend cost, no
configuration space at this seat.

DEFINITION: `tubeTotal e₋ e₊ u = e₋ + e₊ + ∑ i, u i`.

STATEMENT SHAPE (scope §4, Seat F1):
  1. Uniform-link law: if `∀ i, u i = τ`, then
     `tubeTotal e₋ e₊ u = e₋ + e₊ + n • τ`
     (stated with the ℕ-scalar `n • τ` — the form `Finset.sum_const` +
     card gives cleanly; the `(n : ℝ) * τ` cast form is the companion
     signature `tubeTotal_uniform_cast`, via `nsmul_eq_mul`. Audit Problem 5.)
  2. Constant finite difference (the tension shadow): the scope's literal
     form — both totals uniform, endpoints fixed:
     `tubeTotal_{n+1} e₋ e₊ (fun _ => τ) − tubeTotal_n e₋ e₊ (fun _ => τ) = τ`.
     (Audit Problem 2: this form never mentions a general `u`; the
     extension-of-a-given-chain content is conjunct 3's bookkeeping
     theorem, from which the append-a-τ-link form for general `u` follows.)
  3. No hidden bulk term: for general `u` the total is exactly the endpoint
     terms plus the link sum (that is the definition — `tubeTotal_eq`, by
     `rfl`), PLUS the extension bookkeeping: the `Fin (n+1)` link sum is
     the `Fin n` link sum of the `castSucc`-restricted costs plus the last
     link's cost (`Fin.sum_univ_castSucc`), i.e.
     `tubeTotal e₋ e₊ u' = tubeTotal e₋ e₊ (u' ∘ Fin.castSucc) + u' (Fin.last n)`.

THE `n ≥ 1` NOTE (audit Problem 1): every identity below is also true at
`n = 0`. The seat's `n ≥ 1` condition is therefore carried ONLY on the
packaged verdict (`fluxTubeLinearSeat`), not on the algebraic lemmas.

STANDS ON: `StringSeatPin` / `StringWindingPin` (finite chain grammar),
`SpinChargeStringPin` (endpoint-charge arrangement as neighbouring seat
grammar), `ModularVariance` (sum idiom; its Gibbs API is F2's, not F1's).
It does NOT stand on Brick 0.

MUST NOT DECIDE:
- any value or units for `τ` (K-FT-VALUE);
- that `τ` is the cloud pin's `tension s` — that identification is a chair
  (scope §7, chair 4);
- endpoint self-energy as physics;
- the rope identification (scope §2.2, §7 chair 3): this seat's ordered
  chain is a tube-seat choice, not a ruling that the rope is a tube.

CHAIR FENCES B-10 / B-11 (Zero unruled; board Part 2 defaults, named on
the face):
- **B-10 — the flux tube and the rope stay UNIDENTIFIED on the face.**
  No statement in this file identifies this seat's ordered chain with the
  rope, or the rope with a tube.
- **B-11 — `τ` is NOT equated with rope tension, and `τ` is NOT equated
  with the cloud pin's `tension s`.** Both identifications are chairs;
  neither is made or implied anywhere in this file.

PRE-REGISTERED KILLS:
- **K-FT-LINEAR** — fires if the total cannot be stated without an
  endpoint-dependent or position-dependent hidden term while the seat
  still claims the constant-slope shadow.
- **K-FT-COSTUME** — fires if the seat is `bendEnergy` (or any landed sum)
  renamed: the seat must carry the endpoint separation data and the
  extension-count slope as its content, or it is a relabeling.
- **K-FT-VALUE** — fires on any physical value, unit, or measured number
  entering `τ`, `e₋`, or `e₊`.

STATUS: LANE GRADE ONLY — built in an isolated worktree, not integrated,
not in the census.
-/

import Mathlib.Tactic
import ThetLogos.StringSeatPin
import ThetLogos.StringWindingPin
import ThetLogos.SpinChargeStringPin
import ThetLogos.ModularVariance

namespace ThetLogos.FluxTubeLinearSeatPin

variable {n : ℕ}

/-! ## §1 — the seat data and the total -/

/-- **Endpoint sign labels**: the seat's two endpoint sign labels, as a
pair in `ℤ`: `(-1, 1)` — opposite labels, the negative label at the `e₋`
end, the positive at the `e₊` end. Seat data only: `tubeTotal` does not
read them (see the module face). -/
def endpointSigns : ℤ × ℤ :=
  (-1, 1)

/-- The endpoint sign labels are opposite: `-1` and `+1`, summing to `0`. -/
theorem endpointSigns_opposite :
    endpointSigns.1 = -1 ∧ endpointSigns.2 = 1
      ∧ endpointSigns.1 + endpointSigns.2 = 0 := by
  refine ⟨rfl, rfl, ?_⟩
  rfl

/-- **Tube total**: the total of the finite tube with endpoint terms
`eMinus, ePlus : ℝ` (seat data, uninterpreted) and link costs
`u : Fin n → ℝ`:

    `tubeTotal eMinus ePlus u = eMinus + ePlus + ∑ i, u i`.

Endpoints plus link sum — there is no fourth term (conjunct 3). -/
noncomputable def tubeTotal (eMinus ePlus : ℝ) (u : Fin n → ℝ) : ℝ :=
  eMinus + ePlus + ∑ i, u i

/-! ## §2 — conjunct 3, first half: no hidden bulk term (the definition) -/

/-- **Conjunct 3 (definitional half — no hidden bulk term)**: for general
`u`, the tube total is exactly the endpoint terms plus the link sum.
This is the definition unfolded; any seat needing a fourth term to state
its total has left this seat's shape (K-FT-LINEAR). -/
theorem tubeTotal_eq (eMinus ePlus : ℝ) (u : Fin n → ℝ) :
    tubeTotal eMinus ePlus u = eMinus + ePlus + ∑ i, u i :=
  rfl

/-! ## §3 — conjunct 1: the uniform-link law -/

/-- **Conjunct 1 (uniform-link law)**: if every link carries the same cost
`τ`, the tube total is the endpoint terms plus `n • τ` — `n` copies of the
constant slope. Stated with the ℕ-scalar `n • τ`, the form the tree's sum
API gives cleanly: `∑ i : Fin n, τ = Finset.univ.card • τ` by
`Finset.sum_const`, and `Finset.univ.card = n` by `Finset.card_univ` /
`Fintype.card_fin`. -/
theorem tubeTotal_uniform (eMinus ePlus τ : ℝ) (u : Fin n → ℝ)
    (hu : ∀ i, u i = τ) :
    tubeTotal eMinus ePlus u = eMinus + ePlus + n • τ := by
  unfold tubeTotal
  have hsum : ∑ i, u i = n • τ := by
    calc ∑ i, u i = ∑ _i : Fin n, τ :=
          Finset.sum_congr rfl (fun i _ => hu i)
      _ = n • τ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [hsum]

/-- **Conjunct 1, cast form**: the same law with `(n : ℝ) * τ` in place of
`n • τ` — the scope's `n · τ` notation. The two forms are the same real
number by `nsmul_eq_mul`; both are stated so neither hides the other
(audit Problem 5). -/
theorem tubeTotal_uniform_cast (eMinus ePlus τ : ℝ) (u : Fin n → ℝ)
    (hu : ∀ i, u i = τ) :
    tubeTotal eMinus ePlus u = eMinus + ePlus + (n : ℝ) * τ := by
  rw [tubeTotal_uniform eMinus ePlus τ u hu, nsmul_eq_mul]

/-! ## §4 — conjunct 3, second half: extension bookkeeping over `Fin` -/

/-- **Conjunct 3 (extension bookkeeping)**: a tube on `Fin (n+1)` links
splits as the tube on the first `n` links — the `Fin.castSucc`-restriction
of the cost function, existing links' indices literally unchanged — plus
the last link's cost. The sum step is `Fin.sum_univ_castSucc`:

    `∑ i : Fin (n+1), u' i = (∑ i : Fin n, u' (Fin.castSucc i)) + u' (Fin.last n)`.

(Fallback route if the `castSucc` form surprises at build time:
`Finset.sum_fin_eq_sum_range` + `Finset.sum_range_succ`. The head-side
`Fin.sum_univ_succ` is NOT used: it would reindex every existing link.) -/
theorem tubeTotal_extend_last (eMinus ePlus : ℝ) (u' : Fin (n + 1) → ℝ) :
    tubeTotal (n := n + 1) eMinus ePlus u'
      = tubeTotal (n := n) eMinus ePlus (fun i => u' (Fin.castSucc i))
        + u' (Fin.last n) := by
  unfold tubeTotal
  rw [Fin.sum_univ_castSucc]
  ring

/-- **Append form of the bookkeeping**: extending a given chain by one new
last link of cost `τ`, endpoint data fixed, raises its total by exactly
`τ` — for a GENERAL starting cost function `u`, where the extended cost
function agrees with `u` on the `castSucc` links and is `τ` at the last
link. This is the extension-of-a-given-chain content that conjunct 2's
literal uniform form does not by itself state (audit Problem 2). -/
theorem tubeTotal_append_uniform (eMinus ePlus τ : ℝ) (u : Fin n → ℝ)
    (u' : Fin (n + 1) → ℝ)
    (hprev : ∀ i : Fin n, u' (Fin.castSucc i) = u i)
    (hlast : u' (Fin.last n) = τ) :
    tubeTotal (n := n + 1) eMinus ePlus u'
      = tubeTotal (n := n) eMinus ePlus u + τ := by
  rw [tubeTotal_extend_last eMinus ePlus u', hlast]
  have hsum : (fun i => u' (Fin.castSucc i)) = u :=
    funext fun i => hprev i
  rw [hsum]

/-! ## §5 — conjunct 2: the constant finite difference -/

/-- **Conjunct 2 (constant finite difference — the tension shadow)**, in
the scope's literal form: with endpoint data fixed and the link cost
constant `τ` at both lengths, the `(n+1)`-link tube total minus the
`n`-link tube total is exactly `τ`:

    `tubeTotal_{n+1} − tubeTotal_n = τ`.

The two totals use DIFFERENT uniform cost functions
(`fun _ : Fin (n+1) => τ` and `fun _ : Fin n => τ`) and the instantiations
`(n := n + 1)` / `(n := n)` are written out (audit Problem 6). Proof route
at build time: `tubeTotal_uniform` at both lengths, then
`(n + 1) • τ − n • τ = τ` (`succ_nsmul` / `add_nsmul` + ring). -/
theorem tubeTotal_uniform_succ_sub (eMinus ePlus τ : ℝ) :
    tubeTotal (n := n + 1) eMinus ePlus (fun _ : Fin (n + 1) => τ)
        - tubeTotal (n := n) eMinus ePlus (fun _ : Fin n => τ)
      = τ := by
  rw [tubeTotal_uniform (n := n + 1) eMinus ePlus τ (fun _ : Fin (n + 1) => τ)
        (fun _ => rfl),
      tubeTotal_uniform (n := n) eMinus ePlus τ (fun _ : Fin n => τ)
        (fun _ => rfl),
      succ_nsmul]
  abel

/-! ## §6 — the packaged verdict -/

/-- **Seat F1, packaged**: at the seat's carrier condition `1 ≤ n`, for
every choice of endpoint terms, endpoint sign labels opposite (the seat's
`endpointSigns`), and link costs:
  1. the uniform-link law (`tubeTotal_uniform`),
  2. the constant finite difference (`tubeTotal_uniform_succ_sub`),
  3. no hidden bulk term, with extension bookkeeping
     (`tubeTotal_eq`, `tubeTotal_extend_last`, `tubeTotal_append_uniform`).
The slope `τ` is an arbitrary real, read off the uniform cost function —
no value, no units, no identification with any other seat's tension is
made or implied (K-FT-VALUE; scope §7 chair 4). Chair fences B-10/B-11
stand on the module face: the flux tube and the rope stay unidentified,
and `τ` is equated neither with rope tension nor with the cloud pin's
`tension s`. -/
theorem fluxTubeLinearSeat (hn : 1 ≤ n) :
    endpointSigns.1 + endpointSigns.2 = 0
      ∧ (∀ (eMinus ePlus τ : ℝ) (u : Fin n → ℝ), (∀ i, u i = τ) →
          tubeTotal eMinus ePlus u = eMinus + ePlus + n • τ)
      ∧ (∀ (eMinus ePlus τ : ℝ),
          tubeTotal (n := n + 1) eMinus ePlus (fun _ : Fin (n + 1) => τ)
              - tubeTotal (n := n) eMinus ePlus (fun _ : Fin n => τ)
            = τ)
      ∧ (∀ (eMinus ePlus : ℝ) (u' : Fin (n + 1) → ℝ),
          tubeTotal (n := n + 1) eMinus ePlus u'
            = tubeTotal (n := n) eMinus ePlus
                (fun i => u' (Fin.castSucc i)) + u' (Fin.last n)) := by
  refine ⟨endpointSigns_opposite.2.2, ?_, ?_, ?_⟩
  · intro eMinus ePlus τ u hu
    exact tubeTotal_uniform eMinus ePlus τ u hu
  · intro eMinus ePlus τ
    exact tubeTotal_uniform_succ_sub eMinus ePlus τ
  · intro eMinus ePlus u'
    exact tubeTotal_extend_last eMinus ePlus u'

end ThetLogos.FluxTubeLinearSeatPin
