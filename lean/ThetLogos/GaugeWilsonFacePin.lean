/-
# GaugeWilsonFacePin — the Wilson face: open-path holonomy (Seat G-2)

**Lane grade only — built in an isolated worktree, not integrated, not in
the census. NO CLAIM. Dials 1/4, moved 0.**

**Scope: ~/workspace/proactivity/gauge-data-seat-scope-DUALITY-2026-12-21.md
§2 and §4, brick G-2. Interface contract:
~/workspace/proactivity/gauge-line-lane-contracts-2026-12-21.md, G-2
section. Depends on G-1 `GaugeChainSeatPin` (ledger 468) only.**

THE SEAT: the Wilson face of the gauge line on F1's chain — sites
`Fin (n+1)`, links `Fin n`, configurations `U : Fin n → G`. The face is
the path-ordered product along the open chain and its sub-paths, the
endpoint-paired quantities, and the named Wilson-face readout
(`wilsonReadout`) that the thermal bridge's energy datum (G-4, chair
G-C5 default (a)) is built from. The endpoint convention is inherited
from G-1's face, unchanged: link `i` runs from site `Fin.castSucc i` to
site `Fin.succ i`, and `gaugeAct g U i = g i.succ * U i * (g i.castSucc)⁻¹`.

RECORD (a) — THE KILL, AS FIRED 2026-12-21 AGAINST THE FORWARD PRODUCT.
The contract's central covariance law, as originally stated,

  `pathProd (gaugeAct g U) = g (Fin.last n) * pathProd U * (g 0)⁻¹`

with `pathProd U := (List.ofFn U).prod` (the forward product
`U 0 * U 1 * … * U (n−1)`), is **FALSE for a general group at `n ≥ 2`**.
The obstruction is exact: under G-1's convention, factor `i` of the
transformed forward product **begins** with `g (i+1)` and **ends** with
`(g i)⁻¹`, so adjacent factors share no site index — factor `i` ends
in `(g i)⁻¹` while factor `i+1` begins with `g (i+2)`. The interior
gauge values do not cancel; they survive. Counterexample at `n = 2`
on the all-ones configuration: with `g 0 = 1`, `g 1 = a`, `g 2 = b`,
the transformed forward product is `a * b * a⁻¹` while the claimed
right-hand side is `b`; these differ whenever `a * b ≠ b * a`. This
remains a **theorem-backed fact in this module**, not a comment: the
forward product is kept as the named auxiliary notion `pathProdFwd`,
and `pathProd_gauge_oneConfig_counterexample` and
`not_pathProd_gauge` are proved against `pathProdFwd` exactly as they
were proved against the original `pathProd`. Pre-registered kill
**K-GAUGE-OPENPATH-EMPTY** therefore **FIRED on its first horn**
against the forward product, and that firing stands permanently in
this record. Its second horn did not fire then and does not fire now:
the product is not gauge-invariant outright
(`pathProd_not_invariant`, re-proved below for the reversed product).

RECORD (b) — THE REPAIR, PER ZERO'S RULING 2026-12-21 19:55 EST.
Zero ruled: **"Repair (ii) — reverse the product in G-2; G-1
stands."** Accordingly — repair (ii) only, G-1 / ledger 468
untouched — `pathProd` is redefined as the reverse product

  `pathProd U := (List.ofFn U).reverse.prod`
  (`U (n−1) * … * U 1 * U 0`).

`segProd`'s definition is **unchanged in form** — it is still
`pathProd` of the restricted configuration — so under the reversed
convention it is the reversed segment product
`U (m−1) * … * U 0`, i.e. exactly the initial segment of the reversed
whole product; the face states this coherence rather than changing
the definition. The reversed order telescopes against G-1's
convention as landed: in the reversed product, factor `i+1` stands
immediately left of factor `i`, factor `i+1` ends in `(g (i+1))⁻¹`
and factor `i` begins with `g (i+1)`, so every interior gauge value
cancels. **The guard's verdict against the REVERSED product: the
covariance law HOLDS at general `n`.** The five contract names
withheld when the kill fired are now proved at general `n`, with
their contract statements: `pathProd_gauge`,
`pathProd_gauge_oneConfig`, `segProd_gauge`, `wilsonReadout_gauge`,
and `wilsonReadout_invariant_of_endpoint_eq`. The kill stands as
fired — against the forward definition (`pathProdFwd`); the guard's
second test, run against the reversed product, passes. What was true
and still is also stands: `pathProd_gauge_const` (constant-`g`
covariance at every `n`, now a corollary of the general law),
`pathProd_gauge_one` (the law at `n = 1`), the constant and
`n = 1` endpoint-equal invariances, and the anti-kill witness
`pathProd_not_invariant`, re-proved for the reversed product —
covariance is not invariance: at `n = 1` a transformation
`g = ![1, a]` with `a ≠ 1` still moves the product.

CHAIRS / DEFAULTS NAMED ON THE FACE:
- G-C1 default (a): abstract group `G` here; `ZMod N` at the exam.
- G-C2 default (a): open path only; the loop closes through the
  electric face (G-3/G-5); no closed carrier is built (B-15, B-46
  stand).
- B-6: built TO the root adjoint pair's grammar only; not a seat of
  the root pair.
- B-7: NO face assignment (identity/generation) is made or assumed.
- B-45 fence: nothing here states or implies a conjugate pair; the
  electric face is link-dual data, not a momentum.

STANDS ON: G-1 `GaugeChainSeatPin` (the action and its convention —
inherited, not re-decided; G-1 untouched by the repair). K-TST-STRING
STAYS ARMED, inherited, not discharged. "Yang–Mills", physical
units, and continuum language appear nowhere in this brick.
-/

import Mathlib.Tactic
import ThetLogos.GaugeChainSeatPin

namespace ThetLogos.GaugeWilsonFacePin

open ThetLogos.GaugeChainSeatPin

variable {G : Type*} [Group G] {n : ℕ}

/-- The path-ordered product along the open chain: the **reverse**
product `U (n−1) * … * U 1 * U 0`, as `(List.ofFn U).reverse.prod`.
This is repair (ii), per Zero's ruling 2026-12-21 19:55 EST; the
original contract definition was the forward product, kept below as
`pathProdFwd`. -/
def pathProd (U : Fin n → G) : G := (List.ofFn U).reverse.prod

/-- The **forward** product `U 0 * U 1 * … * U (n−1)`, as
`(List.ofFn U).prod`: the contract's original definition of
`pathProd`, retained as a named auxiliary notion so that the kill
K-GAUGE-OPENPATH-EMPTY, which fired against this product, remains a
theorem-backed fact (`pathProd_gauge_oneConfig_counterexample`,
`not_pathProd_gauge`). -/
def pathProdFwd (U : Fin n → G) : G := (List.ofFn U).prod

/-- The path-ordered product along the initial segment of length `m`:
`pathProd` of the configuration restricted along `Fin.castLE hm`.
The definition is unchanged in form; under the reversed convention
it is the reversed segment product `U (m−1) * … * U 0` — the initial
segment of the reversed whole product. -/
def segProd (U : Fin n → G) {m : ℕ} (hm : m ≤ n) : G :=
  pathProd (fun i : Fin m => U (Fin.castLE hm i))

/-- A class function: a real-valued function of a group element that
cannot see conjugation. -/
def IsClassFunction (χ : G → ℝ) : Prop := ∀ a x, χ (a * x * a⁻¹) = χ x

/-- The seat's named Wilson-face readout: a real-valued function `χ`
read off the open-path holonomy. This is the readout G-4's bridge
energy datum (chair G-C5 default (a)) is built from; name and
signature are contract-fixed. -/
def wilsonReadout (χ : G → ℝ) (U : Fin n → G) : ℝ := χ (pathProd U)

/-- The empty chain's product is `1`. -/
theorem pathProd_zero (U : Fin 0 → G) : pathProd U = 1 := by
  simp [pathProd]

/-- The one-link chain's product is its single link. -/
theorem pathProd_one (U : Fin 1 → G) : pathProd U = U 0 := by
  simp [pathProd]

/-- Recursion at the last link, reversed form: the product splits as
the last link times the product over the initial segment (along
`castSucc`). (For the forward product this split read in the other
order; the reversed product puts the last link first.) -/
theorem pathProd_castSucc (U : Fin (n + 1) → G) :
    pathProd U = U (Fin.last n) * pathProd (fun i : Fin n => U i.castSucc) := by
  unfold pathProd
  rw [List.ofFn_succ_last, List.reverse_append, List.prod_append,
    List.reverse_singleton, List.prod_singleton]

/-- Recursion at the first link, reversed form: the product splits as
the product over the tail (along `succ`) times the first link. This
is the recursion the general covariance proof telescopes along. -/
theorem pathProd_succ (U : Fin (n + 1) → G) :
    pathProd U = pathProd (fun i : Fin n => U i.succ) * U 0 := by
  unfold pathProd
  rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]

/-- The all-ones configuration has product `1`. -/
theorem pathProd_oneConfig : pathProd (fun _ : Fin n => (1 : G)) = 1 := by
  simp [pathProd]

/-- **The contract's covariance law, at general `n`, for the reversed
product** (repair (ii)): the transformed product is the endpoint form
`g (Fin.last n) * pathProd U * (g 0)⁻¹`. In the reversed product
every interior gauge value cancels: factor `i+1`, standing
immediately left of factor `i`, ends in `(g (i+1))⁻¹` while factor
`i` begins with `g (i+1)`. This name was withheld when the kill
fired against the forward product; it is asserted now, at full
strength, for the reversed product. -/
theorem pathProd_gauge : ∀ {m : ℕ} (g : Fin (m + 1) → G) (U : Fin m → G),
    pathProd (gaugeAct g U) = g (Fin.last m) * pathProd U * (g 0)⁻¹ := by
  intro m
  induction m with
  | zero =>
    intro g U
    have hlast : Fin.last 0 = (0 : Fin 1) := by ext; simp [Fin.last]
    simp [pathProd, hlast]
  | succ k ih =>
    intro g U
    have key : ∀ i : Fin k, i.succ.castSucc = i.castSucc.succ := by
      intro i; ext; simp
    have hsub : (fun i : Fin k => gaugeAct g U i.succ)
        = gaugeAct (fun j : Fin (k + 1) => g j.succ)
            (fun i : Fin k => U i.succ) := by
      funext i
      simp only [gaugeAct_apply, key]
    have h0 : gaugeAct g U (0 : Fin (k + 1))
        = g (0 : Fin (k + 1)).succ * U 0 * (g (0 : Fin (k + 2)))⁻¹ := by
      simp [gaugeAct_apply]
    rw [pathProd_succ (gaugeAct g U), hsub, ih, pathProd_succ U, h0]
    simp only [Fin.succ_last]
    group

/-- The contract's covariance law on the all-ones configuration, at
general `n`, for the reversed product: a corollary of
`pathProd_gauge`. (Its forward-product form is the counterexample
below.) -/
theorem pathProd_gauge_oneConfig (g : Fin (n + 1) → G) :
    pathProd (gaugeAct g (fun _ : Fin n => (1 : G)))
      = g (Fin.last n) * pathProd (fun _ : Fin n => (1 : G)) * (g 0)⁻¹ :=
  pathProd_gauge g _

/-- Covariance under a **constant** gauge transformation, at every
length: the transformed product is the conjugate of the product.
True for the forward product already (interior `c⁻¹ * c` cancels);
it remains true for the reversed product, now as a corollary of the
general law `pathProd_gauge`. -/
theorem pathProd_gauge_const (c : G) : ∀ {m : ℕ} (U : Fin m → G),
    pathProd (gaugeAct (fun _ => c) U) = c * pathProd U * c⁻¹ :=
  fun U => pathProd_gauge _ U

/-- The contract's covariance law at `n = 1`: the single link's
transformed product is the endpoint conjugate form
`g (last 1) * U 0 * (g 0)⁻¹`, and there is no interior to survive.
True under both product orders; now a corollary of `pathProd_gauge`. -/
theorem pathProd_gauge_one (g : Fin 2 → G) (U : Fin 1 → G) :
    pathProd (gaugeAct g U) = g (Fin.last 1) * pathProd U * (g 0)⁻¹ :=
  pathProd_gauge g U

/-- The full segment is the whole product: `segProd` at `m = n`
recovers `pathProd` (the `castLE` along `le_refl` is the identity). -/
theorem segProd_full (U : Fin n → G) :
    segProd U (Nat.le_refl n) = pathProd U := by
  simp [segProd]

/-- **Segment covariance at general segment length, for the reversed
product** (repair (ii)): the transformed segment product is the
endpoint form over the segment — the first factor is `g` at the
segment's last site (site `m`, carried into `Fin (n+1)` along
`Nat.succ_le_succ hm`) and the last is `(g 0)⁻¹`. A corollary of
`pathProd_gauge` applied to the restricted configuration and the
restricted gauge transformation. This name was withheld when the
kill fired against the forward product. -/
theorem segProd_gauge (g : Fin (n + 1) → G) (U : Fin n → G)
    {m : ℕ} (hm : m ≤ n) :
    segProd (gaugeAct g U) hm
      = g (Fin.castLE (Nat.succ_le_succ hm) (Fin.last m))
        * segProd U hm * (g 0)⁻¹ := by
  have hsub : (fun i : Fin m => gaugeAct g U (Fin.castLE hm i))
      = gaugeAct (fun j : Fin (m + 1) => g (Fin.castLE (Nat.succ_le_succ hm) j))
          (fun i : Fin m => U (Fin.castLE hm i)) := by
    funext i
    have e1 : (Fin.castLE hm i).succ
        = Fin.castLE (Nat.succ_le_succ hm) i.succ := by
      ext; simp [Fin.castLE]
    have e2 : (Fin.castLE hm i).castSucc
        = Fin.castLE (Nat.succ_le_succ hm) i.castSucc := by
      ext; simp [Fin.castLE]
    simp only [gaugeAct_apply, e1, e2]
  unfold segProd
  rw [hsub, pathProd_gauge]
  congr 1

/-- Segment covariance under a constant gauge transformation: the
segment product conjugates by the constant, at every segment length. -/
theorem segProd_gauge_const (c : G) (U : Fin n → G) {m : ℕ} (hm : m ≤ n) :
    segProd (gaugeAct (fun _ => c) U) hm = c * segProd U hm * c⁻¹ := by
  have hsub : (fun i : Fin m => gaugeAct (fun _ => c) U (Fin.castLE hm i))
      = gaugeAct (fun _ => c) (fun i : Fin m => U (Fin.castLE hm i)) := by
    funext i
    simp
  unfold segProd
  rw [hsub]
  exact pathProd_gauge_const c _

/-- The readout is, by definition, `χ` of the path product. -/
theorem wilsonReadout_apply (χ : G → ℝ) (U : Fin n → G) :
    wilsonReadout χ U = χ (pathProd U) := rfl

/-- **The readout's covariance, at general `n`, for the reversed
product** (repair (ii)): the readout of the transformed configuration
is `χ` of the endpoint form. A corollary of `pathProd_gauge`. This
name was withheld when the kill fired against the forward product. -/
theorem wilsonReadout_gauge (χ : G → ℝ) (g : Fin (n + 1) → G)
    (U : Fin n → G) :
    wilsonReadout χ (gaugeAct g U)
      = χ (g (Fin.last n) * pathProd U * (g 0)⁻¹) := by
  unfold wilsonReadout
  rw [pathProd_gauge]

/-- The honest open-chain invariance this seat owns at every length:
a class-function readout is invariant under constant gauge
transformations, because the transformed product is a conjugate of
the product (`pathProd_gauge_const`) and a class function cannot
see conjugation. -/
theorem wilsonReadout_invariant_of_const (χ : G → ℝ)
    (hχ : IsClassFunction χ) (c : G) (U : Fin n → G) :
    wilsonReadout χ (gaugeAct (fun _ => c) U) = wilsonReadout χ U := by
  unfold wilsonReadout
  rw [pathProd_gauge_const]
  exact hχ c (pathProd U)

/-- **Endpoint-equal invariance at general `n`, for the reversed
product** (repair (ii)): a class function plus equal endpoint values
(`g (last n) = g 0`) make the readout invariant, because by
`pathProd_gauge` the transformed product is then a conjugate of the
product. This name was withheld when the kill fired against the
forward product, where the general-`n` statement is false. -/
theorem wilsonReadout_invariant_of_endpoint_eq (χ : G → ℝ)
    (hχ : IsClassFunction χ) (g : Fin (n + 1) → G) (U : Fin n → G)
    (h : g (Fin.last n) = g 0) :
    wilsonReadout χ (gaugeAct g U) = wilsonReadout χ U := by
  unfold wilsonReadout
  rw [pathProd_gauge, ← h]
  exact hχ (g (Fin.last n)) (pathProd U)

/-- The endpoint-equal invariance at `n = 1`: a class function plus
equal endpoint values (`g (last 1) = g 0`) make the readout
invariant. True under both product orders; kept alongside the
general form. -/
theorem wilsonReadout_invariant_of_endpoint_eq_one (χ : G → ℝ)
    (hχ : IsClassFunction χ) (g : Fin 2 → G) (U : Fin 1 → G)
    (h : g (Fin.last 1) = g 0) :
    wilsonReadout χ (gaugeAct g U) = wilsonReadout χ U := by
  unfold wilsonReadout
  rw [pathProd_gauge_one, pathProd_one, ← h]
  exact hχ (g (Fin.last 1)) (U 0)

/-- The contract's anti-kill witness, re-proved for the **reversed**
product: the path product is **not** gauge-invariant outright. At
`n = 1`, the transformation with values `1, a` (`a ≠ 1`) sends the
all-ones configuration's product from `1` to `a`. Covariance is not
invariance; this kills the "invariant outright" horn of
K-GAUGE-OPENPATH-EMPTY for the reversed product as it did for the
forward product. -/
theorem pathProd_not_invariant (h : ∃ a : G, a ≠ 1) :
    ∃ (g : Fin 2 → G) (U : Fin 1 → G),
      pathProd (gaugeAct g U) ≠ pathProd U := by
  obtain ⟨a, ha⟩ := h
  refine ⟨fun i => if i.val = 0 then 1 else a, fun _ => 1, ?_⟩
  have h1 : pathProd (gaugeAct (fun i => if i.val = 0 then (1 : G) else a)
        (fun _ : Fin 1 => 1)) = a := by
    have e : pathProd (gaugeAct (fun i => if i.val = 0 then (1 : G) else a)
          (fun _ : Fin 1 => 1))
        = gaugeAct (fun i => if i.val = 0 then (1 : G) else a)
            (fun _ : Fin 1 => 1) 0 := by
      simp [pathProd]
    rw [e]
    simp [gaugeAct]
  have h2 : pathProd (fun _ : Fin 1 => (1 : G)) = 1 := by simp [pathProd]
  rw [h1, h2]
  exact ha

/-- The formal counterexample to the covariance law **for the
forward product** `pathProdFwd` (the contract's original
`pathProd_gauge_oneConfig`, and hence its general covariance law,
for that definition): whenever `G` carries two non-commuting
elements `a, b`, the gauge transformation with site values
`1, a, b` sends the all-ones configuration on the two-link chain to
a configuration whose forward path product is `a * b * a⁻¹`, not
the claimed `g (last 2) * 1 * (g 0)⁻¹ = b`. The interior value `a`
survives in the forward product — this is the first horn of
K-GAUGE-OPENPATH-EMPTY, proved, and it stands after the repair as a
fact about the forward product. -/
theorem pathProd_gauge_oneConfig_counterexample (a b : G)
    (hab : a * b ≠ b * a) :
    ∃ g : Fin 3 → G, pathProdFwd (gaugeAct g (fun _ : Fin 2 => (1 : G))) ≠
      g (Fin.last 2) * pathProdFwd (fun _ : Fin 2 => (1 : G)) * (g 0)⁻¹ := by
  refine ⟨fun i => if i.val = 0 then 1 else if i.val = 1 then a else b, ?_⟩
  have hprod : pathProdFwd (fun _ : Fin 2 => (1 : G)) = 1 := by
    simp [pathProdFwd]
  rw [hprod]
  have hcalc : pathProdFwd (gaugeAct
        (fun i => if i.val = 0 then (1 : G) else if i.val = 1 then a else b)
        (fun _ : Fin 2 => (1 : G))) = a * b * a⁻¹ := by
    have e : pathProdFwd (gaugeAct
          (fun i => if i.val = 0 then (1 : G) else if i.val = 1 then a else b)
          (fun _ : Fin 2 => (1 : G)))
        = gaugeAct (fun i => if i.val = 0 then (1 : G) else if i.val = 1 then a else b)
            (fun _ : Fin 2 => (1 : G)) 0
          * gaugeAct (fun i => if i.val = 0 then (1 : G) else if i.val = 1 then a else b)
            (fun _ : Fin 2 => (1 : G)) 1 := by
      simp [pathProdFwd]
    rw [e]
    simp [gaugeAct]
    group
  rw [hcalc]
  have hlast : (fun i => if i.val = 0 then (1 : G) else if i.val = 1 then a else b)
      (Fin.last 2) = b := by simp [Fin.last]
  have hzero : (fun i => if i.val = 0 then (1 : G) else if i.val = 1 then a else b)
      (0 : Fin 3) = 1 := by simp
  rw [hlast, hzero]
  simp only [mul_one, inv_one]
  intro h
  apply hab
  calc a * b = a * b * a⁻¹ * a := by group
    _ = b * a := by rw [h]

/-- The covariance law **for the forward product** `pathProdFwd`,
stated as a universal, is **false** in any group with two
non-commuting elements: its negation is a theorem. This is the kill
K-GAUGE-OPENPATH-EMPTY firing against the forward definition, in
formal form; it stands after repair (ii), which changed `pathProd`,
not this fact. -/
theorem not_pathProd_gauge (h : ∃ a b : G, a * b ≠ b * a) :
    ¬ ∀ (g : Fin 3 → G) (U : Fin 2 → G),
      pathProdFwd (gaugeAct g U)
        = g (Fin.last 2) * pathProdFwd U * (g 0)⁻¹ := by
  obtain ⟨a, b, hab⟩ := h
  intro hall
  obtain ⟨g, hg⟩ := pathProd_gauge_oneConfig_counterexample a b hab
  exact hg (hall g _)

/-- The face, packaged — with **both** records inside the package,
not smoothed over: the all-ones product is `1`; the **reversed**
product covaries by the endpoint form at every length
(`pathProd_gauge`, repair (ii)); the reversed product is not
invariant outright when the group has a non-identity element to
name; and the **forward** product's general endpoint covariance law
**fails** whenever the group has two non-commuting elements
(K-GAUGE-OPENPATH-EMPTY fired against the forward definition and
stands). -/
theorem gaugeWilsonFace :
    (∀ {m : ℕ}, pathProd (fun _ : Fin m => (1 : G)) = 1) ∧
    (∀ (g : Fin (n + 1) → G) (U : Fin n → G),
      pathProd (gaugeAct g U) = g (Fin.last n) * pathProd U * (g 0)⁻¹) ∧
    ((∃ a : G, a ≠ 1) → ∃ (g : Fin 2 → G) (U : Fin 1 → G),
      pathProd (gaugeAct g U) ≠ pathProd U) ∧
    ((∃ a b : G, a * b ≠ b * a) →
      ¬ ∀ (g : Fin 3 → G) (U : Fin 2 → G),
        pathProdFwd (gaugeAct g U)
          = g (Fin.last 2) * pathProdFwd U * (g 0)⁻¹) :=
  ⟨pathProd_oneConfig, fun g U => pathProd_gauge g U,
   pathProd_not_invariant, not_pathProd_gauge⟩

end ThetLogos.GaugeWilsonFacePin
