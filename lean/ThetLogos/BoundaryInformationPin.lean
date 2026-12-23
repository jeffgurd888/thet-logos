/-
# BoundaryInformationPin — the boundary is defined by information

**Lane grade only — built in an isolated worktree, not integrated, not
in the census. NO CLAIM. Dials 1/4, moved 0.**

**Origin: Zero's seeing of 2026-12-23 00:56 EST, verbatim: "the
boundary is defined by information" — quoted here as this line's
mandate (T5), NOT as evidence. The governing scope is
`container-chain-scope-2026-12-23.md` (§3 the seat, §5 brick C-3, §7
the kills, §11 the fences), fired by Zero 2026-12-23 01:01 EST:
"build it", under the scope's chair defaults — in particular
CH-3(a): a general alphabet `A`; the first-bit exhibit at `Bool`.
This brick is C-3 of the Container Chain line: it proves the
information link as theorems about C-1's seat
(`ThetLogos.IdentityContainerSeatPin`, ledger 483) and C-2's boundary
laws (`ThetLogos.IdentityBoundaryPin`, ledger 484). The
Bekenstein/holographic anchor Zero named beside the seeing is named
here as ANCHOR ONLY: a kinship in the seeing's language, earning
nothing in this brick.**

WHAT THIS BRICK PROVES, about C-1's finite container seat:

* **EXTENSIONALITY** (`identity_ext_iff`, `identity_ext`): two
  identity data are equal iff their configurations agree at every
  boundary site — an identity is nothing beyond its boundary
  configuration, as a theorem about the seat's datum. (Stated
  honestly on the face: extensionality IS funext for this datum.
  This line's content is not in funext; it is in the count, the
  exhibit, and the change-locus below.)
* **THE COUNTING THEOREM** (`card_identityDatum`): the number of
  distinct identity data at the seat is exactly `|A|^|∂|`, COMPUTED
  from the finite function space (`Fintype.card` of a Pi type), not
  gestured at. **The counting theorem is a theorem about a finite
  function space; it is not a bound on any physical system's
  information, not holography, not an area law.**
* **THE FIRST-BIT EXHIBIT** (`bitSeat`, `bitFalse`, `bitTrue`,
  `bitFalse_ne_bitTrue`, `bitDatum_eq`, `card_bitSeat`): at the
  smallest boundary — one boundary site, alphabet `Bool` — the two
  identity data are exhibited as derived data at the named seat
  `bitSeat`, proved distinct, proved to exhaust the seat's identity
  data, and the counting theorem at that seat computes `2^1 = 2`.
* **THE CHANGE-LOCUS LAW** (`diffSet`, `mem_diffSet`,
  `diffSet_eq_empty_iff`, `diffSet_nonempty_iff`): two identity data
  differ iff the set of boundary sites where their configurations
  differ is nonempty — and that set, the information difference, is
  by construction a set of boundary indices: differences between
  identities live on the boundary, nowhere else. At configuration
  level (`exists_bdry_ne_of_trace_ne`, the contrapositive of C-2's
  interior invariance): contents carrying different identities
  differ at a boundary site.
* **THE TRACE-INFORMATION IDENTITY** (`surjective_trace`): every
  boundary configuration is some content's identity — via C-2's
  `extend` and `trace_extend` with a constant filler — so the
  boundary's information is never uninhabited at this seat.

**K-CHAIN-INFO-PHYSICS does not fire: the correspondence is a seat
definition; its consequences at the seat are theorems; no statement
here asserts anything about physical systems, holography, or area
laws — the anchor is named as anchor only, and the counting
theorem's face carries the finite-function-space sentence above.
K-CONTAINER-COSTUME does not fire: the counting is computed from
the function space, the bit exhibit is derived data at a named
seat, the change-locus is proved — nothing is a definition
restating itself (extensionality is funext for this datum, named
as such above; the content is in the count, the exhibit, and the
change-locus). K-CHAIN-BY-WORD does not fire: nothing here asserts
the chain; the chain is C-5's exam to earn. K-CHAIN-TET does not
fire: the identity datum is a finite function on a finite boundary
set; it is NOT Tet, not the root pair's identity face, and nothing
here names it so. K-TST-STRING / K-TST-MATTER stay ARMED.
NO CLAIM. Dials 1/4, moved 0.**

SHADOW LANGUAGE (B-22): "boundary", "identity" and "information"
name this seat's finite objects only — a finite set, a function on
a subtype, a count of that function space — never a physical
boundary, identity in any other sense, or a physical system's
information. FENCES (§11): finite grade only; no values (no
parameter here is a physical constant or a measured anything,
K-FT-VALUE stands); landed law is not amended.
-/

import Mathlib.Tactic
import ThetLogos.IdentityContainerSeatPin
import ThetLogos.IdentityBoundaryPin

namespace ThetLogos.BoundaryInformationPin

open ThetLogos.IdentityContainerSeatPin
open ThetLogos.IdentityBoundaryPin

variable {S : ContainerSeat} {γ₁ γ₂ : Config S}
  {ι ι₁ ι₂ : IdentityDatum S} {i : BdryIdx S}

/-! ## §0 — the information difference, as a boundary datum -/

/-- The difference set of two identity data: the boundary sites
where their configurations differ. By construction a set of
boundary indices — the information difference is itself a boundary
datum. -/
def diffSet [DecidableEq S.A] (ι₁ ι₂ : IdentityDatum S) :
    Finset (BdryIdx S) :=
  @Finset.filter (BdryIdx S) (fun i => ι₁ i ≠ ι₂ i)
    (fun i => inferInstanceAs (Decidable (ι₁ i ≠ ι₂ i))) Finset.univ

/-- Membership in the difference set is difference at that site. -/
theorem mem_diffSet [DecidableEq S.A] :
    i ∈ diffSet ι₁ ι₂ ↔ ι₁ i ≠ ι₂ i := by
  simp [diffSet]

/-! ## §1 — extensionality: an identity is its configuration -/

/-- **EXTENSIONALITY**: two identity data are equal iff their
configurations agree at every boundary site — an identity is
nothing beyond its boundary configuration, as a theorem about the
seat's datum. (This is funext for this datum, named as such on the
module's face.) -/
theorem identity_ext_iff :
    ι₁ = ι₂ ↔ ∀ i : BdryIdx S, ι₁ i = ι₂ i :=
  funext_iff

/-- The forward half of extensionality, named separately:
pointwise agreement on the boundary is identity equality. -/
theorem identity_ext :
    (∀ i : BdryIdx S, ι₁ i = ι₂ i) → ι₁ = ι₂ :=
  fun h => funext h

/-! ## §2 — the counting theorem -/

/-- **THE COUNTING THEOREM**: the number of distinct identity data
at the seat is exactly `|A|^|∂|` — computed from the finite
function space (`Fintype.card` of a Pi type), not gestured at.
This is a theorem about a finite function space; it is not a bound
on any physical system's information, not holography, not an area
law. -/
theorem card_identityDatum [Fintype S.A] :
    @Fintype.card (IdentityDatum S) Pi.instFintype
      = Fintype.card S.A ^ Fintype.card (BdryIdx S) :=
  Fintype.card_fun

/-! ## §3 — the first-bit exhibit at the smallest boundary -/

/-- The bit seat: the smallest boundary — `n = 1`, alphabet `Bool`,
the single site on the boundary (`bnd = fun _ => true`), no
interior. -/
def bitSeat : ContainerSeat :=
  ⟨1, Bool, fun _ => true⟩

/-- The bit seat's `false` identity datum: the seat's this-side
bit, as derived data at the named seat. -/
def bitFalse : IdentityDatum bitSeat :=
  fun _ => false

/-- The bit seat's `true` identity datum: the seat's that-side
bit, as derived data at the named seat. -/
def bitTrue : IdentityDatum bitSeat :=
  fun _ => true

/-- The two bit data are distinct identity data. -/
theorem bitFalse_ne_bitTrue : bitFalse ≠ bitTrue := by
  intro h
  have h0 := congrFun h ⟨⟨0, by decide⟩, rfl⟩
  exact Bool.noConfusion h0

/-- Exhaustion at the bit seat: the two exhibited data are ALL the
identity data there — every identity datum at `bitSeat` is
`bitFalse` or `bitTrue`. -/
theorem bitDatum_eq :
    ∀ ι : IdentityDatum bitSeat, ι = bitFalse ∨ ι = bitTrue := by
  intro ι
  let i₀ : BdryIdx bitSeat := ⟨⟨0, by decide⟩, rfl⟩
  have huniq : ∀ j : BdryIdx bitSeat, j = i₀ := by
    intro j
    obtain ⟨⟨v, hv⟩, hj⟩ := j
    have hv0 : v = 0 := by
      have hv1 : v < 1 := hv
      omega
    subst hv0
    rfl
  cases h : ι i₀ with
  | false =>
    refine Or.inl (funext fun j => ?_)
    rw [huniq j]
    exact h
  | true =>
    refine Or.inr (funext fun j => ?_)
    rw [huniq j]
    exact h

/-- The counting theorem at the bit seat, computed: `2^1 = 2`. -/
theorem card_bitSeat :
    @Fintype.card (IdentityDatum bitSeat)
      (@Pi.instFintype _ _ _ _ (fun _ => inferInstanceAs (Fintype Bool)))
      = 2 := by
  have h1 : Fintype.card (BdryIdx bitSeat) = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨⟨0, by decide⟩, rfl⟩, fun j => ?_⟩
    obtain ⟨⟨v, hv⟩, hj⟩ := j
    have hv0 : v = 0 := by
      have hv1 : v < 1 := hv
      omega
    subst hv0
    rfl
  calc @Fintype.card (IdentityDatum bitSeat)
        (@Pi.instFintype _ _ _ _ (fun _ => inferInstanceAs (Fintype Bool)))
      = @Fintype.card bitSeat.A (inferInstanceAs (Fintype Bool))
          ^ Fintype.card (BdryIdx bitSeat) :=
        @card_identityDatum bitSeat (inferInstanceAs (Fintype Bool))
    _ = (2 : ℕ) ^ 1 := by
        rw [h1]
        exact congrArg (· ^ 1)
          (show @Fintype.card bitSeat.A (inferInstanceAs (Fintype Bool)) = 2
            from Fintype.card_bool)
    _ = 2 := by norm_num

/-! ## §4 — the change-locus law -/

/-- The difference set is empty iff the identity data are equal:
no boundary difference, no identity difference. -/
theorem diffSet_eq_empty_iff [DecidableEq S.A] :
    diffSet ι₁ ι₂ = ∅ ↔ ι₁ = ι₂ := by
  constructor
  · intro h
    apply identity_ext
    intro i
    by_contra hne
    have hmem : i ∈ diffSet ι₁ ι₂ := mem_diffSet.mpr hne
    rw [h] at hmem
    exact Finset.notMem_empty i hmem
  · intro h
    subst h
    simp [diffSet]

/-- **THE CHANGE-LOCUS LAW**: two identity data differ iff their
information difference is a nonempty boundary datum — differences
between identities live on the boundary, nowhere else (the
difference set is a set of boundary indices by construction, and
this with `diffSet_eq_empty_iff` makes "nowhere else" a
theorem-shaped statement at the seat). -/
theorem diffSet_nonempty_iff [DecidableEq S.A] :
    (diffSet ι₁ ι₂).Nonempty ↔ ι₁ ≠ ι₂ := by
  constructor
  · rintro ⟨i, hi⟩ h
    subst h
    exact (mem_diffSet.mp hi) rfl
  · intro h
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    exact h (diffSet_eq_empty_iff.mp hempty)

/-- The configuration-level change locus (contrapositive of C-2's
interior invariance): if two contents carry different identities,
they differ at a boundary site. -/
theorem exists_bdry_ne_of_trace_ne :
    trace S γ₁ ≠ trace S γ₂
      → ∃ i : BdryIdx S, γ₁ i.1 ≠ γ₂ i.1 := by
  intro h
  by_contra hcon
  apply h
  funext i
  rw [trace_apply, trace_apply]
  by_contra hc
  exact hcon ⟨i, hc⟩

/-! ## §5 — the trace-information identity -/

/-- **THE TRACE-INFORMATION IDENTITY**: the trace map is
surjective — every boundary configuration is some content's
identity, via C-2's `extend` (with a constant filler) and
`trace_extend`. The boundary's information is never uninhabited
at this seat. -/
theorem surjective_trace [Nonempty S.A] :
    Function.Surjective (trace S) := by
  intro ι
  obtain ⟨a⟩ := ‹Nonempty S.A›
  exact ⟨extend S ι (fun _ => a), trace_extend⟩

end ThetLogos.BoundaryInformationPin
