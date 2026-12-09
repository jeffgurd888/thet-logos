/-
# TetLimitSeatPin — a Tet seat at the bosonic Fock limit carrier (MT-NEXUS-1, reading R1)

**Priced in the Nexus second-pass scope
(~/workspace/your_files/nexus-question-scope-2026-12-06.md, §6),
reading R1 only (§4). Lane-grade pin. NO CLAIM. Dials move 0.**

CEILING CARD (the brick's whole honest description, in substance
verbatim from the scope, §6): this brick proves per-instance
inhabitation at the Fock limit carrier and NOTHING else; nothing
about Tet itself (K-TETE-IDENTITY stands over the brick); nothing
with infinity as its subject — the theorems' subject is the seat,
the carrier's infinity is its construction's; no identity in the
strong sense and no successor content (MT-NEXUS-4 untouched); no
junction (MT-NEXUS-6 untouched — an inhabited seat on the carrier
is contact, not a bridge); no discharge of the placement (S1 is
doctrine and a brick cannot discharge doctrine); dials move 0;
NO CLAIM.

KILL CRITERION ARMED ON THE FACE: **K-NEXUS-DEGEN** — fires if
the meet or interaction below is defined so as to make
inhabitation vacuous (a constant-zero meet with a trivially-true
interaction, a core chosen as the meet's absorbing element by
construction rather than by the carrier's structure). The
instance is built from the carrier's own operations, named here
and in the card (declaration 6): the meet is the **pointwise
product of the coefficient sequences** on the `lp` representation
`BosonicLimit` already builds — closure in `ℓ²` is proved from
the carrier's own bound (each coefficient of an `ℓ²` sequence is
bounded by the sequence's norm, `lp.norm_apply_le_norm`), so
`‖x c * y c‖² ≤ ‖x‖² * ‖y c‖²` coefficientwise, and the right
side is summable exactly because `y` is in the space (`Memℓp` at
`p = 2` is square-summability of the coefficients); the
interaction is **nonzero overlap**,
`⟪x, y⟫_ℂ ≠ 0`, the carrier's own inner product — a chosen
definition in the per-instance genre, disclosed as such on this
face, and NOT trivially true (orthogonal pairs do not interact);
the bracket and core are the space's own element `boseELim` at
the finite-support configuration `configEmbLim 1
(Finsupp.single 0 1)` (one particle in the single mode of level
1, embedded into the limit index set by `BosonicLimit`'s own
embedding), and the seat's equation is discharged by PROOF
(`1 * 1 = 1` at that configuration, `0 * 0 = 0` elsewhere), not
by declaration. The meet is not the zero map and the core is not
an absorbing element: the card (declaration 6) exhibits a nonzero
element the meet fixes, and the meet's value at a general pair is
its pointwise product, fixed by nothing but the sequences
themselves. Also standing over this brick: K-NEXUS-COSTUME,
K-NEXUS-INFINITY, K-NEXUS-ROOT (scope §7) — this brick is not
the placement's proof-content, not "infinity at the Tet" proved,
not a Nexus object constructed, and it re-seats nothing above
the adjoint pair.

What it proves [T1, at per-instance grade]: the Tet seat
vocabulary is carrier-generic in fact and not only in type — a
`TetSeat` is inhabited at one constructed infinite carrier,
`BosonicFockLim`, with the seat's equation holding there by
proof. MT-NEXUS-1 discharged at per-instance grade, and at no
higher grade. The placement (S1) remains T5 doctrine exactly as
ruled, with or without this brick.
-/

import ThetLogos.TetPrimitivePin
import ThetLogos.BosonicLimit

namespace ThetLogos

open scoped InnerProductSpace ENNReal

/-- **Declaration 1 — the meet at the Fock limit carrier.** The
pointwise product of the coefficient sequences, on the `lp`
representation `BosonicLimit` builds: `(fockLimMeet x y) c =
x c * y c`. A definition from the carrier's own sequence
structure — not a constant chosen to force an outcome (the card,
declaration 6, states this coefficient law as a theorem, and
exhibits a nonzero element the meet fixes). Closure in `ℓ²`:
the coefficients of `x` are bounded by `‖x‖`
(`lp.norm_apply_le_norm`), so `‖x c * y c‖² ≤ ‖x‖² * ‖y c‖²`
coefficientwise, and the right side is summable exactly because
`y` lies in the space — `Memℓp` at `p = 2` is
square-summability of the coefficients. -/
noncomputable def fockLimMeet (x y : BosonicFockLim) : BosonicFockLim :=
  ⟨fun c => x c * y c, by
    have e2 : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by simp
    have hy : Summable fun c => ‖y c‖ ^ (2 : ℕ) := by
      have h : Memℓp (⇑y) 2 := y.property
      unfold Memℓp at h
      rw [if_neg (by norm_num), if_neg (by norm_num)] at h
      simpa only [e2, Real.rpow_natCast] using h
    have key : Summable fun c => ‖x c * y c‖ ^ (2 : ℕ) := by
      refine Summable.of_norm_bounded (g := fun c => ‖x‖ ^ 2 * ‖y c‖ ^ 2)
        (hy.mul_left _) ?_
      intro c
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 2),
        norm_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right
          (lp.norm_apply_le_norm (by norm_num) x c) (norm_nonneg _)) _
    show Memℓp (fun c => x c * y c) 2
    unfold Memℓp
    rw [if_neg (by norm_num), if_neg (by norm_num)]
    simpa only [e2, Real.rpow_natCast] using key⟩

/-- **Declaration 2 — the interaction predicate at the Fock
limit carrier.** Two elements interact when their overlap is
nonzero: `⟪x, y⟫_ℂ ≠ 0`, the carrier's own inner product. A
chosen definition in the per-instance genre, disclosed as such
on the module's face; it is not trivially true — orthogonal
pairs (e.g. distinct basis configurations) do not interact. -/
noncomputable def fockLimInteraction (x y : BosonicFockLim) : Prop :=
  ⟪x, y⟫_ℂ ≠ 0

/-- **Declaration 3 — the thet-domain on the Fock limit
carrier**, assembling declarations 1–2: meet is the pointwise
product of coefficient sequences, interaction is nonzero
overlap. The first `ThetDomain` instance on an infinite carrier
in the corpus (the prior instance set is {Bool, Mat₂(ℝ),
Matₙ(ℂ)}, all finite — scope §1). -/
noncomputable instance : ThetDomain BosonicFockLim where
  meet := fockLimMeet
  interaction := fockLimInteraction

/-- **Declaration 4 — the Tet seat at the Fock limit carrier.**
An explicit inhabitation: bracket and core are the space's own
basis element `boseELim` at the finite-support configuration
`configEmbLim 1 (Finsupp.single 0 1)` — one particle in the
single mode of level 1, carried into the limit index set by
`BosonicLimit`'s own embedding. The bracket's interaction holds
because the basis vector's self-overlap is `1`
(`boseELim_inner`); the core's fixed-point field and the seat's
equation field are both discharged by PROOF — the pointwise
product of the basis sequence with itself is itself
(`1 * 1 = 1` at that configuration, `0 * 0 = 0` elsewhere) —
not by declaration. -/
noncomputable def fockLimTetSeat : TetSeat BosonicFockLim where
  bracket := ⟨boseELim (configEmbLim 1 (Finsupp.single 0 1)),
    boseELim (configEmbLim 1 (Finsupp.single 0 1)), by
      show ⟪boseELim (configEmbLim 1 (Finsupp.single 0 1)),
        boseELim (configEmbLim 1 (Finsupp.single 0 1))⟫_ℂ ≠ 0
      rw [boseELim_inner]
      simp⟩
  core := ⟨boseELim (configEmbLim 1 (Finsupp.single 0 1)), by
    show fockLimMeet (boseELim (configEmbLim 1 (Finsupp.single 0 1)))
      (boseELim (configEmbLim 1 (Finsupp.single 0 1)))
      = boseELim (configEmbLim 1 (Finsupp.single 0 1))
    ext c
    by_cases hc : c = configEmbLim 1 (Finsupp.single 0 1)
    · subst hc
      simp [fockLimMeet, boseELim, lp.single_apply]
    · have hcfg : configEmbLim 1 (Finsupp.single (0 : Fin 1) 1)
          = Finsupp.single (0 : ℕ) 1 := by simp
      rw [hcfg] at hc
      simp [fockLimMeet, boseELim, lp.single_apply, hc]⟩
  equation := by
    show fockLimMeet (boseELim (configEmbLim 1 (Finsupp.single 0 1)))
      (boseELim (configEmbLim 1 (Finsupp.single 0 1)))
      = boseELim (configEmbLim 1 (Finsupp.single 0 1))
    ext c
    by_cases hc : c = configEmbLim 1 (Finsupp.single 0 1)
    · subst hc
      simp [fockLimMeet, boseELim, lp.single_apply]
    · have hcfg : configEmbLim 1 (Finsupp.single (0 : Fin 1) 1)
          = Finsupp.single (0 : ℕ) 1 := by simp
      rw [hcfg] at hc
      simp [fockLimMeet, boseELim, lp.single_apply, hc]

/-- **Declaration 5 — the grade card at the limit carrier.**
Tet is graded primitive at `BosonicFockLim`, by declaration 4:
the seat is inhabited there, per instance, its equation a field
discharged by proof. The grade attaches to the seat, never to a
value (K-TET-VALUE). -/
theorem tetGradedPrimitive_fockLim : TetGradedPrimitive BosonicFockLim :=
  ⟨fockLimTetSeat⟩

/-- **Declaration 6 — the folded card.** Exactly what
declarations 1–5 do, as one citable conjunction: (i) the meet
is the pointwise product of the coefficient sequences — the
carrier operation the instance is built from; (ii) the
interaction is nonzero overlap, the carrier's inner product;
(iii) the meet is NOT degenerate: a named nonzero element of
the space is fixed by it (K-NEXUS-DEGEN does not fire — the
meet is not constant-zero, the interaction is not trivially
true, and the fixed element is a basis vector of the space, not
an absorbing element chosen by construction); (iv) the grade
holds at the carrier, by declaration 5. What 1–5 do NOT
establish is the ceiling card on this module's face, which
travels with the brick: nothing about Tet itself
(K-TETE-IDENTITY stands), nothing with infinity as its subject,
no identity in the strong sense and no successor content
(MT-NEXUS-4 untouched), no junction (MT-NEXUS-6 untouched), no
discharge of the placement (S1 is doctrine); dials move 0;
NO CLAIM. -/
theorem fockLimSeat_card :
    (∀ x y : BosonicFockLim, ∀ c : ConfigLim,
      (fockLimMeet x y) c = x c * y c)
    ∧ (∀ x y : BosonicFockLim,
      fockLimInteraction x y ↔ ⟪x, y⟫_ℂ ≠ 0)
    ∧ (∃ x : BosonicFockLim, x ≠ 0 ∧ fockLimMeet x x = x)
    ∧ TetGradedPrimitive BosonicFockLim :=
  ⟨fun x y c => rfl, fun x y => Iff.rfl,
    ⟨boseELim (configEmbLim 1 (Finsupp.single 0 1)), by
      intro h
      have hi := boseELim_inner (configEmbLim 1 (Finsupp.single 0 1))
        (configEmbLim 1 (Finsupp.single 0 1))
      rw [if_pos rfl, h, inner_zero_left] at hi
      exact one_ne_zero hi.symm, by
      ext c
      by_cases hc : c = configEmbLim 1 (Finsupp.single 0 1)
      · subst hc
        simp [fockLimMeet, boseELim, lp.single_apply]
      · have hcfg : configEmbLim 1 (Finsupp.single (0 : Fin 1) 1)
            = Finsupp.single (0 : ℕ) 1 := by simp
        rw [hcfg] at hc
        simp [fockLimMeet, boseELim, lp.single_apply, hc]⟩,
    tetGradedPrimitive_fockLim⟩

end ThetLogos
