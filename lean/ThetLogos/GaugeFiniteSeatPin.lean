import ThetLogos.LatticeGauge

/-!
# Gauge finite seat — covariance and the Wilson loop shadow
NO CLAIM, dials 1/4, moved 0. Zero sorry.

`LatticeGauge` already seats the finite lattice itself: sites `Λ`,
shifts `σ`, group-valued links `U : Config Λ G`, the gauge action
`gaugeAction`, plaquettes and their conjugation law, path products
`loopProd`, closed-loop Wilson traces `wilsonLoop`, and exact gauge
invariance of the Wilson action. None of that is restated here.

This seat builds the next finite layer on top of it:

* the gauge action as an equivalence of configuration space, and
  gauge equivalence of configurations as an equivalence relation
  (the orbit relation), with constant gauge transformations read as
  linkwise conjugation and the trivial configuration's stabiliser
  condition read off exactly;
* gauge-invariant observables as a named predicate, closed under
  constants, postcomposition and pairing, constant on orbits, with
  the single-plaquette density, the closed Wilson loop and its
  normalised shadow as inhabitants;
* covariance, not just invariance: a charged matter field
  `φ : Λ → G`, its finite covariant derivative, the hopping term
  `(φ x)⁻¹ U(x,μ) φ(σ μ x)` and the dressed open line, all exactly
  invariant under the simultaneous transform; matrix covariance of
  links, plaquettes and open paths in a unitary representation, and
  the exact covariance formula for an open Wilson trace;
* path algebra: concatenation of paths, backtrack cancellation and
  insertion, repetition of a closed loop as a power, the trivial
  configuration's loop product and normalised Wilson value;
* the abelian strengthening: for a commutative gauge group (in
  particular `Circle`, the U(1) shadow) the untraced plaquette and
  the untraced closed-loop product are themselves invariant, not
  merely their traces.

Kills (proved negations, concrete witnesses): an open Wilson line is
not gauge invariant, at group level and at trace level (Circle);
the untraced plaquette is not invariant in a nonabelian group even
though every represented trace of it is; gauge equivalence does not
imply equality of configurations; a constant (global) gauge
transformation can move a link; the matter field and the covariant
derivative are covariant, not invariant; inserting a backtrack
changes the path but not the product; gauge invariance of an
observable does not imply constancy.

FRONTIER: continuum Yang–Mills, the continuum limit of this finite
lattice, reflection positivity / transfer matrix at this seat,
interacting continuum construction, and the mass gap — all
FRONTIER, none claimed. This is finite lattice algebra at fixed
volume and spacing; no dial moves. NO CLAIM.
-/

namespace ThetLogos

variable {Λ : Type*} [Fintype Λ] {G : Type*} [Group G]
variable (σ : Fin 4 → Equiv.Perm Λ)

/-! ## The gauge action as an equivalence; orbits -/

/-- Transforming by the pointwise inverse gauge map undoes a gauge
transformation. -/
theorem gaugeFinite_action_inv_cancel (g : Λ → G) (U : Config Λ G) :
    gaugeAction σ (fun x => (g x)⁻¹) (gaugeAction σ g U) = U := by
  rw [← gaugeAction_mul]
  have h : (fun x => (g x)⁻¹ * g x) = fun _ => (1 : G) :=
    funext fun x => inv_mul_cancel _
  rw [h, gaugeAction_one]

/-- Transforming by `g` undoes transforming by its pointwise inverse. -/
theorem gaugeFinite_action_self_inv_cancel (g : Λ → G) (U : Config Λ G) :
    gaugeAction σ g (gaugeAction σ (fun x => (g x)⁻¹) U) = U := by
  rw [← gaugeAction_mul]
  have h : (fun x => g x * (g x)⁻¹) = fun _ => (1 : G) :=
    funext fun x => mul_inv_cancel _
  rw [h, gaugeAction_one]

/-- A gauge transformation as an equivalence of configuration space. -/
def gaugeFiniteEquiv (g : Λ → G) : Config Λ G ≃ Config Λ G where
  toFun := gaugeAction σ g
  invFun := gaugeAction σ (fun x => (g x)⁻¹)
  left_inv := gaugeFinite_action_inv_cancel σ g
  right_inv := gaugeFinite_action_self_inv_cancel σ g

theorem gaugeFiniteEquiv_apply (g : Λ → G) (U : Config Λ G) :
    gaugeFiniteEquiv σ g U = gaugeAction σ g U := rfl

theorem gaugeFiniteEquiv_symm_apply (g : Λ → G) (U : Config Λ G) :
    (gaugeFiniteEquiv σ g).symm U
      = gaugeAction σ (fun x => (g x)⁻¹) U := rfl

/-- The trivial gauge map is the identity equivalence. -/
theorem gaugeFiniteEquiv_one :
    gaugeFiniteEquiv σ (fun _ => (1 : G)) = Equiv.refl (Config Λ G) := by
  apply Equiv.ext
  intro U
  exact gaugeAction_one σ U

/-- Gauge equivalences compose by pointwise multiplication of the
gauge maps, in the order of `gaugeAction_mul`. -/
theorem gaugeFiniteEquiv_mul_apply (g h : Λ → G) (U : Config Λ G) :
    gaugeFiniteEquiv σ (fun x => g x * h x) U
      = gaugeFiniteEquiv σ g (gaugeFiniteEquiv σ h U) :=
  gaugeAction_mul σ g h U

theorem gaugeFiniteEquiv_bijective (g : Λ → G) :
    Function.Bijective (gaugeFiniteEquiv σ g) :=
  Equiv.bijective _

/-- A constant gauge transformation conjugates every link by the
same group element: global gauge action is simultaneous
conjugation. -/
theorem gaugeFinite_action_const_apply (c : G) (U : Config Λ G)
    (x : Λ) (μ : Fin 4) :
    gaugeAction σ (fun _ => c) U (x, μ) = c * U (x, μ) * c⁻¹ := rfl

/-- A gauge transform of the trivial configuration is the pure-gauge
link `g x * (g (σ μ x))⁻¹`. -/
theorem gaugeFinite_action_trivial_apply (g : Λ → G) (x : Λ) (μ : Fin 4) :
    gaugeAction σ g (fun _ => (1 : G)) (x, μ)
      = g x * (g (σ μ x))⁻¹ := by
  simp [gaugeAction_apply]

/-- The pure-gauge link is trivial exactly when the gauge map agrees
at the link's two ends. -/
theorem gaugeFinite_action_trivial_eq_one_iff (g : Λ → G) (x : Λ)
    (μ : Fin 4) :
    gaugeAction σ g (fun _ => (1 : G)) (x, μ) = 1 ↔ g x = g (σ μ x) := by
  rw [gaugeFinite_action_trivial_apply, mul_inv_eq_one]

/-- Gauge equivalence of configurations: lying in one gauge orbit. -/
def GaugeFiniteEquivalent (U V : Config Λ G) : Prop :=
  ∃ g : Λ → G, gaugeAction σ g U = V

theorem gaugeFiniteEquivalent_refl (U : Config Λ G) :
    GaugeFiniteEquivalent σ U U :=
  ⟨fun _ => 1, gaugeAction_one σ U⟩

theorem gaugeFiniteEquivalent_symm {U V : Config Λ G}
    (h : GaugeFiniteEquivalent σ U V) :
    GaugeFiniteEquivalent σ V U := by
  rcases h with ⟨g, rfl⟩
  exact ⟨fun x => (g x)⁻¹, gaugeFinite_action_inv_cancel σ g U⟩

theorem gaugeFiniteEquivalent_trans {U V W : Config Λ G}
    (h₁ : GaugeFiniteEquivalent σ U V)
    (h₂ : GaugeFiniteEquivalent σ V W) :
    GaugeFiniteEquivalent σ U W := by
  rcases h₁ with ⟨g, rfl⟩
  rcases h₂ with ⟨h, rfl⟩
  exact ⟨fun x => h x * g x, gaugeAction_mul σ h g U⟩

/-- Gauge equivalence is an equivalence relation on configurations. -/
theorem gaugeFiniteEquivalent_equivalence :
    Equivalence (GaugeFiniteEquivalent σ (G := G)) :=
  ⟨gaugeFiniteEquivalent_refl σ,
    fun h => gaugeFiniteEquivalent_symm σ h,
    fun h₁ h₂ => gaugeFiniteEquivalent_trans σ h₁ h₂⟩

/-! ## Gauge-invariant observables -/

/-- An observable is gauge invariant when every gauge transformation
leaves its value unchanged. -/
def GaugeFiniteInvariant {α : Type*} (F : Config Λ G → α) : Prop :=
  ∀ (g : Λ → G) (U : Config Λ G), F (gaugeAction σ g U) = F U

theorem gaugeFiniteInvariant_const {α : Type*} (a : α) :
    GaugeFiniteInvariant σ (fun _ : Config Λ G => a) :=
  fun _ _ => rfl

theorem gaugeFiniteInvariant_comp {α β : Type*}
    {F : Config Λ G → α} (hF : GaugeFiniteInvariant σ F) (φ : α → β) :
    GaugeFiniteInvariant σ (fun U => φ (F U)) := by
  intro g U
  show φ (F (gaugeAction σ g U)) = φ (F U)
  rw [hF g U]

theorem gaugeFiniteInvariant_pair {α β : Type*}
    {F : Config Λ G → α} {H : Config Λ G → β}
    (hF : GaugeFiniteInvariant σ F) (hH : GaugeFiniteInvariant σ H) :
    GaugeFiniteInvariant σ (fun U => (F U, H U)) := by
  intro g U
  show (F (gaugeAction σ g U), H (gaugeAction σ g U)) = (F U, H U)
  rw [hF g U, hH g U]

/-- An invariant observable is constant on gauge orbits. -/
theorem gaugeFiniteInvariant_apply_of_equivalent {α : Type*}
    {F : Config Λ G → α} (hF : GaugeFiniteInvariant σ F)
    {U V : Config Λ G} (h : GaugeFiniteEquivalent σ U V) :
    F V = F U := by
  rcases h with ⟨g, rfl⟩
  exact hF g U

section Representation

variable {d : ℕ} (ρ : G →* ↥(Matrix.unitaryGroup (Fin d) ℂ))

/-- The normalised Wilson loop shadow: the represented trace divided
by the representation dimension. -/
noncomputable def normalizedWilsonFinite (U : Config Λ G) (s : Λ)
    (steps : List Step) : ℂ :=
  wilsonLoop σ ρ U s steps / (d : ℂ)

/-- A single plaquette density is gauge invariant (the action's
summand, before summation). -/
theorem plaquetteDensity_gaugeFiniteInvariant
    (hσ : ∀ μ ν x, σ μ (σ ν x) = σ ν (σ μ x)) (x : Λ) (μ ν : Fin 4) :
    GaugeFiniteInvariant σ
      (fun U => plaquetteDensity σ ρ U x μ ν) := by
  intro g U
  show plaquetteDensity σ ρ (gaugeAction σ g U) x μ ν
    = plaquetteDensity σ ρ U x μ ν
  unfold plaquetteDensity
  rw [plaquette_gauge σ hσ g U x μ ν, trace_repMatrix_conj]

/-- The closed Wilson loop, as an observable, is gauge invariant.
Packaging of `wilsonLoop_gauge_invariant` in the observable
predicate; the closedness hypothesis is essential (see kills). -/
theorem wilsonLoop_gaugeFiniteInvariant (s : Λ) (steps : List Step)
    (hclosed : loopEnd σ s steps = s) :
    GaugeFiniteInvariant σ (fun U => wilsonLoop σ ρ U s steps) :=
  fun g U => wilsonLoop_gauge_invariant σ ρ g U s steps hclosed

/-- The normalised Wilson shadow of a closed loop is gauge
invariant. -/
theorem normalizedWilsonFinite_gauge_invariant (s : Λ)
    (steps : List Step) (hclosed : loopEnd σ s steps = s) :
    GaugeFiniteInvariant σ
      (fun U => normalizedWilsonFinite σ ρ U s steps) := by
  intro g U
  show normalizedWilsonFinite σ ρ (gaugeAction σ g U) s steps
    = normalizedWilsonFinite σ ρ U s steps
  unfold normalizedWilsonFinite
  rw [wilsonLoop_gauge_invariant σ ρ g U s steps hclosed]

/-! ## Matrix covariance of links, plaquettes and open paths -/

/-- A represented link is covariant: conjugated by the represented
gauge elements at its two ends. -/
theorem linkMatrix_gaugeFinite_covariant (g : Λ → G) (U : Config Λ G)
    (x : Λ) (μ : Fin 4) :
    repMatrix ρ (gaugeAction σ g U (x, μ))
      = repMatrix ρ (g x) * repMatrix ρ (U (x, μ))
        * star (repMatrix ρ (g (σ μ x))) := by
  rw [gaugeAction_apply, repMatrix_mul, repMatrix_mul, repMatrix_inv]

/-- A represented plaquette is covariant by conjugation at its base
site. -/
theorem plaquetteMatrix_gaugeFinite_covariant
    (hσ : ∀ μ ν x, σ μ (σ ν x) = σ ν (σ μ x)) (g : Λ → G)
    (U : Config Λ G) (x : Λ) (μ ν : Fin 4) :
    repMatrix ρ (plaquette σ (gaugeAction σ g U) x μ ν)
      = repMatrix ρ (g x) * repMatrix ρ (plaquette σ U x μ ν)
        * star (repMatrix ρ (g x)) := by
  rw [plaquette_gauge σ hσ g U x μ ν, repMatrix_mul, repMatrix_mul,
    repMatrix_inv]

/-- A represented open path product is covariant by the represented
gauge elements at its two ends. -/
theorem loopMatrix_gaugeFinite_covariant (g : Λ → G) (U : Config Λ G)
    (s : Λ) (steps : List Step) :
    repMatrix ρ (loopProd σ (gaugeAction σ g U) s steps)
      = repMatrix ρ (g s) * repMatrix ρ (loopProd σ U s steps)
        * star (repMatrix ρ (g (loopEnd σ s steps))) := by
  rw [loopProd_gauge, repMatrix_mul, repMatrix_mul, repMatrix_inv]

/-- Exact covariance formula for an open Wilson trace: the two end
factors survive inside the trace. Closedness is what removes them
(via cyclicity), and without it they are really there (see kills). -/
theorem wilsonLoop_gaugeFinite_covariant_formula (g : Λ → G)
    (U : Config Λ G) (s : Λ) (steps : List Step) :
    wilsonLoop σ ρ (gaugeAction σ g U) s steps
      = Matrix.trace (repMatrix ρ (g s)
          * repMatrix ρ (loopProd σ U s steps)
          * star (repMatrix ρ (g (loopEnd σ s steps)))) := by
  unfold wilsonLoop
  rw [loopMatrix_gaugeFinite_covariant]

end Representation

/-! ## Charged matter: covariant derivative, hopping, dressed line -/

/-- A charged matter field `φ : Λ → G` transforms by left
multiplication at each site. -/
def matterGaugeFinite (g : Λ → G) (φ : Λ → G) : Λ → G :=
  fun x => g x * φ x

theorem matterGaugeFinite_one (φ : Λ → G) :
    matterGaugeFinite (fun _ => (1 : G)) φ = φ := by
  funext x
  simp [matterGaugeFinite]

theorem matterGaugeFinite_mul (g h : Λ → G) (φ : Λ → G) :
    matterGaugeFinite (fun x => g x * h x) φ
      = matterGaugeFinite g (matterGaugeFinite h φ) := by
  funext x
  simp [matterGaugeFinite, mul_assoc]

/-- The finite covariant derivative of a matter field along a link:
transport the field at the far end back along the link. -/
def covDerivFinite (U : Config Λ G) (φ : Λ → G) (x : Λ) (μ : Fin 4) :
    G :=
  U (x, μ) * φ (σ μ x)

/-- The hopping term: the matter field at `x` paired against its
covariant derivative. -/
def hoppingFinite (U : Config Λ G) (φ : Λ → G) (x : Λ) (μ : Fin 4) :
    G :=
  (φ x)⁻¹ * U (x, μ) * φ (σ μ x)

theorem hoppingFinite_eq_inv_mul_covDeriv (U : Config Λ G) (φ : Λ → G)
    (x : Λ) (μ : Fin 4) :
    hoppingFinite σ U φ x μ
      = (φ x)⁻¹ * covDerivFinite σ U φ x μ := by
  rw [hoppingFinite, covDerivFinite, mul_assoc]

/-- The covariant derivative is covariant: under the simultaneous
transform of links and matter it is left-multiplied by the gauge
element at the base site. -/
theorem covDerivFinite_gauge (g : Λ → G) (U : Config Λ G) (φ : Λ → G)
    (x : Λ) (μ : Fin 4) :
    covDerivFinite σ (gaugeAction σ g U) (matterGaugeFinite g φ) x μ
      = g x * covDerivFinite σ U φ x μ := by
  simp only [covDerivFinite, gaugeAction_apply, matterGaugeFinite]
  group

/-- The hopping term is exactly invariant under the simultaneous
transform of links and matter. -/
theorem hoppingFinite_gauge_invariant (g : Λ → G) (U : Config Λ G)
    (φ : Λ → G) (x : Λ) (μ : Fin 4) :
    hoppingFinite σ (gaugeAction σ g U) (matterGaugeFinite g φ) x μ
      = hoppingFinite σ U φ x μ := by
  simp only [hoppingFinite, gaugeAction_apply, matterGaugeFinite,
    mul_inv_rev]
  group

/-- The dressed open line: an open path product capped at both ends
by the matter field. -/
def dressedOpenLineFinite (U : Config Λ G) (φ : Λ → G) (s : Λ)
    (steps : List Step) : G :=
  (φ s)⁻¹ * loopProd σ U s steps * φ (loopEnd σ s steps)

/-- Dressing makes an open line exactly invariant: the end factors
that spoil open-line invariance are absorbed by the matter caps. -/
theorem dressedOpenLineFinite_gauge_invariant (g : Λ → G)
    (U : Config Λ G) (φ : Λ → G) (s : Λ) (steps : List Step) :
    dressedOpenLineFinite σ (gaugeAction σ g U)
        (matterGaugeFinite g φ) s steps
      = dressedOpenLineFinite σ U φ s steps := by
  simp only [dressedOpenLineFinite, matterGaugeFinite, mul_inv_rev]
  rw [loopProd_gauge]
  group

/-- On a closed path the dressed line is the loop product conjugated
by the matter value at the base site. -/
theorem dressedOpenLineFinite_closed (U : Config Λ G) (φ : Λ → G)
    (s : Λ) (steps : List Step) (hclosed : loopEnd σ s steps = s) :
    dressedOpenLineFinite σ U φ s steps
      = (φ s)⁻¹ * loopProd σ U s steps * φ s := by
  rw [dressedOpenLineFinite, hclosed]

theorem dressedOpenLineFinite_nil (U : Config Λ G) (φ : Λ → G)
    (s : Λ) :
    dressedOpenLineFinite σ U φ s [] = 1 := by
  simp [dressedOpenLineFinite]

/-! ## Path algebra -/

theorem loopEndFinite_append (s : Λ) (l₁ l₂ : List Step) :
    loopEnd σ s (l₁ ++ l₂) = loopEnd σ (loopEnd σ s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons st t ih =>
    simp only [List.cons_append, loopEnd_cons]
    exact ih (s := stepSite σ s st)

theorem loopProdFinite_append (U : Config Λ G) (s : Λ)
    (l₁ l₂ : List Step) :
    loopProd σ U s (l₁ ++ l₂)
      = loopProd σ U s l₁ * loopProd σ U (loopEnd σ s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => simp
  | cons st t ih =>
    simp only [List.cons_append, loopProd_cons, loopEnd_cons]
    rw [ih, mul_assoc]

/-- Two closed loops at one site concatenate multiplicatively. -/
theorem loopProdFinite_append_closed_mul (U : Config Λ G) (s : Λ)
    (l₁ l₂ : List Step) (h₁ : loopEnd σ s l₁ = s) :
    loopProd σ U s (l₁ ++ l₂)
      = loopProd σ U s l₁ * loopProd σ U s l₂ := by
  rw [loopProdFinite_append, h₁]

theorem loopEndFinite_backtrack_fwd_bwd (s : Λ) (μ : Fin 4) :
    loopEnd σ s [Step.fwd μ, Step.bwd μ] = s := by
  simp [loopEnd_cons, stepSite]

theorem loopProdFinite_backtrack_fwd_bwd (U : Config Λ G) (s : Λ)
    (μ : Fin 4) :
    loopProd σ U s [Step.fwd μ, Step.bwd μ] = 1 := by
  simp [loopProd_cons, stepFactor, stepSite]

theorem loopEndFinite_backtrack_bwd_fwd (s : Λ) (μ : Fin 4) :
    loopEnd σ s [Step.bwd μ, Step.fwd μ] = s := by
  simp [loopEnd_cons, stepSite]

theorem loopProdFinite_backtrack_bwd_fwd (U : Config Λ G) (s : Λ)
    (μ : Fin 4) :
    loopProd σ U s [Step.bwd μ, Step.fwd μ] = 1 := by
  simp [loopProd_cons, stepFactor, stepSite]

/-- Inserting a backtrack anywhere in a path does not change its
ordered product. -/
theorem loopProdFinite_insert_backtrack (U : Config Λ G) (s : Λ)
    (l₁ l₂ : List Step) (μ : Fin 4) :
    loopProd σ U s (l₁ ++ [Step.fwd μ, Step.bwd μ] ++ l₂)
      = loopProd σ U s (l₁ ++ l₂) := by
  have h₁ := loopProdFinite_append σ U s
    (l₁ ++ [Step.fwd μ, Step.bwd μ]) l₂
  have h₂ := loopProdFinite_append σ U s l₁ [Step.fwd μ, Step.bwd μ]
  have h₃ := loopEndFinite_append σ s l₁ [Step.fwd μ, Step.bwd μ]
  rw [h₁, h₂, h₃, loopEndFinite_backtrack_fwd_bwd,
    loopProdFinite_backtrack_fwd_bwd, mul_one,
    ← loopProdFinite_append]

/-- Repeating a closed loop `n` times raises its product to the
`n`-th power. -/
theorem loopProdFinite_replicate_closed (U : Config Λ G) (s : Λ)
    (steps : List Step) (hclosed : loopEnd σ s steps = s) (n : ℕ) :
    loopProd σ U s (List.flatten (List.replicate n steps))
      = (loopProd σ U s steps) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    rw [loopProdFinite_append, hclosed, ih, pow_succ']

/-- Every path product in the trivial configuration is `1`. -/
theorem loopProdFinite_trivial (s : Λ) (steps : List Step) :
    loopProd σ (fun _ => (1 : G)) s steps = 1 := by
  induction steps generalizing s with
  | nil => rfl
  | cons st t ih =>
    cases st <;> simp [loopProd_cons, stepFactor, ih]

section TrivialWilson

variable {d : ℕ} (ρ : G →* ↥(Matrix.unitaryGroup (Fin d) ℂ))

/-- The Wilson trace of any path in the trivial configuration is the
representation dimension. -/
theorem wilsonLoopFinite_trivial (s : Λ) (steps : List Step) :
    wilsonLoop σ ρ (fun _ => (1 : G)) s steps = (d : ℂ) := by
  simp [wilsonLoop, loopProdFinite_trivial]

/-- The normalised Wilson shadow of the trivial configuration is
`1`, for a positive-dimensional representation. -/
theorem normalizedWilsonFinite_trivial (hd : 0 < d) (s : Λ)
    (steps : List Step) :
    normalizedWilsonFinite σ ρ (fun _ => (1 : G)) s steps = 1 := by
  unfold normalizedWilsonFinite
  rw [wilsonLoopFinite_trivial]
  exact div_self (Nat.cast_ne_zero.mpr hd.ne')

end TrivialWilson

/-! ## The abelian strengthening -/

section Abelian

variable {Gₐ : Type*} [CommGroup Gₐ]

/-- In an abelian gauge group a link transforms by the ratio of the
end gauge elements alone. -/
theorem gaugeAction_abelian_apply (g : Λ → Gₐ) (U : Config Λ Gₐ)
    (x : Λ) (μ : Fin 4) :
    gaugeAction σ g U (x, μ) = U (x, μ) * (g x * (g (σ μ x))⁻¹) := by
  rw [gaugeAction_apply, mul_comm (g x) (U (x, μ)), mul_assoc]

/-- In an abelian gauge group the untraced plaquette itself is
gauge invariant: conjugation is trivial. -/
theorem plaquette_gaugeFinite_abelian
    (hσ : ∀ μ ν x, σ μ (σ ν x) = σ ν (σ μ x)) (g : Λ → Gₐ)
    (U : Config Λ Gₐ) (x : Λ) (μ ν : Fin 4) :
    plaquette σ (gaugeAction σ g U) x μ ν = plaquette σ U x μ ν := by
  rw [plaquette_gauge σ hσ g U x μ ν,
    mul_comm (g x) (plaquette σ U x μ ν), mul_assoc, mul_inv_cancel,
    mul_one]

/-- In an abelian gauge group the untraced closed-loop product
itself is gauge invariant. -/
theorem loopProd_closed_gaugeFinite_abelian (g : Λ → Gₐ)
    (U : Config Λ Gₐ) (s : Λ) (steps : List Step)
    (hclosed : loopEnd σ s steps = s) :
    loopProd σ (gaugeAction σ g U) s steps = loopProd σ U s steps := by
  rw [loopProd_gauge, hclosed, mul_comm (g s) (loopProd σ U s steps),
    mul_assoc, mul_inv_cancel, mul_one]

end Abelian

/-- U(1) shadow: for `Circle`-valued links the untraced plaquette
is gauge invariant. -/
theorem plaquette_circle_gaugeFinite_invariant
    (hσ : ∀ μ ν x, σ μ (σ ν x) = σ ν (σ μ x)) (g : Λ → Circle)
    (U : Config Λ Circle) (x : Λ) (μ ν : Fin 4) :
    plaquette σ (gaugeAction σ g U) x μ ν = plaquette σ U x μ ν :=
  plaquette_gaugeFinite_abelian σ hσ g U x μ ν

/-- U(1) shadow: for `Circle`-valued links the untraced closed-loop
product is gauge invariant. -/
theorem loopProd_closed_circle_gaugeFinite_invariant (g : Λ → Circle)
    (U : Config Λ Circle) (s : Λ) (steps : List Step)
    (hclosed : loopEnd σ s steps = s) :
    loopProd σ (gaugeAction σ g U) s steps = loopProd σ U s steps :=
  loopProd_closed_gaugeFinite_abelian σ g U s steps hclosed

/-! ## Kills: proved negations with concrete witnesses -/

/-- Kill: an open Wilson line is not gauge invariant at group level.
Closedness in `wilsonLoop_gauge_invariant` cannot be dropped. -/
theorem exists_open_loopProd_not_gauge_invariant :
    ∃ (σ : Fin 4 → Equiv.Perm (Fin 2))
      (g : Fin 2 → Equiv.Perm (Fin 3))
      (U : Config (Fin 2) (Equiv.Perm (Fin 3))) (s : Fin 2)
      (steps : List Step),
      loopEnd σ s steps ≠ s ∧
        loopProd σ (gaugeAction σ g U) s steps
          ≠ loopProd σ U s steps := by
  refine ⟨fun _ => Equiv.swap 0 1,
    fun x => if x = 0 then 1 else Equiv.swap 0 1, fun _ => 1, 0,
    [Step.fwd 0], ?_, ?_⟩
  · simp [loopEnd_cons, stepSite]
  · simp only [loopProd_cons, loopProd_nil, stepFactor, mul_one,
      gaugeAction_apply]
    show (if (0 : Fin 2) = 0 then (1 : Equiv.Perm (Fin 3))
        else Equiv.swap 0 1) * 1
        * ((if Equiv.swap 0 1 (0 : Fin 2) = 0 then (1 : Equiv.Perm (Fin 3))
          else Equiv.swap 0 1))⁻¹ ≠ 1
    simp

/-- Kill: an open Wilson trace is not gauge invariant either — the
Circle (U(1)) witness moves the trace from `1` to `-1`. -/
theorem exists_open_wilsonLoop_not_gauge_invariant :
    ∃ (σ : Fin 4 → Equiv.Perm (Fin 2)) (g : Fin 2 → Circle)
      (U : Config (Fin 2) Circle) (s : Fin 2) (steps : List Step),
      loopEnd σ s steps ≠ s ∧
        wilsonLoop σ circleRep (gaugeAction σ g U) s steps
          ≠ wilsonLoop σ circleRep U s steps := by
  have hmem : (-1 : ℂ) ∈ Submonoid.unitSphere ℂ := by
    simp [Submonoid.unitSphere]
  set z₀ : Circle := ⟨-1, hmem⟩ with hz₀
  have hz : z₀⁻¹ = z₀ := by
    apply Subtype.ext
    show ((-1 : ℂ))⁻¹ = -1
    norm_num
  refine ⟨fun _ => Equiv.swap 0 1,
    fun x => if x = 0 then 1 else z₀, fun _ => 1, 0, [Step.fwd 0],
    ?_, ?_⟩
  · simp [loopEnd_cons, stepSite]
  · have hloop : loopProd (fun _ => Equiv.swap 0 1)
        (gaugeAction (fun _ => Equiv.swap 0 1)
          (fun x => if x = 0 then (1 : Circle) else z₀)
          (fun _ => 1)) 0 [Step.fwd 0] = z₀ := by
      simp only [loopProd_cons, loopProd_nil, stepFactor, mul_one,
        gaugeAction_apply]
      simp [hz]
    have hw : wilsonLoop (fun _ => Equiv.swap 0 1) circleRep
        (gaugeAction (fun _ => Equiv.swap 0 1)
          (fun x => if x = 0 then (1 : Circle) else z₀)
          (fun _ => 1)) 0 [Step.fwd 0] = -1 := by
      unfold wilsonLoop
      rw [hloop]
      simp [repMatrix, circleRep, Matrix.trace, z₀]
    have hw0 : wilsonLoop (fun _ => Equiv.swap 0 1) circleRep
        (fun _ => (1 : Circle)) 0 [Step.fwd 0] = 1 := by
      unfold wilsonLoop
      simp [loopProd_cons, stepFactor]
    have hne : (-1 : ℂ) ≠ 1 := by norm_num
    exact fun h => hne (hw.symm.trans (h.trans hw0))

/-- Kill: the untraced plaquette is not gauge invariant in a
nonabelian group — conjugation really moves it — even though every
represented trace of the plaquette loop is invariant. Trace
invariance does not lift to the product. -/
theorem exists_plaquette_not_invariant_but_trace_invariant :
    ∃ (σ : Fin 4 → Equiv.Perm (Fin 2))
      (g : Fin 2 → Equiv.Perm (Fin 3))
      (U : Config (Fin 2) (Equiv.Perm (Fin 3))) (x : Fin 2)
      (μ ν : Fin 4),
      (∀ μ ν x, σ μ (σ ν x) = σ ν (σ μ x)) ∧
        plaquette σ (gaugeAction σ g U) x μ ν ≠ plaquette σ U x μ ν ∧
        ∀ (d : ℕ) (ρ : Equiv.Perm (Fin 3)
            →* ↥(Matrix.unitaryGroup (Fin d) ℂ)),
          wilsonLoop σ ρ (gaugeAction σ g U) x (plaquetteSteps μ ν)
            = wilsonLoop σ ρ U x (plaquetteSteps μ ν) := by
  refine ⟨fun _ => Equiv.swap 0 1, fun _ => Equiv.swap 0 2,
    fun ℓ => if ℓ = (0, 0) then Equiv.swap 0 1 else 1, 0, 0, 1,
    fun μ ν x => rfl, ?_, ?_⟩
  · have hp : plaquette (fun _ => Equiv.swap (0 : Fin 2) 1)
        (fun ℓ => if ℓ = ((0 : Fin 2), (0 : Fin 4))
          then Equiv.swap (0 : Fin 3) 1 else 1) 0 0 1
        = Equiv.swap (0 : Fin 3) 1 := by
      simp [plaquette]
    have hconj := plaquette_gauge (fun _ => Equiv.swap (0 : Fin 2) 1)
      (fun μ ν x => rfl) (fun _ => Equiv.swap (0 : Fin 3) 2)
      (fun ℓ => if ℓ = ((0 : Fin 2), (0 : Fin 4))
        then Equiv.swap (0 : Fin 3) 1 else 1) 0 0 1
    have hne : Equiv.swap (0 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1
          * (Equiv.swap (0 : Fin 3) 2)⁻¹
        ≠ Equiv.swap (0 : Fin 3) 1 := by
      intro hcon
      have h0 := congrFun (congrArg DFunLike.coe hcon) 0
      revert h0
      decide
    exact fun h => hne ((congrArg
      (fun p => Equiv.swap (0 : Fin 3) 2 * p
        * (Equiv.swap (0 : Fin 3) 2)⁻¹) hp).symm.trans
      (hconj.symm.trans (h.trans hp)))
  · intro d ρ
    exact wilsonLoop_gauge_invariant _ ρ _ _ 0 _
      (loopEnd_plaquetteSteps _ (fun μ ν x => rfl) 0 0 1)

/-- Kill: gauge equivalence does not imply equality of
configurations; an orbit can have more than one point. -/
theorem exists_gaugeEquivalent_ne :
    ∃ (σ : Fin 4 → Equiv.Perm (Fin 2))
      (U V : Config (Fin 2) (Equiv.Perm (Fin 3))),
      GaugeFiniteEquivalent σ U V ∧ U ≠ V := by
  refine ⟨fun _ => Equiv.swap 0 1, fun _ => 1,
    gaugeAction (fun _ => Equiv.swap 0 1)
      (fun x => if x = 0 then 1 else Equiv.swap 0 1) (fun _ => 1),
    ⟨_, rfl⟩, ?_⟩
  intro h
  have h0 := congrFun h (0, 0)
  simp only [gaugeAction_apply] at h0
  have h1 : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 := by
    intro hcon
    have h2 := congrFun (congrArg DFunLike.coe hcon) 0
    revert h2
    decide
  exact h1 (by simpa using h0)

/-- Kill: a constant (global) gauge transformation can move a link;
global conjugation is not automatically trivial. -/
theorem exists_constant_gauge_moves_link :
    ∃ (σ : Fin 4 → Equiv.Perm (Fin 2)) (c : Equiv.Perm (Fin 3))
      (U : Config (Fin 2) (Equiv.Perm (Fin 3))) (x : Fin 2)
      (μ : Fin 4),
      gaugeAction σ (fun _ => c) U (x, μ) ≠ U (x, μ) := by
  refine ⟨fun _ => Equiv.swap 0 1, Equiv.swap 0 2,
    fun ℓ => if ℓ = (0, 0) then Equiv.swap 0 1 else 1, 0, 0, ?_⟩
  show gaugeAction (fun _ => Equiv.swap 0 1) (fun _ => Equiv.swap 0 2)
      (fun ℓ => if ℓ = ((0 : Fin 2), (0 : Fin 4))
        then Equiv.swap 0 1 else 1) (0, 0)
      ≠ (fun ℓ => if ℓ = ((0 : Fin 2), (0 : Fin 4))
        then Equiv.swap 0 1 else 1) (0, 0)
  simp only [gaugeAction_apply]
  show Equiv.swap 0 2 * Equiv.swap 0 1 * (Equiv.swap 0 2)⁻¹
      ≠ Equiv.swap 0 1
  intro hcon
  have h0 := congrFun (congrArg DFunLike.coe hcon) 0
  revert h0
  decide

/-- Kill: the matter field itself is not gauge invariant, even
though its hopping term is. -/
theorem exists_matter_not_invariant_hopping_invariant :
    ∃ (σ : Fin 4 → Equiv.Perm (Fin 2))
      (g φ : Fin 2 → Equiv.Perm (Fin 3))
      (U : Config (Fin 2) (Equiv.Perm (Fin 3))) (x : Fin 2)
      (μ : Fin 4),
      matterGaugeFinite g φ x ≠ φ x ∧
        hoppingFinite σ (gaugeAction σ g U) (matterGaugeFinite g φ)
            x μ
          = hoppingFinite σ U φ x μ := by
  refine ⟨fun _ => Equiv.swap 0 1, fun _ => Equiv.swap 0 1,
    fun _ => 1, fun _ => 1, 0, 0, ?_,
    hoppingFinite_gauge_invariant (fun _ => Equiv.swap 0 1)
      (fun _ => Equiv.swap 0 1) (fun _ => 1) (fun _ => 1) 0 0⟩
  show matterGaugeFinite (fun _ => Equiv.swap 0 1)
      (fun _ => (1 : Equiv.Perm (Fin 3))) 0 ≠ 1
  simp only [matterGaugeFinite, mul_one]
  intro hcon
  have h0 := congrFun (congrArg DFunLike.coe hcon) 0
  revert h0
  decide

/-- Kill: the covariant derivative is covariant, not invariant —
the gauge factor at the base site really appears. -/
theorem exists_covDeriv_not_invariant :
    ∃ (σ : Fin 4 → Equiv.Perm (Fin 2))
      (g φ : Fin 2 → Equiv.Perm (Fin 3))
      (U : Config (Fin 2) (Equiv.Perm (Fin 3))) (x : Fin 2)
      (μ : Fin 4),
      covDerivFinite σ (gaugeAction σ g U) (matterGaugeFinite g φ)
          x μ
        ≠ covDerivFinite σ U φ x μ ∧
      covDerivFinite σ (gaugeAction σ g U) (matterGaugeFinite g φ)
          x μ
        = g x * covDerivFinite σ U φ x μ := by
  have hcov := covDerivFinite_gauge (fun _ => Equiv.swap (0 : Fin 2) 1)
    (fun _ => Equiv.swap (0 : Fin 3) 1)
    (fun _ => (1 : Equiv.Perm (Fin 3)))
    (fun _ => (1 : Equiv.Perm (Fin 3))) 0 0
  refine ⟨fun _ => Equiv.swap 0 1, fun _ => Equiv.swap 0 1,
    fun _ => 1, fun _ => 1, 0, 0, ?_, hcov⟩
  have hne : Equiv.swap (0 : Fin 3) 1
        * covDerivFinite (fun _ => Equiv.swap (0 : Fin 2) 1)
          (fun _ => (1 : Equiv.Perm (Fin 3)))
          (fun _ => (1 : Equiv.Perm (Fin 3))) 0 0
      ≠ covDerivFinite (fun _ => Equiv.swap (0 : Fin 2) 1)
          (fun _ => (1 : Equiv.Perm (Fin 3)))
          (fun _ => (1 : Equiv.Perm (Fin 3))) 0 0 := by
    simp only [covDerivFinite, mul_one]
    intro hcon
    have h0 := congrFun (congrArg DFunLike.coe hcon) 0
    revert h0
    decide
  exact fun h => hne (hcov.symm.trans h)

/-- Kill: the loop product does not determine the path — a backtrack
changes the path and not the product. -/
theorem exists_backtrack_path_ne_same_loopProd :
    ∃ (σ : Fin 4 → Equiv.Perm (Fin 2))
      (U : Config (Fin 2) (Equiv.Perm (Fin 3))) (s : Fin 2)
      (l₁ l₂ : List Step),
      l₁ ≠ l₂ ∧ loopProd σ U s l₁ = loopProd σ U s l₂ := by
  refine ⟨fun _ => Equiv.swap 0 1, fun _ => 1, 0, [],
    [Step.fwd 0, Step.bwd 0], by simp, ?_⟩
  exact (loopProdFinite_backtrack_fwd_bwd (fun _ => Equiv.swap 0 1)
    (fun _ => (1 : Equiv.Perm (Fin 3))) 0 0).symm

/-- Kill: gauge invariance of an observable does not imply
constancy — the Circle plaquette density is invariant and takes
both values `0` and `2`. -/
theorem exists_gaugeInvariant_observable_not_constant :
    ∃ (σ : Fin 4 → Equiv.Perm (Fin 2))
      (F : Config (Fin 2) Circle → ℝ),
      GaugeFiniteInvariant σ F ∧
        ∃ U V : Config (Fin 2) Circle, F U ≠ F V := by
  have hmem : (-1 : ℂ) ∈ Submonoid.unitSphere ℂ := by
    simp [Submonoid.unitSphere]
  set z₀ : Circle := ⟨-1, hmem⟩ with hz₀
  refine ⟨fun _ => Equiv.swap 0 1,
    fun U => plaquetteDensity (fun _ => Equiv.swap 0 1) circleRep
      U 0 0 1,
    plaquetteDensity_gaugeFiniteInvariant (fun _ => Equiv.swap 0 1)
      circleRep (fun μ ν x => rfl) 0 0 1,
    fun _ => 1,
    fun ℓ => if ℓ = (0, 0) then z₀ else 1, ?_⟩
  have htriv : plaquetteDensity (fun _ => Equiv.swap 0 1) circleRep
      (fun _ => (1 : Circle)) 0 0 1 = 0 :=
    plaquetteDensity_one (fun _ => Equiv.swap (0 : Fin 2) 1)
      circleRep (by norm_num) 0 0 1
  have hp : plaquette (fun _ => Equiv.swap 0 1)
      (fun ℓ => if ℓ = ((0 : Fin 2), (0 : Fin 4)) then z₀ else 1)
      0 0 1 = z₀ := by
    simp [plaquette]
  have hval : plaquetteDensity (fun _ => Equiv.swap 0 1) circleRep
      (fun ℓ => if ℓ = ((0 : Fin 2), (0 : Fin 4)) then z₀ else 1)
      0 0 1 = 2 := by
    unfold plaquetteDensity
    rw [hp]
    simp [repMatrix, circleRep, Matrix.trace, z₀]
    norm_num
  show plaquetteDensity (fun _ => Equiv.swap 0 1) circleRep
        (fun _ => (1 : Circle)) 0 0 1
      ≠ plaquetteDensity (fun _ => Equiv.swap 0 1) circleRep
        (fun ℓ => if ℓ = (0, 0) then z₀ else 1) 0 0 1
  have hne : (0 : ℝ) ≠ 2 := by norm_num
  exact fun h => hne (htriv.symm.trans (h.trans hval))

/-- FRONTIER ceiling for this seat: continuum Yang–Mills, the
continuum limit, and the mass gap are FRONTIER and unclaimed;
nothing in this file moves a dial. NO CLAIM, dials 1/4. -/
def GaugeFiniteSeatCeiling : Prop := True

end ThetLogos
