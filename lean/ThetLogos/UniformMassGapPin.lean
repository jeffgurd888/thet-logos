import Mathlib.Tactic
import ThetLogos.ContinuumGaugeGroupPin

/-!
# UniformMassGapPin — one gap, every seat

Ledger 291 census (ruler) 17,386/921. NO CLAIM, dials 1/4,
moved 0. Plain logical name for the final concept: a family of
spectra `S i` (one per seat: truncation, volume, coupling, …)
has a *uniform mass gap* `Δ` when `Δ > 0` and every spectral
value at every seat is either the vacuum value `0` or at least
`Δ` — one constant, no seat excepted. This pin prices that
seat exactly: no excitation lies in `(0, Δ)` at any seat; the
gap survives shrinking the constant, passing to subsets,
reindexing seats, unions (at the smaller gap) and positive
rescaling (gap scales with the spectrum); a single gapped
spectrum gives a constant family. Kills at same volume: gaps
at every seat separately do NOT give a uniform gap (shrinking
gaps `1/(n+1)`), a spectrum accumulating at `0` has no gap at
all, a uniform gap does not force a vacuum value to be present,
and translating a gapped spectrum down destroys the gap. No
Hamiltonian, spectrum, interacting bundle or continuum limit
is constructed; no gap for any actual theory is proved.
NOT continuum QFT, NOT Yang–Mills, NOT Clay.
-/
namespace ThetLogos

/-- A family of spectra has uniform mass gap `Δ`: `Δ > 0` and
every value at every seat is `0` (vacuum) or at least `Δ`. -/
def UniformMassGap {ι : Type*} (S : ι → Set ℝ) (Δ : ℝ) : Prop :=
  0 < Δ ∧ ∀ i e, e ∈ S i → e = 0 ∨ Δ ≤ e

/-- A family of spectra has some uniform mass gap. -/
def HasUniformMassGap {ι : Type*} (S : ι → Set ℝ) : Prop :=
  ∃ Δ, UniformMassGap S Δ

theorem uniformMassGap_pos {ι : Type*} {S : ι → Set ℝ}
    {Δ : ℝ} (h : UniformMassGap S Δ) : 0 < Δ :=
  h.1

theorem uniformMassGap_mem_eq_zero_or_ge {ι : Type*}
    {S : ι → Set ℝ} {Δ : ℝ} (h : UniformMassGap S Δ)
    (i : ι) {e : ℝ} (he : e ∈ S i) : e = 0 ∨ Δ ≤ e :=
  h.2 i e he

/-- The gap is empty of excitations: no spectral value at any
seat lies strictly between vacuum and `Δ`. -/
theorem uniformMassGap_no_mem_Ioo {ι : Type*} {S : ι → Set ℝ}
    {Δ : ℝ} (h : UniformMassGap S Δ) (i : ι) {e : ℝ}
    (he : e ∈ S i) : e ∉ Set.Ioo 0 Δ := by
  rintro ⟨h0, hΔ⟩
  rcases h.2 i e he with rfl | hge
  · exact lt_irrefl 0 h0
  · exact absurd hge (not_le.mpr hΔ)

/-- Every positive excitation, at every seat, costs at least
the one uniform constant. -/
theorem uniformMassGap_le_of_pos_mem {ι : Type*}
    {S : ι → Set ℝ} {Δ : ℝ} (h : UniformMassGap S Δ)
    (i : ι) {e : ℝ} (he : e ∈ S i) (hpos : 0 < e) : Δ ≤ e := by
  rcases h.2 i e he with rfl | hge
  · exact absurd hpos (lt_irrefl 0)
  · exact hge

/-- A smaller positive constant is still a uniform gap. -/
theorem uniformMassGap_mono {ι : Type*} {S : ι → Set ℝ}
    {Δ Δ' : ℝ} (h : UniformMassGap S Δ)
    (hΔ' : 0 < Δ') (hle : Δ' ≤ Δ) : UniformMassGap S Δ' :=
  ⟨hΔ', fun i e he =>
    (h.2 i e he).elim Or.inl (fun hge => Or.inr (hle.trans hge))⟩

/-- Shrinking every spectrum keeps the same uniform gap. -/
theorem uniformMassGap_subset {ι : Type*} {S T : ι → Set ℝ}
    {Δ : ℝ} (h : UniformMassGap S Δ)
    (hsub : ∀ i, T i ⊆ S i) : UniformMassGap T Δ :=
  ⟨h.1, fun i e he => h.2 i e (hsub i he)⟩

/-- Reindexing the seats keeps the same uniform gap: uniformity
is over whichever seats are actually visited. -/
theorem uniformMassGap_reindex {ι κ : Type*} {S : ι → Set ℝ}
    {Δ : ℝ} (h : UniformMassGap S Δ) (f : κ → ι) :
    UniformMassGap (fun k => S (f k)) Δ :=
  ⟨h.1, fun k e he => h.2 (f k) e he⟩

/-- One gapped spectrum, repeated at every seat, is uniform. -/
theorem uniformMassGap_const_family {ι : Type*} {A : Set ℝ}
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hA : ∀ e ∈ A, e = 0 ∨ Δ ≤ e) :
    UniformMassGap (fun _ : ι => A) Δ :=
  ⟨hΔ, fun _ e he => hA e he⟩

/-- The union of two uniformly gapped families is uniformly
gapped at the smaller of the two gaps. -/
theorem uniformMassGap_union {ι : Type*} {S T : ι → Set ℝ}
    {Δ Δ' : ℝ} (hS : UniformMassGap S Δ)
    (hT : UniformMassGap T Δ') :
    UniformMassGap (fun i => S i ∪ T i) (min Δ Δ') := by
  refine ⟨lt_min hS.1 hT.1, fun i e he => ?_⟩
  rcases he with he | he
  · exact (hS.2 i e he).elim Or.inl
      (fun hge => Or.inr ((min_le_left Δ Δ').trans hge))
  · exact (hT.2 i e he).elim Or.inl
      (fun hge => Or.inr ((min_le_right Δ Δ').trans hge))

/-- Positive rescaling of every spectrum rescales the gap by
the same factor: units cannot create or destroy uniformity. -/
theorem uniformMassGap_smul {ι : Type*} {S : ι → Set ℝ}
    {Δ c : ℝ} (h : UniformMassGap S Δ) (hc : 0 < c) :
    UniformMassGap (fun i => (c * ·) '' S i) (c * Δ) := by
  refine ⟨mul_pos hc h.1, fun i e he => ?_⟩
  obtain ⟨x, hx, rfl⟩ := he
  rcases h.2 i x hx with rfl | hge
  · exact Or.inl (mul_zero c)
  · exact Or.inr (mul_le_mul_of_nonneg_left hge hc.le)

/-- Kill, first half: every shrinking-gap seat separately has
a gap, namely its own `1/(n+1)`. -/
theorem shrinkingGap_each_seat_has_gap (n : ℕ) :
    HasUniformMassGap
      (fun _ : Unit => ({0, 1 / (n + 1 : ℝ)} : Set ℝ)) := by
  refine ⟨1 / (n + 1 : ℝ), by positivity, fun _ e he => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr le_rfl

/-- Kill, second half: seat-by-seat gaps do NOT give a uniform
gap. The family with gap `1/(n+1)` at seat `n` has no single
positive constant below every seat's excitation. Uniformity
is a real extra hypothesis, not bookkeeping. -/
theorem shrinkingGap_no_uniform_gap :
    ¬ HasUniformMassGap
      (fun n : ℕ => ({0, 1 / (n + 1 : ℝ)} : Set ℝ)) := by
  rintro ⟨Δ, hΔ, h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / Δ)
  have hlt : 1 / (n + 1 : ℝ) < Δ := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)]
    have h1 : (1 : ℝ) < Δ * (n + 1) := by
      have h2 : Δ * (1 / Δ) < Δ * (n + 1) := by
        apply mul_lt_mul_of_pos_left _ hΔ
        calc 1 / Δ < n := hn
          _ ≤ n + 1 := by
              have : (0 : ℝ) ≤ 1 := by norm_num
              linarith [Nat.cast_nonneg (α := ℝ) n]
      rwa [mul_one_div_cancel hΔ.ne'] at h2
    linarith
  have hmem : (1 / (n + 1 : ℝ))
      ∈ ({0, 1 / (n + 1 : ℝ)} : Set ℝ) := by simp
  rcases h n _ hmem with h0 | hge
  · have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    rw [h0] at this
    exact lt_irrefl 0 this
  · exact absurd hge (not_le.mpr hlt)

/-- Kill: a spectrum accumulating at the vacuum value has no
gap at all, uniform or otherwise. -/
theorem accumulatingSpectrum_no_gap :
    ¬ HasUniformMassGap
      (fun _ : Unit =>
        ({0} ∪ Set.range (fun n : ℕ => 1 / (n + 1 : ℝ))
          : Set ℝ)) := by
  rintro ⟨Δ, hΔ, h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / Δ)
  have hlt : 1 / (n + 1 : ℝ) < Δ := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)]
    have h1 : (1 : ℝ) < Δ * (n + 1) := by
      have h2 : Δ * (1 / Δ) < Δ * (n + 1) := by
        apply mul_lt_mul_of_pos_left _ hΔ
        calc 1 / Δ < n := hn
          _ ≤ n + 1 := by
              have : (0 : ℝ) ≤ 1 := by norm_num
              linarith [Nat.cast_nonneg (α := ℝ) n]
      rwa [mul_one_div_cancel hΔ.ne'] at h2
    linarith
  have hmem : (1 / (n + 1 : ℝ))
      ∈ ({0} ∪ Set.range (fun n : ℕ => 1 / (n + 1 : ℝ))
        : Set ℝ) :=
    Or.inr ⟨n, rfl⟩
  rcases h () _ hmem with h0 | hge
  · have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    rw [h0] at this
    exact lt_irrefl 0 this
  · exact absurd hge (not_le.mpr hlt)

/-- Kill: a uniform gap does not force a vacuum value to be
present. The constant spectrum `{1}` is uniformly gapped
and contains no `0` — vacuum existence is separate data. -/
theorem uniformMassGap_not_vacuum_present :
    UniformMassGap (fun _ : Unit => ({1} : Set ℝ)) 1
      ∧ (0 : ℝ) ∉ ({1} : Set ℝ) := by
  constructor
  · refine ⟨by norm_num, fun _ e he => ?_⟩
    simp only [Set.mem_singleton_iff] at he
    exact Or.inr (le_of_eq he.symm)
  · simp

/-- Kill: translating a gapped spectrum down destroys the
gap. `{-1, 0}` — the gapped `{0, 1}` shifted by `-1` — has
no uniform gap: where the vacuum sits is part of the data. -/
theorem translatedSpectrum_no_gap :
    ¬ HasUniformMassGap
      (fun _ : Unit => ({-1, 0} : Set ℝ)) := by
  rintro ⟨Δ, hΔ, h⟩
  have hmem : (-1 : ℝ) ∈ ({-1, 0} : Set ℝ) := by simp
  rcases h () _ hmem with h0 | hge
  · norm_num at h0
  · linarith

def UniformMassGapCeiling : Prop := True
end ThetLogos
