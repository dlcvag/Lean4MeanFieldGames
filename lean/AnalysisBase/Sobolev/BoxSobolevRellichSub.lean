/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.BoxSobolevEmbedding
import AnalysisBase.Sobolev.BoxSobolevRellich
import AnalysisBase.Lp.IntermediateConvergence

/-!
# Rellich's theorem below the critical exponent, for `W^{1,r}` of a box

A bounded sequence in `W^{1,r}(Ω)`, `Ω ⊆ ℝ^N` a box, has a subsequence whose functions converge in
`L^q(Ω)` for every `1 ≤ q < ∞` with `q < N r / (N - r)` if `r < N` (every finite `q` if `r ≥ N`).
This is the compactness used in `u:localized-compactness` of the paper (there `q = p < rN/(N-r)`).

The proof: `boxW1p_rellich` gives a subsequence converging in `L^r(Ω)`; the Sobolev embedding
(`boxW1p_embedding`) bounds the sequence and its limit in `L^{q₂}(Ω)`, `q < q₂`; and convergence in
`L^r` with a bound in `L^{q₂}` give convergence in every intermediate `L^q`
(`AnalysisBase.Lp.tendsto_eLpNorm_of_tendsto_eLpNorm_of_le`). The limit lies in `L^{q₂}` by Fatou.

* `tendsto_eLpNorm_of_tendsto_rellich`: the interpolation step, for a sequence already converging
  in `L^r`.
* `boxW1p_rellich_sub`: the compactness statement below the critical exponent.
* `tendsto_eLpNorm_value_of_weak`: identification of the weak limit, strong convergence in `L^q`
  of the whole sequence.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev.BoxSobolev

noncomputable section

set_option linter.unusedSectionVars false

variable {n : ℕ} {a b : Fin (n + 1) → ℝ}

/-- Convergence in `L^r` passes to every smaller exponent on a finite measure space. -/
theorem tendsto_eLpNorm_of_le_exponent {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {r q : ℝ≥0∞} (hr_top : r ≠ ⊤) (hq1 : 1 ≤ q) (hqr : q ≤ r)
    {w : ℕ → α → ℝ} (hw : ∀ k, AEStronglyMeasurable (w k) μ)
    (h : Tendsto (fun k => eLpNorm (w k) r μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (w k) q μ) atTop (𝓝 0) := by
  have hq_top : q ≠ ⊤ := ne_top_of_le_ne_top hr_top hqr
  have hexp : 0 ≤ 1 / q.toReal - 1 / r.toReal := by
    have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq1).ne' hq_top
    have : q.toReal ≤ r.toReal := ENNReal.toReal_mono hr_top hqr
    exact sub_nonneg.2 (one_div_le_one_div_of_le hq0 this)
  have hfin : μ Set.univ ^ (1 / q.toReal - 1 / r.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top μ _)
  have hlim : Tendsto (fun k => eLpNorm (w k) r μ * μ Set.univ ^ (1 / q.toReal - 1 / r.toReal))
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const h (Or.inr hfin)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    (fun k => eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqr (hw k))

/-- **The interpolation step.** Let `1 ≤ r ≤ q < q₂`, `uₖ` bounded in `W^{1,r}(Ω)` with
`‖value uₖ‖_{L^{q₂}} ≤ C ‖uₖ‖` (the Sobolev embedding) and `value uₖ → f` in `L^r(Ω)`. Then
`f ∈ L^{q₂}(Ω)` and `value uₖ → f` in `L^q(Ω)`. -/
theorem tendsto_eLpNorm_of_tendsto_rellich {r q q₂ : ℝ≥0∞} [Fact (1 ≤ r)] (hrq : r ≤ q)
    (hqq₂ : q < q₂) {C M : ℝ}
    (hE : ∀ u : BoxW1p a b r, eLpNorm (⇑(value u)) q₂ (boxMeasure a b) ≤
      ENNReal.ofReal C * ENNReal.ofReal ‖u‖)
    {u : ℕ → BoxW1p a b r} (hM : ∀ k, ‖u k‖ ≤ M) {f : Lp ℝ r (boxMeasure a b)}
    (hconv : Tendsto (fun k => value (u k)) atTop (𝓝 f)) :
    MemLp (⇑f) q₂ (boxMeasure a b) ∧
      Tendsto (fun k => eLpNorm (⇑(value (u k)) - ⇑f) q (boxMeasure a b)) atTop (𝓝 0) := by
  have hr1 : 1 ≤ r := Fact.out
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hbound : ∀ k, eLpNorm (⇑(value (u k))) q₂ (boxMeasure a b) ≤
      ENNReal.ofReal C * ENNReal.ofReal M := fun k =>
    (hE (u k)).trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hM k)))
  have hCM : ENNReal.ofReal C * ENNReal.ofReal M ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hrconv : Tendsto (fun k => eLpNorm (⇑(value (u k)) - ⇑f) r (boxMeasure a b)) atTop
      (𝓝 0) := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hconv
  -- an almost everywhere convergent subsequence, and Fatou for the limit
  have hmeas : TendstoInMeasure (boxMeasure a b) (fun k => ⇑(value (u k))) atTop ⇑f :=
    tendstoInMeasure_of_tendsto_eLpNorm hr0 hrconv
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  have hfatou : eLpNorm (⇑f) q₂ (boxMeasure a b) ≤
      ENNReal.ofReal C * ENNReal.ofReal M := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun i => ⇑(value (u (ns i))))
      (fun i => Lp.aestronglyMeasurable _) ⇑f (Lp.aestronglyMeasurable f) hae).trans ?_
    exact liminf_le_of_frequently_le' (Frequently.of_forall fun i => hbound (ns i))
  have hfmem : MemLp (⇑f) q₂ (boxMeasure a b) :=
    lt_of_le_of_lt hfatou hCM.lt_top
  refine ⟨hfmem, ?_⟩
  exact AnalysisBase.Lp.tendsto_eLpNorm_of_tendsto_eLpNorm_of_le (p := r) (q := q) (r := q₂)
    hr1 hrq hqq₂ hCM hrconv hbound hfatou

/-- The exponent `q₂ > q` for the embedding: the critical exponent if `r < N`, and `q + 1`
if `r ≥ N`. -/
theorem exists_embedding_above (hlt : ∀ i, a i < b i) {r q : ℝ≥0∞} [Fact (1 ≤ r)]
    (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤)
    (hcrit : r < ((n + 1 : ℕ) : ℝ≥0∞) →
      q < ((n + 1 : ℕ) : ℝ≥0∞) * r / (((n + 1 : ℕ) : ℝ≥0∞) - r)) :
    ∃ q₂ : ℝ≥0∞, q < q₂ ∧ q₂ ≠ ⊤ ∧ ∃ C : ℝ, 0 < C ∧ ∀ u : BoxW1p a b r,
      eLpNorm (⇑(value u)) q₂ (boxMeasure a b) ≤ ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
  by_cases hr : r < ((n + 1 : ℕ) : ℝ≥0∞)
  · have hlt' := hcrit hr
    have hq₂top : ((n + 1 : ℕ) : ℝ≥0∞) * r / (((n + 1 : ℕ) : ℝ≥0∞) - r) ≠ ⊤ := by
      refine (ENNReal.div_lt_top (ENNReal.mul_ne_top (by simp) (hr.trans (by simp)).ne)
        (tsub_pos_of_lt hr).ne').ne
    obtain ⟨C, hC, hu⟩ := boxW1p_embedding (a := a) (b := b) hlt (r := r)
      (q := ((n + 1 : ℕ) : ℝ≥0∞) * r / (((n + 1 : ℕ) : ℝ≥0∞) - r)) (hq1.trans hlt'.le) hq₂top
      (fun _ => le_rfl)
    exact ⟨_, hlt', hq₂top, C, hC, fun u => (hu u).2⟩
  · have hq₂ : q < q + 1 := ENNReal.lt_add_right hq_top one_ne_zero
    obtain ⟨C, hC, hu⟩ := boxW1p_embedding (a := a) (b := b) hlt (r := r) (q := q + 1)
      (hq1.trans hq₂.le) (by simpa using hq_top) (fun h => absurd h hr)
    exact ⟨q + 1, hq₂, by simpa using hq_top, C, hC, fun u => (hu u).2⟩

/-- **Rellich's theorem for `W^{1,r}(Ω)` below the critical exponent.** Let `1 ≤ r < ∞`,
`1 ≤ q < ∞`, and `q < N r / (N - r)` if `r < N`. A bounded sequence in `W^{1,r}(Ω)` has a
subsequence whose functions converge in `L^q(Ω)` to a function `F ∈ L^q(Ω)`. -/
theorem boxW1p_rellich_sub (hlt : ∀ i, a i < b i) {r q : ℝ≥0∞} [Fact (1 ≤ r)] (hr_top : r ≠ ⊤)
    (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤)
    (hcrit : r < ((n + 1 : ℕ) : ℝ≥0∞) →
      q < ((n + 1 : ℕ) : ℝ≥0∞) * r / (((n + 1 : ℕ) : ℝ≥0∞) - r))
    {u : ℕ → BoxW1p a b r} (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (F : (Fin (n + 1) → ℝ) → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp F q (boxMeasure a b) ∧
      Tendsto (fun k => eLpNorm (⇑(value (u (φ k))) - F) q (boxMeasure a b)) atTop (𝓝 0) := by
  obtain ⟨f, φ, hφ, hf⟩ := boxW1p_rellich hlt hr_top hu
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hu
  have hrconv : Tendsto (fun k => eLpNorm (⇑(value (u (φ k))) - ⇑f) r (boxMeasure a b))
      atTop (𝓝 0) := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hf
  refine ⟨⇑f, φ, hφ, ?_, ?_⟩
  · rcases le_total r q with hrq | hqr
    · obtain ⟨q₂, hqq₂, -, C, hC, hE⟩ := exists_embedding_above (a := a) (b := b) hlt (r := r)
        hq1 hq_top hcrit
      exact (tendsto_eLpNorm_of_tendsto_rellich hrq hqq₂ hE
        (fun k => hM _ ⟨φ k, rfl⟩) hf).1.mono_exponent hqq₂.le
    · exact (Lp.memLp f).mono_exponent hqr
  · rcases le_total r q with hrq | hqr
    · obtain ⟨q₂, hqq₂, -, C, hC, hE⟩ := exists_embedding_above (a := a) (b := b) hlt (r := r)
        hq1 hq_top hcrit
      exact (tendsto_eLpNorm_of_tendsto_rellich hrq hqq₂ hE
        (fun k => hM _ ⟨φ k, rfl⟩) hf).2
    · exact tendsto_eLpNorm_of_le_exponent hr_top hq1 hqr
        (fun k => (Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable f)) hrconv

/-- **Identification of the weak limit, below the critical exponent.** If a bounded sequence
converges weakly in `W^{1,r}(Ω)` to `v`, `1 < r < ∞`, then its functions converge to `value v` in
`L^q(Ω)` (the whole sequence), for `q` as in `boxW1p_rellich_sub`. -/
theorem tendsto_eLpNorm_value_of_weak (hlt : ∀ i, a i < b i) {r q : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr_top : r ≠ ⊤) (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤)
    (hcrit : r < ((n + 1 : ℕ) : ℝ≥0∞) →
      q < ((n + 1 : ℕ) : ℝ≥0∞) * r / (((n + 1 : ℕ) : ℝ≥0∞) - r))
    {u : ℕ → BoxW1p a b r} {v : BoxW1p a b r} (hu : Bornology.IsBounded (Set.range u))
    (hweak : ∀ F : StrongDual ℝ (BoxW1p a b r), Tendsto (fun k => F (u k)) atTop (𝓝 (F v))) :
    Tendsto (fun k => eLpNorm (⇑(value (u k)) - ⇑(value v)) q (boxMeasure a b)) atTop (𝓝 0) := by
  have hf := tendsto_value_of_weak hlt hr_top hu hweak
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hu
  have hrconv : Tendsto (fun k => eLpNorm (⇑(value (u k)) - ⇑(value v)) r (boxMeasure a b))
      atTop (𝓝 0) := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hf
  rcases le_total r q with hrq | hqr
  · obtain ⟨q₂, hqq₂, -, C, hC, hE⟩ := exists_embedding_above (a := a) (b := b) hlt (r := r)
      hq1 hq_top hcrit
    exact (tendsto_eLpNorm_of_tendsto_rellich hrq hqq₂ hE
      (fun k => hM _ ⟨k, rfl⟩) hf).2
  · exact tendsto_eLpNorm_of_le_exponent hr_top hq1 hqr
      (fun k => (Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)) hrconv

end

end AnalysisBase.Sobolev.BoxSobolev
