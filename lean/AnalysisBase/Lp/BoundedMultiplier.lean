/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Bounded multipliers in `Lᵖ` for an arbitrary measure

If `a n` are uniformly bounded, measurable multipliers converging almost everywhere to `b`, and
`g ∈ Lᵖ(μ)` with `1 ≤ p < ∞`, then `a n * g → b * g` in `Lᵖ(μ)`. The measure is arbitrary:
no finiteness or σ-finiteness is assumed.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnalysisBase.Lp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}

/-- Uniformly bounded multipliers converging almost everywhere to `b` converge in `Lᵖ` after
multiplication by a fixed `g ∈ Lᵖ(μ)`, for `1 ≤ p < ∞`. -/
theorem tendsto_eLpNorm_mul_sub_of_bounded
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {a : ℕ → α → ℝ} {b g : α → ℝ}
    {C : ℝ} (ha : ∀ n, AEStronglyMeasurable (a n) μ)
    (hb : AEStronglyMeasurable b μ) (hg : MemLp g p μ)
    (haC : ∀ n, ∀ᵐ x ∂μ, ‖a n x‖ ≤ C) (hbC : ∀ᵐ x ∂μ, ‖b x‖ ≤ C)
    (hab : ∀ᵐ x ∂μ, Tendsto (fun n => a n x) atTop (𝓝 (b x))) :
    Tendsto (fun n => eLpNorm (fun x => (a n x - b x) * g x) p μ) atTop (𝓝 0) := by
  have hbg : MemLp (fun x => b x * g x) p μ := by
    apply (hg.const_mul C).mono (hb.mul hg.aestronglyMeasurable)
    filter_upwards [hbC] with x hx
    simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs] at hx ⊢
    exact mul_le_mul_of_nonneg_right (hx.trans (le_abs_self C)) (abs_nonneg _)
  have hmeas := fun n => (ha n).mul hg.aestronglyMeasurable
  have hdom (n : ℕ) : ∀ᵐ x ∂μ, ‖a n x * g x‖ ≤ ‖C * g x‖ := by
    filter_upwards [haC n] with x hx
    simp only [norm_mul, Real.norm_eq_abs] at hx ⊢
    exact mul_le_mul_of_nonneg_right (hx.trans (le_abs_self C)) (abs_nonneg _)
  have hut : UnifTight (fun n x => a n x * g x) p μ := by
    intro ε hε
    obtain ⟨s, hsm, hs, h⟩ :=
      (unifTight_const (ι := ℕ) hp_top (hg.const_mul C)).exists_measurableSet_indicator hε.ne'
    refine ⟨s, hs.ne, fun n =>
      le_trans (eLpNorm_mono_ae ((hmeas n).indicator hsm.compl) ?_) (h n)⟩
    filter_upwards [hdom n] with x hx
    by_cases hxs : x ∈ s
    · simp [Set.indicator, hxs]
    · simpa [Set.indicator, hxs] using hx
  have h := tendsto_Lp_of_tendsto_ae hp hp_top
    hmeas hbg
    ((unifIntegrable_const hp hp_top (hg.const_mul C)).ae_mono hmeas (fun n => by
        filter_upwards [hdom n] with x hx
        simp only [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hx)) hut
    (by filter_upwards [hab] with x hx using hx.mul_const (g x))
  refine h.congr fun n => ?_
  congr 1
  ext x
  simp [sub_mul]

end AnalysisBase.Lp
