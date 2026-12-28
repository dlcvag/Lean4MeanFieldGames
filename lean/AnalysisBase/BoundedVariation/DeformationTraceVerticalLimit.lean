/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceVertical

/-!
# The vertical slice averages converge weakly to the trace along `α`

Temam and Strang, *Functions of bounded deformation* (1980), proof of Theorem 1.1, step (2): the
trace of `⟨α, u⟩` is defined by vertical slices for every transversal `α`. For `f` with
`TraceDataDir C α a f μ` and trace `g` along `α`, the vertical slice averages
`T_δ f(y) = ∫ f(a y + t, y) ρ_δ'(t) dt` converge to the trace read in the graph variable,
`ĝ(y) = g(y - a y • β)`, against every continuous test function with compact support
(`TraceDataDir.tendsto_integral_mul_sliceAvg`), by `TraceDataDir.abs_integral_mul_sub_le`: the
mass of `|μ|` on the strips tends to `0`, and so does the `L¹` modulus of translation of `g`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ} {C : ℝ≥0} {α : ℝ × E d} {a : E d → ℝ} {f : ℝ × E d → ℝ}
  {μ : SignedMeasure (ℝ × E d)}

/-- The mass of `|μ|` on the strips `{0 < s - a y ≤ δ}` tends to `0`. -/
theorem tendsto_variation_aboveStrip (ha : Continuous a) (μ : SignedMeasure (ℝ × E d)) :
    Tendsto (fun δ => μ.variation.real (aboveStrip a δ)) (𝓝[>] 0) (𝓝 0) := by
  have := isFiniteMeasure_variation_signed μ
  have h1 := tendsto_measure_strip μ.variation (d := fun p : ℝ × E d => p.1 - a p.2)
    (measurable_fst.sub (ha.measurable.comp measurable_snd))
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  simpa [Function.comp_def, Measure.real, aboveStrip] using h2

/-- **The vertical slice averages converge weakly to the trace.** For `ψ` continuous with compact
support, `∫ ψ T_δ f → ∫ ψ ĝ` as `δ → 0⁺`, where `ĝ` is the trace along `α` in the graph
variable. -/
theorem TraceDataDir.tendsto_integral_mul_sliceAvg (h : TraceDataDir C α a f μ) {g : E d → ℝ}
    (hg : IsDirTrace h g) {ψ : E d → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Tendsto (fun δ => ∫ y, ψ y * sliceAvg a f δ y) (𝓝[>] 0)
      (𝓝 (∫ y, ψ y * graphTrace a α g y)) := by
  have hw : 0 < α.1 - C * ‖α.2‖ := sub_pos.2 (transversal_norm_lt h.pos h.transversal)
  have ha := h.lipschitz.continuous
  obtain ⟨B, hB⟩ := hψ.norm.bounded_above_of_compact_support hψc.norm
  have hBψ : ∀ y, |ψ y| ≤ B := fun y => by simpa using hB y
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hBψ 0)
  set c₁ := traceConst / (α.1 - C * ‖α.2‖) with hc₁
  set c₂ := α.1 / (α.1 - C * ‖α.2‖) with hc₂
  have hc₁0 : 0 ≤ c₁ := div_nonneg traceConst_nonneg hw.le
  have hc₂0 : 0 ≤ c₂ := div_nonneg h.pos.le hw.le
  have hstrip := tendsto_variation_aboveStrip ha μ
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε₂ : 0 < ε / (2 * (B * c₂ + 1)) := by positivity
  obtain ⟨η, hη, hηN⟩ := Metric.eventually_nhds_iff.1
    (Metric.tendsto_nhds.1 (tendsto_translateNorm hg.1) _ hε₂)
  have hs : ∀ᶠ δ in 𝓝[>] (0 : ℝ), dist (μ.variation.real (aboveStrip a δ)) 0 <
      ε / (2 * (B * c₁ + 1)) :=
    Metric.tendsto_nhds.1 hstrip _ (by positivity)
  have hδη : Ioo 0 (η / (‖dirSlope α‖ + 1)) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
  filter_upwards [hs, hδη] with δ hδs hδI
  have hδ : 0 < δ := hδI.1
  have hm : ∀ t ∈ Icc (δ / 2) δ,
      translateNorm g (t • dirSlope α) ≤ ε / (2 * (B * c₂ + 1)) := by
    intro t ht
    have h1 : ‖t • dirSlope α‖ < η := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1])]
      calc t * ‖dirSlope α‖ ≤ δ * ‖dirSlope α‖ :=
            mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ ≤ δ * (‖dirSlope α‖ + 1) := by nlinarith
        _ < η / (‖dirSlope α‖ + 1) * (‖dirSlope α‖ + 1) :=
            mul_lt_mul_of_pos_right hδI.2 (by positivity)
        _ = η := div_mul_cancel₀ _ (by positivity)
    have h2 := hηN (y := t • dirSlope α) (by rwa [dist_zero_right])
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (translateNorm_nonneg _ _)] at h2
    exact h2.le
  have key := h.abs_integral_mul_sub_le hg hδ hψ hψc hBψ hm
  rw [Real.dist_eq]
  refine lt_of_le_of_lt key ?_
  rw [Real.dist_eq, sub_zero] at hδs
  set s := μ.variation.real (aboveStrip a δ) with hsdef
  have hs0 : 0 ≤ s := measureReal_nonneg
  have h1 := (lt_div_iff₀ (by positivity)).1 (lt_of_le_of_lt (le_abs_self s) hδs)
  set ε₂ := ε / (2 * (B * c₂ + 1)) with hε₂def
  have h2 : (B * c₂ + 1) * ε₂ = ε / 2 := by
    rw [hε₂def]; field_simp
  have hε₂0 : 0 ≤ ε₂ := hε₂.le
  have hBc₁ : 0 ≤ B * c₁ := mul_nonneg hB0 hc₁0
  have hBc₂ : 0 ≤ B * c₂ := mul_nonneg hB0 hc₂0
  nlinarith [mul_nonneg hBc₁ hs0, mul_nonneg hBc₂ hε₂0]

end

end AnalysisBase.BoundedVariation
