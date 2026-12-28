/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Weak `Lᵖ` Spaces, Layer-Cake Norm Identity, and Marcinkiewicz Interpolation

Independent challenge statements for `AnalysisBase.Lp.Marcinkiewicz`.
-/

open MeasureTheory Metric Set Filter Bornology
open scoped ENNReal NNReal Topology

namespace AnalysisBase.Lp

/-- **Chebyshev's inequality and embedding of `Lᵖ` into weak `Lᵖ`**
(Folland, Proposition 6.24 and p. 199). -/
theorem lp_subset_weak_lp {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace F] [ContinuousENorm F]
    {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp_top : p ≠ ∞) {f : α → F} (hf : MemLp f p μ) :
    (∀ t : ℝ≥0∞, t ^ p.toReal * μ {x | t < ‖f x‖ₑ} ≤ eLpNorm f p μ ^ p.toReal) ∧
      (⨆ t : ℝ≥0∞, t * μ {x | t < ‖f x‖ₑ} ^ (1 / p.toReal)) ≤ eLpNorm f p μ ∧
      (⨆ t : ℝ≥0∞, t * μ {x | t < ‖f x‖ₑ} ^ (1 / p.toReal)) < ∞ := by
  sorry

/-- **Layer-cake representation of the `Lᵖ` norm**
(Folland, Proposition 6.24(b), p. 198). -/
theorem lp_norm_distribution_function {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] {p : ℝ} (hp : 0 < p) {f : α → F}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p =
      ENNReal.ofReal p *
        ∫⁻ t in Ioi (0 : ℝ), μ {x | t < ‖f x‖} * ENNReal.ofReal (t ^ (p - 1)) := by
  sorry

/-- **Diagonal Marcinkiewicz interpolation theorem**
(Folland, Theorem 6.28, pp. 203–205). -/
theorem marcinkiewicz_interpolation {α β : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    [NormedAddCommGroup β]
    {p₀ p p₁ : ℝ} (hp₀_one : 1 ≤ p₀) (hpp₀ : p₀ < p) (hpp₁ : p < p₁)
    {A₀ A₁ : ℝ} (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    {T : (α → ℝ) → (α → β)}
    (hT_sub : ∀ ⦃fL fH : α → ℝ⦄,
      MemLp fL (ENNReal.ofReal p₁) μ → MemLp fH (ENNReal.ofReal p₀) μ →
      ∀ᵐ x ∂μ, ‖T (fL + fH) x‖ ≤ ‖T fL x‖ + ‖T fH x‖)
    (hT₀ : ∀ ⦃g : α → ℝ⦄, MemLp g (ENNReal.ofReal p₀) μ →
      AEStronglyMeasurable (T g) μ ∧
      (⨆ t : ℝ≥0∞, t * μ {x | t < ‖T g x‖ₑ} ^ (1 / p₀)) ≤
        ENNReal.ofReal A₀ * eLpNorm g (ENNReal.ofReal p₀) μ)
    (hT₁ : ∀ ⦃g : α → ℝ⦄, MemLp g (ENNReal.ofReal p₁) μ →
      AEStronglyMeasurable (T g) μ ∧
      (⨆ t : ℝ≥0∞, t * μ {x | t < ‖T g x‖ₑ} ^ (1 / p₁)) ≤
        ENNReal.ofReal A₁ * eLpNorm g (ENNReal.ofReal p₁) μ)
    {f : α → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ)
    (hTf_meas : AEStronglyMeasurable (T f) μ) :
    MemLp (T f) (ENNReal.ofReal p) μ ∧
      eLpNorm (T f) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal
            (((2 : ℝ) ^ p * p * (A₀ ^ p₀ / (p - p₀) + A₁ ^ p₁ / (p₁ - p))) ^ (1 / p)) *
          eLpNorm f (ENNReal.ofReal p) μ := by
  sorry

end AnalysisBase.Lp
