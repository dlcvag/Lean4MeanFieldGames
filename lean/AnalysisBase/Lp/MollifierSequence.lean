/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The standard mollifier sequence

The one definition of the standard mollifier sequence of radius `1 / (n + 1)` on a
finite-dimensional real normed space `E` with an additive Haar measure `μ`, with its four
properties: smoothness, support in `closedBall 0 (1 / (n + 1))`, integral `1`, and nonnegativity.
Everything that mollifies by this sequence uses these definitions.

* `AnalysisBase.Lp.mollifierBump E n`: the bump with inner radius `1 / (2 (n + 1))` and outer
  radius `1 / (n + 1)`.
* `AnalysisBase.Lp.mollifier E μ n`: the normalized bump `(mollifierBump E n).normed μ`.
* `AnalysisBase.Lp.mollifier_props`: smoothness, support, integral and sign.
-/

open Set Function Metric MeasureTheory MeasureTheory.Measure

namespace AnalysisBase.Lp

noncomputable section

/-- The standard mollifier bump of outer radius `1 / (n + 1)`. -/
def mollifierBump (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) : ContDiffBump (0 : E) where
  rIn := 1 / (2 * ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ (by positivity) hn]
    linarith

/-- The mollifier: the normalised standard bump. -/
def mollifier (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (n : ℕ) : E → ℝ :=
  (mollifierBump E n).normed μ

/-- Smoothness, support, normalisation and positivity of the mollifiers. -/
theorem mollifier_props (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] :
    (∀ n, ContDiff ℝ (⊤ : ℕ∞) (mollifier E μ n)) ∧
    (∀ n, tsupport (mollifier E μ n) ⊆ Metric.closedBall (0 : E) (1 / ((n : ℝ) + 1))) ∧
    (∀ n, ∫ x, mollifier E μ n x ∂μ = 1) ∧
    (∀ n x, 0 ≤ mollifier E μ n x) := by
  refine ⟨fun n => (mollifierBump E n).contDiff_normed, fun n => ?_,
    fun n => (mollifierBump E n).integral_normed, fun n => (mollifierBump E n).nonneg_normed⟩
  rw [tsupport, mollifier, (mollifierBump E n).support_normed_eq]
  exact closure_ball_subset_closedBall

end

end AnalysisBase.Lp
