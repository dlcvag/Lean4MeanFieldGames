/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Minkowski's integral inequality
-/

open MeasureTheory
open scoped ENNReal

namespace AnalysisBase.Lp

/-- **Minkowski's integral inequality**, for jointly measurable functions valued in `[0, ∞]`. -/
theorem lintegral_Lp_lintegral_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν] {p : ℝ} (hp : 1 ≤ p)
    {F : α → β → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ x, (∫⁻ y, F x y ∂ν) ^ p ∂μ) ^ (1 / p) ≤
      ∫⁻ y, (∫⁻ x, F x y ^ p ∂μ) ^ (1 / p) ∂ν := by
  sorry

end AnalysisBase.Lp
