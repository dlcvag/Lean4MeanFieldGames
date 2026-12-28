/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Clarkson's first inequality and uniform convexity of `Lᵖ` for `p ≥ 2`
-/

open MeasureTheory
open scoped ENNReal

namespace AnalysisBase.Lp

/-- **Clarkson's first inequality** in `Lᵖ`, for `2 ≤ p < ∞`. -/
theorem norm_add_rpow_add_norm_sub_rpow_le {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : (2 : ℝ≥0∞) ≤ p) (hp_top : p ≠ ∞)
    (F G : Lp ℝ p μ) :
    ‖F + G‖ ^ p.toReal + ‖F - G‖ ^ p.toReal
      ≤ (2 : ℝ) ^ (p.toReal - 1) * (‖F‖ ^ p.toReal + ‖G‖ ^ p.toReal) := by
  sorry

/-- `Lᵖ` is uniformly convex for `2 ≤ p < ∞`. -/
theorem uniformConvexSpace_of_two_le {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : (2 : ℝ≥0∞) ≤ p) (hp_top : p ≠ ∞) :
    UniformConvexSpace (Lp ℝ p μ) := by
  sorry

end AnalysisBase.Lp
