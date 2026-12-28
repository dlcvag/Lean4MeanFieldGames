/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Clarkson's second inequality and uniform convexity of `Lᵖ`
-/

open MeasureTheory
open scoped ENNReal

namespace AnalysisBase.Lp

/-- **Clarkson's second inequality**, for `1 < p ≤ 2`, in the form given by Brezis. The exponent
`p / (p - 1)` is the conjugate of `p`. -/
theorem clarkson_second {α : Type*} {_ : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp2 : p ≤ 2) (F G : Lp ℝ p μ) :
    ‖(1 / 2 : ℝ) • (F + G)‖ ^ (p.toReal / (p.toReal - 1)) +
        ‖(1 / 2 : ℝ) • (F - G)‖ ^ (p.toReal / (p.toReal - 1)) ≤
      ((1 / 2) * ‖F‖ ^ p.toReal + (1 / 2) * ‖G‖ ^ p.toReal) ^ (1 / (p.toReal - 1)) := by
  sorry

/-- `Lᵖ` is uniformly convex for `1 < p < ∞`. -/
theorem uniformConvexSpace_lp {α : Type*} {_ : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) : UniformConvexSpace (Lp ℝ p μ) := by
  sorry

end AnalysisBase.Lp
