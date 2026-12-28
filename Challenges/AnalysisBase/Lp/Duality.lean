/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: the dual of `Lᵖ` on a finite measure space
-/

open MeasureTheory
open scoped ENNReal

namespace AnalysisBase.Lp

/-- **Riesz representation for `Lᵖ`** on a finite measure space, for `1 < p < ∞`: every continuous
linear functional is integration against a function in the conjugate space, with the same norm. -/
theorem exists_representer_of_finiteMeasure {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    [IsFiniteMeasure μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (hp : 1 < p) (hp_top : p ≠ ∞) (φ : Lp ℝ p μ →L[ℝ] ℝ) :
    ∃ g : Lp ℝ q μ, ‖g‖ = ‖φ‖ ∧ ∀ f : Lp ℝ p μ, φ f = ∫ x, g x * f x ∂μ := by
  sorry

end AnalysisBase.Lp
