/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: `Lᵖ` duality and reflexivity on σ-finite measure spaces
-/

open MeasureTheory
open scoped ENNReal

namespace AnalysisBase.Lp

/-- **Riesz representation for `Lᵖ`** on a σ-finite measure space, for `1 ≤ p < ∞`: every continuous
linear functional is integration against a unique function in the conjugate space, with the same
norm. This includes `p = 1`, where the conjugate space is `L^∞`. -/
theorem exists_representer_of_sigmaFinite {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    [SigmaFinite μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (hp_top : p ≠ ⊤) (φ : Lp ℝ p μ →L[ℝ] ℝ) :
    ∃ g : Lp ℝ q μ, ‖g‖ = ‖φ‖ ∧ (∀ f : Lp ℝ p μ, φ f = ∫ x, g x * f x ∂μ) ∧
      ∀ g' : Lp ℝ q μ, (∀ f : Lp ℝ p μ, φ f = ∫ x, g' x * f x ∂μ) → g' = g := by
  sorry

/-- On a σ-finite measure space, `Lᵖ` is reflexive for `1 < p < ∞`. -/
theorem reflexive_lp_of_sigmaFinite {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    [SigmaFinite μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ p μ)) := by
  sorry

end AnalysisBase.Lp
