/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: weak lower semicontinuity of convex integral functionals
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnalysisBase.Convex

/-- **Weak lower semicontinuity of weighted convex integrals.** For a nonnegative convex integrand
and a nonnegative weight, `∫ θ f(u)` is lower semicontinuous under weak convergence in `Lᵖ`. -/
theorem lintegral_le_liminf_of_weakly_tendsto {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hf0 : ∀ v, 0 ≤ f v)
    {θ : α → ℝ} (hθ : AEStronglyMeasurable θ μ) (hθ0 : ∀ᵐ x ∂μ, 0 ≤ θ x)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : ℕ → Lp E p μ} {u₀ : Lp E p μ}
    (hweak : ∀ g : StrongDual ℝ (Lp E p μ), Tendsto (fun n => g (u n)) atTop (𝓝 (g u₀))) :
    ∫⁻ x, ENNReal.ofReal (θ x * f (u₀ x)) ∂μ ≤
      liminf (fun n => ∫⁻ x, ENNReal.ofReal (θ x * f (u n x)) ∂μ) atTop := by
  sorry

end AnalysisBase.Convex
