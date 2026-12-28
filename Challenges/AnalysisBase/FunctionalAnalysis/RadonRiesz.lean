/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: the Radon–Riesz property of uniformly convex spaces

Weak convergence of `u` to `x` is written as convergence of `f (u n)` to `f x` for every
continuous linear functional `f`. This is Brezis, Proposition 3.32, and its case of `Lᵖ`,
`1 < p < ∞`, which is uniformly convex by Brezis, Theorem 4.10.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnalysisBase.FunctionalAnalysis

/-- **The Radon–Riesz property.** In a uniformly convex space, a weakly convergent sequence whose
norms are eventually at most the norm of the limit, up to any `ε > 0`, converges in norm. -/
theorem tendsto_of_weakly_tendsto_of_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] {u : ℕ → E} {x : E}
    (hweak : ∀ f : StrongDual ℝ E, Tendsto (fun n => f (u n)) atTop (𝓝 (f x)))
    (hnorm : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ‖u n‖ ≤ ‖x‖ + ε) :
    Tendsto u atTop (𝓝 x) := by
  sorry

/-- **The Radon–Riesz property in `Lᵖ`.** For `1 < p < ∞`, a weakly convergent sequence in `Lᵖ`
whose norms converge to the norm of the limit converges in `Lᵖ`. -/
theorem Lp_tendsto_of_weakly_tendsto_of_norm_tendsto {α : Type*} {_ : MeasurableSpace α}
    {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {u : ℕ → Lp ℝ p μ} {u₀ : Lp ℝ p μ}
    (hweak : ∀ g : StrongDual ℝ (Lp ℝ p μ), Tendsto (fun n => g (u n)) atTop (𝓝 (g u₀)))
    (hnorm : Tendsto (fun n => ‖u n‖) atTop (𝓝 ‖u₀‖)) :
    Tendsto u atTop (𝓝 u₀) := by
  sorry

end AnalysisBase.FunctionalAnalysis
