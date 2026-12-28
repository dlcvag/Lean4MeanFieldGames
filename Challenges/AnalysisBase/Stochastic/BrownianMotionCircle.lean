/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ContinuousItoProcess
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion

/-!
# Challenge: Brownian motion on the unit circle (Øksendal, Example 5.1.4)

Target statement for Øksendal, *Stochastic Differential Equations*, Example 5.1.4: for a
one-dimensional Brownian motion `B`, Itô's formula with `g(t, x) = e^{ix} = (cos x, sin x)` makes
`Y = (Y_1, Y_2) = (cos B, sin B)`, "Brownian motion on the unit circle", a solution of (5.1.13),
`dY_1 = -½ Y_1 dt - Y_2 dB` and `dY_2 = -½ Y_2 dt + Y_1 dB`.

* `B` is a real Brownian motion for `ℱ` (`IsFilteredPreBrownianReal`), jointly measurable in
  `(t, ω)`, with almost every path continuous, as in Itô's formula (`ItoFormula`).
* (5.1.13) is stated coordinatewise, as the book first writes it: each coordinate is a continuous
  Itô process (`IsContinuousItoProcess`) with the drift and the diffusion of its equation.

* `AnalysisBase.Stochastic.isContinuousItoProcess_brownian_circle`
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **Brownian motion on the unit circle** (Øksendal, Example 5.1.4, (5.1.13)): let `B` be a real
Brownian motion for `ℱ`, jointly measurable and with almost every path continuous. Then
`Y_1 = cos B` and `Y_2 = sin B` solve `dY_1 = -½ Y_1 dt - Y_2 dB` and `dY_2 = -½ Y_2 dt + Y_1 dB`,
as continuous Itô processes. -/
theorem isContinuousItoProcess_brownian_circle {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {Y₁ Y₂ : ℝ≥0 → Ω → ℝ}
    (hY₁ : ∀ t ω, Y₁ t ω = Real.cos (B t ω)) (hY₂ : ∀ t ω, Y₂ t ω = Real.sin (B t ω)) :
    IsContinuousItoProcess Y₁ (fun t ω ↦ -(1 / 2) * Y₁ t ω) (fun t ω ↦ -Y₂ t ω) B ℱ P ∧
      IsContinuousItoProcess Y₂ (fun t ω ↦ -(1 / 2) * Y₂ t ω) (fun t ω ↦ Y₁ t ω) B ℱ P := by
  sorry

end AnalysisBase.Stochastic
