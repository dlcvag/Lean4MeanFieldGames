/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion

/-!
# Challenge: a probability estimate for the Itô integral of a step process

Target statement for the estimate behind Øksendal, *Stochastic Differential Equations*, (3.3.1):
the Itô integral of a process `f` of the class `W(S, T)` (Definition 3.3.2) is the limit in
probability of the integrals of step processes `f_n` with `∫_S^T (f_n - f)² dt → 0` in
probability. That these integrals converge in probability, and that the limit depends only on `f`,
rest on this estimate for a step process `∑_j a_j 1_{[τ_j, τ_{j+1})}`: for a real Brownian motion
`B` for a filtration `ℱ`, times `τ_0 ≤ τ_1 ≤ ⋯`, bounded random variables `a_j`, each
`ℱ_{τ_j}`-measurable, `ε > 0` and `δ ≥ 0`,
`P(|∑_j a_j ΔB_j| ≥ ε) ≤ P(∑_j a_j² Δτ_j > δ) + δ / ε²`.

* `AnalysisBase.Stochastic.measure_abs_sum_mul_inc_ge_le`
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **A probability estimate for the Itô integral of a step process** (the estimate behind
Øksendal's (3.3.1)): for a real Brownian motion `B` for `ℱ`, times `τ_0 ≤ τ_1 ≤ ⋯`, random variables
`a_j` bounded by `M`, each `ℱ_{τ_j}`-measurable, `ε > 0` and `δ ≥ 0`,
`P(|∑_{j<N} a_j ΔB_j| ≥ ε) ≤ P(∑_{j<N} a_j² Δτ_j > δ) + δ / ε²`, where
`ΔB_j = B_{τ_{j+1}} - B_{τ_j}` and `Δτ_j = τ_{j+1} - τ_j`. -/
theorem measure_abs_sum_mul_inc_ge_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {τ : ℕ → ℝ≥0} (hτ : Monotone τ) {a : ℕ → Ω → ℝ}
    (ham : ∀ j, Measurable[ℱ (τ j)] (a j)) {M : ℝ} (hab : ∀ j ω, |a j ω| ≤ M) (N : ℕ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    P {ω | ε ≤ |∑ j ∈ Finset.range N, a j ω * (B (τ (j + 1)) ω - B (τ j) ω)|} ≤
      P {ω | δ < ∑ j ∈ Finset.range N, a j ω ^ 2 * ((τ (j + 1) : ℝ) - τ j)} +
        ENNReal.ofReal (δ / ε ^ 2) := by
  sorry

end AnalysisBase.Stochastic
