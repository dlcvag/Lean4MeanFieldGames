/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-!
# Challenge: the long-time behaviour of geometric Brownian motion (Øksendal, Example 5.1.1)

Target statements for Øksendal, *Stochastic Differential Equations*, Example 5.1.1, (i)–(iii),
p. 67: the Itô solution `N_t = N_0 exp((r - ½α²) t + α B_t)` (5.1.5) of the population growth
model (5.1.3) tends to `∞` if `r > ½α²`, tends to `0` if `r < ½α²`, and fluctuates between
arbitrarily large and arbitrarily small values if `r = ½α²`, almost surely. The book derives them
from (5.1.5) and the law of the iterated logarithm (Theorem 5.1.2).

* The Brownian motion is Mathlib's `IsBrownianReal` (started at `0`, almost surely continuous
  paths), with each `B t` measurable, as in the challenge `IteratedLogarithm`. The process `N` is
  given by (5.1.5) for every `t` and `ω`.
* The initial population `N_0` is a random variable, positive almost surely in (i) and (iii), as a
  population is, and any real one in (ii), where no sign is needed.
* "Fluctuates between arbitrarily large and arbitrarily small values" is read as: for every `C`,
  `N_t ≥ C` for arbitrarily large `t`, and for every `c > 0`, `N_t ≤ c` for arbitrarily large `t`.
* (iii) assumes `α ≠ 0`. With `α = 0` and `r = 0` the process is the constant `N_0`, which does
  not fluctuate (the misprint list, row 3, and the finding `OKS-GBM-FLUCTUATION-NOISE`).

* `AnalysisBase.Stochastic.tendsto_geometricBrownian_atTop`
* `AnalysisBase.Stochastic.tendsto_geometricBrownian_zero`
* `AnalysisBase.Stochastic.frequently_geometricBrownian_ge_and_le`
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace AnalysisBase.Stochastic

/-- **Geometric Brownian motion tends to infinity when `r > ½α²`** (Øksendal, Example 5.1.1, (i)):
for a real Brownian motion `B` with measurable values and `N_0 > 0` almost surely, the process
`N_t = N_0 exp((r - ½α²) t + α B_t)` tends to `∞` as `t → ∞`, almost surely. -/
theorem tendsto_geometricBrownian_atTop {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t)) {r α : ℝ}
    (hr : α ^ 2 / 2 < r) {N₀ : Ω → ℝ} (hN₀ : ∀ᵐ ω ∂P, 0 < N₀ ω) {N : ℝ≥0 → Ω → ℝ}
    (hN : ∀ t ω, N t ω = N₀ ω * Real.exp ((r - α ^ 2 / 2) * t + α * B t ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop atTop := by
  sorry

/-- **Geometric Brownian motion tends to `0` when `r < ½α²`** (Øksendal, Example 5.1.1, (ii)):
for a real Brownian motion `B` with measurable values and any `N_0`, the process
`N_t = N_0 exp((r - ½α²) t + α B_t)` tends to `0` as `t → ∞`, almost surely. -/
theorem tendsto_geometricBrownian_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t)) {r α : ℝ}
    (hr : r < α ^ 2 / 2) {N₀ : Ω → ℝ} {N : ℝ≥0 → Ω → ℝ}
    (hN : ∀ t ω, N t ω = N₀ ω * Real.exp ((r - α ^ 2 / 2) * t + α * B t ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 0) := by
  sorry

/-- **Geometric Brownian motion fluctuates when `r = ½α²`** (Øksendal, Example 5.1.1, (iii)): for
a real Brownian motion `B` with measurable values, `α ≠ 0` and `N_0 > 0` almost surely, the process
`N_t = N_0 exp((r - ½α²) t + α B_t)` takes values above every `C` and values below every `c > 0`
at arbitrarily large times, almost surely. -/
theorem frequently_geometricBrownian_ge_and_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    {r α : ℝ} (hr : r = α ^ 2 / 2) (hα : α ≠ 0) {N₀ : Ω → ℝ} (hN₀ : ∀ᵐ ω ∂P, 0 < N₀ ω)
    {N : ℝ≥0 → Ω → ℝ}
    (hN : ∀ t ω, N t ω = N₀ ω * Real.exp ((r - α ^ 2 / 2) * t + α * B t ω)) :
    ∀ᵐ ω ∂P, (∀ C : ℝ, ∃ᶠ t in atTop, C ≤ N t ω) ∧
      ∀ c : ℝ, 0 < c → ∃ᶠ t in atTop, N t ω ≤ c := by
  sorry

end AnalysisBase.Stochastic
