/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Riemann sums of Brownian motion at the left and right points (Øksendal, Example 3.1.1)

Target statements for Øksendal, *Stochastic Differential Equations*, Example 3.1.1. On the dyadic
points `t_j = min (j 2⁻ⁿ) T` of `[0, T]`, the integral (3.1.8) of the step process
`φ₁ = ∑_j B_{j 2⁻ⁿ} 1_{[j 2⁻ⁿ, (j+1) 2⁻ⁿ)}` is `∑_j B_{j 2⁻ⁿ} (B_{t_{j+1}} - B_{t_j})`,
with mean `0`, and the integral of `φ₂ = ∑_j B_{(j+1) 2⁻ⁿ} 1_{[j 2⁻ⁿ, (j+1) 2⁻ⁿ)}` is
`∑_j B_{(j+1) 2⁻ⁿ} (B_{t_{j+1}} - B_{t_j})`, with mean `T`, however large `n` is.

* `AnalysisBase.Stochastic.integral_sum_left_mul_inc_dyadic`
* `AnalysisBase.Stochastic.integral_sum_right_mul_inc_dyadic`
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **Riemann sums of Brownian motion at the left points** (Øksendal, Example 3.1.1): for a real
pre-Brownian motion `B` and the dyadic points `t_j = min (j 2⁻ⁿ) T` of `[0, T]`,
`E[∑_{j < N} B_{j 2⁻ⁿ} (B_{t_{j+1}} - B_{t_j})] = 0`, for every number `N` of terms. -/
theorem integral_sum_left_mul_inc_dyadic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P) (T : ℝ≥0) (n N : ℕ) :
    ∫ ω, ∑ j ∈ Finset.range N, B ((j : ℝ≥0) / 2 ^ n) ω *
        (B (min (((j + 1 : ℕ) : ℝ≥0) / 2 ^ n) T) ω - B (min ((j : ℝ≥0) / 2 ^ n) T) ω) ∂P = 0 := by
  sorry

/-- **Riemann sums of Brownian motion at the right points** (Øksendal, Example 3.1.1): for a real
pre-Brownian motion `B` and the dyadic points `t_j = min (j 2⁻ⁿ) T` of `[0, T]`,
`E[∑_{j < N} B_{(j+1) 2⁻ⁿ} (B_{t_{j+1}} - B_{t_j})] = T` once the terms cover `[0, T]`,
`T ≤ N 2⁻ⁿ`. -/
theorem integral_sum_right_mul_inc_dyadic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P) (T : ℝ≥0) (n N : ℕ)
    (hN : T ≤ (N : ℝ≥0) / 2 ^ n) :
    ∫ ω, ∑ j ∈ Finset.range N, B (((j + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω *
        (B (min (((j + 1 : ℕ) : ℝ≥0) / 2 ^ n) T) ω - B (min ((j : ℝ≥0) / 2 ^ n) T) ω) ∂P =
      (T : ℝ) := by
  sorry

end AnalysisBase.Stochastic
