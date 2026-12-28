/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion

/-!
# Challenge: `(dB)² = dt` (Øksendal, (4.1.13), in the proof of Theorem 4.1.2)

Target statements for Øksendal, *Stochastic Differential Equations*, the proof of Theorem 4.1.2
(the one-dimensional Itô formula). For a real Brownian motion `B` for a filtration `ℱ`, times
`t_0 ≤ t_1 ≤ ⋯` and bounded random variables `a_j`, each `ℱ_{t_j}`-measurable,
`E[(∑_j a_j (ΔB_j)² - ∑_j a_j Δt_j)²] = 2 ∑_j E[a_j²] (Δt_j)²`, so that
`∑_j a_j (ΔB_j)² - ∑_j a_j Δt_j → 0` in `L²(P)` as the partitions are refined: the formula
`(dB_t)² = dt` (4.1.13).

* `AnalysisBase.Stochastic.integral_sq_sum_mul_sq_inc_sub_sum_mul`
* `AnalysisBase.Stochastic.tendsto_eLpNorm_sum_mul_sq_inc_sub_sum_mul`
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **The computation behind `(dB)² = dt`** (Øksendal, proof of Theorem 4.1.2): for a real
Brownian motion `B` for `ℱ`, times `τ_0 ≤ τ_1 ≤ ⋯`, and random variables `a_j` bounded by `M`,
each `ℱ_{τ_j}`-measurable,
`E[(∑_{j<N} a_j (ΔB_j)² - ∑_{j<N} a_j Δτ_j)²] = 2 ∑_{j<N} E[a_j²] (Δτ_j)²`,
where `ΔB_j = B_{τ_{j+1}} - B_{τ_j}` and `Δτ_j = τ_{j+1} - τ_j`. -/
theorem integral_sq_sum_mul_sq_inc_sub_sum_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {τ : ℕ → ℝ≥0} (hτ : Monotone τ) {a : ℕ → Ω → ℝ}
    (ham : ∀ j, Measurable[ℱ (τ j)] (a j)) {M : ℝ} (hab : ∀ j ω, |a j ω| ≤ M) (N : ℕ) :
    ∫ ω, (∑ j ∈ Finset.range N, a j ω * (B (τ (j + 1)) ω - B (τ j) ω) ^ 2 -
        ∑ j ∈ Finset.range N, a j ω * ((τ (j + 1) : ℝ) - τ j)) ^ 2 ∂P =
      2 * ∑ j ∈ Finset.range N, (∫ ω, a j ω ^ 2 ∂P) * ((τ (j + 1) : ℝ) - τ j) ^ 2 := by
  sorry

/-- **`(dB)² = dt`** (Øksendal, (4.1.13), in the proof of Theorem 4.1.2): for a real Brownian
motion `B` for `ℱ`, the uniform partitions `t_j = j t / N` of `[0, t]`, and random variables
`a_{N,j}` bounded by a common `M`, each `ℱ_{t_j}`-measurable,
`∑_j a_{N,j} (B_{t_{j+1}} - B_{t_j})² - ∑_j a_{N,j} (t_{j+1} - t_j) → 0` in `L²(P)`. -/
theorem tendsto_eLpNorm_sum_mul_sq_inc_sub_sum_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (t : ℝ≥0) {a : ℕ → ℕ → Ω → ℝ}
    (ham : ∀ N j : ℕ, Measurable[ℱ ((j : ℝ≥0) * t / N)] (a N j)) {M : ℝ}
    (hab : ∀ N j ω, |a N j ω| ≤ M) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦
        ∑ j ∈ Finset.range N, a N j ω *
          (B (((j + 1 : ℕ) : ℝ≥0) * t / N) ω - B ((j : ℝ≥0) * t / N) ω) ^ 2 -
        ∑ j ∈ Finset.range N, a N j ω * ((t : ℝ) / N)) 2 P) atTop (𝓝 0) := by
  sorry

end AnalysisBase.Stochastic
