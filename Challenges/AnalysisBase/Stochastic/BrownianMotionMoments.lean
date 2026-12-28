/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import AnalysisBase.Spec.Stochastic.BrownianMotion

/-!
# Challenge: moments and covariance of Brownian motion

Target statements for `AnalysisBase.Stochastic.BrownianMotionMoments`, from Øksendal, *Stochastic
Differential Equations*, Section 2.2, (2.2.8), (2.2.9) and (2.2.12):

* `AnalysisBase.Stochastic.IsPreBrownianMotion.memLp_eval`
* `AnalysisBase.Stochastic.IsPreBrownianMotion.integrable_eval`
* `AnalysisBase.Stochastic.IsPreBrownianMotion.integral_eval`
* `AnalysisBase.Stochastic.IsPreBrownianMotion.integrable_inner_sub_start`
* `AnalysisBase.Stochastic.IsPreBrownianMotion.integral_inner_sub_start`
* `AnalysisBase.Stochastic.IsPreBrownianMotion.integral_norm_sub_start_sq`
* `AnalysisBase.Stochastic.IsPreBrownianMotion.integral_inner_sub_sub_eq_zero`
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal InnerProductSpace

namespace AnalysisBase.Stochastic

/-- The coordinates of `B t` have finite moments of all finite orders, so the vector does. -/
theorem IsPreBrownianMotion.memLp_eval {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) (t : ℝ≥0)
    {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp (B t) p P := by
  sorry

/-- `B t` is integrable. -/
theorem IsPreBrownianMotion.integrable_eval {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) (t : ℝ≥0) :
    Integrable (B t) P := by
  sorry

/-- The mean of a pre-Brownian motion started at `x` is `x` at every time
(Øksendal, (2.2.8)). -/
theorem IsPreBrownianMotion.integral_eval {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) (t : ℝ≥0) :
    ∫ ω, B t ω ∂P = x := by
  sorry

/-- The product `⟪B t - x, B s - x⟫` is integrable. -/
theorem IsPreBrownianMotion.integrable_inner_sub_start {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P)
    (s t : ℝ≥0) : Integrable (fun ω ↦ ⟪B t ω - x, B s ω - x⟫_ℝ) P := by
  sorry

/-- The covariance of a pre-Brownian motion started at `x`:
`E⟪B t - x, B s - x⟫ = n min(s, t)` (Øksendal, (2.2.9)). -/
theorem IsPreBrownianMotion.integral_inner_sub_start {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P)
    (s t : ℝ≥0) : ∫ ω, ⟪B t ω - x, B s ω - x⟫_ℝ ∂P = n * min (s : ℝ) t := by
  sorry

/-- The mean square distance from the start: `E|B t - x|² = n t` (Øksendal, (2.2.9)). -/
theorem IsPreBrownianMotion.integral_norm_sub_start_sq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P)
    (t : ℝ≥0) : ∫ ω, ‖B t ω - x‖ ^ 2 ∂P = n * (t : ℝ) := by
  sorry

/-- Increments over disjoint time intervals are orthogonal in `L²`:
`E⟪B s - B r, B v - B u⟫ = 0` for `r ≤ s ≤ u ≤ v` (Øksendal, (2.2.12)). -/
theorem IsPreBrownianMotion.integral_inner_sub_sub_eq_zero {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P)
    {r s u v : ℝ≥0} (hrs : r ≤ s) (hsu : s ≤ u) (huv : u ≤ v) :
    ∫ ω, ⟪B s ω - B r ω, B v ω - B u ω⟫_ℝ ∂P = 0 := by
  sorry

end AnalysisBase.Stochastic
