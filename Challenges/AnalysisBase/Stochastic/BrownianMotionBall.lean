/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Spec.Stochastic.FirstExitTime

/-!
# Challenge: Brownian motion and balls (Øksendal, Example 7.4.2)

Target statements for Øksendal, *Stochastic Differential Equations*, Example 7.4.2. The Brownian
motion started at `a` is the process `a + B_t`, and `K = {x ; |x| < R}` is the open ball.

* `ae_firstExitTime_ball_add_brownian_ne_top`: started inside `K`, Brownian motion in `ℝⁿ`, `n ≥ 1`,
  leaves `K` almost surely.
* `lintegral_firstExitTime_ball_add_brownian`: (7.4.2), the expected value of its first exit time
  from `K` is `(R² - |a|²) / n`.
* `ae_exists_add_brownian_mem_ball`: (7.4.5), started outside the closure of `K`, Brownian motion
  in `ℝ²` hits `K` almost surely: it is recurrent.
* `measure_exists_add_brownian_mem_ball`: for `n > 2` it hits `K` with probability
  `(|a| / R)^(2 - n) < 1`: it is transient.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **Brownian motion leaves every ball** (Øksendal, Example 7.4.2): for `n ≥ 1` and `|a| < R`, the
first exit time `τ_K = inf {t > 0 ; a + B_t ∉ K}` of the Brownian motion started at `a` from the
ball `K = {x ; |x| < R}` of `ℝⁿ` is finite almost surely. -/
theorem ae_firstExitTime_ball_add_brownian_ne_top {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (hn : 0 < n) {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {a : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (ha : ‖a‖ < R) :
    ∀ᵐ ω ∂P, firstExitTime (Metric.ball 0 R) 0 (fun t ↦ a + B t ω) ≠ ⊤ := by
  sorry

/-- **The expected exit time of Brownian motion from a ball** (Øksendal, (7.4.2)): for `n ≥ 1` and
`|a| < R`, the first exit time `τ_K` of the Brownian motion started at `a` from the ball
`K = {x ; |x| < R}` of `ℝⁿ` satisfies `E[τ_K] = (R² - |a|²) / n`. -/
theorem lintegral_firstExitTime_ball_add_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (hn : 0 < n) {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {a : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (ha : ‖a‖ < R) :
    ∫⁻ ω, (firstExitTime (Metric.ball 0 R) 0 (fun t ↦ a + B t ω) : ℝ≥0∞) ∂P =
      ENNReal.ofReal ((R ^ 2 - ‖a‖ ^ 2) / n) := by
  sorry

/-- **Brownian motion is recurrent in the plane** (Øksendal, (7.4.5)): for `|a| > R > 0`, the
Brownian motion in `ℝ²` started at `a` hits the ball `K = {x ; |x| < R}` almost surely. -/
theorem ae_exists_add_brownian_mem_ball {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {a : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 < R)
    (ha : R < ‖a‖) : ∀ᵐ ω ∂P, ∃ t > 0, a + B t ω ∈ Metric.ball 0 R := by
  sorry

/-- **Brownian motion is transient in `ℝⁿ`, `n > 2`** (Øksendal, Example 7.4.2): for `|a| > R > 0`,
the Brownian motion in `ℝⁿ` started at `a` hits the ball `K = {x ; |x| < R}` with probability
`(|a| / R)^(2 - n)`, which is less than `1`. -/
theorem measure_exists_add_brownian_mem_ball {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (hn : 2 < n) {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {a : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (ha : R < ‖a‖) :
    P {ω | ∃ t > 0, a + B t ω ∈ Metric.ball 0 R} =
      ENNReal.ofReal ((‖a‖ / R) ^ (2 - (n : ℤ))) := by
  sorry

end AnalysisBase.Stochastic
