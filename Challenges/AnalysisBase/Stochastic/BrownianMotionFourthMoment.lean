/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import AnalysisBase.Spec.Stochastic.BrownianMotion

/-!
# Challenge: the fourth moment of the increments of Brownian motion

Target statements for `AnalysisBase.Stochastic.BrownianMotionFourthMoment`, from Øksendal,
*Stochastic Differential Equations*, (2.2.14), p. 14 (Exercise 2.8), and the remark after it, p. 15:
Brownian motion satisfies Kolmogorov's condition (2.2.13) with `α = 4`, `D = n(n + 2)`, `β = 1`.

* `AnalysisBase.Stochastic.IsPreBrownianMotion.integrable_norm_sub_pow_four`
* `AnalysisBase.Stochastic.IsPreBrownianMotion.integral_norm_sub_pow_four`
* `AnalysisBase.Stochastic.IsPreBrownianMotion.isKolmogorovProcess`
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- The fourth power of the length of an increment of an `n`-dimensional pre-Brownian motion is
integrable. -/
theorem IsPreBrownianMotion.integrable_norm_sub_pow_four {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) (s t : ℝ≥0) :
    Integrable (fun ω ↦ ‖B t ω - B s ω‖ ^ 4) P := by
  sorry

/-- (2.2.14): `E[|B_t - B_s|⁴] = n(n + 2)|t - s|²` for an `n`-dimensional pre-Brownian motion. -/
theorem IsPreBrownianMotion.integral_norm_sub_pow_four {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) (s t : ℝ≥0) :
    ∫ ω, ‖B t ω - B s ω‖ ^ 4 ∂P = n * (n + 2) * ((t : ℝ) - s) ^ 2 := by
  sorry

/-- An `n`-dimensional pre-Brownian motion whose values `B t` are measurable satisfies
Kolmogorov's condition (2.2.13) with `α = 4`, `D = n(n + 2)` and `β = 1`: Mathlib's
`IsKolmogorovProcess B P 4 2 (n (n + 2))` (Øksendal, p. 15). -/
theorem IsPreBrownianMotion.isKolmogorovProcess {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) (hBm : ∀ t, Measurable (B t)) :
    IsKolmogorovProcess B P 4 2 (n * (n + 2)) := by
  sorry

end AnalysisBase.Stochastic
