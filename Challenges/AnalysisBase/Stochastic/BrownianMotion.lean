/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import AnalysisBase.Spec.Stochastic.BrownianMotion

/-!
# Challenge: first properties of Brownian motion

Target statements for `AnalysisBase.Stochastic.BrownianMotion`, from Øksendal, *Stochastic
Differential Equations*, Definition 2.2.1 and (2.2.10):

* `AnalysisBase.Stochastic.IsPreBrownianMotion.isProbabilityMeasure`
* `AnalysisBase.Stochastic.IsPreBrownianMotion.ae_eq_start`
* `AnalysisBase.Stochastic.IsPreBrownianMotion.integral_norm_sub_sq`
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- The measure of an `n`-dimensional pre-Brownian motion is a probability measure. -/
theorem IsPreBrownianMotion.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) :
    IsProbabilityMeasure P := by
  sorry

/-- A pre-Brownian motion started at `x` is at `x` at time `0` almost surely, that is
`P(B₀ = x) = 1` (Øksendal, Definition 2.2.1). -/
theorem IsPreBrownianMotion.ae_eq_start {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) :
    ∀ᵐ ω ∂P, B 0 ω = x := by
  sorry

/-- The mean square increment of an `n`-dimensional pre-Brownian motion over `[s, t]` is
`n (t - s)` (Øksendal, (2.2.10)). -/
theorem IsPreBrownianMotion.integral_norm_sub_sq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, ‖B t ω - B s ω‖ ^ 2 ∂P = n * ((t : ℝ) - s) := by
  sorry

end AnalysisBase.Stochastic
