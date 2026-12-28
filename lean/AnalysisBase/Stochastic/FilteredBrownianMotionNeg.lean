/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion

/-!
# The reflection of a Brownian motion for a filtration

If `B` is a real pre-Brownian motion for the filtration `ℱ`, so is `-B`: Mathlib's
`IsPreBrownianReal.neg` gives the laws, `-B_t` is `ℱ_t`-measurable, and the increment
`-B_t - (-B_s)` is a measurable function of `B_t - B_s`, so it stays independent of `ℱ_s`.
Øksendal, *Stochastic Differential Equations*, uses this symmetry in Example 5.3.2, where the
equation `dX_t = sign(X_t) dB_t` has no strong solution.

## Main results

* `AnalysisBase.Stochastic.IsFilteredPreBrownianReal.neg`: `-B` is a pre-Brownian motion for
  `ℱ`.
-/

open MeasureTheory ProbabilityTheory

open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **The reflection of a Brownian motion is a Brownian motion for the same filtration**: if `B`
is a real pre-Brownian motion for `ℱ`, so is `-B` (used for Øksendal, Example 5.3.2). -/
theorem IsFilteredPreBrownianReal.neg {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P) :
    IsFilteredPreBrownianReal (fun t ω ↦ -B t ω) ℱ P where
  toIsPreBrownianReal := hB.toIsPreBrownianReal.neg
  adapted t := (hB.adapted t).neg
  indep_sub s t hst := by
    refine indep_of_indep_of_le_left (hB.indep_sub s t hst) ?_
    have h : (fun ω ↦ -B t ω - -B s ω) = Neg.neg ∘ fun ω ↦ B t ω - B s ω := by
      funext ω
      simp only [Function.comp_apply]
      ring
    rw [h, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_neg.comap_le

end AnalysisBase.Stochastic
