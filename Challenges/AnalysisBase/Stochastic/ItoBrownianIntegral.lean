/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.ItoIntegral

/-!
# Challenge: the Itô integral of Brownian motion (Øksendal, Example 3.1.9)

Target statement for Øksendal, *Stochastic Differential Equations*, Example 3.1.9: for a
Brownian motion `B` started at `0`, `∫_0^t B_s dB_s = ½ B_t² − ½ t`.

`B` is a real pre-Brownian motion for a filtration `ℱ` (`IsFilteredPreBrownianReal`, which starts
at `0`), and `(t, ω) ↦ B t ω` is jointly measurable, so that `B` is in the class `V(0, t)` of
Definition 3.1.4 and its Itô integral is defined. Øksendal's `B` is a version with continuous
paths (his convention after Theorem 2.2.3), which is jointly measurable.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **The Itô integral of Brownian motion** (Øksendal, Example 3.1.9): for a real Brownian motion
`B` for `ℱ`, started at `0` and jointly measurable in `(t, ω)`,
`∫_0^t B_s dB_s = ½ B_t² − ½ t` almost surely. -/
theorem itoIntegral_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P)
    (hBm : Measurable (Function.uncurry B)) (t : ℝ≥0) :
    itoIntegral B ℱ P 0 t B =ᵐ[P] fun ω ↦ B t ω ^ 2 / 2 - (t : ℝ) / 2 := by
  sorry

end AnalysisBase.Stochastic
