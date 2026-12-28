/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.ItoProcess

/-!
# Challenge: the Itô process `t B_t` (Øksendal, Example 4.1.4)

Target statement for Øksendal, *Stochastic Differential Equations*, Example 4.1.4:
`d(t B_t) = B_t dt + t dB_t`, that is, `t B_t = ∫_0^t B_s ds + ∫_0^t s dB_s`. For a real Brownian
motion `B` for `ℱ` (`IsFilteredPreBrownianReal`), jointly measurable in `(t, ω)` as in
Example 3.1.9, `t B_t` is the Itô process (`IsItoProcess`) with `u = B` and `v = t`.

* `AnalysisBase.Stochastic.isItoProcess_time_mul_brownian`
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **`d(t B_t) = B_t dt + t dB_t`** (Øksendal, Example 4.1.4): for a real Brownian motion `B` for
`ℱ`, jointly measurable in `(t, ω)`, the process `t B_t` is an Itô process with `u = B` and
`v = t`. -/
theorem isItoProcess_time_mul_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBm : Measurable (Function.uncurry B)) :
    IsItoProcess (fun t ω ↦ (t : ℝ) * B t ω) B (fun s _ ↦ (s : ℝ)) B ℱ P := by
  sorry

end AnalysisBase.Stochastic
