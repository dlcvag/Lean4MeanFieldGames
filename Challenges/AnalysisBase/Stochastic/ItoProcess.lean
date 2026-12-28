/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.ItoProcess

/-!
# Challenge: one-dimensional Itô processes (Øksendal, Definition 4.1.1)

Target statement for Øksendal, *Stochastic Differential Equations*, Section 4.1: the example after
Definition 4.1.1, `d(½B_t²) = ½ dt + B_t dB_t`, which is (4.1.1), or (4.1.2), in the differential
form (4.1.6). For a real Brownian motion `B` for `ℱ` (`IsFilteredPreBrownianReal`, which starts at
`0`), jointly measurable in `(t, ω)` as in Example 3.1.9, `½B_t²` is the Itô process
(`IsItoProcess`) with `u = ½` and `v = B`.

* `AnalysisBase.Stochastic.isItoProcess_brownian_sq`
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **`d(½B_t²) = ½ dt + B_t dB_t`** (Øksendal, Section 4.1, after Definition 4.1.1, from (4.1.1)):
for a real Brownian motion `B` for `ℱ`, started at `0` and jointly measurable in `(t, ω)`, the
process `½B_t²` is an Itô process with `u = ½` and `v = B`. -/
theorem isItoProcess_brownian_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P)
    (hBm : Measurable (Function.uncurry B)) :
    IsItoProcess (fun t ω ↦ B t ω ^ 2 / 2) (fun _ _ ↦ 1 / 2) B B ℱ P := by
  sorry

end AnalysisBase.Stochastic
