/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.ItoIntegral

/-!
# Challenge: `∫_0^t s dB_s = t B_t − ∫_0^t B_s ds` (Øksendal, Example 4.1.4)

Target statement for Øksendal, *Stochastic Differential Equations*, Example 4.1.4: for a Brownian
motion `B` started at `0`, `∫_0^t s dB_s = t B_t − ∫_0^t B_s ds`.

`B` is a real pre-Brownian motion for a filtration `ℱ` (`IsFilteredPreBrownianReal`, which starts
at `0`), and `(t, ω) ↦ B t ω` is jointly measurable, so that `ω ↦ ∫_0^t B_s ds` is a random
variable. The time integral is taken for the Lebesgue measure `timeVolume 0 t` on `[0, t]`.
Øksendal's `B` is a version with continuous paths, which is jointly measurable.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **The Itô integral of the time** (Øksendal, Example 4.1.4): for a real Brownian motion `B` for
`ℱ`, started at `0` and jointly measurable in `(s, ω)`,
`∫_0^t s dB_s = t B_t − ∫_0^t B_s ds` almost surely. -/
theorem itoIntegral_time {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P)
    (hBm : Measurable (Function.uncurry B)) (t : ℝ≥0) :
    itoIntegral B ℱ P 0 t (fun s _ ↦ (s : ℝ)) =ᵐ[P]
      fun ω ↦ (t : ℝ) * B t ω - ∫ s, B s ω ∂(timeVolume 0 t) := by
  sorry

end AnalysisBase.Stochastic
