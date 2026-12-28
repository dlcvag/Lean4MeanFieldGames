/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-!
# Challenge: the law of the iterated logarithm

Target statement for `AnalysisBase.Stochastic.IteratedLogarithm`, from Øksendal, *Stochastic
Differential Equations*, Theorem 5.1.2, p. 68: for a 1-dimensional Brownian motion `B`,
`limsup_{t → ∞} B_t / √(2 t log log t) = 1` almost surely. The Brownian motion is Mathlib's
`IsBrownianReal` (started at `0`, almost surely continuous paths), with each `B t` measurable, the
book's convention for random variables. The `limsup` is Mathlib's `Filter.limsup` in `ℝ`: its value
`1` says that `B_t ≤ (1 + ε) √(2 t log log t)` for all large `t`, and
`B_t ≥ (1 - ε) √(2 t log log t)` for arbitrarily large `t`, for every `ε > 0`.

* `AnalysisBase.Stochastic.ae_limsup_div_sqrt_two_mul_log_log_eq_one`
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **The law of the iterated logarithm** (Øksendal, Theorem 5.1.2): for a real Brownian motion
`B` with measurable values, `limsup_{t → ∞} B_t / √(2 t log log t) = 1` almost surely. -/
theorem ae_limsup_div_sqrt_two_mul_log_log_eq_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t)) :
    ∀ᵐ ω ∂P, limsup (fun t : ℝ≥0 ↦ B t ω / √(2 * t * Real.log (Real.log t))) atTop = 1 := by
  sorry

end AnalysisBase.Stochastic
