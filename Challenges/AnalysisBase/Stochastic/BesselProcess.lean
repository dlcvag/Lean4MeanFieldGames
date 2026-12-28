/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Spec.Stochastic.ItoProcessMultidim

/-!
# Challenge: the Bessel process (Øksendal, Example 4.2.2)

Target statement for Øksendal, *Stochastic Differential Equations*, Example 4.2.2: for a Brownian
motion `B = (B_1, …, B_n)` in `ℝⁿ` with `n ≥ 2`, the distance to the origin
`R = |B| = (B_1² + ⋯ + B_n²)^{1/2}` is an Itô process, with
`dR = ∑_i B_i dB_i / R + (n - 1) / (2R) dt`.

* `B` is an `n`-dimensional Brownian motion for `ℱ` (`IsFilteredPreBrownianMotion`, started at
  `0`), jointly measurable in `(t, ω)`, with almost every path continuous, as in the general Itô
  formula (`ItoFormulaMultidim`).
* `R` is a process in `ℝ¹` whose coordinate is `|B|`, since `IsItoProcessMultidim` is stated for
  processes in `ℝᵖ`; it is an Itô process against the `n` coordinates of `B`, with drift
  `(n - 1) / (2R)` and diffusion `B_i / R` against `B_i`.
* Where `B_t(ω) = 0` the quotients take Lean's value `0`. That set is null for `dt ⊗ P`, so no
  integral in the statement depends on those values.

* `AnalysisBase.Stochastic.isItoProcessMultidim_bessel`
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **The Bessel process** (Øksendal, Example 4.2.2): let `B` be an `n`-dimensional Brownian
motion for `ℱ`, with `n ≥ 2`, jointly measurable and with almost every path continuous, and let
`R = |B|`, as a process in `ℝ¹`. Then `R` is the Itô process
`dR = ∑_i (B_i / R) dB_i + (n - 1) / (2R) dt`. -/
theorem isItoProcessMultidim_bessel {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hn : 2 ≤ n) (hB : IsFilteredPreBrownianMotion B ℱ P)
    (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    {R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} (hR : ∀ t ω, R t ω 0 = ‖B t ω‖) :
    IsItoProcessMultidim R (fun _ t ω ↦ ((n : ℝ) - 1) / (2 * ‖B t ω‖))
      (fun _ i t ω ↦ B t ω i / ‖B t ω‖) B ℱ P := by
  sorry

end AnalysisBase.Stochastic
