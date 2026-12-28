/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.CharacteristicOperator
import AnalysisBase.Spec.Stochastic.ItoDiffusion

/-!
# Challenge: the characteristic operator of Brownian motion on the circle (Øksendal, Example 7.5.5)

Target statements for Øksendal, *Stochastic Differential Equations*, Example 7.5.5: the process
`Y = (cos B, sin B)` of Example 5.1.4, which solves (5.1.13),
`dY_1 = -½ Y_1 dt - Y_2 dB` and `dY_2 = -½ Y_2 dt + Y_1 dB`.

* `isItoDiffusion_brownian_circle`: these are the equations of an Itô diffusion in `ℝ²`, with
  `b(y) = -½ y` and `σ(y) = (-y_2, y_1)ᵀ`. Started at `y`, it is `y` rotated by the angle `B_t`. For
  `y = (1, 0)` this is `(cos B_t, sin B_t)`.
* `hasCharacteristicOperatorAt_brownian_circle`: its characteristic operator is
  `½ (y_2² ∂_11 f - 2 y_1 y_2 ∂_12 f + y_1² ∂_22 f - y_1 ∂_1 f - y_2 ∂_2 f)`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **Brownian motion on a circle is an Itô diffusion** (Øksendal, Examples 5.1.4 and 7.5.5): let
`B` be a one-dimensional Brownian motion and let `y ∈ ℝ²`. The process `Y_t` that is `y` rotated by
the angle `B_t` is the Itô diffusion in `ℝ²` with `b(y) = -½ y` and `σ(y) = (-y_2, y_1)ᵀ`, started
at `y`. For `y = (1, 0)` it is the process `(cos B_t, sin B_t)` on the unit circle. -/
theorem isItoDiffusion_brownian_circle {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (y : EuclideanSpace ℝ (Fin 2)) :
    IsItoDiffusion
      (fun t ω ↦ !₂[y 0 * Real.cos (B t ω 0) - y 1 * Real.sin (B t ω 0),
        y 0 * Real.sin (B t ω 0) + y 1 * Real.cos (B t ω 0)])
      (fun z ↦ (-(1 / 2) : ℝ) • z) (fun z i _ ↦ ![-z 1, z 0] i) 0 y B ℱ P := by
  sorry

/-- **The characteristic operator of Brownian motion on a circle** (Øksendal, Example 7.5.5): let
`Y` be the Itô diffusion `dY_1 = -½ Y_1 dt - Y_2 dB`, `dY_2 = -½ Y_2 dt + Y_1 dB` in `ℝ²` started at
`y`, and let `f` be a `C²` function. Then the characteristic operator of `Y` is defined for `f` at
`y`, and
`𝒜 f(y) = ½ (y_2² ∂_11 f - 2 y_1 y_2 ∂_12 f + y_1² ∂_22 f - y_1 ∂_1 f - y_2 ∂_2 f)(y)`. -/
theorem hasCharacteristicOperatorAt_brownian_circle {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {y : EuclideanSpace ℝ (Fin 2)} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)}
    (hY : IsItoDiffusion Y (fun z ↦ (-(1 / 2) : ℝ) • z) (fun z i _ ↦ ![-z 1, z 0] i) 0 y B ℱ P)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 2 f) :
    HasCharacteristicOperatorAt Y P f y
      ((y 1 ^ 2 * fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single 0 1)) y
            (EuclideanSpace.single 0 1) -
          2 * y 0 * y 1 * fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single 1 1)) y
            (EuclideanSpace.single 0 1) +
          y 0 ^ 2 * fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single 1 1)) y
            (EuclideanSpace.single 1 1) -
          y 0 * fderiv ℝ f y (EuclideanSpace.single 0 1) -
          y 1 * fderiv ℝ f y (EuclideanSpace.single 1 1)) / 2) := by
  sorry

end AnalysisBase.Stochastic
