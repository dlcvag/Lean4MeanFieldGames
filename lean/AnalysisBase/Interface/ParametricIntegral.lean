/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import TauCeti.Analysis.Calculus.ParametricIntegral

/-!
# Differentiation under the integral over the unit interval: interface to TauCeti

Thin interface layer over TauCeti's `contDiff_integral_Icc_of_contDiff` and
`hasFDerivAt_integral_Icc_of_contDiff`, restated for the interval integral `∫ t in 0..1`: if
`(x, t) ↦ h x t` is `C^n` on the whole space, then `x ↦ ∫ t in 0..1, h x t` is `C^n`, and for
`n = 1`
its derivative is the integral of the partial derivative.

## Main declarations

* `AnalysisBase.ParametricIntegral.contDiff_intervalIntegral_unit`
* `AnalysisBase.ParametricIntegral.hasFDerivAt_intervalIntegral_unit`
-/

open MeasureTheory Set

namespace AnalysisBase.ParametricIntegral

noncomputable section

/-- The integral over `[0, 1]` of a jointly `C^n` function is `C^n` in the parameter. -/
theorem contDiff_intervalIntegral_unit
    {V : Type*} {W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (n : ℕ∞) (h : V → ℝ → W) (hh : ContDiff ℝ n h.uncurry) :
    ContDiff ℝ n (fun x => ∫ t in (0 : ℝ)..1, h x t) := by
  have := contDiff_integral_Icc_of_contDiff n h hh
  convert this using 2 with x
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

/-- Differentiation under the integral over `[0, 1]` of a jointly `C¹` function. -/
theorem hasFDerivAt_intervalIntegral_unit
    {V : Type*} {W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (h : V → ℝ → W) (hh : ContDiff ℝ 1 h.uncurry) (x₀ : V) :
    HasFDerivAt (fun x => ∫ t in (0 : ℝ)..1, h x t)
      (∫ t in (0 : ℝ)..1, (fderiv ℝ h.uncurry (x₀, t)).comp (ContinuousLinearMap.inl ℝ V ℝ))
      x₀ := by
  have := hasFDerivAt_integral_Icc_of_contDiff h hh x₀
  simpa only [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc] using this

end

end AnalysisBase.ParametricIntegral
