/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: powers of Lᵖ norms as integrals
-/

open Filter MeasureTheory

namespace AnalysisBase.Lp

/-- For `0 < r` and `f ∈ L^r`, `‖f‖_{L^r} = (∫ ‖f‖^r)^{1/r}`. -/
theorem eLpNorm_real_eq_integral_rpow {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} {r : ℝ} (hr : 0 < r)
    (hf : MemLp f (ENNReal.ofReal r) μ) :
    (eLpNorm f (ENNReal.ofReal r) μ).toReal = (∫ a, ‖f a‖ ^ r ∂μ) ^ (1 / r) := by
  sorry

/-- For `0 < r` and `f : Lp E r μ`, `‖f‖ ^ r = ∫ ‖f‖ ^ r`. -/
theorem lp_norm_rpow_eq_integral {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {r : ℝ} (hr : 0 < r) (f : Lp E (ENNReal.ofReal r) μ) :
    ‖f‖ ^ r = ∫ a, ‖f a‖ ^ r ∂μ := by
  sorry

/-- For `0 < r`, an a.e. strongly measurable `f` with `‖f‖ ^ r` integrable is in `L^r`. -/
theorem memLp_of_norm_rpow_integrable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {f : X → E} {r : ℝ} (hr : 0 < r)
    (hf : AEStronglyMeasurable f μ) (hint : Integrable (fun x ↦ ‖f x‖ ^ r) μ) :
    MemLp f (ENNReal.ofReal r) μ := by
  sorry

end AnalysisBase.Lp
