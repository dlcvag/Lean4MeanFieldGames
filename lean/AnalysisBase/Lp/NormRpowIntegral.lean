/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Modifications copyright (c) 2026 Diogo Gomes.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbdulRahman M. Alharbi, Diogo Gomes
-/
import Mathlib

/-!
# Powers of `Lᵖ` norms as integrals

For `0 < r < ∞` and a normed group `E`: `‖f‖_{L^r}^r = ∫ ‖f‖^r` for `f : Lp E r μ`, the
corresponding formula for `eLpNorm`, and the converse, that integrability of `‖f‖^r` gives
`MemLp f r μ`.

Adapted from a private formalization; the owner's records hold the source file and commit.
-/

noncomputable section

namespace AnalysisBase.Lp

open Filter MeasureTheory

/-- For `0 < r` and `f ∈ L^r`, `‖f‖_{L^r} = (∫ ‖f‖^r)^{1/r}`. -/
theorem eLpNorm_real_eq_integral_rpow {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} {r : ℝ} (hr : 0 < r)
    (hf : MemLp f (ENNReal.ofReal r) μ) :
    (eLpNorm f (ENNReal.ofReal r) μ).toReal = (∫ a, ‖f a‖ ^ r ∂μ) ^ (1 / r) := by
  have hne0 : ENNReal.ofReal r ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero]
    linarith
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hne0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hr.le]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity)
    (hf.aestronglyMeasurable.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable]
  rw [ENNReal.toReal_rpow]
  congr 1; congr 1
  refine lintegral_congr fun a ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le]

/-- For `0 < r` and `f : Lp E r μ`, `‖f‖ ^ r = ∫ ‖f‖ ^ r`. -/
theorem lp_norm_rpow_eq_integral {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {r : ℝ} (hr : 0 < r) (f : Lp E (ENNReal.ofReal r) μ) :
    ‖f‖ ^ r = ∫ a, ‖f a‖ ^ r ∂μ := by
  have hr_pos : 0 < r := hr
  have hf_mem : MemLp (f : α → E) (ENNReal.ofReal r) μ := Lp.memLp f
  have hnorm : ‖f‖ = (∫ a, ‖f a‖ ^ r ∂μ) ^ (1 / r) := by
    rw [Lp.norm_def, eLpNorm_real_eq_integral_rpow hr_pos hf_mem]
  rw [hnorm, ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel hr_pos.ne', Real.rpow_one]

/-- For `0 < r`, an a.e. strongly measurable `f` with `‖f‖ ^ r` integrable is in `L^r`. -/
theorem memLp_of_norm_rpow_integrable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {f : X → E} {r : ℝ} (hr : 0 < r)
    (hf : AEStronglyMeasurable f μ) (hint : Integrable (fun x ↦ ‖f x‖ ^ r) μ) :
    MemLp f (ENNReal.ofReal r) μ := by
  have hr_pos : 0 < r := hr
  have hne0 : ENNReal.ofReal r ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero]; linarith
  rw [MemLp, eLpNorm_eq_eLpNorm' hne0 ENNReal.ofReal_ne_top hf,
    eLpNorm'_eq_lintegral_enorm, ENNReal.toReal_ofReal hr_pos.le]
  have hlin_eq : ∫⁻ x, ‖f x‖ₑ ^ r ∂μ = ∫⁻ x, ‖‖f x‖ ^ r‖ₑ ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    simp only [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le]
  rw [hlin_eq]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hint.hasFiniteIntegral.ne

end AnalysisBase.Lp
