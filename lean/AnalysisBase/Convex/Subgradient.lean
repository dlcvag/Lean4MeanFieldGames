/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Continuous Subgradient Fields and Differentiability

This module proves that if a function `f : E → ℝ` on a real inner product space `E`
admits a continuous selection of subgradients `g : E → E`, then `f` is Fréchet
differentiable everywhere with derivative `innerSL ℝ (g x)`, and is therefore `C¹`.

## Main results

* `AnalysisBase.Convex.hasFDerivAt_of_continuous_subgradient`: a continuous field of
  subgradients of `f` is the Fréchet derivative of `f`.
* `AnalysisBase.Convex.contDiff_of_continuous_subgradient`: a function admitting a
  continuous subgradient field is `ContDiff ℝ 1`.

Ported and generalized from `StationaryMFG/Theorems/InfimalConvolution/Envelope.lean`.

Source: `StationaryMFG/Theorems/InfimalConvolution/Envelope.lean` (Diogo Gomes, Apache 2.0). This
file is modified from it (generalized). Source commit: `StationaryMFG` commit `0300122`
(2026-06-06). See `NOTICE.md`.
-/

open Filter Topology Asymptotics
open scoped RealInnerProductSpace

namespace AnalysisBase.Convex

/-- If `g` is continuous and `g x` is a subgradient of `f` at every `x`, then `f` is differentiable
everywhere with gradient `g`. -/
theorem hasFDerivAt_of_continuous_subgradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E} (hg : Continuous g)
    (hsub : ∀ x y, f x + ⟪g x, y - x⟫ ≤ f y) (x : E) :
    HasFDerivAt f (innerSL ℝ (g x)) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hg_tendsto : Tendsto (fun y => ‖g y - g x‖) (𝓝 x) (𝓝 0) := by
    have h0 : Tendsto (fun y => g y - g x) (𝓝 x) (𝓝 0) := by
      simpa using (hg.tendsto x).sub (tendsto_const_nhds (x := g x) (f := 𝓝 x))
    simpa [Function.comp_def] using (continuous_norm.tendsto (0 : E)).comp h0
  filter_upwards [hg_tendsto.eventually (eventually_lt_nhds hc)] with y hy
  set r : ℝ := f y - f x - innerSL ℝ (g x) (y - x) with hr_def
  have hlow : 0 ≤ r := by
    have hxy := hsub x y
    simp only [hr_def, innerSL_apply_apply]
    linarith
  have hupp : r ≤ ⟪g y - g x, y - x⟫ := by
    have hyx := hsub y x
    have h_neg : ⟪g y, x - y⟫ = -⟪g y, y - x⟫ := by
      rw [← neg_sub y x, inner_neg_right]
    rw [h_neg] at hyx
    simp only [hr_def, innerSL_apply_apply, inner_sub_left]
    linarith
  have hcs : r ≤ ‖g y - g x‖ * ‖y - x‖ :=
    hupp.trans (real_inner_le_norm (g y - g x) (y - x))
  calc
    ‖f y - f x - (innerSL ℝ (g x)) (y - x)‖ = |r| := Real.norm_eq_abs r
    _ = r := abs_of_nonneg hlow
    _ ≤ ‖g y - g x‖ * ‖y - x‖ := hcs
    _ ≤ c * ‖y - x‖ := mul_le_mul_of_nonneg_right hy.le (norm_nonneg _)

/-- Under the same hypotheses, `f` is continuously differentiable. -/
theorem contDiff_of_continuous_subgradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E} (hg : Continuous g)
    (hsub : ∀ x y, f x + ⟪g x, y - x⟫ ≤ f y) :
    ContDiff ℝ 1 f :=
  contDiff_one_iff_hasFDerivAt.mpr
    ⟨fun x => innerSL ℝ (g x), (innerSL ℝ).continuous.comp hg,
      hasFDerivAt_of_continuous_subgradient hg hsub⟩

end AnalysisBase.Convex
