/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.BoundedVariation.DeformationCutoff

/-! # Approximation of `C¹` test functions by smooth ones

A `C¹` function with compact support is uniformly approximated, together with its coordinate
derivatives, by the smooth functions `ρ ⋆ Φ` with compact support, `ρ` a normed bump function
of small support.

* `exists_smooth_approx_C1`: the approximation.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Convolution
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- **Mollification of a `C¹` test function.** For every `δ > 0` there is a smooth function `Ψ`
with compact support, within `δ` of `Φ` with its coordinate derivatives. -/
theorem exists_smooth_approx_C1 {Φ : E d → ℝ} (hΦ : ContDiff ℝ 1 Φ) (hc : HasCompactSupport Φ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Ψ : E d → ℝ, ContDiff ℝ ∞ Ψ ∧ HasCompactSupport Ψ ∧ (∀ x, |Ψ x - Φ x| ≤ δ) ∧
      ∀ (k : Fin d) (x : E d), |coordDeriv Ψ k x - coordDeriv Φ k x| ≤ δ := by
  have hU1 : UniformContinuous Φ := hc.uniformContinuous_of_continuous hΦ.continuous
  have hDc : HasCompactSupport (fderiv ℝ Φ) := hc.fderiv ℝ
  have hD : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv one_ne_zero
  have hU2 : UniformContinuous (fderiv ℝ Φ) := hDc.uniformContinuous_of_continuous hD
  obtain ⟨r1, hr1, h1⟩ := Metric.uniformContinuous_iff.1 hU1 δ hδ
  obtain ⟨r2, hr2, h2⟩ := Metric.uniformContinuous_iff.1 hU2 δ hδ
  set r := min r1 r2 with hr
  have hrpos : 0 < r := lt_min hr1 hr2
  let b : ContDiffBump (0 : E d) := ⟨r / 2, r, half_pos hrpos, half_lt_self hrpos⟩
  have hb : b.rOut = r := rfl
  set ρ := b.normed volume with hρ
  have hρc : HasCompactSupport ρ := b.hasCompactSupport_normed
  have hρs : ContDiff ℝ ∞ ρ := b.contDiff_normed
  have hloc : LocallyIntegrable ρ volume := b.integrable_normed.locallyIntegrable
  refine ⟨ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ, ?_, ?_, ?_, ?_⟩
  · exact hρc.contDiff_convolution_left _ hρs hΦ.continuous.locallyIntegrable
  · exact hρc.convolution _ hc
  · intro x
    have := b.dist_normed_convolution_le (μ := volume) (g := Φ) (x₀ := x) (ε := δ)
      hΦ.continuous.aestronglyMeasurable fun y hy => (h1 (a := y) (b := x)
        (lt_of_lt_of_le (mem_ball.1 hy) (le_trans hb.le (min_le_left r1 r2)))).le
    simpa [Real.dist_eq] using this
  · intro k x
    have hder : fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ) x =
        (ρ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompR (E d), volume] fderiv ℝ Φ) x :=
      (hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hloc hΦ x).fderiv
    have hL : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompR (E d) =
        ContinuousLinearMap.lsmul ℝ ℝ := by
      ext f g
      simp
    rw [hL] at hder
    have hdist := b.dist_normed_convolution_le (μ := volume) (g := fderiv ℝ Φ) (x₀ := x)
      (ε := δ) hD.aestronglyMeasurable fun y hy => (h2 (a := y) (b := x)
        (lt_of_lt_of_le (mem_ball.1 hy) (le_trans hb.le (min_le_right r1 r2)))).le
    unfold coordDeriv
    rw [hder, ← sub_apply, ← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have hek : ‖(EuclideanSpace.single k (1 : ℝ) : E d)‖ = 1 := by simp
    rw [hek, mul_one, ← dist_eq_norm]
    exact hdist

end

end AnalysisBase.BoundedVariation
