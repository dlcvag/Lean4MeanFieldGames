/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Mollifying kernels of a prescribed radius

For a finite-dimensional real normed space `E` with an additive Haar measure `μ` and `ε > 0`,
`bumpKernel μ ε` is the normalised standard bump of outer radius `ε`
(`ContDiffBump.normed` of the bump with inner radius `ε / 2`). It is smooth, nonnegative, has
integral `1`, its topological support lies in the closed ball of radius `ε`, and it is bounded by
`bumpConst μ / ε ^ d`, `d = finrank ℝ E`, with a constant that depends on `μ` only: this is the
size of the standard mollifier `ε^{-d} η(·/ε)` that the `L^p`-estimates of mollification use.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Metric Set

namespace AnalysisBase.Lp

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The bump function of inner radius `ε / 2` and outer radius `ε`. -/
def bumpOfRadius (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : E) where
  rIn := ε / 2
  rOut := ε
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

/-- The mollifying kernel of radius `ε`: the normalised bump. -/
def bumpKernel (μ : Measure E) (ε : ℝ) (hε : 0 < ε) : E → ℝ :=
  (bumpOfRadius E ε hε).normed μ

/-- The constant of the size bound `bumpKernel ≤ bumpConst / ε ^ d`. -/
def bumpConst (μ : Measure E) : ℝ :=
  2 ^ Module.finrank ℝ E / (μ (closedBall (0 : E) 1)).toReal

variable (μ : Measure E) [μ.IsAddHaarMeasure]

theorem bumpKernel_contDiff (ε : ℝ) (hε : 0 < ε) : ContDiff ℝ (⊤ : ℕ∞) (bumpKernel μ ε hε) :=
  (bumpOfRadius E ε hε).contDiff_normed

theorem bumpKernel_nonneg (ε : ℝ) (hε : 0 < ε) (x : E) : 0 ≤ bumpKernel μ ε hε x :=
  (bumpOfRadius E ε hε).nonneg_normed x

theorem integral_bumpKernel (ε : ℝ) (hε : 0 < ε) : ∫ x, bumpKernel μ ε hε x ∂μ = 1 :=
  (bumpOfRadius E ε hε).integral_normed

theorem tsupport_bumpKernel (ε : ℝ) (hε : 0 < ε) :
    tsupport (bumpKernel μ ε hε) ⊆ closedBall (0 : E) ε := by
  rw [tsupport, bumpKernel, (bumpOfRadius E ε hε).support_normed_eq]
  exact closure_ball_subset_closedBall

theorem hasCompactSupport_bumpKernel (ε : ℝ) (hε : 0 < ε) :
    HasCompactSupport (bumpKernel μ ε hε) :=
  (bumpOfRadius E ε hε).hasCompactSupport_normed

theorem bumpConst_pos : 0 < bumpConst μ := by
  have h1 : 0 < (μ (closedBall (0 : E) 1)).toReal :=
    ENNReal.toReal_pos (measure_closedBall_pos μ _ one_pos).ne' measure_closedBall_lt_top.ne
  unfold bumpConst
  positivity

/-- **The size of the kernel**: `bumpKernel ε ≤ bumpConst / ε ^ d`. -/
theorem bumpKernel_le (ε : ℝ) (hε : 0 < ε) (x : E) :
    bumpKernel μ ε hε x ≤ bumpConst μ / ε ^ Module.finrank ℝ E := by
  have h := (bumpOfRadius E ε hε).normed_le_div_measure_closedBall_rIn (μ := μ) x
  refine h.trans (le_of_eq ?_)
  have hr : (0 : ℝ) ≤ ε / 2 := by positivity
  have hm : μ (closedBall (0 : E) (bumpOfRadius E ε hε).rIn) =
      ENNReal.ofReal ((ε / 2) ^ Module.finrank ℝ E) * μ (closedBall (0 : E) 1) :=
    Measure.addHaar_closedBall' μ 0 hr
  have h1 : 0 < (μ (closedBall (0 : E) 1)).toReal :=
    ENNReal.toReal_pos (measure_closedBall_pos μ _ one_pos).ne' measure_closedBall_lt_top.ne
  rw [Measure.real, hm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  unfold bumpConst
  rw [div_pow]
  field_simp

end

end AnalysisBase.Lp
