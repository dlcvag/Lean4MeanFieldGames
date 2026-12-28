/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ContinuousItoProcess
import AnalysisBase.Stochastic.ItoProcessMultidimBrownian

/-! # A real Brownian motion is a continuous Itô process

Øksendal, *Stochastic Differential Equations*, applies Itô's formula (Theorem 4.1.2) to
`Y_t = g(t, B_t)` with `X_t = B_t`, which is the Itô process `dB_t = 0 dt + 1 dB_t` (Examples 5.1.1
and 5.1.4). This file states that: a real Brownian motion `B` for `ℱ`, jointly measurable and with
almost every path continuous, is a continuous Itô process (`IsContinuousItoProcess`) with drift `0`
and diffusion `1`, since `∫_0^t 1 dB = B_t` almost surely (`itoIntegralW_one_ae`) and `B_0 = 0`
almost surely.

## Main results

* `AnalysisBase.Stochastic.isContinuousItoProcess_brownian`: `dB_t = 0 dt + 1 dB_t`. -/

open MeasureTheory ProbabilityTheory Filter

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω}

/-- **A Brownian motion is a continuous Itô process** (Øksendal, Section 4.1): a real Brownian
motion `B` for `ℱ`, jointly measurable and with almost every path continuous, is the continuous
Itô process `dB_t = 0 dt + 1 dB_t`. -/
theorem isContinuousItoProcess_brownian (hB : IsFilteredPreBrownianReal B ℱ P)
    (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) :
    IsContinuousItoProcess B (fun _ _ ↦ 0) (fun _ _ ↦ 1) B ℱ P where
  mem_itoClassW T := by
    refine ⟨measurable_const, fun _ ↦ measurable_const, Eventually.of_forall fun ω ↦ ?_⟩
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  measurable_drift := measurable_const
  adapted_drift _ := measurable_const
  ae_lintegral_drift_lt_top := Eventually.of_forall fun _ _ ↦ by simp
  ae_eq t := by
    filter_upwards [hB.eval_zero_ae_eq_zero, itoIntegralW_one_ae hB hBc t] with ω h0 h1
    change B t ω = B 0 ω + ∫ _, (0 : ℝ) ∂(timeVolume 0 t) +
      itoIntegralW B ℱ P 0 t (fun _ _ ↦ 1) ω
    rw [integral_zero, h1, h0, zero_add, zero_add]
  measurable := hBm
  adapted := hB.adapted
  ae_continuous := hBc

end AnalysisBase.Stochastic
