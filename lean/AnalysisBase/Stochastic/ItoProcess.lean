/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoProcess
import AnalysisBase.Stochastic.ItoIntegralW
import AnalysisBase.Stochastic.ItoBrownianIntegral
import AnalysisBase.Stochastic.BrownianQuadraticVariation

/-!
# One-dimensional Itô processes (Øksendal, Definition 4.1.1)

The example after Øksendal's Definition 4.1.1: `d(½B_t²) = ½ dt + B_t dB_t`, that is, `½B_t²` is
an Itô process (`IsItoProcess`) with `u = ½` and `v = B`. It follows from Example 3.1.9
(`itoIntegral_brownian`), since the integral (3.3.1) agrees with that of Definition 3.1.6 on
`V(0, t)` (`itoIntegralW_ae_eq_itoIntegral`).

## Main results

* `AnalysisBase.Stochastic.timeVolume_univ`: Lebesgue measure on `[S, T]` has mass `T - S`.
* `AnalysisBase.Stochastic.isItoProcess_brownian_sq`: `d(½B_t²) = ½ dt + B_t dB_t`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- Lebesgue measure on the time interval `[S, T]` has total mass `T - S`. -/
lemma timeVolume_univ (S T : ℝ≥0) :
    timeVolume S T Set.univ = ENNReal.ofReal ((T : ℝ) - S) := by
  rw [timeVolume, Measure.restrict_apply_univ, measurableEmbedding_coe_nnreal'.comap_apply]
  have himage : ((↑) : ℝ≥0 → ℝ) '' Set.Icc S T = Set.Icc (S : ℝ) T := by
    ext r
    constructor
    · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
      exact ⟨NNReal.coe_le_coe.2 hs1, NNReal.coe_le_coe.2 hs2⟩
    · rintro ⟨h1, h2⟩
      have hr : 0 ≤ r := S.2.trans h1
      exact ⟨⟨r, hr⟩, ⟨NNReal.coe_le_coe.1 h1, NNReal.coe_le_coe.1 h2⟩, rfl⟩
  rw [himage, Real.volume_Icc]

/-- **`d(½B_t²) = ½ dt + B_t dB_t`** (Øksendal, Section 4.1, after Definition 4.1.1, from (4.1.1)):
for a real Brownian motion `B` for `ℱ`, started at `0` and jointly measurable in `(t, ω)`, the
process `½B_t²` is an Itô process with `u = ½` and `v = B`. -/
theorem isItoProcess_brownian_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P)
    (hBm : Measurable (Function.uncurry B)) :
    IsItoProcess (fun t ω ↦ B t ω ^ 2 / 2) (fun _ _ ↦ 1 / 2) B B ℱ P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  refine
    { mem_itoClassW := fun T ↦ mem_itoClassW_of_memLp hBm hB.adapted
        (memLp_uncurry_of_isFilteredPreBrownianReal hB hBm T)
      measurable_drift := measurable_const
      adapted_drift := fun _ ↦ measurable_const
      ae_lintegral_drift_lt_top := Filter.Eventually.of_forall fun ω t ↦ ?_
      ae_eq := fun t ↦ ?_ }
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top enorm_lt_top (measure_lt_top _ _)
  have hvol : (timeVolume 0 t).real Set.univ = t := by
    rw [measureReal_def, timeVolume_univ 0 t, NNReal.coe_zero, sub_zero,
      ENNReal.toReal_ofReal (NNReal.coe_nonneg t)]
  filter_upwards [itoIntegralW_ae_eq_itoIntegral hB (zero_le : (0 : ℝ≥0) ≤ t) hBm hB.adapted
      (memLp_uncurry_of_isFilteredPreBrownianReal hB hBm t),
    itoIntegral_brownian hB hBm t, hB.eval_zero_ae_eq_zero] with ω hW hI h0
  simp only [integral_const, hvol, smul_eq_mul, hW, hI, h0]
  ring

end AnalysisBase.Stochastic
