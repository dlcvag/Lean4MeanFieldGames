/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The power-mean inequality on a finite measure space

For a finite measure `μ`, `p ≥ 1` and `f` with `‖f‖ ^ p` integrable,
`(∫ ‖f‖) ^ p ≤ μ(univ) ^ (p - 1) * ∫ ‖f‖ ^ p`.

The statement follows the power-mean inequalities of `LpSpaces/LpSpaces/Jensen.lean` (Diogo Gomes,
Apache 2.0, commit `4bdceb6`, 2026-04-26, lines 73 and 136), generalized to an arbitrary finite
measure and a normed group of values. The proof is new, from Mathlib's comparison
`eLpNorm_le_eLpNorm_mul_rpow_measure_univ`, not from Jensen's inequality. No code was copied.

## Main results

* `AnalysisBase.Lp.integral_norm_rpow_le`: the inequality, as a statement about Bochner integrals.
-/

open MeasureTheory
open scoped ENNReal

namespace AnalysisBase.Lp

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]

/-- **Power-mean inequality** (source: `LpSpaces/Jensen.lean`, lines 73 and 136, generalized): for
a finite measure, `p ≥ 1`, an almost everywhere strongly measurable `f` and `‖f‖ ^ p` integrable,
`(∫ ‖f‖) ^ p ≤ μ(univ) ^ (p - 1) * ∫ ‖f‖ ^ p`. The integrability hypothesis is needed: otherwise
the right side is `0`. -/
theorem integral_norm_rpow_le [IsFiniteMeasure μ] {f : α → E} {p : ℝ} (hp : 1 ≤ p)
    (hf : AEStronglyMeasurable f μ) (hint : Integrable (fun x => ‖f x‖ ^ p) μ) :
    (∫ x, ‖f x‖ ∂μ) ^ p ≤ μ.real Set.univ ^ (p - 1) * ∫ x, ‖f x‖ ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  set q : ℝ≥0∞ := ENNReal.ofReal p with hq
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hqtop : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hqr : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hq1 : (1 : ℝ≥0∞) ≤ q := ENNReal.one_le_ofReal.2 hp
  have hmem : MemLp f q μ := by
    refine (integrable_norm_rpow_iff hf hq0 hqtop).1 ?_
    rwa [hqr]
  have hint1 : Integrable f μ := memLp_one_iff_integrable.1 (hmem.mono_exponent hq1)
  set I : ℝ := ∫ x, ‖f x‖ ∂μ with hI
  set J : ℝ := ∫ x, ‖f x‖ ^ p ∂μ with hJ
  set m : ℝ := μ.real Set.univ with hm
  have hI0 : 0 ≤ I := integral_nonneg fun x => norm_nonneg _
  have hJ0 : 0 ≤ J := integral_nonneg fun x => by positivity
  have hm0 : 0 ≤ m := measureReal_nonneg
  have hexp : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p := by
    have : 1 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
    simpa using this
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) hq1 hf
  rw [eLpNorm_one_eq_lintegral_enorm hf, ← ofReal_integral_norm_eq_lintegral_enorm hint1,
    hmem.eLpNorm_eq_integral_rpow_norm hq0 hqtop, hqr,
    show μ Set.univ = ENNReal.ofReal m from (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm,
    ENNReal.ofReal_rpow_of_nonneg hm0 (by simpa [hqr] using hexp),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hJ0 _), ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Real.rpow_nonneg hJ0 _) (Real.rpow_nonneg hm0 _))] at h
  have h2 := Real.rpow_le_rpow hI0 (by simpa using h) hp0.le
  rw [Real.mul_rpow (Real.rpow_nonneg hJ0 _) (Real.rpow_nonneg hm0 _), ← Real.rpow_mul hJ0,
    ← Real.rpow_mul hm0, inv_mul_cancel₀ hp0.ne', Real.rpow_one] at h2
  calc I ^ p ≤ J * m ^ ((1 - 1 / p) * p) := by simpa [one_div] using h2
    _ = m ^ (p - 1) * J := by
        rw [show (1 - 1 / p) * p = p - 1 by field_simp]; ring

end AnalysisBase.Lp
