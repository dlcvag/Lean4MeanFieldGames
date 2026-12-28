/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Power integrals of `Lp` functions

The `p`-th power integral of the pointwise norm of an `Lp` function equals the `p`-th power of its
norm, for `1 ≤ p < ∞`. It is shared by the cylinder Poincaré and Rellich files.
-/

open MeasureTheory
open scoped ENNReal

namespace AnalysisBase.Sobolev

/-- For `1 ≤ p < ∞`, the lower integral of `‖v x‖ₑ ^ p.toReal` is `‖v‖ ^ p.toReal`. -/
theorem lintegral_rpow_enorm_eq_ofReal_norm_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (v : Lp ℝ p μ) :
    (∫⁻ x, ‖v x‖ₑ ^ p.toReal ∂μ) = ENNReal.ofReal (‖v‖ ^ p.toReal) := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg v) hq0.le, ofReal_norm, Lp.enorm_def,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp (Lp.aestronglyMeasurable v),
    ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]

end AnalysisBase.Sobolev
