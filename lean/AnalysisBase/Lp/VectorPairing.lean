/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The vector-valued Lp pairing bound

The native inner-product pairing defines a bounded functional on the conjugate Lp space.
This is the reusable estimate underlying Gomes–Üçer (2026), `main.tex` lines 1472–1485 and
1516–1517, as specified by B1 in `GU_EARLY_PLAN.md`, section 10.

The proof uses Mathlib's Hölder map and Bochner integral bound, following the scalar argument
in `AnalysisBase.Lp.norm_lpPairing_le`.
-/

open MeasureTheory
open scoped ENNReal

namespace AnalysisBase.Lp

/-- The norm bound for the native vector-valued Lp dual pairing. -/
theorem norm_inner_lpPairing_le
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (g : Lp E q μ) :
    ‖(innerSL ℝ).lpPairing μ q p g‖ ≤ ‖g‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  have hb := L1.norm_integral_le ((innerSL ℝ).holder 1 g f)
  rw [L1.integral_eq' ℝ] at hb
  calc
    _ ≤ ‖(innerSL ℝ).holder 1 g f‖ := hb
    _ ≤ ‖innerSL ℝ (E := E)‖ * ‖g‖ * ‖f‖ :=
      ContinuousLinearMap.norm_holder_apply_apply_le _ _ _
    _ ≤ 1 * ‖g‖ * ‖f‖ := by
      gcongr
      exact norm_innerSL_le ℝ
    _ = ‖g‖ * ‖f‖ := by rw [one_mul]

end AnalysisBase.Lp
