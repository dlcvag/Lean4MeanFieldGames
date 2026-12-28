/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: convexity of powers and logarithms of a positive `C²` function
-/

open Set Filter
open scoped Topology

namespace AnalysisBase.Convex

/-- Exact second derivative of `t ↦ (F t) ^ a` for positive `C²` functions `F`:
`(F^a)'' = a * F^(a - 2) * (F * F'' + (a - 1) * (F')²)`. -/
theorem deriv2_rpow_eq {I : Set ℝ} (hI : IsOpen I) {F : ℝ → ℝ}
    (hF_cd : ContDiffOn ℝ 2 F I) (hF_pos : ∀ t ∈ I, 0 < F t) (a : ℝ) :
    ∀ t ∈ I, deriv (deriv (fun τ ↦ (F τ) ^ a)) t =
      a * (F t) ^ (a - 2) * (F t * deriv (deriv F) t + (a - 1) * (deriv F t) ^ 2) := by
  sorry

/-- If `F > 0` is `C²` on `[0, T]` and `F * F'' + (a - 1) * (F')² ≥ 0` with `a ≤ 0`,
then `t ↦ (F t)^a` is concave on `[0, T]`. -/
theorem concaveOn_rpow_of_mul_deriv2_ge {T a : ℝ} (_hT : 0 ≤ T) (ha : a ≤ 0)
    {I : Set ℝ} (hI : IsOpen I) (hIT : Icc 0 T ⊆ I)
    {F : ℝ → ℝ} (hF_cd : ContDiffOn ℝ 2 F I) (hF_pos : ∀ t ∈ I, 0 < F t)
    (hineq : ∀ t ∈ Ioo 0 T, 0 ≤ F t * deriv (deriv F) t + (a - 1) * (deriv F t) ^ 2) :
    ConcaveOn ℝ (Icc 0 T) (fun t ↦ (F t) ^ a) := by
  sorry

/-- If `F > 0` is `C²` on `[0, T]` and `F * F'' + (a - 1) * (F')² ≥ 0` with `a ≥ 0`,
then `t ↦ (F t)^a` is convex on `[0, T]`. -/
theorem convexOn_rpow_of_mul_deriv2_ge {T a : ℝ} (_hT : 0 ≤ T) (ha : 0 ≤ a)
    {I : Set ℝ} (hI : IsOpen I) (hIT : Icc 0 T ⊆ I)
    {F : ℝ → ℝ} (hF_cd : ContDiffOn ℝ 2 F I) (hF_pos : ∀ t ∈ I, 0 < F t)
    (hineq : ∀ t ∈ Ioo 0 T, 0 ≤ F t * deriv (deriv F) t + (a - 1) * (deriv F t) ^ 2) :
    ConvexOn ℝ (Icc 0 T) (fun t ↦ (F t) ^ a) := by
  sorry

/-- If `F > 0` is `C²` on `[0, T]` and `F * F'' ≥ (F')²`, then `log ∘ F` is convex on `[0, T]`. -/
theorem convexOn_log_of_mul_deriv2_ge {T : ℝ} (_hT : 0 ≤ T)
    {I : Set ℝ} (hI : IsOpen I) (hIT : Icc 0 T ⊆ I)
    {F : ℝ → ℝ} (hF_cd : ContDiffOn ℝ 2 F I) (hF_pos : ∀ t ∈ I, 0 < F t)
    (hineq : ∀ t ∈ Ioo 0 T, (deriv F t) ^ 2 ≤ F t * deriv (deriv F) t) :
    ConvexOn ℝ (Icc 0 T) (fun t ↦ Real.log (F t)) := by
  sorry

end AnalysisBase.Convex
