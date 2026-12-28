/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: comparison with `sinh` on an interval

A maximum principle for `h'' ≥ μ² h` on `[0, T]`, the `sinh` interpolation (turnpike) bound, the
exponential decay of its kernels, and the same bound for `√u`.
-/

open Set

namespace AnalysisBase.TimeSpaces

/-- **1D ODE Maximum Principle**: if `h` is continuous on `[0, T]`, `C²` on `(0, T)`,
`h 0 ≤ 0`, `h T ≤ 0`, and `h'' - μ² h ≥ 0` on `(0, T)` (`μ > 0`), then `h ≤ 0` on `[0, T]`. -/
theorem max_principle_ode {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ) {h : ℝ → ℝ}
    (h_cont : ContinuousOn h (Icc 0 T))
    (h_diff1 : DifferentiableOn ℝ h (Ioo 0 T))
    (h_diff2 : DifferentiableOn ℝ (deriv h) (Ioo 0 T))
    (h0 : h 0 ≤ 0) (hT_bd : h T ≤ 0)
    (hineq : ∀ t ∈ Ioo 0 T, μ ^ 2 * h t ≤ deriv (deriv h) t) :
    ∀ t ∈ Icc 0 T, h t ≤ 0 := by
  sorry

/-- **Turnpike `sinh` comparison bound** for `C²` functions satisfying `V'' ≥ μ² V` (`μ > 0`). -/
theorem sinh_turnpike_bound {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ) {V : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Icc 0 T))
    (hV_diff1 : DifferentiableOn ℝ V (Ioo 0 T))
    (hV_diff2 : DifferentiableOn ℝ (deriv V) (Ioo 0 T))
    (hineq : ∀ t ∈ Ioo 0 T, μ ^ 2 * V t ≤ deriv (deriv V) t) :
    ∀ t ∈ Icc 0 T,
      V t ≤ (Real.sinh (μ * (T - t)) / Real.sinh (μ * T)) * V 0 +
        (Real.sinh (μ * t) / Real.sinh (μ * T)) * V T := by
  sorry

/-- The left `sinh` kernel decays: `sinh (μ (T - t)) / sinh (μ T) ≤ exp (-(μ t))`. -/
theorem sinh_ratio_le_exp_left {μ T t : ℝ} (hμ : 0 < μ) (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    Real.sinh (μ * (T - t)) / Real.sinh (μ * T) ≤ Real.exp (-(μ * t)) := by
  sorry

/-- The right `sinh` kernel decays: `sinh (μ t) / sinh (μ T) ≤ exp (-(μ (T - t)))`. -/
theorem sinh_ratio_le_exp_right {μ T t : ℝ} (hμ : 0 < μ) (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    Real.sinh (μ * t) / Real.sinh (μ * T) ≤ Real.exp (-(μ * (T - t))) := by
  sorry

/-- **`sinh` turnpike bound for `√u`**, where `u ≥ 0`, `(u')² ≤ 4 u w`, `w ≥ 0` and
`u'' ≥ 2 (w + μ² u)` on `[0, T]`, with `u` of class `C²` on an open set containing `[0, T]`. -/
theorem sqrt_sinh_turnpike_bound {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ)
    {I : Set ℝ} (hI : IsOpen I) (hIT : Icc 0 T ⊆ I)
    {u w : ℝ → ℝ} (hu_cd : ContDiffOn ℝ 2 u I)
    (hu_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ u t)
    (hw_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ w t)
    (hcs : ∀ t ∈ Icc 0 T, (deriv u t) ^ 2 ≤ 4 * u t * w t)
    (hode : ∀ t ∈ Icc 0 T, 2 * (w t + μ ^ 2 * u t) ≤ deriv (deriv u) t) :
    ∀ t ∈ Icc 0 T,
      Real.sqrt (u t) ≤
        (Real.sinh (μ * (T - t)) / Real.sinh (μ * T)) * Real.sqrt (u 0) +
        (Real.sinh (μ * t) / Real.sinh (μ * T)) * Real.sqrt (u T) := by
  sorry

end AnalysisBase.TimeSpaces
