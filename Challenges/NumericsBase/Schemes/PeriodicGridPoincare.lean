/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import NumericsBase.Spec.Schemes.PeriodicFokkerPlanck
import NumericsBase.Spec.Schemes.PeriodicGridDifference

/-!
# Challenge: summation by parts and the discrete Poincaré inequality on the periodic grid

Targets from `NumericsBase.Schemes.PeriodicGridPoincare`: on the periodic grid `ZMod N` with mesh
`1 / N` (`N ≥ 1`), the forward and backward differences commute and their composite is the
three-point second difference, summation by parts has no boundary term, `⟨y, -Δₕ y⟩ₕ = ‖D₊ y‖ₕ²`
and `‖D₋ y‖ₕ = ‖D₊ y‖ₕ`, the discrete Poincaré inequality `λ₁,N ‖y‖ₕ² ≤ ‖D₊ y‖ₕ²` for `N ≥ 2` and
mean zero, and the bounds `16 ≤ λ₁,N < 4 π²` and the limit `λ₁,N → 4 π²`. Each statement is the
proved one, with `sorry` for its proof.
-/

set_option autoImplicit false

open Filter Topology

noncomputable section

namespace NumericsBase.Schemes

/-- The forward and backward differences commute. -/
theorem periodicBackwardDiff_forwardDiff_comm {N : ℕ} (y : ZMod N → ℝ) :
    periodicBackwardDiff N (periodicForwardDiff N y) =
      periodicForwardDiff N (periodicBackwardDiff N y) := by
  sorry

/-- `D₋ D₊` is the periodic three-point second difference `Δₕ` with mesh `h = 1 / N`, for
`N ≥ 1`. -/
theorem periodicBackwardDiff_forwardDiff_eq_periodicLaplacian {N : ℕ} [NeZero N]
    (y : ZMod N → ℝ) (i : ZMod N) :
    periodicBackwardDiff N (periodicForwardDiff N y) i = periodicLaplacian (1 / (N : ℝ)) y i := by
  sorry

/-- Summation by parts: `⟨y, D₋ z⟩ₕ = -⟨D₊ y, z⟩ₕ`, with no boundary term. -/
theorem periodicGridInner_backwardDiff {N : ℕ} [NeZero N] (y z : ZMod N → ℝ) :
    periodicGridInner N y (periodicBackwardDiff N z) =
      -periodicGridInner N (periodicForwardDiff N y) z := by
  sorry

/-- Summation by parts: `⟨y, D₊ z⟩ₕ = -⟨D₋ y, z⟩ₕ`, with no boundary term. -/
theorem periodicGridInner_forwardDiff {N : ℕ} [NeZero N] (y z : ZMod N → ℝ) :
    periodicGridInner N y (periodicForwardDiff N z) =
      -periodicGridInner N (periodicBackwardDiff N y) z := by
  sorry

/-- `⟨y, -Δₕ y⟩ₕ = ‖D₊ y‖ₕ²`, for the second difference `Δₕ = D₋ D₊`. -/
theorem periodicGridInner_neg_laplacian {N : ℕ} [NeZero N] (y : ZMod N → ℝ) :
    periodicGridInner N y (-(periodicBackwardDiff N (periodicForwardDiff N y))) =
      periodicGridInner N (periodicForwardDiff N y) (periodicForwardDiff N y) := by
  sorry

/-- `‖D₋ y‖ₕ = ‖D₊ y‖ₕ`, in squared form. -/
theorem periodicGridInner_backwardDiff_self {N : ℕ} [NeZero N] (y : ZMod N → ℝ) :
    periodicGridInner N (periodicBackwardDiff N y) (periodicBackwardDiff N y) =
      periodicGridInner N (periodicForwardDiff N y) (periodicForwardDiff N y) := by
  sorry

/-- **Discrete Poincaré inequality** on the periodic grid: for `N ≥ 2` and `∑ᵢ yᵢ = 0`,
`λ₁,N ‖y‖ₕ² ≤ ‖D₊ y‖ₕ²`, with `λ₁,N = 4 N² sin²(π / N)`. -/
theorem periodicGridInner_forwardDiff_poincare {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (y : ZMod N → ℝ) (hy : ∑ i : ZMod N, y i = 0) :
    periodicGridGap N * periodicGridInner N y y ≤
      periodicGridInner N (periodicForwardDiff N y) (periodicForwardDiff N y) := by
  sorry

/-- Spectral gap bounds for `N ≥ 2`: `16 ≤ λ₁,N < 4 π²`. -/
theorem periodicGridGap_bounds {N : ℕ} (hN : 2 ≤ N) : 16 ≤ periodicGridGap N ∧ periodicGridGap N <
    4 * Real.pi ^ 2 := by
  sorry

/-- The discrete spectral gap tends to `4 π²`, the sharp constant of the continuous inequality. -/
theorem tendsto_periodicGridGap : Tendsto periodicGridGap atTop (𝓝 (4 * Real.pi ^ 2)) := by
  sorry

end NumericsBase.Schemes
