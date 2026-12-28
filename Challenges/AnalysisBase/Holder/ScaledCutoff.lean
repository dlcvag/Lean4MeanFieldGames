/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: smooth cutoffs with scaled derivative bounds

Target from `AnalysisBase.Holder.ParabolicSmoothMul`: for radii `0 < r_in < r_out` and an order
`k`, there is `M` such that every ball of radius `r_in r` has a smooth cutoff, equal to `1` on it
and to `0` outside the ball of radius `r_out r`, whose derivatives of order `j ≤ k` are at most
`M r^{-j}`, uniformly in the centre and in `r > 0`. The statement is the proved one, with `sorry`
for its proof.
-/

set_option autoImplicit false

open Filter Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace AnalysisBase.Holder

noncomputable section

/-- **Smooth cutoffs with scaled derivative bounds.** The constant `M` depends only on `E`,
`r_in`, `r_out` and `k`, not on the centre `x₀` or the scale `r`. -/
theorem exists_contDiff_cutoff_bounds
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [HasContDiffBump E]
    {rIn rOut : ℝ} (hrIn : 0 < rIn) (hlt : rIn < rOut) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (x₀ : E) {r : ℝ}, 0 < r →
      ∃ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧
        (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
        (∀ x, ‖x - x₀‖ ≤ rIn * r → φ x = 1) ∧
        (∀ x, rOut * r ≤ ‖x - x₀‖ → φ x = 0) ∧
        (∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j φ x‖ ≤ M * (r⁻¹) ^ j) := by
  sorry

end

end AnalysisBase.Holder
