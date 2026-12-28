/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Non-expansiveness from two projection inequalities

The inner-product algebra shared by every proof that a projection (or proximal map) onto a convex
set in a real inner product space is non-expansive:

* `AnalysisBase.FunctionalAnalysis.norm_sub_le_of_inner_sub_add_nonpos`: if two points `p₁`, `p₂`
  satisfy the projection inequalities of `z₁`, `z₂` against each other, then
  `‖p₁ - p₂‖ ≤ ‖z₁ - z₂‖`.
-/

open scoped RealInnerProductSpace

namespace AnalysisBase.FunctionalAnalysis

/-- **Firm non-expansiveness, then non-expansiveness.** In a real inner product space, if
`⟪z₁ - p₁, p₂ - p₁⟫ + ⟪z₂ - p₂, p₁ - p₂⟫ ≤ 0` (for instance when each term is `≤ 0`, as for two
projections onto a convex set, each tested at the other's point), then `‖p₁ - p₂‖ ≤ ‖z₁ - z₂‖`. -/
theorem norm_sub_le_of_inner_sub_add_nonpos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {z₁ z₂ p₁ p₂ : H}
    (h : ⟪z₁ - p₁, p₂ - p₁⟫ + ⟪z₂ - p₂, p₁ - p₂⟫ ≤ 0) : ‖p₁ - p₂‖ ≤ ‖z₁ - z₂‖ := by
  have h_alg :
      ⟪p₁ - p₂, p₁ - p₂⟫ - ⟪z₁ - z₂, p₁ - p₂⟫ =
        ⟪z₁ - p₁, p₂ - p₁⟫ + ⟪z₂ - p₂, p₁ - p₂⟫ := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  have h_inner_le : ⟪p₁ - p₂, p₁ - p₂⟫ ≤ ⟪z₁ - z₂, p₁ - p₂⟫ := by linarith
  have h_norm_mul : ‖p₁ - p₂‖ * ‖p₁ - p₂‖ ≤ ‖z₁ - z₂‖ * ‖p₁ - p₂‖ := by
    calc
      ‖p₁ - p₂‖ * ‖p₁ - p₂‖ = ⟪p₁ - p₂, p₁ - p₂⟫ := (real_inner_self_eq_norm_mul_norm _).symm
      _ ≤ ⟪z₁ - z₂, p₁ - p₂⟫ := h_inner_le
      _ ≤ ‖z₁ - z₂‖ * ‖p₁ - p₂‖ := real_inner_le_norm _ _
  rcases eq_or_lt_of_le (norm_nonneg (p₁ - p₂)) with h_zero | h_pos
  · rw [← h_zero]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right h_norm_mul h_pos

end AnalysisBase.FunctionalAnalysis
