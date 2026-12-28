/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: a continuous field of subgradients is a gradient
-/

open scoped RealInnerProductSpace

namespace AnalysisBase.Convex

/-- If `g` is continuous and `g x` is a subgradient of `f` at every `x`, then `f` is differentiable
everywhere with gradient `g`. -/
theorem hasFDerivAt_of_continuous_subgradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E} (hg : Continuous g)
    (hsub : ∀ x y, f x + ⟪g x, y - x⟫ ≤ f y) (x : E) :
    HasFDerivAt f (innerSL ℝ (g x)) x := by
  sorry

/-- Under the same hypotheses, `f` is continuously differentiable. -/
theorem contDiff_of_continuous_subgradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E} (hg : Continuous g)
    (hsub : ∀ x y, f x + ⟪g x, y - x⟫ ≤ f y) :
    ContDiff ℝ 1 f := by
  sorry

end AnalysisBase.Convex
