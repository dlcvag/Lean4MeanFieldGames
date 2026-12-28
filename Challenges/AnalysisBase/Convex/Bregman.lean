/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Bregman

/-!
# Challenge: Bregman divergence
-/

noncomputable section

namespace AnalysisBase.Convex

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The Bregman divergence of a point with itself is zero. -/
theorem bregman_self (Φ : X → ℝ) (DΦ : X → StrongDual ℝ X) (a : X) : bregman Φ DΦ a a = 0 := by
  sorry

/-- The three-point identity. -/
theorem bregman_three_point (Φ : X → ℝ) (DΦ : X → StrongDual ℝ X) (a b c : X) :
    bregman Φ DΦ a c - bregman Φ DΦ a b - bregman Φ DΦ b c = (DΦ b - DΦ c) (a - b) := by
  sorry

/-- The Bregman divergence of a convex function with derivative `DΦ` is nonnegative. -/
theorem bregman_nonneg {Φ : X → ℝ} {DΦ : X → StrongDual ℝ X} (hconv : ConvexOn ℝ Set.univ Φ)
    (hd : ∀ x, HasFDerivAt Φ (DΦ x) x) (a b : X) : 0 ≤ bregman Φ DΦ a b := by
  sorry

/-- The Bregman divergence of a strictly convex function with derivative `DΦ` vanishes only on the
diagonal. -/
theorem bregman_eq_zero_iff {Φ : X → ℝ} {DΦ : X → StrongDual ℝ X}
    (hconv : StrictConvexOn ℝ Set.univ Φ) (hd : ∀ x, HasFDerivAt Φ (DΦ x) x) (a b : X) :
    bregman Φ DΦ a b = 0 ↔ a = b := by
  sorry

end AnalysisBase.Convex
