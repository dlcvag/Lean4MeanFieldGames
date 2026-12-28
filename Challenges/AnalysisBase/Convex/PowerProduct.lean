/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: convexity of a product of nonpositive powers
-/

open Set

namespace AnalysisBase.Convex

/-- **Convexity of a finite product of nonpositive powers.** If every exponent `a i` is nonpositive,
`x ↦ ∏ i, x i ^ a i` is convex on `(0, ∞)^ι`. -/
theorem convexOn_prod_rpow_pi {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i, a i ≤ 0) :
    ConvexOn ℝ {x : ι → ℝ | ∀ i, 0 < x i} (fun x => ∏ i ∈ s, x i ^ a i) := by
  sorry

/-- **Convexity of `x ^ a * y ^ b` for `a, b ≤ 0`** on `(0, ∞)²`. -/
theorem convexOn_rpow_mul_rpow {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    ConvexOn ℝ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (fun p : ℝ × ℝ => p.1 ^ a * p.2 ^ b) := by
  sorry

end AnalysisBase.Convex
