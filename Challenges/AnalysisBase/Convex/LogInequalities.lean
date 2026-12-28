/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: elementary logarithmic inequalities
-/

namespace AnalysisBase.Convex

/-- Elementary logarithmic monotonicity bound:
`4 * (√a - √b)^2 ≤ (a - b) * (log a - log b)` for all `a, b > 0`. -/
theorem four_mul_sq_sqrt_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    4 * (Real.sqrt a - Real.sqrt b) ^ 2 ≤ (a - b) * (Real.log a - Real.log b) := by
  sorry

/-- Quantitative Lipschitz bound on `log`: `|log a - log b| ≤ |a - b| / min a b` for `a, b > 0`. -/
theorem abs_log_sub_le_div_min {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Real.log a - Real.log b| ≤ |a - b| / min a b := by
  sorry

end AnalysisBase.Convex
