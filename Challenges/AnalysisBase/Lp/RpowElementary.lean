/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: elementary inequalities for real powers
-/

namespace AnalysisBase.Lp

/-- `(x + y)^s ≤ 2^s (x^s + y^s)` for `x, y, s ≥ 0`. -/
theorem add_rpow_le_two_rpow_mul {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) :
    (x + y) ^ s ≤ 2 ^ s * (x ^ s + y ^ s) := by
  sorry

/-- `(x + y + z)^s ≤ 3^s (x^s + y^s + z^s)` for `x, y, z, s ≥ 0`. -/
theorem add_add_rpow_le_three_rpow_mul {x y z s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 ≤ s) : (x + y + z) ^ s ≤ 3 ^ s * (x ^ s + y ^ s + z ^ s) := by
  sorry

/-- `x^a ≤ 1 + x^b` for `x ≥ 0` and `0 ≤ a ≤ b`. -/
theorem rpow_le_one_add_rpow {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hab : a ≤ b) :
    x ^ a ≤ 1 + x ^ b := by
  sorry

/-- `‖p‖^r ≤ ∑ |p i|^r` for the supremum norm on `Fin d → ℝ` and `r > 0`. -/
theorem pi_norm_rpow_le_sum_abs_rpow {d : ℕ} (p : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    ‖p‖ ^ r ≤ ∑ i, |p i| ^ r := by
  sorry

/-- `‖p‖^r ≤ (√d)^r ∑ |p i|^r` for the Euclidean norm on `ℝ^d` and `r > 0`. -/
theorem norm_rpow_le_sum_abs_rpow {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ‖p‖ ^ r ≤ Real.sqrt d ^ r * ∑ i, |p i| ^ r := by
  sorry

end AnalysisBase.Lp
