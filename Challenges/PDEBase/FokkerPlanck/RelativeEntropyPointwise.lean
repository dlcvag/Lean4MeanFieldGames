/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: pointwise bounds for the relative entropy `h(r | m) = r log (r / m) - r + m`

Nonnegativity, the Hellinger bound, the linear lower bound for `r > 4 m`, and the unilateral
product bounds that absorb cross terms into relative entropy.
-/

namespace PDEBase.FokkerPlanck

/-- Pointwise relative entropy is nonnegative: `0 ≤ r log (r / m) - r + m` for `r, m > 0`. -/
theorem relEnt_nonneg {r m : ℝ} (hr : 0 < r) (hm : 0 < m) :
    0 ≤ r * Real.log (r / m) - r + m := by
  sorry

/-- Hellinger bound `(√r - √m)² ≤ r log (r / m) - r + m` for `r, m > 0`. -/
theorem sq_sqrt_sub_le_relEnt {r m : ℝ} (hr : 0 < r) (hm : 0 < m) :
    (Real.sqrt r - Real.sqrt m) ^ 2 ≤ r * Real.log (r / m) - r + m := by
  sorry

/-- Linear lower bound `r / 4 ≤ r log (r / m) - r + m` whenever `4 m < r` and `0 < m`
(in particular `m / 4 ≤ h(r | m)` there). -/
theorem quarter_le_relEnt_of_gt_four_mul {r m : ℝ} (hm : 0 < m) (hgt : 4 * m < r) :
    (1 / 4 : ℝ) * r ≤ r * Real.log (r / m) - r + m := by
  sorry

/-- Unilateral product bound, case `m, μ, s ≤ M`:
`|r - m| |s - μ| ≤ 4 M (h(r | m) + h(s | μ))`. -/
theorem abs_mul_diff_le_relEnt_right {r m s μ M : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hs : 0 < s) (hμ : 0 < μ) (hM : 0 < M) (hmM : m ≤ M) (hμM : μ ≤ M) (hsM : s ≤ M) :
    |r - m| * |s - μ| ≤
      4 * M * ((r * Real.log (r / m) - r + m) + (s * Real.log (s / μ) - s + μ)) := by
  sorry

/-- Unilateral product bound, case `m, μ, r ≤ M`:
`|r - m| |s - μ| ≤ 4 M (h(r | m) + h(s | μ))`. -/
theorem abs_mul_diff_le_relEnt_left {r m s μ M : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hs : 0 < s) (hμ : 0 < μ) (hM : 0 < M) (hmM : m ≤ M) (hμM : μ ≤ M) (hrM : r ≤ M) :
    |r - m| * |s - μ| ≤
      4 * M * ((r * Real.log (r / m) - r + m) + (s * Real.log (s / μ) - s + μ)) := by
  sorry

end PDEBase.FokkerPlanck
