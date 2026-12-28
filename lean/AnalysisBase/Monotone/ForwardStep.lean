/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The forward-step contraction estimate

For a strongly monotone (constant `c > 0`), Lipschitz (constant `L`) operator on a real inner
product space, the step `d ↦ d - ρ • w` with `ρ = c / (L ^ 2 + c ^ 2)` contracts with factor
`√(L ^ 2 / (L ^ 2 + c ^ 2)) < 1`. Here `d` is a difference of two points and `w` the difference
of their images.

* `AnalysisBase.Monotone.norm_sub_smul_le_sqrt`: the estimate.
* `AnalysisBase.Monotone.sqrt_div_lt_one`: the factor is `< 1`.
-/

open scoped RealInnerProductSpace

namespace AnalysisBase.Monotone

/-- **Forward-step contraction estimate.** If `c * ‖d‖ ^ 2 ≤ ⟪d, w⟫` and `‖w‖ ≤ L * ‖d‖` with
`c > 0` and `L ≥ 0`, then `‖d - (c / (L ^ 2 + c ^ 2)) • w‖ ≤ √(L ^ 2 / (L ^ 2 + c ^ 2)) * ‖d‖`. -/
theorem norm_sub_smul_le_sqrt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {c L : ℝ} (hc : 0 < c) (hL : 0 ≤ L) {d w : H} (h_coer : c * ‖d‖ ^ 2 ≤ ⟪d, w⟫)
    (hw : ‖w‖ ≤ L * ‖d‖) :
    ‖d - (c / (L ^ 2 + c ^ 2)) • w‖ ≤ Real.sqrt (L ^ 2 / (L ^ 2 + c ^ 2)) * ‖d‖ := by
  set M : ℝ := L ^ 2 + c ^ 2 with hM
  have hM_pos : 0 < M := by positivity
  set ρ : ℝ := c / M with hρ
  have hρ_pos : 0 < ρ := div_pos hc hM_pos
  have h_norm_sq : ‖w‖ ^ 2 ≤ L ^ 2 * ‖d‖ ^ 2 := by
    calc
      ‖w‖ ^ 2 ≤ (L * ‖d‖) ^ 2 := by
        rw [sq_le_sq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
        exact hw
      _ = L ^ 2 * ‖d‖ ^ 2 := by ring
  have h_expand : ‖d - ρ • w‖ ^ 2 = ‖d‖ ^ 2 - 2 * ρ * ⟪d, w⟫ + ρ ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
    ring
  have h_factor_le : 1 - 2 * ρ * c + ρ ^ 2 * L ^ 2 ≤ L ^ 2 / M := by
    have h_le_M : L ^ 2 ≤ M := le_add_of_nonneg_right (sq_nonneg c)
    have h1 : 1 - 2 * ρ * c + ρ ^ 2 * L ^ 2 ≤ 1 - 2 * ρ * c + ρ ^ 2 * M := by gcongr
    have h2 : 1 - 2 * ρ * c + ρ ^ 2 * M = L ^ 2 / M := by
      rw [hρ]
      have hM_ne : M ≠ 0 := hM_pos.ne'
      field_simp
      rw [hM]
      ring
    exact h1.trans_eq h2
  have h_sq_le : ‖d - ρ • w‖ ^ 2 ≤ (Real.sqrt (L ^ 2 / M) * ‖d‖) ^ 2 := by
    have hk_sq : Real.sqrt (L ^ 2 / M) ^ 2 = L ^ 2 / M := Real.sq_sqrt (by positivity)
    calc
      ‖d - ρ • w‖ ^ 2 = ‖d‖ ^ 2 - 2 * ρ * ⟪d, w⟫ + ρ ^ 2 * ‖w‖ ^ 2 := h_expand
      _ ≤ ‖d‖ ^ 2 - 2 * ρ * (c * ‖d‖ ^ 2) + ρ ^ 2 * (L ^ 2 * ‖d‖ ^ 2) := by
        have h_left : 2 * ρ * (c * ‖d‖ ^ 2) ≤ 2 * ρ * ⟪d, w⟫ :=
          mul_le_mul_of_nonneg_left h_coer (by positivity)
        have h_right : ρ ^ 2 * ‖w‖ ^ 2 ≤ ρ ^ 2 * (L ^ 2 * ‖d‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h_norm_sq (sq_nonneg ρ)
        linarith
      _ = (1 - 2 * ρ * c + ρ ^ 2 * L ^ 2) * ‖d‖ ^ 2 := by ring
      _ ≤ (L ^ 2 / M) * ‖d‖ ^ 2 := mul_le_mul_of_nonneg_right h_factor_le (sq_nonneg _)
      _ = (Real.sqrt (L ^ 2 / M) * ‖d‖) ^ 2 := by rw [mul_pow, hk_sq]
  have h_sqrt := Real.sqrt_le_sqrt h_sq_le
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at h_sqrt

/-- The contraction factor `√(L ^ 2 / (L ^ 2 + c ^ 2))` is `< 1` when `c > 0`. -/
theorem sqrt_div_lt_one {c L : ℝ} (hc : 0 < c) :
    Real.sqrt (L ^ 2 / (L ^ 2 + c ^ 2)) < 1 := by
  have hM_pos : 0 < L ^ 2 + c ^ 2 := by positivity
  have h_div_lt_one : L ^ 2 / (L ^ 2 + c ^ 2) < 1 := by
    rw [div_lt_one hM_pos]
    have : 0 < c ^ 2 := sq_pos_of_pos hc
    linarith
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by positivity) h_div_lt_one

end AnalysisBase.Monotone
