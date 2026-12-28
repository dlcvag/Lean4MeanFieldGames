/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: comparison principle and solvability for monotone matrices
-/

open Matrix

namespace NumericsBase.Schemes

/-- **Discrete comparison principle.** If the off-diagonal entries of `A` are nonpositive and each
row sums to at least `δ > 0`, then `A x ≤ A y` componentwise implies `x ≤ y`. -/
theorem zMatrix_le_of_mulVec_le {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hoff : ∀ k j, j ≠ k → A k j ≤ 0) (hrow : ∀ k, δ ≤ ∑ j, A k j)
    {x y : ι → ℝ} (h : A *ᵥ x ≤ A *ᵥ y) : x ≤ y := by
  sorry

/-- The comparison principle for `A + diag d` with `d ≥ 0`. -/
theorem zMatrix_add_diagonal_le_of_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ : ℝ} (hδ : 0 < δ) (hoff : ∀ k j, j ≠ k → A k j ≤ 0)
    (hrow : ∀ k, δ ≤ ∑ j, A k j) {d : ι → ℝ} (hd : ∀ k, 0 ≤ d k) {x y : ι → ℝ}
    (h : (A + Matrix.diagonal d) *ᵥ x ≤ (A + Matrix.diagonal d) *ᵥ y) : x ≤ y := by
  sorry

/-- With the hypotheses of the comparison principle, `x ↦ A x` is a bijection of `ι → ℝ`. -/
theorem zMatrix_mulVec_bijective {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hoff : ∀ k j, j ≠ k → A k j ≤ 0) (hrow : ∀ k, δ ≤ ∑ j, A k j) :
    Function.Bijective A.mulVec := by
  sorry

/-- With the hypotheses of the comparison principle, `A` is invertible and `A⁻¹` has nonnegative
entries. -/
theorem zMatrix_isUnit_and_inv_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ : ℝ} (hδ : 0 < δ) (hoff : ∀ k j, j ≠ k → A k j ≤ 0)
    (hrow : ∀ k, δ ≤ ∑ j, A k j) : IsUnit A ∧ ∀ i j, 0 ≤ A⁻¹ i j := by
  sorry

/-- With the hypotheses of the comparison principle, `‖x‖∞ ≤ δ⁻¹ ‖A x‖∞`. -/
theorem zMatrix_norm_le_inv_mul_norm_mulVec {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) {δ : ℝ} (hδ : 0 < δ) (hoff : ∀ k j, j ≠ k → A k j ≤ 0)
    (hrow : ∀ k, δ ≤ ∑ j, A k j) (x : ι → ℝ) : ‖x‖ ≤ δ⁻¹ * ‖A *ᵥ x‖ := by
  sorry

end NumericsBase.Schemes
