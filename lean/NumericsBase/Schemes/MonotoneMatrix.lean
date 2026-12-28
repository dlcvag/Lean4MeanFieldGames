/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Comparison principle and solvability for monotone (Z-) matrices

A real matrix `A` over a finite index type is a *Z-matrix with margin `δ > 0`* when its
off-diagonal entries are nonpositive and each row sums to at least `δ`. Such matrices are the
linear systems of monotone (upwind) schemes with a positive zero-order term, for instance the
policy matrix of an upwind scheme for a discounted control problem, where `δ` is the discount.

* `NumericsBase.Schemes.IsZMatrixWithMargin`: the hypotheses.
* `NumericsBase.Schemes.IsZMatrixWithMargin.add_diagonal`: adding a nonnegative diagonal keeps
  them.
* `NumericsBase.Schemes.IsZMatrixWithMargin.le_of_mulVec_le`: the discrete comparison principle
  `A x ≤ A y → x ≤ y`.
* `NumericsBase.Schemes.IsZMatrixWithMargin.isUnit`, `.mulVec_bijective`: `A` is invertible.
* `NumericsBase.Schemes.IsZMatrixWithMargin.inv_nonneg`: `A⁻¹` has nonnegative entries.
* `NumericsBase.Schemes.IsZMatrixWithMargin.norm_le_inv_mul_norm_mulVec`:
  `‖x‖∞ ≤ δ⁻¹ ‖A x‖∞`.
* `NumericsBase.Schemes.zMatrix_le_of_mulVec_le` and the other `zMatrix_*` theorems: the same
  results with the hypotheses on the entries written out.

The proof of the comparison principle is the maximum-point argument: at a maximum point `k` of
`x - y`, nonpositive off-diagonal entries give
`(A (x - y)) k ≥ (x k - y k) ∑ⱼ A k j ≥ δ (x k - y k)`. Injectivity follows, and with it
invertibility, by `Matrix.mulVec_injective_iff_isUnit`. (Mathlib's Gershgorin lemma
`Matrix.det_ne_zero_of_sum_row_lt_diag` would give invertibility too, since the margin is the
strict diagonal dominance, but not the comparison principle.) The target theorems at the end state
the results with explicit hypotheses on the entries. The argument is adapted from the author's
formalization of a paper on finite difference methods for a heterogeneous agent model.
-/

open Matrix

namespace NumericsBase.Schemes

section ZMatrix

variable {ι : Type*} [Fintype ι]

/-- A real matrix over a finite index type is a Z-matrix with margin `δ` when its off-diagonal
entries are nonpositive and every row sums to at least `δ`. -/
structure IsZMatrixWithMargin (A : Matrix ι ι ℝ) (δ : ℝ) : Prop where
  /-- The off-diagonal entries are nonpositive. -/
  offDiag_nonpos : ∀ k j, j ≠ k → A k j ≤ 0
  /-- Every row sums to at least `δ`. -/
  margin_le_rowSum : ∀ k, δ ≤ ∑ j, A k j

namespace IsZMatrixWithMargin

variable {A : Matrix ι ι ℝ} {δ : ℝ}

/-- Adding a nonnegative diagonal matrix keeps the Z-matrix property with the same margin. -/
theorem add_diagonal [DecidableEq ι] (h : IsZMatrixWithMargin A δ) {d : ι → ℝ} (hd : ∀ k, 0 ≤ d k) :
    IsZMatrixWithMargin (A + Matrix.diagonal d) δ where
  offDiag_nonpos k j hjk := by
    simpa [Matrix.diagonal_apply_ne _ hjk.symm] using h.offDiag_nonpos k j hjk
  margin_le_rowSum k := by
    have hsum : ∑ j, (A + Matrix.diagonal d) k j = ∑ j, A k j + d k := by
      simp [Matrix.add_apply, Finset.sum_add_distrib, Matrix.diagonal_apply]
    rw [hsum]
    linarith [h.margin_le_rowSum k, hd k]

/-- At a maximum point `k` of `w`, `(A w) k` is at least `w k` times the row sum. -/
theorem rowSum_mul_le_mulVec_of_max (h : IsZMatrixWithMargin A δ) {w : ι → ℝ} {k : ι}
    (hk : ∀ j, w j ≤ w k) : w k * ∑ j, A k j ≤ (A *ᵥ w) k := by
  have hmv : (A *ᵥ w) k = ∑ j, A k j * w j := rfl
  have h1 : (A *ᵥ w) k - w k * ∑ j, A k j = ∑ j, A k j * (w j - w k) := by
    rw [hmv, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : 0 ≤ ∑ j, A k j * (w j - w k) := by
    refine Finset.sum_nonneg fun j _ => ?_
    by_cases hjk : j = k
    · subst hjk; simp
    · exact mul_nonneg_of_nonpos_of_nonpos (h.offDiag_nonpos k j hjk) (sub_nonpos.2 (hk j))
  linarith

/-- **Discrete comparison principle.** If `A` is a Z-matrix with margin `δ > 0`, then
`A x ≤ A y` componentwise implies `x ≤ y` componentwise. -/
theorem le_of_mulVec_le (h : IsZMatrixWithMargin A δ) (hδ : 0 < δ) {x y : ι → ℝ}
    (hxy : A *ᵥ x ≤ A *ᵥ y) : x ≤ y := by
  by_contra hcon
  obtain ⟨i₀, hi₀⟩ : ∃ i, ¬ x i ≤ y i := by
    by_contra hall
    exact hcon fun i => not_not.1 (not_exists.1 hall i)
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨k, hk⟩ := Finite.exists_max (fun i => x i - y i)
  have hpos : 0 < x k - y k := lt_of_lt_of_le (sub_pos.2 (not_le.1 hi₀)) (hk i₀)
  have hkey0 := h.rowSum_mul_le_mulVec_of_max (w := fun i => x i - y i) (k := k) hk
  have hsub : (A *ᵥ fun i => x i - y i) k = (A *ᵥ x) k - (A *ᵥ y) k := by
    have : (fun i => x i - y i) = x - y := rfl
    rw [this, Matrix.mulVec_sub]; rfl
  have hle : (A *ᵥ x) k - (A *ᵥ y) k ≤ 0 := sub_nonpos.2 (hxy k)
  have hmargin : δ * (x k - y k) ≤ (x k - y k) * ∑ j, A k j := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (h.margin_le_rowSum k) hpos.le
  have hkey : (x k - y k) * ∑ j, A k j ≤ (A *ᵥ x) k - (A *ᵥ y) k := by
    rw [hsub] at hkey0; exact hkey0
  nlinarith [mul_pos hδ hpos]

/-- A Z-matrix with margin `δ > 0` acts injectively. -/
theorem mulVec_injective (h : IsZMatrixWithMargin A δ) (hδ : 0 < δ) :
    Function.Injective A.mulVec := fun _ _ hxy =>
  le_antisymm (h.le_of_mulVec_le hδ hxy.le) (h.le_of_mulVec_le hδ hxy.ge)

/-- A Z-matrix with margin `δ > 0` is invertible. -/
theorem isUnit [DecidableEq ι] (h : IsZMatrixWithMargin A δ) (hδ : 0 < δ) : IsUnit A :=
  Matrix.mulVec_injective_iff_isUnit.1 (h.mulVec_injective hδ)

/-- The map `x ↦ A x` of a Z-matrix with margin `δ > 0` is a bijection. -/
theorem mulVec_bijective (h : IsZMatrixWithMargin A δ) (hδ : 0 < δ) :
    Function.Bijective A.mulVec := by
  classical
  exact ⟨h.mulVec_injective hδ, Matrix.mulVec_surjective_iff_isUnit.2 (h.isUnit hδ)⟩

/-- The inverse of a Z-matrix with margin `δ > 0` has nonnegative entries. -/
theorem inv_nonneg [DecidableEq ι] (h : IsZMatrixWithMargin A δ) (hδ : 0 < δ) (i j : ι) : 0 ≤
    A⁻¹ i j := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 (h.isUnit hδ)
  set x : ι → ℝ := A⁻¹ *ᵥ Pi.single j 1 with hx
  have hAx : A *ᵥ x = Pi.single j 1 := by
    rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hle : A *ᵥ (0 : ι → ℝ) ≤ A *ᵥ x := by
    rw [hAx, Matrix.mulVec_zero]
    intro l
    by_cases hl : l = j <;> simp [hl]
  have hx0 : (0 : ι → ℝ) ≤ x := h.le_of_mulVec_le hδ hle
  have hxi : x i = A⁻¹ i j := by
    simp [hx]
  rw [← hxi]
  exact hx0 i

/-- `A` applied to a constant vector `δ⁻¹ c` is at least `c` in every component when `c ≥ 0`. -/
private theorem le_mulVec_const (h : IsZMatrixWithMargin A δ) (hδ : 0 < δ) {c : ℝ} (hc : 0 ≤ c)
    (k : ι) : c ≤ (A *ᵥ fun _ => δ⁻¹ * c) k := by
  have hmv : (A *ᵥ fun _ : ι => δ⁻¹ * c) k = (∑ j, A k j) * (δ⁻¹ * c) := by
    simp [Matrix.mulVec, dotProduct, ← Finset.sum_mul]
  rw [hmv]
  calc c = δ * (δ⁻¹ * c) := by field_simp
    _ ≤ (∑ j, A k j) * (δ⁻¹ * c) :=
      mul_le_mul_of_nonneg_right (h.margin_le_rowSum k) (by positivity)

/-- **Stability in the supremum norm.** For a Z-matrix with margin `δ > 0`,
`‖x‖∞ ≤ δ⁻¹ ‖A x‖∞`. -/
theorem norm_le_inv_mul_norm_mulVec (h : IsZMatrixWithMargin A δ) (hδ : 0 < δ) (x : ι → ℝ) :
    ‖x‖ ≤ δ⁻¹ * ‖A *ᵥ x‖ := by
  set c : ℝ := ‖A *ᵥ x‖ with hc
  have hc0 : 0 ≤ c := norm_nonneg _
  have habs : ∀ k, |(A *ᵥ x) k| ≤ c := fun k => by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (A *ᵥ x) k
  have hup : x ≤ fun _ => δ⁻¹ * c := h.le_of_mulVec_le hδ fun k =>
    ((abs_le.1 (habs k)).2).trans (h.le_mulVec_const hδ hc0 k)
  have hdown : -x ≤ fun _ => δ⁻¹ * c := h.le_of_mulVec_le hδ fun k => by
    have := (abs_le.1 (habs k)).1
    rw [Matrix.mulVec_neg]
    exact (by simpa using neg_le_neg_iff.2 this : -(A *ᵥ x) k ≤ c).trans
      (h.le_mulVec_const hδ hc0 k)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  rw [Real.norm_eq_abs, abs_le]
  have hk := hdown k
  simp only [Pi.neg_apply] at hk
  exact ⟨by linarith, hup k⟩

end IsZMatrixWithMargin

end ZMatrix

/-! ### The results with the hypotheses written out -/

/-- **Discrete comparison principle.** If the off-diagonal entries of `A` are nonpositive and each
row sums to at least `δ > 0`, then `A x ≤ A y` componentwise implies `x ≤ y`. -/
theorem zMatrix_le_of_mulVec_le {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hoff : ∀ k j, j ≠ k → A k j ≤ 0) (hrow : ∀ k, δ ≤ ∑ j, A k j)
    {x y : ι → ℝ} (h : A *ᵥ x ≤ A *ᵥ y) : x ≤ y :=
  IsZMatrixWithMargin.le_of_mulVec_le ⟨hoff, hrow⟩ hδ h

/-- The comparison principle for `A + diag d` with `d ≥ 0`. -/
theorem zMatrix_add_diagonal_le_of_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ : ℝ} (hδ : 0 < δ) (hoff : ∀ k j, j ≠ k → A k j ≤ 0)
    (hrow : ∀ k, δ ≤ ∑ j, A k j) {d : ι → ℝ} (hd : ∀ k, 0 ≤ d k) {x y : ι → ℝ}
    (h : (A + Matrix.diagonal d) *ᵥ x ≤ (A + Matrix.diagonal d) *ᵥ y) : x ≤ y :=
  IsZMatrixWithMargin.le_of_mulVec_le (IsZMatrixWithMargin.add_diagonal ⟨hoff, hrow⟩ hd) hδ h

/-- With the hypotheses of the comparison principle, `x ↦ A x` is a bijection of `ι → ℝ`. -/
theorem zMatrix_mulVec_bijective {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hoff : ∀ k j, j ≠ k → A k j ≤ 0) (hrow : ∀ k, δ ≤ ∑ j, A k j) :
    Function.Bijective A.mulVec :=
  IsZMatrixWithMargin.mulVec_bijective ⟨hoff, hrow⟩ hδ

/-- With the hypotheses of the comparison principle, `A` is invertible and `A⁻¹` has nonnegative
entries. -/
theorem zMatrix_isUnit_and_inv_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ : ℝ} (hδ : 0 < δ) (hoff : ∀ k j, j ≠ k → A k j ≤ 0)
    (hrow : ∀ k, δ ≤ ∑ j, A k j) : IsUnit A ∧ ∀ i j, 0 ≤ A⁻¹ i j :=
  ⟨IsZMatrixWithMargin.isUnit ⟨hoff, hrow⟩ hδ,
    fun i j => IsZMatrixWithMargin.inv_nonneg ⟨hoff, hrow⟩ hδ i j⟩

/-- With the hypotheses of the comparison principle, `‖x‖∞ ≤ δ⁻¹ ‖A x‖∞`. -/
theorem zMatrix_norm_le_inv_mul_norm_mulVec {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) {δ : ℝ} (hδ : 0 < δ) (hoff : ∀ k j, j ≠ k → A k j ≤ 0)
    (hrow : ∀ k, δ ≤ ∑ j, A k j) (x : ι → ℝ) : ‖x‖ ≤ δ⁻¹ * ‖A *ᵥ x‖ :=
  IsZMatrixWithMargin.norm_le_inv_mul_norm_mulVec ⟨hoff, hrow⟩ hδ x

end NumericsBase.Schemes
