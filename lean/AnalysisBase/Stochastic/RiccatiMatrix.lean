/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-! # Matrix functions in the Kalman–Bucy filter

Groundwork for Øksendal, *Stochastic Differential Equations*, Theorem 6.3.1. The multidimensional
Kalman–Bucy filter has the gain `K = S Gᵀ (D Dᵀ)⁻¹`. This file has the facts on real matrix
functions that its proof needs: measurability, bounds and continuity of the entries of products and
inverses, and the algebra that turns
`(F - K G) S + S (F - K G)ᵀ + C Cᵀ + (K D) (K D)ᵀ` into the right side
`F S + S Fᵀ - S Gᵀ (D Dᵀ)⁻¹ G S + C Cᵀ` of the Riccati equation (6.3.4).

## Main definitions and results

* `AnalysisBase.Stochastic.measurable_matrix_mul_apply`,
  `AnalysisBase.Stochastic.measurable_matrix_inv_apply`: the entries of products and inverses of
  matrix functions with measurable entries are measurable.
* `AnalysisBase.Stochastic.IsBoundedMeasurableMatrix`: matrix functions of time with measurable
  entries, bounded on bounded intervals; sums, differences, products and transposes of them.
* `AnalysisBase.Stochastic.abs_matrix_mul_apply_le`: a bound for the entries of a product.
* `AnalysisBase.Stochastic.continuous_matrix_inv_of_isUnit`: the inverse of a continuous function
  with invertible values is continuous.
* `AnalysisBase.Stochastic.riccati_matrix_identity`: the algebra of the Riccati equation. -/

open scoped Matrix NNReal

namespace AnalysisBase.Stochastic

/-- The determinant of a matrix function with measurable entries is measurable. -/
private lemma measurable_matrix_det {α n : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n]
    {A : α → Matrix n n ℝ} (hA : ∀ i j, Measurable fun x ↦ A x i j) :
    Measurable fun x ↦ (A x).det := by
  simp_rw [Matrix.det_apply']
  refine Finset.measurable_sum _ fun σ _ ↦ ?_
  exact measurable_const.mul (Finset.measurable_prod _ fun i _ ↦ hA _ _)

/-- The entries of a product of matrix functions with measurable entries are measurable. -/
theorem measurable_matrix_mul_apply {α l m n : Type*} [MeasurableSpace α] [Fintype m]
    {A : α → Matrix l m ℝ} {B : α → Matrix m n ℝ} (hA : ∀ i j, Measurable fun x ↦ A x i j)
    (hB : ∀ i j, Measurable fun x ↦ B x i j) (i : l) (j : n) :
    Measurable fun x ↦ (A x * B x) i j := by
  simp_rw [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ ↦ (hA i k).mul (hB k j)

/-- The entries of the inverse of a matrix function with measurable entries are measurable. -/
theorem measurable_matrix_inv_apply {α n : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n]
    {A : α → Matrix n n ℝ} (hA : ∀ i j, Measurable fun x ↦ A x i j) (i j : n) :
    Measurable fun x ↦ (A x)⁻¹ i j := by
  have hdet := measurable_matrix_det hA
  have hadj : Measurable fun x ↦ (A x).adjugate i j := by
    simp_rw [Matrix.adjugate_apply]
    refine measurable_matrix_det fun k l ↦ ?_
    by_cases hk : k = j
    · subst hk
      simp
    · simpa [Matrix.updateRow_ne hk] using hA k l
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  exact hdet.inv.mul hadj

/-- If the entries of `A` are at most `a` in absolute value and those of `B` at most `b`, the
entries of `A B` are at most `m a b`, where `m` is the number of columns of `A`. -/
theorem abs_matrix_mul_apply_le {l m n : Type*} [Fintype m] {A : Matrix l m ℝ} {B : Matrix m n ℝ}
    {a b : ℝ} (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b) (i : l) (j : n) :
    |(A * B) i j| ≤ Fintype.card m * (a * b) := by
  calc |(A * B) i j| = |∑ k, A i k * B k j| := by rw [Matrix.mul_apply]
    _ ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : m, a * b := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [abs_mul]
      exact mul_le_mul (hA i k) (hB k j) (abs_nonneg _) ((abs_nonneg _).trans (hA i k))
    _ = Fintype.card m * (a * b) := by simp

/-- The inverse of a continuous matrix function with invertible values is continuous. -/
theorem continuous_matrix_inv_of_isUnit {α n : Type*} [TopologicalSpace α] [Fintype n]
    [DecidableEq n] {A : α → Matrix n n ℝ} (hA : Continuous A) (hu : ∀ x, IsUnit (A x)) :
    Continuous fun x ↦ (A x)⁻¹ := by
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv']
  refine Continuous.smul (Continuous.inv₀ hA.matrix_det fun x ↦ ?_) hA.matrix_adjugate
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (hu x)).ne_zero

/-! ### Measurable matrix functions of time, bounded on bounded intervals -/

/-- **A matrix function of time with measurable entries, bounded on bounded intervals**, as Øksendal
assumes of the coefficients of the linear filtering problem (Sections 6.2 and 6.3). -/
structure IsBoundedMeasurableMatrix {l m : Type*} (A : ℝ≥0 → Matrix l m ℝ) : Prop where
  /-- The entries are measurable. -/
  measurable : ∀ i j, Measurable fun t ↦ A t i j
  /-- The entries are bounded on bounded intervals. -/
  bounded : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ≤ T, ∀ i j, |A t i j| ≤ M

namespace IsBoundedMeasurableMatrix

/-- A continuous matrix function has measurable entries, bounded on bounded intervals. -/
theorem of_continuous {l m : Type*} [Finite l] [Finite m] {A : ℝ≥0 → Matrix l m ℝ}
    (hA : Continuous A) : IsBoundedMeasurableMatrix A := by
  have := Fintype.ofFinite l
  have := Fintype.ofFinite m
  refine ⟨fun i j ↦ (hA.matrix_elem i j).measurable, fun T ↦ ?_⟩
  have hc : Continuous fun t ↦ ∑ i, ∑ j, |A t i j| :=
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ (hA.matrix_elem i j).abs
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨M, fun t ht i j ↦ ?_⟩
  have h1 := hM t ⟨zero_le, ht⟩
  have h2 : |A t i j| ≤ ∑ j', |A t i j'| :=
    Finset.single_le_sum (f := fun j' ↦ |A t i j'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
  have h3 : ∑ j', |A t i j'| ≤ ∑ i', ∑ j', |A t i' j'| :=
    Finset.single_le_sum (f := fun i' ↦ ∑ j', |A t i' j'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have h4 : (∑ i', ∑ j', |A t i' j'|) ≤ ‖∑ i', ∑ j', |A t i' j'|‖ := le_abs_self _
  linarith

/-- A product of measurable, locally bounded matrix functions is one. -/
theorem mul {l m n : Type*} [Fintype m] {A : ℝ≥0 → Matrix l m ℝ} {B : ℝ≥0 → Matrix m n ℝ}
    (hA : IsBoundedMeasurableMatrix A) (hB : IsBoundedMeasurableMatrix B) :
    IsBoundedMeasurableMatrix fun t ↦ A t * B t := by
  refine ⟨fun i j ↦ measurable_matrix_mul_apply hA.measurable hB.measurable i j, fun T ↦ ?_⟩
  obtain ⟨a, ha⟩ := hA.bounded T
  obtain ⟨b, hb⟩ := hB.bounded T
  exact ⟨_, fun t ht i j ↦ abs_matrix_mul_apply_le (ha t ht) (hb t ht) i j⟩

variable {l m : Type*} {A B : ℝ≥0 → Matrix l m ℝ}

/-- A sum of measurable, locally bounded matrix functions is one. -/
theorem add (hA : IsBoundedMeasurableMatrix A) (hB : IsBoundedMeasurableMatrix B) :
    IsBoundedMeasurableMatrix fun t ↦ A t + B t := by
  refine ⟨fun i j ↦ (hA.measurable i j).add (hB.measurable i j), fun T ↦ ?_⟩
  obtain ⟨a, ha⟩ := hA.bounded T
  obtain ⟨b, hb⟩ := hB.bounded T
  refine ⟨a + b, fun t ht i j ↦ ?_⟩
  simpa using (abs_add_le _ _).trans (add_le_add (ha t ht i j) (hb t ht i j))

/-- A difference of measurable, locally bounded matrix functions is one. -/
theorem sub (hA : IsBoundedMeasurableMatrix A) (hB : IsBoundedMeasurableMatrix B) :
    IsBoundedMeasurableMatrix fun t ↦ A t - B t := by
  refine ⟨fun i j ↦ (hA.measurable i j).sub (hB.measurable i j), fun T ↦ ?_⟩
  obtain ⟨a, ha⟩ := hA.bounded T
  obtain ⟨b, hb⟩ := hB.bounded T
  refine ⟨a + b, fun t ht i j ↦ ?_⟩
  simpa using (abs_sub _ _).trans (add_le_add (ha t ht i j) (hb t ht i j))

/-- The transpose of a measurable, locally bounded matrix function is one. -/
theorem transpose (hA : IsBoundedMeasurableMatrix A) :
    IsBoundedMeasurableMatrix fun t ↦ (A t)ᵀ :=
  ⟨fun i j ↦ hA.measurable j i, fun T ↦ (hA.bounded T).imp fun _ h t ht i j ↦ h t ht j i⟩

end IsBoundedMeasurableMatrix

/-! ### The gain and the Riccati equation -/

/-- The gain `K = S Gᵀ R⁻¹`, with `R = D Dᵀ` invertible, satisfies `K R = S Gᵀ`. -/
theorem gain_mul_eq {n m r : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix (Fin m) (Fin r) ℝ) (hD : IsUnit (D * Dᵀ)) :
    S * Gᵀ * (D * Dᵀ)⁻¹ * (D * Dᵀ) = S * Gᵀ := by
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hD),
    Matrix.mul_one]

/-- **The algebra of the Riccati equation** (Øksendal, (6.3.4)): for a symmetric `S` and the gain
`K = S Gᵀ (D Dᵀ)⁻¹`, with `D Dᵀ` invertible,
`(F - K G) S + S (F - K G)ᵀ + C Cᵀ + (K D) (K D)ᵀ = F S + S Fᵀ - S Gᵀ (D Dᵀ)⁻¹ G S + C Cᵀ`. -/
theorem riccati_matrix_identity {n m p r : ℕ} (F S : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin p) ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (D : Matrix (Fin m) (Fin r) ℝ)
    (hS : Sᵀ = S) (hD : IsUnit (D * Dᵀ)) :
    (F - S * Gᵀ * (D * Dᵀ)⁻¹ * G) * S + S * (F - S * Gᵀ * (D * Dᵀ)⁻¹ * G)ᵀ + C * Cᵀ +
        (S * Gᵀ * (D * Dᵀ)⁻¹ * D) * (S * Gᵀ * (D * Dᵀ)⁻¹ * D)ᵀ =
      F * S + S * Fᵀ - S * Gᵀ * (D * Dᵀ)⁻¹ * G * S + C * Cᵀ := by
  have hRinv : ((D * Dᵀ)⁻¹)ᵀ = (D * Dᵀ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  have h1 : (S * Gᵀ * (D * Dᵀ)⁻¹ * D) * (S * Gᵀ * (D * Dᵀ)⁻¹ * D)ᵀ =
      S * Gᵀ * (D * Dᵀ)⁻¹ * G * S := by
    have : (S * Gᵀ * (D * Dᵀ)⁻¹ * D) * (S * Gᵀ * (D * Dᵀ)⁻¹ * D)ᵀ =
        (S * Gᵀ * (D * Dᵀ)⁻¹ * (D * Dᵀ)) * ((D * Dᵀ)⁻¹ * G * S) := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hS, hRinv, Matrix.mul_assoc]
    rw [this, gain_mul_eq S G D hD]
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.transpose_sub]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hS, hRinv, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_assoc]
  abel

end AnalysisBase.Stochastic
