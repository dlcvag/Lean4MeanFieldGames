/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The Laplacian, gradient and inner product on Euclidean space in coordinates

On `EuclideanSpace ℝ (Fin n)`, Mathlib's Laplacian `Δ u x` is the sum of the pure second
Fréchet derivatives of `u` at `x` along the standard basis vectors `EuclideanSpace.single i 1`.

## Main results

* `PDEBase.laplacian_eq_sum_fderiv_euclidean`: the coordinate formula for `Δ u x`.
* `PDEBase.gradient_apply_eq_fderiv_single`: the coordinates of the gradient.
* `PDEBase.inner_euclid_eq_sum`: the inner product as a sum over coordinates.
-/

open InnerProductSpace Laplacian

namespace PDEBase

/-- On `EuclideanSpace ℝ (Fin n)`, Mathlib's Laplacian `Δ u x` equals the sum of the pure second
directional Fréchet derivatives along the standard basis vectors `EuclideanSpace.single i 1`. -/
theorem laplacian_eq_sum_fderiv_euclidean {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Δ u x = ∑ i : Fin n,
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]

/-- The `j`-th coordinate of the gradient is the derivative along the `j`-th basis vector. -/
lemma gradient_apply_eq_fderiv_single {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    gradient u y j = fderiv ℝ u y (EuclideanSpace.single j 1) := by
  rw [← EuclideanSpace.inner_basisFun_real, inner_gradient_left, EuclideanSpace.basisFun_apply]

/-- The inner product of `ℝᵈ` as a sum over coordinates. -/
lemma inner_euclid_eq_sum {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ v w = ∑ i : Fin d, v i * w i := by
  simp [PiLp.inner_apply, mul_comm]

end PDEBase
