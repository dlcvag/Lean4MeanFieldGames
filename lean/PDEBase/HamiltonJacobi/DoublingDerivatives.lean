/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Derivatives of the test functions of the comparison argument

The penalty terms `‖x - y‖² / ε² + ε ‖x‖²` of the doubling-of-variables argument for
Hamilton–Jacobi comparison, differentiated in each variable, with the derivative of a time shift and
the identification of the Riesz map with `innerSL`.

## Main declarations

* `PDEBase.HamiltonJacobi.hasFDerivAt_doubling_x`
* `PDEBase.HamiltonJacobi.hasFDerivAt_doubling_y`
* `PDEBase.HamiltonJacobi.hasFDerivAt_timeShift`
* `PDEBase.HamiltonJacobi.toDual_eq_innerSL`
-/

set_option autoImplicit false

open Set Filter Topology Metric ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- Derivative of `x ↦ ‖x - y₀‖² / ε² + ε ‖x‖²` at `x₀`. -/
lemma hasFDerivAt_doubling_x {n : ℕ} (ε : ℝ)
    (x₀ y₀ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => ‖x - y₀‖ ^ 2 / ε ^ 2 + ε * ‖x‖ ^ 2)
      (innerSL ℝ ((2 / ε ^ 2) • (x₀ - y₀) + (2 * ε) • x₀)) x₀ := by
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => x - y₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x₀ :=
    ((hasFDerivAt_id x₀).sub (hasFDerivAt_const y₀ x₀)).congr_fderiv (by simp)
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => ‖x - y₀‖ ^ 2 / ε ^ 2)
      ((ε ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ (x₀ - y₀))) x₀ := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin n) => ‖x - y₀‖ ^ 2 / ε ^ 2) =
        fun x => (ε ^ 2)⁻¹ * ‖x - y₀‖ ^ 2 := by
      ext x; rw [div_eq_inv_mul]
    rw [hfun]
    have hsq := h1.norm_sq.const_mul (ε ^ 2)⁻¹
    refine hsq.congr_fderiv ?_
    ext w
    simp [two_smul]
  have h3 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => ε * ‖x‖ ^ 2)
      (ε • ((2 : ℝ) • innerSL ℝ x₀)) x₀ := by
    have hsq := (hasFDerivAt_id x₀).norm_sq.const_mul ε
    refine hsq.congr_fderiv ?_
    ext w
    simp [two_smul]
  refine (h2.add h3).congr_fderiv ?_
  ext w
  simp [div_eq_inv_mul]
  ring

/-- Derivative of `y ↦ -(‖x₀ - y‖² / ε²) - ε ‖y‖²` at `y₀`. -/
lemma hasFDerivAt_doubling_y {n : ℕ} (ε : ℝ)
    (x₀ y₀ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => -(‖x₀ - y‖ ^ 2 / ε ^ 2) - ε * ‖y‖ ^ 2)
      (innerSL ℝ ((2 / ε ^ 2) • (x₀ - y₀) - (2 * ε) • y₀)) y₀ := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y - x₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y₀ :=
    ((hasFDerivAt_id y₀).sub (hasFDerivAt_const x₀ y₀)).congr_fderiv (by simp)
  have hnorm_eq : (fun y : EuclideanSpace ℝ (Fin n) => -(‖x₀ - y‖ ^ 2 / ε ^ 2)) =
      fun y => -((ε ^ 2)⁻¹ * ‖y - x₀‖ ^ 2) := by
    ext y
    rw [norm_sub_rev, div_eq_inv_mul]
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => -(‖x₀ - y‖ ^ 2 / ε ^ 2))
      (-((ε ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ (y₀ - x₀)))) y₀ := by
    rw [hnorm_eq]
    have hsq := (h1.norm_sq.const_mul (ε ^ 2)⁻¹).neg
    refine hsq.congr_fderiv ?_
    ext w
    simp [two_smul]
  have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => ε * ‖y‖ ^ 2)
      (ε • ((2 : ℝ) • innerSL ℝ y₀)) y₀ := by
    have hsq := (hasFDerivAt_id y₀).norm_sq.const_mul ε
    refine hsq.congr_fderiv ?_
    ext w
    simp [two_smul]
  refine (h2.sub h3).congr_fderiv ?_
  ext w
  simp [div_eq_inv_mul]
  ring

/-- The derivative of the time shift `(t, x) ↦ (t - s, x)` is the identity. -/
lemma hasFDerivAt_timeShift {d : ℕ} (s : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => (q.1 - s, q.2))
      (ContinuousLinearMap.id ℝ (ℝ × EuclideanSpace ℝ (Fin d))) p :=
  ((hasFDerivAt_fst.sub_const s).prodMk hasFDerivAt_snd).congr_fderiv (by ext <;> simp)

/-- The Riesz map of `ℝⁿ` sends `v` to the functional `⟪v, ·⟫`. -/
lemma toDual_eq_innerSL {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v = innerSL ℝ v := rfl

end PDEBase.HamiltonJacobi

end
