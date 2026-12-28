/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Quadratic barrier calculus and drift vectors

Helpers shared by the elliptic and parabolic whole-space comparison proofs
(`PDEBase.Elliptic.WholeSpaceComparison`, `PDEBase.Parabolic.WholeSpaceComparison`).

* `PDEBase.hasFDerivAt_quad`, `fderiv_quad_apply`, `fderiv_fderiv_quad_apply`, `contDiff_quad`: the
  first and second derivatives of the spatial quadratic barrier `y ↦ κ (1 + ‖y‖²)` on
  `EuclideanSpace ℝ (Fin n)`.
* `PDEBase.fderiv_fderiv_sub_apply'`: the second derivative of a difference of `C²` functions.
* `PDEBase.inner_gradient_eq`: `⟪∇ f x, v⟫ = f'(x) v`.
* `PDEBase.exists_drift_vector`: a vector `c` of norm at most `max L 0` with `⟪P - Q, c⟫ = d`
  whenever `|d| ≤ L ‖P - Q‖`, on any real inner-product space.
-/

open InnerProductSpace
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase

/-- The Fréchet derivative of the quadratic `y ↦ κ (1 + ‖y‖²)`. -/
theorem hasFDerivAt_quad {n : ℕ} (κ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => κ * (1 + ‖y‖ ^ 2))
      ((2 * κ) • innerSL ℝ x) x := by
  have hnsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => ‖z‖ ^ 2)
      (2 • innerSL ℝ x) x := by
    simpa using (hasFDerivAt_id x).norm_sq
  exact ((hnsq.const_add 1).const_mul κ).congr_fderiv (by
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
    ring)

/-- The first derivative of the quadratic barrier applied to `v`. -/
theorem fderiv_quad_apply {n : ℕ} (κ : ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => κ * (1 + ‖y‖ ^ 2)) x v = 2 * κ * ⟪x, v⟫ := by
  rw [(hasFDerivAt_quad κ x).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]

/-- The second derivative of the quadratic barrier is `2 κ ‖e‖²` on the diagonal. -/
theorem fderiv_fderiv_quad_apply {n : ℕ} (κ : ℝ) (x e : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => κ * (1 + ‖y‖ ^ 2))) x e e =
      2 * κ * ⟪e, e⟫ := by
  have hf : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => κ * (1 + ‖y‖ ^ 2)) =
      fun z => (2 * κ) • innerSL ℝ z :=
    funext fun z => (hasFDerivAt_quad κ z).fderiv
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => innerSL ℝ z)
      ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) x :=
    (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.hasFDerivAt.comp
      x (hasFDerivAt_id x)
  have h3 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => (2 * κ) • innerSL ℝ z)
      ((2 * κ) • ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) x :=
    h2.const_smul (2 * κ)
  rw [hf, h3.fderiv]
  simp

/-- The quadratic barrier is smooth. -/
theorem contDiff_quad {n : ℕ} (κ : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun y : EuclideanSpace ℝ (Fin n) => κ * (1 + ‖y‖ ^ 2)) :=
  contDiff_const.mul (contDiff_const.add (contDiff_id.norm_sq ℝ))

/-- The second derivative of a difference of `C²` functions. -/
theorem fderiv_fderiv_sub_apply' {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x ξ η : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun z => f z - g z)) x ξ η =
      fderiv ℝ (fderiv ℝ f) x ξ η - fderiv ℝ (fderiv ℝ g) x ξ η := by
  have hfd1 : fderiv ℝ (fun z => f z - g z) = fun z => fderiv ℝ f z - fderiv ℝ g z := by
    ext z v
    rw [fderiv_fun_sub (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  have df2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.contDiffAt.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  have dg2 : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.contDiffAt.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  have h2 : HasFDerivAt (fun z => fderiv ℝ f z - fderiv ℝ g z)
      (fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x) x :=
    df2.hasFDerivAt.sub dg2.hasFDerivAt
  rw [hfd1, h2.fderiv]
  rfl

/-- `⟪∇ f x, v⟫ = f'(x) v`. -/
theorem inner_gradient_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (x v : E) : ⟪gradient f x, v⟫ = fderiv ℝ f x v := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]

/-- A vector `c` of norm at most `max L 0` with `⟪P - Q, c⟫ = d`, when `|d| ≤ L ‖P - Q‖`. -/
theorem exists_drift_vector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P Q : E) (d L : ℝ) (hd : |d| ≤ L * ‖P - Q‖) :
    ∃ c : E, ‖c‖ ≤ max L 0 ∧ ⟪P - Q, c⟫ = d := by
  by_cases hPQ : P = Q
  · subst hPQ
    refine ⟨0, by simp, ?_⟩
    have : |d| ≤ 0 := by simpa using hd
    simpa using (abs_nonpos_iff.mp this).symm
  · have hn : 0 < ‖P - Q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hPQ)
    refine ⟨(d / ‖P - Q‖ ^ 2) • (P - Q), ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ ‖P - Q‖ ^ 2)]
      have : |d| / ‖P - Q‖ ^ 2 * ‖P - Q‖ = |d| / ‖P - Q‖ := by field_simp
      rw [this, div_le_iff₀ hn]
      exact hd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn.le)
    · rw [inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp

end PDEBase
