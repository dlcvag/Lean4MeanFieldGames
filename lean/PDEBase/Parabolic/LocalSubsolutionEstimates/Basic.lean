/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Elementary calculus facts on `ℝⁿ` for local parabolic estimates

Small facts about the gradient and Laplacian of a function on `EuclideanSpace ℝ (Fin n)` that the
cutoff and mean-value files of this folder use: the Laplacian as a sum of second directional
derivatives, and vanishing of derivatives where a function vanishes near a point.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace Gradient Laplacian

noncomputable section

namespace PDEBase.Parabolic.LocalSubsolutionEstimates

/-- Coordinate absolute value is bounded by Euclidean `L²` norm. -/
lemma euc_coord_abs_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : |x i| ≤ ‖x‖ := by
  have hsq : |x i| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs] using
      Finset.single_le_sum (f := fun j : Fin n ↦ ‖x j‖ ^ 2)
        (fun j _ ↦ sq_nonneg (‖x j‖)) (Finset.mem_univ i)
  nlinarith [abs_nonneg (x i), norm_nonneg x]

/-- The Laplacian on `ℝⁿ` is the sum of the second derivatives in the coordinate directions. -/
lemma laplacian_eq_sum_fderiv_fderiv {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (_hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    Laplacian.laplacian f x =
      ∑ i : Fin n, fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply]
  simp [EuclideanSpace.basisFun_apply]

lemma fderiv_eq_zero_of_eventually_zero {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin n) → F} {y : EuclideanSpace ℝ (Fin n)}
    (hf : f =ᶠ[𝓝 y] 0) : fderiv ℝ f y = 0 := by
  rw [hf.fderiv_eq]
  change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : F)) y = 0
  simp

lemma eventually_fderiv_zero_of_eventually_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hf : f =ᶠ[𝓝 y] 0) : fderiv ℝ f =ᶠ[𝓝 y] 0 := by
  obtain ⟨U, hU_sub, hU_open, hyU⟩ := _root_.mem_nhds_iff.mp hf
  filter_upwards [hU_open.mem_nhds hyU] with z hz
  exact fderiv_eq_zero_of_eventually_zero (eventually_of_mem (hU_open.mem_nhds hz) hU_sub)

lemma gradient_eq_zero_of_eventually_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hf : f =ᶠ[𝓝 y] 0) : gradient f y = 0 := by
  rw [gradient, fderiv_eq_zero_of_eventually_zero hf, map_zero]

lemma laplacian_eq_zero_of_eventually_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hf : f =ᶠ[𝓝 y] 0) : Laplacian.laplacian f y = 0 := by
  have hfd := eventually_fderiv_zero_of_eventually_zero hf
  have hfd2 : fderiv ℝ (fderiv ℝ f) y = 0 := by
    rw [hfd.fderiv_eq]
    change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) y = 0
    simp
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) y :=
    ((differentiableAt_const (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).congr_of_eventuallyEq hfd)
  rw [laplacian_eq_sum_fderiv_fderiv hdiff]
  simp [hfd2]

lemma contDiffAt_gradient_two {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) : ContDiffAt ℝ 1 (gradient u) x := by
  have heq : gradient u =
      ((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv.toContinuousLinearMap) ∘
      fderiv ℝ u :=
    funext fun y ↦ by simp [gradient]
  rw [heq]
  have hdual : ContDiffAt ℝ 1
      ((InnerProductSpace.toDual ℝ
          (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      (fderiv ℝ u x) :=
    ContinuousLinearMap.contDiff _ |>.contDiffAt
  exact hdual.comp x (hu.fderiv_right (by norm_num))

/-- Clamps a real scalar to `[0, 1]`. -/
def unitClamp (u : ℝ) : ℝ :=
  max (min u 1) 0

lemma unitClamp_eq (u : ℝ) : unitClamp u = max (min u 1) 0 := rfl

lemma continuous_unitClamp : Continuous unitClamp := by
  unfold unitClamp
  fun_prop

end PDEBase.Parabolic.LocalSubsolutionEstimates

end
