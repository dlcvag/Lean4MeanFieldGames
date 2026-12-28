/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Spec.Uniqueness.Basic

/-!
# Differences of partial derivatives and of Laplacians

One shared copy of the identities that `Uniqueness/StationaryDensity.lean`, `StationaryValue.lean`,
`TimeDependentComparison.lean` and `TimeDependent.lean` each proved privately:

* `MFG.Uniqueness.partialDeriv_fun_sub`: `∂ᵢ(f - g) = ∂ᵢ f - ∂ᵢ g` for `C¹` functions.
* `MFG.Uniqueness.spatialLaplacian_fun_sub`: `Δ(u₁ - u₂) = Δu₁ - Δu₂` for `C²` functions.
-/

open scoped ContDiff
open AnalysisBase.Domains

namespace MFG.Uniqueness

/-- The partial derivative of a difference of `C¹` functions. -/
theorem partialDeriv_fun_sub {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun y => f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  unfold partialDeriv
  rw [fderiv_fun_sub (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x),
    ContinuousLinearMap.sub_apply]

/-- The spatial Laplacian of a difference of `C²` functions. -/
theorem spatialLaplacian_fun_sub {d : ℕ} {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂) (x : EuclideanSpace ℝ (Fin d)) :
    spatialLaplacian (fun y => u₁ y - u₂ y) x =
      spatialLaplacian u₁ x - spatialLaplacian u₂ x := by
  have hdu₁ (i : Fin d) : ContDiff ℝ 1 (partialDeriv i u₁) :=
    (hu₁.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hdu₂ (i : Fin d) : ContDiff ℝ 1 (partialDeriv i u₂) :=
    (hu₂.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  unfold spatialLaplacian
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have heq : partialDeriv i (fun y => u₁ y - u₂ y) =
      fun y => partialDeriv i u₁ y - partialDeriv i u₂ y :=
    funext fun y => partialDeriv_fun_sub (hu₁.of_le one_le_two) (hu₂.of_le one_le_two) i y
  rw [heq, partialDeriv_fun_sub (hdu₁ i) (hdu₂ i) i x]

end MFG.Uniqueness
