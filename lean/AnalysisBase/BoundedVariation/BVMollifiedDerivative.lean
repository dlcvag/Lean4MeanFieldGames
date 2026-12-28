/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BVDecompPairing

/-!
# The derivative of a mollified `BV_loc` function

Evans–Gariepy, revised edition, proof of Theorem 6.1, Step 3 (p. 259), the identity
`D f^ε (z) = ∫ η_ε(z - y) d[Df](y)` in the second and third lines of the display for `|g_ε(s)|`.
The printed text uses it without stating it. With the convention `∫ f div φ = -∫ φ · σ dμ`, and
the field `φ(y) = η_ε(z - y) w`, whose divergence is `-Dη_ε(z - y) w`,
`D f^ε(z) w = ∫ f(y) Dη_ε(z - y) w dy = ∫ η_ε(z - y) ⟨w, σ(y)⟩ dμ(y)`.

The kernel `η` is any `C¹` function with compact support. The mollification is
`f ⋆ η = ∫ f(y) η(z - y) dy` (Mathlib's convolution, with `f` on the left).

## Main results

* `fderiv_convolution_kernel_apply`: `D (f ⋆ η)(z) w = ∫ f(y) Dη(z - y) w dy`.
* `div_kernel_field`: the divergence of `y ↦ η(z - y) w` is `-Dη(z - y) w`.
* `BVDecomp.fderiv_convolution_eq`: `D (f ⋆ η)(z) w = ∫ η(z - y) ⟨w, σ(y)⟩ dμ(y)`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Convolution

namespace AnalysisBase.BoundedVariation

variable {d : ℕ} {f : E d → ℝ} {μ : Measure (E d)} {σ g : E d → E d} {N : Set (E d)}

/-- The derivative of the mollification, applied to a vector. -/
theorem fderiv_convolution_kernel_apply {η : E d → ℝ} (hη : ContDiff ℝ 1 η)
    (hηc : HasCompactSupport η) (hf : LocallyIntegrable f volume) (z w : E d) :
    fderiv ℝ (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) z w =
      ∫ y, f y * fderiv ℝ η (z - y) w := by
  have h := hηc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hf hη z
  rw [h.fderiv, convolution_precompR_apply _ hf (hηc.fderiv ℝ)
    (hη.continuous_fderiv one_ne_zero) z w, convolution_def]
  simp

/-- The field `y ↦ η(z - y) w` has divergence `-Dη(z - y) w`. -/
theorem div_kernel_field {η : E d → ℝ} (hη : ContDiff ℝ 1 η) (z w : E d) :
    div (fun y => η (z - y) • w) = fun y => -fderiv ℝ η (z - y) w := by
  ext y
  have hdiff : DifferentiableAt ℝ η (z - y) := (hη.differentiable one_ne_zero) _
  have hcomp : ∀ i : Fin d, HasFDerivAt (fun y => η (z - y) * w i)
      (w i • (fderiv ℝ η (z - y)).comp (-ContinuousLinearMap.id ℝ (E d))) y := by
    intro i
    have h1 : HasFDerivAt (fun y : E d => z - y) (-ContinuousLinearMap.id ℝ (E d)) y :=
      (hasFDerivAt_id y).const_sub z
    have h2 := hdiff.hasFDerivAt.comp y h1
    exact h2.mul_const (w i)
  have e1 : ∀ i : Fin d, coordDeriv (fun y' => (η (z - y') • w) i) i y =
      -(fderiv ℝ η (z - y) (EuclideanSpace.single i 1)) * w i := by
    intro i
    unfold coordDeriv
    have : (fun y' => (η (z - y') • w) i) = fun y' => η (z - y') * w i := by
      ext y'; simp
    rw [this, (hcomp i).fderiv]
    simp [mul_comm]
  simp only [div, e1]
  have : (∑ i, -(fderiv ℝ η (z - y) (EuclideanSpace.single i 1)) * w i) =
      -fderiv ℝ η (z - y) (∑ i, w i • EuclideanSpace.single i (1 : ℝ)) := by
    simp [map_sum, Finset.sum_neg_distrib, mul_comm]
  rw [this]
  have hw : (∑ i, w i • EuclideanSpace.single i (1 : ℝ)) = w := by
    simpa using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w
  rw [hw]

/-- **The mollified derivative** (the identity of the second and third lines of the display on
p. 259 of Evans–Gariepy): `D (f ⋆ η)(z) w = ∫ η(z - y) ⟨w, σ(y)⟩ dμ(y)`. -/
theorem BVDecomp.fderiv_convolution_eq (h : BVDecomp f μ σ g N) {η : E d → ℝ}
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (z w : E d) :
    fderiv ℝ (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) z w =
      ∫ y, η (z - y) * inner ℝ w (σ y) ∂μ := by
  rw [fderiv_convolution_kernel_apply hη hηc h.hfloc z w]
  have hφ : ContDiff ℝ 1 (fun y : E d => η (z - y) • w) :=
    (hη.comp (contDiff_const.sub contDiff_id)).smul contDiff_const
  have hφc : HasCompactSupport (fun y : E d => η (z - y) • w) :=
    (hηc.comp_homeomorph (Homeomorph.subLeft z)).smul_right
  have := h.hrep _ hφ hφc
  simp only [div_kernel_field hη, mul_neg, integral_neg, real_inner_smul_left, neg_inj] at this
  exact this

end AnalysisBase.BoundedVariation
