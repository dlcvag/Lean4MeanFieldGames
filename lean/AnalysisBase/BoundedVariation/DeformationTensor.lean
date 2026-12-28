/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic

/-! # The strain tensor of a smooth vector potential

For a family `W = (Wᵢ)` of smooth functions on `E d`, the tensor
`Φᵢⱼ = -(∂ⱼWᵢ + ∂ᵢWⱼ - δᵢⱼ ∑ₖ ∂ₖWₖ)` is symmetric and smooth, and its row divergence is
`∑ⱼ ∂ⱼΦᵢⱼ = -ΔWᵢ`. With `Wᵢ = K ⋆ ψᵢ` for a fundamental kernel `K` this is `ψᵢ`: every smooth
compactly supported field is the divergence of a smooth symmetric tensor field. This is the
algebraic core of step 3 (the translation estimate) of the direct proof of compactness of
`BD(Ω) ↪ L¹(Ω)`.

* `strainTensor W i j`: the tensor above.
* `coordDeriv_coordDeriv_comm`: mixed second coordinate derivatives of a smooth function agree.
* `sum_coordDeriv_strainTensor`: `∑ⱼ ∂ⱼ Φᵢⱼ = -∑ⱼ ∂ⱼ ∂ⱼ Wᵢ`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

/-! ### Rules for `coordDeriv` -/

theorem coordDeriv_add {f g : E d → ℝ} {x : E d} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin d) :
    coordDeriv (fun y => f y + g y) j x = coordDeriv f j x + coordDeriv g j x := by
  simp [coordDeriv, fderiv_fun_add hf hg]

theorem coordDeriv_sub {f g : E d → ℝ} {x : E d} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin d) :
    coordDeriv (fun y => f y - g y) j x = coordDeriv f j x - coordDeriv g j x := by
  simp [coordDeriv, fderiv_fun_sub hf hg]

theorem coordDeriv_neg {f : E d → ℝ} {x : E d} (j : Fin d) :
    coordDeriv (fun y => -f y) j x = -coordDeriv f j x := by
  simp [coordDeriv, fderiv_fun_neg]

theorem coordDeriv_const_mul {f : E d → ℝ} {x : E d} (c : ℝ) (hf : DifferentiableAt ℝ f x)
    (j : Fin d) : coordDeriv (fun y => c * f y) j x = c * coordDeriv f j x := by
  simp [coordDeriv, fderiv_const_mul hf]

theorem coordDeriv_sum {ι : Type*} (s : Finset ι) {f : ι → E d → ℝ} {x : E d}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) (j : Fin d) :
    coordDeriv (fun y => ∑ k ∈ s, f k y) j x = ∑ k ∈ s, coordDeriv (f k) j x := by
  simp [coordDeriv, fderiv_fun_sum hf]

/-- A coordinate derivative of a smooth function is smooth. -/
theorem contDiff_coordDeriv {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin d) :
    ContDiff ℝ ∞ (coordDeriv f j) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem differentiable_coordDeriv {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin d) :
    Differentiable ℝ (coordDeriv f j) :=
  (contDiff_coordDeriv hf j).differentiable (by simp)

/-- Mixed second coordinate derivatives of a smooth function commute. -/
theorem coordDeriv_coordDeriv_comm {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin d)
    (x : E d) :
    coordDeriv (fun z => coordDeriv f i z) j x = coordDeriv (fun z => coordDeriv f j z) i x := by
  have h2 : ContDiffAt ℝ 2 f x := (hf.of_le (by simp)).contDiffAt
  have hs := h2.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero) x
  have key : ∀ a b : Fin d, coordDeriv (fun z => coordDeriv f a z) b x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) := by
    intro a b
    simp only [coordDeriv]
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact hs _ _

/-! ### The strain tensor -/

/-- The strain tensor `Φᵢⱼ = -(∂ⱼWᵢ + ∂ᵢWⱼ - δᵢⱼ ∑ₖ ∂ₖWₖ)` of a family `W` of functions. -/
noncomputable def strainTensor (W : Fin d → E d → ℝ) (i j : Fin d) (x : E d) : ℝ :=
  -(coordDeriv (W i) j x + coordDeriv (W j) i x -
    (if i = j then 1 else 0) * ∑ k, coordDeriv (W k) k x)

theorem strainTensor_symm (W : Fin d → E d → ℝ) (i j : Fin d) :
    strainTensor W i j = strainTensor W j i := by
  funext x
  unfold strainTensor
  by_cases h : i = j
  · subst h; rfl
  · have h' : ¬ j = i := fun e => h e.symm
    simp [h, h', add_comm]

/-- The strain tensor of a smooth family is smooth. -/
theorem contDiff_strainTensor {W : Fin d → E d → ℝ} (hW : ∀ i, ContDiff ℝ ∞ (W i))
    (i j : Fin d) : ContDiff ℝ ∞ (strainTensor W i j) := by
  unfold strainTensor
  refine ContDiff.neg (((contDiff_coordDeriv (hW i) j).add (contDiff_coordDeriv (hW j) i)).sub
    (contDiff_const.mul ?_))
  exact ContDiff.sum fun k _ => contDiff_coordDeriv (hW k) k

/-- The row divergence of the strain tensor: `∑ⱼ ∂ⱼ Φᵢⱼ = -∑ⱼ ∂ⱼ ∂ⱼ Wᵢ`. -/
theorem sum_coordDeriv_strainTensor {W : Fin d → E d → ℝ} (hW : ∀ i, ContDiff ℝ ∞ (W i))
    (i : Fin d) (x : E d) :
    ∑ j, coordDeriv (strainTensor W i j) j x =
      -∑ j, coordDeriv (fun z => coordDeriv (W i) j z) j x := by
  have hd : ∀ a b, DifferentiableAt ℝ (coordDeriv (W a) b) x := fun a b =>
    (differentiable_coordDeriv (hW a) b) x
  have hS : ∀ k ∈ (Finset.univ : Finset (Fin d)), DifferentiableAt ℝ
      (fun y => coordDeriv (W k) k y) x := fun k _ => hd k k
  have hterm : ∀ j, coordDeriv (strainTensor W i j) j x =
      -(coordDeriv (fun z => coordDeriv (W i) j z) j x +
        coordDeriv (fun z => coordDeriv (W j) i z) j x -
        (if i = j then 1 else 0) *
          ∑ k, coordDeriv (fun z => coordDeriv (W k) k z) j x) := by
    intro j
    unfold strainTensor
    have hg : DifferentiableAt ℝ (fun y => (if i = j then (1 : ℝ) else 0) *
        ∑ k, coordDeriv (W k) k y) x :=
      (differentiableAt_const _).mul (DifferentiableAt.fun_sum hS)
    rw [coordDeriv_neg, coordDeriv_sub (f := fun y => coordDeriv (W i) j y + coordDeriv (W j) i y)
      (g := fun y => (if i = j then (1 : ℝ) else 0) * ∑ k, coordDeriv (W k) k y)
      ((hd i j).add (hd j i)) hg, coordDeriv_add (hd i j) (hd j i),
      coordDeriv_const_mul _ (DifferentiableAt.fun_sum hS), coordDeriv_sum _ hS]
  simp_rw [hterm]
  simp only [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ j, coordDeriv (fun z => coordDeriv (W j) i z) j x =
      ∑ j, coordDeriv (fun z => coordDeriv (W j) j z) i x :=
    Finset.sum_congr rfl fun j _ => coordDeriv_coordDeriv_comm (hW j) i j x
  have h2 : ∑ j, (if i = j then (1 : ℝ) else 0) *
      ∑ k, coordDeriv (fun z => coordDeriv (W k) k z) j x =
      ∑ k, coordDeriv (fun z => coordDeriv (W k) k z) i x := by
    simp
  have h3 : ∑ k, coordDeriv (fun z => coordDeriv (W k) k z) i x =
      ∑ k, coordDeriv (fun z => coordDeriv (W k) k z) i x := rfl
  rw [h2, h1]
  ring

end AnalysisBase.BoundedVariation
