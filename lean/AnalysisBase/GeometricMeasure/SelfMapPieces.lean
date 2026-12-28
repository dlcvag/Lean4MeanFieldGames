/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.GeometricMeasure.InjectiveDerivativeDecomposition
import AnalysisBase.GeometricMeasure.LipschitzInverseDerivative

/-!
# Pieces for the decomposition of a Lipschitz self-map

Evans and Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Lemma 3.6 (p. 132). This file collects what the proof needs about a single piece `D` and
symmetric automorphism `S`: the conclusions (ii) and (iii) of the lemma, together with
measurability of `D` and differentiability of `h` on `D`, are packaged as `IsGoodSelfPiece`, and
pass to measurable subsets (`IsGoodSelfPiece.mono`). We also record that the inverse of a
symmetric automorphism is symmetric, and `|det R⁻¹| = |det R|⁻¹`, and that
`D g(f x) ∘ D f(x) = id` gives `|det D g| |det D f| = 1`.
-/

open MeasureTheory Metric Set Module
open scoped NNReal

namespace AnalysisBase.GeometricMeasure

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The conclusions (ii) and (iii) of Lemma 3.6 for one piece `D` and one symmetric automorphism
`S`, with the measurability of `D` and the differentiability of `h` on `D`. -/
def IsGoodSelfPiece (h : 𝔼 → 𝔼) (t : ℝ≥0) (D : Set 𝔼) (S : 𝔼 ≃L[ℝ] 𝔼) : Prop :=
  MeasurableSet D ∧ Set.InjOn h D ∧ LinearMap.IsSymmetric ((S : 𝔼 →L[ℝ] 𝔼) : 𝔼 →ₗ[ℝ] 𝔼) ∧
    LipschitzOnWith t (S.symm ∘ h) D ∧
    LipschitzOnWith t (Function.invFunOn h D ∘ S) (S ⁻¹' (h '' D)) ∧
    ∀ x ∈ D, DifferentiableAt ℝ h x ∧
      ((t : ℝ) ^ n)⁻¹ * |LinearMap.det ((S : 𝔼 →L[ℝ] 𝔼) : 𝔼 →ₗ[ℝ] 𝔼)| ≤
          (fderiv ℝ h x : 𝔼 →ₗ[ℝ] 𝔼).normDet ∧
        (fderiv ℝ h x : 𝔼 →ₗ[ℝ] 𝔼).normDet ≤
          (t : ℝ) ^ n * |LinearMap.det ((S : 𝔼 →L[ℝ] 𝔼) : 𝔼 →ₗ[ℝ] 𝔼)|

/-- Properties of a piece pass to a measurable subset (with the same `S`). -/
theorem IsGoodSelfPiece.mono {h : 𝔼 → 𝔼} {t : ℝ≥0} {D D' : Set 𝔼} {S : 𝔼 ≃L[ℝ] 𝔼}
    (hD : IsGoodSelfPiece h t D S) (hD' : D' ⊆ D) (hm : MeasurableSet D') :
    IsGoodSelfPiece h t D' S := by
  obtain ⟨-, hinj, hsym, hl1, hl2, hJ⟩ := hD
  refine ⟨hm, hinj.mono hD', hsym, hl1.mono hD', ?_, fun x hx => hJ x (hD' hx)⟩
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
  have hy' : y ∈ S ⁻¹' (h '' D) := preimage_mono (image_mono hD') hy
  have hz' : z ∈ S ⁻¹' (h '' D) := preimage_mono (image_mono hD') hz
  obtain ⟨u, hu, hyu⟩ := hy
  obtain ⟨w, hw, hzw⟩ := hz
  have e1 : Function.invFunOn h D (h u) = u := hinj.leftInvOn_invFunOn (hD' hu)
  have e2 : Function.invFunOn h D' (h u) = u := (hinj.mono hD').leftInvOn_invFunOn hu
  have e3 : Function.invFunOn h D (h w) = w := hinj.leftInvOn_invFunOn (hD' hw)
  have e4 : Function.invFunOn h D' (h w) = w := (hinj.mono hD').leftInvOn_invFunOn hw
  have := hl2.dist_le_mul y hy' z hz'
  simp only [Function.comp] at this ⊢
  rw [← hyu, ← hzw] at this ⊢
  simpa only [e1, e2, e3, e4] using this

/-- The inverse of a symmetric automorphism is symmetric. -/
theorem isSymmetric_symm {S : 𝔼 ≃L[ℝ] 𝔼}
    (hS : LinearMap.IsSymmetric ((S : 𝔼 →L[ℝ] 𝔼) : 𝔼 →ₗ[ℝ] 𝔼)) :
    LinearMap.IsSymmetric ((S.symm : 𝔼 →L[ℝ] 𝔼) : 𝔼 →ₗ[ℝ] 𝔼) := by
  intro x y
  have h := hS (S.symm x) (S.symm y)
  simpa using h.symm

/-- `|det S⁻¹| = |det S|⁻¹`. -/
theorem abs_det_symm (S : 𝔼 ≃L[ℝ] 𝔼) :
    |LinearMap.det ((S.symm : 𝔼 →L[ℝ] 𝔼) : 𝔼 →ₗ[ℝ] 𝔼)| =
      |LinearMap.det ((S : 𝔼 →L[ℝ] 𝔼) : 𝔼 →ₗ[ℝ] 𝔼)|⁻¹ := by
  have h : LinearMap.det ((S : 𝔼 →L[ℝ] 𝔼) : 𝔼 →ₗ[ℝ] 𝔼) *
      LinearMap.det ((S.symm : 𝔼 →L[ℝ] 𝔼) : 𝔼 →ₗ[ℝ] 𝔼) = 1 := by
    rw [← LinearMap.det_comp]
    have : ((S : 𝔼 →L[ℝ] 𝔼) : 𝔼 →ₗ[ℝ] 𝔼) ∘ₗ ((S.symm : 𝔼 →L[ℝ] 𝔼) : 𝔼 →ₗ[ℝ] 𝔼) =
        LinearMap.id := by ext v; simp
    rw [this, LinearMap.det_id]
  have h2 := congrArg abs h
  rw [abs_mul, abs_one] at h2
  exact eq_inv_of_mul_eq_one_right h2

/-- `|det S| ≠ 0` for an automorphism. -/
theorem abs_det_ne_zero (S : 𝔼 ≃L[ℝ] 𝔼) :
    |LinearMap.det ((S : 𝔼 →L[ℝ] 𝔼) : 𝔼 →ₗ[ℝ] 𝔼)| ≠ 0 := by
  intro h0
  have h1 : LinearMap.det ((S : 𝔼 →L[ℝ] 𝔼) : 𝔼 →ₗ[ℝ] 𝔼) *
      LinearMap.det ((S.symm : 𝔼 →L[ℝ] 𝔼) : 𝔼 →ₗ[ℝ] 𝔼) = 1 := by
    rw [← LinearMap.det_comp]
    have : ((S : 𝔼 →L[ℝ] 𝔼) : 𝔼 →ₗ[ℝ] 𝔼) ∘ₗ ((S.symm : 𝔼 →L[ℝ] 𝔼) : 𝔼 →ₗ[ℝ] 𝔼) =
        LinearMap.id := by ext v; simp
    rw [this, LinearMap.det_id]
  have h2 := congrArg abs h1
  rw [abs_mul, h0, zero_mul, abs_one] at h2
  exact zero_ne_one h2

/-- If `A ∘ B = id` then `|det A| |det B| = 1`. -/
theorem abs_det_mul_eq_one {A B : 𝔼 →L[ℝ] 𝔼} (h : A.comp B = ContinuousLinearMap.id ℝ 𝔼) :
    |LinearMap.det (A : 𝔼 →ₗ[ℝ] 𝔼)| * |LinearMap.det (B : 𝔼 →ₗ[ℝ] 𝔼)| = 1 := by
  rw [← abs_mul, ← LinearMap.det_comp]
  have : (A : 𝔼 →ₗ[ℝ] 𝔼) ∘ₗ (B : 𝔼 →ₗ[ℝ] 𝔼) = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    simpa using congrArg (fun C : 𝔼 →L[ℝ] 𝔼 => C v) h
  rw [this, LinearMap.det_id, abs_one]

end AnalysisBase.GeometricMeasure
