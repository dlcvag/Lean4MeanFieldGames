/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.WithDensityIntegral

/-!
# Multiplying a finite signed measure by a bounded function

For a finite signed measure `σ` and a bounded measurable `f`, Mathlib's
`VectorMeasure.withDensity σ f (lsmul ℝ ℝ)` is the signed measure `f σ`. We prove the
associativity of the integral,

`∫ᵛ φ ∂•(f σ) = ∫ᵛ f φ ∂•σ`  for `φ` bounded measurable,

which Mathlib does not state. The proof passes to the Jordan decomposition `σ = ν₁ - ν₂`.

* `AnalysisBase.BoundedVariation.withDensity_toSignedMeasure`
* `AnalysisBase.BoundedVariation.withDensity_sub`
* `AnalysisBase.BoundedVariation.integral_withDensity_signed`
* `AnalysisBase.BoundedVariation.variation_withDensity_le`
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

section Density

variable {X : Type*} [MeasurableSpace X]

/-- On a finite positive measure, Mathlib's density with respect to the signed measure is the
density with respect to the measure. -/
theorem withDensity_toSignedMeasure (ν : Measure X) [IsFiniteMeasure ν] {f : X → ℝ}
    (hf : Integrable f ν) :
    VectorMeasure.withDensity ν.toSignedMeasure f (ContinuousLinearMap.lsmul ℝ ℝ) =
      ν.withDensityᵥ f := by
  have hi : ν.toSignedMeasure.Integrable f := by
    change Integrable f ν.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]; exact hf
  ext s hs
  rw [VectorMeasure.withDensity_apply hi, withDensityᵥ_apply hf hs]
  have := VectorMeasure.setIntegral_toSignedMeasure (μ := ν) (f := f) hs
  rw [← lsmul_real_flip]
  exact this

/-- The density operation is additive in the measure. -/
theorem withDensity_sub (σ₁ σ₂ : SignedMeasure X) {f : X → ℝ} (h₁ : σ₁.Integrable f)
    (h₂ : σ₂.Integrable f) :
    VectorMeasure.withDensity (σ₁ - σ₂) f (ContinuousLinearMap.lsmul ℝ ℝ) =
      VectorMeasure.withDensity σ₁ f (ContinuousLinearMap.lsmul ℝ ℝ) -
        VectorMeasure.withDensity σ₂ f (ContinuousLinearMap.lsmul ℝ ℝ) := by
  have h12 : (σ₁ - σ₂).Integrable f := h₁.sub_vectorMeasure h₂
  ext s hs
  rw [VectorMeasure.withDensity_apply h12, VectorMeasure.sub_apply,
    VectorMeasure.withDensity_apply h₁, VectorMeasure.withDensity_apply h₂,
    VectorMeasure.restrict_sub]
  exact VectorMeasure.integral_sub_vectorMeasure h₁.restrict h₂.restrict

/-- The integral against the difference of two finite positive measures. -/
theorem integral_sub_toSignedMeasure (ν₁ ν₂ : Measure X) [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂] {φ : X → ℝ} (h₁ : Integrable φ ν₁) (h₂ : Integrable φ ν₂) :
    ∫ᵛ x, φ x ∂•(ν₁.toSignedMeasure - ν₂.toSignedMeasure) =
      (∫ x, φ x ∂ν₁) - ∫ x, φ x ∂ν₂ := by
  have i1 : ν₁.toSignedMeasure.Integrable φ := by
    change Integrable φ ν₁.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]; exact h₁
  have i2 : ν₂.toSignedMeasure.Integrable φ := by
    change Integrable φ ν₂.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]; exact h₂
  rw [VectorMeasure.integral_sub_vectorMeasure i1 i2]
  have e1 := VectorMeasure.integral_toSignedMeasure (μ := ν₁) (f := φ)
  have e2 := VectorMeasure.integral_toSignedMeasure (μ := ν₂) (f := φ)
  rw [← lsmul_real_flip, e1, e2]

/-- A signed measure is the difference of its two Jordan parts, both finite measures. -/
theorem exists_jordan (σ : SignedMeasure X) :
    ∃ (ν₁ ν₂ : Measure X) (_ : IsFiniteMeasure ν₁) (_ : IsFiniteMeasure ν₂),
      σ = ν₁.toSignedMeasure - ν₂.toSignedMeasure := by
  refine ⟨σ.toJordanDecomposition.posPart, σ.toJordanDecomposition.negPart, inferInstance,
    inferInstance, ?_⟩
  have := SignedMeasure.toSignedMeasure_toJordanDecomposition σ
  rw [JordanDecomposition.toSignedMeasure] at this
  exact this.symm

/-- **Associativity of the integral.** For a finite signed measure `σ`, a function `f` bounded and
measurable, and `φ` bounded and measurable,
`∫ᵛ φ ∂•(f σ) = ∫ᵛ f φ ∂•σ`, where `f σ` is `VectorMeasure.withDensity σ f lsmul`. -/
theorem integral_withDensity_signed (σ : SignedMeasure X) {f φ : X → ℝ} (hfm : Measurable f)
    (hφm : Measurable φ) {L M : ℝ} (hL : ∀ x, ‖f x‖ ≤ L) (hM : ∀ x, ‖φ x‖ ≤ M) :
    (VectorMeasure.withDensity σ f (ContinuousLinearMap.lsmul ℝ ℝ)).Integrable φ ∧
    ∫ᵛ x, φ x ∂•(VectorMeasure.withDensity σ f (ContinuousLinearMap.lsmul ℝ ℝ)) =
      ∫ᵛ x, f x * φ x ∂•σ := by
  obtain ⟨ν₁, ν₂, h₁, h₂, rfl⟩ := exists_jordan σ
  have hf1 : Integrable f ν₁ := Integrable.of_bound hfm.aestronglyMeasurable L
    (Eventually.of_forall hL)
  have hf2 : Integrable f ν₂ := Integrable.of_bound hfm.aestronglyMeasurable L
    (Eventually.of_forall hL)
  have hfp1 : Integrable (fun x => f x * φ x) ν₁ := Integrable.of_bound
    (hfm.mul hφm).aestronglyMeasurable (L * M) (Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul (hL x) (hM x) (norm_nonneg _) ((norm_nonneg _).trans (hL x)))
  have hfp2 : Integrable (fun x => f x * φ x) ν₂ := Integrable.of_bound
    (hfm.mul hφm).aestronglyMeasurable (L * M) (Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul (hL x) (hM x) (norm_nonneg _) ((norm_nonneg _).trans (hL x)))
  have i1 : ν₁.toSignedMeasure.Integrable f := by
    change Integrable f ν₁.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]; exact hf1
  have i2 : ν₂.toSignedMeasure.Integrable f := by
    change Integrable f ν₂.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]; exact hf2
  rw [withDensity_sub _ _ i1 i2, withDensity_toSignedMeasure ν₁ hf1,
    withDensity_toSignedMeasure ν₂ hf2]
  have hφ1 : (ν₁.withDensityᵥ f).Integrable φ :=
    integrable_withDensityᵥ_bounded hf1 hφm.aestronglyMeasurable (Eventually.of_forall hM)
  have hφ2 : (ν₂.withDensityᵥ f).Integrable φ :=
    integrable_withDensityᵥ_bounded hf2 hφm.aestronglyMeasurable (Eventually.of_forall hM)
  refine ⟨hφ1.sub_vectorMeasure hφ2, ?_⟩
  rw [VectorMeasure.integral_sub_vectorMeasure hφ1 hφ2,
    integral_withDensityᵥ_bounded hf1 hφm.aestronglyMeasurable (Eventually.of_forall hM),
    integral_withDensityᵥ_bounded hf2 hφm.aestronglyMeasurable (Eventually.of_forall hM),
    integral_sub_toSignedMeasure ν₁ ν₂ hfp1 hfp2]
  simp only [mul_comm]

end Density

end

end AnalysisBase.BoundedVariation
