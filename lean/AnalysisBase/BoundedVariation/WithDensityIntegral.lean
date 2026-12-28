/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Integrals against a signed measure with density

For a finite measure `μ`, an integrable `f` and an almost-everywhere bounded, almost-everywhere
measurable `φ`, the vector-measure integral of `φ` against the signed measure `μ.withDensityᵥ f` is
the ordinary integral `∫ φ f dμ`.

* `AnalysisBase.BoundedVariation.integral_withDensityᵥ_bounded`: the integrability of `φ`
  against `μ.withDensityᵥ f` and the identity `∫ᵛ φ ∂•(μ.withDensityᵥ f) = ∫ φ f dμ`.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal

namespace AnalysisBase.BoundedVariation

theorem lsmul_real_flip :
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip =
      ContinuousLinearMap.lsmul ℝ ℝ := by
  refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
  simp [mul_comm]

/-- A bounded measurable function is integrable against a signed measure with density. -/
theorem integrable_withDensityᵥ_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f φ : X → ℝ} (hf : Integrable f μ) (hφ : AEStronglyMeasurable φ μ)
    {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C) : (μ.withDensityᵥ f).Integrable φ := by
  have hvar := Measure.variation_withDensityᵥ hf
  have hfin : IsFiniteMeasure (μ.withDensity fun x => ‖f x‖ₑ) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hf.2⟩
  change Integrable φ (μ.withDensityᵥ f).variation
  rw [hvar]
  exact Integrable.of_bound (hφ.mono_ac (withDensity_absolutelyContinuous μ _)) C
    ((withDensity_absolutelyContinuous μ _).ae_le hC)

/-- **Integral against a signed measure with density.** -/
theorem integral_withDensityᵥ_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f φ : X → ℝ} (hf : Integrable f μ) (hφ : AEStronglyMeasurable φ μ)
    {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C) :
    ∫ᵛ x, φ x ∂•(μ.withDensityᵥ f) = ∫ x, φ x * f x ∂μ := by
  have hp := isFiniteMeasure_withDensity_ofReal (μ := μ) hf.2
  have hn := isFiniteMeasure_withDensity_ofReal (μ := μ) hf.neg.2
  set νp : Measure X := μ.withDensity fun x => ENNReal.ofReal (f x) with hνp
  set νn : Measure X := μ.withDensity fun x => ENNReal.ofReal (-f x) with hνn
  have hdecomp := withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hf
  have hint_p : (νp.toSignedMeasure).Integrable φ := by
    change Integrable φ νp.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    exact Integrable.of_bound (hφ.mono_ac (withDensity_absolutelyContinuous μ _)) C
      ((withDensity_absolutelyContinuous μ _).ae_le hC)
  have hint_n : (νn.toSignedMeasure).Integrable φ := by
    change Integrable φ νn.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    exact Integrable.of_bound (hφ.mono_ac (withDensity_absolutelyContinuous μ _)) C
      ((withDensity_absolutelyContinuous μ _).ae_le hC)
  rw [hdecomp, VectorMeasure.integral_sub_vectorMeasure hint_p hint_n]
  have e1 : ∀ ν : Measure X, [IsFiniteMeasure ν] →
      ∫ᵛ x, φ x ∂•ν.toSignedMeasure = ∫ x, φ x ∂ν := fun ν _ => by
    rw [← lsmul_real_flip]
    exact VectorMeasure.integral_toSignedMeasure
  rw [e1 νp, e1 νn]
  have hpm : AEMeasurable (fun x => ENNReal.ofReal (f x)) μ :=
    hf.1.aemeasurable.ennreal_ofReal
  have hnm : AEMeasurable (fun x => ENNReal.ofReal (-f x)) μ :=
    hf.1.neg.aemeasurable.ennreal_ofReal
  rw [hνp, hνn, integral_withDensity_eq_integral_toReal_smul₀ hpm
      (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀ hnm
      (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  have hbp : Integrable (fun x => (ENNReal.ofReal (f x)).toReal • φ x) μ := by
    have : Integrable (fun x => max (f x) 0) μ := hf.pos_part
    refine (this.mul_bdd hφ hC).congr ?_
    exact Filter.Eventually.of_forall fun x => by simp [ENNReal.toReal_ofReal', mul_comm]
  have hbn : Integrable (fun x => (ENNReal.ofReal (-f x)).toReal • φ x) μ := by
    have : Integrable (fun x => max (-f x) 0) μ := hf.neg_part
    refine (this.mul_bdd hφ hC).congr ?_
    exact Filter.Eventually.of_forall fun x => by simp [ENNReal.toReal_ofReal', mul_comm]
  rw [← integral_sub hbp hbn]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal']
  have : max (f x) 0 - max (-f x) 0 = f x := by
    rcases le_total 0 (f x) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  calc max (f x) 0 * φ x - max (-f x) 0 * φ x = (max (f x) 0 - max (-f x) 0) * φ x := by ring
    _ = φ x * f x := by rw [this]; ring

end AnalysisBase.BoundedVariation
