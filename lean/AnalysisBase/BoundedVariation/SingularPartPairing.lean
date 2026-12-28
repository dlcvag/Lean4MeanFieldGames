/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVDefs

/-!
# The absolutely continuous part of a signed measure, against a nonnegative bounded function

For a finite signed measure `τ` on a measurable space with a measure `μ` which need not be finite
(for instance Lebesgue measure) and whose Lebesgue decomposition `τ = τ^s + τ^{ac}` has a
nonnegative singular part, and a measurable `φ` with `0 ≤ φ ≤ C`:

`∫ φ · (dτ^{ac}/dμ) dμ ≤ ∫ᵛ φ ∂•τ`.

This is `integral_mul_rnDeriv_le` of `CylinderBVProduct` for a finite `μ`; the proofs of the
integral against a signed measure with density do not use the finiteness of `μ`, only the
integrability of the density, so the statement is repeated here without it.

* `integrable_withDensityᵥ_bddAE`, `integral_withDensityᵥ_bddAE`;
* `integral_nonneg_signed_of_nonneg`;
* `integral_mul_rnDeriv_le_of_nonneg_singularPart`.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal

namespace AnalysisBase.BoundedVariation

private theorem lsmul_real_flip_sp :
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip =
      ContinuousLinearMap.lsmul ℝ ℝ := by
  refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
  simp [mul_comm]

/-- A bounded measurable function is integrable against a signed measure with an integrable
density, for any measure `μ`. -/
theorem integrable_withDensityᵥ_bddAE {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f φ : X → ℝ} (hf : Integrable f μ) (hφ : AEStronglyMeasurable φ μ)
    {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C) : (μ.withDensityᵥ f).Integrable φ := by
  have hvar := Measure.variation_withDensityᵥ hf
  have hfin : IsFiniteMeasure (μ.withDensity fun x => ‖f x‖ₑ) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hf.2⟩
  change Integrable φ (μ.withDensityᵥ f).variation
  rw [hvar]
  exact Integrable.of_bound (hφ.mono_ac (withDensity_absolutelyContinuous μ _)) C
    ((withDensity_absolutelyContinuous μ _).ae_le hC)

/-- **Integral against a signed measure with density**, for any measure `μ`. -/
theorem integral_withDensityᵥ_bddAE {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f φ : X → ℝ} (hf : Integrable f μ) (hφ : AEStronglyMeasurable φ μ)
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
    rw [← lsmul_real_flip_sp]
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

/-- A nonnegative function integrates to a nonnegative number against a nonnegative finite signed
measure. -/
theorem integral_nonneg_signed_of_nonneg {X : Type*} [MeasurableSpace X] (σ : SignedMeasure X)
    (hσ : 0 ≤ σ) {φ : X → ℝ} (hφ : ∀ x, 0 ≤ φ x) : 0 ≤ ∫ᵛ x, φ x ∂•σ := by
  have h0 : 0 ≤[Set.univ] σ := (VectorMeasure.restrict_le_restrict_iff _ _ MeasurableSet.univ).2
    fun A _ _ => (VectorMeasure.le_iff.mp hσ) A (by assumption)
  set ν := σ.toMeasureOfZeroLE Set.univ MeasurableSet.univ h0 with hν
  have : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [hν, SignedMeasure.toMeasureOfZeroLE_apply _ _ _ MeasurableSet.univ]
    exact ENNReal.coe_lt_top
  have hσν : ν.toSignedMeasure = σ := SignedMeasure.toMeasureOfZeroLE_toSignedMeasure σ h0
  rw [← hσν]
  have h := VectorMeasure.integral_toSignedMeasure (μ := ν) (f := φ)
  rw [← lsmul_real_flip_sp, h]
  exact integral_nonneg hφ

/-- `∫ φ τ^ac dμ ≤ ∫ φ dτ` for `φ ≥ 0` bounded and measurable, when the singular part of `τ`
(with respect to `μ`) is nonnegative; `μ` is any `σ`-finite measure. -/
theorem integral_mul_rnDeriv_le_of_nonneg_singularPart {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (τ : SignedMeasure X)
    (hs : ∀ A : Set X, MeasurableSet A → 0 ≤ τ.singularPart μ A) {φ : X → ℝ}
    (hφm : Measurable φ) (hφ : ∀ x, 0 ≤ φ x) {C : ℝ} (hC : ∀ x, φ x ≤ C) :
    (∫ x, φ x * τ.rnDeriv μ x ∂μ) ≤ ∫ᵛ x, φ x ∂•τ := by
  have hrn : Integrable (τ.rnDeriv μ) μ := SignedMeasure.integrable_rnDeriv τ μ
  have hbd : ∀ x, ‖φ x‖ ≤ C := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ x)]; exact hC x
  have hsing : 0 ≤ τ.singularPart μ := VectorMeasure.le_iff.mpr fun A hA => by
    simpa using hs A hA
  have hi1 : (τ.singularPart μ).Integrable φ :=
    Integrable.of_bound hφm.aestronglyMeasurable C (Filter.Eventually.of_forall hbd)
  have hi2 : (μ.withDensityᵥ (τ.rnDeriv μ)).Integrable φ :=
    integrable_withDensityᵥ_bddAE hrn hφm.aestronglyMeasurable (Filter.Eventually.of_forall hbd)
  have hdec : τ = τ.singularPart μ + μ.withDensityᵥ (τ.rnDeriv μ) :=
    (SignedMeasure.singularPart_add_withDensity_rnDeriv_eq (s := τ) (μ := μ)).symm
  have h1 : ∫ᵛ x, φ x ∂•τ = (∫ᵛ x, φ x ∂•(τ.singularPart μ)) +
      ∫ᵛ x, φ x ∂•(μ.withDensityᵥ (τ.rnDeriv μ)) := by
    conv_lhs => rw [hdec]
    exact VectorMeasure.integral_add_vectorMeasure hi1 hi2
  rw [h1, integral_withDensityᵥ_bddAE hrn hφm.aestronglyMeasurable
    (Filter.Eventually.of_forall hbd)]
  have := integral_nonneg_signed_of_nonneg _ hsing hφ
  linarith

end AnalysisBase.BoundedVariation
