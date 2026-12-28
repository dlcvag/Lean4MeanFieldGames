/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# A signed measure above an absolutely continuous one

If `τ` is a finite signed measure and `μ.withDensityᵥ b ≤ τ` for an integrable `b`, then the
singular part of `τ` with respect to `μ` is nonnegative and `b ≤ dτ^{ac}/dμ` almost everywhere.
This is the form in which a lower bound `τ ≥ b dz` on a time measure is used.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Lower bounds for the two parts of a signed measure.** -/
theorem singularPart_nonneg_and_le_rnDeriv [SigmaFinite μ] (τ : SignedMeasure X) {b : X → ℝ}
    (hb : Integrable b μ) (hle : μ.withDensityᵥ b ≤ τ) :
    (∀ A, MeasurableSet A → 0 ≤ τ.singularPart μ A) ∧ b ≤ᵐ[μ] τ.rnDeriv μ := by
  have hai : Integrable (τ.rnDeriv μ) μ := SignedMeasure.integrable_rnDeriv τ μ
  have hdec : ∀ A, MeasurableSet A →
      τ A = τ.singularPart μ A + ∫ x in A, τ.rnDeriv μ x ∂μ := fun A hA => by
    have := congrArg (fun m => m A)
      (SignedMeasure.singularPart_add_withDensity_rnDeriv_eq (s := τ) (μ := μ))
    simp only [add_apply, withDensityᵥ_apply hai hA] at this
    exact this.symm
  obtain ⟨s, hsm, hs0, hsμ⟩ := SignedMeasure.mutuallySingular_singularPart τ μ
  have hμsc : μ sᶜ = 0 := by
    have := hsμ sᶜ subset_rfl
    rwa [Measure.toENNRealVectorMeasure_apply_measurable hsm.compl] at this
  have hbA : ∀ A, MeasurableSet A → ∫ x in A, b x ∂μ ≤ τ A := fun A hA => by
    have := hle A hA
    rwa [withDensityᵥ_apply hb hA] at this
  refine ⟨fun A hA => ?_, ?_⟩
  · have hAs : MeasurableSet (A ∩ s) := hA.inter hsm
    have hAc : MeasurableSet (A ∩ sᶜ) := hA.inter hsm.compl
    have hunion : A = (A ∩ s) ∪ (A ∩ sᶜ) := by rw [← inter_union_distrib_left]; simp
    have hdisj : Disjoint (A ∩ s) (A ∩ sᶜ) :=
      Set.disjoint_left.mpr fun x hx hx' => hx'.2 hx.2
    have h1 : τ.singularPart μ A = τ.singularPart μ (A ∩ sᶜ) := by
      conv_lhs => rw [hunion]
      rw [VectorMeasure.of_union hdisj hAs hAc, hs0 _ inter_subset_right, zero_add]
    have hμ0 : μ (A ∩ sᶜ) = 0 := measure_mono_null inter_subset_right hμsc
    have h2 := hdec _ hAc
    rw [setIntegral_measure_zero _ hμ0, add_zero] at h2
    have h3 := hbA _ hAc
    rw [setIntegral_measure_zero _ hμ0] at h3
    rw [h1, ← h2]
    exact h3
  · have hf : Integrable (fun x => τ.rnDeriv μ x - b x) μ := hai.sub hb
    have key : 0 ≤ᵐ[μ] fun x => τ.rnDeriv μ x - b x := by
      refine ae_nonneg_of_forall_setIntegral_nonneg hf fun E hE _ => ?_
      have hEs : MeasurableSet (E ∩ s) := hE.inter hsm
      have hae : E =ᵐ[μ] E ∩ s := by
        rw [ae_eq_set]
        refine ⟨measure_mono_null (t := sᶜ) (fun x hx hxs => hx.2 ⟨hx.1, hxs⟩) hμsc,
          measure_mono_null (t := (∅ : Set X)) (fun x hx => (hx.2 hx.1.1).elim) measure_empty⟩
      rw [setIntegral_congr_set hae]
      have h1 := hdec _ hEs
      rw [hs0 _ inter_subset_right, zero_add] at h1
      have h2 := hbA _ hEs
      rw [integral_sub (hai.integrableOn) (hb.integrableOn)]
      linarith
    filter_upwards [key] with x hx
    exact sub_nonneg.mp hx

/-- A signed measure is below its positive Jordan part. -/
theorem le_withDensityᵥ_of_posPart_eq (τ : SignedMeasure X) {h : X → ℝ}
    (hh : Integrable h μ) (h0 : 0 ≤ᵐ[μ] h)
    (hpos : τ.toJordanDecomposition.posPart = μ.withDensity (fun x => ENNReal.ofReal (h x))) :
    τ ≤ μ.withDensityᵥ h := by
  intro A hA
  have hs : τ A = (τ.toJordanDecomposition.posPart A).toReal -
      (τ.toJordanDecomposition.negPart A).toReal := by
    conv_lhs => rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition τ]
    simp [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_apply_measurable hA,
      measureReal_def]
  rw [withDensityᵥ_apply hh hA, hs, hpos, withDensity_apply _ hA,
    ← integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae h0) hh.1.restrict]
  linarith [ENNReal.toReal_nonneg (a := τ.toJordanDecomposition.negPart A)]

/-- A signed measure is above minus its negative Jordan part. -/
theorem withDensityᵥ_neg_le_of_negPart_eq (τ : SignedMeasure X) {n : X → ℝ}
    (hn : Integrable n μ) (n0 : 0 ≤ᵐ[μ] n)
    (hneg : τ.toJordanDecomposition.negPart = μ.withDensity (fun x => ENNReal.ofReal (n x))) :
    μ.withDensityᵥ (fun x => -n x) ≤ τ := by
  intro A hA
  have hs : τ A = (τ.toJordanDecomposition.posPart A).toReal -
      (τ.toJordanDecomposition.negPart A).toReal := by
    conv_lhs => rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition τ]
    simp [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_apply_measurable hA,
      measureReal_def]
  have hn' : Integrable (fun x => -n x) μ := hn.neg
  rw [withDensityᵥ_apply hn' hA, hs, hneg, withDensity_apply _ hA,
    ← integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae n0) hn.1.restrict,
    integral_neg]
  linarith [ENNReal.toReal_nonneg (a := τ.toJordanDecomposition.posPart A)]

/-- Monotonicity of the signed measure with density. -/
theorem withDensityᵥ_mono {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : f ≤ᵐ[μ] g) : μ.withDensityᵥ f ≤ μ.withDensityᵥ g := by
  intro A hA
  rw [withDensityᵥ_apply hf hA, withDensityᵥ_apply hg hA]
  exact setIntegral_mono_ae hf.integrableOn hg.integrableOn h

end

end AnalysisBase.BoundedVariation
