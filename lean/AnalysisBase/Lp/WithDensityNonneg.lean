/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-! # A function with nonnegative signed measure is nonnegative a.e.

If `f` is integrable for a finite measure `μ` and the signed measure `μ.withDensityᵥ f` is
nonnegative, then `f ≥ 0` `μ`-almost everywhere. This is the general measure-theoretic step behind
the positivity-against-test-functions arguments of `AnalysisBase.Lp.TestPositivity`; it needs
nothing but Mathlib.

* `AnalysisBase.Lp.TestPositivity.ae_nonneg_of_withDensityᵥ_nonneg`
-/

set_option autoImplicit false

open MeasureTheory Set Filter

namespace AnalysisBase.Lp.TestPositivity

/-- A function whose signed measure `f dμ` is nonnegative is nonnegative a.e. -/
theorem ae_nonneg_of_withDensityᵥ_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Integrable f μ) (hσ : 0 ≤ μ.withDensityᵥ f) :
    ∀ᵐ x ∂μ, 0 ≤ f x := by
  have hfm : StronglyMeasurable (hf.1.mk f) := hf.1.stronglyMeasurable_mk
  have hae : f =ᵐ[μ] hf.1.mk f := hf.1.ae_eq_mk
  set A : Set X := {x | hf.1.mk f x < 0} with hA
  have hAm : MeasurableSet A := measurableSet_lt hfm.measurable measurable_const
  have hfi' : Integrable (hf.1.mk f) μ := hf.congr hae
  have h1 : 0 ≤ μ.withDensityᵥ f A := by
    have := (VectorMeasure.le_iff.mp hσ) A hAm
    simpa using this
  rw [withDensityᵥ_apply hf hAm] at h1
  have h2 : ∫ x in A, f x ∂μ = ∫ x in A, hf.1.mk f x ∂μ := setIntegral_congr_ae hAm
    (by filter_upwards [hae] with x hx _ using hx)
  rw [h2] at h1
  have hnn : 0 ≤ᵐ[μ.restrict A] fun x => -(hf.1.mk f x) := by
    rw [Filter.EventuallyLE, ae_restrict_iff' hAm]
    exact Eventually.of_forall fun x hx => by simp only [hA, mem_ofPred_eq] at hx; simp; linarith
  have hZ : μ A = 0 := by
    by_contra hne
    have hpos : 0 < ∫ x in A, -(hf.1.mk f x) ∂μ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hfi'.neg.integrableOn]
      have : Function.support (fun x => -(hf.1.mk f x)) ∩ A = A := by
        ext x
        simp only [Function.mem_support, mem_inter_iff, hA, mem_ofPred_eq]
        constructor
        · exact fun h => h.2
        · exact fun hx => ⟨neg_ne_zero.mpr hx.ne, hx⟩
      rw [this]
      exact pos_iff_ne_zero.mpr hne
    rw [integral_neg] at hpos
    linarith
  have : ∀ᵐ x ∂μ, ¬ (hf.1.mk f x < 0) := by
    rw [ae_iff]
    simpa [hA] using hZ
  filter_upwards [this, hae] with x hx hx2
  rw [hx2]
  exact not_lt.mp hx

end AnalysisBase.Lp.TestPositivity
