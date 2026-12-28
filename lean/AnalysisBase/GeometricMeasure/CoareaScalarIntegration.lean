/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.GeometricMeasure.CoareaIntegration
import AnalysisBase.GeometricMeasure.CoareaScalar

/-!
# Integration over the level sets of a real-valued Lipschitz function

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Theorem 3.11 (p. 139) for `m = 1`, with `f : ℝⁿ → ℝ` in place of a map into `𝔼 1`, transported
along the volume-preserving linear isometry `ℝ ≃ₗᵢ 𝔼 1` (see `CoareaScalar.lean`). It is the form
used in Theorems 3.12 and 3.13.
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set
open scoped ENNReal NNReal

local notation:max "𝔼" d:max => EuclideanSpace ℝ (Fin d)

/-- **Theorem 3.11 for a real-valued function** (`m = 1`, `n ≥ 1`): for `f : ℝⁿ → ℝ` Lipschitz and
`g` summable, `g|f⁻¹{s}` is `H^{n-1}`-summable for a.e. `s`, `g |Df|` and the slice integral are
summable, and `∫ g |Df| dx = ∫ (∫_{f⁻¹{s}} g dH^{n-1}) ds`. -/
theorem integrable_and_integral_mul_norm_fderiv_eq {n : ℕ} (hn : 1 ≤ n)
    {f : 𝔼 n → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) {g : 𝔼 n → ℝ} (hg : Integrable g volume) :
    (∀ᵐ s : ℝ, Integrable g ((μHE[n - 1] : Measure (𝔼 n)).restrict (f ⁻¹' {s}))) ∧
      Integrable (fun x => g x * ‖fderiv ℝ f x‖) volume ∧
      Integrable (fun s : ℝ => ∫ x in f ⁻¹' {s}, g x ∂(μHE[n - 1] : Measure (𝔼 n))) volume ∧
      ∫ x, g x * ‖fderiv ℝ f x‖ ∂volume =
        ∫ s : ℝ, (∫ x in f ⁻¹' {s}, g x ∂(μHE[n - 1] : Measure (𝔼 n))) ∂volume := by
  have hF : LipschitzWith K (realToE1 ∘ f) := by
    simpa using realToE1.isometry.lipschitzWith.comp hf
  have h := integrable_and_integral_mul_jacobian_eq hn hF hg
  simp only [sqrt_det_realToE1_comp_fderiv] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hmp := realToE1.measurePreserving
  have hemb := realToE1.toHomeomorph.measurableEmbedding
  have hpre : ∀ s : ℝ, (realToE1 ∘ f) ⁻¹' {realToE1 s} = f ⁻¹' {s} := fun s => by
    ext x; simp [Function.comp_def, realToE1.injective.eq_iff]
  refine ⟨?_, h2, ?_, ?_⟩
  · filter_upwards [hmp.quasiMeasurePreserving.ae h1] with s hs
    simpa [hpre] using hs
  · have e1 : (fun s : ℝ => ∫ x in f ⁻¹' {s}, g x ∂(μHE[n - 1] : Measure (𝔼 n))) =
        (fun y : 𝔼 1 => ∫ x in (realToE1 ∘ f) ⁻¹' {y}, g x ∂(μHE[n - 1] : Measure (𝔼 n))) ∘
          realToE1 := by
      funext s; simp only [Function.comp_apply, hpre s]
    rw [e1]
    exact (hmp.integrable_comp_emb hemb).2 h3
  · have e1 := hemb.integral_map (μ := (volume : Measure ℝ)) (fun y : 𝔼 1 =>
      ∫ x in (realToE1 ∘ f) ⁻¹' {y}, g x ∂(μHE[n - 1] : Measure (𝔼 n)))
    have hmap : Measure.map realToE1.toHomeomorph (volume : Measure ℝ) = volume := hmp.map_eq
    rw [hmap] at e1
    rw [h4, e1]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    exact congrArg (fun S => ∫ x in S, g x ∂(μHE[n - 1] : Measure (𝔼 n))) (hpre s)

end AnalysisBase.GeometricMeasure
