/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Integration over level sets of a Lipschitz map
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set
open scoped ENNReal NNReal

local notation:max "𝔼" d:max => EuclideanSpace ℝ (Fin d)

/-- **Integration over level sets, nonnegative case** (Evans–Gariepy, Theorem 3.11, p. 139, Case 1
of the proof). For `f : ℝ^n → ℝ^m` Lipschitz, `n ≥ m`, and `g : ℝ^n → [0, ∞]` `ℒⁿ`-measurable
(`AEMeasurable g volume`), the slice integral `y ↦ ∫_{f⁻¹{y}} g dH^{n-m}` is `ℒᵐ`-measurable and
`∫ g Jf dx = ∫ (∫_{f⁻¹{y}} g dH^{n-m}) dy`. The Jacobian is as in `coarea_formula`. The inner
integral is a lower integral over the closed set `f⁻¹{y}`, which is `ℝ≥0∞`-valued with no
junk value. -/
theorem lintegral_mul_jacobian_eq_lintegral_lintegral_preimage_singleton {n m : ℕ} (hmn : m ≤ n)
    {f : 𝔼 n → 𝔼 m} {K : ℝ≥0}
    (hf : LipschitzWith K f) {g : 𝔼 n → ℝ≥0∞} (hg : AEMeasurable g volume) :
    AEMeasurable (fun y : 𝔼 m =>
        ∫⁻ x in f ⁻¹' {y}, g x ∂(μHE[n - m] : Measure (𝔼 n))) volume ∧
      ∫⁻ x, g x * ENNReal.ofReal (Real.sqrt (LinearMap.det
        ((fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m) ∘ₗ
          LinearMap.adjoint (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m)))) ∂volume =
        ∫⁻ y : 𝔼 m,
          (∫⁻ x in f ⁻¹' {y}, g x ∂(μHE[n - m] : Measure (𝔼 n))) ∂volume := by
  sorry

/-- **Integration over level sets** (Evans–Gariepy, Theorem 3.11, p. 139): for `f : ℝ^n → ℝ^m`
Lipschitz, `n ≥ m`, and `g : ℝ^n → ℝ` `ℒⁿ`-summable, (i) `g|f⁻¹{y}` is `H^{n-m}`-summable for
`ℒᵐ`-a.e. `y`, and (ii) `∫ g Jf dx = ∫ (∫_{f⁻¹{y}} g dH^{n-m}) dy`. Since a Bochner integral is `0`
when the integrand is not integrable, the conclusion also says that `g Jf` and the slice integral
are integrable, which the book's proof gives (`Jf ≤ K^m` almost everywhere, and Fubini-type
summability) and which makes both sides of (ii) genuine. -/
theorem integrable_and_integral_mul_jacobian_eq {n m : ℕ} (hmn : m ≤ n)
    {f : 𝔼 n → 𝔼 m} {K : ℝ≥0}
    (hf : LipschitzWith K f) {g : 𝔼 n → ℝ} (hg : Integrable g volume) :
    (∀ᵐ y ∂(volume : Measure (𝔼 m)),
        Integrable g ((μHE[n - m] : Measure (𝔼 n)).restrict (f ⁻¹' {y}))) ∧
      Integrable (fun x => g x * (Real.sqrt (LinearMap.det
        ((fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m) ∘ₗ
          LinearMap.adjoint (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m))))) volume ∧
      Integrable (fun y : 𝔼 m =>
        ∫ x in f ⁻¹' {y}, g x ∂(μHE[n - m] : Measure (𝔼 n))) volume ∧
      ∫ x, g x * (Real.sqrt (LinearMap.det
        ((fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m) ∘ₗ
          LinearMap.adjoint (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m)))) ∂volume =
        ∫ y : 𝔼 m,
          (∫ x in f ⁻¹' {y}, g x ∂(μHE[n - m] : Measure (𝔼 n))) ∂volume := by
  sorry

end AnalysisBase.GeometricMeasure
