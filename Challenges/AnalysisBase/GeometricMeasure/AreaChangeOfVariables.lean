/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Change of variables for Lipschitz maps with multiplicity
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set
open scoped ENNReal NNReal

local notation:max "𝔼" d:max => EuclideanSpace ℝ (Fin d)

/-- **Change of variables, nonnegative case** (Evans–Gariepy, Theorem 3.9, p. 122, Case 1 of the
proof). For `f : ℝ^n → ℝ^m` Lipschitz, `n ≤ m`, and `g : ℝ^n → [0, ∞]` `ℒⁿ`-measurable
(`AEMeasurable g volume`), the function `y ↦ ∑_{x ∈ f⁻¹{y}} g x` is `Hⁿ`-measurable on `ℝ^m`
(`AEMeasurable` for `μHE[n]`) and `∫ g Jf dx = ∫ (∑_{x ∈ f⁻¹{y}} g x) dHⁿ(y)`. The sum over the
fibre is a `tsum` over the subtype `f ⁻¹' {y}` in `[0, ∞]`, so no value is junk (it is
`∫_{f⁻¹{y}} g dH⁰`). The Jacobian is as in `area_formula_with_multiplicity`. -/
theorem lintegral_mul_normDet_eq_lintegral_tsum_preimage_singleton {n m : ℕ} (hnm : n ≤ m)
    {f : 𝔼 n → 𝔼 m} {K : ℝ≥0} (hf : LipschitzWith K f) {g : 𝔼 n → ℝ≥0∞}
    (hg : AEMeasurable g volume) :
    AEMeasurable (fun y : 𝔼 m => ∑' x : f ⁻¹' {y}, g x) (μHE[n] : Measure (𝔼 m)) ∧
      ∫⁻ x, g x * ENNReal.ofReal (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m).normDet ∂volume =
        ∫⁻ y : 𝔼 m, (∑' x : f ⁻¹' {y}, g x) ∂(μHE[n] : Measure (𝔼 m)) := by
  sorry

/-- **Change of variables** (Evans–Gariepy, Theorem 3.9, p. 122): for `f : ℝ^n → ℝ^m` Lipschitz,
`n ≤ m`, and `g : ℝ^n → ℝ` `ℒⁿ`-summable, `∫ g Jf dx = ∫ (∑_{x ∈ f⁻¹{y}} g x) dHⁿ(y)`. The book
leaves implicit that the sum over the fibre makes sense for `Hⁿ`-a.e. `y` only, and that both sides
are integrals of summable functions. Since a `tsum` of a family that is not summable is `0` and a
Bochner integral of a non-integrable function is `0`, the conclusion says all of this: the family
`g|f⁻¹{y}` is summable for `Hⁿ`-a.e. `y`, `g Jf` is `ℒⁿ`-integrable, `y ↦ ∑_{x ∈ f⁻¹{y}} g x` is
`Hⁿ`-integrable, and the two integrals are equal. The book's proof gives each (`Jf ≤ K^n`
almost everywhere, and Case 1 for `g⁺` and `g⁻`). -/
theorem integrable_and_integral_mul_normDet_eq_integral_tsum_preimage_singleton {n m : ℕ}
    (hnm : n ≤ m) {f : 𝔼 n → 𝔼 m} {K : ℝ≥0} (hf : LipschitzWith K f) {g : 𝔼 n → ℝ}
    (hg : Integrable g volume) :
    (∀ᵐ y ∂(μHE[n] : Measure (𝔼 m)), Summable (fun x : f ⁻¹' {y} => g x)) ∧
      Integrable (fun x => g x * (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m).normDet) volume ∧
      Integrable (fun y : 𝔼 m => ∑' x : f ⁻¹' {y}, g x) (μHE[n] : Measure (𝔼 m)) ∧
      ∫ x, g x * (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m).normDet ∂volume =
        ∫ y : 𝔼 m, (∑' x : f ⁻¹' {y}, g x) ∂(μHE[n] : Measure (𝔼 m)) := by
  sorry

end AnalysisBase.GeometricMeasure
