/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: The area formula with multiplicity
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set
open scoped ENNReal NNReal

local notation:max "𝔼" d:max => EuclideanSpace ℝ (Fin d)

/-- **The area formula** (Evans–Gariepy, Theorem 3.8, p. 119): for `f : ℝ^n → ℝ^m` Lipschitz,
`n ≤ m`, and every `ℒⁿ`-measurable `A ⊆ ℝ^n`,
`∫_A Jf dx = ∫_{ℝ^m} H⁰(A ∩ f⁻¹{y}) dHⁿ(y)`, both sides in `[0, ∞]`. The book's `Hⁿ` on `ℝ^m` is
`μHE[n]` (not `σ`-finite when `n < m`) and `H⁰` is counting measure, `μHE[0]`. The Jacobian is
`Jf(x) = [[Df(x)]] = |det S|` for `Df(x) = O ∘ S` (Evans–Gariepy, Section 3.2.1, for
`dim ℝ^n ≤ dim ℝ^m`), which is Mathlib's `LinearMap.normDet`, the convention of
`exists_borel_decomposition_injective_deriv` (Lemma 3.3). Where `f` is not differentiable `fderiv`
is `0`, which only changes the integrand on an `ℒⁿ`-null set (Rademacher's theorem), so the formula
is unaffected. The right-hand integrand is `AEMeasurable` by Lemma 3.2(ii) (see
`aemeasurable_euclideanHausdorffMeasure_zero_inter_preimage_singleton_of_lipschitz`). -/
theorem area_formula_with_multiplicity {n m : ℕ} (hnm : n ≤ m)
    {f : 𝔼 n → 𝔼 m} {K : ℝ≥0} (hf : LipschitzWith K f) {A : Set (𝔼 n)}
    (hA : NullMeasurableSet A volume) :
    ∫⁻ x in A, ENNReal.ofReal (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m).normDet ∂volume =
      ∫⁻ y : 𝔼 m, (μHE[0] : Measure (𝔼 n)) (A ∩ f ⁻¹' {y}) ∂(μHE[n] : Measure (𝔼 m)) := by
  sorry

end AnalysisBase.GeometricMeasure
