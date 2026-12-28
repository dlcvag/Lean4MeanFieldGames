/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: The coarea formula for Lipschitz maps
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set
open scoped ENNReal NNReal

local notation:max "𝔼" d:max => EuclideanSpace ℝ (Fin d)

/-- **The coarea formula** (Evans–Gariepy, Theorem 3.10, p. 134): for `f : ℝ^n → ℝ^m` Lipschitz,
`n ≥ m`, and every `ℒⁿ`-measurable `A ⊆ ℝ^n`,
`∫_A Jf dx = ∫_{ℝ^m} H^{n-m}(A ∩ f⁻¹{y}) dy`, both sides in `[0, ∞]`.
The book's `H^{n-m}` is `μHE[n - m]`. The Jacobian is
`Jf(x) = [[Df(x)]] = √(det (Df(x) ∘ Df(x)*))` (Evans–Gariepy, Theorem 3.6(ii), p. 111, for
`dim ℝ^n ≥ dim ℝ^m`), the convention of `Lp/LinearCoarea.lean`; `LinearMap.normDet` is not used,
since it is `0` for a map from a larger space. Where `f` is not differentiable `fderiv` is `0`,
which only changes the integrand on an `ℒⁿ`-null set (Rademacher's theorem), so the formula is
unaffected. The right-hand integrand is `AEMeasurable` by Lemma 3.5(ii) (see
`aemeasurable_euclideanHausdorffMeasure_inter_preimage_singleton_of_lipschitz`), so the
integral is the book's. -/
theorem coarea_formula {n m : ℕ} (hmn : m ≤ n)
    {f : 𝔼 n → 𝔼 m} {K : ℝ≥0}
    (hf : LipschitzWith K f) {A : Set (𝔼 n)}
    (hA : NullMeasurableSet A volume) :
    ∫⁻ x in A, ENNReal.ofReal (Real.sqrt (LinearMap.det
        ((fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m) ∘ₗ
          LinearMap.adjoint (fderiv ℝ f x : 𝔼 n →ₗ[ℝ] 𝔼 m)))) ∂volume =
      ∫⁻ y : 𝔼 m, μHE[n - m] (A ∩ f ⁻¹' {y}) ∂volume := by
  sorry

end AnalysisBase.GeometricMeasure
