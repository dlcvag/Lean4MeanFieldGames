/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Level sets of the distance function to a compact set
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set
open scoped ENNReal NNReal

local notation:max "𝔼" d:max => EuclideanSpace ℝ (Fin d)

/-- **`|Dd| = 1` almost everywhere off `K`** (Evans–Gariepy, Theorem 3.14, proof, Steps 1 to 3,
pp. 141 to 142): for a nonempty compact `K ⊆ ℝ^n` and `d(x) = dist(x, K)`, the function `d` is
differentiable at `ℒⁿ`-a.e. `x ∉ K` with `|Dd(x)| = 1`. Differentiability is part of the conclusion,
since `fderiv` is `0` where a function is not differentiable. The hypothesis `K` nonempty is
needed: `infDist x ∅ = 0`. -/
theorem ae_differentiableAt_and_norm_fderiv_infDist_eq_one {n : ℕ}
    {K : Set (𝔼 n)} (hK : IsCompact K) (hne : K.Nonempty) :
    ∀ᵐ x ∂(volume : Measure (𝔼 n)).restrict Kᶜ,
      DifferentiableAt ℝ (fun y => Metric.infDist y K) x ∧
        ‖fderiv ℝ (fun y => Metric.infDist y K) x‖ = 1 := by
  sorry

/-- **Level sets of distance functions** (Evans–Gariepy, Theorem 3.14, p. 141): for a nonempty
compact `K ⊆ ℝ^n`, `d(x) = dist(x, K)` and `0 < a < b`,
`∫_a^b H^{n-1}({d = t}) dt = ℒⁿ({a ≤ d ≤ b})`. The integral over `[a, b]` is that over `(a, b)`,
the endpoints being `ℒ¹`-null. -/
theorem lintegral_euclideanHausdorffMeasure_levelSet_infDist {n : ℕ}
    {K : Set (𝔼 n)} (hK : IsCompact K) (hne : K.Nonempty) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    ∫⁻ t in Icc a b, (μHE[n - 1] : Measure (𝔼 n)) {x | Metric.infDist x K = t} ∂volume =
      volume {x : 𝔼 n | a ≤ Metric.infDist x K ∧ Metric.infDist x K ≤ b} := by
  sorry

end AnalysisBase.GeometricMeasure
