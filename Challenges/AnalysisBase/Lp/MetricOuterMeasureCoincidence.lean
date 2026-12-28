/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: coincidence of an outer measure with its metric outer measure

Independent challenge statement for `AnalysisBase.Lp.MetricOuterMeasureCoincidence`.
-/

open MeasureTheory MeasureTheory.OuterMeasure
open scoped ENNReal

namespace AnalysisBase.Lp

/-- **Friedman, Theorem 1.9.2** (printed p. 21). Let `𝒦` be a class of subsets of a metric space
`X` and `lam` a set function with values in `[0, ∞]`, of which only the values on `𝒦` matter. The
set function `fun A => ⨅ _ : A ∈ 𝒦, lam A` equals `lam` on `𝒦` and `∞` off `𝒦`, so the outer
measure `boundedBy` of it is the outer measure `μ*` of (1.4.1), the infimum of `∑ lam (E k)` over
covers by sets `E k ∈ 𝒦`, and `mkMetric'` of it is the metric outer measure `μ₀*` of Theorem 1.9.1,
the limit of the same construction from the sets of `𝒦` of diameter at most `1/n`. If every
`A ∈ 𝒦` can, for every `ε > 0` and every `n ≥ 1`, be covered by sets of `𝒦` of diameter at most
`1/n` with total value at most `lam A + ε`, then the two outer measures coincide. -/
theorem mkMetric'_eq_boundedBy_of_class_cover {X : Type*} [EMetricSpace X] (𝒦 : Set (Set X))
    (lam : Set X → ℝ≥0∞)
    (h : ∀ A ∈ 𝒦, ∀ ε : ℝ≥0∞, 0 < ε → ∀ n : ℕ, 0 < n →
      ∃ E : ℕ → Set X, (∀ k, E k ∈ 𝒦) ∧ (∀ k, Metric.ediam (E k) ≤ (n : ℝ≥0∞)⁻¹) ∧
        A ⊆ ⋃ k, E k ∧ ∑' k, lam (E k) ≤ lam A + ε) :
    mkMetric' (fun A => ⨅ _ : A ∈ 𝒦, lam A) = boundedBy (fun A => ⨅ _ : A ∈ 𝒦, lam A) := by
  sorry

end AnalysisBase.Lp
