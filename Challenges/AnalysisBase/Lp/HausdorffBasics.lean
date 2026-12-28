/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: elementary properties of Hausdorff measure

Vanishing of Hausdorff measure from vanishing `δ`-content, identification of `0`-dimensional
Hausdorff measure with counting measure, and vanishing of `s`-dimensional Hausdorff measure on
`ℝ^n` for `s > n` (Evans-Gariepy, Lemma 2.1 and Theorem 2.2(i), (iii)).
-/

namespace AnalysisBase.Lp

open MeasureTheory Measure Set
open scoped ENNReal NNReal

/-- **Vanishing Hausdorff measure from vanishing content** (Evans-Gariepy, Lemma 2.1, p. 85). -/
theorem hausdorffMeasure_eq_zero_of_content_eq_zero {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {s : ℝ} (hs : 0 ≤ s) {A : Set X} {δ : ℝ≥0∞}
    (h : ⨅ (t : ℕ → Set X) (_ : A ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ δ),
      ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s = 0) :
    μH[s] A = 0 := by
  sorry

/-- **Zero-dimensional Hausdorff measure is counting measure** (Evans-Gariepy, Theorem 2.2(i),
p. 84). -/
theorem hausdorffMeasure_zero_eq_count {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] : (μH[0] : Measure X) = Measure.count := by
  sorry

/-- **Hausdorff measure vanishes above the ambient dimension** (Evans-Gariepy, Theorem 2.2(iii),
p. 84). -/
theorem hausdorffMeasure_eq_zero_of_lt {n : ℕ} {s : ℝ} (h : (n : ℝ) < s) :
    (μH[s] : Measure (EuclideanSpace ℝ (Fin n))) = 0 := by
  sorry

end AnalysisBase.Lp
