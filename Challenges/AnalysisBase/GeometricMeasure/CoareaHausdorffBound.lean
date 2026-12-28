/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: The coarea inequality for Hausdorff measure (Remark after Lemma 3.5)
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set
open scoped ENNReal NNReal

local notation:max "𝔼" d:max => EuclideanSpace ℝ (Fin d)

/-- **The coarea inequality for Hausdorff measure** (Evans–Gariepy, Remark after Lemma 3.5,
p. 132, the case `l = m` of the printed statement, which is the case Step 9 of the proof of
Theorem 3.10 uses): for `f : ℝ^N → ℝ^m` Lipschitz with constant `K` and *any* `A ⊆ ℝ^N`,
`∫* H^k(A ∩ f⁻¹{y}) dy ≤ (α(k) α(m) / α(k+m)) K^m H^{k+m}(A)`. The upper integral `∫*` is stated
as the existence of a measurable majorant `G` of the slice measure whose integral is bounded. The
book prints `H^{k+1}(A)` on the right; the dimension count and the proof give `H^{k+l}(A)`
(`H^{k+m}` here). `α(d)` is the volume of the unit ball of `ℝ^d`. -/
theorem exists_measurable_slice_bound_hausdorff {N m k : ℕ} {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin N) → 𝔼 m} (hf : LipschitzWith K f)
    (A : Set (EuclideanSpace ℝ (Fin N))) :
    ∃ G : 𝔼 m → ℝ≥0∞, Measurable G ∧
      (∀ y, (μHE[k] : Measure (EuclideanSpace ℝ (Fin N))) (A ∩ f ⁻¹' {y}) ≤ G y) ∧
      ∫⁻ y, G y ≤
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) *
            volume (Metric.ball (0 : 𝔼 m) 1) /
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + m))) 1)) *
          (K : ℝ≥0∞) ^ m *
          (μHE[k + m] : Measure (EuclideanSpace ℝ (Fin N))) A := by
  sorry

end AnalysisBase.GeometricMeasure
