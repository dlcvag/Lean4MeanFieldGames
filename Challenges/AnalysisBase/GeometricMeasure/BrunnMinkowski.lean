/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.GeometricMeasure.Boxes

/-!
# Challenge: The Brunn–Minkowski inequality for finite unions of boxes

Target from `AnalysisBase.GeometricMeasure.BrunnMinkowski`.
-/

open MeasureTheory Set Filter Topology Metric

open scoped ENNReal NNReal BigOperators Pointwise

noncomputable section

namespace AnalysisBase.GeometricMeasure

section BrunnMinkowski

namespace CoordBox

variable {n : ℕ}

end CoordBox

/-- **Brunn–Minkowski inequality for finite unions of boxes** (Hadwiger–Ohmann): if `U` and `V`
are nonempty lists of compact coordinate boxes in `ℝⁿ` with pairwise disjoint interiors, then
`(vol U ^ (1 / n) + vol V ^ (1 / n)) ^ n` is at most the Lebesgue measure of the Minkowski sum
of the two unions, where `vol` is the total volume of the boxes in the list. -/
theorem brunn_minkowski_boxUnion {n : ℕ} [NeZero n] (U V : List (CoordBox n))
    (hU : U ≠ []) (hV : V ≠ [])
    (hUp : U.Pairwise fun B₁ B₂ => Disjoint B₁.int B₂.int)
    (hVp : V.Pairwise fun B₁ B₂ => Disjoint B₁.int B₂.int) :
    ENNReal.ofReal ((totalVol U ^ ((1 : ℝ) / n) + totalVol V ^ ((1 : ℝ) / n)) ^ n) ≤
      (volume : Measure (Fin n → ℝ)) (boxUnion U + boxUnion V) := by
  sorry

end BrunnMinkowski

end AnalysisBase.GeometricMeasure
