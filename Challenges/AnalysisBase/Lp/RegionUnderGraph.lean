/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Lebesgue measurability of the region under the graph

Null measurability in `ℝ^n × ℝ` of `{(x, y) | 0 ≤ y ≤ f x}` for an almost-everywhere measurable
function `f : ℝ^n → [0, ∞]` (Evans-Gariepy, Lemma 2.3).
-/

namespace AnalysisBase.Lp

open MeasureTheory Set
open scoped ENNReal

/-- **Region under the graph is Lebesgue measurable** (Evans-Gariepy, Lemma 2.3, p. 87). -/
theorem nullMeasurableSet_regionUnderGraph {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hf : AEMeasurable f volume) :
    NullMeasurableSet {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 ≤ p.2 ∧ ENNReal.ofReal p.2 ≤ f p.1}
      (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)) := by
  sorry

end AnalysisBase.Lp
