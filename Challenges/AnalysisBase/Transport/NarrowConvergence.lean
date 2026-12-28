/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Narrow Convergence of Probability Measures and Prokhorov's Theorem

Target statements for `AnalysisBase.Transport.NarrowConvergence`:

* `AnalysisBase.Transport.isCompact_closure_iff_isTightMeasureSet`
* `AnalysisBase.Transport.compactSpace_probabilityMeasure`
* `AnalysisBase.Transport.lowerSemicontinuous_integral_narrow`
-/

open MeasureTheory TopologicalSpace Filter Set Topology
open scoped ENNReal NNReal

namespace AnalysisBase.Transport

/-- **Prokhorov's theorem**: on a Polish space `X`, a set `S` of Borel probability measures is
relatively compact for the topology of narrow convergence (`IsCompact (closure S)`) if and only if
the corresponding set of measures is tight (`IsTightMeasureSet`). -/
theorem isCompact_closure_iff_isTightMeasureSet {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {S : Set (ProbabilityMeasure X)} :
    IsCompact (closure S) ↔
      IsTightMeasureSet {((μ : ProbabilityMeasure X) : Measure X) | μ ∈ S} := by
  sorry

/-- On a compact metric space `X`, the space `ProbabilityMeasure X` of Borel probability measures
equipped with the topology of narrow convergence is compact. -/
theorem compactSpace_probabilityMeasure (X : Type*)
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] :
    CompactSpace (ProbabilityMeasure X) := by
  sorry

/-- On a metric space `X`, for any lower semicontinuous function `f : X → EReal` bounded below by
a real constant, the extended Lebesgue integral functional
`μ ↦ ∫⁻ x, (f x).toENNReal ∂μ - ∫⁻ x, (-f x).toENNReal ∂μ` taking values in `EReal` is narrowly
lower semicontinuous on `ProbabilityMeasure X`. -/
theorem lowerSemicontinuous_integral_narrow {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → EReal} (hf : LowerSemicontinuous f)
    (hbdd : ∃ c : ℝ, ∀ x : X, (c : EReal) ≤ f x) :
    LowerSemicontinuous fun μ : ProbabilityMeasure X =>
      ((∫⁻ x, (f x).toENNReal ∂(μ : Measure X) : ℝ≥0∞) : EReal) -
        ((∫⁻ x, (-f x).toENNReal ∂(μ : Measure X) : ℝ≥0∞) : EReal) := by
  sorry

end AnalysisBase.Transport
