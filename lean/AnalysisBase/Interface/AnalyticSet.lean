/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import TauCeti.MeasureTheory.MeasurableSpace.Analytic

/-!
# Interface to TauCeti's theorem that analytic sets are universally measurable

Thin interface layer restating `TauCeti.MeasureTheory.AnalyticSet.nullMeasurableSet`, from
`TauCeti/MeasureTheory/MeasurableSpace/Analytic.lean`, in `AnalysisBase.Stochastic.Upstream`.
Nothing is proved here: library modules use it, without importing TauCeti directly, to show that the
first exit times of a process from a Borel set are random variables. Mathlib has that the image of a
Borel set under a Borel map is analytic (`MeasurableSet.analyticSet_image`), but at the pinned
version it doesn't have that analytic sets are measurable up to null sets.
-/

open MeasureTheory

namespace AnalysisBase.Stochastic.Upstream

/-- **Lusin's theorem**: an analytic subset of a metrizable space is measurable up to a null set,
for every s-finite measure on a σ-algebra that contains the Borel sets. -/
theorem nullMeasurableSet_of_analyticSet {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {S : Set X}
    (hS : AnalyticSet S) (μ : Measure X) [SFinite μ] : NullMeasurableSet S μ :=
  TauCeti.MeasureTheory.AnalyticSet.nullMeasurableSet hS μ

end AnalysisBase.Stochastic.Upstream
