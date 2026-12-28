/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Interface to TauCeti: Lipschitz maps and the Euclidean Hausdorff measure

A restatement, in `AnalysisBase.GeometricMeasure`, of TauCeti's
`LipschitzOnWith.euclideanHausdorffMeasure_image_le`: a map that is `K`-Lipschitz on `s` increases
the `d`-dimensional Euclidean Hausdorff measure `μHE[d]` of `s` by at most the factor `K ^ d`.
It is used for the Jacobian bounds in Evans and Gariepy, *Measure Theory and Fine Properties of
Functions*, revised ed., Lemma 3.3.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace AnalysisBase.GeometricMeasure

/-- A map that is `K`-Lipschitz on `s` increases `μHE[d] s` by at most the factor `K ^ d`. -/
theorem euclideanHausdorffMeasure_image_le_of_lipschitzOnWith {X Y : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K : ℝ≥0} {f : X → Y} {s : Set X} (hf : LipschitzOnWith K f s) (d : ℕ) :
    μHE[d] (f '' s) ≤ (K : ℝ≥0∞) ^ d * μHE[d] s :=
  hf.euclideanHausdorffMeasure_image_le d

end AnalysisBase.GeometricMeasure
