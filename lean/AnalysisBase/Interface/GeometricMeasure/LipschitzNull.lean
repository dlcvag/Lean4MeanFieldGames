/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.Analysis.InnerProductSpace.NormDet

/-!
# Interface to TauCeti: Lipschitz maps and null sets, continuity of the Jacobian

Restatements, in `AnalysisBase.GeometricMeasure`, of TauCeti's results that a map which is
Lipschitz on a Lebesgue null set of `ℝⁿ` has a null image in `ℝᵐ` for `n ≤ m`
(`LipschitzOnWith.addHaar_image_eq_zero`), and that the Jacobian `LinearMap.normDet` depends
continuously on the linear map (`ContinuousLinearMap.continuous_normDet`). Both are used in
Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed., Section 3.
-/

open MeasureTheory Module Set
open scoped NNReal

namespace AnalysisBase.GeometricMeasure

/-- A map `ℝⁿ → ℝᵐ`, `n ≤ m`, that is Lipschitz on a Lebesgue null set has a null image. -/
theorem volume_image_eq_zero_of_lipschitzOnWith {n m : ℕ} (hnm : n ≤ m) {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hf : LipschitzOnWith K f s) (hs : volume s = 0) : volume (f '' s) = 0 :=
  hf.addHaar_image_eq_zero volume volume (by simpa using hnm) hs

/-- The Jacobian `normDet` of a continuous linear map depends continuously on the map. -/
theorem continuous_normDet {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] :
    Continuous fun A : U →L[ℝ] V => (A : U →ₗ[ℝ] V).normDet :=
  ContinuousLinearMap.continuous_normDet

end AnalysisBase.GeometricMeasure
