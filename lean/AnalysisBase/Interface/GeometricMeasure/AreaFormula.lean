/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import TauCeti.MeasureTheory.Function.AreaFormula

/-!
# Interface to TauCeti's area formula

A restatement, in `AnalysisBase.GeometricMeasure`, of TauCeti's area formula for a map which is
injective on a measurable set and differentiable there with injective derivative, with the
Euclidean Hausdorff measure `μHE` (Evans and Gariepy, *Measure Theory and Fine Properties of
Functions*, revised ed., §3.3, Theorem 3.8).
-/

open MeasureTheory Module Set
open scoped ENNReal

namespace AnalysisBase.GeometricMeasure

/-- **The area formula** for injective maps with injective derivative
(`TauCeti.MeasureTheory.Function.AreaFormula`). -/
theorem lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image
    {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {f : U → V} {s : Set U}
    (hs : MeasurableSet s) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hinj : ∀ x ∈ s, Function.Injective (fderiv ℝ f x)) (hf : InjOn f s) :
    ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x : U →ₗ[ℝ] V).normDet =
      μHE[finrank ℝ U] (f '' s) :=
  MeasureTheory.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image hs hd hinj hf

end AnalysisBase.GeometricMeasure
