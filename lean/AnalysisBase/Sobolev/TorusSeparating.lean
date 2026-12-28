/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusMeasureDetermination

/-!
# Smooth periodic functions separate the points of the torus

Two distinct points of `𝕋ᵈ` are separated by a smooth periodic function. This is the input of the
Stone–Weierstrass density arguments on the torus and on the cylinder
(`AnalysisBase.Lp.TestPositivityTorus`, `AnalysisBase.Sobolev.CylinderPositivity`). It follows
from the fact that a measure on the torus is determined by its integrals against smooth periodic
functions. The declaration keeps its namespace `AnalysisBase.Sobolev.CylinderPositivity`, from
which it was moved.

* `AnalysisBase.Sobolev.CylinderPositivity.exists_smoothPeriodic_separating`
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.BoundedVariation

namespace AnalysisBase.Sobolev.CylinderPositivity

noncomputable section

/-- Two distinct points of the torus are separated by a smooth periodic function. -/
theorem exists_smoothPeriodic_separating {d : ℕ} {x y : UnitAddTorus (Fin d)} (hxy : x ≠ y) :
    ∃ θ : SmoothPeriodic d, θ.toTorus x ≠ θ.toTorus y := by
  by_contra h
  push Not at h
  have hmeas : Measure.dirac x = Measure.dirac y := by
    apply measure_eq_of_smoothPeriodic
    intro θ
    rw [integral_dirac' _ _
        (AnalysisBase.Sobolev.TorusDensity.continuous_toTorus θ).measurable.stronglyMeasurable,
      integral_dirac' _ _
        (AnalysisBase.Sobolev.TorusDensity.continuous_toTorus θ).measurable.stronglyMeasurable]
    exact h θ
  have h1 := congrArg (fun m : Measure (UnitAddTorus (Fin d)) => m {x}) hmeas
  simp only [Measure.dirac_apply' _ (measurableSet_singleton _)] at h1
  by_cases hyx : y = x
  · exact hxy hyx.symm
  · simp [hyx] at h1

end

end AnalysisBase.Sobolev.CylinderPositivity
