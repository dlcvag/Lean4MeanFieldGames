/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.Cylinder

/-!
# Challenge: Poincaré–Wirtinger inequalities on the cylinder

The spatial estimate subtracts each slice's mean. The space-time estimate subtracts the
cylinder mean and controls oscillation by both time and spatial weak derivatives.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace AnalysisBase.Sobolev

/-- Spatial Poincaré–Wirtinger inequality after subtracting the spatial mean on each slice. -/
theorem cylinder_spatial_poincare_wirtinger {d : ℕ} {T : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p)
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} {g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : MemLp f p (cylinderMeasure d T))
    (hg : ∀ i : Fin d, MemLp (g i) p (cylinderMeasure d T))
    (hweak : ∀ i : Fin d, HasWeakSpaceDeriv (d := d) (T := T) i f (g i)) :
    eLpNorm (fun z => f z - ∫ y, f (z.1, y) ∂torusMeasure d)
      p (cylinderMeasure d T) ≤
        (d : ℝ≥0∞) * ∑ i : Fin d, eLpNorm (g i) p (cylinderMeasure d T) := by
  sorry

/-- Space-time Poincaré–Wirtinger inequality after subtracting the cylinder mean. -/
theorem cylinder_poincare_wirtinger {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SobolevGraph d T p) :
    eLpNorm
      (fun z => valueMap d T p u z -
        T⁻¹ * ∫ w, valueMap d T p u w ∂cylinderMeasure d T)
      p (cylinderMeasure d T) ≤
        ((d : ℝ≥0∞) + 1) *
          (ENNReal.ofReal T *
            eLpNorm (timeDerivativeMap d T p u) p (cylinderMeasure d T) +
            ∑ i : Fin d,
              eLpNorm (spaceDerivativeMap d T p i u) p (cylinderMeasure d T)) := by
  sorry

end AnalysisBase.Sobolev
