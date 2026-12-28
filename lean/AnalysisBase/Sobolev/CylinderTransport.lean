/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.Cylinder

/-!
# Cylinder transport and gradient integrability

The spatial quotient transports the product of restricted time and cell volume to the
cylinder measure and preserves native `eLpNorm`. The spatial coordinates of the existing
Sobolev graph assemble into an `Lp` Euclidean momentum field.
-/

open MeasureTheory Set
open scoped ENNReal
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace AnalysisBase.Sobolev

/-- The spatial quotient, retaining time, preserves the finite-cylinder measure. -/
theorem cylinder_quotient_measurePreserving (d : ℕ) (T : ℝ) :
    MeasurePreserving
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) => (z.1, torusQuotient d z.2))
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (euclideanCell d)))
      (cylinderMeasure d T) := by
  exact (MeasurePreserving.id (volume.restrict (Ioo 0 T))).prod
    (torusQuotient_measurePreserving d)

/-- Native scalar and vector Lp seminorms agree with the fundamental-cylinder lift. -/
theorem cylinder_quotient_eLpNorm {d : ℕ} {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] (p : ℝ≥0∞) (f : ℝ × UnitAddTorus (Fin d) → E)
    (hf : AEStronglyMeasurable f (cylinderMeasure d T)) :
    eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      f (z.1, torusQuotient d z.2)) p
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (euclideanCell d))) =
      eLpNorm f p (cylinderMeasure d T) := by
  exact eLpNorm_comp_measurePreserving hf (cylinder_quotient_measurePreserving d T)

/-- The weak spatial coordinate derivatives assemble into the Euclidean momentum field. -/
theorem memLp_cylinder_gradient {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SobolevGraph d T p) :
    MemLp (fun z => (WithLp.toLp 2 (fun i : Fin d => u.1 (some (some i)) z) :
      EuclideanSpace ℝ (Fin d))) p (cylinderMeasure d T) := by
  exact MemLp.of_eval_piLp fun i => Lp.memLp (u.1 (some (some i)))

end AnalysisBase.Sobolev
