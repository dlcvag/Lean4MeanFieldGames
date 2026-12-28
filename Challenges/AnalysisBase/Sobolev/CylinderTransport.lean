/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.Cylinder

/-!
# Cylinder transport and gradient integrability

The spatial quotient, retaining time, carries the product of restricted time measure and
fundamental-cell volume to the cylinder measure, and so preserves native `eLpNorm`. The weak
spatial derivative coordinates of the cylinder Sobolev graph assemble into a Euclidean field in
`Lp`. These adapt the setting of Gomes–Üçer (2026), Problem `prob.mfg`, `main.tex`
lines 204–205, and the use of `Dυ ∈ Lγ(Q)` at line 1472 following equation `defA`
(lines 1461–1466); they are formalization adapters, not numbered results of the paper.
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
  sorry

/-- Native scalar and vector Lp seminorms agree with the fundamental-cylinder lift. -/
theorem cylinder_quotient_eLpNorm {d : ℕ} {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] (p : ℝ≥0∞) (f : ℝ × UnitAddTorus (Fin d) → E)
    (hf : AEStronglyMeasurable f (cylinderMeasure d T)) :
    eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      f (z.1, torusQuotient d z.2)) p
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (euclideanCell d))) =
      eLpNorm f p (cylinderMeasure d T) := by
  sorry

/-- The weak spatial coordinate derivatives assemble into the Euclidean momentum field. -/
theorem memLp_cylinder_gradient {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SobolevGraph d T p) :
    MemLp (fun z => (WithLp.toLp 2 (fun i : Fin d => u.1 (some (some i)) z) :
      EuclideanSpace ℝ (Fin d))) p (cylinderMeasure d T) := by
  sorry

end AnalysisBase.Sobolev
