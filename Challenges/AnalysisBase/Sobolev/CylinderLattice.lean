/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.Cylinder

/-!
# Challenge: Positive parts, maxima, and locality on the cylinder

Stampacchia's truncation formulas for weak time and spatial derivatives on `(0, T) × 𝕋^d`,
vanishing of weak derivatives on the zero level set, and the pointwise maximum in the cylinder
Sobolev graph.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace AnalysisBase.Sobolev

/-- **Stampacchia's theorem for weak time derivatives on `(0, T) × 𝕋^d`**. -/
theorem cylinder_time_positive_part {d : ℕ} {T : ℝ} {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hfg : Cylinder.HasWeakTimeDeriv (d := d) (T := T) f g) :
    Cylinder.HasWeakTimeDeriv (d := d) (T := T)
      (fun z => max (f z) 0) (fun z => if 0 < f z then g z else 0) ∧
    Cylinder.HasWeakTimeDeriv (d := d) (T := T)
      (fun z => max (-f z) 0) (fun z => if f z < 0 then -g z else 0) ∧
    Cylinder.HasWeakTimeDeriv (d := d) (T := T) (fun z => |f z|)
      (fun z => if 0 < f z then g z else if f z < 0 then -g z else 0) := by
  sorry

/-- **Stampacchia's theorem for weak spatial derivatives on `(0, T) × 𝕋^d`**. -/
theorem cylinder_space_positive_part {d : ℕ} {T : ℝ} (i : Fin d)
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hfg : Cylinder.HasWeakSpaceDeriv (d := d) (T := T) i f g) :
    Cylinder.HasWeakSpaceDeriv (d := d) (T := T) i
      (fun z => max (f z) 0) (fun z => if 0 < f z then g z else 0) ∧
    Cylinder.HasWeakSpaceDeriv (d := d) (T := T) i
      (fun z => max (-f z) 0) (fun z => if f z < 0 then -g z else 0) ∧
    Cylinder.HasWeakSpaceDeriv (d := d) (T := T) i (fun z => |f z|)
      (fun z => if 0 < f z then g z else if f z < 0 then -g z else 0) := by
  sorry

/-- **Vanishing of cylinder weak derivatives on the zero level set**. -/
theorem cylinder_weak_derivative_zero_on_zero_set {d : ℕ} {T : ℝ}
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} :
    (∀ {g : ℝ × UnitAddTorus (Fin d) → ℝ},
      Cylinder.HasWeakTimeDeriv (d := d) (T := T) f g →
      ∀ᵐ z ∂Cylinder.cylinderMeasure d T, f z = 0 → g z = 0) ∧
    (∀ (i : Fin d) {g : ℝ × UnitAddTorus (Fin d) → ℝ},
      Cylinder.HasWeakSpaceDeriv (d := d) (T := T) i f g →
      ∀ᵐ z ∂Cylinder.cylinderMeasure d T, f z = 0 → g z = 0) := by
  sorry

/-- **Pointwise maximum in the cylinder Sobolev graph**. -/
theorem cylinder_sobolev_max {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : Cylinder.SobolevGraph d T p) :
    ∃ w : Cylinder.SobolevGraph d T p,
      ((w.1 none : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[Cylinder.cylinderMeasure d T]
        fun z => max (u.1 none z) (v.1 none z)) ∧
      ∀ dir : Option (Fin d),
        (w.1 (some dir) : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[Cylinder.cylinderMeasure d T]
          fun z => if v.1 none z ≤ u.1 none z then u.1 (some dir) z else v.1 (some dir) z := by
  sorry

end AnalysisBase.Sobolev
