/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.Cylinder

/-!
# Challenge: Test density and first-order calculus on the cylinder

The three headline contracts use only the cylinder specification: componentwise Sobolev
approximation by periodic `C¹` tests, multiplication by a test, and scalar `C¹` composition.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace AnalysisBase.Sobolev

/-- Periodic `C¹` tests approximate every finite-exponent cylinder Sobolev graph element
in value, time derivative, and every spatial derivative. -/
theorem cylinder_sobolev_test_density {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : SobolevGraph d T p) : ∃ φ : ℕ → C1PeriodicTest d, Tendsto (fun k => eLpNorm
        ((φ k).toCylinder - (valueMap d T p u : ℝ × UnitAddTorus (Fin d) → ℝ))
        p (cylinderMeasure d T)) atTop (𝓝 0) ∧ Tendsto (fun k => eLpNorm
        ((φ k).timeDeriv - (timeDerivativeMap d T p u : ℝ × UnitAddTorus (Fin d) → ℝ))
        p (cylinderMeasure d T)) atTop (𝓝 0) ∧ ∀ i : Fin d, Tendsto (fun k => eLpNorm
        ((φ k).spaceDeriv i - (spaceDerivativeMap d T p i u : ℝ × UnitAddTorus (Fin d) → ℝ))
        p (cylinderMeasure d T)) atTop (𝓝 0) := by
  sorry

/-- Multiplication by a periodic `C¹` cylinder test preserves each weak derivative
relation, with the derivative given by the Leibniz rule. -/
theorem cylinder_test_multiplier {d : ℕ} {T : ℝ} (φ : C1PeriodicTest d) :
    (∀ {f g : ℝ × UnitAddTorus (Fin d) → ℝ},
      HasWeakTimeDeriv (T := T) f g → HasWeakTimeDeriv (T := T) (fun z => φ.toCylinder z * f z)
          (fun z => φ.timeDeriv z * f z + φ.toCylinder z * g z)) ∧
    (∀ (i : Fin d) {f g : ℝ × UnitAddTorus (Fin d) → ℝ}, HasWeakSpaceDeriv (T := T) i f g →
        HasWeakSpaceDeriv (T := T) i (fun z => φ.toCylinder z * f z)
          (fun z => φ.spaceDeriv i z * f z + φ.toCylinder z * g z)) := by
  sorry

/-- Composition with a scalar `C¹` function with globally bounded derivative preserves
each cylinder weak derivative relation, with the classical chain-rule formula. -/
theorem cylinder_smooth_chain_rule {d : ℕ} {T : ℝ}
    {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) {C : ℝ} (hC : ∀ s, ‖deriv G s‖ ≤ C) :
    (∀ {f g : ℝ × UnitAddTorus (Fin d) → ℝ}, HasWeakTimeDeriv (T := T) f g →
        HasWeakTimeDeriv (T := T) (fun z => G (f z)) (fun z => deriv G (f z) * g z)) ∧
    (∀ (i : Fin d) {f g : ℝ × UnitAddTorus (Fin d) → ℝ}, HasWeakSpaceDeriv (T := T) i f g →
        HasWeakSpaceDeriv (T := T) i (fun z => G (f z)) (fun z => deriv G (f z) * g z)) := by
  sorry

end AnalysisBase.Sobolev
