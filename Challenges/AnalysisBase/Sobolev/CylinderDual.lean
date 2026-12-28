/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.Cylinder
import AnalysisBase.Spec.Sobolev.CylinderTrace

/-!
# Coefficient functionals on the cylinder Sobolev graph

Dual-exponent coefficients define a unique bounded linear functional on the product of a
cylinder `Lp` space and the first-order Sobolev graph, with an initial-trace pairing, and its
operator norm is bounded by the coefficient norms and the trace constant. These extract the
bounded-functional assembly in the proof of Proposition 3.1 of Gomes–Üçer (2026), following
equation (3.1) (`defA`); they are not separately stated in the paper.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem

namespace AnalysisBase.Sobolev

/-- Dual-exponent cylinder coefficients and an initial coefficient determine a unique
bounded linear functional on the product of `Lp` and the Sobolev graph. -/
theorem existsUnique_cylinder_coefficient_functional
    {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (f a : ℝ × UnitAddTorus (Fin d) → ℝ)
    (b : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ)
    (c : UnitAddTorus (Fin d) → ℝ)
    (hf : MemLp f (ENNReal.conjExponent p) (cylinderMeasure d T))
    (ha : MemLp a (ENNReal.conjExponent q) (cylinderMeasure d T))
    (hb : ∀ i, MemLp (b i) (ENNReal.conjExponent q) (cylinderMeasure d T))
    (hc : MemLp c (ENNReal.conjExponent q) (torusMeasure d)) :
    ∃! F : StrongDual ℝ (CylinderLp d T p × SobolevGraph d T q),
      ∀ (η : CylinderLp d T p) (ν : SobolevGraph d T q),
        F (η, ν) =
          (∫ z, f z * η z + a z * ν.1 (some none) z +
            ∑ i, b i z * ν.1 (some (some i)) z ∂cylinderMeasure d T) -
            ∫ x, c x * initialSlice ν x ∂torusMeasure d := by
  sorry

/-- Quantitative boundedness of the cylinder functional induced by dual-exponent coefficients. -/
theorem norm_cylinder_coefficient_functional_le
    {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (f a : ℝ × UnitAddTorus (Fin d) → ℝ)
    (b : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ)
    (c : UnitAddTorus (Fin d) → ℝ)
    (hf : MemLp f (ENNReal.conjExponent p) (cylinderMeasure d T))
    (ha : MemLp a (ENNReal.conjExponent q) (cylinderMeasure d T))
    (hb : ∀ i, MemLp (b i) (ENNReal.conjExponent q) (cylinderMeasure d T))
    (hc : MemLp c (ENNReal.conjExponent q) (torusMeasure d))
    (F : StrongDual ℝ (CylinderLp d T p × SobolevGraph d T q))
    (hF : ∀ (η : CylinderLp d T p) (ν : SobolevGraph d T q),
      F (η, ν) =
        (∫ z, f z * η z + a z * ν.1 (some none) z +
          ∑ i, b i z * ν.1 (some (some i)) z ∂cylinderMeasure d T) -
          ∫ x, c x * initialSlice ν x ∂torusMeasure d) :
    ‖F‖ ≤ ‖hf.toLp f‖ + ‖ha.toLp a‖ + (∑ i, ‖(hb i).toLp (b i)‖) +
      ‖hc.toLp c‖ * (T⁻¹ * T ^ (1 - q.toReal⁻¹) + 2 * T ^ (1 - q.toReal⁻¹)) := by
  sorry

end AnalysisBase.Sobolev
