/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic

/-!
# Challenge: Convex Conjugate of Integral Functionals on `L^p`
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace AnalysisBase.Convex

/-- **Convex conjugate of an extended integral functional on `L^p`** (Ekeland–Témam, Chapter IX,
§2.1, Proposition 2.1 and Remark 2.1, printed pp. 271–273, Carathéodory case). -/
theorem conjugate_extended_integral
    {X E : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    {g : X → E → ℝ}
    (hmeas : ∀ ξ : E, AEStronglyMeasurable (fun x => g x ξ) μ)
    (hcont : ∀ᵐ x ∂μ, Continuous (g x))
    (hneg : ∀ u : Lp E p μ, (∫⁻ x, ENNReal.ofReal (-g x (u x)) ∂μ) ≠ ⊤)
    (hu₀ : ∃ u₀ : Lp E p μ, Integrable (fun x => g x (u₀ x)) μ)
    (v : Lp E q μ) :
    conjugate
        (fun u : Lp E p μ =>
          ((∫⁻ x, ENNReal.ofReal (g x (u x)) ∂μ : ℝ≥0∞) : EReal) -
            ((∫⁻ x, ENNReal.ofReal (-g x (u x)) ∂μ : ℝ≥0∞) : EReal))
        ((innerSL ℝ).lpPairing μ q p v) =
      ((∫⁻ x, (conjugate (fun ξ => (g x ξ : EReal)) (innerSL ℝ (v x))).toENNReal ∂μ : ℝ≥0∞) :
          EReal) -
        ((∫⁻ x, (-(conjugate (fun ξ => (g x ξ : EReal)) (innerSL ℝ (v x)))).toENNReal ∂μ :
            ℝ≥0∞) : EReal) := by
  sorry

/-- **Convex conjugate of an integral functional on `L^p`** (Ekeland–Témam, Chapter IV, §1.2,
Proposition 1.2, printed p. 78). -/
theorem conjugate_integral
    {X E : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    {g : X → E → ℝ}
    (hmeas : ∀ ξ : E, AEStronglyMeasurable (fun x => g x ξ) μ)
    (hcont : ∀ᵐ x ∂μ, Continuous (g x))
    (hint : ∀ u : Lp E p μ, Integrable (fun x => g x (u x)) μ)
    (v : Lp E q μ) :
    conjugate (fun u : Lp E p μ => ((∫ x, g x (u x) ∂μ : ℝ) : EReal))
        ((innerSL ℝ).lpPairing μ q p v) =
      ((∫⁻ x, (conjugate (fun ξ => (g x ξ : EReal)) (innerSL ℝ (v x))).toENNReal ∂μ : ℝ≥0∞) :
          EReal) -
        ((∫⁻ x, (-(conjugate (fun ξ => (g x ξ : EReal)) (innerSL ℝ (v x)))).toENNReal ∂μ :
            ℝ≥0∞) : EReal) := by
  sorry

end AnalysisBase.Convex
