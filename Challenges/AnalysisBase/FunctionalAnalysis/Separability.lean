/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenges: Separability and Metrizability of Weak and Weak-* Balls

Target statements for Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations* (2011), Section 3.6 (Theorems 3.26, 3.28, 3.29, Corollary 3.27) and Exercise 3.24.
-/

open Filter Set Topology

namespace AnalysisBase.FunctionalAnalysis

/-- **Brezis, Theorem 3.26 (p. 73).** If the strong dual `StrongDual ℝ E` of a real normed space
`E` is separable, then `E` is separable. -/
theorem separableSpace_of_strongDual_separableSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace.SeparableSpace (StrongDual ℝ E)] :
    TopologicalSpace.SeparableSpace E := by
  sorry

/-- **Brezis, Corollary 3.27 (p. 73).** A real Banach space `E` is reflexive and separable if and
only if its strong dual `StrongDual ℝ E` is reflexive and separable. -/
theorem reflexive_and_separableSpace_iff_strongDual {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] :
    (Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) ∧
        TopologicalSpace.SeparableSpace E) ↔
      (Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ E)) ∧
        TopologicalSpace.SeparableSpace (StrongDual ℝ E)) := by
  sorry

/-- **Brezis, Theorem 3.28 (p. 74).** The closed unit ball of `StrongDual ℝ E` equipped with the
weak-* topology (`WeakDual ℝ E`) is metrizable if and only if `E` is separable. -/
theorem metrizableSpace_weakDual_closedBall_iff_separableSpace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    TopologicalSpace.MetrizableSpace
        (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1 :
          Set (WeakDual ℝ E)) ↔
      TopologicalSpace.SeparableSpace E := by
  sorry

/-- **Brezis, Theorem 3.29 (p. 74) and Exercise 3.24 (p. 85).** The closed unit ball of a real
normed space `E` equipped with the weak topology (`WeakSpace ℝ E`) is metrizable if and only if
its strong dual `StrongDual ℝ E` is separable. -/
theorem metrizableSpace_weakSpace_closedBall_iff_separableSpace_strongDual {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    TopologicalSpace.MetrizableSpace
        ((toWeakSpace ℝ E).symm ⁻¹' Metric.closedBall (0 : E) 1 :
          Set (WeakSpace ℝ E)) ↔
      TopologicalSpace.SeparableSpace (StrongDual ℝ E) := by
  sorry

end AnalysisBase.FunctionalAnalysis
