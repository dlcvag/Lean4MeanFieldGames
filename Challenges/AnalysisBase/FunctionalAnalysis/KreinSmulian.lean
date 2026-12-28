/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenges: Weak–Strong Continuity and Banach–Dieudonné–Krein–Šmulian

Target statements for Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations* (2011), Theorems 3.10 and 3.33.
-/

namespace AnalysisBase.FunctionalAnalysis

/-- **Brezis Theorem 3.10**: A linear operator between real Banach spaces is continuous in the
strong topologies if and only if it is continuous in the weak topologies. -/
theorem weak_strong_continuity_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E →ₗ[ℝ] F) :
    Continuous T ↔
      Continuous (fun x : WeakSpace ℝ E => toWeakSpace ℝ F (T ((toWeakSpace ℝ E).symm x))) := by
  sorry

/-- **Brezis Theorem 3.33 (Banach–Dieudonné–Krein–Šmulian)**: A convex subset `C` of the dual of a
real Banach space `E` is weak-* closed if and only if `C ∩ B(0, r)` is weak-* closed for every
`r : ℝ`, and if and only if `C ∩ B(0, n)` is weak-* closed for every `n : ℕ`. -/
theorem banach_dieudonne_krein_smulian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {C : Set (StrongDual ℝ E)} (hC : Convex ℝ C) :
    (IsClosed (WeakDual.toStrongDual ⁻¹' C) ↔
      ∀ r : ℝ, IsClosed (WeakDual.toStrongDual ⁻¹' (C ∩ Metric.closedBall 0 r))) ∧
    (IsClosed (WeakDual.toStrongDual ⁻¹' C) ↔
      ∀ n : ℕ, IsClosed (WeakDual.toStrongDual ⁻¹' (C ∩ Metric.closedBall 0 n))) := by
  sorry

end AnalysisBase.FunctionalAnalysis
