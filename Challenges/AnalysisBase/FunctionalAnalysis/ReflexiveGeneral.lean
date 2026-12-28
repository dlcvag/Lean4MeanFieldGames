/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Milman–Pettis and Eberlein–Šmulian
-/

open Filter Topology

namespace AnalysisBase.FunctionalAnalysis

/-- **Milman–Pettis.** A uniformly convex Banach space is reflexive. -/
theorem reflexive_of_uniformConvexSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [UniformConvexSpace X] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) := by
  sorry

/-- **Eberlein–Šmulian, sequential form.** In a reflexive space, every bounded sequence has a weakly
convergent subsequence. No separability is assumed. -/
theorem exists_subseq_weakly_tendsto_of_reflexive {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) {u : ℕ → X}
    (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (x : X) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ f : StrongDual ℝ X, Tendsto (fun n => f (u (φ n))) atTop (𝓝 (f x)) := by
  sorry

end AnalysisBase.FunctionalAnalysis
