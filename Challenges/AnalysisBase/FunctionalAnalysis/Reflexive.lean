/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: reflexive spaces

Reflexivity is stated as surjectivity of the canonical map into the bidual, since Mathlib has no
predicate for it on normed spaces.
-/

open Filter Topology

namespace AnalysisBase.FunctionalAnalysis

/-- A product of two reflexive spaces is reflexive. -/
theorem reflexive_prod {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (X × Y)) := by
  sorry

/-- A finite product of reflexive spaces is reflexive. -/
theorem reflexive_pi {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)]
    (hE : ∀ i, Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (E i))) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (∀ i, E i)) := by
  sorry

/-- A closed subspace of a reflexive space is reflexive. -/
theorem reflexive_of_isClosed {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (S : Submodule ℝ X) (hS : IsClosed (S : Set X)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ S) := by
  sorry

/-- In a reflexive space with a separable dual, every bounded sequence has a weakly convergent
subsequence. -/
theorem exists_subseq_weakly_tendsto {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    [TopologicalSpace.SeparableSpace (StrongDual ℝ X)] {u : ℕ → X}
    (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (x : X) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ f : StrongDual ℝ X, Tendsto (fun n => f (u (φ n))) atTop (𝓝 (f x)) := by
  sorry

end AnalysisBase.FunctionalAnalysis
