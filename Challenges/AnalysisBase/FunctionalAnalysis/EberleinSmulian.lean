/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Eberlein–Šmulian reflexivity criterion

The Eberlein–Šmulian theorem for reflexivity: a real Banach space in which every bounded sequence
admits a weakly convergent subsequence is reflexive, following Haim Brezis,
*Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011),
Section 3.5, Theorem 3.19, printed p. 70.
-/

open Filter Topology

namespace AnalysisBase.FunctionalAnalysis

/-- **Eberlein–Šmulian theorem** (Brezis, Section 3.5, Theorem 3.19, printed p. 70). -/
theorem reflexive_of_forall_bounded_exists_subseq_weakly_tendsto {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hseq : ∀ u : ℕ → E, Bornology.IsBounded (Set.range u) →
      ∃ (x : E) (φ : ℕ → ℕ), StrictMono φ ∧
        ∀ f : StrongDual ℝ E, Tendsto (fun n => f (u (φ n))) atTop (𝓝 (f x))) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
  sorry

end AnalysisBase.FunctionalAnalysis
