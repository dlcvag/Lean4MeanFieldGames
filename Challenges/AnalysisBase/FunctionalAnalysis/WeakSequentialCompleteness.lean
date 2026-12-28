/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: reflexive spaces are weakly sequentially complete

Independent challenge statement for `AnalysisBase.FunctionalAnalysis.WeakSequentialCompleteness`.
-/

open Filter Topology

namespace AnalysisBase.FunctionalAnalysis

/-- **Friedman, Theorem 4.10.9** (printed p. 163): a reflexive normed space is weakly sequentially
complete. If the canonical embedding of the real normed space `E` into its bidual is surjective and
`f (x n)` is a Cauchy sequence for every continuous linear functional `f`, then there is `y ∈ E`
with `f (x n) → f y` for every such `f`. -/
theorem exists_weakly_tendsto_of_weakly_cauchy_of_reflexive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {x : ℕ → E} (hx : ∀ f : StrongDual ℝ E, CauchySeq (fun n => f (x n))) :
    ∃ y : E, ∀ f : StrongDual ℝ E, Tendsto (fun n => f (x n)) atTop (𝓝 (f y)) := by
  sorry

end AnalysisBase.FunctionalAnalysis
