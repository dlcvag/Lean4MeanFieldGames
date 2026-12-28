/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenges: Mazur's Lemma and Bounded Decompositions in Closed Sums

Target statements for Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations* (2011), Corollary 3.8 (p. 61) and Theorem 2.10 (p. 37).
-/

open Filter Topology Set

namespace AnalysisBase.FunctionalAnalysis

/-- **Mazur's lemma** (Brezis, Corollary 3.8, p. 61): in a real normed space, if `u n` converges
weakly to `x`, then there exists a sequence `y n` in the convex hull of the `u n` that converges
strongly (in norm) to `x`. -/
theorem exists_tendsto_convexHull_of_weakly_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℕ → E} {x : E}
    (hweak : ∀ f : StrongDual ℝ E, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))) :
    ∃ y : ℕ → E, (∀ n, y n ∈ convexHull ℝ (Set.range u)) ∧ Tendsto y atTop (𝓝 x) := by
  sorry

/-- **Bounded decomposition in a closed sum of closed subspaces** (Brezis, Theorem 2.10, p. 37): if
`G` and `L` are closed linear subspaces of a real Banach space `E` such that `G + L` is closed,
then there exists `C ≥ 0` such that every `z ∈ G + L` admits a decomposition `z = x + y` with
`x ∈ G`, `y ∈ L`, `‖x‖ ≤ C * ‖z‖`, and `‖y‖ ≤ C * ‖z‖`. -/
theorem exists_decomposition_norm_le_of_isClosed_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (G L : Submodule ℝ E)
    (hG : IsClosed (G : Set E)) (hL : IsClosed (L : Set E))
    (hGL : IsClosed ((G + L : Submodule ℝ E) : Set E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ G + L, ∃ x ∈ G, ∃ y ∈ L,
      z = x + y ∧ ‖x‖ ≤ C * ‖z‖ ∧ ‖y‖ ≤ C * ‖z‖ := by
  sorry

end AnalysisBase.FunctionalAnalysis
