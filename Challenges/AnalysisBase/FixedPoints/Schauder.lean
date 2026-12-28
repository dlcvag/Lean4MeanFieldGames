/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Schauder projection and Schauder's fixed-point theorem

Finite-dimensional Schauder projection on a compact subset of a real normed space and
Schauder's fixed-point theorem on a nonempty compact convex subset.
-/

namespace AnalysisBase.FixedPoints

/-- **Schauder projection** on a nonempty compact subset of a real normed space. -/
theorem schauder_projection {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} (hK_ne : K.Nonempty) (hK_compact : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset X) (P : X → X), s.Nonempty ∧ (s : Set X) ⊆ K ∧ ContinuousOn P K ∧
      Set.MapsTo P K (convexHull ℝ (s : Set X)) ∧ ∀ u ∈ K, ‖P u - u‖ < ε := by
  sorry

/-- **Schauder's fixed-point theorem** on a nonempty compact convex subset of a real normed
space. -/
theorem schauder_fixed_point {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} (hK_ne : K.Nonempty) (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    {A : X → X} (hA_cont : ContinuousOn A K) (hA_maps : Set.MapsTo A K K) :
    ∃ u ∈ K, A u = u := by
  sorry

end AnalysisBase.FixedPoints
