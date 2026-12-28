/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenges: Closed Range Theorem and Surjectivity Characterizations

Target statements for Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations* (2011), Corollary 2.11 and Theorems 2.19–2.21 for bounded linear operators between real
Banach spaces.
-/

namespace AnalysisBase.FunctionalAnalysis

/-- **Brezis, Corollary 2.11.** For closed subspaces `G` and `L` of a Banach space `E` whose sum
`G ⊔ L` is closed, there exists `C ≥ 0` such that for all `x : E`,
`Metric.infDist x (G ⊓ L : Set E)` is bounded by
`C * (Metric.infDist x (G : Set E) + Metric.infDist x (L : Set E))`. -/
theorem closed_sum_distance_estimate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (G L : Submodule ℝ E) (hG : IsClosed (G : Set E))
    (hL : IsClosed (L : Set E)) (hGL : IsClosed ((G ⊔ L : Submodule ℝ E) : Set E)) :
    ∃ C ≥ 0, ∀ x : E,
      Metric.infDist x (G ⊓ L : Set E) ≤
        C * (Metric.infDist x (G : Set E) + Metric.infDist x (L : Set E)) := by
  sorry

/-- **Brezis, Theorem 2.19 (Closed Range Theorem).** Equivalence of closedness of `A.range` and
`(A.precomp ℝ).range` and the biorthogonal range identities for a bounded linear operator `A`
between real Banach spaces. -/
theorem closed_range_theorem {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : E →L[ℝ] F) :
    (IsClosed (A.range : Set F) ↔
      IsClosed
        ((A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).range :
          Set (StrongDual ℝ E))) ∧
    (IsClosed (A.range : Set F) ↔
      A.range =
        ((A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).ker).orthogonalBilin
          (topDualPairing ℝ F)) ∧
    (IsClosed (A.range : Set F) ↔
      (A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).range =
        A.ker.orthogonalBilin (topDualPairing ℝ E).flip) := by
  sorry

/-- **Brezis, Theorem 2.20.** `A` is surjective if and only if its Banach adjoint `A.precomp ℝ` is
bounded below, if and only if `(A.precomp ℝ).ker = ⊥` and `(A.precomp ℝ).range` is closed. -/
theorem surjective_iff_adjoint_bounded_below {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (A : E →L[ℝ] F) :
    (Function.Surjective A ↔
      ∃ C > 0, ∀ v : StrongDual ℝ F,
        ‖v‖ ≤ C * ‖(A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) v‖) ∧
    (Function.Surjective A ↔
      (A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).ker = ⊥ ∧
        IsClosed
          ((A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E).range :
            Set (StrongDual ℝ E))) := by
  sorry

/-- **Brezis, Theorem 2.21.** The Banach adjoint `A.precomp ℝ` is surjective if and only if `A` is
bounded below, if and only if `A.ker = ⊥` and `A.range` is closed. -/
theorem adjoint_surjective_iff_bounded_below {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (A : E →L[ℝ] F) :
    (Function.Surjective (A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) ↔
      ∃ C > 0, ∀ u : E, ‖u‖ ≤ C * ‖A u‖) ∧
    (Function.Surjective (A.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E) ↔
      A.ker = ⊥ ∧ IsClosed (A.range : Set F)) := by
  sorry

end AnalysisBase.FunctionalAnalysis
