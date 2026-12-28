/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenges: Kakutani's Theorem and Weak Compactness in Reflexive Spaces

Target statements for Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations* (2011), Section 3.5: Theorem 3.17 and Corollaries 3.21–3.23.
-/

open Filter Topology Set

namespace AnalysisBase.FunctionalAnalysis

/-- **Brezis, Corollary 3.22.** Every bounded, closed, convex subset of a reflexive real normed
space is compact in the weak topology `σ(E, E⋆)`. -/
theorem closed_convex_bounded_weakly_compact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {K : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_bdd : Bornology.IsBounded K) :
    IsCompact (toWeakSpace ℝ E '' K) := by
  sorry

/-- **Brezis, Theorem 3.17 (Kakutani).** A real Banach space `E` is reflexive if and only if its
closed unit ball is compact in the weak topology `σ(E, E⋆)`. -/
theorem kakutani_reflexive_iff_weakly_compact_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) ↔
      IsCompact (toWeakSpace ℝ E '' Metric.closedBall (0 : E) 1) := by
  sorry

/-- **Brezis, Corollary 3.21.** A real Banach space `E` is reflexive if and only if its strong dual
`StrongDual ℝ E` is reflexive. -/
theorem reflexive_iff_dual_reflexive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) ↔
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ E)) := by
  sorry

/-- **Brezis, Corollary 3.23.** A proper, convex, lower semicontinuous, coercive extended-real
functional on a closed convex subset of a reflexive real Banach space attains its minimum. -/
theorem convex_coercive_minimizer_exists {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {A : Set E} (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    {φ : E → EReal}
    (hφ_conv : Convex ℝ {p : E × ℝ | p.1 ∈ A ∧ φ p.1 ≤ (p.2 : EReal)})
    (hφ_lsc : LowerSemicontinuousOn φ A)
    (hφ_bot : ∀ x ∈ A, φ x ≠ ⊥)
    (hφ_proper : ∃ a ∈ A, φ a ≠ ⊤)
    (hφ_coerc : Tendsto φ (Filter.principal A ⊓ Bornology.cobounded E) (𝓝 ⊤)) :
    ∃ x₀ ∈ A, IsMinOn φ A x₀ := by
  sorry

end AnalysisBase.FunctionalAnalysis
