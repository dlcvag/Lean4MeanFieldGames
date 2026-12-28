/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: countable orthonormal bases of separable Hilbert spaces

Every separable Hilbert space over `ℝ` or `ℂ` has a countable orthonormal family with dense linear
span (Brezis, Theorem 5.11).
-/

open scoped InnerProductSpace

namespace AnalysisBase.FunctionalAnalysis

variable (𝕜 : Type*) [RCLike 𝕜]

/-- **Countable orthonormal basis of a separable Hilbert space.** Every separable Hilbert space `H`
over `𝕜` admits a subset `S ⊆ ℕ` and an orthonormal family `e : S → H` whose `𝕜`-linear span is
dense in `H` (Brezis, Theorem 5.11). -/
theorem exists_countable_orthonormal_basis {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] :
    ∃ (S : Set ℕ) (e : S → H), Orthonormal 𝕜 e ∧
      (Submodule.span 𝕜 (Set.range e)).topologicalClosure = ⊤ := by
  sorry

end AnalysisBase.FunctionalAnalysis
