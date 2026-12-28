/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenges: Finite-Dimensional and Finite-Codimensional Subspaces

Target statements for Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations* (2011), Propositions 11.3, 11.4, 11.6, and 11.7.
-/

namespace AnalysisBase.FunctionalAnalysis

/-- **Brezis, Proposition 11.3.** A real normed space `E` is finite-dimensional if and only if its
topological dual `StrongDual ℝ E` is finite-dimensional, and
`finrank ℝ (StrongDual ℝ E) = finrank ℝ E`. -/
theorem finiteDimensional_dual_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (FiniteDimensional ℝ E ↔ FiniteDimensional ℝ (StrongDual ℝ E)) ∧
    Module.finrank ℝ (StrongDual ℝ E) = Module.finrank ℝ E := by
  sorry

/-- **Brezis, Proposition 11.4.** In a real Banach space `E`, a finite-dimensional subspace `X` is
closed and topologically complemented, `M ⊔ X` is closed for any closed subspace `M`, and `M ⊔ X`
is topologically complemented if and only if `M` is. -/
theorem finiteDimensional_subspace_complemented {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (M X : Submodule ℝ E)
    (hM : IsClosed (M : Set E)) [FiniteDimensional ℝ X] :
    IsClosed (X : Set E) ∧
    X.ClosedComplemented ∧
    IsClosed ((M ⊔ X : Submodule ℝ E) : Set E) ∧
    ((M ⊔ X).ClosedComplemented ↔ M.ClosedComplemented) := by
  sorry

/-- **Brezis, Proposition 11.6.** Every closed subspace `M` of finite codimension in a real Banach
space `E` admits a finite-dimensional topological complement `X` contained in any prescribed dense
subspace `D`, with `finrank ℝ X = finrank ℝ (E ⧸ M)`. -/
theorem finite_codimensional_closed_complemented {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (M D : Submodule ℝ E)
    (hM : IsClosed (M : Set E)) [FiniteDimensional ℝ (E ⧸ M)]
    (hD : Dense (D : Set E)) :
    ∃ X : Submodule ℝ E,
      X ≤ D ∧ FiniteDimensional ℝ X ∧ Submodule.IsTopCompl M X ∧
      Module.finrank ℝ X = Module.finrank ℝ (E ⧸ M) := by
  sorry

/-- **Brezis, Proposition 11.7.** If `G` and `L` are closed subspaces of a real Banach space `E`
and `X₁, X₂` are finite-dimensional subspaces such that `G ⊔ L ⊔ X₁ = ⊤` and `G ⊓ L ≤ X₂`, then
both `G` and `L` are topologically complemented in `E`. -/
theorem finite_defect_complement_criterion {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (G L X₁ X₂ : Submodule ℝ E)
    (hG : IsClosed (G : Set E)) (hL : IsClosed (L : Set E))
    [FiniteDimensional ℝ X₁] [FiniteDimensional ℝ X₂]
    (h_sup : G ⊔ L ⊔ X₁ = ⊤) (h_inf : G ⊓ L ≤ X₂) :
    G.ClosedComplemented ∧ L.ClosedComplemented := by
  sorry

end AnalysisBase.FunctionalAnalysis
