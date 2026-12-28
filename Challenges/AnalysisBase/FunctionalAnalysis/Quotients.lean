/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenges: Duality, Reflexivity, and Uniform Convexity of Quotient Spaces

Target statements for Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations* (2011), Chapter 11, Section 11.2: Propositions 11.9–11.12.
-/

namespace AnalysisBase.FunctionalAnalysis

/-- **Brezis, Proposition 11.9.** For a closed subspace `M` of a real normed space `E`, the adjoint
`M.mkQL.precomp ℝ` of the quotient projection has range `M^\perp`, preserves norms, and induces a
linear isometric equivalence `StrongDual ℝ (E ⧸ M) ≃ₗᵢ[ℝ] M^\perp`. -/
theorem quotient_dual_annihilator_isometry {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : Submodule ℝ E) (hM : IsClosed (M : Set E)) :
    (M.mkQL.precomp ℝ : StrongDual ℝ (E ⧸ M) →L[ℝ] StrongDual ℝ E).range =
      M.orthogonalBilin (topDualPairing ℝ E).flip ∧
    (∀ f : StrongDual ℝ (E ⧸ M),
      ‖(M.mkQL.precomp ℝ : StrongDual ℝ (E ⧸ M) →L[ℝ] StrongDual ℝ E) f‖ = ‖f‖) ∧
    ∃ e : StrongDual ℝ (E ⧸ M) ≃ₗᵢ[ℝ] M.orthogonalBilin (topDualPairing ℝ E).flip,
      ∀ f : StrongDual ℝ (E ⧸ M), (e f : StrongDual ℝ E) = f.comp M.mkQL := by
  sorry

/-- **Brezis, Proposition 11.10.** For a closed subspace `M` of a real normed space `E`, the
restriction map `M.subtypeL.precomp ℝ` has kernel `M^\perp` and descends to a linear isometric
equivalence `(StrongDual ℝ E ⧸ M^\perp) ≃ₗᵢ[ℝ] StrongDual ℝ M`. -/
theorem subspace_dual_quotient_isometry {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : Submodule ℝ E) (hM : IsClosed (M : Set E)) :
    (M.subtypeL.precomp ℝ : StrongDual ℝ E →L[ℝ] StrongDual ℝ M).ker =
      M.orthogonalBilin (topDualPairing ℝ E).flip ∧
    (∀ f : StrongDual ℝ E,
      ‖(Submodule.Quotient.mk f :
          StrongDual ℝ E ⧸ M.orthogonalBilin (topDualPairing ℝ E).flip)‖ =
        ‖f.comp M.subtypeL‖) ∧
    ∃ e : (StrongDual ℝ E ⧸ M.orthogonalBilin (topDualPairing ℝ E).flip) ≃ₗᵢ[ℝ]
        StrongDual ℝ M,
      ∀ f : StrongDual ℝ E, e (Submodule.Quotient.mk f) = f.comp M.subtypeL := by
  sorry

/-- **Brezis, Proposition 11.11.** If `E` is a reflexive real normed space and `M` is a closed
subspace of `E`, then the quotient space `E ⧸ M` is reflexive. -/
theorem reflexive_quotient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (M : Submodule ℝ E) (hM : IsClosed (M : Set E)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (E ⧸ M)) := by
  sorry

/-- **Brezis, Proposition 11.12.** If `E` is a uniformly convex real normed space and `M` is a
closed subspace of `E`, then the quotient space `E ⧸ M` is uniformly convex. -/
theorem uniformConvexSpace_quotient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] (M : Submodule ℝ E) (hM : IsClosed (M : Set E)) :
    UniformConvexSpace (E ⧸ M) := by
  sorry

end AnalysisBase.FunctionalAnalysis
