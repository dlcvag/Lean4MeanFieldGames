# FA-FINITE-CODIMENSION Report

## Summary of Work

All four propositions from Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (`brezisFunctionalAnalysisSobolev2010`, Chapter 11, Section 11.1, printed pp. 349–352) have been stated in `docs/proposals/FA-FINITE-CODIMENSION.md` and proved in `lean/AnalysisBase/FunctionalAnalysis/FiniteCodimension.lean` inside `namespace AnalysisBase.FunctionalAnalysis`:

1. **Proposition 11.3** (`Finite-Dimensional-Dual-Iff` / `finiteDimensional_dual_iff`, p. 349):
   - Proved that a real normed space `E` is finite-dimensional if and only if its topological dual `StrongDual ℝ E` is finite-dimensional, and `Module.finrank ℝ (StrongDual ℝ E) = Module.finrank ℝ E` in all cases.
   - Forward direction uses `ContinuousLinearMap.finiteDimensional`; reverse direction uses `FiniteDimensional.of_injective` along `NormedSpace.inclusionInDoubleDualLi ℝ : E →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ E)`; dimension equality uses `LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] StrongDual ℝ E` and `Subspace.dual_finrank_eq`.

2. **Proposition 11.4** (`Finite-Dimensional-Subspace-Complemented` / `finiteDimensional_subspace_complemented`, pp. 349–350):
   - Proved that for a closed subspace `M` and finite-dimensional subspace `X` of a real Banach space `E`, `X` is closed and topologically complemented (`X.ClosedComplemented`), `M ⊔ X` is closed, and `(M ⊔ X).ClosedComplemented ↔ M.ClosedComplemented`.
   - Uses submodule modularity (`Submodule.sup_inf_assoc_of_le`) to construct relative complements directly inside `Submodule ℝ E` without nested submodule coercions.

3. **Proposition 11.6** (`Finite-Codimensional-Closed-Complemented` / `finite_codimensional_closed_complemented`, pp. 351–352):
   - Proved by strong induction on `Module.finrank ℝ (E ⧸ M)` that for any closed finite-codimensional subspace `M` and dense subspace `D` of a real Banach space `E`, there exists a finite-dimensional subspace `X ≤ D` such that `Submodule.IsTopCompl M X` and `Module.finrank ℝ X = Module.finrank ℝ (E ⧸ M)`.

4. **Proposition 11.7** (`Finite-Defect-Complement-Criterion` / `finite_defect_complement_criterion`, p. 352):
   - Proved that if `G, L ≤ E` are closed subspaces of a real Banach space `E` and `X₁, X₂ ≤ E` are finite-dimensional subspaces satisfying `G ⊔ L ⊔ X₁ = ⊤` and `G ⊓ L ≤ X₂`, then `G.ClosedComplemented ∧ L.ClosedComplemented`.

## Uncertainties and Observations

- No new definitions were required; all four statements use Mathlib's `FiniteDimensional`, `Module.finrank`, `StrongDual`, `Submodule.ClosedComplemented`, `Submodule.IsTopCompl`, `IsClosed`, and `Dense`.
- Using modularity (`Submodule.sup_inf_assoc_of_le`) to intersect a global complement `W` in `E` with a larger subspace `B` (`B ⊓ W`) yields relative algebraic and closed complements inside `Submodule ℝ E` directly, avoiding any `Submodule ℝ B` subtype plumbing in both Proposition 11.4 and Proposition 11.7.
