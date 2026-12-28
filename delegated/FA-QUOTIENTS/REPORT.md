# FA-QUOTIENTS: Completion Report

## Summary

Created `lean/AnalysisBase/FunctionalAnalysis/Quotients.lean` and `docs/proposals/FA-QUOTIENTS.md` stating and proving the four quotient duality, reflexivity, and uniform convexity theorems from Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (`brezisFunctionalAnalysisSobolev2010`, Chapter 11, Section 11.2, printed pp. 353–355) in `namespace AnalysisBase.FunctionalAnalysis`:

1. **`Quotient-Dual-Annihilator-Isometry`** (`quotient_dual_annihilator_isometry`, Proposition 11.9, p. 353):
   For a closed subspace `M : Submodule ℝ E` of a real normed space `E`, the Banach adjoint `M.mkQL.precomp ℝ : StrongDual ℝ (E ⧸ M) →L[ℝ] StrongDual ℝ E` of the canonical quotient projection `M.mkQL : E →L[ℝ] E ⧸ M` has range `M.orthogonalBilin (topDualPairing ℝ E).flip`, preserves operator norms, and induces a surjective linear isometry `StrongDual ℝ (E ⧸ M) ≃ₗᵢ[ℝ] M.orthogonalBilin (topDualPairing ℝ E).flip`.

2. **`Subspace-Dual-Quotient-Isometry`** (`subspace_dual_quotient_isometry`, Proposition 11.10, p. 354):
   For a closed subspace `M : Submodule ℝ E` of a real normed space `E`, the restriction map `M.subtypeL.precomp ℝ : StrongDual ℝ E →L[ℝ] StrongDual ℝ M` has kernel `M.orthogonalBilin (topDualPairing ℝ E).flip`, satisfies `‖(Submodule.Quotient.mk f : StrongDual ℝ E ⧸ M.orthogonalBilin (topDualPairing ℝ E).flip)‖ = ‖f.comp M.subtypeL‖` for every `f : StrongDual ℝ E` (via Hahn–Banach norm-preserving extension `exists_extension_norm_eq`), and descends to a surjective linear isometry `(StrongDual ℝ E ⧸ M.orthogonalBilin (topDualPairing ℝ E).flip) ≃ₗᵢ[ℝ] StrongDual ℝ M`.

3. **`Reflexive-Quotient`** (`reflexive_quotient`, Proposition 11.11, p. 355):
   If `E` is a reflexive real normed space (`Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)`) and `M : Submodule ℝ E` is a closed subspace, then `E ⧸ M` is reflexive (`Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (E ⧸ M))`), proved by transporting any `Φ : StrongDual ℝ (StrongDual ℝ (E ⧸ M))` across the dual isometry `quotient_dual_annihilator_isometry`, extending to `StrongDual ℝ (StrongDual ℝ E)` by Hahn–Banach, and applying surjectivity of `NormedSpace.inclusionInDoubleDual ℝ E`.

4. **`Uniformly-Convex-Quotient`** (`uniformConvexSpace_quotient`, Proposition 11.12, p. 355):
   If `E` is a uniformly convex real normed space (`UniformConvexSpace E`) and `M : Submodule ℝ E` is a closed subspace, then `E ⧸ M` is uniformly convex (`UniformConvexSpace (E ⧸ M)`), proved by lifting unit vectors in `E ⧸ M` to vectors of norm `< 1 + δ' / 4` in `E`, rescaling to the closed unit ball of `E`, and applying `exists_forall_closed_ball_dist_add_le_two_sub`.

## Verification

- `LEAN_NUM_THREADS=4 lake build AnalysisBase.FunctionalAnalysis.Quotients`: passed with zero warnings/errors in the module.
- `LEAN_NUM_THREADS=4 lake exe check_axioms AnalysisBase.FunctionalAnalysis.Quotients`: `check_axioms: OK (7 declarations)`.
- `LEAN_NUM_THREADS=4 python3 tools/mfg.py check`: passed (`check_replay`, `check_axioms`, `coherence`).
