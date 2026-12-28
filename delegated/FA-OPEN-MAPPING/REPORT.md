# Delegated Task Report: `FA-OPEN-MAPPING`

## Status

Completed.

## Summary of Work

1. Created `lean/AnalysisBase/FunctionalAnalysis/OpenMappingCorollaries.lean` (in namespace `AnalysisBase.FunctionalAnalysis`) formalizing and proving four corollaries of the Banach-Steinhaus theorem and the Banach Open Mapping theorem from Chapter 2 of Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (`brezisFunctionalAnalysisSobolev2010`, printed pp. 33–39):
   - `exists_continuousLinearMap_of_tendsto_pointwise` (**Corollary 2.3**, printed p. 33, note `Pointwise-Limit-Of-Continuous-Linear-Maps`): if a sequence of continuous linear maps `T : ℕ → E →L[ℝ] F` on a real Banach space `E` converges pointwise to `T₀ : E → F`, then `Set.range T` is bounded in operator norm, `T₀` is represented by a bundled continuous linear map `T' : E →L[ℝ] F`, and `‖T'‖ ≤ Filter.liminf (fun n => ‖T n‖) Filter.atTop`.
   - `isBounded_iff_forall_isBounded_image_and_dual` (**Corollaries 2.4 and 2.5**, printed pp. 33–34, note `Weakly-Bounded-Set-Is-Bounded`): in a real Banach space `E`, `B : Set E` is norm-bounded if and only if `f '' B` is bounded for every `f : StrongDual ℝ E`, and `B' : Set (StrongDual ℝ E)` is norm-bounded if and only if `(fun f : StrongDual ℝ E => f x) '' B'` is bounded for every `x : E`.
   - `comparable_complete_norms_equivalent` (**Corollary 2.8**, printed p. 35, note `Comparable-Complete-Norms-Equivalent`): if a real vector space `E` is complete with respect to two norms `n₁, n₂ : NormedAddCommGroup E` (sharing the same additive group and real scalar multiplication) and `∀ x, n₂.norm x ≤ C * n₁.norm x`, then `∃ c > 0, ∀ x, n₁.norm x ≤ c * n₂.norm x`.
   - `closedComplemented_iff_and_hasRightInverse_iff` (**Theorem 2.12 and preceding discussion**, printed pp. 38–39, note `Complemented-Iff-Continuous-Projection`): for a closed subspace `G : Submodule ℝ E` of a real Banach space `E`, `G` has a closed topological complement if and only if `G` is the range of a continuous linear projection `P : E →L[ℝ] E` (`P.comp P = P ∧ LinearMap.range P.toLinearMap = G`); and for a surjective `T : E →L[ℝ] F` between real Banach spaces, `T` admits a continuous linear right inverse `S : F →L[ℝ] E` (`T.comp S = ContinuousLinearMap.id ℝ F`) if and only if `LinearMap.ker T.toLinearMap` has a closed topological complement in `E`.
2. Wrote `docs/proposals/FA-OPEN-MAPPING.md` containing the readable mathematical statements, exact character-for-character Lean signatures, proposed note titles and folders, source citations (`brezisFunctionalAnalysisSobolev2010`), and fidelity notes.

## Verification

- `LEAN_NUM_THREADS=4 lake build AnalysisBase.FunctionalAnalysis.OpenMappingCorollaries check_axioms`: succeeded.
- `LEAN_NUM_THREADS=4 lake exe check_axioms AnalysisBase.FunctionalAnalysis.OpenMappingCorollaries`: `check_axioms: OK (7 declarations)`.
- `LEAN_NUM_THREADS=4 python3 tools/mfg.py check`: passed all checks.
