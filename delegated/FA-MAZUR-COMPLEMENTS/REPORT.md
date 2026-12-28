# Report: FA-MAZUR-COMPLEMENTS

## Summary of Work

1. **Proved `AnalysisBase.FunctionalAnalysis.exists_tendsto_convexHull_of_weakly_tendsto`** (`Mazur-Convex-Combinations`, Brezis, Corollary 3.8, printed p. 61) in `lean/AnalysisBase/FunctionalAnalysis/MazurComplements.lean`:
   - Uses `WeakBilin.tendsto_iff_forall_eval_tendsto` and `SeparatingDual.exists_separating_of_ne` to deduce `Tendsto (fun n => toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x))` from `hweak : ∀ f : StrongDual ℝ E, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))`.
   - Applies `toWeakSpace_closedConvexHull_eq` and `closedConvexHull_eq_closure_convexHull` to show `x ∈ closure (convexHull ℝ (Set.range u))`, and extracts the norm-convergent sequence `y : ℕ → E` in `convexHull ℝ (Set.range u)` via `mem_closure_iff_seq_limit`.
   - Stated in any real normed space (matching the existing `Mazur-Tail` and `Mazur-Initial` challenges in `Challenges/AnalysisBase/FunctionalAnalysis/WeakClosure.lean`), since completeness is not required.

2. **Proved `AnalysisBase.FunctionalAnalysis.exists_decomposition_norm_le_of_isClosed_add`** (`Closed-Sum-Bounded-Decomposition`, Brezis, Theorem 2.10, printed p. 37) in `lean/AnalysisBase/FunctionalAnalysis/MazurComplements.lean`:
   - Equips the closed subspaces `G`, `L`, and `↥(G + L)` of the Banach space `E` with `CompleteSpace` instances (`IsClosed.completeSpace_coe`), constructs the surjective continuous linear addition map `T : G × L →L[ℝ] ↥(G + L)` (`(x, y) ↦ x + y`), applies the Banach open mapping estimate `T.exists_preimage_norm_le`, and bounds `‖x‖` and `‖y‖` by `‖(x, y)‖ = max ‖x‖ ‖y‖ ≤ C * ‖z‖`.

3. **Wrote `docs/proposals/FA-MAZUR-COMPLEMENTS.md`**:
   - Recorded the note names, readable mathematical statements, citations to `brezisFunctionalAnalysisSobolev2010` with book numbering and printed pages, and exact character-for-character Lean signatures in `namespace AnalysisBase.FunctionalAnalysis`.

4. **Verification**:
   - `LEAN_NUM_THREADS=4 lake build AnalysisBase.FunctionalAnalysis.MazurComplements check_axioms` succeeded.
   - `LEAN_NUM_THREADS=4 lake exe check_axioms AnalysisBase.FunctionalAnalysis.MazurComplements` passed (`check_axioms: OK (2 declarations)`).
   - `python3 tools/mfg.py check` passed.

## Uncertainties

- None. Both results are proved with zero `sorry` or custom axioms, and no new definitions were needed.

## Surprises

- Because Mathlib equips `Submodule R M` with a global `Add` instance (`p + q = p ⊔ q` definitionally via `Submodule.add_eq_sup`) and equips product normed spaces `G × L` with the `max` norm (`‖(x, y)‖ = max ‖x‖ ‖y‖`), `ContinuousLinearMap.exists_preimage_norm_le` applied to `(x, y) ↦ x + y` directly yields the simultaneous bound `‖x‖ ≤ C * ‖z‖` and `‖y‖ ≤ C * ‖z‖` with the same constant `C`.
