# REFLEXIVE-GENERAL Report

- **Branch:** `work/REFLEXIVE-GENERAL`
- **Agent:** `antigravity`
- **Status:** Complete (both targets proved, verified with `check_challenge` and `check_axioms`)

## Summary of Proofs

1. **Milman–Pettis (`AnalysisBase.FunctionalAnalysis.reflexive_of_uniformConvexSpace`)**
   - Proved `finset_goldstine` (Helly's lemma / finite-set Goldstine): for any `ξ` in the closed unit ball of `StrongDual ℝ (StrongDual ℝ X)`, any finite set `F : Finset (StrongDual ℝ X)`, and any `η > 0`, there is `x : X` with `‖x‖ ≤ 1` and `|f x - ξ f| < η` for all `f ∈ F`. This is proved directly via `geometric_hahn_banach_closed_point` on the finite-dimensional coordinate space `F → ℝ`, avoiding weak-* topology or ultrafilters/nets on the bidual.
   - Proved `exists_norm_le_one_and_one_sub_inv_lt`: for `‖ξ‖ = 1` and `n : ℕ`, there is `f : StrongDual ℝ X` with `‖f‖ ≤ 1` and `1 - 1 / (n + 1) < ξ f`.
   - Proved `exists_norm_le_one_eval_eq_of_norm_eq_one`: given the norm-attaining sequence `(f k)` for `ξ` and any additional functional `g : StrongDual ℝ X`, applying `finset_goldstine` to `insert g {f 0, ..., f n}` with tolerance `1 / (n + 1)` yields a sequence `(x n)` in the closed unit ball of `X` satisfying `‖x m + x n‖ > 2 - 4 / (k + 1)` for `m, n ≥ k`. Uniform convexity (`exists_forall_closed_ball_dist_add_le_two_sub`) implies `(x n)` is Cauchy, and completeness yields a limit `x` in the closed unit ball with `g x = ξ g` and `f k x = ξ (f k)` for all `k`.
   - Deduced `reflexive_of_uniformConvexSpace`: taking `x₀` for `g = 0` and comparing with `xg` for any `g : StrongDual ℝ X`, uniform convexity forces `x₀ = xg` since `‖x₀ + xg‖ ≥ f k (x₀ + xg) = 2 ξ (f k) > 2 - 2 / (k + 1)` for all `k`. Scaling by `‖Φ‖` completes the proof for arbitrary `Φ` in the bidual.

2. **Sequential Eberlein–Šmulian (`AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive`)**
   - Proved `separableSpace_of_separableSpace_strongDual` (Brezis, Theorem 3.26): if `StrongDual ℝ E` is separable, choosing a dense sequence `(d n)` in `StrongDual ℝ E` and unit-ball elements `x n : E` with `(1 / 2) * ‖d n‖ ≤ ‖d n (x n)‖`, geometric Hahn–Banach shows the closed span of `range x` is all of `E`, so `E` is separable.
   - Deduced `exists_subseq_weakly_tendsto_of_reflexive`: given a bounded sequence `u : ℕ → X` in a reflexive space `X`, its closed linear span `M = (Submodule.span ℝ (Set.range u)).topologicalClosure` is closed, separable (`((Set.countable_range u).isSeparable.span).closure.separableSpace`), and reflexive (`reflexive_of_isClosed`). Surjectivity and continuity of `inclusionInDoubleDual ℝ M` make the bidual of `M` separable (`DenseRange.separableSpace`), hence `StrongDual ℝ M` is separable by `separableSpace_of_separableSpace_strongDual`. Applying `exists_subseq_weakly_tendsto` on `M` and restricting functionals via `f.comp M.subtypeL` yields the weakly convergent subsequence in `X`.

## What Mathlib Replaced

- `exists_forall_closed_ball_dist_add_le_two_sub` (`Mathlib.Analysis.Convex.Uniform`) provided the uniform convexity modulus on the closed unit ball directly from the sphere definition.
- `geometric_hahn_banach_closed_point` (`Mathlib.Analysis.Normed.Module.HahnBanach`) handled both the finite-dimensional separation in `finset_goldstine` and the dense-span argument in `separableSpace_of_separableSpace_strongDual`.
- `TopologicalSpace.IsSeparable.span`, `TopologicalSpace.IsSeparable.closure`, `TopologicalSpace.IsSeparable.separableSpace`, and `DenseRange.separableSpace` handled separability of the closed span `M` and its bidual in two lines.

## Line Counts

| File | Lines | Max Line Width |
|---|---:|---:|
| `lean/AnalysisBase/FunctionalAnalysis/ReflexiveGeneral.lean` | 406 | 99 |

## Surprises and Technical Notes

- Using Helly's lemma (`finset_goldstine`) on finite sets of functionals `insert g {f 0, ..., f n}` allows Milman–Pettis to be proved purely sequentially using `CauchySeq` in `X`, avoiding directed nets or weak-* filter machinery on `StrongDual ℝ (StrongDual ℝ X)`.
- When applying `separableSpace_of_separableSpace_strongDual` to `E = StrongDual ℝ M`, passing `(E := StrongDual ℝ M)` explicitly resolves the topological space instance unification between `ContinuousLinearMap.topologicalSpace` and `PseudoMetricSpace.toUniformSpace.toTopologicalSpace`.

## Checks Run

- `git branch --show-current` → `work/REFLEXIVE-GENERAL`
- `lake build AnalysisBase.FunctionalAnalysis.ReflexiveGeneral Challenges.AnalysisBase.FunctionalAnalysis.ReflexiveGeneral check_challenge check_axioms` → passed (0 errors)
- `lake exe check_challenge Challenges/AnalysisBase/FunctionalAnalysis/ReflexiveGeneral.json` → `PASS AnalysisBase.FunctionalAnalysis.reflexive_of_uniformConvexSpace`, `PASS AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive`
- `lake exe check_axioms AnalysisBase.FunctionalAnalysis.ReflexiveGeneral` → `check_axioms: OK (18 declarations)`
