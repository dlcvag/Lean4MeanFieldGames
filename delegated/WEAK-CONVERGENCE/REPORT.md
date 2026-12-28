# WEAK-CONVERGENCE Report

## Summary

Proved all six target theorems on weak and weak-\* convergence in `lean/AnalysisBase/FunctionalAnalysis/WeakConvergence.lean`:

- `AnalysisBase.FunctionalAnalysis.isBounded_range_of_weakStar_tendsto`: uniform boundedness of weak-\* convergent nets on Banach spaces via the Banach–Steinhaus theorem (`banach_steinhaus`).
- `AnalysisBase.FunctionalAnalysis.norm_le_liminf_of_weakStar_tendsto`: weak-\* lower semicontinuity of the dual operator norm via `ContinuousLinearMap.opNorm_le_bound` and `Filter.le_liminf_of_le`.
- `AnalysisBase.FunctionalAnalysis.tendsto_apply_of_weakStar_tendsto_of_tendsto`: convergence of dual pairings under weak-\* and strong convergence via `isBounded_range_of_weakStar_tendsto` and `squeeze_zero_norm`.
- `AnalysisBase.FunctionalAnalysis.isBounded_range_of_weakly_tendsto`: uniform boundedness of weakly convergent nets on normed spaces by reducing to `isBounded_range_of_weakStar_tendsto` on the Banach space `StrongDual ℝ E` via the isometric canonical embedding `NormedSpace.inclusionInDoubleDual ℝ E`.
- `AnalysisBase.FunctionalAnalysis.norm_le_liminf_of_weakly_tendsto`: weak lower semicontinuity of the norm on normed spaces via the canonical isometric embedding into the bidual and `norm_le_liminf_of_weakStar_tendsto`.
- `AnalysisBase.FunctionalAnalysis.tendsto_apply_of_weakly_tendsto_of_tendsto`: convergence of dual pairings under weak and strong convergence via the canonical isometric embedding into the bidual and `tendsto_apply_of_weakStar_tendsto_of_tendsto`.

## Verification

- `lake build AnalysisBase.FunctionalAnalysis.WeakConvergence Challenges.AnalysisBase.FunctionalAnalysis.WeakConvergence check_challenge check_axioms`
- `lake exe check_challenge Challenges/AnalysisBase/FunctionalAnalysis/WeakConvergence.json`
- `lake exe check_axioms AnalysisBase.FunctionalAnalysis.WeakConvergence`
