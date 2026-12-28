# RADON-RIESZ Report

## Summary

Proved both target theorems on the Radon–Riesz property in `lean/AnalysisBase/FunctionalAnalysis/RadonRiesz.lean`:

- `AnalysisBase.FunctionalAnalysis.tendsto_of_weakly_tendsto_of_norm_le`: in a uniformly convex real normed space `E`, if `u n` converges weakly to `x` and `‖u n‖ ≤ ‖x‖ + ε` eventually for all `ε > 0`, then `u n → x` in norm. Rather than duplicating `norm_le_liminf_of_weakly_tendsto` from `work/WEAK-CONVERGENCE`, the proof directly pairs `u n + x` with a Hahn–Banach norming functional `f : StrongDual ℝ E` for `x` (`exists_dual_vector`) and applies Mathlib's uniform convexity on the closed unit ball (`exists_forall_closed_ball_dist_add_le_two_sub`).
- `AnalysisBase.FunctionalAnalysis.Lp_tendsto_of_weakly_tendsto_of_norm_tendsto`: specializes `tendsto_of_weakly_tendsto_of_norm_le` to `Lp ℝ p μ` for `1 < p < ∞` using `AnalysisBase.Lp.uniformConvexSpace_lp` from `lean/AnalysisBase/Lp/ClarksonSecond.lean`.

## Verification

- `lake build AnalysisBase.FunctionalAnalysis.RadonRiesz Challenges.AnalysisBase.FunctionalAnalysis.RadonRiesz check_challenge check_axioms`
- `lake exe check_challenge Challenges/AnalysisBase/FunctionalAnalysis/RadonRiesz.json`
- `lake exe check_axioms AnalysisBase.FunctionalAnalysis.RadonRiesz`
